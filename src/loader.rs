use std::collections::HashSet;
use std::fs;
use std::path::{Path, PathBuf};

use crate::ast::{Diagnostic, Program, Span};
use crate::parser::parse_source_with_ids;
use crate::stdlib;

/// A merged multi-file Fang program paired with `(display_name, source)` table indexed by `file_id`.
#[derive(Debug, Clone)]
pub struct LoadedProgram {
    pub files: Vec<(String, String)>,
    pub program: Program,
}

/// Resolve an optional CLI path, or auto-discover `fang.toml` in the current directory.
pub fn resolve_entry(input: Option<&Path>) -> Result<PathBuf, String> {
    if let Some(p) = input {
        return Ok(p.to_path_buf());
    }
    let toml_path = Path::new("fang.toml");
    if toml_path.exists() {
        let content = fs::read_to_string(toml_path)
            .map_err(|e| format!("failed to read fang.toml: {}", e))?;
        for line in content.lines() {
            let trimmed = line.trim();
            if let Some(rest) = trimmed.strip_prefix("entry") {
                let rest = rest.trim_start();
                if let Some(val) = rest.strip_prefix('=') {
                    let val = val.trim().trim_matches('"').trim_matches('\'');
                    if !val.is_empty() {
                        return Ok(PathBuf::from(val));
                    }
                }
            }
        }
        let default_main = PathBuf::from("src/main.fg");
        if default_main.exists() {
            return Ok(default_main);
        }
        return Err("fang.toml found, but no `entry = \"...\"` and src/main.fg does not exist".into());
    }
    Err("missing input file (pass a .fg file or run inside a directory containing fang.toml)".into())
}

/// Load a `.fg` entry file and recursively merge any `import "rel.fg";` dependencies.
pub fn load_program_from_file(entry: &Path) -> Result<LoadedProgram, Vec<Diagnostic>> {
    let mut loader = Loader {
        files: Vec::new(),
        visited: HashSet::new(),
        visiting: HashSet::new(),
        next_id: 1,
        merged: Program {
            imports: Vec::new(),
            consts: Vec::new(),
            structs: Vec::new(),
            enums: Vec::new(),
            specs: Vec::new(),
            functions: Vec::new(),
        },
        errors: Vec::new(),
    };
    loader.load_file(entry, Span::default());
    if loader.errors.is_empty() {
        Ok(LoadedProgram {
            files: loader.files,
            program: loader.merged,
        })
    } else {
        Err(loader.errors)
    }
}

struct Loader {
    files: Vec<(String, String)>,
    visited: HashSet<PathBuf>,
    visiting: HashSet<PathBuf>,
    next_id: usize,
    merged: Program,
    errors: Vec<Diagnostic>,
}

impl Loader {
    fn load_file(&mut self, path: &Path, import_span: Span) {
        let canonical = match fs::canonicalize(path) {
            Ok(p) => p,
            Err(e) => {
                self.errors.push(Diagnostic::error(
                    "E0401",
                    format!("failed to locate '{}': {}", path.display(), e),
                    import_span,
                ));
                return;
            }
        };

        if self.visited.contains(&canonical) {
            return;
        }
        if self.visiting.contains(&canonical) {
            self.errors.push(Diagnostic::error(
                "E0402",
                format!("circular import detected involving '{}'", path.display()),
                import_span,
            ));
            return;
        }

        let source = match fs::read_to_string(&canonical) {
            Ok(s) => s,
            Err(e) => {
                self.errors.push(Diagnostic::error(
                    "E0403",
                    format!("failed to read '{}': {}", path.display(), e),
                    import_span,
                ));
                return;
            }
        };

        let file_id = self.files.len();
        self.files.push((path.display().to_string(), source.clone()));
        self.visiting.insert(canonical.clone());

        let prog = match parse_source_with_ids(&source, file_id, &mut self.next_id) {
            Ok(p) => p,
            Err(d) => {
                self.errors.push(d);
                self.visiting.remove(&canonical);
                return;
            }
        };

        let base_dir = canonical.parent().unwrap_or_else(|| Path::new("."));
        for (rel, span) in &prog.imports {
            if rel.starts_with("std/") {
                self.load_stdlib(rel, *span);
            } else {
                let child = base_dir.join(rel);
                self.load_file(&child, *span);
            }
        }

        self.merged.consts.extend(prog.consts);
        self.merged.structs.extend(prog.structs);
        self.merged.enums.extend(prog.enums);
        self.merged.specs.extend(prog.specs);
        self.merged.functions.extend(prog.functions);

        self.visiting.remove(&canonical);
        self.visited.insert(canonical);
    }

    fn load_stdlib(&mut self, name: &str, import_span: Span) {
        let key = PathBuf::from(format!("__virtual__/{}", name));
        if self.visited.contains(&key) {
            return;
        }
        let Some(source) = stdlib::lookup(name) else {
            self.errors.push(Diagnostic::error(
                "E0404",
                format!("unknown standard library module '{}'", name),
                import_span,
            ));
            return;
        };
        let file_id = self.files.len();
        self.files.push((name.to_string(), source.to_string()));
        match parse_source_with_ids(source, file_id, &mut self.next_id) {
            Ok(prog) => {
                self.merged.consts.extend(prog.consts);
        self.merged.structs.extend(prog.structs);
                self.merged.enums.extend(prog.enums);
                self.merged.specs.extend(prog.specs);
                self.merged.functions.extend(prog.functions);
                self.visited.insert(key);
            }
            Err(d) => self.errors.push(d),
        }
    }
}
