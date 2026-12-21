use fang::prover::SolverMode;
use fang::{check_source, run_interpreted, verify_program};

#[test]
fn stage8_dp_glob_matcher_redos_proof() {
    let src = r#"
#[total]
pub fn glob_match(pat: &[u8], txt: &[u8]) -> bool
    requires { pat.len() <= 64 && txt.len() <= 256 }
{
    let mut prev: [bool; 65] = [false; 65];
    let mut curr: [bool; 65] = [false; 65];

    prev[0] = true;
    let mut i: usize = 0;
    while i < pat.len()
        invariant { i <= pat.len() && pat.len() <= 64 }
        decreases { pat.len() - i }
    {
        if pat[i] == 42 {
            // '*' matches empty prefix when previous pattern prefix did
            prev[i + 1] = prev[i];
        } else {
            prev[i + 1] = false;
        }
        i = i + 1;
    }

    let mut t: usize = 0;
    while t < txt.len()
        invariant { t <= txt.len() && pat.len() <= 64 && txt.len() <= 256 }
        decreases { txt.len() - t }
    {
        curr[0] = false;
        let ch = txt[t];
        let mut p: usize = 0;
        while p < pat.len()
            invariant { p <= pat.len() && t < txt.len() && pat.len() <= 64 && txt.len() <= 256 }
            decreases { pat.len() - p }
        {
            let pc = pat[p];
            if pc == 42 {
                // '*' matches zero chars (curr[p]) or one more char (prev[p + 1])
                curr[p + 1] = curr[p] || prev[p + 1];
            } else if pc == 63 || pc == ch {
                // '?' or exact byte match
                curr[p + 1] = prev[p];
            } else {
                curr[p + 1] = false;
            }
            p = p + 1;
        }

        let mut k: usize = 0;
        while k <= pat.len()
            invariant { k <= pat.len() + 1 && pat.len() <= 64 }
            decreases { pat.len() + 1 - k }
        {
            prev[k] = curr[k];
            k = k + 1;
        }
        t = t + 1;
    }

    prev[pat.len()]
}

fn bstr(flag: bool) -> i64 {
    if flag { 1 } else { 0 }
}

fn main() {
    // Positive cases
    let p1: [u8; 4] = [42, 46, 102, 103];               // "*.fg"
    let t1: [u8; 7] = [109, 97, 105, 110, 46, 102, 103]; // "main.fg"
    println(bstr(glob_match(p1, t1)));

    let p2: [u8; 5] = [97, 42, 98, 63, 99];               // "a*b?c"
    let t2: [u8; 7] = [97, 120, 120, 120, 98, 121, 99];   // "axxxbyc"
    println(bstr(glob_match(p2, t2)));

    let p3: [u8; 3] = [42, 42, 42];                       // "***"
    let t3: [u8; 0] = [];                                 // ""
    println(bstr(glob_match(p3, t3)));

    let p4: [u8; 0] = [];                                 // ""
    println(bstr(glob_match(p4, t3)));

    // Negative cases
    let t4: [u8; 7] = [109, 97, 105, 110, 46, 114, 115]; // "main.rs"
    println(bstr(glob_match(p1, t4)));

    let t5: [u8; 6] = [97, 120, 120, 120, 98, 99];       // "axxxbc"
    println(bstr(glob_match(p2, t5)));

    let t6: [u8; 1] = [97];                               // "a"
    println(bstr(glob_match(p4, t6)));

    // ReDoS-style catastrophic backtracking patterns (polynomial O(P*T) here)
    let p_redos: [u8; 7] = [97, 42, 97, 42, 97, 42, 98]; // "a*a*a*b"
    let t_bad: [u8; 12] = [97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 99]; // "aaaaaaaaaaac"
    let t_good: [u8; 12] = [97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 98]; // "aaaaaaaaaaab"
    println(bstr(glob_match(p_redos, t_bad)));
    println(bstr(glob_match(p_redos, t_good)));
}
"#;
    let checked = check_source(src).unwrap_or_else(|e| panic!("typecheck failed: {:?}", e));
    let rep = verify_program(&checked, SolverMode::Builtin);
    assert!(
        rep.is_ok(),
        "glob matcher verification failed: {:?}",
        rep.failures
            .iter()
            .map(|f| format!("{}: {} ({:?})", f.vc.kind, f.vc.description, f.outcome))
            .collect::<Vec<_>>()
    );
    let out = run_interpreted(src).unwrap();
    assert_eq!(out, vec!["1", "1", "1", "1", "0", "0", "0", "0", "1"]);
}
