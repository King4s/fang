// Zero-dependency VS Code / Cursor / Windsurf client launching `fang lsp`.
const { spawn } = require("child_process");
const vscode = require("vscode");

let lspProc;
let diagnostics;
let buffer = Buffer.alloc(0);

function send(msg) {
  if (!lspProc || !lspProc.stdin.writable) return;
  const body = Buffer.from(JSON.stringify(msg), "utf8");
  lspProc.stdin.write(`Content-Length: ${body.length}\r\n\r\n`);
  lspProc.stdin.write(body);
}

function handleData(chunk) {
  buffer = Buffer.concat([buffer, chunk]);
  while (true) {
    const sep = buffer.indexOf("\r\n\r\n");
    if (sep === -1) return;
    const header = buffer.slice(0, sep).toString("utf8");
    const match = /Content-Length:\s*(\d+)/i.exec(header);
    if (!match) return;
    const len = parseInt(match[1], 10);
    if (buffer.length < sep + 4 + len) return;
    const body = buffer.slice(sep + 4, sep + 4 + len).toString("utf8");
    buffer = buffer.slice(sep + 4 + len);
    try {
      const msg = JSON.parse(body);
      if (msg.method === "textDocument/publishDiagnostics") {
        const uri = vscode.Uri.parse(msg.params.uri);
        const list = (msg.params.diagnostics || []).map((d) => {
          const r = new vscode.Range(
            d.range.start.line,
            d.range.start.character,
            d.range.end.line,
            d.range.end.character
          );
          const diag = new vscode.Diagnostic(r, d.message, vscode.DiagnosticSeverity.Error);
          diag.source = "fang";
          diag.code = d.code;
          return diag;
        });
        diagnostics.set(uri, list);
      }
    } catch (_) {}
  }
}

function activate(context) {
  diagnostics = vscode.languages.createDiagnosticCollection("fang");
  lspProc = spawn("fang", ["lsp"], { stdio: ["pipe", "pipe", "ignore"] });
  lspProc.stdout.on("data", handleData);

  send({ jsonrpc: "2.0", id: 1, method: "initialize", params: { capabilities: {} } });

  context.subscriptions.push(
    diagnostics,
    vscode.workspace.onDidOpenTextDocument((doc) => {
      if (doc.languageId === "fang") {
        send({
          jsonrpc: "2.0",
          method: "textDocument/didOpen",
          params: { textDocument: { uri: doc.uri.toString(), text: doc.getText() } },
        });
      }
    }),
    vscode.workspace.onDidChangeTextDocument((e) => {
      if (e.document.languageId === "fang") {
        send({
          jsonrpc: "2.0",
          method: "textDocument/didChange",
          params: {
            textDocument: { uri: e.document.uri.toString() },
            contentChanges: [{ text: e.document.getText() }],
          },
        });
      }
    })
  );
}

function deactivate() {
  if (lspProc) {
    send({ jsonrpc: "2.0", id: 2, method: "shutdown" });
    lspProc.kill();
  }
}

module.exports = { activate, deactivate };
