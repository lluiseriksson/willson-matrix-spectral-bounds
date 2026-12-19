import json
import re

with open("cert.json", "r", encoding="utf-8") as fh:
    cert = json.load(fh)
with open("hp_cert.json", "r", encoding="utf-8") as fh:
    hp = json.load(fh)
with open("paper/main.tex", "r", encoding="utf-8") as fh:
    tex = fh.read()
with open("lean/WillsonBounds.lean", "r", encoding="utf-8") as fh:
    lean = fh.read()

# 1. Single documentclass and zero em/en/double dashes
assert tex.count(r"\documentclass") == 1, "documentclass count != 1"
for bad in ("--", "—", "–"):
    if bad == "--":
        # Allow --fresh inside verbatim/texttt
        cleaned = tex.replace("--fresh", "")
        assert "--" not in cleaned, "Found '--' in paper/main.tex"
    else:
        assert bad not in tex, f"Found {bad!r} in paper/main.tex"

# 2. Parse actual cells of Table tab:showcase
m = re.search(r"\\label\{tab:showcase\}.*?\\begin\{tabular\}.*?\\midrule(.*?)\\bottomrule", tex, re.S)
assert m, "tab:showcase not found"
body = m.group(1)
rows = []
for line in body.splitlines():
    s = line.strip()
    if not s or s.startswith("\\midrule"):
        continue
    assert s.endswith("\\\\"), f"unexpected line: {s}"
    cells = [c.strip() for c in s[:-2].split("&")]
    assert len(cells) == 7, f"expected 7 cells, got {len(cells)}: {cells}"
    name = cells[0].replace("$", "").strip()
    p = int(cells[1].replace("$", ""))
    d = int(cells[2].replace("$", ""))
    full = int(cells[3].replace("$", ""))
    acc = int(cells[4].replace("$", ""))
    bound = int(cells[5].replace("$", ""))
    deg_s, lam_s = [x.strip().replace("$", "") for x in cells[6].split("/")]
    deg = int(deg_s)
    rows.append((name, p, d, full, acc, bound, deg, lam_s))

expected = []
for row, hr in zip(cert["showcase_f2"], hp["showcase_f2"]):
    lam10 = f"{float(hr['lambda_20dps']):.10f}"
    expected.append((row["name"], 2, row["deg_f"], row["full_dim"], row["acc_dim"], row["bound_2d_minus_1"], row["minpoly_deg"], lam10))
for row, hr in zip(cert["p3_eigenvalue_info"], hp["showcase_f3"]):
    d = len(row["f"]) - 1
    name = "1+x" if row["f"] == [1, 1] else ("1+x+x^2" if row["f"] == [1, 1, 1] else "1+x+x^3")
    lam10 = f"{float(hr['lambda_20dps']):.10f}"
    expected.append((name, 3, d, 3**d - 1, row["dim"], row["bound"], row["minpoly_deg"], lam10))

assert len(rows) == len(expected) == 13, f"{len(rows)} vs {len(expected)}"
for i, (r, e) in enumerate(zip(rows, expected)):
    assert r == e, f"row {i} mismatch:\n  tex={r}\n  exp={e}"

# 3. Verify Lean declaration table matches #print axioms lines verbatim
lean_decls = re.findall(r"^#print axioms WillsonBounds\.(\S+)$", lean, re.M)
assert len(lean_decls) == 34, f"expected 34 Lean decls, got {len(lean_decls)}"
mt = re.search(r"\\label\{tab:lean\}.*?\\bottomrule", tex, re.S)
assert mt, "tab:lean not found"
tab_lean = mt.group(0).replace(r"\_", "_")
for dn in lean_decls:
    assert f"\\texttt{{{dn}}}" in tab_lean, f"missing Lean decl in tab:lean: {dn}"

print(f"PARITY OK: {len(rows)} showcase rows, {len(lean_decls)} Lean declarations, 0 forbidden dashes.")
