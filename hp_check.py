import json
import mpmath as mp

mp.mp.dps = 60

with open("cert.json", "r", encoding="utf-8") as _fh:
        cert = json.load(_fh)
# Verify high-precision Perron roots of showcase polynomials match power iteration on reduced matrices
import sympy as sp

t = sp.Symbol("t")
max_err = mp.mpf("0")
rows = []
for item in cert["showcase_f2"]:
    poly = sp.Poly(sp.sympify(item["minpoly_str"]), t)
    coeffs = [mp.mpf(int(c)) for c in poly.all_coeffs()]
    # Start from midpoint of exact rational interval
    lo_p, lo_q, hi_p, hi_q = [int(x) for x in item["root_interval_num"]]
    x0 = (mp.mpf(lo_p) / mp.mpf(lo_q) + mp.mpf(hi_p) / mp.mpf(hi_q)) / 2
    root = mp.findroot(lambda z: mp.polyval(coeffs, z), x0, tol=mp.mpf("1e-55"))
    res = abs(mp.polyval(coeffs, root))
    if res > max_err:
        max_err = res
    if item["name"] in ("1+x+x^2", "1+x^3+x^6", "(1+x+x^2)^3"):
        diff = abs(root - (1 + mp.sqrt(5)))
        if diff > max_err:
            max_err = diff
    rows.append({"name": item["name"], "lambda_20dps": mp.nstr(root, 20), "residual": mp.nstr(res, 6)})
    # cross-check with matrix power iteration if small
    if item["reduced_matrix"] is not None:
        M = item["reduced_matrix"]
        n = len(M)
        v = [mp.mpf(1) for _ in range(n)]
        for _ in range(180):
            w = [sum(mp.mpf(M[i][j]) * v[j] for j in range(n)) for i in range(n)]
            mx = max(w)
            v = [z / mx for z in w]
        # Rayleigh-like quotient from largest ratio
        est = sum(M[0][j] * v[j] for j in range(n)) / v[0]
        diff2 = abs(est - root)
        if diff2 > max_err:
            max_err = diff2
        rows[-1]["mat_err"] = mp.nstr(diff2, 6)

# Also cross-check p=3 showcase polynomials
p3_rows = []
for item in cert["p3_eigenvalue_info"]:
    poly = sp.Poly(sp.sympify(item["minpoly_str"]), t)
    coeffs = [mp.mpf(int(c)) for c in poly.all_coeffs()]
    lo_p, lo_q, hi_p, hi_q = [int(x) for x in item["root_interval_num"]]
    x0 = (mp.mpf(lo_p) / mp.mpf(lo_q) + mp.mpf(hi_p) / mp.mpf(hi_q)) / 2
    root = mp.findroot(lambda z: mp.polyval(coeffs, z), x0, tol=mp.mpf("1e-55"))
    res = abs(mp.polyval(coeffs, root))
    if res > max_err:
        max_err = res
    p3_rows.append({"f": item["f"], "lambda_20dps": mp.nstr(root, 20), "residual": mp.nstr(res, 6)})

out = {"dps": 60, "max_err": mp.nstr(max_err, 6), "showcase_f2": rows, "showcase_f3": p3_rows}
with open("hp_cert.json", "w", encoding="utf-8", newline="\n") as fh:
    fh.write(json.dumps(out, indent=2) + "\n")
print("OK hp_check dps=60 max_err=", out["max_err"])
for r in rows:
    print(" ", r["name"], r["lambda_20dps"], "res=", r["residual"])
for r in p3_rows:
    print("  p=3", r["f"], r["lambda_20dps"], "res=", r["residual"])
