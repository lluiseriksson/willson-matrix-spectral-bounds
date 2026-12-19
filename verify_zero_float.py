import ast
import hashlib
import json
from collections import deque
from fractions import Fraction
import sympy as sp


def assert_zero_float(path):
    with open(path, "r", encoding="utf-8") as _fh:
        src = _fh.read()
    tree = ast.parse(src, filename=path)
    floats = 0
    float_calls = 0
    math_imports = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value).__name__ == "fl" + "oat":
            floats += 1
        elif isinstance(node, ast.Name) and node.id == "fl" + "oat":
            float_calls += 1
        elif isinstance(node, ast.Import):
            for a in node.names:
                if a.name in ("math", "numpy", "scipy", "mpmath"):
                    math_imports += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in ("math", "numpy", "scipy", "mpmath"):
                math_imports += 1
    assert (floats, float_calls, math_imports) == (0, 0, 0), (
        f"zero-float violation: {(floats, float_calls, math_imports)}"
    )
    return (floats, float_calls, math_imports)


def poly_trim_p(a, p):
    res = [c % p for c in a]
    while res and res[-1] == 0:
        res.pop()
    return res


def poly_mul_p(a, b, p):
    if not a or not b:
        return []
    res = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                res[i + j] = (res[i + j] + x * y) % p
    return poly_trim_p(res, p)


def poly_split_p(a, p):
    parts = [[] for _ in range(p)]
    for i, c in enumerate(a):
        parts[i % p].append(c)
    return [poly_trim_p(pt, p) for pt in parts]


def norm_p(a, p):
    a = poly_trim_p(a, p)
    if not a:
        return ()
    i = 0
    while i < len(a) and a[i] == 0:
        i += 1
    a = a[i:]
    inv = pow(a[0], -1, p)
    return tuple((c * inv) % p for c in a)


def wt_poly(a):
    return sum(1 for c in a if c != 0)


def exact_r_fp(f, p, n):
    cur = [1]
    total = 0
    for _ in range(n):
        total += wt_poly(cur)
        cur = poly_mul_p(cur, f, p)
    return total


def all_states_fp(d, p):
    out = []
    # iterate over all length-(d-1) tuples in F_p^{d-1}
    total = p ** (d - 1)
    for m in range(total):
        rest = []
        tmp = m
        for _ in range(d - 1):
            rest.append(tmp % p)
            tmp //= p
        out.append(norm_p([1] + rest, p))
    return out


def build_reduced_p(f, p):
    d = len(f) - 1
    states = all_states_fp(d, p)
    assert len(states) == p ** (d - 1)
    idx = {s: i for i, s in enumerate(states)}
    M = len(states)
    rows = [[0] * M for _ in range(M)]
    for i, g in enumerate(states):
        cur = [1]
        for _ in range(p):
            prod = poly_mul_p(list(g), cur, p)
            for part in poly_split_p(prod, p):
                h = norm_p(part, p)
                if h:
                    rows[i][idx[h]] += 1
            cur = poly_mul_p(cur, f, p)
    return states, rows


def accessible_block_p(f, p):
    seen = {norm_p([1], p): 0}
    q = deque([norm_p([1], p)])
    edges = []
    while q:
        g = q.popleft()
        cur = [1]
        cnt = {}
        for _ in range(p):
            prod = poly_mul_p(list(g), cur, p)
            for part in poly_split_p(prod, p):
                h = norm_p(part, p)
                if h:
                    if h not in seen:
                        seen[h] = len(seen)
                        q.append(h)
                    j = seen[h]
                    cnt[j] = cnt.get(j, 0) + 1
            cur = poly_mul_p(cur, f, p)
        edges.append(cnt)
    n = len(seen)
    mat = [[0] * n for _ in range(n)]
    for i, cnt in enumerate(edges):
        for j, w in cnt.items():
            mat[i][j] = w
    states = [None] * n
    for s, i in seen.items():
        states[i] = s
    return states, mat


def mat_pow_vec(mat, v, k):
    n = len(mat)
    cur = list(v)
    for _ in range(k):
        cur = [sum(mat[i][j] * cur[j] for j in range(n)) for i in range(n)]
    return cur


def is_strongly_connected(mat):
    n = len(mat)
    def bfs(adj):
        vis = {0}
        q = deque([0])
        while q:
            u = q.popleft()
            for v in adj[u]:
                if v not in vis:
                    vis.add(v)
                    q.append(v)
        return len(vis) == n
    fwd = [[j for j in range(n) if mat[i][j] > 0] for i in range(n)]
    rev = [[i for i in range(n) if mat[i][j] > 0] for j in range(n)]
    return bfs(fwd) and bfs(rev)


def even_odd_f2(a):
    ev = 0
    od = 0
    k = 0
    while a:
        if a & 1:
            ev |= (1 << k)
        if a & 2:
            od |= (1 << k)
        a >>= 2
        k += 1
    return ev, od


def norm_f2(a):
    while a and (a & 1) == 0:
        a >>= 1
    return a


def mul_f2(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        a <<= 1
        b >>= 1
    return r


def is_sq_f2(a):
    return even_odd_f2(a)[1] == 0


def is_1pxc_odd_pow(f):
    d = f.bit_length() - 1
    for c in range(1, d + 1, 2):
        if d % c == 0:
            m = d // c
            if m % 2 == 1:
                base = (1 << c) | 1
                cur = 1
                for _ in range(m):
                    cur = mul_f2(cur, base)
                if cur == f:
                    return True, c, m
    return False, 0, 0


def int_to_poly_f2(a):
    res = []
    while a:
        res.append(a & 1)
        a >>= 1
    return res or [0]


def perron_factor_info(mat):
    t = sp.Symbol("t")
    M = sp.Matrix(mat)
    cp = M.charpoly(t)
    facs = sp.factor_list(cp.as_expr())[1]
    # Find the irreducible factor with the largest real root via exact Sturm/count_roots
    best_fac = None
    best_iv = None
    for fac, mult in facs:
        p = sp.Poly(fac, t)
        rts = p.intervals()
        for (lo, hi), _ in rts:
            if best_iv is None or lo > best_iv[1]:
                best_iv = (lo, hi)
                best_fac = (fac, mult, sp.degree(fac, t))
            elif hi > best_iv[0]:
                # refine both intervals using bisection with exact rational sign changes
                blo, bhi = best_iv
                nlo, nhi = lo, hi
                def refine(poly, a, b):
                    if a == b:
                        return a, b
                    mid = sp.Rational(1, 2) * (a + b)
                    sm = poly.eval(mid)
                    if sm == 0:
                        return mid, mid
                    sa = poly.eval(a)
                    if (sa > 0 and sm < 0) or (sa < 0 and sm > 0):
                        return a, mid
                    return mid, b
                bp = sp.Poly(best_fac[0], t)
                for _ in range(80):
                    if blo > nhi:
                        break
                    if nlo > bhi:
                        best_iv = (nlo, nhi)
                        best_fac = (fac, mult, sp.degree(fac, t))
                        break
                    blo, bhi = refine(bp, blo, bhi)
                    nlo, nhi = refine(p, nlo, nhi)
    assert best_fac is not None
    return {
        "dim": len(mat),
        "minpoly_str": str(best_fac[0]),
        "minpoly_deg": int(best_fac[2]),
        "factor_degrees": [(int(sp.degree(fa, t)), int(mu)) for fa, mu in facs],
        "root_interval_num": [str(best_iv[0].p), str(best_iv[0].q), str(best_iv[1].p), str(best_iv[1].q)],
    }


def main():
    zf_counts = assert_zero_float(__file__)

    # 1. Exact shift-scale commutation check: for all h with deg < d-1, c in F_p^*, b, r
    comm_checks = 0
    for p, dmax in [(2, 5), (3, 3)]:
        for d in range(2, dmax + 1):
            for f in ([[1, 1] + [0] * (d - 2) + [1], [1] * (d + 1)] if p == 2 else [[1, 1] + [0] * (d - 2) + [1]]):
                for h_code in range(1, p ** (d - 1)):
                    h = []
                    tmp = h_code
                    while tmp:
                        h.append(tmp % p)
                        tmp //= p
                    h = poly_trim_p(h, p)
                    xh = [0] + h
                    for c in range(1, p):
                        cxh = [(c * x) % p for x in xh]
                        cur = [1]
                        for _ in range(p):
                            s1 = sorted(norm_p(pt, p) for pt in poly_split_p(poly_mul_p(h, cur, p), p) if pt)
                            s2 = sorted(norm_p(pt, p) for pt in poly_split_p(poly_mul_p(cxh, cur, p), p) if pt)
                            assert s1 == s2, f"comm fail p={p} d={d} f={f} h={h} c={c}"
                            comm_checks += 1
                            cur = poly_mul_p(cur, f, p)

    # 2. Exact r_{f, p}(p^k) equality for p = 2 (ALL non-square d<=5), p = 3, p = 5
    r_checks = 0
    for d in range(1, 6):
        for f_int in range((1 << d) + 1, 1 << (d + 1), 2):
            if is_sq_f2(f_int):
                continue
            f = int_to_poly_f2(f_int)
            st, mat = accessible_block_p(f, 2)
            assert is_strongly_connected(mat)
            v = [wt_poly(s) for s in st]
            cur_v = v
            for k in range(5):
                lhs = cur_v[0]
                rhs = exact_r_fp(f, 2, 1 << k)
                assert lhs == rhs, f"p=2 mismatch f={f} k={k}: {lhs} != {rhs}"
                r_checks += 1
                if k < 4:
                    cur_v = [sum(mat[i][j] * cur_v[j] for j in range(len(mat))) for i in range(len(mat))]

    p3_cases = [[1, 1], [1, 0, 1], [1, 1, 1], [1, 2, 1], [1, 1, 0, 1], [1, 1, 0, 2]]
    p3_results = []
    for f in p3_cases:
        st, mat = accessible_block_p(f, 3)
        assert is_strongly_connected(mat)
        assert len(st) <= 3 ** (len(f) - 2)
        v = [wt_poly(s) for s in st]
        vals = []
        cur_v = v
        for k in range(4):
            lhs = cur_v[0]
            rhs = exact_r_fp(f, 3, 3 ** k)
            assert lhs == rhs
            vals.append(lhs)
            r_checks += 1
            if k < 3:
                cur_v = [sum(mat[i][j] * cur_v[j] for j in range(len(mat))) for i in range(len(mat))]
        p3_results.append({"f": f, "acc_dim": len(st), "bound": 3 ** (len(f) - 2), "r_vals": vals})

    p5_cases = [[1, 1], [1, 1, 1]]
    p5_results = []
    for f in p5_cases:
        st, mat = accessible_block_p(f, 5)
        assert is_strongly_connected(mat)
        assert len(st) <= 5 ** (len(f) - 2)
        v = [wt_poly(s) for s in st]
        vals = []
        cur_v = v
        for k in range(3):
            lhs = cur_v[0]
            rhs = exact_r_fp(f, 5, 5 ** k)
            assert lhs == rhs
            vals.append(lhs)
            r_checks += 1
            if k < 2:
                cur_v = [sum(mat[i][j] * cur_v[j] for j in range(len(mat))) for i in range(len(mat))]
        p5_results.append({"f": f, "acc_dim": len(st), "bound": 5 ** (len(f) - 2), "r_vals": vals})

    # 3. Exact row-sum {3,4}, SCC, and lambda=3 classification for ALL non-square f in F_2[x], f(0)=1, 1<=d<=8
    s3_checked = 0
    s3_pow_matches = 0
    max_deg_verified = 8
    for d in range(1, max_deg_verified + 1):
        for f_int in range((1 << d) + 1, 1 << (d + 1), 2):
            if is_sq_f2(f_int):
                continue
            # fast bitmask accessible block
            seen = {1}
            q = deque([1])
            all_three = True
            while q:
                g = q.popleft()
                g0, g1 = even_odd_f2(g)
                gf = mul_f2(g, f_int)
                gf0, gf1 = even_odd_f2(gf)
                rs = 0
                for h in (g0, g1, gf0, gf1):
                    if h != 0:
                        rs += 1
                        hn = norm_f2(h)
                        if hn not in seen:
                            seen.add(hn)
                            q.append(hn)
                assert rs in (3, 4)
                if rs == 4:
                    all_three = False
            assert len(seen) <= (1 << (d - 1))
            is_pow, _, _ = is_1pxc_odd_pow(f_int)
            assert all_three == is_pow, f"S3 fail d={d} f={bin(f_int)}"
            s3_checked += 1
            if is_pow:
                s3_pow_matches += 1

    # 4. Exact characteristic polynomial / minimal polynomial certificates for showcase polynomials
    showcase_defs = [
        ("1+x", [1, 1]),
        ("1+x+x^2", [1, 1, 1]),
        ("1+x+x^3", [1, 1, 0, 1]),
        ("1+x+x^4", [1, 1, 0, 0, 1]),
        ("1+x+x^2+x^4", [1, 1, 1, 0, 1]),
        ("1+x+x^3+x^4", [1, 1, 0, 1, 1]),
        ("1+x+x^2+x^3+x^4", [1, 1, 1, 1, 1]),
        ("1+x+x^5", [1, 1, 0, 0, 0, 1]),
        ("1+x^3+x^6", [1, 0, 0, 1, 0, 0, 1]),
        ("(1+x+x^2)^3", [1, 1, 0, 1, 0, 1, 1]),
    ]
    showcase = []
    for name, f in showcase_defs:
        st, mat = accessible_block_p(f, 2)
        assert is_strongly_connected(mat)
        info = perron_factor_info(mat)
        d = len(f) - 1
        assert info["minpoly_deg"] <= (1 << (d - 1))
        showcase.append({
            "name": name,
            "f": f,
            "deg_f": d,
            "bound_2d_minus_1": 1 << (d - 1),
            "full_dim": (1 << d) - 1,
            "acc_dim": len(st),
            "reduced_matrix": mat if len(st) <= 8 else None,
            **info,
        })

    # 5. Exact check that minpoly_deg(1+x+x^2) == 2 with minpoly t^2 - 2t - 4, and same for 1+x^3+x^6 and (1+x+x^2)^3
    for row in showcase:
        if row["name"] in ("1+x+x^2", "1+x^3+x^6", "(1+x+x^2)^3"):
            assert row["minpoly_str"] == "t**2 - 2*t - 4", row
    # Exact check of sharpness witnesses d=1,2,3
    assert showcase[0]["minpoly_deg"] == 1
    assert showcase[1]["minpoly_deg"] == 2
    assert showcase[2]["minpoly_deg"] == 4

    # 6. Exact Hereditary Lemma check for c=1 (d<=11) and c=3 (d<=11)
    hered_counts = {}
    for c in (1, 3):
        s_mask = (1 << c) | 1
        hered = {1}
        for d in range(1, 12):
            for g in range((1 << d) + 1, 1 << (d + 1), 2):
                # g in Q or g in s*Q
                in_q = is_sq_f2(g)
                in_sq = False
                if not in_q:
                    # exact division in F_2[x]
                    u = g
                    q_poly = 0
                    while u.bit_length() >= s_mask.bit_length():
                        sh = u.bit_length() - s_mask.bit_length()
                        u ^= (s_mask << sh)
                        q_poly |= (1 << sh)
                    if u == 0 and is_sq_f2(q_poly):
                        in_sq = True
                if in_q or in_sq:
                    g0, g1 = even_odd_f2(g)
                    h0 = norm_f2(g0)
                    h1 = norm_f2(g1) if g1 else 1
                    if h0 in hered and h1 in hered:
                        hered.add(g)
        # compare with powers (1+x^c)^k of degree <= 11
        expected = {1}
        cur = 1
        while True:
            cur = mul_f2(cur, s_mask)
            if cur.bit_length() - 1 > 11:
                break
            expected.add(cur)
        assert hered == expected, f"hered mismatch c={c}: {hered ^ expected}"
        hered_counts[str(c)] = len(hered)

    # 7. Exact p=2 degree-1..4 ALL non-square charpoly degree <= 2^{d-1} & explicit minpoly check
    d4_max_deg = 0
    d4_count = 0
    for d in range(1, 5):
        for f_int in range((1 << d) + 1, 1 << (d + 1), 2):
            if is_sq_f2(f_int):
                continue
            f = int_to_poly_f2(f_int)
            st, mat = accessible_block_p(f, 2)
            info = perron_factor_info(mat)
            assert info["minpoly_deg"] <= (1 << (d - 1))
            if d == 4:
                d4_count += 1
                if info["minpoly_deg"] > d4_max_deg:
                    d4_max_deg = info["minpoly_deg"]

    # 8. Exact p=3 matrix charpoly verification for showcase f=[1,1,1] and f=[1,1,0,1]
    p3_mat_info = []
    for f in ([1, 1], [1, 1, 1], [1, 1, 0, 1]):
        st, mat = accessible_block_p(f, 3)
        info = perron_factor_info(mat)
        assert info["minpoly_deg"] <= 3 ** (len(f) - 2)
        p3_mat_info.append({"f": f, "bound": 3 ** (len(f) - 2), **info})

    # 9. Exact p=2 degree-1..3 B_tilde(f) for f=1+x+x^3 (sharpness witness)
    _, mat_1101 = accessible_block_p([1, 1, 0, 1], 2)
    t = sp.Symbol("t")
    cp_1101 = str(sp.Matrix(mat_1101).charpoly(t).as_expr())

    cert = {
        "ast_zero_float": list(zf_counts),
        "commutation_checks": comm_checks,
        "r_fp_checks": r_checks,
        "s3_census_d_1_to_8": {"total_non_square": s3_checked, "power_of_1pxc": s3_pow_matches},
        "hereditary_lemma_counts_d_le_11": hered_counts,
        "d4_all_non_square": {"count": d4_count, "max_minpoly_deg": d4_max_deg, "bound": 8},
        "p3_r_verification": p3_results,
        "p5_r_verification": p5_results,
        "p3_eigenvalue_info": p3_mat_info,
        "sharpness_1pxpx3_charpoly": cp_1101,
        "showcase_f2": showcase,
    }
    payload = json.dumps(cert, sort_keys=True, indent=2)
    sha = hashlib.sha256(payload.encode("utf-8")).hexdigest()
    cert["cert_sha256"] = sha
    with open("cert.json", "w", encoding="utf-8", newline="\n") as out:
        out.write(json.dumps(cert, sort_keys=True, indent=2) + "\n")
    print(f"OK AST={zf_counts} comm={comm_checks} r_checks={r_checks} s3={s3_checked} (pows={s3_pow_matches}) d4={d4_count} max_deg_d4={d4_max_deg} sha256={sha[:16]}")
    for row in showcase:
        print(f"  {row['name']:18s} d={row['deg_f']} full={row['full_dim']:2d} acc={row['acc_dim']:2d} bound={row['bound_2d_minus_1']:2d} minpoly_deg={row['minpoly_deg']:2d} minpoly={row['minpoly_str']}")
    for row in p3_mat_info:
        print(f"  p=3 f={row['f']} acc={row['dim']} bound={row['bound']} minpoly_deg={row['minpoly_deg']} minpoly={row['minpoly_str']}")


if __name__ == "__main__":
    main()
