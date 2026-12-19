import json
from verify_zero_float import (
    accessible_block_p,
    assert_zero_float,
    build_reduced_p,
    exact_r_fp,
    int_to_poly_f2,
    is_1pxc_odd_pow,
    is_sq_f2,
    is_strongly_connected,
    mul_f2,
    perron_factor_info,
    wt_poly,
)
import sympy as sp


def test_ast_zero_float():
    assert assert_zero_float("verify_zero_float.py") == (0, 0, 0)


def test_cert_exists_and_matches():
    with open("cert.json", "r", encoding="utf-8") as _fh:
        cert = json.load(_fh)
    assert cert["ast_zero_float"] == [0, 0, 0]
    assert cert["s3_census_d_1_to_8"] == {"total_non_square": 240, "power_of_1pxc": 7}
    assert cert["d4_all_non_square"] == {"count": 6, "max_minpoly_deg": 7, "bound": 8}


def test_quotient_dim_and_r_values_p2():
    for f_int, ks in [(0b11, 6), (0b111, 6), (0b1011, 5), (0b1101, 5), (0b10011, 5), (0b11011, 5)]:
        f = int_to_poly_f2(f_int)
        st_full, mat_full = build_reduced_p(f, 2)
        d = len(f) - 1
        assert len(st_full) == 2 ** (d - 1)
        v_full = [wt_poly(s) for s in st_full]
        cur = v_full
        for k in range(ks):
            assert cur[0] == exact_r_fp(f, 2, 1 << k)
            cur = [sum(mat_full[i][j] * cur[j] for j in range(len(mat_full))) for i in range(len(mat_full))]


def test_quotient_dim_and_r_values_p3():
    for f in ([1, 1], [1, 1, 1], [1, 2, 1], [1, 2, 0, 1]):
        st_full, mat_full = build_reduced_p(f, 3)
        assert len(st_full) == 3 ** (len(f) - 2)
        v_full = [wt_poly(s) for s in st_full]
        cur = v_full
        for k in range(4):
            assert cur[0] == exact_r_fp(f, 3, 3 ** k)
            cur = [sum(mat_full[i][j] * cur[j] for j in range(len(mat_full))) for i in range(len(mat_full))]


def test_sharpness_witness_1pxpx3():
    st, mat = accessible_block_p([1, 1, 0, 1], 2)
    assert len(st) == 4
    assert is_strongly_connected(mat)
    info = perron_factor_info(mat)
    assert info["minpoly_deg"] == 4
    t = sp.Symbol("t")
    p = sp.Poly(sp.sympify(info["minpoly_str"]), t)
    assert p.is_irreducible
    assert info["minpoly_str"] == "t**4 - 3*t**3 - 2*t**2 + 2*t + 4"


def test_p3_formula_1px():
    for p in (2, 3, 5, 7):
        st, mat = accessible_block_p([1, 1], p)
        assert st == [(1,)]
        assert mat == [[p * (p + 1) // 2]]
        assert exact_r_fp([1, 1], p, p) == p * (p + 1) // 2


def test_s3_row_sums_and_power_classification():
    for d in range(1, 7):
        for f_int in range((1 << d) + 1, 1 << (d + 1), 2):
            if is_sq_f2(f_int):
                continue
            f = int_to_poly_f2(f_int)
            st, mat = accessible_block_p(f, 2)
            assert is_strongly_connected(mat)
            rs = [sum(row) for row in mat]
            assert all(r in (3, 4) for r in rs)
            is_pow, _, _ = is_1pxc_odd_pow(f_int)
            assert (all(r == 3 for r in rs)) == is_pow


def test_similarity_invariance_1pxpx2():
    t = sp.Symbol("t")
    expected = t ** 2 - 2 * t - 4
    for f in ([1, 1, 1], [1, 0, 0, 1, 0, 0, 1], [1, 1, 0, 1, 0, 1, 1]):
        _, mat = accessible_block_p(f, 2)
        info = perron_factor_info(mat)
        assert sp.sympify(info["minpoly_str"]) == expected
        assert info["minpoly_deg"] == 2
