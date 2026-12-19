# willson-matrix-spectral-bounds

Exact quotient reduction, universal spectral degree bounds, and sharp extremal classification for Willson transfer matrices over $\mathbb{F}_p[x]$, resolving Garbe (2013, arXiv:1304.4635v1) Conjecture 3.12 unconditionally for all primes $p \ge 2$ and all degrees $d \ge 1$, and proving $3 \le \lambda_2(f) \le 4$ with the exact equality classification $\lambda_2(f) = 3 \iff f$ is similar to $1 + x$.

Author: Lluis Eriksson (2026).

## Main Results

- **Theorem 3.3 (Universal $p^{d-1}$ quotient reduction):** For every prime $p \ge 2$ and $f \in \mathbb{F}_p[x]$ of degree $d \ge 1$ with $f(0) \neq 0$, the fiber-constant subspace induced by $g(x) \mapsto c x^s g(x)$ lumps the $(p^d - 1) \times (p^d - 1)$ Willson transfer matrix $B_p(f)$ to a $p^{d-1} \times p^{d-1}$ integer matrix $\widetilde{B}_p(f)$ (and irreducible accessible block $\widetilde{A}$ of size $|X_1(f)| \le p^{d-1}$) preserving $r_{f,p}(p^k)$ exactly and having the same spectral radius $\lambda_p(f)$.
- **Theorem 3.4 (Unconditional degree bound):** $\deg_{\mathbb{Q}}(\lambda_p(f)) \le |X_1(f)| \le p^{d-1}$ for all $p \ge 2$ and $d \ge 1$, sharp at $p = 2$ for $d = 1, 2, 3$ (degrees $1, 2, 4$).
- **Theorem 4.3 (Lower bound and $\lambda_2(f) = 3$ classification):** For every non-constant $f \in \mathbb{F}_2[x]$ with $f(0) = 1$, $3 \le \lambda_2(f) \le 4$, and $\lambda_2(f) = 3$ if and only if $f(x) = (1 + x^{2^a c})^{2k+1}$ for integers $a, k \ge 0$ and odd $c \ge 1$.
- **Corollary 4.4:** $\lambda_p(f) \le p^2$ and $\lambda_p(1+x) = p(p+1)/2$ for all primes $p \ge 2$.

## Verification Layers

- `verify_zero_float.py`: exact integer/rational and SymPy verification (AST zero-float counts `(0, 0, 0)`), outputting `cert.json`.
- `hp_check.py`: 60-dps `mpmath` high-precision numerical cross-check of Perron roots (does not prove exactness), outputting `hp_cert.json`.
- `tests/test_willson.py`: 8 independent checks executed with `pytest -W error`.
- `lean/WillsonBounds.lean`: 34 pure-`Init` Lean 4.36.0 declarations (`warningAsError = true`, zero Mathlib, zero `sorry`, zero `axiom`, zero `native_decide`, verified with `leanchecker --fresh WillsonBounds`, axioms contained in `{propext, Classical.choice, Quot.sound}`).
- `check_tex_parity.py`: verifies table cells and Lean declarations in `paper/main.tex` against `cert.json`, `hp_cert.json`, and `lean/WillsonBounds.lean`.
- `SHA256SUMS`: LF-normalized checksums verified in CI.

## Quick Start

```bash
python3 verify_zero_float.py
python3 hp_check.py
python3 -m pytest -W error -v
python3 check_tex_parity.py
sha256sum -c SHA256SUMS
cd lean && lake build && lake env leanchecker --fresh WillsonBounds
```
