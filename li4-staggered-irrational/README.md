# Irrationality of Tetralogarithms $\operatorname{Li}_4(1/a)$ for $a \ge 11{,}800$ and $a \le -15{,}100$

**Author:** Manish Kumbham (New York University, `mk9654@stern.nyu.edu`)

Unconditional proof via staggered quadruple-pole determinants ($w(r) = \prod_{t=1}^4 \binom{r-1}{g_t}$ at $\gamma = (1/10, 3/20, 1/5, 1/4)$, $S = 7/10$) on block-split index sets $I=\{1,\dots,m\}, J=\{m+1,\dots,2m\}$ that:
- **$\operatorname{Li}_4(1/a) \notin \mathbb{Q}$ for every integer $a \ge 11{,}800$** (certified margin `-0.007029 < 0`), and
- **$\operatorname{Li}_4(1/a) \notin \mathbb{Q}$ for every integer $a \le -15{,}100$** (certified margin `-0.003827 < 0`).

## Contents
- [`lean/FoldLi4Staggered.lean`](./lean/FoldLi4Staggered.lean) — Lean `v4.37.0` kernel certificate (0 `sorry`, 0 Mathlib, standard axioms only: Theorem A $k=4$ elementary-divisor sum, Theorem B, all 16 asymmetric block dual potentials, endpoint margins, and ray-slope monotonicity).
- [`scripts/verify_li4_staggered.py`](./scripts/verify_li4_staggered.py) — Standalone `python-flint` + 120-bit `arb` verification suite (5,876 rational breakpoints, `C_PNT <= 6.367419`).

## Running Verification
```bash
pip install python-flint numpy scipy
python scripts/verify_li4_staggered.py

cd lean
lake build
```
