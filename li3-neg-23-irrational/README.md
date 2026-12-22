# Irrationality of $\operatorname{Li}_3(1/a)$ for Every Integer $a \le -23$

**Author:** Manish Kumbham (New York University, `mk9654@stern.nyu.edu`)

Unconditional proof that $\operatorname{Li}_3(1/a) \notin \mathbb{Q}$ for **every integer $a \le -23$**, improving Ruiyi Zhang's October 15, 2026 world record ($a \le -27$, DOI `10.5281/zenodo.23395794`) by **four brand-new irrational trilogarithms**: $\operatorname{Li}_3(-1/26)$, $\operatorname{Li}_3(-1/25)$, $\operatorname{Li}_3(-1/24)$, and $\operatorname{Li}_3(-1/23)$.

## Repository Layout

- [`paper/Li3_Neg23_Irrationality.tex`](./paper/Li3_Neg23_Irrationality.tex) — AMS-article manuscript covering the staggered triple-pole filter $\gamma = (1/4, 7/20, 9/20)$ on block-split sets $I=\{1,\dots,m\}, J=\{m+1,\dots,2m\}$, hybrid real-segment + Sommerfeld–Watson $\mathsf{V}$-contour dual bound ($D_{\mathrm{dual}}(-1/23) \le -5.028235$), exact 8-potential asymmetric block dual across 10,077 breakpoints ($C_{\mathrm{PNT}} \le 4.539312 \implies C(-23) \ge -5.023326$), strict margin `-0.004908 < 0`, and ray-slope monotonicity.
- [`lean/FoldLi3Neg23.lean`](./lean/FoldLi3Neg23.lean) — Lean `v4.37.0` kernel certificate (zero Mathlib, 0 `sorry`, standard axioms only).
- [`scripts/verify_li3_neg23.py`](./scripts/verify_li3_neg23.py) — Standalone `python-flint` + `arb` (120-bit) verification suite.

## Running Verification

```bash
pip install python-flint numpy scipy
python scripts/verify_li3_neg23.py

cd lean
lake build
```
