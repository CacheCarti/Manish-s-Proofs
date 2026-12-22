# Irrationality of $\operatorname{Li}_2(+4/b)$ ($b \ge 77$) and $\operatorname{Li}_2(-4/b)$ ($b \ge 79$) via General $\mathbb{Q}_2$-Shift Bounds

**Author:** Manish Kumbham (New York University, `mk9654@stern.nyu.edu`)

Unconditional proof that:
- **$\operatorname{Li}_2(+4/b) \notin \mathbb{Q}$ for every odd $b \ge 77$** (improving Litsey's Nov 23, 2026 record $b \ge 167$ by **45 new irrational constants**), and
- **$\operatorname{Li}_2(-4/b) \notin \mathbb{Q}$ for every odd $b \ge 79$** (improving Litsey's Nov 23, 2026 record $b \ge 177$ by **49 new irrational constants**),

establishing **94 brand-new irrational dilogarithms** via our general power-of-$2$ $\mathbb{Q}_2$-shift theorem $c_2(2^e) \le \frac{3e-2}{2}$ ($e \ge 2$).

## Repository Layout

- [`paper/Li2_Pow2_Irrationality.tex`](./paper/Li2_Pow2_Irrationality.tex) — AMS-article manuscript.
- [`lean/FoldLi2Pow2.lean`](./lean/FoldLi2Pow2.lean) — Lean `v4.37.0` kernel certificate (zero Mathlib, 0 `sorry`, standard axioms only).
- [`scripts/verify_li2_pow2.py`](./scripts/verify_li2_pow2.py) — Standalone `python-flint` + `arb` (120-bit) verification suite.

## Running Verification

```bash
pip install python-flint numpy
python scripts/verify_li2_pow2.py

cd lean
lake build
```
