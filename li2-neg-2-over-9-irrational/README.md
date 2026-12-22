# Irrationality of $\operatorname{Li}_2(-2/9)$ via Staggered Double-Pole Determinants

**Author:** Manish Kumbham (New York University, `mk9654@stern.nyu.edu`)

Unconditional proof that $\operatorname{Li}_2(-2/9) \notin \mathbb{Q}$, improving the December 14, 2026 threshold of Litsey ($\operatorname{Li}_2(-2/b) \notin \mathbb{Q}$ for odd $b \ge 11$) to $b = 9$.

## Repository Layout

- [`paper/Li2_Neg2Over9_Irrationality.tex`](./paper/Li2_Neg2Over9_Irrationality.tex) — AMS-article manuscript detailing the staggered double-pole matrix $w(r) = \binom{r-1}{6Q}\binom{r-1}{8Q}$, Hybrid Sommerfeld–Watson $\mathsf{V}$-contour Cauchy–Binet dual bound ($D_{\mathrm{dual}} \le -4.137289$), all-prime Theorems A–D ($C_{29} \ge -4.121348$), and prime-power nonvanishing.
- [`lean/`](./lean/) — Companion Lean `v4.37.0` formalization (`FoldLi2Neg2Over9.lean`, zero Mathlib dependencies, 0 `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` only).
- [`scripts/verify_li2_neg2over9.py`](./scripts/verify_li2_neg2over9.py) — Self-contained `python-flint` + `arb` (120-bit) verification suite certifying all four proof pillars (`margin <= -0.015942 < 0`) and all five Lean rational enclosures.

## Running Verification

```bash
pip install python-flint numpy scipy
python scripts/verify_li2_neg2over9.py

cd lean
lake build
```
