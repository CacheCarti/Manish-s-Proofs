# Staggered Differentiated-Pole Determinants, $\mathbb{Q}_2$-Shifts, and New Irrationality Thresholds for $\operatorname{Li}_2$ and $\operatorname{Li}_3$

**Author:** Manish Kumbham (New York University, `mk9654@stern.nyu.edu`)

Unified publication-ready manuscript combining our three unconditional polylogarithm breakthroughs:
1. **$\operatorname{Li}_2(-2/9) \notin \mathbb{Q}$** (improving Litsey's Nov 2026 odd $b \ge 11$ record to $b = 9$, certified margin `-0.106711 < 0`).
2. **$\operatorname{Li}_2(+4/b) \notin \mathbb{Q}$ (odd $b \ge 77$)** and **$\operatorname{Li}_2(-4/b) \notin \mathbb{Q}$ (odd $b \ge 79$)** — **94 brand-new irrational dilogarithms** cutting Litsey's `+4/167` and `-4/177` records by $> 2\times$, plus the general $\mathbb{Q}_2$-shift bound $-v_2(G_m(T)) \le \frac{3e-2}{2}m^2 + O(m\log m)$ ($e \ge 2$) yielding explicit thresholds **$\operatorname{Li}_2(+8/b)$ ($b \ge 651$)** and **$\operatorname{Li}_2(-8/b)$ ($b \ge 893$)**.
3. **$\operatorname{Li}_3(1/a) \notin \mathbb{Q}$ for every integer $a \le -23$** (improving Ruiyi Zhang's Oct 15, 2026 record $a \le -27$ by **4 brand-new irrational trilogarithms**: $-1/26, -1/25, -1/24, -1/23$).

## Files & Companion Formalizations

- **Unified Manuscript:** [`paper/Paper_Staggered_Polylog_Irrationality.tex`](./paper/Paper_Staggered_Polylog_Irrationality.tex) (compile with two passes of `pdflatex`).
- **Lean 4 (`v4.37.0`) Kernel Certificates (0 `sorry`, 0 Mathlib, standard axioms only):**
  - [`../li2-neg-2-over-9-irrational/lean/FoldLi2Neg2Over9.lean`](../li2-neg-2-over-9-irrational/lean/FoldLi2Neg2Over9.lean)
  - [`../li2-pow2-family-irrational/lean/FoldLi2Pow2.lean`](../li2-pow2-family-irrational/lean/FoldLi2Pow2.lean)
  - [`../li3-neg-23-irrational/lean/FoldLi3Neg23.lean`](../li3-neg-23-irrational/lean/FoldLi3Neg23.lean)
- **120-bit `arb` + FLINT Verification Suites:**
  - [`../li2-neg-2-over-9-irrational/scripts/verify_li2_neg2over9.py`](../li2-neg-2-over-9-irrational/scripts/verify_li2_neg2over9.py)
  - [`../li2-pow2-family-irrational/scripts/verify_li2_pow2.py`](../li2-pow2-family-irrational/scripts/verify_li2_pow2.py)
  - [`../li3-neg-23-irrational/scripts/verify_li3_neg23.py`](../li3-neg-23-irrational/scripts/verify_li3_neg23.py)
