# General Odd-Numerator $\mathbb{Q}_p$-Shift Irrationality Theorem for $\operatorname{Li}_2(\pm p_0 / b)$

**Author:** Manish Kumbham (New York University, `mk9654@stern.nyu.edu`)

Unconditional proof via staggered double-pole block-split determinants ($\gamma = (5/12, 7/12)$, $S = 1$) and the general odd-prime $\mathbb{Q}_p$-shift bound $-v_p(G_m(T)) \le \frac{3}{2} v_p(p_0) m^2 + O(m\log m)$ that:
- **$\operatorname{Li}_2(-3/b) \notin \mathbb{Q}$ for every $b \ge 29$ ($3 \nmid b$)** — crushing Sean Litsey's Nov 23, 2026 record $\operatorname{Li}_2(-3/50)$ by **14 brand-new irrational dilogarithms** (`-3/29, -3/31, ..., -3/49`)!
- **$\operatorname{Li}_2(+3/b) \notin \mathbb{Q}$ for every $b \ge 34$ ($3 \nmid b$)**
- **$\operatorname{Li}_2(+5/b) \notin \mathbb{Q}$ for every $b \ge 151$ ($5 \nmid b$)** and **$\operatorname{Li}_2(-5/b) \notin \mathbb{Q}$ for every $b \ge 166$ ($5 \nmid b$)**

## Contents
- [`lean/FoldLi2OddNum.lean`](./lean/FoldLi2OddNum.lean) — Lean `v4.37.0` kernel certificate (0 `sorry`, 0 Mathlib, standard axioms only).
- [`scripts/verify_li2_odd_num.py`](./scripts/verify_li2_odd_num.py) — Standalone `python-flint` + 120-bit `arb` verification suite (3,778 rational breakpoints).

## Running Verification
```bash
pip install python-flint numpy
python scripts/verify_li2_odd_num.py

cd lean
lake build
```
