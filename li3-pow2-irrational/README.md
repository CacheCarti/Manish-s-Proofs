# Irrationality of $\operatorname{Li}_3(+2/b)$ ($b \ge 641$) and $\operatorname{Li}_3(-2/b)$ ($b \ge 655$) via $k = 3$ $\mathbb{Q}_2$-Shift

**Author:** Manish Kumbham (New York University, `mk9654@stern.nyu.edu`)

Unconditional proof via staggered triple-pole parity-separated determinants ($\gamma = (1/5, 3/10, 2/5)$, $S = 9/10$) and exact $k = 3$ $\mathbb{Q}_2$-shift ($c_2(1/5) \le 149/250$) that:
- **$\operatorname{Li}_3(+2/b) \notin \mathbb{Q}$ for every odd integer $b \ge 641$** (certified margin `-0.005002 < 0`), and
- **$\operatorname{Li}_3(-2/b) \notin \mathbb{Q}$ for every odd integer $b \ge 655$** (certified margin `-0.005437 < 0`).

## Contents
- [`lean/FoldLi3Pow2.lean`](./lean/FoldLi3Pow2.lean) — Lean `v4.37.0` kernel certificate (0 `sorry`, 0 Mathlib, standard axioms only: Theorem A, exact SOS `theoremC_k3_q2_shift` proving $c_2 \le 149/250$, Theorem D, endpoint margins, and ray-slope monotonicity).
- [`scripts/verify_li3_pow2.py`](./scripts/verify_li3_pow2.py) — Standalone `python-flint` + 120-bit `arb` verification suite (3,537 rational breakpoints, `C_PNT <= 4.669695`).

## Running Verification
```bash
pip install python-flint numpy
python scripts/verify_li3_pow2.py

cd lean
lake build
```
