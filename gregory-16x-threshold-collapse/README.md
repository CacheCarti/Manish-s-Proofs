# 16× and 4× Threshold Collapse for Harmonic-Weighted Gregory Constants $B(M)$

**Author:** Manish Kumbham (New York University, `mk9654@stern.nyu.edu`)

Unconditional $2$-adic collapse reducing Leibtag et al.'s (October 2026, `arXiv:2610.27799`) irrationality threshold $M \ge 7{,}165$ for $B(M) = \sum_{n=0}^{\infty} \frac{O_n}{2n+1}(-1/(M-1))^n$ down to:
- **$M \ge 468$** for **$4 \mid M$** (`16×` collapse — **1,675** new irrational constants),
- **$M \ge 1{,}818$** for **$2 \parallel M$** (`4×` collapse — **1,337** new irrational constants),

establishing **3,012 brand-new rigorously proven irrational constants** below $M = 7{,}165$.

## Repository Layout

- [`paper/Gregory_16x_Threshold_Collapse.tex`](./paper/Gregory_16x_Threshold_Collapse.tex) — AMS-article manuscript covering Pillars 1–3 ($c_{n,r}$ and $\beta_j$ closed forms, exact $16^n / 4^n$ cancellation, and cubic root bracketing).
- [`lean/`](./lean/) — Companion Lean `v4.37.0` formalization (`FoldGregory16x.lean`, zero Mathlib dependencies, 0 `sorry`, standard axioms only).
- [`scripts/verify_gregory_16x.py`](./scripts/verify_gregory_16x.py) — Self-contained `python-flint` + `sympy` + 80-digit `arb` verification suite.

## Running Verification

```bash
pip install python-flint sympy
python scripts/verify_gregory_16x.py

cd lean
lake build
```
