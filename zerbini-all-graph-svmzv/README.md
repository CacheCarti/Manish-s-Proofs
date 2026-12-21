# Proof of Zerbini's All-Graph svMZV Conjecture via FOLD

**Author:** Manish Kumbham (New York University, `mk9654@stern.nyu.edu`)

This directory contains the manuscript, companion Lean 4 formalization, and symbolic/arbitrary-precision regression scripts for:

> *Single-Valued Multiple Zeta Values in the Cusp Laurent Polynomials of Genus-One Modular Graph Forms in the Strict Power-Counting Class*

We prove the cusp Laurent-polynomial ($d_{0,0}^{(k)}$) part of Zerbini's conjecture (and D'Hoker–Green–Gürdoğan–Vanhove §6.1) for every balanced genus-one Modular Graph Form $C_\Gamma(\tau)$ satisfying the strict power-counting condition $\sum_{e\in E(\gamma)}(a_e+b_e) > 2h(\gamma)$ (a class containing all ordinary Modular Graph Functions): every coefficient $c_k$ of the cusp Laurent polynomial $L(C_\Gamma; T)$ ($T = \pi \operatorname{Im}\tau \to \infty$) belongs to Brown's $\mathbb{Q}$-algebra $\mathbb{Q}[\zeta^{\mathrm{sv}}]$ of single-valued multiple zeta values (admitting a representation using single-valued MZVs alone, without $\zeta(2)$), with exponentially small error $O_\Gamma(e^{-cT})$ uniformly in $\operatorname{Re}\tau$, together with the filtered weight bound $c_k \in \sum_{w \le A-k}\mathbb{Q}[\zeta^{\mathrm{sv}}]_w$, strict homogeneity $c_k \in \mathbb{Q}[\zeta^{\mathrm{sv}}]_{A-k}$ for all-mixed graphs, and a noncanonical motivic lift into the coaction-stable ambient algebra $\mathcal{P}^{\mathfrak{m},\mathrm{sv}}(\mathsf{MT}(\mathbb{Z}))$.

## Repository Layout

- [`paper/Paper_AllGraph_Zerbini_Conjecture_FOLD.tex`](./paper/Paper_AllGraph_Zerbini_Conjecture_FOLD.tex) — Full LaTeX monograph (AMS article format; compile with two passes of `pdflatex` for TOC and tables).
- [`lean/`](./lean/) — Companion Lean 4.37 / Mathlib formalization (`ZerbiniFOLD`: 29 files, 5,169 lines, 0 `sorry`, 0 global axioms). See [`lean/README.md`](./lean/README.md) for build instructions, module map, and explicit external interface boundaries.
- [`scripts/`](./scripts/) — Symbolic (`sympy`) and arbitrary-precision (`mpmath`, 25–65 digits) regression checks cited in Section 8.2 of the manuscript.

## Running the Python Verification Scripts

```bash
pip install sympy mpmath numpy
python scripts/verify_zerbini_theorems.py
python scripts/phase6_staggered_v3_test.py
python scripts/phase10_fibration_and_collision_check.py
```

## Building the Lean 4 Formalization

Requires Lean `v4.37.0` (automatically selected via `lean/lean-toolchain`):

```bash
cd lean
lake exe cache get
lake build ZerbiniFOLD
```
