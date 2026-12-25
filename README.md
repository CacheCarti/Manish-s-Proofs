# Manish's Proofs

Mathematical manuscripts, Lean 4 formalizations, and high-precision symbolic/numerical verification scripts by **Manish Kumbham** (New York University).

## Available Proofs

| Directory | Topic | Contents |
| :--- | :--- | :--- |
| [`plethysm-snp-disproof/`](./plethysm-snp-disproof/) | **Disproof of the Schur Plethysm SNP Question (Panova–Zhao 2025): $e_{23}[h_4]$, Infinite Family $s_{(b,1^{22})}[s_{(m)}]$, and $e_{33}[s_{(3,1)}]$** | AMS `pdfLaTeX` paper (`Newton_Polytopes_of_Schur_Plethysms_Are_Not_Saturated.tex`), standalone Lean 4.37.0 kernel proof (`PlethysmSNPDisproof.lean`, 0 `sorry`, `score_le_87`, exact coefficient-1 uniqueness for all 6 vertices), and FOLD Hyperplane-Slice verification suite |
| [`polylog-staggered-irrationality/`](./polylog-staggered-irrationality/) | **Flagship Paper 1: Staggered Differentiated-Pole Determinants & New Irrationality Thresholds for $\mathrm{Li}_2, \mathrm{Li}_3$** | Unified publication-ready AMS LaTeX paper (`Paper_Staggered_Polylog_Irrationality.tex`) combining $\mathrm{Li}_2(-2/9)$, $\mathrm{Li}_2(\pm 4/b)$, $\mathrm{Li}_2(\pm 8/b)$, and $\mathrm{Li}_3(1/a)$ ($a \le -23$) with full Lean 4.37 & 120-bit `arb` theorem map |
| [`li2-odd-num-irrational/`](./li2-odd-num-irrational/) | **General Odd-Numerator $\mathbb{Q}_p$-Shift: $\mathrm{Li}_2(-3/b)$ ($b \ge 29$, beats Litsey's $-3/50$!), $+3/b$ ($b \ge 34$), $\pm 5/b$ ($b \ge 151/166$)** | Lean 4.37 kernel proof (`FoldLi2OddNum.lean`, 0 `sorry`, general odd-$p$ theorem) and 120-bit `arb`/`python-flint` verification suite |
| [`li4-staggered-irrational/`](./li4-staggered-irrational/) | **Irrationality of Tetralogarithms $\mathrm{Li}_4(1/a)$ ($a \ge 11{,}800$ & $a \le -15{,}100$)** | Lean 4.37 kernel proof (`FoldLi4Staggered.lean`, 0 `sorry`, 16-potential block dual) and 120-bit `arb`/`python-flint` verification suite |
| [`li3-pow2-irrational/`](./li3-pow2-irrational/) | **Irrationality of $\mathrm{Li}_3(+2/b)$ ($b \ge 641$) & $\mathrm{Li}_3(-2/b)$ ($b \ge 655$)** | Lean 4.37 kernel proof (`FoldLi3Pow2.lean`, 0 `sorry`, $k=3$ $\mathbb{Q}_2$-shift $c_2 \le 149/250$) and 120-bit `arb`/`python-flint` verification suite |
| [`li3-neg-23-irrational/`](./li3-neg-23-irrational/) | **Irrationality of $\mathrm{Li}_3(1/a)$ for Every $a \le -23$ (World Record)** | Standalone Lean 4.37 kernel proof (`FoldLi3Neg23.lean`, 0 `sorry`), 120-bit `arb`/`python-flint` verification suite, and note |
| [`li2-pow2-family-irrational/`](./li2-pow2-family-irrational/) | **Irrationality of $\mathrm{Li}_2(+4/b)$ ($b \ge 77$) & $\mathrm{Li}_2(-4/b)$ ($b \ge 79$) (94 New Irrationals)** | AMS LaTeX paper (`Li2_Pow2_Irrationality.tex`), Lean 4.37 kernel proof (`FoldLi2Pow2.lean`, 0 `sorry`), and 120-bit `arb`/`python-flint` verification suite |
| [`li2-neg-2-over-9-irrational/`](./li2-neg-2-over-9-irrational/) | **Irrationality of $\mathrm{Li}_2(-2/9)$ (Dec 2026 Record)** | AMS LaTeX paper (`Li2_Neg2Over9_Irrationality.tex`), Lean 4.37 kernel proof (`FoldLi2Neg2Over9.lean`, 0 `sorry`), and 120-bit `arb`/`python-flint` verification suite |
| [`gregory-16x-threshold-collapse/`](./gregory-16x-threshold-collapse/) | **16× & 4× Threshold Collapse for Harmonic Gregory Constants $B(M)$ (3,012 New Irrationals)** | AMS LaTeX paper (`Gregory_16x_Threshold_Collapse.tex`), Lean 4.37 kernel proof (`FoldGregory16x.lean`, 0 `sorry`), and 80-digit `arb`/`python-flint` verification suite |
| [`zerbini-all-graph-svmzv/`](./zerbini-all-graph-svmzv/) | **Zerbini's All-Graph svMZV Conjecture (Genus-One Modular Graph Forms)** | LaTeX monograph (`Paper_AllGraph_Zerbini_Conjecture_FOLD.tex`), Lean 4.37 / Mathlib formalization (`ZerbiniFOLD`, 29 files, 5,169 lines, 0 `sorry`), and symbolic/`mpmath` regression suite |
| [`zerbini-all-genus-svmzv/`](./zerbini-all-genus-svmzv/) | **All-Genus Single-Valued MZV Degenerations of Modular Graph Functions (Zerbini / DGP / Kawazumi–Zhang Conjectures, $h \ge 2$)** | AMS LaTeX monograph (`Paper_AllGenus_Zerbini_DGP_Conjecture_FOLD.tex`, 587 lines, 75 KB), standalone Lean 4.37.0 kernel proof (`CertAllGenusZerbini.lean`, 0 `sorry`, Foster sum law, vertex values, 16-component junction contraction, and three-stratum $B_{2,-1}^{\mathrm{total}}$ unification), SymPy symbolic suite, and 30-digit `mpmath` audit |
| [`open-closed-esv-hgesv/`](./open-closed-esv-hgesv/) | **Global One-Loop (`esv`) & All-Genus ($h \ge 2$, `hg-esv`) Open-to-Closed Single-Valued Projections via FOLD** | AMS LaTeX monograph (`Paper_OpenClosed_ESV_HGESV_FOLD.tex`, 514 lines), standalone Lean 4.37.0 kernel proof (`CertOpenClosedESV.lean`, 0 `sorry`, zero-axiom 16-entry $S_3$-Kirchhoff collapse), 30-digit generic-$\tau = 0.3+1.4i$ all-instanton & Gaussian Wick audit (`verify_1loop_esv.py`), and 3-stratum Sunset `hg-esv` suite (`verify_sunset_open_closed.py`) |

## Contact

- **Author:** Manish Kumbham, New York University, New York, NY 10012, USA
- **Email:** `mk9654@stern.nyu.edu`
