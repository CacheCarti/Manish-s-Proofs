# `fold-toolkit` — Additive FOLD Engines 12–15

Zero-dependency (pure Python 3.11+ stdlib) reusable modules extracted from the referee-proof Swisher `(H.3)`, `(A.3)`, and `(D.3)` manuscripts. **Strictly additive**: does not modify any existing `dmoen-core` or `fold-*` script.

| Module | FOLD Engine | Purpose |
| :--- | :--- | :--- |
| `fold_dual.py` | **Engine 12 (`FOLD-DUAL`)** | Exact rational Lagrange bilinear concomitant `J(t=0)`, formal adjointness, canonical MUM duality checks, and `2×2` isotropic-line / `GSp₂g` / `GOₙ` block analysis. |
| `fold_conifold.py` | **Engine 13 (`FOLD-CONIFOLD`)** | Pole-free `Pₖ(θ) = (θᵏ Lₙ)|_{w=1}` conifold crystal builder `ℱ_con(1)` for ANY balanced Dwork-invariant hypergeometric operator (including D.3 and all 14 CY3s such as the Quintic!). |
| `fold_peel.py` | **Engine 14 (`FOLD-PEEL`)** | Exact multi-level base-`p` peel & `q`-probe `2×2` determinant / numerator-`gcd` / bad-prime auditor. |
| `fold_cert.py` | **Engine 15 (`FOLD-CERT`)** | Axiom-free Lean 4.37.0 Bézout-witness emitter (eliminating `Nat.gcd` kernel timeouts) + clean-room pdfLaTeX hostile-referee linter. |

## Quick Test
```bash
python fold-toolkit/test_fold_toolkit.py
```
Runs end-to-end checks on **A.3 (`L₅`)**, **D.3 (`L₆`)**, and the **Quintic CY3 (`L₄`)**!
