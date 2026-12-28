# Unconditional All-Height Resolution of Swisher's Supercongruence Conjectures (A.3) and (D.3) via Overconvergent Morita–Frobenius Crystals

**Author:** Manish Kumbham (New York University, `mk9654@stern.nyu.edu`)

## Contents
- `Paper2_Swisher_A3_D3_Morita_Crystals.tex` — Complete manuscript proving unconditionally for all heights $r \ge 1$:
  - **Swisher (A.3) — Ordinary branch** ($p \equiv 1 \pmod 4$, all $r \ge 1$): $\bmod p^{5r}$, plus the companion $H^{(1,3)}$ congruence for $S_r^{(3)} + S_r$ with $\mu = 1$ pinned algebraically via $S_{3,\mathbb{C}} + S_{1,\mathbb{C}} = 64/\Gamma(\tfrac{1}{4})^4$.
  - **Swisher (A.3) — Supersingular branch** ($p \equiv 3 \pmod 4$, all $p \ge 3$, $r \ge 2$): $\bmod p^{5r-2}$, plus the supersingular companion $H^{(1,3)}$ congruence.
  - **Swisher (D.3) — Full CY5 resolution** ($p \equiv 1 \pmod 6$, all $r \ge 1$): $\bmod p^{6r}$ unconditionally via the direct $5\times 5$ conifold crystal at $z = +1$ ($P_k(\theta) = (\theta^k L_6^{(D.3)})|_{w=1} = -(k+2)\theta^{k+5} + \cdots$), universal shifted-block crystal, and exact multi-level base-$p$ peel contradiction across $q \in \{1, 7, 13\}$ ($\gcd = 560 = 2^4\cdot 5\cdot 7$, $p=7$ verified directly).
- `verify_D3_conifold_and_A3_ss.py` — Exact Python verification of the (D.3) conifold prefactor, shifted-block crystal, determinant nonvanishing across $q \in \{1, 7, 13\}$, and all-height supersingular (A.3) congruences.
- `Swisher_A3_D3_H3_Colab_Verification.ipynb` — Full Google Colab exploration & verification notebook (Gates 1–4, Probes 2A–2D, Tests 3A–35B, including `r=6` mod $5^{30}$ and PSLQ/rational-reconstruction audits).
- `lean/SwisherCert.lean` — Lean 4.37.0 certification (19/19 theorems proved across both papers, `0 sorry`, standard axioms only).

## Verification
```bash
python verify_D3_conifold_and_A3_ss.py
cd lean && lake env lean SwisherCert.lean
```
