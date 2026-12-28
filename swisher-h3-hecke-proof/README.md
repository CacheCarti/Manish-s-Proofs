# Complete All-Height Proof of Swisher's Supercongruence (H.3) and 13 CM Points on $X_0(6)$

**Author:** Manish Kumbham (New York University, `mk9654@stern.nyu.edu`)

## Main Result (`Paper1_Swisher_H3_Complete_AllHeight.tex`, v2)

- **Swisher's Conjecture (H.3) — Ordinary Branch ($p \equiv 1 \pmod 4$, all $r \ge 1$):**
  $$\sum_{k=0}^{(p^r - 1)/2} \frac{\left(\tfrac{1}{2}\right)_k^3}{k!^3} \;\equiv\; -\Gamma_p\!\left(\tfrac{1}{4}\right)^4 \sum_{k=0}^{(p^{r-1} - 1)/2} \frac{\left(\tfrac{1}{2}\right)_k^3}{k!^3} \pmod{p^{3r}}.$$
- **Swisher's Conjecture (H.3) — Supersingular Branch ($p \equiv 3 \pmod 4$, $r \ge 2$):**
  $$\sum_{k=0}^{(p^r - 1)/2} \frac{\left(\tfrac{1}{2}\right)_k^3}{k!^3} \;\equiv\; p^2 \sum_{k=0}^{(p^{r-2} - 1)/2} \frac{\left(\tfrac{1}{2}\right)_k^3}{k!^3} \pmod{p^{3r-1}} \quad (p \ge 7), \qquad \pmod{3^{3r-2}} \quad (p = 3).$$
- **Whipple Lift Toward (A.3):** Exact 10-line ${}_3F_2(1)$ rational-product proof of $T_r \equiv -\Gamma_p(\frac{1}{4})^4 T_{r-1} \pmod{p^{4r}}$ and $W_r \equiv -p\Gamma_p(\frac{1}{4})^4 W_{r-1} \pmod{p^{5r}}$ with $O(p^{8r})$ tail.
- **All 13 Rational CM Points on $X_0(6)$:** Ordinary ($\bmod p^{3r}$) and supersingular ($\bmod p^{3r-1}$) all-height supercongruences for Domb ($t_0 \in \{\frac{1}{16}, \frac{1}{4}, -\frac{1}{2}, \frac{1}{8}, -\frac{1}{8}\}$), Apéry $\zeta(3)$ ($t_0 \in \{+1, -1\}$), and Almkvist–Zudilin ($t_0 \in \{\frac{1}{3}, \frac{1}{27}, \frac{1}{9}, -1, -\frac{1}{81}, -\frac{1}{9}\}$), including the class-number-2 ($D=6$) non-principal split-prime unit root $u^2 - (2a^2-2p)u + p^2 = 0$ ($2p = a^2 + 6b^2$) for Domb $t_0 = -\frac{1}{8}$ and AZ $t_0 = -\frac{1}{9}$ at $p \equiv 5, 11 \pmod{24}$.

## Verification & Formalization
- `verify_H3_complete_proof.py` (FLINT/Python): verifies Hecke polynomiality, Theorem 1.2, and (H.3) across `p = 3, 5, 7, 13, 17, 29` up to $5^{12}$ and $13^9$.
- `verify_Domb_all_height.py` (FLINT/Python): verifies all 5 Domb rational CM points on $X_0(6)/\langle W_3 \rangle$.
- `verify_Apery3_AZ_all_height.py` (FLINT/Python): verifies Apéry $\zeta(3)$ and all 6 Almkvist–Zudilin rational CM points on $X_0(6)/\langle W_6 \rangle$ and $X_0(6)/\langle W_2 \rangle$.
- `lean/SwisherCert.lean`: Lean 4.37.0 certification (19/19 theorems proved across both papers, `0 sorry`, standard axioms only).
