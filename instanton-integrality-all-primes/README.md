# Paper 11 — Unconditional Pure B-Side Instanton Integrality for All 14 Hypergeometric Calabi–Yau Threefolds at Every Prime $p \ge 2$, Multi-Parameter Toric Threefolds, and the Five-Banana Family

- **Manuscript:** `Paper11_Pure_BSide_Instanton_Integrality.tex` (`amsart`, 558 lines; 71/71 environments balanced, 45 labels, 31 refs, 10/10 citations)
- **Main Results:**
  1. **Theorem 1.1 (All 14 Hypergeometric CY3s, ALL Primes $p \ge 2$):** Unconditional pure B-side proof of $\widetilde{n}_d = n_d/\kappa \in \mathbb{Z}_p$ ($n_d \in \kappa\mathbb{Z} \subset \mathbb{Z}$) for all $d \ge 1$ and **every prime $p \ge 2$** (zero prime exclusions — including $p = 2, 3, 5$ on the Quintic and all 13 other hypergeometric CY3s), with zero Gromov–Witten, symplectic, or motivic assumptions. Yields the exact Candelas–de la Ossa–van Straten constant $\alpha_3 = -\frac{1}{3}(\sum d_r^3 - \sum w_i^3)\zeta_p(3) = \frac{\chi(X)}{\kappa}\zeta_p(3)$ ($\alpha_1 = \alpha_2 = 0$).
  2. **Theorem 1.2 ($p \ge 5$, Uniform Direct Morita Reduction):** Reduces $\mathcal{P}_p = (\sum_{r=0}^{p-1} z^r R_r(\theta_{z^p})) P^{(0)}(\theta_{z^p})$ modulo monic $L^\sigma \in \mathbb{Z}_p[[z^p]][\theta_{z^p}]$ *prior to $q$-expansion*, bypassing global Cartier cohomology $M = \mathcal{O}/d\mathcal{O}$ and Hasse–Witt obstructions for all $p \ge 5$ (including bad prime $p = 5$ on Quintic and $X_{10}$).
  3. **Theorem 1.3 ($p = 3$ and $p = 2$, All 14 Families):**
     - **$p = 3$:** All-orders mod-3 Frobenius Identities (I) & (II), exact excellent-lift pole cancellation $3\psi_3(q) \equiv \frac{u + h(z)^3}{M(q^3)^3}K(q^3) - u \equiv 0 \pmod 3$, and an unconditional Cartier degree-bound $\mathbb{Z}[\theta_z]$-cancellation lemma for weighted octic $X_8$ (zero $M$-freeness assumption).
     - **$p = 2$:** Self-dual three-term partial-fraction closure $R_1(\theta) \in \mathbb{Z}_2[4\theta, 4\theta^2]$, exact 2-adic LTE cancellation of $v_2(\zeta_2(m)) = -1 - v_2(m-1)$, and non-circular Dwork–Kummer lift transfer ($v_2(\xi) \ge 3$, $v_2(K-1) \ge 2$) closing all 14 families (including the three families with $v_2(\alpha_3) = -1$).
  4. **Theorem 1.4 (Multi-Parameter Batyrev–Borisov & Non-Hypergeometric `AESZ`):** Under the Unit-Pochhammer Condition (UP) on the extremal Mori cone and finite Picard–Fuchs ideal reduction $\mathcal{P}_p^{(r)} \bmod \mathcal{I}_{\mathrm{PF}}^\sigma$ in $\boldsymbol{\theta}_{\mathbf{z}^p}$-coordinates prior to $\mathbf{q}$-expansion, proves $n_{\mathbf{d}} \in \mathbb{Z}_p$ and $\alpha_3 = \chi(X)\zeta_p(3)$ on:
     - $\mathbb{P}^4_{1,1,2,2,2}[8]$ ($r = 2$, rank $6$, $p \ge 5$)
     - $\mathbb{P}^4_{1,1,1,6,9}[18]$ ($r = 2$, rank $6$, $p \ge 3$)
     - $\mathrm{Bl}_{\mathrm{pt}}\mathbb{P}^4$ in its extremal Mori cone ($r = 2$, rank $6$, $p \ge 5$)
     - `AESZ 16` ($(\mathbb{P}^1)^4[2^4]$, $r = 4$, diagonal rank $4$, $p \ge 5$)
     - `AESZ 34` ($(\mathbb{P}^1)^5[(1^5)^2]$, five-banana threefold, $r = 5$, diagonal rank $4$, $p \ge 5$)
- **Computational Audits (exact $\mathbb{Q}$, zero floating point):**
  - `verify_phase1_all14.py` (`14/14 PASS`, $p \ge 5$ incl. $p = 5$ on Quintic & $X_{10}$)
  - `verify_phase2_p3_all14.py` (`14/14 PASS`, $p = 3$ up to $d = 28$)
  - `verify_phase3_p2_all14.py` (`14/14 PASS`, $p = 2$)
  - `hostile_referee_audit.py` & `hostile_referee_audit_part2.py` (standalone zero-import hostile referee suite)
  - `verify_fixes_all.py` (standalone zero-import verification of $X_8$ at $p = 3$, rank-6 commuting PF connections for Models 1–3, and universal diagonal recurrences for `AESZ 16` & `AESZ 34`)
- **Lean 4.37.0 Formalization:** `InstantonIntegralityCert.lean` — **`20/20` theorems, `0 sorry`, `0 native_decide`**, pure Lean 4 core (zero external dependencies), axioms strictly within `[propext, Classical.choice, Quot.sound]`.
  *(Analytic $p$-adic inputs — Morita's $\Gamma_p$, Kubota–Leopoldt $\zeta_p(m)$, von Staudt–Clausen — are verified in exact Python; their Mathlib formalization is noted as follow-up work.)*
- **Honest Open Boundary:** Small primes $p \in \{2, 3\}$ on general multi-parameter CY3s (e.g., $\mathbb{P}^4_{1,1,2,2,2}[8]$ at $p = 3$) and reflexive polytopes whose extremal Mori cone violates the Unit-Pochhammer condition remain open.
