import ZerbiniFOLD.Partition.BellBijection

/-!
# Example 6.2: Small-$N$ Bell-Number and Cantor-Window Checks ($N = 2, 3, 4$)

Verifies the Bell numbers $\mathcal{B}_2 = 2$, $\mathcal{B}_3 = 5$, $\mathcal{B}_4 = 15$,
$\mathcal{B}_5 = 52$ (matching Lemma 6.1 and Table 2 of the manuscript) and checks the
explicit scale exponents at $N = 3$ ($\frac{1}{6}, \frac{1}{3}, \frac{2}{3}$) and $N = 4$
($\frac{1}{16}, \frac{1}{8}, \frac{3}{16}, \frac{1}{4}, \frac{3}{8}, \frac{1}{2}, \frac{3}{4}$).
-/

namespace ZerbiniFOLD

namespace Partition

/-- Stirling numbers of the second kind $S(n, k)$. -/
def stirling2 : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => (k + 1) * stirling2 n (k + 1) + stirling2 n k

/-- Bell number $\mathcal{B}_n = \sum_{k=0}^{n} S(n, k)$. -/
def bellNumber (n : ℕ) : ℕ :=
  (List.range (n + 1)).foldl (fun acc k => acc + stirling2 n k) 0

theorem bell_two : bellNumber 2 = 2 := by decide
theorem bell_three : bellNumber 3 = 5 := by decide
theorem bell_four : bellNumber 4 = 15 := by decide
theorem bell_five : bellNumber 5 = 52 := by decide

/-- Exact $N = 3$ Cantor-window exponents from Example 6.2:
    $\beta_1 = \frac{2}{3}$, $\beta_2 = \frac{1}{3}$, midpoint $\mu = \frac{1}{6}$. -/
theorem ex6_2_N3_exponents :
    baseExp 3 1 = 2 / 3 ∧
    baseExp 3 2 = 1 / 3 ∧
    (baseExp 3 3 + baseExp 3 2) / 2 = 1 / 6 := by
  unfold baseExp
  norm_num

/-- Exact $N = 4$ Cantor-window exponents from Table 2:
    $7$ distinct scales $\frac{3}{4}, \frac{1}{2}, \frac{3}{8}, \frac{1}{4}, \frac{3}{16}, \frac{1}{8}, \frac{1}{16}$. -/
theorem ex6_2_N4_exponents :
    baseExp 4 1 = 3 / 4 ∧
    baseExp 4 2 = 1 / 2 ∧
    (baseExp 4 3 + baseExp 4 2) / 2 = 3 / 8 ∧
    baseExp 4 3 = 1 / 4 ∧
    (baseExp 4 4 + baseExp 4 3) / 2 = 1 / 8 ∧
    ((baseExp 4 4 + baseExp 4 3) / 2 + baseExp 4 3) / 2 = 3 / 16 ∧
    (baseExp 4 4 + (baseExp 4 4 + baseExp 4 3) / 2) / 2 = 1 / 16 := by
  unfold baseExp
  norm_num

end Partition

end ZerbiniFOLD
