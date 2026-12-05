module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dae San Kim, Hyekyung Kim (Hye Kyung Kim),
   and Taekyun Kim, "Some identities on generalized harmonic numbers and generalized harmonic
   functions", arXiv:2212.14850 (v1), https://arxiv.org/abs/2212.14850.
   Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors or licensors is implied.
   See README.md.
-/

public import Papers.arxiv_2212_14850.BetaDerivatives
public import Papers.arxiv_2212_14850.Preliminaries

/-!
# Low-Order Generalized Harmonic Identities ($r = 2, 3, 4$)

This module establishes the shared derivative-recursion and binomial-inversion helpers together
with the explicit low-order alternating binomial sum identities, binomial inversions, Hurwitz and
Riemann zeta series evaluations, and $r!$-factorial series identities for orders $r = 2, 3, 4$ in
Section 2 of Dae San Kim, Hyekyung Kim, and Taekyun Kim, *Some identities on generalized harmonic
numbers and generalized harmonic functions*, `arXiv:2212.14850v1`
(`main.tex`). Order $r = 5$ is developed in
`Papers.arxiv_2212_14850.OrderFiveIdentities`.

## Main declarations

- **Shared derivative & inversion helpers**:
  `Papers.arxiv_2212_14850.iteratedDeriv_succ_mul_betaSeq`,
  `Papers.arxiv_2212_14850.alternating_sum_eq_div_choose_of_iteratedDeriv`,
  `Papers.arxiv_2212_14850.ringChoose_nat_add_one`,
  `Papers.arxiv_2212_14850.binomial_inversion_div_factorial`,
  `Papers.arxiv_2212_14850.hasSum_of_pointwise_inv_pow`,
  `Papers.arxiv_2212_14850.hasSum_pnat_scaled_of_alternating`.
- **Order $r = 2$**: `Papers.arxiv_2212_14850.alternating_sum_inv_sq_eq_mul_betaSeq`,
  `Papers.arxiv_2212_14850.alternating_sum_inv_sq_eq_div_choose`,
  `Papers.arxiv_2212_14850.alternating_sum_inv_sq_zero_x`,
  `Papers.arxiv_2212_14850.tsum_pnat_harmonic_add_one_div_mul_succ`,
  `Papers.arxiv_2212_14850.alternating_sum_genHarmonicFun_one_div_choose`,
  `Papers.arxiv_2212_14850.alternating_sum_harmonic_div_succ`,
  `Papers.arxiv_2212_14850.tsum_alternating_sum_genHarmonicFun_one_div_choose_eq_hurwitzZetaReal`,
  `Papers.arxiv_2212_14850.tsum_alternating_sum_harmonic_div_succ_eq_pi_sq_div_six`.
- **Orders $r = 3, 4$**: `Papers.arxiv_2212_14850.iteratedDeriv_two_betaSeq_eq_mul_betaSeq`,
  `Papers.arxiv_2212_14850.iteratedDeriv_two_betaSeq_eq_div_choose`,
  `Papers.arxiv_2212_14850.iteratedDeriv_three_betaSeq_eq_mul_betaSeq`,
  `Papers.arxiv_2212_14850.iteratedDeriv_three_betaSeq_eq_div_choose`,
  `Papers.arxiv_2212_14850.genHarmonicFun_order_two_div_choose_eq_alternating_sum`,
  `Papers.arxiv_2212_14850.genHarmonicFun_order_three_div_choose_eq_alternating_sum`,
  `Papers.arxiv_2212_14850.alternating_sum_inv_cube_zero_x`,
  `Papers.arxiv_2212_14850.alternating_sum_inv_pow_four_zero_x`,
  `Papers.arxiv_2212_14850.inv_two_factorial_mul_alternating_sum_order_two`,
  `Papers.arxiv_2212_14850.inv_three_factorial_mul_alternating_sum_order_three`,
  `Papers.arxiv_2212_14850.tsum_pnat_genHarmonic_two_add_harmonic_sq_div_mul_succ`,
  `Papers.arxiv_2212_14850.tsum_pnat_genHarmonic_three_comb_div_mul_succ`.

## Source correspondence

- `main.tex`, Section 2:
  - `\eqref{15}`: `Papers.arxiv_2212_14850.alternating_sum_inv_sq_eq_mul_betaSeq`,
    `Papers.arxiv_2212_14850.alternating_sum_inv_sq_eq_div_choose`.
  - `\eqref{16}` and line 186: `Papers.arxiv_2212_14850.alternating_sum_inv_sq_zero_x`,
    `Papers.arxiv_2212_14850.hasSum_pnat_harmonic_add_one_div_mul_succ`,
    `Papers.arxiv_2212_14850.tsum_pnat_harmonic_add_one_div_mul_succ`.
  - Theorem 2.2 (lines 189–194):
    `Papers.arxiv_2212_14850.alternating_sum_genHarmonicFun_one_div_choose`,
    `Papers.arxiv_2212_14850.alternating_sum_harmonic_div_succ`.
  - Lines 195–199 (zeta series for $r = 2$):
    `Papers.arxiv_2212_14850.hasSum_alternating_sum_genHarmonicFun_one_div_choose`,
  `Papers.arxiv_2212_14850.tsum_alternating_sum_genHarmonicFun_one_div_choose_eq_hurwitzZetaReal`,
    `Papers.arxiv_2212_14850.hasSum_alternating_sum_harmonic_div_succ`,
    `Papers.arxiv_2212_14850.tsum_alternating_sum_harmonic_div_succ_eq_pi_sq_div_six`.
  - `\eqref{17}`–`\eqref{19}` (lines 200–217):
    `Papers.arxiv_2212_14850.iteratedDeriv_two_betaSeq_eq_mul_betaSeq`,
    `Papers.arxiv_2212_14850.iteratedDeriv_two_betaSeq_eq_div_choose`,
    `Papers.arxiv_2212_14850.iteratedDeriv_three_betaSeq_eq_mul_betaSeq`,
    `Papers.arxiv_2212_14850.iteratedDeriv_three_betaSeq_eq_div_choose`,
    `Papers.arxiv_2212_14850.iteratedDeriv_two_betaSeq_eq_sum_zpow`,
    `Papers.arxiv_2212_14850.iteratedDeriv_three_betaSeq_eq_sum_zpow`.
  - Theorem 2.3 (lines 219–236):
    `Papers.arxiv_2212_14850.genHarmonicFun_order_two_div_choose_eq_alternating_sum`,
    `Papers.arxiv_2212_14850.genHarmonicFun_order_three_div_choose_eq_alternating_sum`,
    `Papers.arxiv_2212_14850.alternating_sum_inv_cube_zero_x`,
    `Papers.arxiv_2212_14850.alternating_sum_inv_pow_four_zero_x`.
  - `\eqref{20}`–`\eqref{21}` and lines 243–258 (zeta series for $r = 3, 4$):
    `Papers.arxiv_2212_14850.inv_two_factorial_mul_alternating_sum_order_two`,
    `Papers.arxiv_2212_14850.inv_three_factorial_mul_alternating_sum_order_three`,
    `Papers.arxiv_2212_14850.tsum_alternating_sum_order_two_eq_hurwitzZetaReal`,
    `Papers.arxiv_2212_14850.tsum_alternating_sum_order_two_zero_x_eq_riemannZeta`,
    `Papers.arxiv_2212_14850.tsum_alternating_sum_order_three_eq_hurwitzZetaReal`,
    `Papers.arxiv_2212_14850.tsum_alternating_sum_order_three_zero_x_eq_pi_pow_four_div_ninety`.
  - `\eqref{22}`–`\eqref{23}` and Corollary 2.4 (lines 259–274):
    `Papers.arxiv_2212_14850.tsum_pnat_genHarmonic_two_add_harmonic_sq_div_mul_succ_div_two`,
    `Papers.arxiv_2212_14850.tsum_pnat_genHarmonic_three_comb_div_mul_succ_div_six`,
    `Papers.arxiv_2212_14850.tsum_pnat_genHarmonic_two_add_harmonic_sq_div_mul_succ`,
    `Papers.arxiv_2212_14850.tsum_pnat_genHarmonic_three_comb_div_mul_succ`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_14850

open scoped Nat Topology

/-! ### Shared Factoring Helpers -/

/-- One-step derivative recursion for polynomial multiples of `betaSeq n` on `(-1, ∞)`. -/
theorem iteratedDeriv_succ_mul_betaSeq {k n : ℕ} {P P' : ℝ → ℝ}
    (hEq : ∀ {t : ℝ}, -1 < t → iteratedDeriv k (betaSeq n) t = P t * betaSeq n t)
    (hP : ∀ {t : ℝ}, -1 < t → HasDerivAt P (P' t) t) {x : ℝ} (hx : -1 < x) :
    iteratedDeriv (k + 1) (betaSeq n) x = (P' x - P x * genHarmonicFun n x 1) * betaSeq n x := by
  have hEv : iteratedDeriv k (betaSeq n) =ᶠ[𝓝 x] fun t ↦ P t * betaSeq n t := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    exact hEq ht
  have hmul : HasDerivAt (fun t ↦ P t * betaSeq n t)
      (P' x * betaSeq n x + P x * (-genHarmonicFun n x 1 * betaSeq n x)) x :=
    (hP hx).mul (hasDerivAt_betaSeq n hx)
  rw [iteratedDeriv_succ, hEv.deriv_eq, hmul.deriv]
  ring

/-- Converts a factored expression for `iteratedDeriv r (betaSeq n) x` into an alternating
binomial sum identity divided by `Ring.choose (x + n + 1) n * (x + 1)`. -/
theorem alternating_sum_eq_div_choose_of_iteratedDeriv {n r : ℕ} {P : ℝ → ℝ}
    {x : ℝ} (hx : -1 < x)
    (hderiv : iteratedDeriv r (betaSeq n) x = (-1 : ℝ) ^ r * P x * betaSeq n x) :
    (r ! : ℝ) * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (-1 : ℝ) ^ k / (x + (k : ℝ) + 1) ^ (r + 1) =
      P x / (Ring.choose (x + (n : ℝ) + 1) n * (x + 1)) := by
  have hsum := iteratedDeriv_betaSeq_eq_sum n r hx
  rw [hderiv, betaSeq_eq_one_div_choose n hx] at hsum
  have hsign : (-1 : ℝ) ^ r * (-1 : ℝ) ^ r = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hleft : (r ! : ℝ) * ∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℝ) * (-1 : ℝ) ^ k / (x + (k : ℝ) + 1) ^ (r + 1) =
      (-1 : ℝ) ^ r * ((r ! : ℝ) * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (-1 : ℝ) ^ k * (-1 : ℝ) ^ r / (x + (k : ℝ) + 1) ^ (r + 1)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    calc
      (r ! : ℝ) * ((n.choose k : ℝ) * (-1 : ℝ) ^ k / (x + (k : ℝ) + 1) ^ (r + 1)) =
          (r ! : ℝ) * ((n.choose k : ℝ) * (-1 : ℝ) ^ k * ((-1 : ℝ) ^ r * (-1 : ℝ) ^ r) /
            (x + (k : ℝ) + 1) ^ (r + 1)) := by rw [hsign, mul_one]
      _ = (-1 : ℝ) ^ r * ((r ! : ℝ) * ((n.choose k : ℝ) * (-1 : ℝ) ^ k * (-1 : ℝ) ^ r /
            (x + (k : ℝ) + 1) ^ (r + 1))) := by ring
  rw [hleft, ← hsum]
  calc
    (-1 : ℝ) ^ r * ((-1 : ℝ) ^ r * P x * (1 / (Ring.choose (x + (n : ℝ) + 1) n * (x + 1)))) =
        ((-1 : ℝ) ^ r * (-1 : ℝ) ^ r) * P x / (Ring.choose (x + (n : ℝ) + 1) n * (x + 1)) := by
          ring
    _ = P x / (Ring.choose (x + (n : ℝ) + 1) n * (x + 1)) := by rw [hsign, one_mul]

/-- Evaluation `Ring.choose ((n : ℝ) + 1) n = (n : ℝ) + 1`. -/
theorem ringChoose_nat_add_one (n : ℕ) : Ring.choose ((n : ℝ) + 1) n = (n : ℝ) + 1 := by
  simpa only [zero_add, add_zero, mul_one] using ringChoose_zero_mul_one n

/-- Binomial inversion normalized by `1 / r!` for alternating reciprocal-power sums. -/
theorem binomial_inversion_div_factorial {n r : ℕ} {x : ℝ} (f : ℕ → ℝ)
    (hf : ∀ k : ℕ, (r ! : ℝ) * ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * (-1 : ℝ) ^ j / (x + (j : ℝ) + 1) ^ (r + 1) = f k) :
    (1 / (r ! : ℝ)) * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (-1 : ℝ) ^ k * f k =
      1 / (x + (n : ℝ) + 1) ^ (r + 1) := by
  have hr_ne : (r ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have hinv : 1 / (x + (n : ℝ) + 1) ^ (r + 1) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (-1 : ℝ) ^ k *
          (∑ j ∈ Finset.range (k + 1),
            (k.choose j : ℝ) * (-1 : ℝ) ^ j * (1 / (x + (j : ℝ) + 1) ^ (r + 1))) := by
    refine binomial_inversion_of_eq (a := fun j ↦ 1 / (x + (j : ℝ) + 1) ^ (r + 1))
      (b := fun k ↦ ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * (-1 : ℝ) ^ j * (1 / (x + (j : ℝ) + 1) ^ (r + 1))) fun k _ ↦ rfl
  rw [hinv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hfk : f k = (r ! : ℝ) * ∑ j ∈ Finset.range (k + 1),
      (k.choose j : ℝ) * (-1 : ℝ) ^ j * (1 / (x + (j : ℝ) + 1) ^ (r + 1)) := by
    rw [← hf k]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hfk]
  field_simp [hr_ne]

/-- Pointwise comparison with `hurwitzZetaReal (x + 1) m` for `x > -1` and `m ≥ 2`. -/
theorem hasSum_of_pointwise_inv_pow {x : ℝ} (hx : -1 < x) {m : ℕ} (hm : 2 ≤ m)
    {g : ℕ → ℝ} (hg : ∀ n : ℕ, g n = 1 / (x + (n : ℝ) + 1) ^ m) :
    HasSum g (hurwitzZetaReal (x + 1) m) := by
  refine (hasSum_hurwitzZetaReal (by linarith : 0 < x + 1) hm).congr_fun fun n ↦ ?_
  rw [hg n]
  congr 2
  ring

/-- Derives the scaled and unscaled `ℕ+` series sums from a closed form for the alternating
binomial sum at `x = 0`. -/
theorem hasSum_pnat_scaled_of_alternating {r : ℕ} (c : ℝ) (hc : c ≠ 0) (q : ℕ → ℝ)
    (hq : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (-1 : ℝ) ^ k / ((k : ℝ) + 1) ^ r =
      (1 / c) * (q n / ((n : ℝ) + 1))) :
    HasSum (fun n : ℕ+ ↦ (1 / c) * (q (n : ℕ) / ((n : ℝ) * ((n : ℝ) + 1)))) (r : ℝ) ∧
      HasSum (fun n : ℕ+ ↦ q (n : ℕ) / ((n : ℝ) * ((n : ℝ) + 1))) (c * (r : ℝ)) := by
  have hbase : HasSum (fun n : ℕ+ ↦ (1 / c) * (q (n : ℕ) / ((n : ℝ) * ((n : ℝ) + 1))))
      (r : ℝ) := by
    refine (hasSum_pnat_one_div_mul_alternating_sum_pow r).congr_fun fun n ↦ ?_
    rw [hq (n : ℕ)]
    have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.ne_zero
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hc, hn, hn1]
  refine ⟨hbase, ?_⟩
  refine (hbase.mul_left c).congr_fun fun n ↦ ?_
  field_simp [hc]

/-! ### Order $r = 2$: `\eqref{15}`, `\eqref{16}`, Theorem 2.2, and Zeta Identities -/

/-- Order-$2$ alternating binomial identity for $n \in \mathbb{N}$ and $x > -1$ in terms of
`genHarmonicFun` and `betaSeq`:
$\sum_{k=0}^n \binom{n}{k} \frac{(-1)^k}{(k + x + 1)^2} = H_n(x, 1) F_n(x)$. -/
theorem alternating_sum_inv_sq_eq_mul_betaSeq (n : ℕ) {x : ℝ} (hx : -1 < x) :
    (∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (-1 : ℝ) ^ k / ((k : ℝ) + x + 1) ^ 2) =
      genHarmonicFun n x 1 * betaSeq n x := by
  have h1 := iteratedDeriv_betaSeq_eq_sum n 1 hx
  rw [iteratedDeriv_one, deriv_betaSeq n hx] at h1
  simp only [Nat.factorial_one, Nat.cast_one, one_mul, pow_one] at h1
  have hneg : -(genHarmonicFun n x 1 * betaSeq n x) =
      -(∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (-1 : ℝ) ^ k / ((k : ℝ) + x + 1) ^ 2) := by
    rw [← neg_mul, h1, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [add_comm (k : ℝ) x]
    ring
  linarith

/-- Order-$2$ alternating binomial identity for $n \in \mathbb{N}$ and $x > -1$ in terms of
generalized binomial coefficients:
$\sum_{k=0}^n \binom{n}{k} \frac{(-1)^k}{(k + x + 1)^2} =
\frac{H_n(x, 1)}{\binom{x + n + 1}{n}(x + 1)}$. -/
theorem alternating_sum_inv_sq_eq_div_choose (n : ℕ) {x : ℝ} (hx : -1 < x) :
    (∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (-1 : ℝ) ^ k / ((k : ℝ) + x + 1) ^ 2) =
      genHarmonicFun n x 1 / (Ring.choose (x + (n : ℝ) + 1) n * (x + 1)) := by
  rw [alternating_sum_inv_sq_eq_mul_betaSeq n hx, betaSeq_eq_one_div_choose n hx, mul_one_div]

/-- Specialization of the order-$2$ alternating binomial identity at $x = 0$ for $n \in \mathbb{N}$:
$\sum_{k=0}^n \binom{n}{k} \frac{(-1)^k}{(k + 1)^2} = \frac{1}{n + 1} H_{n + 1}$. -/
theorem alternating_sum_inv_sq_zero_x (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (-1 : ℝ) ^ k / ((k : ℝ) + 1) ^ 2) =
      1 / ((n : ℝ) + 1) * (harmonic (n + 1) : ℝ) := by
  have h := alternating_sum_inv_sq_eq_mul_betaSeq n (by norm_num : (-1 : ℝ) < 0)
  simpa only [add_zero, genHarmonicFun_zero_x_one, betaSeq_zero_x, mul_comm] using h

/-- Convergence of the order-$2$ series $\sum_{n=1}^\infty \frac{H_{n+1}}{n(n+1)} = 2$. -/
theorem hasSum_pnat_harmonic_add_one_div_mul_succ :
    HasSum (fun n : ℕ+ ↦ (harmonic ((n : ℕ) + 1) : ℝ) / ((n : ℝ) * ((n : ℝ) + 1))) 2 := by
  have h := (hasSum_pnat_scaled_of_alternating 1 one_ne_zero
    (fun n ↦ (harmonic (n + 1) : ℝ)) fun n ↦ by
      rw [one_div_one, one_mul, div_eq_mul_one_div, mul_comm _ (1 / ((n : ℝ) + 1))]
      exact alternating_sum_inv_sq_zero_x n).2
  simpa only [one_mul, Nat.cast_ofNat] using h

/-- Summability of $\sum_{n=1}^\infty \frac{H_{n+1}}{n(n+1)}$. -/
theorem summable_pnat_harmonic_add_one_div_mul_succ :
    Summable (fun n : ℕ+ ↦ (harmonic ((n : ℕ) + 1) : ℝ) / ((n : ℝ) * ((n : ℝ) + 1))) :=
  hasSum_pnat_harmonic_add_one_div_mul_succ.summable

/-- Evaluation $\sum_{n=1}^\infty \frac{H_{n+1}}{n(n+1)} = 2$. -/
theorem tsum_pnat_harmonic_add_one_div_mul_succ :
    (∑' n : ℕ+, (harmonic ((n : ℕ) + 1) : ℝ) / ((n : ℝ) * ((n : ℝ) + 1))) = 2 :=
  hasSum_pnat_harmonic_add_one_div_mul_succ.tsum_eq

/-- Binomial inversion identity for $r = 2$, $n \in \mathbb{N}$, and $x > -1$:
$\sum_{k=0}^n \binom{n}{k} (-1)^k \frac{H_k(x, 1)}{\binom{x + k + 1}{k}(x + 1)} =
\frac{1}{(n + x + 1)^2}$. -/
theorem alternating_sum_genHarmonicFun_one_div_choose (n : ℕ) {x : ℝ} (hx : -1 < x) :
    (∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (-1 : ℝ) ^ k *
          (genHarmonicFun k x 1 / (Ring.choose (x + (k : ℝ) + 1) k * (x + 1)))) =
      1 / ((n : ℝ) + x + 1) ^ 2 := by
  have h := binomial_inversion_div_factorial (n := n) (r := 1) (x := x)
    (fun k ↦ genHarmonicFun k x 1 / (Ring.choose (x + (k : ℝ) + 1) k * (x + 1)))
    fun k ↦ by
      simp only [Nat.factorial_one, Nat.cast_one, one_mul]
      rw [← alternating_sum_inv_sq_eq_div_choose k hx]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [add_comm (j : ℝ) x, pow_two]
  simpa only [Nat.factorial_one, Nat.cast_one, div_self one_ne_zero, one_mul,
    add_comm (n : ℝ) x] using h

/-- Specialization at $x = 0$ of the order-$2$ binomial inversion identity for $n \in \mathbb{N}$:
$\sum_{k=0}^n \binom{n}{k} (-1)^k \frac{H_{k+1}}{k + 1} = \frac{1}{(n + 1)^2}$. -/
theorem alternating_sum_harmonic_div_succ (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (-1 : ℝ) ^ k * ((harmonic (k + 1) : ℝ) / ((k : ℝ) + 1))) =
      1 / ((n : ℝ) + 1) ^ 2 := by
  have h := alternating_sum_genHarmonicFun_one_div_choose n (by norm_num : (-1 : ℝ) < 0)
  simpa only [zero_add, add_zero, genHarmonicFun_zero_x_one, ringChoose_nat_add_one,
    mul_one] using h

/-- Hurwitz zeta series representation for order $r = 2$ and $x > -1$:
$\sum_{n=0}^\infty \sum_{k=0}^n \binom{n}{k} (-1)^k
\frac{H_k(x, 1)}{\binom{x + k + 1}{k}(x + 1)} = \zeta(x + 1, 2)$. -/
theorem hasSum_alternating_sum_genHarmonicFun_one_div_choose {x : ℝ} (hx : -1 < x) :
    HasSum (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (-1 : ℝ) ^ k *
          (genHarmonicFun k x 1 / (Ring.choose (x + (k : ℝ) + 1) k * (x + 1))))
      (hurwitzZetaReal (x + 1) 2) :=
  hasSum_of_pointwise_inv_pow hx le_rfl fun n ↦ by
    rw [alternating_sum_genHarmonicFun_one_div_choose n hx]
    congr 2
    ring

/-- Evaluation of the order-$2$ alternating Hurwitz zeta series for $x > -1$:
$\sum_{n=0}^\infty \sum_{k=0}^n \binom{n}{k} (-1)^k
\frac{H_k(x, 1)}{\binom{x + k + 1}{k}(x + 1)} = \zeta(x + 1, 2)$. -/
theorem tsum_alternating_sum_genHarmonicFun_one_div_choose_eq_hurwitzZetaReal {x : ℝ}
    (hx : -1 < x) :
    (∑' n : ℕ, ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (-1 : ℝ) ^ k *
          (genHarmonicFun k x 1 / (Ring.choose (x + (k : ℝ) + 1) k * (x + 1)))) =
      hurwitzZetaReal (x + 1) 2 :=
  (hasSum_alternating_sum_genHarmonicFun_one_div_choose hx).tsum_eq

/-- Evaluation at $x = 0$ of the order-$2$ alternating harmonic series:
$\sum_{n=0}^\infty \sum_{k=0}^n \binom{n}{k} (-1)^k \frac{H_{k+1}}{k + 1} =
\frac{\pi^2}{6}$. -/
theorem hasSum_alternating_sum_harmonic_div_succ :
    HasSum (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (-1 : ℝ) ^ k * ((harmonic (k + 1) : ℝ) / ((k : ℝ) + 1)))
      (Real.pi ^ 2 / 6) := by
  have h := hasSum_alternating_sum_genHarmonicFun_one_div_choose (by norm_num : (-1 : ℝ) < 0)
  rw [zero_add, hurwitzZetaReal_one_eq_re_riemannZeta le_rfl, Nat.cast_ofNat,
    riemannZeta_special_values_re.1] at h
  refine h.congr_fun fun n ↦ ?_
  simp only [zero_add, genHarmonicFun_zero_x_one, ringChoose_nat_add_one, mul_one]

/-- Value $\sum_{n=0}^\infty \sum_{k=0}^n \binom{n}{k} (-1)^k \frac{H_{k+1}}{k + 1} =
\frac{\pi^2}{6}$. -/
theorem tsum_alternating_sum_harmonic_div_succ_eq_pi_sq_div_six :
    (∑' n : ℕ, ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (-1 : ℝ) ^ k * ((harmonic (k + 1) : ℝ) / ((k : ℝ) + 1))) =
      Real.pi ^ 2 / 6 :=
  hasSum_alternating_sum_harmonic_div_succ.tsum_eq

/-! ### Orders $r = 3, 4$: `\eqref{17}`–`\eqref{23}`, Theorem 2.3, and Corollary 2.4 -/

/-- Second derivative of `betaSeq n` for $n \in \mathbb{N}$ and $x > -1$:
$F_n^{(2)}(x) = (-1)^2 (H_n(x, 2) + H_n(x, 1)^2) F_n(x)$. -/
theorem iteratedDeriv_two_betaSeq_eq_mul_betaSeq (n : ℕ) {x : ℝ} (hx : -1 < x) :
    iteratedDeriv 2 (betaSeq n) x =
      (-1 : ℝ) ^ 2 * (genHarmonicFun n x 2 + genHarmonicFun n x 1 ^ 2) * betaSeq n x := by
  have h := iteratedDeriv_succ_mul_betaSeq (k := 1) (n := n)
    (P := fun t ↦ -genHarmonicFun n t 1)
    (P' := fun t ↦ (1 : ℝ) * genHarmonicFun n t 2)
    (fun {t} ht ↦ by rw [iteratedDeriv_one, deriv_betaSeq n ht])
    (fun {t} ht ↦ by
      refine (hasDerivAt_genHarmonicFun n ht 1).fun_neg.congr_deriv ?_
      simp only [Nat.cast_one]
      ring)
    hx
  rw [h]
  ring

/-- Second derivative of `betaSeq n` for $n \in \mathbb{N}$ and $x > -1$ in terms of generalized
binomial coefficients:
$F_n^{(2)}(x) = (-1)^2 \frac{H_n(x, 2) + H_n(x, 1)^2}{\binom{x + n + 1}{n}(x + 1)}$. -/
theorem iteratedDeriv_two_betaSeq_eq_div_choose (n : ℕ) {x : ℝ} (hx : -1 < x) :
    iteratedDeriv 2 (betaSeq n) x =
      (-1 : ℝ) ^ 2 * (genHarmonicFun n x 2 + genHarmonicFun n x 1 ^ 2) /
        (Ring.choose (x + (n : ℝ) + 1) n * (x + 1)) := by
  rw [iteratedDeriv_two_betaSeq_eq_mul_betaSeq n hx, betaSeq_eq_one_div_choose n hx, mul_one_div]

/-- Third derivative of `betaSeq n` for $n \in \mathbb{N}$ and $x > -1$:
$F_n^{(3)}(x) = (-1)^3 (2 H_n(x, 3) + 3 H_n(x, 1) H_n(x, 2) + H_n(x, 1)^3) F_n(x)$. -/
theorem iteratedDeriv_three_betaSeq_eq_mul_betaSeq (n : ℕ) {x : ℝ} (hx : -1 < x) :
    iteratedDeriv 3 (betaSeq n) x =
      (-1 : ℝ) ^ 3 *
        (2 * genHarmonicFun n x 3 + 3 * genHarmonicFun n x 1 * genHarmonicFun n x 2 +
          genHarmonicFun n x 1 ^ 3) * betaSeq n x := by
  have h := iteratedDeriv_succ_mul_betaSeq (k := 2) (n := n)
    (P := fun t ↦ genHarmonicFun n t 2 + genHarmonicFun n t 1 ^ 2)
    (P' := fun t ↦
      -(2 : ℝ) * genHarmonicFun n t 3 +
        2 * genHarmonicFun n t 1 * (-(1 : ℝ) * genHarmonicFun n t 2))
    (fun {t} ht ↦ by
      rw [iteratedDeriv_two_betaSeq_eq_mul_betaSeq n ht, neg_one_sq, one_mul])
    (fun {t} ht ↦ by
      have hd2 := hasDerivAt_genHarmonicFun n ht 2
      have hd1 := (hasDerivAt_genHarmonicFun n ht 1).fun_pow 2
      refine (hd2.fun_add hd1).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.cast_one]
      ring)
    hx
  rw [h]
  ring

/-- Third derivative of `betaSeq n` for $n \in \mathbb{N}$ and $x > -1$ in terms of generalized
binomial coefficients:
$F_n^{(3)}(x) = (-1)^3
\frac{2 H_n(x, 3) + 3 H_n(x, 1) H_n(x, 2) + H_n(x, 1)^3}{\binom{x + n + 1}{n}(x + 1)}$. -/
theorem iteratedDeriv_three_betaSeq_eq_div_choose (n : ℕ) {x : ℝ} (hx : -1 < x) :
    iteratedDeriv 3 (betaSeq n) x =
      (-1 : ℝ) ^ 3 *
        (2 * genHarmonicFun n x 3 + 3 * genHarmonicFun n x 1 * genHarmonicFun n x 2 +
          genHarmonicFun n x 1 ^ 3) / (Ring.choose (x + (n : ℝ) + 1) n * (x + 1)) := by
  rw [iteratedDeriv_three_betaSeq_eq_mul_betaSeq n hx, betaSeq_eq_one_div_choose n hx, mul_one_div]

/-- Alternating binomial sum representation of $F_n^{(2)}(x)$ for $n \in \mathbb{N}$ and $x > -1$:
$F_n^{(2)}(x) = 2! \sum_{k=0}^n \binom{n}{k} (-1)^{k - 2} \frac{1}{(x + k + 1)^3}$. -/
theorem iteratedDeriv_two_betaSeq_eq_sum_zpow (n : ℕ) {x : ℝ} (hx : -1 < x) :
    iteratedDeriv 2 (betaSeq n) x =
      (2 ! : ℝ) * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (-1 : ℝ) ^ ((k : ℤ) - 2) / (x + (k : ℝ) + 1) ^ 3 :=
  iteratedDeriv_betaSeq_eq_sum_zpow n 2 hx

/-- Alternating binomial sum representation of $F_n^{(3)}(x)$ for $n \in \mathbb{N}$ and $x > -1$:
$F_n^{(3)}(x) = 3! \sum_{k=0}^n \binom{n}{k} (-1)^{k - 3} \frac{1}{(x + k + 1)^4}$. -/
theorem iteratedDeriv_three_betaSeq_eq_sum_zpow (n : ℕ) {x : ℝ} (hx : -1 < x) :
    iteratedDeriv 3 (betaSeq n) x =
      (3 ! : ℝ) * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (-1 : ℝ) ^ ((k : ℤ) - 3) / (x + (k : ℝ) + 1) ^ 4 :=
  iteratedDeriv_betaSeq_eq_sum_zpow n 3 hx

/-- Order-$3$ generalized harmonic function quotient identity for $n \in \mathbb{N}$ and $x > -1$:
$\frac{H_n(x, 2) + H_n(x, 1)^2}{\binom{x + n + 1}{n}(x + 1)} =
2! \sum_{k=0}^n \binom{n}{k} (-1)^k \frac{1}{(x + k + 1)^3}$. -/
theorem genHarmonicFun_order_two_div_choose_eq_alternating_sum (n : ℕ) {x : ℝ} (hx : -1 < x) :
    (genHarmonicFun n x 2 + genHarmonicFun n x 1 ^ 2) /
        (Ring.choose (x + (n : ℝ) + 1) n * (x + 1)) =
      (2 ! : ℝ) * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (-1 : ℝ) ^ k / (x + (k : ℝ) + 1) ^ 3 :=
  (alternating_sum_eq_div_choose_of_iteratedDeriv
    (P := fun t ↦ genHarmonicFun n t 2 + genHarmonicFun n t 1 ^ 2) hx
    (iteratedDeriv_two_betaSeq_eq_mul_betaSeq n hx)).symm

/-- Order-$4$ generalized harmonic function quotient identity for $n \in \mathbb{N}$ and $x > -1$:
$\frac{2 H_n(x, 3) + 3 H_n(x, 1) H_n(x, 2) + H_n(x, 1)^3}{\binom{x + n + 1}{n}(x + 1)} =
3! \sum_{k=0}^n \binom{n}{k} (-1)^k \frac{1}{(x + k + 1)^4}$. -/
theorem genHarmonicFun_order_three_div_choose_eq_alternating_sum (n : ℕ) {x : ℝ} (hx : -1 < x) :
    (2 * genHarmonicFun n x 3 + 3 * genHarmonicFun n x 1 * genHarmonicFun n x 2 +
        genHarmonicFun n x 1 ^ 3) / (Ring.choose (x + (n : ℝ) + 1) n * (x + 1)) =
      (3 ! : ℝ) * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (-1 : ℝ) ^ k / (x + (k : ℝ) + 1) ^ 4 :=
  (alternating_sum_eq_div_choose_of_iteratedDeriv
    (P := fun t ↦ 2 * genHarmonicFun n t 3 +
      3 * genHarmonicFun n t 1 * genHarmonicFun n t 2 + genHarmonicFun n t 1 ^ 3) hx
    (iteratedDeriv_three_betaSeq_eq_mul_betaSeq n hx)).symm

/-- Specialization at $x = 0$ of the order-$3$ identity for $n \in \mathbb{N}$:
$2! \sum_{k=0}^n \binom{n}{k} \frac{(-1)^k}{(k + 1)^3} =
\frac{H_{n+1}^{(2)} + H_{n+1}^2}{n + 1}$. -/
theorem alternating_sum_inv_cube_zero_x (n : ℕ) :
    (2 ! : ℝ) * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (-1 : ℝ) ^ k / ((k : ℝ) + 1) ^ 3 =
      (Harmonic.genHarmonic (n + 1) 2 + (harmonic (n + 1) : ℝ) ^ 2) / ((n : ℝ) + 1) := by
  have h := (genHarmonicFun_order_two_div_choose_eq_alternating_sum n
    (by norm_num : (-1 : ℝ) < 0)).symm
  simpa only [zero_add, genHarmonicFun_zero_x, genHarmonicFun_zero_x_one,
    ringChoose_nat_add_one, mul_one, Nat.cast_ofNat, Nat.cast_one,
    Harmonic.genHarmonic_one] using h

/-- Specialization at $x = 0$ of the order-$4$ identity for $n \in \mathbb{N}$:
$3! \sum_{k=0}^n \binom{n}{k} \frac{(-1)^k}{(k + 1)^4} =
\frac{2 H_{n+1}^{(3)} + 3 H_{n+1} H_{n+1}^{(2)} + H_{n+1}^3}{n + 1}$. -/
theorem alternating_sum_inv_pow_four_zero_x (n : ℕ) :
    (3 ! : ℝ) * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (-1 : ℝ) ^ k / ((k : ℝ) + 1) ^ 4 =
      (2 * Harmonic.genHarmonic (n + 1) 3 +
          3 * (harmonic (n + 1) : ℝ) * Harmonic.genHarmonic (n + 1) 2 +
          (harmonic (n + 1) : ℝ) ^ 3) / ((n : ℝ) + 1) := by
  have h := (genHarmonicFun_order_three_div_choose_eq_alternating_sum n
    (by norm_num : (-1 : ℝ) < 0)).symm
  simpa only [zero_add, genHarmonicFun_zero_x, genHarmonicFun_zero_x_one,
    ringChoose_nat_add_one, mul_one, Nat.cast_ofNat, Nat.cast_one,
    Harmonic.genHarmonic_one] using h

/-- Binomial inversion identity for $r = 3$, $n \in \mathbb{N}$, and $x > -1$:
$\frac{1}{2!} \sum_{k=0}^n \binom{n}{k} (-1)^k
\frac{H_k(x, 2) + H_k(x, 1)^2}{\binom{x + k + 1}{k}(x + 1)} = \frac{1}{(x + n + 1)^3}$. -/
theorem inv_two_factorial_mul_alternating_sum_order_two (n : ℕ) {x : ℝ} (hx : -1 < x) :
    (1 / (2 ! : ℝ)) * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (-1 : ℝ) ^ k *
          ((genHarmonicFun k x 2 + genHarmonicFun k x 1 ^ 2) /
            (Ring.choose (x + (k : ℝ) + 1) k * (x + 1))) =
      1 / (x + (n : ℝ) + 1) ^ 3 :=
  binomial_inversion_div_factorial (n := n) (r := 2) (x := x)
    (fun k ↦ (genHarmonicFun k x 2 + genHarmonicFun k x 1 ^ 2) /
      (Ring.choose (x + (k : ℝ) + 1) k * (x + 1)))
    fun k ↦ (genHarmonicFun_order_two_div_choose_eq_alternating_sum k hx).symm

/-- Binomial inversion identity for $r = 4$, $n \in \mathbb{N}$, and $x > -1$:
$\frac{1}{3!} \sum_{k=0}^n \binom{n}{k} (-1)^k
\frac{2 H_k(x, 3) + 3 H_k(x, 1) H_k(x, 2) + H_k(x, 1)^3}{\binom{x + k + 1}{k}(x + 1)} =
\frac{1}{(x + n + 1)^4}$. -/
theorem inv_three_factorial_mul_alternating_sum_order_three (n : ℕ) {x : ℝ} (hx : -1 < x) :
    (1 / (3 ! : ℝ)) * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (-1 : ℝ) ^ k *
          ((2 * genHarmonicFun k x 3 + 3 * genHarmonicFun k x 1 * genHarmonicFun k x 2 +
              genHarmonicFun k x 1 ^ 3) /
            (Ring.choose (x + (k : ℝ) + 1) k * (x + 1))) =
      1 / (x + (n : ℝ) + 1) ^ 4 :=
  binomial_inversion_div_factorial (n := n) (r := 3) (x := x)
    (fun k ↦ (2 * genHarmonicFun k x 3 + 3 * genHarmonicFun k x 1 * genHarmonicFun k x 2 +
      genHarmonicFun k x 1 ^ 3) / (Ring.choose (x + (k : ℝ) + 1) k * (x + 1)))
    fun k ↦ (genHarmonicFun_order_three_div_choose_eq_alternating_sum k hx).symm

/-- Hurwitz zeta series representation for order $r = 3$ and $x > -1$:
$\frac{1}{2!} \sum_{n=0}^\infty \sum_{k=0}^n \binom{n}{k} (-1)^k
\frac{H_k(x, 2) + H_k(x, 1)^2}{\binom{x + k + 1}{k}(x + 1)} = \zeta(x + 1, 3)$. -/
theorem hasSum_alternating_sum_order_two {x : ℝ} (hx : -1 < x) :
    HasSum (fun n : ℕ ↦ (1 / (2 ! : ℝ)) * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (-1 : ℝ) ^ k *
          ((genHarmonicFun k x 2 + genHarmonicFun k x 1 ^ 2) /
            (Ring.choose (x + (k : ℝ) + 1) k * (x + 1))))
      (hurwitzZetaReal (x + 1) 3) :=
  hasSum_of_pointwise_inv_pow hx (by decide) fun n ↦
    inv_two_factorial_mul_alternating_sum_order_two n hx

/-- Evaluation of the order-$3$ alternating Hurwitz zeta series for $x > -1$:
$\frac{1}{2!} \sum_{n=0}^\infty \sum_{k=0}^n \binom{n}{k} (-1)^k
\frac{H_k(x, 2) + H_k(x, 1)^2}{\binom{x + k + 1}{k}(x + 1)} = \zeta(x + 1, 3)$. -/
theorem tsum_alternating_sum_order_two_eq_hurwitzZetaReal {x : ℝ} (hx : -1 < x) :
    (1 / (2 ! : ℝ)) * ∑' n : ℕ, ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (-1 : ℝ) ^ k *
          ((genHarmonicFun k x 2 + genHarmonicFun k x 1 ^ 2) /
            (Ring.choose (x + (k : ℝ) + 1) k * (x + 1))) =
      hurwitzZetaReal (x + 1) 3 := by
  rw [← tsum_mul_left]
  exact (hasSum_alternating_sum_order_two hx).tsum_eq

/-- Evaluation at $x = 0$ of the order-$3$ alternating series in terms of $\zeta(3)$:
$\frac{1}{2!} \sum_{n=0}^\infty \sum_{k=0}^n \frac{\binom{n}{k}(-1)^k}{k + 1}
(H_{k+1}^{(2)} + H_{k+1}^2) = \mathrm{Re}\,\zeta(3)$. -/
theorem tsum_alternating_sum_order_two_zero_x_eq_riemannZeta :
    (1 / (2 ! : ℝ)) * ∑' n : ℕ, ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (-1 : ℝ) ^ k / ((k : ℝ) + 1) *
          (Harmonic.genHarmonic (k + 1) 2 + (harmonic (k + 1) : ℝ) ^ 2) =
      (riemannZeta 3).re := by
  have h := tsum_alternating_sum_order_two_eq_hurwitzZetaReal (by norm_num : (-1 : ℝ) < 0)
  rw [zero_add, hurwitzZetaReal_one_eq_re_riemannZeta (by decide), Nat.cast_ofNat] at h
  rw [← h]
  congr 1
  refine tsum_congr fun n ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [zero_add, genHarmonicFun_zero_x, Nat.cast_one, Harmonic.genHarmonic_one,
    ringChoose_nat_add_one, mul_one, Nat.cast_ofNat]
  ring

/-- Hurwitz zeta series representation for order $r = 4$ and $x > -1$:
$\frac{1}{3!} \sum_{n=0}^\infty \sum_{k=0}^n \binom{n}{k} (-1)^k
\frac{2 H_k(x, 3) + 3 H_k(x, 1) H_k(x, 2) + H_k(x, 1)^3}{\binom{x + k + 1}{k}(x + 1)} =
\zeta(x + 1, 4)$. -/
theorem hasSum_alternating_sum_order_three {x : ℝ} (hx : -1 < x) :
    HasSum (fun n : ℕ ↦ (1 / (3 ! : ℝ)) * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (-1 : ℝ) ^ k *
          ((2 * genHarmonicFun k x 3 + 3 * genHarmonicFun k x 1 * genHarmonicFun k x 2 +
              genHarmonicFun k x 1 ^ 3) /
            (Ring.choose (x + (k : ℝ) + 1) k * (x + 1))))
      (hurwitzZetaReal (x + 1) 4) :=
  hasSum_of_pointwise_inv_pow hx (by decide) fun n ↦
    inv_three_factorial_mul_alternating_sum_order_three n hx

/-- Evaluation of the order-$4$ alternating Hurwitz zeta series for $x > -1$:
$\frac{1}{3!} \sum_{n=0}^\infty \sum_{k=0}^n \binom{n}{k} (-1)^k
\frac{2 H_k(x, 3) + 3 H_k(x, 1) H_k(x, 2) + H_k(x, 1)^3}{\binom{x + k + 1}{k}(x + 1)} =
\zeta(x + 1, 4)$. -/
theorem tsum_alternating_sum_order_three_eq_hurwitzZetaReal {x : ℝ} (hx : -1 < x) :
    (1 / (3 ! : ℝ)) * ∑' n : ℕ, ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (-1 : ℝ) ^ k *
          ((2 * genHarmonicFun k x 3 + 3 * genHarmonicFun k x 1 * genHarmonicFun k x 2 +
              genHarmonicFun k x 1 ^ 3) /
            (Ring.choose (x + (k : ℝ) + 1) k * (x + 1))) =
      hurwitzZetaReal (x + 1) 4 := by
  rw [← tsum_mul_left]
  exact (hasSum_alternating_sum_order_three hx).tsum_eq

/-- Evaluation at $x = 0$ of the order-$4$ alternating series in terms of $\pi^4 / 90$:
$\frac{1}{3!} \sum_{n=0}^\infty \sum_{k=0}^n \frac{\binom{n}{k}(-1)^k}{k + 1}
(2 H_{k+1}^{(3)} + 3 H_{k+1} H_{k+1}^{(2)} + H_{k+1}^3) = \frac{\pi^4}{90}$. -/
theorem tsum_alternating_sum_order_three_zero_x_eq_pi_pow_four_div_ninety :
    (1 / (3 ! : ℝ)) * ∑' n : ℕ, ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (-1 : ℝ) ^ k / ((k : ℝ) + 1) *
          (2 * Harmonic.genHarmonic (k + 1) 3 +
            3 * (harmonic (k + 1) : ℝ) * Harmonic.genHarmonic (k + 1) 2 +
            (harmonic (k + 1) : ℝ) ^ 3) =
      Real.pi ^ 4 / 90 := by
  have h := tsum_alternating_sum_order_three_eq_hurwitzZetaReal (by norm_num : (-1 : ℝ) < 0)
  rw [zero_add, hurwitzZetaReal_one_eq_re_riemannZeta (by decide), Nat.cast_ofNat,
    riemannZeta_special_values_re.2.1] at h
  rw [← h]
  congr 1
  refine tsum_congr fun n ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [zero_add, genHarmonicFun_zero_x, Nat.cast_one, Harmonic.genHarmonic_one,
    ringChoose_nat_add_one, mul_one, Nat.cast_ofNat]
  ring

private lemma hasSum_pnat_order_two_scaled :
    HasSum (fun n : ℕ+ ↦ (1 / (2 ! : ℝ)) *
        ((Harmonic.genHarmonic ((n : ℕ) + 1) 2 + (harmonic ((n : ℕ) + 1) : ℝ) ^ 2) /
          ((n : ℝ) * ((n : ℝ) + 1)))) 3 ∧
      HasSum (fun n : ℕ+ ↦
        (Harmonic.genHarmonic ((n : ℕ) + 1) 2 + (harmonic ((n : ℕ) + 1) : ℝ) ^ 2) /
          ((n : ℝ) * ((n : ℝ) + 1))) (3 ! : ℝ) := by
  have h := hasSum_pnat_scaled_of_alternating (r := 3) (2 ! : ℝ)
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero 2))
    (fun n ↦ Harmonic.genHarmonic (n + 1) 2 + (harmonic (n + 1) : ℝ) ^ 2) fun n ↦ by
      have h2 := alternating_sum_inv_cube_zero_x n
      have hne : (2 ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero 2)
      rw [← h2]
      field_simp [hne]
  refine ⟨by simpa only [Nat.cast_ofNat] using h.1, ?_⟩
  convert h.2 using 2
  norm_num [Nat.factorial]

private lemma hasSum_pnat_order_three_scaled :
    HasSum (fun n : ℕ+ ↦ (1 / (3 ! : ℝ)) *
        ((2 * Harmonic.genHarmonic ((n : ℕ) + 1) 3 +
            3 * (harmonic ((n : ℕ) + 1) : ℝ) * Harmonic.genHarmonic ((n : ℕ) + 1) 2 +
            (harmonic ((n : ℕ) + 1) : ℝ) ^ 3) / ((n : ℝ) * ((n : ℝ) + 1)))) 4 ∧
      HasSum (fun n : ℕ+ ↦
        (2 * Harmonic.genHarmonic ((n : ℕ) + 1) 3 +
            3 * (harmonic ((n : ℕ) + 1) : ℝ) * Harmonic.genHarmonic ((n : ℕ) + 1) 2 +
            (harmonic ((n : ℕ) + 1) : ℝ) ^ 3) / ((n : ℝ) * ((n : ℝ) + 1))) (4 ! : ℝ) := by
  have h := hasSum_pnat_scaled_of_alternating (r := 4) (3 ! : ℝ)
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero 3))
    (fun n ↦ 2 * Harmonic.genHarmonic (n + 1) 3 +
      3 * (harmonic (n + 1) : ℝ) * Harmonic.genHarmonic (n + 1) 2 +
      (harmonic (n + 1) : ℝ) ^ 3) fun n ↦ by
      have h3 := alternating_sum_inv_pow_four_zero_x n
      have hne : (3 ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero 3)
      rw [← h3]
      field_simp [hne]
  refine ⟨by simpa only [Nat.cast_ofNat] using h.1, ?_⟩
  convert h.2 using 2
  norm_num [Nat.factorial]

/-- Evaluation $\frac{1}{2!} \sum_{n=1}^\infty \frac{H_{n+1}^{(2)} + H_{n+1}^2}{n(n+1)} = 3$. -/
theorem tsum_pnat_genHarmonic_two_add_harmonic_sq_div_mul_succ_div_two :
    (1 / (2 ! : ℝ)) * ∑' n : ℕ+,
        (Harmonic.genHarmonic ((n : ℕ) + 1) 2 + (harmonic ((n : ℕ) + 1) : ℝ) ^ 2) /
          ((n : ℝ) * ((n : ℝ) + 1)) = 3 := by
  rw [← tsum_mul_left]
  exact hasSum_pnat_order_two_scaled.1.tsum_eq

/-- Evaluation
$\frac{1}{3!} \sum_{n=1}^\infty
\frac{2 H_{n+1}^{(3)} + 3 H_{n+1} H_{n+1}^{(2)} + H_{n+1}^3}{n(n+1)} = 4$. -/
theorem tsum_pnat_genHarmonic_three_comb_div_mul_succ_div_six :
    (1 / (3 ! : ℝ)) * ∑' n : ℕ+,
        (2 * Harmonic.genHarmonic ((n : ℕ) + 1) 3 +
            3 * (harmonic ((n : ℕ) + 1) : ℝ) * Harmonic.genHarmonic ((n : ℕ) + 1) 2 +
            (harmonic ((n : ℕ) + 1) : ℝ) ^ 3) / ((n : ℝ) * ((n : ℝ) + 1)) = 4 := by
  rw [← tsum_mul_left]
  exact hasSum_pnat_order_three_scaled.1.tsum_eq

/-- Summability of $\sum_{n=1}^\infty \frac{H_{n+1}^{(2)} + H_{n+1}^2}{n(n+1)}$. -/
theorem summable_pnat_genHarmonic_two_add_harmonic_sq_div_mul_succ :
    Summable (fun n : ℕ+ ↦
      (Harmonic.genHarmonic ((n : ℕ) + 1) 2 + (harmonic ((n : ℕ) + 1) : ℝ) ^ 2) /
        ((n : ℝ) * ((n : ℝ) + 1))) :=
  hasSum_pnat_order_two_scaled.2.summable

/-- Evaluation $\sum_{n=1}^\infty \frac{H_{n+1}^{(2)} + H_{n+1}^2}{n(n+1)} = 3!$. -/
theorem tsum_pnat_genHarmonic_two_add_harmonic_sq_div_mul_succ :
    (∑' n : ℕ+,
        (Harmonic.genHarmonic ((n : ℕ) + 1) 2 + (harmonic ((n : ℕ) + 1) : ℝ) ^ 2) /
          ((n : ℝ) * ((n : ℝ) + 1))) = (3 ! : ℝ) :=
  hasSum_pnat_order_two_scaled.2.tsum_eq

/-- Summability of
$\sum_{n=1}^\infty \frac{2 H_{n+1}^{(3)} + 3 H_{n+1} H_{n+1}^{(2)} + H_{n+1}^3}{n(n+1)}$. -/
theorem summable_pnat_genHarmonic_three_comb_div_mul_succ :
    Summable (fun n : ℕ+ ↦
      (2 * Harmonic.genHarmonic ((n : ℕ) + 1) 3 +
          3 * (harmonic ((n : ℕ) + 1) : ℝ) * Harmonic.genHarmonic ((n : ℕ) + 1) 2 +
          (harmonic ((n : ℕ) + 1) : ℝ) ^ 3) / ((n : ℝ) * ((n : ℝ) + 1))) :=
  hasSum_pnat_order_three_scaled.2.summable

/-- Evaluation
$\sum_{n=1}^\infty \frac{2 H_{n+1}^{(3)} + 3 H_{n+1} H_{n+1}^{(2)} + H_{n+1}^3}{n(n+1)} = 4!$. -/
theorem tsum_pnat_genHarmonic_three_comb_div_mul_succ :
    (∑' n : ℕ+,
        (2 * Harmonic.genHarmonic ((n : ℕ) + 1) 3 +
            3 * (harmonic ((n : ℕ) + 1) : ℝ) * Harmonic.genHarmonic ((n : ℕ) + 1) 2 +
            (harmonic ((n : ℕ) + 1) : ℝ) ^ 3) / ((n : ℝ) * ((n : ℝ) + 1))) = (4 ! : ℝ) :=
  hasSum_pnat_order_three_scaled.2.tsum_eq

end Papers.arxiv_2212_14850
