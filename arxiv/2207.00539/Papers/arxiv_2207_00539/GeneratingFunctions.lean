module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander R. Klotz, Everett Sullivan,
   "Exactly-Solvable Self-Trapping Lattice Walks. Part I: Trapping in Ladder Graphs",
   arXiv:2207.00539, https://arxiv.org/abs/2207.00539v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Generating Function Infrastructure for Ladder GSAWs

Analytic generating-function infrastructure supporting exact derivations, moments, and variances
for growing self-avoiding walks (GSAWs) on square and triangular ladder graphs under standard Lean
axioms: shifted geometric series, sparse-step reindexing, univariate and bivariate Cauchy
convolutions, nonnegative single and coupled renewal equations, Fubini width-marginal extraction,
and term-by-term moment and variance extraction at `x = 1` (including rational and polynomial
quotient-rule extractors).

## Main declarations

* `Papers.arxiv_2207_00539.hasSum_geom_shift`, `Papers.arxiv_2207_00539.hasSum_step_seq`,
  `Papers.arxiv_2207_00539.tsum_step_seq`, `Papers.arxiv_2207_00539.hasSum_cauchy_mul`,
  `Papers.arxiv_2207_00539.sum_range_bivariate_conv`,
  `Papers.arxiv_2207_00539.hasSum_width_ogf_of_bivariate`
* `Papers.arxiv_2207_00539.summable_of_abs_le_nonneg`,
  `Papers.arxiv_2207_00539.summable_mul_pow_of_le`,
  `Papers.arxiv_2207_00539.summable_of_renewal_eq`,
  `Papers.arxiv_2207_00539.tsum_of_renewal_eq`,
  `Papers.arxiv_2207_00539.summable_of_coupled_renewal`
* `Papers.arxiv_2207_00539.hasSum_of_ogf`, `Papers.arxiv_2207_00539.tsum_of_ogf`,
  `Papers.arxiv_2207_00539.hasSum_mul_of_ogf`, `Papers.arxiv_2207_00539.tsum_mul_of_ogf`,
  `Papers.arxiv_2207_00539.hasSum_mul_sub_one_of_ogf`,
  `Papers.arxiv_2207_00539.tsum_mul_sub_one_of_ogf`,
  `Papers.arxiv_2207_00539.hasSum_variance_of_ogf`,
  `Papers.arxiv_2207_00539.moments_of_rational_ogf`,
  `Papers.arxiv_2207_00539.moments_of_poly_ogf`

## Source correspondence

Corresponds to the ordinary and bivariate generating-function summation, renewal, and derivative
moment/variance steps in Sections 2.2–2.4 of Klotz and Sullivan (`arXiv:2207.00539v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_00539

open Filter Finset Polynomial Set Topology
open scoped BigOperators

/-! ### 1. Geometric, Shifted Power Series, and Bivariate Convolution Helpers -/

/-- A shifted geometric power series `∑' k, a * q ^ k * x ^ (d * k + m)` converges to
`a * x ^ m / (1 - q * x ^ d)` whenever `|q * x ^ d| < 1`. -/
theorem hasSum_geom_shift {a q x : ℝ} (m d : ℕ) (hq : |q * x ^ d| < 1) :
    HasSum (fun k : ℕ ↦ a * q ^ k * x ^ (d * k + m)) (a * x ^ m / (1 - q * x ^ d)) := by
  rw [div_eq_mul_inv]
  refine ((hasSum_geometric_of_abs_lt_one hq).mul_left (a * x ^ m)).congr_fun fun k ↦ ?_
  rw [pow_add, mul_pow, pow_mul]; ring

/-- Reindexing an infinite sum supported on an arithmetic progression `d * k + m` (`d > 0`). -/
theorem hasSum_step_seq {f : ℕ → ℝ} (m d : ℕ) {s : ℝ} (hd : 0 < d)
    (hzero : ∀ n, (∀ k, n ≠ d * k + m) → f n = 0)
    (hsum : HasSum (fun k ↦ f (d * k + m)) s) : HasSum f s := by
  have hinj : Function.Injective (fun k : ℕ ↦ d * k + m) := fun _ _ h ↦
    Nat.eq_of_mul_eq_mul_left hd (Nat.add_right_cancel h)
  exact (hinj.hasSum_iff fun n hn ↦ hzero n fun k hk ↦ hn ⟨k, hk.symm⟩).mp hsum

/-- Topological sum formula for a sequence supported on an arithmetic progression `d * k + m`. -/
theorem tsum_step_seq {f : ℕ → ℝ} (m d : ℕ) {s : ℝ} (hd : 0 < d)
    (hzero : ∀ n, (∀ k, n ≠ d * k + m) → f n = 0)
    (hsum : HasSum (fun k ↦ f (d * k + m)) s) : ∑' n, f n = s :=
  (hasSum_step_seq m d hd hzero hsum).tsum_eq

/-- Cauchy product formula for two absolutely convergent power series at `x`. -/
theorem hasSum_cauchy_mul {a b : ℕ → ℝ} {x : ℝ}
    (ha : Summable (fun n ↦ |a n| * |x| ^ n)) (hb : Summable (fun n ↦ |b n| * |x| ^ n)) :
    HasSum (fun n ↦ (∑ i ∈ range (n + 1), a i * b (n - i)) * x ^ n)
      ((∑' n, a n * x ^ n) * (∑' n, b n * x ^ n)) := by
  have ha' : Summable (fun n ↦ ‖a n * x ^ n‖) :=
    ha.congr fun n ↦ by rw [Real.norm_eq_abs, abs_mul, abs_pow]
  have hb' : Summable (fun n ↦ ‖b n * x ^ n‖) :=
    hb.congr fun n ↦ by rw [Real.norm_eq_abs, abs_mul, abs_pow]
  refine (hasSum_sum_range_mul_of_summable_norm ha' hb').congr_fun fun n ↦ ?_
  rw [sum_mul]
  refine sum_congr rfl fun i hi ↦ ?_
  have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  calc a i * b (n - i) * x ^ n = a i * b (n - i) * (x ^ i * x ^ (n - i)) := by
        rw [← pow_add, Nat.add_sub_of_le hle]
    _ = a i * x ^ i * (b (n - i) * x ^ (n - i)) := by ring

/-- Row-polynomial identity converting a 2D length-width convolution supported on `w ≤ ℓ` into a
1D Cauchy product of row polynomials in `y`. -/
theorem sum_range_bivariate_conv (a b : ℕ → ℕ → ℝ)
    (ha : ∀ i j, i < j → a i j = 0) (hb : ∀ i j, i < j → b i j = 0) (y : ℝ) (ℓ : ℕ) :
    ∑ w ∈ Finset.range (ℓ + 1),
      (∑ i ∈ Finset.range (ℓ + 1), ∑ j ∈ Finset.range (w + 1), a i j * b (ℓ - i) (w - j)) *
        y ^ w =
    ∑ i ∈ Finset.range (ℓ + 1),
      (∑ j ∈ Finset.range (i + 1), a i j * y ^ j) *
        (∑ k ∈ Finset.range (ℓ - i + 1), b (ℓ - i) k * y ^ k) := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le : i ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hL : ∑ w ∈ Finset.range (ℓ + 1), ∑ j ∈ Finset.range (w + 1),
      a i j * b (ℓ - i) (w - j) * y ^ w =
      ∑ jk ∈ (Finset.range (ℓ + 1) ×ˢ Finset.range (ℓ + 1)).filter (fun jk ↦ jk.1 + jk.2 ≤ ℓ),
        (a i jk.1 * y ^ jk.1) * (b (ℓ - i) jk.2 * y ^ jk.2) := by
    rw [← Finset.sum_sigma (Finset.range (ℓ + 1)) (fun w ↦ Finset.range (w + 1))
      (fun wj ↦ a i wj.2 * b (ℓ - i) (wj.1 - wj.2) * y ^ wj.1)]
    refine Finset.sum_bij (fun (wj : Σ _ : ℕ, ℕ) _ ↦ (wj.2, wj.1 - wj.2)) ?_ ?_ ?_ ?_
    · rintro ⟨w, j⟩ hwj
      simp only [Finset.mem_sigma, Finset.mem_range] at hwj
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
    · rintro ⟨w₁, j₁⟩ h₁ ⟨w₂, j₂⟩ h₂ hEq
      simp only [Finset.mem_sigma, Finset.mem_range] at h₁ h₂
      simp only [Prod.mk.injEq] at hEq
      have hw : w₁ = w₂ := by omega
      exact Sigma.ext hw (heq_of_eq hEq.1)
    · rintro ⟨j, k⟩ hjk
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hjk
      exact ⟨⟨j + k, j⟩, by simp only [Finset.mem_sigma, Finset.mem_range]; omega, by simp⟩
    · rintro ⟨w, j⟩ hwj
      simp only [Finset.mem_sigma, Finset.mem_range] at hwj
      calc a i j * b (ℓ - i) (w - j) * y ^ w
          = a i j * b (ℓ - i) (w - j) * (y ^ j * y ^ (w - j)) := by
            rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp hwj.2)]
        _ = (a i j * y ^ j) * (b (ℓ - i) (w - j) * y ^ (w - j)) := by ring
  rw [hL, ← Finset.sum_mul, Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_subset ?_ ?_
  · intro ⟨j, k⟩ hjk
    simp only [Finset.mem_product, Finset.mem_range] at hjk
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
  · intro ⟨j, k⟩ hjk hnot
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hjk
    simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hnot
    rcases hnot with hj | hk
    · rw [ha i j (by omega), zero_mul, zero_mul]
    · rw [hb (ℓ - i) k (by omega), zero_mul, mul_zero]

/-- Fubini interchange extracting the marginal width generating function `∑' w, (∑' ℓ, p ℓ w) * y^w`
from the bivariate generating function evaluated at `x = 1`. -/
theorem hasSum_width_ogf_of_bivariate {p : ℕ → ℕ → ℝ} {y S : ℝ}
    (hp : ∀ ℓ w, 0 ≤ p ℓ w) (hzero : ∀ ℓ w, ℓ < w → p ℓ w = 0)
    (habs : Summable (fun ℓ ↦ ∑ w ∈ Finset.range (ℓ + 1), p ℓ w * |y| ^ w))
    (hsum : HasSum (fun ℓ ↦ ∑ w ∈ Finset.range (ℓ + 1), p ℓ w * y ^ w) S) :
    Summable (fun w ↦ (∑' ℓ, p ℓ w) * y ^ w) ∧ ∑' w, (∑' ℓ, p ℓ w) * y ^ w = S := by
  let f : ℕ × ℕ → ℝ := fun q ↦ p q.1 q.2 * y ^ q.2
  have hnorm_row : ∀ ℓ, HasSum (fun w ↦ ‖f (ℓ, w)‖)
      (∑ w ∈ Finset.range (ℓ + 1), p ℓ w * |y| ^ w) := by
    intro ℓ
    refine (hasSum_sum_of_ne_finset_zero (s := Finset.range (ℓ + 1)) fun w hw ↦ ?_).congr_fun
      fun w ↦ ?_
    · have hlt : ℓ < w := by simp only [Finset.mem_range, not_lt] at hw; omega
      simp [hzero ℓ w hlt]
    · simp [f, Real.norm_eq_abs, abs_of_nonneg (hp ℓ w)]
  have hnorm_prod : Summable (fun q : ℕ × ℕ ↦ ‖f q‖) :=
    (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mpr
      ⟨fun ℓ ↦ (hnorm_row ℓ).summable,
        habs.congr fun ℓ ↦ ((hnorm_row ℓ).tsum_eq).symm⟩
  have hf : Summable f := hnorm_prod.of_norm
  have htsum_col : ∀ w, ∑' ℓ, f (ℓ, w) = (∑' ℓ, p ℓ w) * y ^ w := fun w ↦ by
    simp only [f]; exact tsum_mul_right
  have htsum_row : ∀ ℓ, ∑' w, f (ℓ, w) = ∑ w ∈ Finset.range (ℓ + 1), p ℓ w * y ^ w := fun ℓ ↦
    tsum_eq_sum fun w hw ↦ by
      have hlt : ℓ < w := by simp only [Finset.mem_range, not_lt] at hw; omega
      simp [f, hzero ℓ w hlt]
  have houter : Summable (fun w ↦ ∑' ℓ, f (ℓ, w)) := by
    have hnorm_swap : Summable (fun q : ℕ × ℕ ↦ ‖f (q.2, q.1)‖) :=
      hnorm_prod.comp_injective Prod.swap_injective
    have hnorm_outer : Summable (fun w ↦ ∑' ℓ, ‖f (ℓ, w)‖) :=
      ((summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mp hnorm_swap).2
    refine Summable.of_norm_bounded hnorm_outer fun w ↦ ?_
    exact norm_tsum_le_tsum_norm (hnorm_prod.comp_injective fun _ _ h ↦ (Prod.mk.inj h).1)
  refine ⟨houter.congr htsum_col, ?_⟩
  rw [← tsum_congr htsum_col, Summable.tsum_comm hf]
  rw [tsum_congr htsum_row, hsum.tsum_eq]

/-! ### 2. Nonnegative Renewal Convergence & Generating Function Equations -/

/-- Absolute summability of `p n * x ^ n` on `|x| ≤ r` from summability of a nonnegative series at
`r`. -/
theorem summable_of_abs_le_nonneg {p : ℕ → ℝ} {r x : ℝ} (hp : ∀ n, 0 ≤ p n)
    (hsum : Summable (fun n ↦ p n * r ^ n)) (hx : |x| ≤ r) :
    Summable (fun n ↦ |p n| * |x| ^ n) := by
  refine hsum.of_nonneg_of_le (fun _ ↦ mul_nonneg (abs_nonneg _) (pow_nonneg (abs_nonneg _) _))
    fun n ↦ ?_
  rw [abs_of_nonneg (hp n)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hx n) (hp n)

/-- Summability of `p n * x ^ n` on `|x| ≤ r` from summability of a nonnegative series at `r`. -/
theorem summable_mul_pow_of_le {p : ℕ → ℝ} {r x : ℝ} (hp : ∀ n, 0 ≤ p n)
    (hsum : Summable (fun n ↦ p n * r ^ n)) (hx : |x| ≤ r) :
    Summable (fun n ↦ p n * x ^ n) :=
  ((summable_of_abs_le_nonneg hp hsum hx).congr fun n ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_pow]).of_norm

private lemma sum_range_cauchy_mul_le {t p : ℕ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (ht : ∀ n, 0 ≤ t n) (hp : ∀ n, 0 ≤ p n)
    (ht_sum : Summable (fun n ↦ t n * r ^ n)) (N : ℕ) :
    ∑ n ∈ range N, (∑ i ∈ range (n + 1), t i * p (n - i)) * r ^ n ≤
      (∑' n, t n * r ^ n) * (∑ n ∈ range N, p n * r ^ n) := by
  have h1 : ∑ n ∈ range N, (∑ i ∈ range (n + 1), t i * p (n - i)) * r ^ n ≤
      (∑ i ∈ range N, t i * r ^ i) * (∑ j ∈ range N, p j * r ^ j) := by
    rw [sum_mul_sum, ← sum_product']
    have heq : ∑ n ∈ range N, (∑ i ∈ range (n + 1), t i * p (n - i)) * r ^ n =
        ∑ ij ∈ (range N ×ˢ range N).filter (fun ij ↦ ij.1 + ij.2 < N),
          (t ij.1 * r ^ ij.1) * (p ij.2 * r ^ ij.2) := by
      simp_rw [sum_mul]
      rw [← sum_sigma (range N) (fun n ↦ range (n + 1))
        (fun ni ↦ t ni.2 * p (ni.1 - ni.2) * r ^ ni.1)]
      refine sum_bij (fun (ni : Σ _ : ℕ, ℕ) _ ↦ (ni.2, ni.1 - ni.2)) ?_ ?_ ?_ ?_
      · rintro ⟨n, i⟩ hni
        simp only [mem_sigma, Finset.mem_range] at hni
        simp only [mem_filter, mem_product, Finset.mem_range]; omega
      · rintro ⟨n₁, i₁⟩ h₁ ⟨n₂, i₂⟩ h₂ heq
        simp only [mem_sigma, Finset.mem_range] at h₁ h₂
        simp only [Prod.mk.injEq] at heq
        have hn : n₁ = n₂ := by omega
        exact Sigma.ext hn (heq_of_eq heq.1)
      · rintro ⟨i, j⟩ hij
        simp only [mem_filter, mem_product, Finset.mem_range] at hij
        exact ⟨⟨i + j, i⟩, by simp only [mem_sigma, Finset.mem_range]; omega, by simp⟩
      · rintro ⟨n, i⟩ hni
        simp only [mem_sigma, Finset.mem_range] at hni
        calc t i * p (n - i) * r ^ n = t i * p (n - i) * (r ^ i * r ^ (n - i)) := by
              rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp hni.2)]
          _ = (t i * r ^ i) * (p (n - i) * r ^ (n - i)) := by ring
    rw [heq]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦
      mul_nonneg (mul_nonneg (ht _) (pow_nonneg hr _)) (mul_nonneg (hp _) (pow_nonneg hr _))
  exact h1.trans (mul_le_mul_of_nonneg_right
    (ht_sum.sum_le_tsum (range N) fun n _ ↦ mul_nonneg (ht n) (pow_nonneg hr n))
    (sum_nonneg fun n _ ↦ mul_nonneg (hp n) (pow_nonneg hr n)))

/-- If a nonnegative sequence `p` satisfies the discrete renewal equation
`p n = h n + ∑ i ≤ n, t i * p (n - i)` with `h, t ≥ 0` summable against `r ^ n` and
`∑' n, t n * r ^ n < 1`, then `p n * r ^ n` is summable. -/
theorem summable_of_renewal_eq {p h t : ℕ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hp : ∀ n, 0 ≤ p n) (hh : ∀ n, 0 ≤ h n) (ht : ∀ n, 0 ≤ t n)
    (hrec : ∀ n, p n = h n + ∑ i ∈ range (n + 1), t i * p (n - i))
    (hh_sum : Summable (fun n ↦ h n * r ^ n)) (ht_sum : Summable (fun n ↦ t n * r ^ n))
    (ht_lt : (∑' n, t n * r ^ n) < 1) :
    Summable (fun n ↦ p n * r ^ n) := by
  have hden : 0 < 1 - ∑' n, t n * r ^ n := sub_pos.mpr ht_lt
  refine summable_of_sum_range_le (fun n ↦ mul_nonneg (hp n) (pow_nonneg hr n))
    (c := (∑' n, h n * r ^ n) / (1 - ∑' n, t n * r ^ n)) fun N ↦ ?_
  have hstep : ∑ n ∈ range N, p n * r ^ n ≤
      (∑' n, h n * r ^ n) + (∑' n, t n * r ^ n) * (∑ n ∈ range N, p n * r ^ n) := by
    calc ∑ n ∈ range N, p n * r ^ n
        = (∑ n ∈ range N, h n * r ^ n) +
            ∑ n ∈ range N, (∑ i ∈ range (n + 1), t i * p (n - i)) * r ^ n := by
          rw [← sum_add_distrib]
          exact sum_congr rfl fun n _ ↦ by rw [hrec n, add_mul]
      _ ≤ (∑' n, h n * r ^ n) + (∑' n, t n * r ^ n) * (∑ n ∈ range N, p n * r ^ n) :=
          add_le_add (hh_sum.sum_le_tsum (range N) fun n _ ↦ mul_nonneg (hh n) (pow_nonneg hr n))
            (sum_range_cauchy_mul_le hr ht hp ht_sum N)
  rw [le_div_iff₀ hden]; linarith

/-- Closed-form generating function `(∑' n, h n * x ^ n) / (1 - ∑' n, t n * x ^ n)` on `|x| ≤ r`
for a nonnegative discrete renewal equation `p n = h n + ∑ i ≤ n, t i * p (n - i)`. -/
theorem tsum_of_renewal_eq {p h t : ℕ → ℝ} {r x : ℝ} (hr : 0 ≤ r)
    (hp : ∀ n, 0 ≤ p n) (hh : ∀ n, 0 ≤ h n) (ht : ∀ n, 0 ≤ t n)
    (hrec : ∀ n, p n = h n + ∑ i ∈ range (n + 1), t i * p (n - i))
    (hh_sum : Summable (fun n ↦ h n * r ^ n)) (ht_sum : Summable (fun n ↦ t n * r ^ n))
    (ht_lt : (∑' n, t n * r ^ n) < 1) (hx : |x| ≤ r) :
    Summable (fun n ↦ p n * x ^ n) ∧
      ∑' n, p n * x ^ n = (∑' n, h n * x ^ n) / (1 - ∑' n, t n * x ^ n) := by
  have hp_r := summable_of_renewal_eq hr hp hh ht hrec hh_sum ht_sum ht_lt
  have hp_x := summable_mul_pow_of_le hp hp_r hx
  refine ⟨hp_x, ?_⟩
  have hh_x := summable_mul_pow_of_le hh hh_sum hx
  have hcauchy := hasSum_cauchy_mul (summable_of_abs_le_nonneg ht ht_sum hx)
    (summable_of_abs_le_nonneg hp hp_r hx)
  have hlin : ∑' n, p n * x ^ n =
      (∑' n, h n * x ^ n) + (∑' n, t n * x ^ n) * (∑' n, p n * x ^ n) :=
    ((hh_x.hasSum.add hcauchy).congr_fun fun n ↦ by rw [hrec n, add_mul]).tsum_eq
  have ht_x_lt : ∑' n, t n * x ^ n < 1 := by
    refine ((summable_mul_pow_of_le ht ht_sum hx).tsum_le_tsum (fun n ↦ ?_) ht_sum).trans_lt ht_lt
    calc t n * x ^ n ≤ |t n * x ^ n| := le_abs_self _
      _ = t n * |x| ^ n := by rw [abs_mul, abs_of_nonneg (ht n), abs_pow]
      _ ≤ t n * r ^ n := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hx n) (ht n)
  rw [eq_div_iff (sub_ne_zero.mpr ht_x_lt.ne')]; linarith

/-- Coupled two-equation nonnegative renewal theorem: if `p₁, p₂ ≥ 0` satisfy
`p₁ n = h₁ n + (t₁₁ * p₁) n + (t₁₂ * p₂) n` and `p₂ n = h₂ n + (t₂₁ * p₁) n + (t₂₂ * p₂) n` with
nonnegative kernels summable at `r ≥ 0`, `T₁₁(r) < 1`, and
`T₂₂(r) + T₂₁(r) * T₁₂(r) / (1 - T₁₁(r)) < 1`, then both `p₁` and `p₂` are summable at `r` and
their generating functions satisfy the linear system on `|x| ≤ r`. -/
theorem summable_of_coupled_renewal {p₁ p₂ h₁ h₂ t₁₁ t₁₂ t₂₁ t₂₂ : ℕ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hp₁ : ∀ n, 0 ≤ p₁ n) (hp₂ : ∀ n, 0 ≤ p₂ n)
    (hh₁ : ∀ n, 0 ≤ h₁ n) (hh₂ : ∀ n, 0 ≤ h₂ n)
    (ht₁₁ : ∀ n, 0 ≤ t₁₁ n) (ht₁₂ : ∀ n, 0 ≤ t₁₂ n)
    (ht₂₁ : ∀ n, 0 ≤ t₂₁ n) (ht₂₂ : ∀ n, 0 ≤ t₂₂ n)
    (hrec₁ : ∀ n, p₁ n = h₁ n + (∑ i ∈ range (n + 1), t₁₁ i * p₁ (n - i)) +
      ∑ i ∈ range (n + 1), t₁₂ i * p₂ (n - i))
    (hrec₂ : ∀ n, p₂ n = h₂ n + (∑ i ∈ range (n + 1), t₂₁ i * p₁ (n - i)) +
      ∑ i ∈ range (n + 1), t₂₂ i * p₂ (n - i))
    (hh₁_sum : Summable (fun n ↦ h₁ n * r ^ n)) (hh₂_sum : Summable (fun n ↦ h₂ n * r ^ n))
    (ht₁₁_sum : Summable (fun n ↦ t₁₁ n * r ^ n)) (ht₁₂_sum : Summable (fun n ↦ t₁₂ n * r ^ n))
    (ht₂₁_sum : Summable (fun n ↦ t₂₁ n * r ^ n)) (ht₂₂_sum : Summable (fun n ↦ t₂₂ n * r ^ n))
    (ht₁₁_lt : (∑' n, t₁₁ n * r ^ n) < 1)
    (hdet_lt : (∑' n, t₂₂ n * r ^ n) +
      (∑' n, t₂₁ n * r ^ n) * (∑' n, t₁₂ n * r ^ n) / (1 - ∑' n, t₁₁ n * r ^ n) < 1) :
    Summable (fun n ↦ p₁ n * r ^ n) ∧ Summable (fun n ↦ p₂ n * r ^ n) ∧
      ∀ x : ℝ, |x| ≤ r →
        Summable (fun n ↦ p₁ n * x ^ n) ∧ Summable (fun n ↦ p₂ n * x ^ n) ∧
        (∑' n, p₁ n * x ^ n = (∑' n, h₁ n * x ^ n) +
          (∑' n, t₁₁ n * x ^ n) * (∑' n, p₁ n * x ^ n) +
          (∑' n, t₁₂ n * x ^ n) * (∑' n, p₂ n * x ^ n)) ∧
        (∑' n, p₂ n * x ^ n = (∑' n, h₂ n * x ^ n) +
          (∑' n, t₂₁ n * x ^ n) * (∑' n, p₁ n * x ^ n) +
          (∑' n, t₂₂ n * x ^ n) * (∑' n, p₂ n * x ^ n)) := by
  set H₁ := ∑' n, h₁ n * r ^ n
  set H₂ := ∑' n, h₂ n * r ^ n
  set T₁₁ := ∑' n, t₁₁ n * r ^ n
  set T₁₂ := ∑' n, t₁₂ n * r ^ n
  set T₂₁ := ∑' n, t₂₁ n * r ^ n
  set T₂₂ := ∑' n, t₂₂ n * r ^ n
  have hden₁ : 0 < 1 - T₁₁ := sub_pos.mpr ht₁₁_lt
  have hden₂ : 0 < 1 - (T₂₂ + T₂₁ * T₁₂ / (1 - T₁₁)) := sub_pos.mpr hdet_lt
  have hT₂₁_nonneg : 0 ≤ T₂₁ := tsum_nonneg fun n ↦ mul_nonneg (ht₂₁ n) (pow_nonneg hr n)
  have hbound₁ : ∀ N, ∑ n ∈ range N, p₁ n * r ^ n ≤
      (H₁ + T₁₂ * (∑ n ∈ range N, p₂ n * r ^ n)) / (1 - T₁₁) := by
    intro N
    have hstep : ∑ n ∈ range N, p₁ n * r ^ n ≤
        H₁ + T₁₁ * (∑ n ∈ range N, p₁ n * r ^ n) + T₁₂ * (∑ n ∈ range N, p₂ n * r ^ n) := by
      calc ∑ n ∈ range N, p₁ n * r ^ n
          = (∑ n ∈ range N, h₁ n * r ^ n) +
              (∑ n ∈ range N, (∑ i ∈ range (n + 1), t₁₁ i * p₁ (n - i)) * r ^ n) +
              ∑ n ∈ range N, (∑ i ∈ range (n + 1), t₁₂ i * p₂ (n - i)) * r ^ n := by
            rw [← sum_add_distrib, ← sum_add_distrib]
            exact sum_congr rfl fun n _ ↦ by rw [hrec₁ n, add_mul, add_mul]
        _ ≤ H₁ + T₁₁ * (∑ n ∈ range N, p₁ n * r ^ n) + T₁₂ * (∑ n ∈ range N, p₂ n * r ^ n) :=
            add_le_add (add_le_add
              (hh₁_sum.sum_le_tsum (range N) fun n _ ↦ mul_nonneg (hh₁ n) (pow_nonneg hr n))
              (sum_range_cauchy_mul_le hr ht₁₁ hp₁ ht₁₁_sum N))
              (sum_range_cauchy_mul_le hr ht₁₂ hp₂ ht₁₂_sum N)
    rw [le_div_iff₀ hden₁]; linarith
  have hp₂_sum : Summable (fun n ↦ p₂ n * r ^ n) := by
    refine summable_of_sum_range_le (fun n ↦ mul_nonneg (hp₂ n) (pow_nonneg hr n))
      (c := (H₂ + T₂₁ * H₁ / (1 - T₁₁)) / (1 - (T₂₂ + T₂₁ * T₁₂ / (1 - T₁₁)))) fun N ↦ ?_
    have hstep₂ : ∑ n ∈ range N, p₂ n * r ^ n ≤
        H₂ + T₂₁ * (∑ n ∈ range N, p₁ n * r ^ n) + T₂₂ * (∑ n ∈ range N, p₂ n * r ^ n) := by
      calc ∑ n ∈ range N, p₂ n * r ^ n
          = (∑ n ∈ range N, h₂ n * r ^ n) +
              (∑ n ∈ range N, (∑ i ∈ range (n + 1), t₂₁ i * p₁ (n - i)) * r ^ n) +
              ∑ n ∈ range N, (∑ i ∈ range (n + 1), t₂₂ i * p₂ (n - i)) * r ^ n := by
            rw [← sum_add_distrib, ← sum_add_distrib]
            exact sum_congr rfl fun n _ ↦ by rw [hrec₂ n, add_mul, add_mul]
        _ ≤ H₂ + T₂₁ * (∑ n ∈ range N, p₁ n * r ^ n) + T₂₂ * (∑ n ∈ range N, p₂ n * r ^ n) :=
            add_le_add (add_le_add
              (hh₂_sum.sum_le_tsum (range N) fun n _ ↦ mul_nonneg (hh₂ n) (pow_nonneg hr n))
              (sum_range_cauchy_mul_le hr ht₂₁ hp₁ ht₂₁_sum N))
              (sum_range_cauchy_mul_le hr ht₂₂ hp₂ ht₂₂_sum N)
    have hsub₁ := mul_le_mul_of_nonneg_left (hbound₁ N) hT₂₁_nonneg
    rw [le_div_iff₀ hden₂]
    have hcomb : T₂₁ * ((H₁ + T₁₂ * ∑ n ∈ range N, p₂ n * r ^ n) / (1 - T₁₁)) =
        T₂₁ * H₁ / (1 - T₁₁) + (T₂₁ * T₁₂ / (1 - T₁₁)) * ∑ n ∈ range N, p₂ n * r ^ n := by ring
    rw [hcomb] at hsub₁; linarith
  have hp₁_sum : Summable (fun n ↦ p₁ n * r ^ n) := by
    refine summable_of_sum_range_le (fun n ↦ mul_nonneg (hp₁ n) (pow_nonneg hr n))
      (c := (H₁ + T₁₂ * (∑' n, p₂ n * r ^ n)) / (1 - T₁₁)) fun N ↦ (hbound₁ N).trans ?_
    have hT₁₂_nonneg : 0 ≤ T₁₂ := tsum_nonneg fun n ↦ mul_nonneg (ht₁₂ n) (pow_nonneg hr n)
    have hle₂ := hp₂_sum.sum_le_tsum (range N) fun n _ ↦ mul_nonneg (hp₂ n) (pow_nonneg hr n)
    exact div_le_div_of_nonneg_right
      (add_le_add_right (mul_le_mul_of_nonneg_left hle₂ hT₁₂_nonneg) H₁) hden₁.le
  refine ⟨hp₁_sum, hp₂_sum, fun x hx ↦ ?_⟩
  have hp₁_x := summable_mul_pow_of_le hp₁ hp₁_sum hx
  have hp₂_x := summable_mul_pow_of_le hp₂ hp₂_sum hx
  have hp₁_abs := summable_of_abs_le_nonneg hp₁ hp₁_sum hx
  have hp₂_abs := summable_of_abs_le_nonneg hp₂ hp₂_sum hx
  have heq₁ : HasSum (fun n ↦ p₁ n * x ^ n)
      ((∑' n, h₁ n * x ^ n) + (∑' n, t₁₁ n * x ^ n) * (∑' n, p₁ n * x ^ n) +
        (∑' n, t₁₂ n * x ^ n) * (∑' n, p₂ n * x ^ n)) :=
    (((summable_mul_pow_of_le hh₁ hh₁_sum hx).hasSum.add
      (hasSum_cauchy_mul (summable_of_abs_le_nonneg ht₁₁ ht₁₁_sum hx) hp₁_abs)).add
      (hasSum_cauchy_mul (summable_of_abs_le_nonneg ht₁₂ ht₁₂_sum hx) hp₂_abs)).congr_fun
      fun n ↦ by rw [hrec₁ n, add_mul, add_mul]
  have heq₂ : HasSum (fun n ↦ p₂ n * x ^ n)
      ((∑' n, h₂ n * x ^ n) + (∑' n, t₂₁ n * x ^ n) * (∑' n, p₁ n * x ^ n) +
        (∑' n, t₂₂ n * x ^ n) * (∑' n, p₂ n * x ^ n)) :=
    (((summable_mul_pow_of_le hh₂ hh₂_sum hx).hasSum.add
      (hasSum_cauchy_mul (summable_of_abs_le_nonneg ht₂₁ ht₂₁_sum hx) hp₁_abs)).add
      (hasSum_cauchy_mul (summable_of_abs_le_nonneg ht₂₂ ht₂₂_sum hx) hp₂_abs)).congr_fun
      fun n ↦ by rw [hrec₂ n, add_mul, add_mul]
  exact ⟨hp₁_x, hp₂_x, heq₁.tsum_eq, heq₂.tsum_eq⟩

/-! ### 3. Moment & Variance Extraction from Analytic / Rational Generating Functions -/

private lemma summable_pow_mul_ogf (k : ℕ) {p : ℕ → ℝ} {r s : ℝ} (hp : ∀ n, 0 ≤ p n)
    (hsum : Summable (fun n ↦ p n * r ^ n)) (hs0 : 0 ≤ s) (hsr : s < r) :
    Summable (fun n : ℕ ↦ (n : ℝ) ^ k * p n * s ^ n) := by
  have hr_pos : 0 < r := lt_of_le_of_lt hs0 hsr
  have hnorm_lt : ‖s / r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hs0 hr_pos.le)]
    exact (div_lt_one hr_pos).mpr hsr
  obtain ⟨M, hM⟩ := hsum.tendsto_cofinite_zero.bddAbove_range_of_cofinite
  refine ((summable_norm_pow_mul_geometric_of_norm_lt_one k hnorm_lt).mul_left M).of_nonneg_of_le
    (fun n ↦ mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg n) k) (hp n)) (pow_nonneg hs0 n))
    fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg (pow_nonneg (Nat.cast_nonneg n) k) (pow_nonneg (div_nonneg hs0 hr_pos.le) n))]
  calc (n : ℝ) ^ k * p n * s ^ n = (p n * r ^ n) * ((n : ℝ) ^ k * (s / r) ^ n) := by
        rw [div_pow, mul_comm (p n), mul_assoc]
        field_simp [pow_ne_zero n hr_pos.ne']
    _ ≤ M * ((n : ℝ) ^ k * (s / r) ^ n) :=
        mul_le_mul_of_nonneg_right (hM ⟨n, rfl⟩)
          (mul_nonneg (pow_nonneg (Nat.cast_nonneg n) k) (pow_nonneg (div_nonneg hs0 hr_pos.le) n))

private lemma hasDerivAt_power_series_on_Ioo {p : ℕ → ℝ} {r : ℝ} (hr : 1 < r)
    (hp : ∀ n, 0 ≤ p n) (hsum : Summable (fun n ↦ p n * r ^ n)) :
    ∀ x ∈ Ioo (-(1 + r) / 2) ((1 + r) / 2),
      Summable (fun n ↦ p n * (n : ℝ) * x ^ (n - 1)) ∧
      HasDerivAt (fun z ↦ ∑' n, p n * z ^ n) (∑' n, p n * (n : ℝ) * x ^ (n - 1)) x := by
  set s := (1 + r) / 2 with hs_def
  have hsr : s < r := by rw [hs_def]; linarith
  have hs0 : 0 < s := by rw [hs_def]; linarith
  have hu : Summable (fun n : ℕ ↦ (n : ℝ) * p n * s ^ (n - 1)) := by
    refine ((summable_pow_mul_ogf 1 hp hsum hs0.le hsr).mul_left s⁻¹).of_nonneg_of_le
      (fun n ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (hp n)) (pow_nonneg hs0.le (n - 1)))
      fun n ↦ ?_
    rcases n with _ | m
    · simp
    · simp only [Nat.add_sub_cancel, pow_one]
      apply le_of_eq; rw [pow_succ]; field_simp [hs0.ne']
  have hg : ∀ n y, y ∈ Ioo (-s) s →
      HasDerivAt (fun z ↦ p n * z ^ n) (p n * (n : ℝ) * y ^ (n - 1)) y :=
    fun n y _ ↦ by simpa [mul_assoc] using (hasDerivAt_pow n y).const_mul (p n)
  have hg' : ∀ n y, y ∈ Ioo (-s) s →
      ‖p n * (n : ℝ) * y ^ (n - 1)‖ ≤ (n : ℝ) * p n * s ^ (n - 1) := by
    intro n y hy
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hp n),
      abs_of_nonneg (Nat.cast_nonneg n), abs_pow, mul_comm (p n)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg y)
      (abs_le.mpr ⟨hy.1.le, hy.2.le⟩) (n - 1)) (mul_nonneg (Nat.cast_nonneg n) (hp n))
  have hf0 : Summable (fun n ↦ p n * (0 : ℝ) ^ n) :=
    summable_mul_pow_of_le hp hsum (by simp [zero_le_one.trans hr.le])
  rw [show -(1 + r) / 2 = -s by rw [hs_def]; ring]
  exact fun x hx ↦ ⟨Summable.of_norm_bounded hu fun n ↦ hg' n x hx,
    hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hg hg'
      ⟨by linarith, hs0⟩ hf0 hx⟩

private lemma hasDerivAt_second_power_series_at_one {p : ℕ → ℝ} {r : ℝ} (hr : 1 < r)
    (hp : ∀ n, 0 ≤ p n) (hsum : Summable (fun n ↦ p n * r ^ n)) :
    Summable (fun n ↦ p n * (n : ℝ) * ((n - 1 : ℕ) : ℝ)) ∧
      HasDerivAt (fun z ↦ ∑' n, p n * (n : ℝ) * z ^ (n - 1))
        (∑' n, p n * (n : ℝ) * ((n - 1 : ℕ) : ℝ)) 1 := by
  set s := (1 + r) / 2 with hs_def
  have hs1 : 1 < s := by rw [hs_def]; linarith
  have hsr : s < r := by rw [hs_def]; linarith
  have hs0 : 0 < s := by linarith
  have hu : Summable (fun n ↦ p n * (n : ℝ) * ((n - 1 : ℕ) : ℝ) * s ^ (n - 2)) := by
    refine ((summable_pow_mul_ogf 2 hp hsum hs0.le hsr).mul_left ((s ^ 2)⁻¹)).of_nonneg_of_le
      (fun n ↦ mul_nonneg (mul_nonneg (mul_nonneg (hp n) (Nat.cast_nonneg n))
        (Nat.cast_nonneg _)) (pow_nonneg hs0.le _)) fun n ↦ ?_
    rcases n with _ | _ | m
    · simp
    · simp only [Nat.sub_self, Nat.cast_zero, mul_zero, zero_mul]
      exact mul_nonneg (inv_nonneg.mpr (pow_nonneg hs0.le 2))
        (mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg 1) 2) (hp 1)) (pow_nonneg hs0.le 1))
    · simp only [Nat.add_sub_cancel]
      have hcoef : p (m + 2) * (↑(m + 2) : ℝ) * (↑(m + 1) : ℝ) ≤
          (↑(m + 2) : ℝ) ^ 2 * p (m + 2) := by
        have hm1 : (↑(m + 1) : ℝ) ≤ (↑(m + 2) : ℝ) := by exact_mod_cast Nat.le_succ (m + 1)
        calc p (m + 2) * (↑(m + 2) : ℝ) * (↑(m + 1) : ℝ)
            ≤ p (m + 2) * (↑(m + 2) : ℝ) * (↑(m + 2) : ℝ) :=
              mul_le_mul_of_nonneg_left hm1 (mul_nonneg (hp (m + 2)) (Nat.cast_nonneg _))
          _ = (↑(m + 2) : ℝ) ^ 2 * p (m + 2) := by ring
      calc p (m + 2) * (↑(m + 2) : ℝ) * (↑(m + 1) : ℝ) * s ^ m
          ≤ (↑(m + 2) : ℝ) ^ 2 * p (m + 2) * s ^ m :=
            mul_le_mul_of_nonneg_right hcoef (pow_nonneg hs0.le m)
        _ = (s ^ 2)⁻¹ * ((↑(m + 2) : ℝ) ^ 2 * p (m + 2) * s ^ (m + 2)) := by
            rw [pow_add]; field_simp [hs0.ne']
  have hg : ∀ n y, y ∈ Ioo (-s) s → HasDerivAt (fun z ↦ p n * (n : ℝ) * z ^ (n - 1))
      (p n * (n : ℝ) * ((n - 1 : ℕ) : ℝ) * y ^ (n - 2)) y := fun n y _ ↦ by
    simpa only [show n - 1 - 1 = n - 2 from rfl, mul_assoc] using
      (hasDerivAt_pow (n - 1) y).const_mul (p n * (n : ℝ))
  have hg' : ∀ n y, y ∈ Ioo (-s) s → ‖p n * (n : ℝ) * ((n - 1 : ℕ) : ℝ) * y ^ (n - 2)‖ ≤
      p n * (n : ℝ) * ((n - 1 : ℕ) : ℝ) * s ^ (n - 2) := by
    intro n y hy
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (mul_nonneg (mul_nonneg (hp n) (Nat.cast_nonneg n)) (Nat.cast_nonneg _)),
      abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg y)
      (abs_le.mpr ⟨hy.1.le, hy.2.le⟩) (n - 2))
      (mul_nonneg (mul_nonneg (hp n) (Nat.cast_nonneg n)) (Nat.cast_nonneg _))
  have h1_mem : (1 : ℝ) ∈ Ioo (-s) s := ⟨by linarith, hs1⟩
  have hf1 := (hasDerivAt_power_series_on_Ioo hr hp hsum 1 ⟨by linarith, hs1⟩).1
  have hsum2 := Summable.of_norm_bounded hu fun n ↦ hg' n 1 h1_mem
  have hd2 := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hg hg'
    h1_mem hf1 h1_mem
  simp only [one_pow, mul_one] at hsum2 hd2
  exact ⟨hsum2, hd2⟩

/-- Evaluation at `x = 1` of a nonnegative power series with radius `r > 1` matching `F` at `1`. -/
theorem hasSum_of_ogf {p : ℕ → ℝ} {r : ℝ} {F : ℝ → ℝ} (hr : 1 < r) (hp : ∀ n, 0 ≤ p n)
    (hsum : Summable (fun n ↦ p n * r ^ n)) (hF1 : (∑' n, p n * (1 : ℝ) ^ n) = F 1) :
    HasSum p (F 1) := by
  have hp1 : Summable (fun n ↦ p n * (1 : ℝ) ^ n) :=
    summable_mul_pow_of_le hp hsum (by rw [abs_one]; exact hr.le)
  rw [← hF1]
  simpa using hp1.hasSum

/-- Total sum `∑' n, p n = F 1` of a nonnegative power series with radius `r > 1`. -/
theorem tsum_of_ogf {p : ℕ → ℝ} {r : ℝ} {F : ℝ → ℝ} (hr : 1 < r) (hp : ∀ n, 0 ≤ p n)
    (hsum : Summable (fun n ↦ p n * r ^ n)) (hF1 : (∑' n, p n * (1 : ℝ) ^ n) = F 1) :
    ∑' n, p n = F 1 :=
  (hasSum_of_ogf hr hp hsum hF1).tsum_eq

/-- First moment `HasSum (fun n : ℕ ↦ (n : ℝ) * p n) d1` from the derivative `d1 = F'(1)` of an
ordinary generating function agreeing with `∑' n, p n * x ^ n` near `x = 1`. -/
theorem hasSum_mul_of_ogf {p : ℕ → ℝ} {r ε d1 : ℝ} {F : ℝ → ℝ} (hr : 1 < r) (hε : 0 < ε)
    (hp : ∀ n, 0 ≤ p n) (hsum : Summable (fun n ↦ p n * r ^ n))
    (hF : ∀ x ∈ Ioo (1 - ε) (1 + ε), (∑' n, p n * x ^ n) = F x) (hd1 : HasDerivAt F d1 1) :
    HasSum (fun n : ℕ ↦ (n : ℝ) * p n) d1 := by
  obtain ⟨hsum_d1, hps_d1⟩ := hasDerivAt_power_series_on_Ioo hr hp hsum 1 ⟨by linarith, by linarith⟩
  have hev : (fun z ↦ ∑' n, p n * z ^ n) =ᶠ[𝓝 1] F :=
    Filter.eventuallyEq_of_mem (Ioo_mem_nhds (by linarith) (by linarith)) hF
  rw [← hps_d1.unique (hd1.congr_of_eventuallyEq hev)]
  exact hsum_d1.hasSum.congr_fun fun n ↦ by simp [mul_comm]

/-- First moment `∑' n : ℕ, (n : ℝ) * p n = d1` from the derivative `d1 = F'(1)`. -/
theorem tsum_mul_of_ogf {p : ℕ → ℝ} {r ε d1 : ℝ} {F : ℝ → ℝ} (hr : 1 < r) (hε : 0 < ε)
    (hp : ∀ n, 0 ≤ p n) (hsum : Summable (fun n ↦ p n * r ^ n))
    (hF : ∀ x ∈ Ioo (1 - ε) (1 + ε), (∑' n, p n * x ^ n) = F x) (hd1 : HasDerivAt F d1 1) :
    ∑' n : ℕ, (n : ℝ) * p n = d1 :=
  (hasSum_mul_of_ogf hr hε hp hsum hF hd1).tsum_eq

/-- Second factorial moment `HasSum (fun n : ℕ ↦ (n : ℝ) * ((n : ℝ) - 1) * p n) d2` from the second
derivative `d2 = F''(1)` of an ordinary generating function agreeing with `∑' n, p n * x ^ n` near
`x = 1`. -/
theorem hasSum_mul_sub_one_of_ogf {p : ℕ → ℝ} {r ε d2 : ℝ} {F F' : ℝ → ℝ} (hr : 1 < r)
    (hε : 0 < ε) (hp : ∀ n, 0 ≤ p n) (hsum : Summable (fun n ↦ p n * r ^ n))
    (hF : ∀ x ∈ Ioo (1 - ε) (1 + ε), (∑' n, p n * x ^ n) = F x)
    (hF' : ∀ x ∈ Ioo (1 - ε) (1 + ε), HasDerivAt F (F' x) x) (hd2 : HasDerivAt F' d2 1) :
    HasSum (fun n : ℕ ↦ (n : ℝ) * ((n : ℝ) - 1) * p n) d2 := by
  obtain ⟨hsum2, hps_d2⟩ := hasDerivAt_second_power_series_at_one hr hp hsum
  set δ := min ε ((r - 1) / 2)
  have hδ : 0 < δ := lt_min hε (by linarith)
  have hev' : (fun z ↦ ∑' n, p n * (n : ℝ) * z ^ (n - 1)) =ᶠ[𝓝 1] F' := by
    refine Filter.eventuallyEq_of_mem (Ioo_mem_nhds (by linarith : 1 - δ < 1)
      (by linarith : 1 < 1 + δ)) fun x hx ↦ ?_
    have hδ_le : δ ≤ ε := min_le_left _ _
    have hδr : δ ≤ (r - 1) / 2 := min_le_right _ _
    have hx_eps : x ∈ Ioo (1 - ε) (1 + ε) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hps_x := (hasDerivAt_power_series_on_Ioo hr hp hsum x
      ⟨by linarith [hx.1], by linarith [hx.2]⟩).2
    exact hps_x.unique ((hF' x hx_eps).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx_eps) hF))
  rw [← hps_d2.unique (hd2.congr_of_eventuallyEq hev')]
  refine hsum2.hasSum.congr_fun fun n ↦ ?_
  rcases n with _ | m
  · simp
  · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]; ring

/-- Second factorial moment `∑' n : ℕ, (n : ℝ) * ((n : ℝ) - 1) * p n = d2` from `d2 = F''(1)`. -/
theorem tsum_mul_sub_one_of_ogf {p : ℕ → ℝ} {r ε d2 : ℝ} {F F' : ℝ → ℝ} (hr : 1 < r)
    (hε : 0 < ε) (hp : ∀ n, 0 ≤ p n) (hsum : Summable (fun n ↦ p n * r ^ n))
    (hF : ∀ x ∈ Ioo (1 - ε) (1 + ε), (∑' n, p n * x ^ n) = F x)
    (hF' : ∀ x ∈ Ioo (1 - ε) (1 + ε), HasDerivAt F (F' x) x) (hd2 : HasDerivAt F' d2 1) :
    ∑' n : ℕ, (n : ℝ) * ((n : ℝ) - 1) * p n = d2 :=
  (hasSum_mul_sub_one_of_ogf hr hε hp hsum hF hF' hd2).tsum_eq

/-- Second moment and variance extraction `d2 + d1 - d1 ^ 2` from `F(1) = 1`, `F'(1) = d1`, and
`F''(1) = d2` for a probability generating function with radius `r > 1`. -/
theorem hasSum_variance_of_ogf {p : ℕ → ℝ} {r ε d1 d2 : ℝ} {F F' : ℝ → ℝ} (hr : 1 < r)
    (hε : 0 < ε) (hp : ∀ n, 0 ≤ p n) (hsum : Summable (fun n ↦ p n * r ^ n))
    (hF : ∀ x ∈ Ioo (1 - ε) (1 + ε), (∑' n, p n * x ^ n) = F x) (hF1 : F 1 = 1)
    (hF' : ∀ x ∈ Ioo (1 - ε) (1 + ε), HasDerivAt F (F' x) x)
    (hd1 : F' 1 = d1) (hd2 : HasDerivAt F' d2 1) :
    HasSum (fun n : ℕ ↦ (n : ℝ) ^ 2 * p n) (d2 + d1) ∧
      HasSum (fun n : ℕ ↦ ((n : ℝ) - d1) ^ 2 * p n) (d2 + d1 - d1 ^ 2) ∧
      ∑' n : ℕ, ((n : ℝ) - d1) ^ 2 * p n = d2 + d1 - d1 ^ 2 := by
  have h1_eps : (1 : ℝ) ∈ Ioo (1 - ε) (1 + ε) := ⟨by linarith, by linarith⟩
  have h0 : HasSum p 1 := hF1 ▸ hasSum_of_ogf hr hp hsum (hF 1 h1_eps)
  have h1 : HasSum (fun n : ℕ ↦ (n : ℝ) * p n) d1 :=
    hd1 ▸ hasSum_mul_of_ogf hr hε hp hsum hF (hF' 1 h1_eps)
  have h2 := hasSum_mul_sub_one_of_ogf hr hε hp hsum hF hF' hd2
  have hsq : HasSum (fun n : ℕ ↦ (n : ℝ) ^ 2 * p n) (d2 + d1) :=
    (h2.add h1).congr_fun fun n ↦ by ring
  have hvar : HasSum (fun n : ℕ ↦ ((n : ℝ) - d1) ^ 2 * p n) (d2 + d1 - d1 ^ 2) := by
    have hcomb := (hsq.sub (h1.mul_left (2 * d1))).add (h0.mul_left (d1 ^ 2))
    rw [show d2 + d1 - 2 * d1 * d1 + d1 ^ 2 * 1 = d2 + d1 - d1 ^ 2 by ring] at hcomb
    exact hcomb.congr_fun fun n ↦ by ring
  exact ⟨hsq, hvar, hvar.tsum_eq⟩

/-- Direct quotient-rule probability, mean, and variance extractor for a rational ordinary
generating function `A x / B x` with `A 1 = B 1 ≠ 0` and radius of convergence `r > 1`. -/
theorem moments_of_rational_ogf {p : ℕ → ℝ} {r ε : ℝ} {A A' A'' B B' B'' : ℝ → ℝ}
    (hr : 1 < r) (hε : 0 < ε) (hp : ∀ n, 0 ≤ p n) (hsum : Summable (fun n ↦ p n * r ^ n))
    (hAB : ∀ x ∈ Ioo (1 - ε) (1 + ε), B x ≠ 0 ∧ (∑' n, p n * x ^ n) = A x / B x)
    (hderiv1 : ∀ x ∈ Ioo (1 - ε) (1 + ε), HasDerivAt A (A' x) x ∧ HasDerivAt B (B' x) x)
    (hderiv2 : HasDerivAt A' (A'' 1) 1 ∧ HasDerivAt B' (B'' 1) 1) (hAB1 : A 1 = B 1) :
    (∑' n, p n = 1) ∧
      (∑' n : ℕ, (n : ℝ) * p n = (A' 1 - B' 1) / B 1) ∧
      (∑' n : ℕ, ((n : ℝ) - (A' 1 - B' 1) / B 1) ^ 2 * p n =
        (A'' 1 - B'' 1 - 2 * ((A' 1 - B' 1) / B 1) * B' 1) / B 1 +
          (A' 1 - B' 1) / B 1 - ((A' 1 - B' 1) / B 1) ^ 2) := by
  have h1_mem : (1 : ℝ) ∈ Ioo (1 - ε) (1 + ε) := ⟨by linarith, by linarith⟩
  have hB1 : B 1 ≠ 0 := (hAB 1 h1_mem).1
  let F : ℝ → ℝ := fun x ↦ A x / B x
  let F' : ℝ → ℝ := fun x ↦ (A' x * B x - A x * B' x) / B x ^ 2
  have hF1 : F 1 = 1 := by simp [F, hAB1, div_self hB1]
  have hF' : ∀ x ∈ Ioo (1 - ε) (1 + ε), HasDerivAt F (F' x) x :=
    fun x hx ↦ (hderiv1 x hx).1.div (hderiv1 x hx).2 (hAB x hx).1
  set μ := (A' 1 - B' 1) / B 1 with hμ_def
  have hF'1 : F' 1 = μ := by dsimp [F']; rw [hμ_def, hAB1]; field_simp [hB1]
  have hnum_deriv : HasDerivAt (fun x ↦ A' x * B x - A x * B' x) ((A'' 1 - B'' 1) * B 1) 1 := by
    convert (hderiv2.1.mul (hderiv1 1 h1_mem).2).sub ((hderiv1 1 h1_mem).1.mul hderiv2.2) using 1
    rw [hAB1]; ring
  have hden_deriv : HasDerivAt (fun x ↦ B x ^ 2) (2 * B 1 * B' 1) 1 := by
    convert (hderiv1 1 h1_mem).2.pow 2 using 1; ring
  set d2 := (A'' 1 - B'' 1 - 2 * μ * B' 1) / B 1 with hd2_def
  have hd2 : HasDerivAt F' d2 1 := by
    convert hnum_deriv.div hden_deriv (pow_ne_zero 2 hB1) using 1
    rw [hd2_def, hμ_def, hAB1]; field_simp [hB1]
  exact ⟨hF1 ▸ tsum_of_ogf hr hp hsum (hAB 1 h1_mem).2,
    hF'1 ▸ tsum_mul_of_ogf hr hε hp hsum (fun x hx ↦ (hAB x hx).2) (hF' 1 h1_mem),
    (hasSum_variance_of_ogf hr hε hp hsum (fun x hx ↦ (hAB x hx).2) hF1 hF' hF'1 hd2).2.2⟩

/-- Polynomial generating-function moment and variance extractor: when `∑' n, p n * x ^ n` agrees
with `A.eval x / B.eval x` near `x = 1` with `A.eval 1 = B.eval 1 ≠ 0` and radius `r > 1`, total
sum, mean, and variance follow automatically from `Polynomial.derivative`. -/
theorem moments_of_poly_ogf {p : ℕ → ℝ} {r ε : ℝ} (A B : ℝ[X])
    (hr : 1 < r) (hε : 0 < ε) (hp : ∀ n, 0 ≤ p n) (hsum : Summable (fun n ↦ p n * r ^ n))
    (hB1 : B.eval 1 ≠ 0) (hAB1 : A.eval 1 = B.eval 1)
    (hAB : ∀ x ∈ Ioo (1 - ε) (1 + ε), (∑' n, p n * x ^ n) = A.eval x / B.eval x) :
    let μ := (A.derivative.eval 1 - B.derivative.eval 1) / B.eval 1
    let d2 := (A.derivative.derivative.eval 1 - B.derivative.derivative.eval 1 -
      2 * μ * B.derivative.eval 1) / B.eval 1
    (∑' n, p n = 1) ∧ (∑' n : ℕ, (n : ℝ) * p n = μ) ∧
      (∑' n : ℕ, ((n : ℝ) - μ) ^ 2 * p n = d2 + μ - μ ^ 2) := by
  obtain ⟨δ₁, hδ₁, hB_ne⟩ := Metric.eventually_nhds_iff.mp
    ((B.hasDerivAt 1).continuousAt.eventually_ne hB1)
  set δ := min ε (δ₁ / 2)
  refine moments_of_rational_ogf hr (lt_min hε (half_pos hδ₁)) hp hsum
    (A := fun x ↦ A.eval x) (A' := fun x ↦ A.derivative.eval x)
    (A'' := fun x ↦ A.derivative.derivative.eval x)
    (B := fun x ↦ B.eval x) (B' := fun x ↦ B.derivative.eval x)
    (B'' := fun x ↦ B.derivative.derivative.eval x) ?_
    (fun x _ ↦ ⟨A.hasDerivAt x, B.hasDerivAt x⟩)
    ⟨A.derivative.hasDerivAt 1, B.derivative.hasDerivAt 1⟩ hAB1
  intro x hx
  have hδ_le : δ ≤ ε := min_le_left _ _
  have hδ2 : δ ≤ δ₁ / 2 := min_le_right _ _
  refine ⟨hB_ne ?_, hAB x ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

end Papers.arxiv_2207_00539
