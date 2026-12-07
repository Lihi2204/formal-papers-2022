module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siva Athreya, Nitya Gadhiwala, Ritvik R.
   Radhakrishnan, "Elliptic Harnack Inequality for ${\mathbb{Z}}^d$", arXiv:2201.11947 (v2),
   https://arxiv.org/abs/2201.11947, DOI: https://doi.org/10.2140/involve.2022.15.687. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_11947.KilledGaussian

/-!
# Uniform Green Function Inequality on Lattice Balls for $d \ge 3$

This module formalizes discrete integral-comparison estimates, diffusive ball exit-time tails, and
Proposition 2.2(a) (`\label{p:ugi}`, `\label{eq:ugid}`) of `arXiv:2201.11947v2` on $\mathbb{Z}^d$
(`Fin d → ℤ`) under standard Lean axioms:
1. **Discrete integral-comparison bounds**: telescoping bounds for $\sum n^{-d/2}$ ($d \ge 3$),
   harmonic series bounds $\sum_{n = A}^B n^{-1}$ via `Real.log`, polynomial-times-exponential
   bounds $t^{d/2} \exp(-c t) \le C$, and diffusive exit-time tails on $B(x_0, R)$.
2. **Uniform Green inequality for $d \ge 3$ (`\label{eq:ugid}`)**:
   $G_1 r^{-(d - 2)} \le g_{B(x_0, R)}(x, y) \le G_2 r^{-(d - 2)}$ for all $R \ge 2$ and
   $x, y \in B(x_0, R / 2)$, where $r = \max\{1, d(x, y)\}$.

## Main declarations

- `Papers.«arxiv-2201.11947».exists_killedGreen_latticeBall_bounds_ge_three`

## Source correspondence

- `arXiv:2201.11947v2` (`arxiv_submissionv3.tex`): Proposition 2.2(a)
  (`\label{p:ugi}`, `\label{eq:ugid}`), Section 4 (`\label{sec:ugi}`, `\label{eq:int}`).

-/

public section
noncomputable section
namespace Papers.arxiv_2201_11947

open Combinatorics.Grid Filter Function MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory
  Set TauCeti.Probability
open scoped ENNReal Finset

/-! ### 1. Telescoping Series, Polynomial-Exponential, and Diffusive Exit-Tail Bounds -/

section AuxBounds

private lemma rpow_sub_rpow_bounds {α a b : ℝ} (hα : 0 < α) (ha : 0 < a) (hab : a < b) :
    α * (b - a) * b ^ (-α - 1) ≤ a ^ (-α) - b ^ (-α) ∧
      a ^ (-α) - b ^ (-α) ≤ α * (b - a) * a ^ (-α - 1) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ (-α)) (Set.Icc a b) := fun x hx ↦
    (Real.continuousAt_rpow_const x (-α) (Or.inl (ha.trans_le hx.1).ne')).continuousWithinAt
  have hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt (fun t : ℝ ↦ t ^ (-α)) ((-α) * x ^ (-α - 1)) x :=
    fun x hx ↦ Real.hasDerivAt_rpow_const (Or.inl (ha.trans hx.1).ne')
  obtain ⟨c, ⟨hac, hcb⟩, hslope⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ (-α))
    (fun x ↦ (-α) * x ^ (-α - 1)) hab hcont hderiv
  have hc_pos : 0 < c := ha.trans hac
  have hdiff : a ^ (-α) - b ^ (-α) = α * (b - a) * c ^ (-α - 1) := by
    have h1 := (div_eq_iff (sub_ne_zero.mpr hab.ne')).mp hslope.symm
    linarith [show (-α) * c ^ (-α - 1) * (b - a) = -(α * (b - a) * c ^ (-α - 1)) by ring]
  have hmon1 : b ^ (-α - 1) ≤ c ^ (-α - 1) :=
    Real.rpow_le_rpow_of_nonpos hc_pos hcb.le (by linarith)
  have hmon2 : c ^ (-α - 1) ≤ a ^ (-α - 1) :=
    Real.rpow_le_rpow_of_nonpos ha hac.le (by linarith)
  rw [hdiff]
  exact ⟨mul_le_mul_of_nonneg_left hmon1 (by positivity),
    mul_le_mul_of_nonneg_left hmon2 (by positivity)⟩

private lemma sum_Icc_rpow_neg_half_ge {d : ℕ} (hd : 3 ≤ d) {A B : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B) :
    (2 / ((d : ℝ) - 2)) *
        ((A : ℝ) ^ (-(((d : ℝ) / 2) - 1)) - ((B + 1 : ℕ) : ℝ) ^ (-(((d : ℝ) / 2) - 1))) ≤
      ∑ n ∈ Finset.Icc A B, ((n : ℝ) ^ ((d : ℝ) / 2))⁻¹ := by
  let α : ℝ := (d : ℝ) / 2 - 1
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hα : 0 < α := by dsimp [α]; linarith
  have hterm (k : ℕ) :
      ((A + k : ℕ) : ℝ) ^ (-α) - ((A + (k + 1) : ℕ) : ℝ) ^ (-α) ≤
        α * (((A + k : ℕ) : ℝ) ^ ((d : ℝ) / 2))⁻¹ := by
    have ha : (0 : ℝ) < (A + k : ℕ) := Nat.cast_pos.mpr (by omega)
    have hab : ((A + k : ℕ) : ℝ) < ((A + (k + 1) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : A + k < A + (k + 1))
    have hsub1 : ((A + (k + 1) : ℕ) : ℝ) - ((A + k : ℕ) : ℝ) = 1 := by push_cast; ring
    have hexp : -α - 1 = -((d : ℝ) / 2) := by dsimp [α]; ring
    have h2 := (rpow_sub_rpow_bounds hα ha hab).2
    rw [hsub1, mul_one, hexp] at h2
    rw [← Real.rpow_neg ha.le]
    exact h2
  obtain ⟨K, rfl⟩ : ∃ K, B = A + K := ⟨B - A, by omega⟩
  have hsum_eq : ∑ n ∈ Finset.Icc A (A + K), ((n : ℝ) ^ ((d : ℝ) / 2))⁻¹ =
      ∑ k ∈ Finset.range (K + 1), (((A + k : ℕ) : ℝ) ^ ((d : ℝ) / 2))⁻¹ := by
    refine Finset.sum_nbij (fun n ↦ n - A)
      (fun n hn ↦ by have := Finset.mem_Icc.mp hn; exact Finset.mem_range.mpr (by omega))
      (fun n₁ hn₁ n₂ hn₂ h ↦ by
        have := Finset.mem_Icc.mp hn₁; have := Finset.mem_Icc.mp hn₂; dsimp only at h; omega)
      (fun k hk ↦ ⟨A + k,
        by have := Finset.mem_range.mp hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        by dsimp only; omega⟩)
      (fun n hn ↦ by
        have := Finset.mem_Icc.mp hn
        congr 2; exact_mod_cast (by omega : n = A + (n - A)))
  have htel : (A : ℝ) ^ (-α) - ((A + (K + 1) : ℕ) : ℝ) ^ (-α) ≤
      α * ∑ k ∈ Finset.range (K + 1), (((A + k : ℕ) : ℝ) ^ ((d : ℝ) / 2))⁻¹ := by
    rw [Finset.mul_sum]
    have h1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.range (K + 1)) ↦ hterm k
    have h2 : ∑ k ∈ Finset.range (K + 1),
        (((A + k : ℕ) : ℝ) ^ (-α) - ((A + (k + 1) : ℕ) : ℝ) ^ (-α)) =
        ((A + 0 : ℕ) : ℝ) ^ (-α) - ((A + (K + 1) : ℕ) : ℝ) ^ (-α) :=
      Finset.sum_range_sub' (fun k ↦ ((A + k : ℕ) : ℝ) ^ (-α)) (K + 1)
    rw [h2] at h1
    simpa [Nat.add_zero] using h1
  rw [hsum_eq, show (2 : ℝ) / ((d : ℝ) - 2) = α⁻¹ by dsimp [α]; field_simp]
  dsimp [α] at htel ⊢
  exact (inv_mul_le_iff₀ hα).mpr (by simpa [add_assoc] using htel)

private lemma sum_Icc_rpow_neg_half_le {d : ℕ} (hd : 3 ≤ d) {M B : ℕ} (hM : 1 ≤ M) (hMB : M ≤ B) :
    ∑ n ∈ Finset.Icc (M + 1) (B + 1), ((n : ℝ) ^ ((d : ℝ) / 2))⁻¹ ≤
      (2 / ((d : ℝ) - 2)) * (M : ℝ) ^ (-(((d : ℝ) / 2) - 1)) := by
  let α : ℝ := (d : ℝ) / 2 - 1
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hα : 0 < α := by dsimp [α]; linarith
  have hterm (k : ℕ) :
      α * (((M + (k + 1) : ℕ) : ℝ) ^ ((d : ℝ) / 2))⁻¹ ≤
        ((M + k : ℕ) : ℝ) ^ (-α) - ((M + (k + 1) : ℕ) : ℝ) ^ (-α) := by
    have ha : (0 : ℝ) < (M + k : ℕ) := Nat.cast_pos.mpr (by omega)
    have hab : ((M + k : ℕ) : ℝ) < ((M + (k + 1) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : M + k < M + (k + 1))
    have hsub1 : ((M + (k + 1) : ℕ) : ℝ) - ((M + k : ℕ) : ℝ) = 1 := by push_cast; ring
    have hexp : -α - 1 = -((d : ℝ) / 2) := by dsimp [α]; ring
    have h1 := (rpow_sub_rpow_bounds hα ha hab).1
    rw [hsub1, mul_one, hexp, Real.rpow_neg (by positivity)] at h1
    exact h1
  obtain ⟨K, rfl⟩ : ∃ K, B = M + K := ⟨B - M, by omega⟩
  have hsum_eq : ∑ n ∈ Finset.Icc (M + 1) (M + K + 1), ((n : ℝ) ^ ((d : ℝ) / 2))⁻¹ =
      ∑ k ∈ Finset.range (K + 1), (((M + (k + 1) : ℕ) : ℝ) ^ ((d : ℝ) / 2))⁻¹ := by
    refine Finset.sum_nbij (fun n ↦ n - (M + 1))
      (fun n hn ↦ by have := Finset.mem_Icc.mp hn; exact Finset.mem_range.mpr (by omega))
      (fun n₁ hn₁ n₂ hn₂ h ↦ by
        have := Finset.mem_Icc.mp hn₁; have := Finset.mem_Icc.mp hn₂; dsimp only at h; omega)
      (fun k hk ↦ ⟨M + (k + 1),
        by have := Finset.mem_range.mp hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        by dsimp only; omega⟩)
      (fun n hn ↦ by
        have := Finset.mem_Icc.mp hn
        congr 2; exact_mod_cast (by omega : n = M + (n - (M + 1) + 1)))
  have htel : α * ∑ k ∈ Finset.range (K + 1), (((M + (k + 1) : ℕ) : ℝ) ^ ((d : ℝ) / 2))⁻¹ ≤
      (M : ℝ) ^ (-α) := by
    rw [Finset.mul_sum]
    have h1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.range (K + 1)) ↦ hterm k
    have h2 : ∑ k ∈ Finset.range (K + 1),
        (((M + k : ℕ) : ℝ) ^ (-α) - ((M + (k + 1) : ℕ) : ℝ) ^ (-α)) =
        ((M + 0 : ℕ) : ℝ) ^ (-α) - ((M + (K + 1) : ℕ) : ℝ) ^ (-α) :=
      Finset.sum_range_sub' (fun k ↦ ((M + k : ℕ) : ℝ) ^ (-α)) (K + 1)
    have hnonneg : 0 ≤ ((M + (K + 1) : ℕ) : ℝ) ^ (-α) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    rw [h2] at h1
    simp only [Nat.add_zero] at h1
    linarith
  rw [hsum_eq, show (2 : ℝ) / ((d : ℝ) - 2) = α⁻¹ by dsimp [α]; field_simp]
  dsimp [α] at htel ⊢
  exact (le_inv_mul_iff₀ hα).mpr (by simpa [mul_comm] using htel)

private lemma log_succ_sub_log_bounds {x : ℝ} (hx : 0 < x) :
    1 / (x + 1) ≤ Real.log (x + 1) - Real.log x ∧ Real.log (x + 1) - Real.log x ≤ 1 / x := by
  refine ⟨?_, ?_⟩
  · have h1 := Real.log_le_sub_one_of_pos (div_pos hx (by linarith : 0 < x + 1))
    rw [Real.log_div hx.ne' (by linarith : x + 1 ≠ 0)] at h1
    have h2 : x / (x + 1) - 1 = -(1 / (x + 1)) := by field_simp; ring
    linarith
  · have h1 := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < x + 1) hx)
    rw [Real.log_div (by linarith : x + 1 ≠ 0) hx.ne'] at h1
    have h2 : (x + 1) / x - 1 = 1 / x := by field_simp; ring
    linarith

theorem log_sub_log_le_sum_Icc_inv {A B : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B) :
    Real.log ((B + 1 : ℕ) : ℝ) - Real.log (A : ℝ) ≤
      ∑ n ∈ Finset.Icc A B, ((n : ℝ))⁻¹ := by
  obtain ⟨K, rfl⟩ : ∃ K, B = A + K := ⟨B - A, by omega⟩
  have hsum_eq : ∑ n ∈ Finset.Icc A (A + K), ((n : ℝ))⁻¹ =
      ∑ k ∈ Finset.range (K + 1), (((A + k : ℕ) : ℝ))⁻¹ := by
    refine Finset.sum_nbij (fun n ↦ n - A)
      (fun n hn ↦ by have := Finset.mem_Icc.mp hn; exact Finset.mem_range.mpr (by omega))
      (fun n₁ hn₁ n₂ hn₂ h ↦ by
        have := Finset.mem_Icc.mp hn₁; have := Finset.mem_Icc.mp hn₂; dsimp only at h; omega)
      (fun k hk ↦ ⟨A + k,
        by have := Finset.mem_range.mp hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        by dsimp only; omega⟩)
      (fun n hn ↦ by
        have := Finset.mem_Icc.mp hn
        congr 1; exact_mod_cast (by omega : n = A + (n - A)))
  rw [hsum_eq]
  have h1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.range (K + 1)) ↦ by
    have h := (log_succ_sub_log_bounds (Nat.cast_pos.mpr (by omega : 0 < A + k))).2
    rw [one_div] at h
    exact_mod_cast h
  have h2 : ∑ k ∈ Finset.range (K + 1),
      (Real.log ((A + k + 1 : ℕ) : ℝ) - Real.log ((A + k : ℕ) : ℝ)) =
      Real.log ((A + K + 1 : ℕ) : ℝ) - Real.log ((A + 0 : ℕ) : ℝ) :=
    Finset.sum_range_sub (fun k ↦ Real.log ((A + k : ℕ) : ℝ)) (K + 1)
  rw [h2, Nat.add_zero] at h1
  exact h1

theorem sum_Icc_inv_le_log_sub_log {A B : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B) :
    ∑ n ∈ Finset.Icc (A + 1) B, ((n : ℝ))⁻¹ ≤ Real.log (B : ℝ) - Real.log (A : ℝ) := by
  obtain ⟨K, rfl⟩ : ∃ K, B = A + K := ⟨B - A, by omega⟩
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp
  · have hsum_eq : ∑ n ∈ Finset.Icc (A + 1) (A + K), ((n : ℝ))⁻¹ =
        ∑ k ∈ Finset.range K, (((A + (k + 1) : ℕ) : ℝ))⁻¹ := by
      refine Finset.sum_nbij (fun n ↦ n - (A + 1))
        (fun n hn ↦ by have := Finset.mem_Icc.mp hn; exact Finset.mem_range.mpr (by omega))
        (fun n₁ hn₁ n₂ hn₂ h ↦ by
          have := Finset.mem_Icc.mp hn₁; have := Finset.mem_Icc.mp hn₂; dsimp only at h; omega)
        (fun k hk ↦ ⟨A + (k + 1),
          by have := Finset.mem_range.mp hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
          by dsimp only; omega⟩)
        (fun n hn ↦ by
          have := Finset.mem_Icc.mp hn
          congr 1; exact_mod_cast (by omega : n = A + (n - (A + 1) + 1)))
    rw [hsum_eq]
    have h1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.range K) ↦ by
      have h := (log_succ_sub_log_bounds (Nat.cast_pos.mpr (by omega : 0 < A + k))).1
      rw [one_div] at h
      exact_mod_cast h
    have h2 : ∑ k ∈ Finset.range K,
        (Real.log ((A + k + 1 : ℕ) : ℝ) - Real.log ((A + k : ℕ) : ℝ)) =
        Real.log ((A + K : ℕ) : ℝ) - Real.log ((A + 0 : ℕ) : ℝ) :=
      Finset.sum_range_sub (fun k ↦ Real.log ((A + k : ℕ) : ℝ)) K
    rw [h2, Nat.add_zero] at h1
    simpa only [add_assoc] using h1

theorem rpow_half_mul_exp_neg_le (d : ℕ) {c : ℝ} (hc : 0 < c) {t : ℝ} (ht : 0 ≤ t) :
    t ^ ((d : ℝ) / 2) * Real.exp (-c * t) ≤ 1 + (d.factorial : ℝ) / c ^ d := by
  have hexp_nn : 0 ≤ Real.exp (-c * t) := Real.exp_nonneg _
  have hexp_le1 : Real.exp (-c * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have hpow_d : t ^ d * Real.exp (-c * t) ≤ (d.factorial : ℝ) / c ^ d := by
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ c * t) (d + 1)
    have hterm : (c * t) ^ d / (d.factorial : ℝ) ≤ Real.exp (c * t) :=
      (Finset.single_le_sum (fun i _ ↦ by positivity)
        (Finset.mem_range.mpr (Nat.lt_succ_self d))).trans hsum
    have hprod : Real.exp (c * t) * Real.exp (-c * t) = 1 := by rw [← Real.exp_add]; ring_nf; simp
    have h1 : (c * t) ^ d * Real.exp (-c * t) ≤ (d.factorial : ℝ) := by
      have := mul_le_mul_of_nonneg_right hterm hexp_nn
      rw [div_mul_eq_mul_div, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos d)), hprod,
        one_mul] at this
      exact this
    rw [mul_pow, mul_assoc] at h1
    exact (le_div_iff₀' (pow_pos hc d)).mpr h1
  by_cases ht1 : t ≤ 1
  · have hrpow1 : t ^ ((d : ℝ) / 2) ≤ 1 := Real.rpow_le_one ht ht1 (by positivity)
    linarith [mul_le_mul hrpow1 hexp_le1 hexp_nn zero_le_one,
      show (0 : ℝ) ≤ (d.factorial : ℝ) / c ^ d by positivity]
  · push Not at ht1
    have hrpow_d : t ^ ((d : ℝ) / 2) ≤ t ^ d := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith [Nat.cast_nonneg (α := ℝ) d])
    linarith [mul_le_mul_of_nonneg_right hrpow_d hexp_nn]

theorem exists_uniform_ball_exit_tail {d : ℕ} (hd : 1 ≤ d) :
    ∃ C > 0, ∃ c > 0, ∀ ⦃R : ℝ⦄, 2 ≤ R → ∀ (x₀ x : Fin d → ℤ) (n : ℕ),
      (srwLaw d x).real {ω | (n : ℕ∞) < boxExitTime (latticeBall x₀ R : Set (Fin d → ℤ)) ω} ≤
        C * Real.exp (-c * ((n : ℝ) / R ^ 2)) := by
  have : NeZero d := ⟨by omega⟩
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  obtain ⟨L₁, hL₁, L₂, hL₂, hlow⟩ := exists_srwProb_gaussian_lower hd
  let p : ℝ := min (1 / 2) ((1 / 2) * (d : ℝ) ^ (-(d : ℤ)) *
    (L₁ / (26 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-L₂)))
  have hp_pos : 0 < p := lt_min (by norm_num) (by positivity)
  have hp_le_half : p ≤ 1 / 2 := min_le_left _ _
  have h1p_nn : 0 ≤ 1 - p := by linarith
  refine ⟨Real.exp p, Real.exp_pos p, p / 26, by positivity, fun {R} hR x₀ x n ↦ ?_⟩
  let B : Finset (Fin d → ℤ) := latticeBall x₀ R
  let D : Set (Fin d → ℤ) := (B : Set (Fin d → ℤ))
  let K : ℕ := ⌈25 * R ^ 2⌉₊
  let K₁ : ℕ := K + 1
  have hR2_pos : 0 < R ^ 2 := sq_pos_of_pos (by linarith)
  have hK_ge : 25 * R ^ 2 ≤ K := Nat.le_ceil _
  have hK_pos : 1 ≤ K := by
    have : (1 : ℝ) < K := by nlinarith
    exact_mod_cast this.le
  have hK₁_pos : 1 ≤ K₁ := by dsimp [K₁]; omega
  have hK₁_le_26R2 : (K₁ : ℝ) ≤ 26 * R ^ 2 := by
    have hfl := Nat.ceil_lt_add_one (by positivity : 0 ≤ 25 * R ^ 2)
    dsimp [K₁]; push_cast; nlinarith
  have hstep_escape (z : Fin d → ℤ) :
      (srwLaw d z).real {ω | (K₁ : ℕ∞) < boxExitTime D ω} ≤ 1 - p := by
    by_cases hz : z ∈ D
    · have hz_ball : z ∈ latticeBall x₀ R := Finset.mem_coe.mp hz
      let i₀ : Fin d := ⟨0, by omega⟩
      let shift : ℤ := (⌊2 * R⌋₊ : ℤ) + 1
      let z' : Fin d → ℤ := x₀ + shift • Pi.single i₀ (1 : ℤ)
      let W : Finset (Fin d → ℤ) := latticeBall z' R
      have hdz_aux : (intL1Dist (x₀ + shift • Pi.single i₀ (1 : ℤ)) x₀ : ℝ) =
          (⌊2 * R⌋₊ : ℝ) + 1 := by
        have hnorm_smul : intL1Norm (shift • Pi.single i₀ (1 : ℤ)) = shift.natAbs := by
          rw [intL1Norm_def, Finset.sum_eq_single i₀]
          · simp
          · intro j _ hj; simp [Pi.single_eq_of_ne hj]
          · intro hi; exact absurd (Finset.mem_univ i₀) hi
        have hshift_nn : (0 : ℤ) ≤ shift := by dsimp [shift]; positivity
        have hcast_abs : ((shift.natAbs : ℕ) : ℝ) = (shift : ℝ) := by
          have h1 : ((shift.natAbs : ℤ) : ℝ) = (shift : ℝ) :=
            congrArg Int.cast (Int.natAbs_of_nonneg hshift_nn)
          simpa using h1
        rw [intL1Dist_def, add_sub_cancel_left, hnorm_smul, hcast_abs]
        dsimp [shift]; push_cast; rfl
      have hW_disj : ∀ w ∈ W, w ∉ D := fun w hw hwD ↦ by
        rw [Finset.mem_coe, mem_latticeBall] at hwD
        rw [mem_latticeBall] at hw
        have htri : (intL1Dist z' x₀ : ℝ) ≤ (intL1Dist z' w : ℝ) + (intL1Dist w x₀ : ℝ) := by
          exact_mod_cast intL1Dist_triangle z' w x₀
        have hfl := Nat.lt_floor_add_one (2 * R)
        rw [intL1Dist_comm] at hw; dsimp [z'] at htri; linarith
      have hW_prob (w : Fin d → ℤ) (hw : w ∈ W) :
          (L₁ / (26 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-L₂)) / R ^ d ≤
            srwProb d K z w + srwProb d (K + 1) z w := by
        rw [mem_latticeBall] at hw
        have hdw_5R : (intL1Dist z w : ℝ) ≤ 5 * R := by
          have ht1 : (intL1Dist z w : ℝ) ≤
              (intL1Dist z x₀ : ℝ) + (intL1Dist x₀ z' : ℝ) + (intL1Dist z' w : ℝ) := by
            have h1 := intL1Dist_triangle z x₀ w
            have h2 := intL1Dist_triangle x₀ z' w
            exact_mod_cast
              (by omega : intL1Dist z w ≤ intL1Dist z x₀ + intL1Dist x₀ z' + intL1Dist z' w)
          have hfl_le : ((⌊2 * R⌋₊ : ℕ) : ℝ) ≤ 2 * R := Nat.floor_le (by positivity)
          rw [intL1Dist_comm] at hw
          have hdz_comm : (intL1Dist x₀ z' : ℝ) = (⌊2 * R⌋₊ : ℝ) + 1 := by
            rw [intL1Dist_comm]; exact hdz_aux
          linarith [mem_latticeBall.mp hz_ball, hw]
        have hmax_K : max 1 (intL1Dist z w) ≤ K := by
          refine max_le hK_pos ?_
          have : (intL1Dist z w : ℝ) ≤ K := by nlinarith
          exact_mod_cast this
        have hK_le_26R2 : (K : ℝ) ≤ 26 * R ^ 2 := by
          have : (K : ℝ) ≤ (K₁ : ℝ) := by dsimp [K₁]; push_cast; linarith
          linarith
        have hrpow_K : (K : ℝ) ^ ((d : ℝ) / 2) ≤ (26 : ℝ) ^ ((d : ℝ) / 2) * R ^ d := by
          calc (K : ℝ) ^ ((d : ℝ) / 2)
              ≤ (26 * R ^ 2) ^ ((d : ℝ) / 2) :=
                Real.rpow_le_rpow (Nat.cast_nonneg _) hK_le_26R2 (by positivity)
            _ = (26 : ℝ) ^ ((d : ℝ) / 2) * (R ^ 2) ^ ((d : ℝ) / 2) :=
                Real.mul_rpow (by positivity) (sq_nonneg R)
            _ = (26 : ℝ) ^ ((d : ℝ) / 2) * R ^ d := by
                rw [← Real.rpow_two, ← Real.rpow_mul (by positivity),
                  show (2 : ℝ) * ((d : ℝ) / 2) = (d : ℝ) by ring, Real.rpow_natCast]
        have hexp_K : Real.exp (-L₂) ≤ Real.exp (-L₂ * (intL1Dist z w : ℝ) ^ 2 / (K : ℝ)) := by
          refine Real.exp_le_exp.mpr ?_
          have hsq : (intL1Dist z w : ℝ) ^ 2 ≤ (K : ℝ) := by
            nlinarith [Nat.cast_nonneg (α := ℝ) (intL1Dist z w)]
          have h1 : (intL1Dist z w : ℝ) ^ 2 / (K : ℝ) ≤ 1 :=
            (div_le_one (Nat.cast_pos.mpr hK_pos)).mpr hsq
          have h2 := mul_le_mul_of_nonneg_left h1 hL₂.le
          rw [neg_mul, neg_div]; linarith [mul_div_assoc L₂ ((intL1Dist z w : ℝ) ^ 2) (K : ℝ)]
        have hlow_K := hlow z w hmax_K
        calc (L₁ / (26 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-L₂)) / R ^ d
            = (L₁ / ((26 : ℝ) ^ ((d : ℝ) / 2) * R ^ d)) * Real.exp (-L₂) := by ring
          _ ≤ (L₁ / (K : ℝ) ^ ((d : ℝ) / 2)) * Real.exp (-L₂ * (intL1Dist z w : ℝ) ^ 2 / (K : ℝ)) :=
              mul_le_mul (div_le_div_of_nonneg_left hL₁.le
                (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hK_pos) _) hrpow_K)
                hexp_K (Real.exp_pos _).le (by positivity)
          _ ≤ srwProb d K z w + srwProb d (K + 1) z w := hlow_K
      have hmeas_lt (m : ℕ) :
          MeasurableSet {ω : ℕ → (Fin d → ℤ) | (m : ℕ∞) < boxExitTime D ω} := by
        simpa [Nat.cast_add, Nat.cast_one, ENat.add_one_le_iff (ENat.natCast_ne_top m)] using
          measurableSet_le_boxExitTime (B := D) MeasurableSet.of_discrete (m + 1)
      have hdisj : Set.PairwiseDisjoint (W : Set (Fin d → ℤ))
          (fun w ↦ {ω : ℕ → (Fin d → ℤ) | ω K = w}) :=
        fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
      have hsub_K : (⋃ w ∈ W, {ω : ℕ → (Fin d → ℤ) | ω K = w}) ⊆
          {ω | (K : ℕ∞) < boxExitTime D ω}ᶜ := by
        intro ω hω hstay
        rcases Set.mem_iUnion₂.mp hω with ⟨w, hwW, hw_eq⟩
        rw [Set.mem_ofPred_eq] at hw_eq
        exact hW_disj w hwW (hw_eq ▸ (lt_boxExitTime_iff D ω K).mp hstay K le_rfl)
      have hdisj1 : Set.PairwiseDisjoint (W : Set (Fin d → ℤ))
          (fun w ↦ {ω : ℕ → (Fin d → ℤ) | ω (K + 1) = w}) :=
        fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
      have hsub_K1 : (⋃ w ∈ W, {ω : ℕ → (Fin d → ℤ) | ω (K + 1) = w}) ⊆
          {ω | (K₁ : ℕ∞) < boxExitTime D ω}ᶜ := by
        intro ω hω hstay
        rcases Set.mem_iUnion₂.mp hω with ⟨w, hwW, hw_eq⟩
        rw [Set.mem_ofPred_eq] at hw_eq
        exact hW_disj w hwW (hw_eq ▸ (lt_boxExitTime_iff D ω K₁).mp hstay K₁ le_rfl)
      have hcompl_K : ∑ w ∈ W, srwProb d K z w ≤
          1 - (srwLaw d z).real {ω | (K : ℕ∞) < boxExitTime D ω} := by
        rw [← probReal_compl_eq_one_sub (hmeas_lt K)]
        calc ∑ w ∈ W, srwProb d K z w
            = (srwLaw d z).real (⋃ w ∈ W, {ω : ℕ → (Fin d → ℤ) | ω K = w}) := by
                rw [measureReal_biUnion_finset hdisj
                  (fun w _ ↦ (measurableSet_singleton w).preimage (measurable_pi_apply K))
                  (fun _ _ ↦ measure_ne_top _ _)]; simp_rw [srwProb_def]
          _ ≤ (srwLaw d z).real {ω | (K : ℕ∞) < boxExitTime D ω}ᶜ :=
                measureReal_mono hsub_K (measure_ne_top _ _)
      have hcompl_K1 : ∑ w ∈ W, srwProb d (K + 1) z w ≤
          1 - (srwLaw d z).real {ω | (K₁ : ℕ∞) < boxExitTime D ω} := by
        rw [← probReal_compl_eq_one_sub (hmeas_lt K₁)]
        calc ∑ w ∈ W, srwProb d (K + 1) z w
            = (srwLaw d z).real (⋃ w ∈ W, {ω : ℕ → (Fin d → ℤ) | ω (K + 1) = w}) := by
                rw [measureReal_biUnion_finset hdisj1
                  (fun w _ ↦ (measurableSet_singleton w).preimage (measurable_pi_apply (K + 1)))
                  (fun _ _ ↦ measure_ne_top _ _)]; simp_rw [srwProb_def]
          _ ≤ (srwLaw d z).real {ω | (K₁ : ℕ∞) < boxExitTime D ω}ᶜ :=
                measureReal_mono hsub_K1 (measure_ne_top _ _)
      have hmono_K1 :
          (srwLaw d z).real {ω | (K₁ : ℕ∞) < boxExitTime D ω} ≤
            (srwLaw d z).real {ω | (K : ℕ∞) < boxExitTime D ω} :=
        measureReal_mono
          (fun ω (hω : (K₁ : ℕ∞) < boxExitTime D ω) ↦
            lt_of_le_of_lt (Nat.cast_le.mpr (Nat.le_succ K)) hω)
          (measure_ne_top _ _)
      have hsum_W : 2 * p ≤ ∑ w ∈ W, (srwProb d K z w + srwProb d (K + 1) z w) := by
        have hvol := card_latticeBall_ge hd z' (by linarith : (1 : ℝ) ≤ R)
        have hR_ne : R ^ d ≠ 0 := pow_ne_zero d (by positivity)
        have h2p : 2 * p ≤ ((d : ℝ) ^ (-(d : ℤ)) * R ^ d) *
            ((L₁ / (26 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-L₂)) / R ^ d) := by
          have h1 : ((d : ℝ) ^ (-(d : ℤ)) * R ^ d) *
              ((L₁ / (26 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-L₂)) / R ^ d) =
              (d : ℝ) ^ (-(d : ℤ)) * (L₁ / (26 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-L₂)) := by
            field_simp [hR_ne]
          linarith [min_le_right (1 / 2) ((1 / 2) * (d : ℝ) ^ (-(d : ℤ)) *
            (L₁ / (26 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-L₂)))]
        calc 2 * p ≤ (#W : ℝ) * ((L₁ / (26 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-L₂)) / R ^ d) :=
              h2p.trans (mul_le_mul_of_nonneg_right hvol (by positivity))
          _ = ∑ _w ∈ W, ((L₁ / (26 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-L₂)) / R ^ d) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ w ∈ W, (srwProb d K z w + srwProb d (K + 1) z w) := Finset.sum_le_sum hW_prob
      rw [Finset.sum_add_distrib] at hsum_W
      linarith
    · rw [← sum_killedSrwProb_eq_prob_lt_boxExitTime,
        Finset.sum_eq_zero fun y _ ↦ killedSrwProb_eq_zero_of_notMem_left K₁ hz]
      exact h1p_nn
  have hepoch (q : ℕ) : ∀ z : Fin d → ℤ,
      (srwLaw d z).real {ω | ((q * K₁ : ℕ) : ℕ∞) < boxExitTime D ω} ≤ (1 - p) ^ q := by
    induction q with
    | zero =>
      intro z; rw [pow_zero, measureReal_def, ← ENNReal.toReal_one]
      exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
    | succ q ih =>
      intro z
      calc (srwLaw d z).real {ω | (((q + 1) * K₁ : ℕ) : ℕ∞) < boxExitTime D ω}
          = ∑ w ∈ B, killedSrwProb d D (q * K₁) z w *
              ∑ y ∈ B, killedSrwProb d D K₁ w y := by
              rw [Nat.succ_mul, ← sum_killedSrwProb_eq_prob_lt_boxExitTime]
              simp_rw [killedSrwProb_add_eq_sum, Finset.mul_sum]; exact Finset.sum_comm
        _ ≤ ∑ w ∈ B, killedSrwProb d D (q * K₁) z w * (1 - p) :=
              Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left
                (by rw [sum_killedSrwProb_eq_prob_lt_boxExitTime]; exact hstep_escape w)
                (killedSrwProb_nonneg _ _ _ _ _)
        _ ≤ (1 - p) ^ (q + 1) := by
              rw [← Finset.sum_mul, sum_killedSrwProb_eq_prob_lt_boxExitTime, pow_succ]
              exact mul_le_mul_of_nonneg_right (ih z) h1p_nn
  let q : ℕ := n / K₁
  have hK₁_real_pos : (0 : ℝ) < K₁ := Nat.cast_pos.mpr hK₁_pos
  have hsub_n : {ω : ℕ → (Fin d → ℤ) | (n : ℕ∞) < boxExitTime D ω} ⊆
      {ω | ((q * K₁ : ℕ) : ℕ∞) < boxExitTime D ω} := fun ω hω ↦ by
    rw [Set.mem_ofPred_eq, lt_boxExitTime_iff] at hω ⊢
    exact fun k hk ↦ hω k (hk.trans (Nat.div_mul_le_self n K₁))
  have hq_ge : (n : ℝ) / (26 * R ^ 2) - 1 ≤ q := by
    have hq1 : (n : ℝ) / (K₁ : ℝ) - 1 ≤ q := by
      rw [sub_le_iff_le_add, div_le_iff₀ hK₁_real_pos]
      have hnat : n < (q + 1) * K₁ := by
        have := Nat.lt_div_mul_add (a := n) (b := K₁) hK₁_pos
        dsimp only [q]; rw [Nat.add_mul, one_mul]; omega
      exact_mod_cast hnat.le
    exact (sub_le_sub_right
      (div_le_div_of_nonneg_left (Nat.cast_nonneg n) hK₁_real_pos hK₁_le_26R2) 1).trans hq1
  have hexp_arg : -p * (q : ℝ) ≤ p + -(p / 26) * ((n : ℝ) / R ^ 2) := by
    linarith [mul_le_mul_of_nonneg_left hq_ge hp_pos.le,
      show p * ((n : ℝ) / (26 * R ^ 2) - 1) = (p / 26) * ((n : ℝ) / R ^ 2) - p by ring]
  calc (srwLaw d x).real {ω | (n : ℕ∞) < boxExitTime D ω}
      ≤ (1 - p) ^ q := (measureReal_mono hsub_n (measure_ne_top _ _)).trans (hepoch q x)
    _ ≤ (Real.exp (-p)) ^ q :=
        pow_le_pow_left₀ h1p_nn (by linarith [Real.add_one_le_exp (-p)]) q
    _ = Real.exp (-p * (q : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ Real.exp p * Real.exp (-(p / 26) * ((n : ℝ) / R ^ 2)) :=
        (Real.exp_le_exp.mpr hexp_arg).trans_eq (Real.exp_add _ _)

theorem sum_Icc_killedSrwProb_add_succ_le {d : ℕ} (hd : 1 ≤ d) {D : Set (Fin d → ℤ)}
    (hD : D.Finite) (x y : Fin d → ℤ) (A B : ℕ) :
    ∑ n ∈ Finset.Icc A B, (killedSrwProb d D n x y + killedSrwProb d D (n + 1) x y) ≤
      2 * killedGreen d D x y := by
  have : NeZero d := ⟨by omega⟩
  have hsum := summable_killedSrwProb_of_finite d hD x y
  rw [killedGreen_def]
  have h1 : ∑ n ∈ Finset.Icc A B, killedSrwProb d D n x y ≤
      ∑' n : ℕ, killedSrwProb d D n x y :=
    hsum.sum_le_tsum (Finset.Icc A B) (fun _ _ ↦ killedSrwProb_nonneg d D _ x y)
  have h2 : ∑ n ∈ Finset.Icc A B, killedSrwProb d D (n + 1) x y ≤
      ∑' n : ℕ, killedSrwProb d D n x y := by
    have hshift : ∑ n ∈ Finset.Icc A B, killedSrwProb d D (n + 1) x y =
        ∑ m ∈ Finset.Icc (A + 1) (B + 1), killedSrwProb d D m x y := by
      refine Finset.sum_nbij (· + 1)
        (fun n hn ↦ by have := Finset.mem_Icc.mp hn; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (fun _ _ _ _ h ↦ Nat.add_right_cancel h)
        (fun m hm ↦ ⟨m - 1,
          by have := Finset.mem_Icc.mp hm; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
          by dsimp only; have := Finset.mem_Icc.mp hm; omega⟩)
        (fun _ _ ↦ rfl)
    rw [hshift]
    exact hsum.sum_le_tsum (Finset.Icc (A + 1) (B + 1)) (fun _ _ ↦ killedSrwProb_nonneg d D _ x y)
  rw [Finset.sum_add_distrib]
  linarith

theorem max_one_intL1Dist_le_of_mem_half_ball {d : ℕ} {x₀ x y : Fin d → ℤ} {R : ℝ}
    (hR : 2 ≤ R) (hx : x ∈ latticeBall x₀ (R / 2)) (hy : y ∈ latticeBall x₀ (R / 2)) :
    (max 1 (intL1Dist x y) : ℝ) ≤ R := by
  have hR0 : 0 ≤ R := by linarith
  have htri : (intL1Dist x y : ℝ) ≤ (intL1Dist x x₀ : ℝ) + (intL1Dist y x₀ : ℝ) := by
    rw [intL1Dist_comm y x₀]; exact_mod_cast intL1Dist_triangle x x₀ y
  have hd_le : (intL1Dist x y : ℝ) ≤ R := by
    linarith [mem_latticeBall.mp hx, mem_latticeBall.mp hy]
  have hnat : max 1 (intL1Dist x y) ≤ ⌊R⌋₊ :=
    max_le ((Nat.le_floor_iff hR0).mpr (by norm_num; linarith)) ((Nat.le_floor_iff hR0).mpr hd_le)
  calc (max 1 (intL1Dist x y) : ℝ)
      = ((max 1 (intL1Dist x y) : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ (⌊R⌋₊ : ℝ) := Nat.cast_le.mpr hnat
    _ ≤ R := Nat.floor_le hR0

end AuxBounds

/-! ### 2. Uniform Green Inequality for $d \ge 3$ (`\label{eq:ugid}`) -/

section GreenDimGeThree

/-- Chaining lower bound: for any $d \ge 1$, $R \ge 26$, $x, y \in B(x_0, R / 2)$, and
$n \in [R^2 / 4, 4 R^2]$, the 7-step killed transition sum $\sum_{j=0}^6 p_{n+j}^{B(x_0, R)}(x, y)$
is bounded below by a uniform positive constant times $R^{-d}$. -/
theorem killedSrwProb_sum_seven_ge_of_four_sq {d : ℕ} (hd : 1 ≤ d)
    {A C : ℝ} (hA : 0 < A) (hC : 0 < C)
    (hklow : ∀ ⦃R : ℝ⦄, 2 ≤ R → ∀ (x₀ : Fin d → ℤ) {x y : Fin d → ℤ},
      x ∈ latticeBall x₀ (R / 2) → y ∈ latticeBall x₀ (R / 2) →
      ∀ ⦃n : ℕ⦄, max 1 (intL1Dist x y) ≤ n → (n : ℝ) ≤ R ^ 2 →
      A / (n : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-C * (intL1Dist x y : ℝ) ^ 2 / (n : ℝ)) ≤
        killedSrwProb d (latticeBall x₀ R : Set (Fin d → ℤ)) n x y +
          killedSrwProb d (latticeBall x₀ R : Set (Fin d → ℤ)) (n + 1) x y)
    {R : ℝ} (hR : 26 ≤ R) (x₀ : Fin d → ℤ) {x y : Fin d → ℤ}
    (hx : x ∈ latticeBall x₀ (R / 2)) (hy : y ∈ latticeBall x₀ (R / 2))
    {n : ℕ} (hn_low : R ^ 2 / 4 ≤ (n : ℝ)) (hn_high : (n : ℝ) ≤ 4 * R ^ 2) :
    (((2 : ℝ) ^ (-(d : ℤ)) * (d : ℝ) ^ (-(d : ℤ)) * (A * Real.exp (-25 * C))) ^ 5 *
        (A * Real.exp (-25 * C)) / 64) / R ^ d ≤
      ∑ j ∈ Finset.range 7,
        killedSrwProb d (latticeBall x₀ R : Set (Fin d → ℤ)) (n + j) x y := by
  have : NeZero d := ⟨by omega⟩
  have hR2 : 2 ≤ R := by linarith
  have hn_ge169 : 169 ≤ n := by
    have h1 : (169 : ℝ) ≤ (n : ℝ) := by nlinarith
    exact_mod_cast h1
  obtain ⟨s, hs_mem, hs_sum⟩ := exists_chain_steps (by omega : 1 ≤ 6) (by omega : 6 ≤ n)
  let B : Finset (Fin d → ℤ) := latticeBall x₀ R
  let D : Set (Fin d → ℤ) := (B : Set (Fin d → ℤ))
  let B_half : Finset (Fin d → ℤ) := latticeBall x₀ (R / 2)
  have hBhalf_sub : B_half ⊆ B := latticeBall_mono x₀ (by linarith)
  let c_hop : ℝ := (A * Real.exp (-25 * C)) / R ^ d
  let q_vol : ℝ := (2 : ℝ) ^ (-(d : ℤ)) * (d : ℝ) ^ (-(d : ℤ)) * (A * Real.exp (-25 * C))
  have hc_hop_nn : 0 ≤ c_hop := by positivity
  have hq_vol_nn : 0 ≤ q_vol := by positivity
  have hhop {t : ℕ} (ht_mem : t = n / 6 ∨ t = n / 6 + 1) {u v : Fin d → ℤ}
      (hu : u ∈ B_half) (hv : v ∈ B_half) :
      c_hop ≤ killedSrwProb d D t u v + killedSrwProb d D (t + 1) u v := by
    have ht_low_nat : n ≤ 6 * t + 5 := by rcases ht_mem with rfl | rfl <;> omega
    have ht_high_nat : 6 * t ≤ n + 6 := by rcases ht_mem with rfl | rfl <;> omega
    have ht_ge_R : R ≤ (t : ℝ) := by
      have h1 : (n : ℝ) ≤ 6 * (t : ℝ) + 5 := by exact_mod_cast ht_low_nat
      nlinarith
    have ht_le_R2 : (t : ℝ) ≤ R ^ 2 := by
      have h1 : 6 * (t : ℝ) ≤ (n : ℝ) + 6 := by exact_mod_cast ht_high_nat
      nlinarith
    have h25t : R ^ 2 ≤ 25 * (t : ℝ) := by
      have h1 : (n : ℝ) ≤ 6 * (t : ℝ) + 5 := by exact_mod_cast ht_low_nat
      nlinarith
    have ht_pos : (0 : ℝ) < t := by linarith
    have ht_nat1 : 1 ≤ t := by
      have : (1 : ℝ) < (t : ℝ) := by linarith
      exact_mod_cast this.le
    have hduv_R : (intL1Dist u v : ℝ) ≤ R := by
      have htri : (intL1Dist u v : ℝ) ≤ (intL1Dist u x₀ : ℝ) + (intL1Dist v x₀ : ℝ) := by
        rw [intL1Dist_comm v x₀]; exact_mod_cast intL1Dist_triangle u x₀ v
      linarith [mem_latticeBall.mp hu, mem_latticeBall.mp hv]
    have hmax_t : max 1 (intL1Dist u v) ≤ t :=
      max_le ht_nat1 (by exact_mod_cast (hduv_R.trans ht_ge_R))
    have hrpow_t : (t : ℝ) ^ ((d : ℝ) / 2) ≤ R ^ d := by
      have h1 : (t : ℝ) ^ ((d : ℝ) / 2) ≤ (R ^ 2) ^ ((d : ℝ) / 2) :=
        Real.rpow_le_rpow ht_pos.le ht_le_R2 (by positivity)
      have h2 : (R ^ 2) ^ ((d : ℝ) / 2) = R ^ d := by
        rw [← Real.rpow_two, ← Real.rpow_mul (by positivity),
          show (2 : ℝ) * ((d : ℝ) / 2) = (d : ℝ) by ring, Real.rpow_natCast]
      exact h1.trans_eq h2
    have hexp_t : Real.exp (-25 * C) ≤ Real.exp (-C * (intL1Dist u v : ℝ) ^ 2 / (t : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      have hsq : (intL1Dist u v : ℝ) ^ 2 ≤ R ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hduv_R 2
      have h1 : (intL1Dist u v : ℝ) ^ 2 / (t : ℝ) ≤ 25 := by
        rw [div_le_iff₀ ht_pos]; linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hC.le
      have h3 : -C * (intL1Dist u v : ℝ) ^ 2 / (t : ℝ) =
          -(C * ((intL1Dist u v : ℝ) ^ 2 / (t : ℝ))) := by ring
      linarith [h2, h3, show 25 * C = C * 25 by ring]
    calc c_hop
        = (A / R ^ d) * Real.exp (-25 * C) := by dsimp [c_hop]; ring
      _ ≤ (A / (t : ℝ) ^ ((d : ℝ) / 2)) *
            Real.exp (-C * (intL1Dist u v : ℝ) ^ 2 / (t : ℝ)) :=
          mul_le_mul (div_le_div_of_nonneg_left hA.le (Real.rpow_pos_of_pos ht_pos _) hrpow_t)
            hexp_t (Real.exp_pos _).le (by positivity)
      _ ≤ killedSrwProb d D t u v + killedSrwProb d D (t + 1) u v :=
          hklow hR2 x₀ hu hv hmax_t ht_le_R2
  have hind (m : ℕ) : ∀ (t : Fin (m + 1) → ℕ),
      (∀ i, t i = n / 6 ∨ t i = n / 6 + 1) →
      ∀ {u v : Fin d → ℤ}, u ∈ B_half → v ∈ B_half →
      q_vol ^ m * c_hop ≤ (2 : ℝ) ^ (m + 1) *
        ∑ j ∈ Finset.range (m + 2), killedSrwProb d D ((∑ i, t i) + j) u v := by
    induction m with
    | zero =>
      intro t ht u v hu hv
      rw [pow_zero, one_mul, pow_one, Fin.sum_univ_one, Finset.sum_range_succ,
        Finset.sum_range_one, add_zero]
      exact (hhop (ht 0) hu hv).trans
        (by linarith [killedSrwProb_nonneg d D (t 0) u v, killedSrwProb_nonneg d D (t 0 + 1) u v])
    | succ m ih =>
      intro t ht u v hu hv
      let t' : Fin (m + 1) → ℕ := Fin.tail t
      let N' : ℕ := ∑ i, t' i
      have hsum_t : ∑ i, t i = t 0 + N' := Fin.sum_univ_succ t
      have hvol_half : (2 : ℝ) ^ (-(d : ℤ)) * (d : ℝ) ^ (-(d : ℤ)) * R ^ d ≤ (#B_half : ℝ) := by
        have h1 := card_latticeBall_ge hd x₀ (by linarith : (1 : ℝ) ≤ R / 2)
        have h2 : (R / 2) ^ d = (2 : ℝ) ^ (-(d : ℤ)) * R ^ d := by
          rw [div_pow, zpow_neg, zpow_natCast, inv_mul_eq_div]
        rw [h2] at h1
        calc (2 : ℝ) ^ (-(d : ℤ)) * (d : ℝ) ^ (-(d : ℤ)) * R ^ d
            = (d : ℝ) ^ (-(d : ℤ)) * ((2 : ℝ) ^ (-(d : ℤ)) * R ^ d) := by ring
          _ ≤ (#B_half : ℝ) := h1
      have hq_eq : q_vol ^ (m + 1) * c_hop =
          ((2 : ℝ) ^ (-(d : ℤ)) * (d : ℝ) ^ (-(d : ℤ)) * R ^ d) *
            (c_hop * (q_vol ^ m * c_hop)) := by
        dsimp [q_vol, c_hop]
        have hR_ne : R ^ d ≠ 0 := pow_ne_zero d (by positivity)
        rw [pow_succ]; field_simp [hR_ne]
      have hpoint (w : Fin d → ℤ) (hw : w ∈ B_half) :
          c_hop * (q_vol ^ m * c_hop) ≤ (2 : ℝ) ^ (m + 1) *
            ∑ k ∈ Finset.range (m + 2),
              (killedSrwProb d D (t 0) u w * killedSrwProb d D (N' + k) w v +
                killedSrwProb d D (t 0 + 1) u w * killedSrwProb d D (N' + k) w v) := by
        have h1 := mul_le_mul (hhop (ht 0) hu hw)
          (ih t' (fun i ↦ ht i.succ) hw hv) (mul_nonneg (pow_nonneg hq_vol_nn m) hc_hop_nn)
          (add_nonneg (killedSrwProb_nonneg _ _ _ _ _) (killedSrwProb_nonneg _ _ _ _ _))
        calc c_hop * (q_vol ^ m * c_hop)
            ≤ (killedSrwProb d D (t 0) u w + killedSrwProb d D (t 0 + 1) u w) *
                ((2 : ℝ) ^ (m + 1) *
                  ∑ k ∈ Finset.range (m + 2), killedSrwProb d D (N' + k) w v) := h1
          _ = (2 : ℝ) ^ (m + 1) *
                ∑ k ∈ Finset.range (m + 2),
                  (killedSrwProb d D (t 0) u w * killedSrwProb d D (N' + k) w v +
                    killedSrwProb d D (t 0 + 1) u w * killedSrwProb d D (N' + k) w v) := by
              rw [mul_comm _ ((2 : ℝ) ^ (m + 1) * _), mul_assoc, Finset.sum_mul]
              refine congrArg ((2 : ℝ) ^ (m + 1) * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
              ring
      have hsum_w : q_vol ^ (m + 1) * c_hop ≤ (2 : ℝ) ^ (m + 1) *
          ∑ k ∈ Finset.range (m + 2),
            (killedSrwProb d D ((t 0 + N') + k) u v +
              killedSrwProb d D ((t 0 + N') + (k + 1)) u v) := by
        calc q_vol ^ (m + 1) * c_hop
            ≤ (#B_half : ℝ) * (c_hop * (q_vol ^ m * c_hop)) := by
              rw [hq_eq]; exact mul_le_mul_of_nonneg_right hvol_half (by positivity)
          _ = ∑ _w ∈ B_half, (c_hop * (q_vol ^ m * c_hop)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ w ∈ B_half, (2 : ℝ) ^ (m + 1) *
                ∑ k ∈ Finset.range (m + 2),
                  (killedSrwProb d D (t 0) u w * killedSrwProb d D (N' + k) w v +
                    killedSrwProb d D (t 0 + 1) u w * killedSrwProb d D (N' + k) w v) :=
              Finset.sum_le_sum fun w hw ↦ hpoint w hw
          _ = (2 : ℝ) ^ (m + 1) * ∑ k ∈ Finset.range (m + 2),
                ((∑ w ∈ B_half, killedSrwProb d D (t 0) u w * killedSrwProb d D (N' + k) w v) +
                  (∑ w ∈ B_half,
                    killedSrwProb d D (t 0 + 1) u w * killedSrwProb d D (N' + k) w v)) := by
              rw [← Finset.mul_sum, Finset.sum_comm]
              congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [Finset.sum_add_distrib]
          _ ≤ (2 : ℝ) ^ (m + 1) * ∑ k ∈ Finset.range (m + 2),
                (killedSrwProb d D ((t 0 + N') + k) u v +
                  killedSrwProb d D ((t 0 + N') + (k + 1)) u v) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ add_le_add ?_ ?_)
                (by positivity)
              · rw [show (t 0 + N') + k = t 0 + (N' + k) by omega, killedSrwProb_add_eq_sum d B]
                exact Finset.sum_le_sum_of_subset_of_nonneg hBhalf_sub fun _ _ _ ↦
                  mul_nonneg (killedSrwProb_nonneg _ _ _ _ _) (killedSrwProb_nonneg _ _ _ _ _)
              · rw [show (t 0 + N') + (k + 1) = (t 0 + 1) + (N' + k) by omega,
                  killedSrwProb_add_eq_sum d B]
                exact Finset.sum_le_sum_of_subset_of_nonneg hBhalf_sub fun _ _ _ ↦
                  mul_nonneg (killedSrwProb_nonneg _ _ _ _ _) (killedSrwProb_nonneg _ _ _ _ _)
      have hshift_range : ∑ k ∈ Finset.range (m + 2),
          (killedSrwProb d D ((t 0 + N') + k) u v +
            killedSrwProb d D ((t 0 + N') + (k + 1)) u v) ≤
          2 * ∑ j ∈ Finset.range (m + 3), killedSrwProb d D ((t 0 + N') + j) u v := by
        rw [Finset.sum_add_distrib]
        have h1 : ∑ k ∈ Finset.range (m + 2), killedSrwProb d D ((t 0 + N') + k) u v ≤
            ∑ j ∈ Finset.range (m + 3), killedSrwProb d D ((t 0 + N') + j) u v :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (Nat.le_succ _)) fun _ _ _ ↦ killedSrwProb_nonneg _ _ _ _ _
        have h2 : ∑ k ∈ Finset.range (m + 2), killedSrwProb d D ((t 0 + N') + (k + 1)) u v ≤
            ∑ j ∈ Finset.range (m + 3), killedSrwProb d D ((t 0 + N') + j) u v := by
          have hsub : (Finset.range (m + 2)).map
              ⟨fun k ↦ k + 1, fun _ _ h ↦ Nat.add_right_cancel h⟩ ⊆ Finset.range (m + 3) := by
            intro j hj; rcases Finset.mem_map.mp hj with ⟨k, hk, rfl⟩
            exact Finset.mem_range.mpr (Nat.succ_lt_succ (Finset.mem_range.mp hk))
          have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun j _ _ ↦ killedSrwProb_nonneg d D ((t 0 + N') + j) u v)
          rwa [Finset.sum_map] at hle
        linarith
      rw [hsum_t]
      calc q_vol ^ (m + 1) * c_hop
          ≤ (2 : ℝ) ^ (m + 1) * (2 * ∑ j ∈ Finset.range (m + 3),
              killedSrwProb d D ((t 0 + N') + j) u v) :=
            hsum_w.trans (mul_le_mul_of_nonneg_left hshift_range (by positivity))
        _ = (2 : ℝ) ^ (m + 2) * ∑ j ∈ Finset.range (m + 3),
              killedSrwProb d D ((t 0 + N') + j) u v := by rw [pow_succ]; ring
  have hfinal := hind 5 s hs_mem hx hy
  rw [hs_sum] at hfinal
  have h64 : (2 : ℝ) ^ (5 + 1) = 64 := by norm_num
  rw [h64] at hfinal
  rw [div_le_iff₀ (by positivity)]
  have hmulR := mul_le_mul_of_nonneg_right hfinal (pow_nonneg (by positivity : 0 ≤ R) d)
  have hcancel : (q_vol ^ 5 * c_hop) * R ^ d = q_vol ^ 5 * (A * Real.exp (-25 * C)) := by
    dsimp [c_hop]; field_simp [pow_ne_zero d (by positivity : R ≠ 0)]
  have hrew2 : (((2 : ℝ) ^ (-(d : ℤ)) * (d : ℝ) ^ (-(d : ℤ)) * (A * Real.exp (-25 * C))) ^ 5 *
      (A * Real.exp (-25 * C)) / 64) / R ^ d * R ^ d * 64 =
      q_vol ^ 5 * (A * Real.exp (-25 * C)) := by
    dsimp [q_vol]; field_simp [pow_ne_zero d (by positivity : R ≠ 0)]
  linarith

/-- **Uniform Green inequality for $d \ge 3$** (`\label{p:ugi}`,
`\label{eq:ugid}`): for every dimension $d \ge 3$, there exist constants $G_1, G_2 > 0$ such
that for all $R \ge 2$, $x_0 \in \mathbb{Z}^d$, and $x, y \in B(x_0, R / 2)$, with
$r = \max\{1, d(x, y)\}$, $G_1 / r^{d - 2} \le g_{B(x_0, R)}(x, y) \le G_2 / r^{d - 2}$. -/
theorem exists_killedGreen_latticeBall_bounds_ge_three {d : ℕ} (hd : 3 ≤ d) :
    ∃ G₁ > 0, ∃ G₂ > 0, ∀ ⦃R : ℝ⦄, 2 ≤ R → ∀ (x₀ : Fin d → ℤ) {x y : Fin d → ℤ},
      x ∈ latticeBall x₀ (R / 2) → y ∈ latticeBall x₀ (R / 2) →
      let r : ℝ := max 1 (intL1Dist x y)
      G₁ / r ^ (d - 2) ≤ killedGreen d (latticeBall x₀ R : Set (Fin d → ℤ)) x y ∧
        killedGreen d (latticeBall x₀ R : Set (Fin d → ℤ)) x y ≤ G₂ / r ^ (d - 2) := by
  have hd1 : 1 ≤ d := by omega
  have : NeZero d := ⟨by omega⟩
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_sub2_pos : (0 : ℝ) < (d : ℝ) - 2 := by linarith
  obtain ⟨A, hA, C, hC, hklow⟩ := exists_killedSrwProb_gaussian_lower hd1
  obtain ⟨U₁, hU₁, U₂, hU₂, hgupp⟩ := exists_srwProb_gaussian_upper hd1
  let c_int : ℝ := (1 / 2) * (A * Real.exp (-C)) * (2 / ((d : ℝ) - 2)) *
    (1 - (2 : ℝ) ^ (-((d - 2 : ℕ) : ℤ)))
  have h2pow_lt1 : (2 : ℝ) ^ (-((d - 2 : ℕ) : ℤ)) < 1 := by
    rw [zpow_neg, zpow_natCast]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ one_lt_two (by omega))
  have hc_int_pos : 0 < c_int := by dsimp [c_int]; positivity
  let c_pt : ℝ := (1 / 1352) * (A * Real.exp (-C))
  have hc_pt_pos : 0 < c_pt := by positivity
  let c_tube : ℝ := (3 / (7 * (2 : ℝ) ^ d)) *
    (((2 : ℝ) ^ (-(d : ℤ)) * (d : ℝ) ^ (-(d : ℤ)) * (A * Real.exp (-25 * C))) ^ 5 *
      (A * Real.exp (-25 * C)) / 64)
  have hc_tube_pos : 0 < c_tube := by dsimp [c_tube]; positivity
  let G₁ : ℝ := min c_int (min c_pt c_tube)
  let G₂ : ℝ := 1 + U₁ * (1 + (d.factorial : ℝ) / U₂ ^ d) + U₁ * (2 / ((d : ℝ) - 2))
  have hG₁_pos : 0 < G₁ := lt_min hc_int_pos (lt_min hc_pt_pos hc_tube_pos)
  have hG₂_pos : 0 < G₂ := by dsimp [G₂]; positivity
  refine ⟨G₁, hG₁_pos, G₂, hG₂_pos, fun {R} hR x₀ {x y} hx hy ↦ ?_⟩
  intro r
  let B : Finset (Fin d → ℤ) := latticeBall x₀ R
  let D : Set (Fin d → ℤ) := (B : Set (Fin d → ℤ))
  let rn : ℕ := max 1 (intL1Dist x y)
  have hrn1 : 1 ≤ rn := le_max_left 1 _
  have hr_eq : r = (rn : ℝ) := by dsimp [r, rn]; rw [Nat.cast_max, Nat.cast_one]
  have hr_pos : 0 < r := hr_eq ▸ Nat.cast_pos.mpr hrn1
  have hr1 : 1 ≤ r := hr_eq ▸ Nat.one_le_cast.mpr hrn1
  have hr_le_R : r ≤ R := by dsimp [r]; exact max_one_intL1Dist_le_of_mem_half_ball hR hx hy
  have hdu_le_rn : intL1Dist x y ≤ rn := le_max_right 1 _
  have hr2_le_R2 : ((rn ^ 2 : ℕ) : ℝ) ≤ R ^ 2 := by
    push_cast; rw [← hr_eq]; exact pow_le_pow_left₀ hr_pos.le hr_le_R 2
  have hstep_klow {n : ℕ} (hn1 : rn ^ 2 ≤ n) (hn2 : (n : ℝ) ≤ R ^ 2) :
      (A * Real.exp (-C)) * (((n : ℝ) ^ ((d : ℝ) / 2))⁻¹) ≤
        killedSrwProb d D n x y + killedSrwProb d D (n + 1) x y := by
    have hmax_n : max 1 (intL1Dist x y) ≤ n := by
      have hrn_sq : rn ≤ rn ^ 2 := Nat.le_self_pow (by omega) rn
      exact hrn_sq.trans hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hexp : Real.exp (-C) ≤ Real.exp (-C * (intL1Dist x y : ℝ) ^ 2 / (n : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      have hsq1 : (intL1Dist x y : ℝ) ^ 2 ≤ (rn ^ 2 : ℕ) := by
        push_cast; exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hdu_le_rn) 2
      have hsq2 : ((rn ^ 2 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn1
      have h1 : (intL1Dist x y : ℝ) ^ 2 / (n : ℝ) ≤ 1 :=
        (div_le_one hn_pos).mpr (hsq1.trans hsq2)
      have h2 := mul_le_mul_of_nonneg_left h1 hC.le
      rw [neg_mul, neg_div]; linarith [mul_div_assoc C ((intL1Dist x y : ℝ) ^ 2) (n : ℝ)]
    have hkl := hklow hR x₀ hx hy hmax_n hn2
    calc (A * Real.exp (-C)) * (((n : ℝ) ^ ((d : ℝ) / 2))⁻¹)
        = (A / (n : ℝ) ^ ((d : ℝ) / 2)) * Real.exp (-C) := by ring
      _ ≤ A / (n : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-C * (intL1Dist x y : ℝ) ^ 2 / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ ≤ killedSrwProb d D n x y + killedSrwProb d D (n + 1) x y := hkl
  have hrpow_rn2 : ((rn ^ 2 : ℕ) : ℝ) ^ (-(((d : ℝ) / 2) - 1)) = (r ^ (d - 2))⁻¹ := by
    have h1 : ((rn ^ 2 : ℕ) : ℝ) = r ^ 2 := by push_cast; rw [hr_eq]
    rw [h1, ← Real.rpow_two, ← Real.rpow_mul hr_pos.le,
      show (2 : ℝ) * -(((d : ℝ) / 2) - 1) = -((d - 2 : ℕ) : ℝ) by
        rw [Nat.cast_sub (by omega : 2 ≤ d)]; push_cast; ring,
      Real.rpow_neg hr_pos.le, Real.rpow_natCast]
  refine ⟨?_, ?_⟩
  · by_cases h2r : 2 * r ≤ R
    · let M : ℕ := ⌊R ^ 2⌋₊
      have hr2_le_M : rn ^ 2 ≤ M := (Nat.le_floor_iff (by positivity)).mpr hr2_le_R2
      have hM1_gt : R ^ 2 < ((M + 1 : ℕ) : ℝ) := by
        push_cast; exact Nat.lt_floor_add_one (R ^ 2)
      have h2r_le_M1 : (2 * r) ^ 2 ≤ ((M + 1 : ℕ) : ℝ) :=
        (pow_le_pow_left₀ (by positivity) h2r 2).trans hM1_gt.le
      have hM1_rpow : ((M + 1 : ℕ) : ℝ) ^ (-(((d : ℝ) / 2) - 1)) ≤
          (2 : ℝ) ^ (-((d - 2 : ℕ) : ℤ)) * (r ^ (d - 2))⁻¹ := by
        have hexp_neg : -(((d : ℝ) / 2) - 1) ≤ 0 := by linarith
        have h1 : ((M + 1 : ℕ) : ℝ) ^ (-(((d : ℝ) / 2) - 1)) ≤
            ((2 * r) ^ 2) ^ (-(((d : ℝ) / 2) - 1)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) h2r_le_M1 hexp_neg
        have h2 : ((2 * r) ^ 2) ^ (-(((d : ℝ) / 2) - 1)) =
            (2 : ℝ) ^ (-((d - 2 : ℕ) : ℤ)) * (r ^ (d - 2))⁻¹ := by
          rw [← Real.rpow_two, ← Real.rpow_mul (by positivity),
            show (2 : ℝ) * -(((d : ℝ) / 2) - 1) = -((d - 2 : ℕ) : ℝ) by
              rw [Nat.cast_sub (by omega : 2 ≤ d)]; push_cast; ring,
            Real.rpow_neg (by positivity), Real.rpow_natCast, mul_pow, mul_inv,
            zpow_neg, zpow_natCast]
        exact h1.trans_eq h2
      have hsum_ge : (2 / ((d : ℝ) - 2)) * (1 - (2 : ℝ) ^ (-((d - 2 : ℕ) : ℤ))) *
          (r ^ (d - 2))⁻¹ ≤ ∑ n ∈ Finset.Icc (rn ^ 2) M, ((n : ℝ) ^ ((d : ℝ) / 2))⁻¹ := by
        have h1 := sum_Icc_rpow_neg_half_ge hd (Nat.one_le_pow 2 rn hrn1) hr2_le_M
        rw [hrpow_rn2] at h1
        have h2 : (1 - (2 : ℝ) ^ (-((d - 2 : ℕ) : ℤ))) * (r ^ (d - 2))⁻¹ ≤
            (r ^ (d - 2))⁻¹ - ((M + 1 : ℕ) : ℝ) ^ (-(((d : ℝ) / 2) - 1)) := by linarith
        have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 / ((d : ℝ) - 2))
        linarith [show (2 / ((d : ℝ) - 2)) * ((1 - (2 : ℝ) ^ (-((d - 2 : ℕ) : ℤ))) *
            (r ^ (d - 2))⁻¹) =
          (2 / ((d : ℝ) - 2)) * (1 - (2 : ℝ) ^ (-((d - 2 : ℕ) : ℤ))) * (r ^ (d - 2))⁻¹ by ring]
      have hgreen_sum : (A * Real.exp (-C)) *
          ∑ n ∈ Finset.Icc (rn ^ 2) M, ((n : ℝ) ^ ((d : ℝ) / 2))⁻¹ ≤
          2 * killedGreen d D x y := by
        rw [Finset.mul_sum]
        exact (Finset.sum_le_sum fun n hn ↦ hstep_klow (Finset.mem_Icc.mp hn).1
          ((Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans (Nat.floor_le (by positivity)))).trans
          (sum_Icc_killedSrwProb_add_succ_le hd1 B.finite_toSet x y (rn ^ 2) M)
      have hG₁_cint : G₁ / r ^ (d - 2) ≤ c_int * (r ^ (d - 2))⁻¹ := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      have hlin : c_int * (r ^ (d - 2))⁻¹ ≤ killedGreen d D x y := by
        have hmul := mul_le_mul_of_nonneg_left hsum_ge (by positivity : 0 ≤ A * Real.exp (-C))
        linarith [hgreen_sum, show c_int * (r ^ (d - 2))⁻¹ =
          (1 / 2) * ((A * Real.exp (-C)) *
            ((2 / ((d : ℝ) - 2)) * (1 - (2 : ℝ) ^ (-((d - 2 : ℕ) : ℤ))) * (r ^ (d - 2))⁻¹)) by
          dsimp [c_int]; ring]
      exact hG₁_cint.trans hlin
    · push Not at h2r
      by_cases hR26 : R ≤ 26
      · have hsingle := hstep_klow le_rfl hr2_le_R2
        have hsum2 : killedSrwProb d D (rn ^ 2) x y + killedSrwProb d D (rn ^ 2 + 1) x y ≤
            2 * killedGreen d D x y := by
          have h1 := sum_Icc_killedSrwProb_add_succ_le hd1 B.finite_toSet x y (rn ^ 2) (rn ^ 2)
          simpa using h1
        have hrpow_eq : ((rn ^ 2 : ℕ) : ℝ) ^ ((d : ℝ) / 2) = r ^ d := by
          have h1 : ((rn ^ 2 : ℕ) : ℝ) = r ^ 2 := by push_cast; rw [hr_eq]
          rw [h1, ← Real.rpow_two, ← Real.rpow_mul hr_pos.le,
            show (2 : ℝ) * ((d : ℝ) / 2) = (d : ℝ) by ring, Real.rpow_natCast]
        have hrd_split : r ^ d = r ^ 2 * r ^ (d - 2) := by
          rw [← pow_add]; congr 1; omega
        have hinv_ge : (1 / 676) * (r ^ (d - 2))⁻¹ ≤ (((rn ^ 2 : ℕ) : ℝ) ^ ((d : ℝ) / 2))⁻¹ := by
          rw [hrpow_eq, hrd_split, mul_inv]
          have h1 : (1 / 676 : ℝ) ≤ (r ^ 2)⁻¹ := by
            rw [one_div]; exact inv_anti₀ (sq_pos_of_pos hr_pos) (by nlinarith)
          exact mul_le_mul_of_nonneg_right h1 (by positivity)
        have hG₁_cpt : G₁ / r ^ (d - 2) ≤ c_pt * (r ^ (d - 2))⁻¹ := by
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _))
            (by positivity)
        have hlin : c_pt * (r ^ (d - 2))⁻¹ ≤ killedGreen d D x y := by
          have hmul := mul_le_mul_of_nonneg_left hinv_ge (by positivity : 0 ≤ A * Real.exp (-C))
          linarith [hsingle, hsum2, show c_pt * (r ^ (d - 2))⁻¹ =
            (1 / 2) * ((A * Real.exp (-C)) * ((1 / 676) * (r ^ (d - 2))⁻¹)) by
            dsimp [c_pt]; ring]
        exact hG₁_cpt.trans hlin
      · push Not at hR26
        have hsum_range : ∑ n ∈ Finset.Icc (rn ^ 2) (4 * rn ^ 2),
            ∑ j ∈ Finset.range 7, killedSrwProb d D (n + j) x y ≤ 7 * killedGreen d D x y := by
          rw [Finset.sum_comm]
          have hterm (j : ℕ) : ∑ n ∈ Finset.Icc (rn ^ 2) (4 * rn ^ 2),
              killedSrwProb d D (n + j) x y ≤ killedGreen d D x y := by
            have hshift : ∑ n ∈ Finset.Icc (rn ^ 2) (4 * rn ^ 2),
                killedSrwProb d D (n + j) x y =
                ∑ m ∈ Finset.Icc (rn ^ 2 + j) (4 * rn ^ 2 + j), killedSrwProb d D m x y := by
              refine Finset.sum_nbij (· + j)
                (fun n hn ↦ by
                  have := Finset.mem_Icc.mp hn; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
                (fun _ _ _ _ h ↦ Nat.add_right_cancel h)
                (fun m hm ↦ ⟨m - j,
                  by have := Finset.mem_Icc.mp hm; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
                  by dsimp only; have := Finset.mem_Icc.mp hm; omega⟩)
                (fun _ _ ↦ rfl)
            rw [hshift, killedGreen_def]
            exact (summable_killedSrwProb_of_finite d B.finite_toSet x y).sum_le_tsum
              (Finset.Icc (rn ^ 2 + j) (4 * rn ^ 2 + j))
              (fun _ _ ↦ killedSrwProb_nonneg d D _ x y)
          calc ∑ j ∈ Finset.range 7,
                ∑ n ∈ Finset.Icc (rn ^ 2) (4 * rn ^ 2), killedSrwProb d D (n + j) x y
              ≤ ∑ _j ∈ Finset.range 7, killedGreen d D x y := Finset.sum_le_sum fun j _ ↦ hterm j
            _ = 7 * killedGreen d D x y := by rw [Finset.sum_const, Finset.card_range]; norm_num
        let K₀ : ℝ :=
          (((2 : ℝ) ^ (-(d : ℤ)) * (d : ℝ) ^ (-(d : ℤ)) * (A * Real.exp (-25 * C))) ^ 5 *
            (A * Real.exp (-25 * C)) / 64)
        have hK₀_pos : 0 < K₀ := by dsimp [K₀]; positivity
        have hstep_tube (n : ℕ) (hn : n ∈ Finset.Icc (rn ^ 2) (4 * rn ^ 2)) :
            K₀ / (2 * r) ^ d ≤ ∑ j ∈ Finset.range 7, killedSrwProb d D (n + j) x y := by
          have hn1 : ((rn ^ 2 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hn).1
          have hn2 : (n : ℝ) ≤ ((4 * rn ^ 2 : ℕ) : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2
          have hrn_sq_eq : ((rn ^ 2 : ℕ) : ℝ) = r ^ 2 := by push_cast; rw [hr_eq]
          have h4rn_sq_eq : ((4 * rn ^ 2 : ℕ) : ℝ) = 4 * r ^ 2 := by push_cast; rw [hr_eq]
          have hn_low : R ^ 2 / 4 ≤ (n : ℝ) := by nlinarith
          have hn_high : (n : ℝ) ≤ 4 * R ^ 2 := by nlinarith
          have hR_le_2r : R ^ d ≤ (2 * r) ^ d := pow_le_pow_left₀ (by positivity) h2r.le d
          calc K₀ / (2 * r) ^ d
              ≤ K₀ / R ^ d := div_le_div_of_nonneg_left hK₀_pos.le (by positivity) hR_le_2r
            _ ≤ ∑ j ∈ Finset.range 7, killedSrwProb d D (n + j) x y :=
                killedSrwProb_sum_seven_ge_of_four_sq hd1 hA hC hklow hR26.le x₀ hx hy
                  hn_low hn_high
        have hcard_ge : 3 * r ^ 2 ≤ (#(Finset.Icc (rn ^ 2) (4 * rn ^ 2)) : ℝ) := by
          rw [Nat.card_Icc]
          have h1 : 3 * rn ^ 2 ≤ 4 * rn ^ 2 + 1 - rn ^ 2 := by omega
          have h2 : ((3 * rn ^ 2 : ℕ) : ℝ) = 3 * r ^ 2 := by push_cast; rw [hr_eq]
          linarith [Nat.cast_le (α := ℝ).mpr h1]
        have hrd_split : r ^ d = r ^ 2 * r ^ (d - 2) := by rw [← pow_add]; congr 1; omega
        have hG₁_ctube : G₁ / r ^ (d - 2) ≤ c_tube * (r ^ (d - 2))⁻¹ := by
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _))
            (by positivity)
        have hctube_eq : c_tube * (r ^ (d - 2))⁻¹ =
            (1 / 7) * ((3 * r ^ 2) * (K₀ / (2 * r) ^ d)) := by
          rw [mul_pow, hrd_split]; dsimp [c_tube, K₀]
          have hr2_ne : r ^ 2 ≠ 0 := pow_ne_zero 2 hr_pos.ne'
          have hrd2_ne : r ^ (d - 2) ≠ 0 := pow_ne_zero (d - 2) hr_pos.ne'
          have h2d_ne : (2 : ℝ) ^ d ≠ 0 := pow_ne_zero d two_ne_zero
          field_simp [hr2_ne, hrd2_ne, h2d_ne]
        have hlin : c_tube * (r ^ (d - 2))⁻¹ ≤ killedGreen d D x y := by
          have h1 : (3 * r ^ 2) * (K₀ / (2 * r) ^ d) ≤ 7 * killedGreen d D x y :=
            calc (3 * r ^ 2) * (K₀ / (2 * r) ^ d)
                ≤ (#(Finset.Icc (rn ^ 2) (4 * rn ^ 2)) : ℝ) * (K₀ / (2 * r) ^ d) :=
                  mul_le_mul_of_nonneg_right hcard_ge (by positivity)
              _ = ∑ _n ∈ Finset.Icc (rn ^ 2) (4 * rn ^ 2), (K₀ / (2 * r) ^ d) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ ∑ n ∈ Finset.Icc (rn ^ 2) (4 * rn ^ 2),
                    ∑ j ∈ Finset.range 7, killedSrwProb d D (n + j) x y :=
                  Finset.sum_le_sum hstep_tube
              _ ≤ 7 * killedGreen d D x y := hsum_range
          linarith
        exact hG₁_ctube.trans hlin
  · rw [killedGreen_def]
    refine (summable_killedSrwProb_of_finite d B.finite_toSet x y).tsum_le_of_sum_le fun s ↦ ?_
    let N : ℕ := max (rn ^ 2) (s.sup id)
    have hs_sub : s ⊆ Finset.range (N + 1) := fun n hn ↦
      Finset.mem_range.mpr
        (Nat.lt_succ_of_le ((Finset.le_sup (f := id) hn).trans (le_max_right _ _)))
    have hsum_le_N : ∑ n ∈ s, killedSrwProb d D n x y ≤
        ∑ n ∈ Finset.range (N + 1), srwProb d n x y :=
      (Finset.sum_le_sum_of_subset_of_nonneg hs_sub fun _ _ _ ↦
          killedSrwProb_nonneg _ _ _ _ _).trans
        (Finset.sum_le_sum fun n _ ↦ killedSrwProb_le_srwProb d D n x y)
    have hrn2_le_N : rn ^ 2 ≤ N := le_max_left _ _
    have hsplit : ∑ n ∈ Finset.range (N + 1), srwProb d n x y =
        srwProb d 0 x y + ∑ n ∈ Finset.Icc 1 (rn ^ 2), srwProb d n x y +
          ∑ n ∈ Finset.Icc (rn ^ 2 + 1) N, srwProb d n x y := by
      have hrange : Finset.range (N + 1) =
          insert 0 (Finset.Icc 1 (rn ^ 2) ∪ Finset.Icc (rn ^ 2 + 1) N) := by
        ext n
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_Icc]; omega
      rw [hrange, Finset.sum_insert (by simp), Finset.sum_union
        (Finset.disjoint_left.mpr fun n h1 h2 ↦ by simp only [Finset.mem_Icc] at h1 h2; omega),
        add_assoc]
    have hp0 : srwProb d 0 x y ≤ 1 / r ^ (d - 2) := by
      by_cases hxy : x = y
      · subst hxy
        have hr1' : r = 1 := by simp [r]
        rw [hr1', one_pow, div_one]; exact srwProb_le_one d 0 x x
      · rw [srwProb_zero, ite_eq_right hxy]; positivity
    have hnear_sum : ∑ n ∈ Finset.Icc 1 (rn ^ 2), srwProb d n x y ≤
        (U₁ * (1 + (d.factorial : ℝ) / U₂ ^ d)) / r ^ (d - 2) := by
      by_cases hxy : x = y
      · subst hxy
        have hr1' : r = 1 := by simp [r]
        have hrn1' : rn = 1 := by simp [rn]
        rw [hr1', one_pow, div_one, hrn1', Nat.one_pow, Finset.Icc_self, Finset.sum_singleton]
        have h1 := hgupp x x 1
        simp only [Nat.max_self, Nat.cast_one, Real.one_rpow, div_one, intL1Dist_self,
          Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
          Real.exp_zero, mul_one] at h1
        exact h1.trans (le_mul_of_one_le_right hU₁.le
          (by linarith [show (0 : ℝ) ≤ (d.factorial : ℝ) / U₂ ^ d by positivity]))
      · have hdu_pos : 1 ≤ intL1Dist x y :=
          Nat.pos_of_ne_zero fun h0 ↦ hxy (intL1Dist_eq_zero_iff.mp h0)
        have hrn_eq_du : rn = intL1Dist x y := max_eq_right hdu_pos
        have hr_eq_du : r = (intL1Dist x y : ℝ) := by rw [hr_eq, hrn_eq_du]
        have hterm (n : ℕ) (hn : n ∈ Finset.Icc 1 (rn ^ 2)) :
            srwProb d n x y ≤ U₁ * (1 + (d.factorial : ℝ) / U₂ ^ d) / r ^ d := by
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
          have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
          have h1 := hgupp x y n
          rw [max_eq_left hn1, ← hr_eq_du] at h1
          let t : ℝ := r ^ 2 / (n : ℝ)
          have ht_nn : 0 ≤ t := by positivity
          have hexp_eq : U₁ / (n : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-U₂ * r ^ 2 / (n : ℝ)) =
              (U₁ / r ^ d) * (t ^ ((d : ℝ) / 2) * Real.exp (-U₂ * t)) := by
            have hrpow_t : t ^ ((d : ℝ) / 2) = r ^ d / (n : ℝ) ^ ((d : ℝ) / 2) := by
              dsimp [t]; rw [Real.div_rpow (sq_nonneg r) hn_pos.le, ← Real.rpow_two,
                ← Real.rpow_mul hr_pos.le, show (2 : ℝ) * ((d : ℝ) / 2) = (d : ℝ) by ring,
                Real.rpow_natCast]
            rw [hrpow_t]; dsimp [t]; field_simp [pow_ne_zero d hr_pos.ne']
          rw [hexp_eq] at h1
          exact h1.trans ((mul_le_mul_of_nonneg_left (rpow_half_mul_exp_neg_le d hU₂ ht_nn)
            (by positivity)).trans_eq (by ring))
        calc ∑ n ∈ Finset.Icc 1 (rn ^ 2), srwProb d n x y
            ≤ ∑ _n ∈ Finset.Icc 1 (rn ^ 2),
                U₁ * (1 + (d.factorial : ℝ) / U₂ ^ d) / r ^ d := Finset.sum_le_sum hterm
          _ = r ^ 2 * (U₁ * (1 + (d.factorial : ℝ) / U₂ ^ d) / r ^ d) := by
              rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
                Nat.cast_pow, ← hr_eq]
          _ = (U₁ * (1 + (d.factorial : ℝ) / U₂ ^ d)) / r ^ (d - 2) := by
              have hrd : r ^ d = r ^ 2 * r ^ (d - 2) := by rw [← pow_add]; congr 1; omega
              rw [hrd]; field_simp [pow_ne_zero 2 hr_pos.ne', pow_ne_zero (d - 2) hr_pos.ne']
    have htail_sum : ∑ n ∈ Finset.Icc (rn ^ 2 + 1) N, srwProb d n x y ≤
        (U₁ * (2 / ((d : ℝ) - 2))) / r ^ (d - 2) := by
      rcases Nat.eq_zero_or_pos N with hN0 | _
      · rw [hN0, Finset.Icc_eq_empty_of_lt (by omega : 0 < rn ^ 2 + 1), Finset.sum_empty]
        positivity
      · obtain ⟨B, hNB⟩ : ∃ B, N = B + 1 := ⟨N - 1, by omega⟩
        rw [hNB]
        by_cases hle : rn ^ 2 ≤ B
        · have hterm (n : ℕ) (hn : n ∈ Finset.Icc (rn ^ 2 + 1) (B + 1)) :
              srwProb d n x y ≤ U₁ * (((n : ℝ) ^ ((d : ℝ) / 2))⁻¹) := by
            have hn1 : 1 ≤ n := by have := (Finset.mem_Icc.mp hn).1; omega
            have h1 := hgupp x y n
            rw [max_eq_left hn1] at h1
            have hexp1 : Real.exp (-U₂ * (intL1Dist x y : ℝ) ^ 2 / (n : ℝ)) ≤ 1 :=
              Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
                (by nlinarith [sq_nonneg (intL1Dist x y : ℝ)]) (Nat.cast_nonneg n))
            calc srwProb d n x y
                ≤ U₁ / (n : ℝ) ^ ((d : ℝ) / 2) * 1 :=
                  h1.trans (mul_le_mul_of_nonneg_left hexp1 (by positivity))
              _ = U₁ * (((n : ℝ) ^ ((d : ℝ) / 2))⁻¹) := by ring
          calc ∑ n ∈ Finset.Icc (rn ^ 2 + 1) (B + 1), srwProb d n x y
              ≤ U₁ * ∑ n ∈ Finset.Icc (rn ^ 2 + 1) (B + 1), ((n : ℝ) ^ ((d : ℝ) / 2))⁻¹ := by
                rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
            _ ≤ U₁ * ((2 / ((d : ℝ) - 2)) * (r ^ (d - 2))⁻¹) :=
                mul_le_mul_of_nonneg_left
                  (hrpow_rn2 ▸ sum_Icc_rpow_neg_half_le hd (Nat.one_le_pow 2 rn hrn1) hle) hU₁.le
            _ = (U₁ * (2 / ((d : ℝ) - 2))) / r ^ (d - 2) := by ring
        · push Not at hle
          have hemp : Finset.Icc (rn ^ 2 + 1) (B + 1) = ∅ :=
            Finset.Icc_eq_empty (by omega)
          rw [hemp, Finset.sum_empty]; positivity
    calc ∑ n ∈ s, killedSrwProb d D n x y
        ≤ srwProb d 0 x y + ∑ n ∈ Finset.Icc 1 (rn ^ 2), srwProb d n x y +
            ∑ n ∈ Finset.Icc (rn ^ 2 + 1) N, srwProb d n x y := hsum_le_N.trans_eq hsplit
      _ ≤ 1 / r ^ (d - 2) + (U₁ * (1 + (d.factorial : ℝ) / U₂ ^ d)) / r ^ (d - 2) +
            (U₁ * (2 / ((d : ℝ) - 2))) / r ^ (d - 2) :=
          add_le_add (add_le_add hp0 hnear_sum) htail_sum
      _ = G₂ / r ^ (d - 2) := by dsimp [G₂]; ring

end GreenDimGeThree

end Papers.arxiv_2201_11947
end
end
