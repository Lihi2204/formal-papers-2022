module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sorin G. Gal and Constantin P. Niculescu,
   "Korovkin type theorems for weakly nonlinear and monotone operators", arXiv:2206.14102 (v1),
   https://arxiv.org/abs/2206.14102. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.MeasureTheory.Capacity.ChoquetIntegral
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Topology.ContinuousMap.Lattice
public import Papers.arxiv_2206_14102.AlmostEverywhereKorovkin
public import Papers.arxiv_2206_14102.Preliminaries

import Mathlib.MeasureTheory.Integral.Prod

/-!
# 1D Bernstein–Kantorovich Operators and `√ℒ`-Choquet Calculus Helpers

Foundational Bernstein basis moments, null-invariance and Tonelli measurability for the
concave-distortion capacity `√ℒ` (`MeasureTheory.sqrtMeasureCapacity volume`), and the classical
one-dimensional Bernstein–Kantorovich polynomial operators `K_n^{(1)}` from Section 6 of Sorin G.
Gal and Constantin P. Niculescu, *Korovkin type theorems for weakly nonlinear and monotone
operators* (`arXiv:2206.14102v1`), culminating in Lorentz's convergence theorem.

## Main declarations

- `bernsteinWeight`, `sum_bernsteinWeight`, `sum_nat_mul_bernsteinWeight`,
  `sum_nat_sq_mul_bernsteinWeight`: Bernstein basis polynomials `p_{n,k}(x)` and their moments.
- `unitSubIcc`, `extendUnitInterval`, `extendUnitSquare`: subintervals `[k/(n+1), (k+1)/(n+1)]`
  and clamping extensions from `[0, 1]` and `[0, 1]^2` to `ℝ` and `ℝ^2`.
- `choquetSetIntegral_sqrtVolume_congr_ae`,
  `choquetSetIntegral_sqrtVolume_add_le_of_ae_continuousWithinAt`,
  `choquetSetIntegral_sqrtVolume_mono_on`, `choquetSetIntegral_sqrtVolume_add_const_on`,
  `choquetSetIntegral_sqrtVolume_smul_of_nonneg_on`,
  `measurable_choquetSetIntegral_sqrtVolume_prod`,
  `choquetSetIntegral_sqrtVolume_iterated_congr_ae`: `√ℒ`-Choquet integral calculus.
- `bernsteinKantorovich1D`, `bernsteinKantorovich1D_props`, `bernsteinKantorovich1D_test_bounds`,
  `tendsto_bernsteinKantorovich1D_of_continuousAt`, `tendsto_ae_bernsteinKantorovich1D`: the
  Bernstein–Kantorovich operators `K_n^{(1)}` on `ℛ([0, 1])` and Lorentz's theorem.

## Source correspondence

- `main.tex` (`arXiv:2206.14102v1`), Section 6 (lines 1026–1056):
  Bernstein basis polynomials `p_{n,k}`, operators `K_n^{(1)}`, and Theorem `\label{thmLorentz}`.
-/

@[expose] public section

open BanachLattice
open Filter MeasureTheory Set Topology
open scoped unitInterval ENNReal NNReal BoxIntegral

namespace Papers.arxiv_2206_14102

/-! ### 1. Bernstein Basis Weights and Subintervals -/

/-- The Bernstein basis weight `p_{n,k}(x) = choose n k * x ^ k * (1 - x) ^ (n - k)`. -/
def bernsteinWeight (n k : ℕ) (x : ℝ) : ℝ :=
  (n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k)

/-- Definitional unfolding of `bernsteinWeight`. -/
theorem bernsteinWeight_def (n k : ℕ) (x : ℝ) :
    bernsteinWeight n k x = (n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k) := rfl

/-- On `unitInterval`, `bernsteinWeight n k x` coincides with Mathlib's `bernstein n k x`. -/
@[simp, grind =]
theorem bernsteinWeight_eq_bernstein (n k : ℕ) (x : unitInterval) :
    bernsteinWeight n k x = bernstein n k x := (bernstein_apply n k x).symm

/-- Nonnegativity of `bernsteinWeight n k x` on `[0, 1]`. -/
theorem bernsteinWeight_nonneg {n k : ℕ} {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ bernsteinWeight n k x := by
  rw [bernsteinWeight_def]; have : 0 ≤ 1 - x := sub_nonneg.mpr hx1; positivity

/-- Continuity of `bernsteinWeight n k` on `ℝ`. -/
theorem continuous_bernsteinWeight (n k : ℕ) : Continuous (bernsteinWeight n k) := by
  rw [show bernsteinWeight n k = fun x ↦ (n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k) from rfl]
  fun_prop

/-- Partition of unity: `∑ k ∈ Finset.range (n + 1), bernsteinWeight n k x = 1`. -/
@[simp]
theorem sum_bernsteinWeight (n : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.range (n + 1), bernsteinWeight n k x = 1 := by
  simpa [bernsteinPolynomial, bernsteinWeight_def, mul_assoc] using
    congrArg (Polynomial.aeval x) (bernsteinPolynomial.sum ℝ n)

/-- First Bernstein moment: `∑ k ∈ Finset.range (n + 1), k * bernsteinWeight n k x = n * x`. -/
@[simp]
theorem sum_nat_mul_bernsteinWeight (n : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.range (n + 1), (k : ℝ) * bernsteinWeight n k x = (n : ℝ) * x := by
  simpa [bernsteinPolynomial, bernsteinWeight_def, nsmul_eq_mul, mul_assoc] using
    congrArg (Polynomial.aeval x) (bernsteinPolynomial.sum_smul ℝ n)

/-- Second Bernstein moment:
`∑ k ∈ Finset.range (n + 1), k ^ 2 * bernsteinWeight n k x = n * x + n * (n - 1) * x ^ 2`. -/
@[simp]
theorem sum_nat_sq_mul_bernsteinWeight (n : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.range (n + 1), (k : ℝ) ^ 2 * bernsteinWeight n k x =
      (n : ℝ) * x + (n : ℝ) * ((n : ℝ) - 1) * x ^ 2 := by
  have h2 : ∑ k ∈ Finset.range (n + 1), ((k * (k - 1) : ℕ) : ℝ) * bernsteinWeight n k x =
      ((n * (n - 1) : ℕ) : ℝ) * x ^ 2 := by
    simpa [bernsteinPolynomial, bernsteinWeight_def, nsmul_eq_mul, mul_assoc] using
      congrArg (Polynomial.aeval x) (bernsteinPolynomial.sum_mul_smul ℝ n)
  have hadd := congrArg₂ (· + ·) h2 (sum_nat_mul_bernsteinWeight n x)
  rw [← Finset.sum_add_distrib] at hadd
  have hL : ∀ k : ℕ, ((k * (k - 1) : ℕ) : ℝ) * bernsteinWeight n k x +
      (k : ℝ) * bernsteinWeight n k x = (k : ℝ) ^ 2 * bernsteinWeight n k x := fun k ↦ by
    rw [← add_mul]; cases k with | zero => simp | succ m => push_cast; ring
  have hR : ((n * (n - 1) : ℕ) : ℝ) * x ^ 2 + (n : ℝ) * x =
      (n : ℝ) * x + (n : ℝ) * ((n : ℝ) - 1) * x ^ 2 := by
    cases n with | zero => simp | succ m => push_cast; ring
  rw [Finset.sum_congr rfl fun k _ ↦ hL k] at hadd; exact hadd.trans hR

/-- Quadratic Bernstein moment identity used for degree-`2` error bounds. -/
lemma sum_quad_mul_bernsteinWeight (n : ℕ) (x a b c : ℝ) :
    ∑ k ∈ Finset.range (n + 1), (a * (k : ℝ) ^ 2 + b * (k : ℝ) + c) * bernsteinWeight n k x =
      a * ((n : ℝ) * x + (n : ℝ) * ((n : ℝ) - 1) * x ^ 2) + b * ((n : ℝ) * x) + c := by
  simp_rw [show ∀ k : ℕ, (a * (k : ℝ) ^ 2 + b * (k : ℝ) + c) * bernsteinWeight n k x =
      (a * ((k : ℝ) ^ 2 * bernsteinWeight n k x) + b * ((k : ℝ) * bernsteinWeight n k x)) +
        c * bernsteinWeight n k x from fun _ ↦ by ring,
    Finset.sum_add_distrib, ← Finset.mul_sum, sum_nat_sq_mul_bernsteinWeight,
    sum_nat_mul_bernsteinWeight, sum_bernsteinWeight, mul_one]

/-- The `k`-th subinterval `[k/(n+1), (k+1)/(n+1)]` used in Bernstein–Kantorovich operators. -/
noncomputable def unitSubIcc (n k : ℕ) : Set ℝ :=
  Set.Icc ((k : ℝ) / ((n : ℝ) + 1)) (((k : ℝ) + 1) / ((n : ℝ) + 1))

theorem unitSubIcc_def (n k : ℕ) :
    unitSubIcc n k = Set.Icc ((k : ℝ) / ((n : ℝ) + 1)) (((k : ℝ) + 1) / ((n : ℝ) + 1)) := rfl

lemma unitSubIcc_le (n k : ℕ) : (k : ℝ) / ((n : ℝ) + 1) ≤ ((k : ℝ) + 1) / ((n : ℝ) + 1) :=
  div_le_div_of_nonneg_right (by linarith) (by positivity)

private lemma unitSubIcc_sub (n k : ℕ) :
    ((k : ℝ) + 1) / ((n : ℝ) + 1) - (k : ℝ) / ((n : ℝ) + 1) = 1 / ((n : ℝ) + 1) := by ring

lemma unitSubIcc_subset {n k : ℕ} (hk : k ≤ n) : unitSubIcc n k ⊆ Set.Icc (0 : ℝ) 1 :=
  fun _ ht ↦ ⟨le_trans (div_nonneg (Nat.cast_nonneg k) (by positivity)) ht.1,
    ht.2.trans ((div_le_one (by positivity)).mpr (by exact_mod_cast Nat.succ_le_succ hk))⟩

lemma volume_unitSubIcc_ne_top (n k : ℕ) : volume (unitSubIcc n k) ≠ ⊤ := by
  rw [unitSubIcc, Real.volume_Icc]; exact ENNReal.ofReal_ne_top

lemma sqrtVolume_unitSubIcc_eq (n k : ℕ) :
    sqrtMeasureCapacity volume (unitSubIcc n k) = Real.sqrt (1 / ((n : ℝ) + 1)) := by
  rw [unitSubIcc, sqrtMeasureCapacity_apply,
    Real.volume_real_Icc_of_le (unitSubIcc_le n k), unitSubIcc_sub]

lemma sqrtVolume_unitSubIcc_pos (n k : ℕ) :
    0 < sqrtMeasureCapacity volume (unitSubIcc n k) := by
  rw [sqrtVolume_unitSubIcc_eq]; positivity

lemma rpow_three_halves_div_sqrt {c : ℝ} (hc : 0 < c) :
    c ^ ((3 : ℝ) / 2) / Real.sqrt c = c := by
  rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hc, Real.rpow_one,
    ← Real.sqrt_eq_rpow]
  field_simp [Real.sqrt_pos.mpr hc |>.ne']

lemma abs_div_sub_sq_bound {a b d x : ℝ} (hd : 0 < d) (hlo : -b ≤ a - x * d)
    (hhi : a - x * d ≤ b) : |a / d - x| ≤ b / d := by
  have hdiv : |a / d - x| = |a - x * d| / |d| := by
    rw [← abs_div]; congr 1; field_simp [hd.ne']
  rw [hdiv, abs_of_pos hd]
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨hlo, hhi⟩) hd.le

lemma bernstein_subIcc_sq_sum_bounds (n : ℕ) (y : unitInterval) :
    -((6 * (n : ℝ) + 2) / ((n : ℝ) + 1) ^ 2) ≤
      (∑ k ∈ Finset.range (n + 1), bernsteinWeight n k y * ((k : ℝ) / ((n : ℝ) + 1)) ^ 2) -
        (y : ℝ) ^ 2 ∧
      (∑ k ∈ Finset.range (n + 1), bernsteinWeight n k y * (((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ 2) -
        (y : ℝ) ^ 2 ≤ (6 * (n : ℝ) + 2) / ((n : ℝ) + 1) ^ 2 := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hysq : (y : ℝ) ^ 2 ≤ 1 := pow_le_one₀ y.2.1 y.2.2
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hlo : ∑ k ∈ Finset.range (n + 1), bernsteinWeight n k y * ((k : ℝ) / ((n : ℝ) + 1)) ^ 2 =
      ((n : ℝ) * (y : ℝ) + (n : ℝ) * ((n : ℝ) - 1) * (y : ℝ) ^ 2) / ((n : ℝ) + 1) ^ 2 := by
    simp_rw [show ∀ k, bernsteinWeight n k y * ((k : ℝ) / ((n : ℝ) + 1)) ^ 2 =
        (1 / ((n : ℝ) + 1) ^ 2 * (k : ℝ) ^ 2 + 0 * (k : ℝ) + 0) * bernsteinWeight n k y
        from fun _ ↦ by field_simp [hn.ne']; ring, sum_quad_mul_bernsteinWeight]
    field_simp [hn.ne']; ring
  have hhi : ∑ k ∈ Finset.range (n + 1), bernsteinWeight n k y *
      (((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ 2 = ((n : ℝ) * (y : ℝ) + (n : ℝ) * ((n : ℝ) - 1) *
        (y : ℝ) ^ 2 + 2 * (n : ℝ) * (y : ℝ) + 1) / ((n : ℝ) + 1) ^ 2 := by
    simp_rw [show ∀ k, bernsteinWeight n k y * (((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ 2 =
        (1 / ((n : ℝ) + 1) ^ 2 * (k : ℝ) ^ 2 + 2 / ((n : ℝ) + 1) ^ 2 * (k : ℝ) +
          1 / ((n : ℝ) + 1) ^ 2) * bernsteinWeight n k y from fun _ ↦ by
          field_simp [hn.ne']; ring,
      sum_quad_mul_bernsteinWeight]
    field_simp [hn.ne']
  rw [hlo, hhi]
  exact ⟨(abs_le.mp (abs_div_sub_sq_bound (by positivity)
      (by nlinarith [sq_nonneg (y : ℝ), y.2.1, y.2.2])
      (by nlinarith [sq_nonneg (y : ℝ), y.2.1, y.2.2]))).1,
    (abs_le.mp (abs_div_sub_sq_bound (by positivity)
      (by nlinarith [sq_nonneg (y : ℝ), y.2.1, y.2.2])
      (by nlinarith [sq_nonneg (y : ℝ), y.2.1, y.2.2]))).2⟩

/-! ### 2. Clamping Extensions and `√ℒ`-Choquet Integral Helpers -/

/-- Clamping extension of `f : unitInterval → ℝ` to `ℝ → ℝ`. -/
noncomputable def extendUnitInterval (f : unitInterval → ℝ) (t : ℝ) : ℝ :=
  f (Set.projIcc 0 1 zero_le_one t)

theorem extendUnitInterval_def (f : unitInterval → ℝ) (t : ℝ) :
    extendUnitInterval f t = f (Set.projIcc 0 1 zero_le_one t) := rfl

@[simp, grind =]
lemma extendUnitInterval_of_mem {f : unitInterval → ℝ} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    extendUnitInterval f t = f ⟨t, ht⟩ := congrArg f (Set.projIcc_of_mem zero_le_one ht)

/-- Clamping extension of `f : unitInterval × unitInterval → ℝ` to `ℝ × ℝ → ℝ`. -/
noncomputable def extendUnitSquare (f : unitInterval × unitInterval → ℝ) (p : ℝ × ℝ) : ℝ :=
  f (Set.projIcc 0 1 zero_le_one p.1, Set.projIcc 0 1 zero_le_one p.2)

theorem extendUnitSquare_def (f : unitInterval × unitInterval → ℝ) (p : ℝ × ℝ) :
    extendUnitSquare f p =
      f (Set.projIcc 0 1 zero_le_one p.1, Set.projIcc 0 1 zero_le_one p.2) := rfl

@[simp, grind =]
lemma extendUnitSquare_of_mem {f : unitInterval × unitInterval → ℝ} {p : ℝ × ℝ}
    (hp₁ : p.1 ∈ Set.Icc (0 : ℝ) 1) (hp₂ : p.2 ∈ Set.Icc (0 : ℝ) 1) :
    extendUnitSquare f p = f (⟨p.1, hp₁⟩, ⟨p.2, hp₂⟩) := by
  rw [extendUnitSquare, Set.projIcc_of_mem zero_le_one hp₁, Set.projIcc_of_mem zero_le_one hp₂]

/-- Null-invariance of `choquetSetIntegral (sqrtMeasureCapacity μ)`. -/
theorem choquetSetIntegral_sqrtVolume_congr_ae {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {S : Set α} (hS : MeasurableSet S) {f g : α → ℝ}
    (hfg : f =ᵐ[μ.restrict S] g) :
    choquetSetIntegral (sqrtMeasureCapacity μ) S f =
      choquetSetIntegral (sqrtMeasureCapacity μ) S g := by
  have hN : μ ({x | f x ≠ g x} ∩ S) = 0 := by
    rw [EventuallyEq, ae_iff, Measure.restrict_apply' hS] at hfg; exact hfg
  have hle : ∀ u v : α → ℝ, μ ({x | u x ≠ v x} ∩ S) = 0 → ∀ t : ℝ,
      μ ({x | t ≤ u x} ∩ S) ≤ μ ({x | t ≤ v x} ∩ S) := fun u v hNuv t ↦ by
    have hsub : {x | t ≤ u x} ∩ S ⊆ ({x | t ≤ v x} ∩ S) ∪ ({x | u x ≠ v x} ∩ S) := by
      rintro x ⟨htu, hxS⟩
      by_cases h : u x = v x
      · exact Or.inl ⟨by dsimp at htu ⊢; rw [← h]; exact htu, hxS⟩
      · exact Or.inr ⟨h, hxS⟩
    calc
      μ ({x | t ≤ u x} ∩ S) ≤ μ (({x | t ≤ v x} ∩ S) ∪ ({x | u x ≠ v x} ∩ S)) :=
        measure_mono hsub
      _ ≤ μ ({x | t ≤ v x} ∩ S) + μ ({x | u x ≠ v x} ∩ S) := measure_union_le _ _
      _ = μ ({x | t ≤ v x} ∩ S) := by rw [hNuv, add_zero]
  have hcap : ∀ t : ℝ, sqrtMeasureCapacity μ ({x | t ≤ f x} ∩ S) =
      sqrtMeasureCapacity μ ({x | t ≤ g x} ∩ S) := fun t ↦ by
    rw [sqrtMeasureCapacity_apply, sqrtMeasureCapacity_apply, Measure.real, Measure.real,
      le_antisymm (hle f g hN t) (hle g f (by simpa only [ne_comm] using hN) t)]
  simp only [choquetSetIntegral_def, choquetIntegral_def, hcap]

lemma aemeasurable_of_ae_continuousWithinAt {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α]
    {μ : Measure α} {S : Set α} (hS : MeasurableSet S) {f : α → ℝ}
    (hc : ∀ᵐ x ∂(μ.restrict S), ContinuousWithinAt f S x) : AEMeasurable f (μ.restrict S) := by
  have hD0 : μ ({x | ¬ ContinuousWithinAt f S x} ∩ S) = 0 := by
    rw [ae_iff] at hc; rwa [Measure.restrict_apply' hS] at hc
  obtain ⟨N, hDN, hNmeas, hN0⟩ := exists_measurable_superset_of_null hD0
  have hcont_diff : ∀ x ∈ S \ N, ContinuousWithinAt f (S \ N) x := fun x hx ↦
    (by_contra (fun hn ↦ hx.2 (hDN ⟨hn, hx.1⟩)) : ContinuousWithinAt f S x).mono Set.sdiff_subset
  have hVae : AEMeasurable f (μ.restrict (S \ N)) :=
    ContinuousOn.aemeasurable hcont_diff (hS.diff hNmeas)
  have hSV : ((S \ N : Set α)) =ᵐ[μ] S := by
    rw [ae_eq_set]; exact ⟨by simp, measure_mono_null (fun x ⟨hxS, hxV⟩ ↦ by
      by_contra hxN; exact hxV ⟨hxS, hxN⟩) hN0⟩
  rwa [← Measure.restrict_congr_set hSV]

lemma exists_measurable_bdd_ae_eq {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α]
    {μ : Measure α} {S : Set α} (hS : MeasurableSet S) {f : α → ℝ} {M : ℝ} (hM0 : 0 ≤ M)
    (hbdd : ∀ x ∈ S, |f x| ≤ M) (hc : ∀ᵐ x ∂(μ.restrict S), ContinuousWithinAt f S x) :
    ∃ g : α → ℝ, Measurable g ∧ (∀ x, |g x| ≤ M) ∧ f =ᵐ[μ.restrict S] g := by
  have hameas := aemeasurable_of_ae_continuousWithinAt hS hc
  refine ⟨fun x ↦ max (-M) (min M (hameas.mk f x)),
    measurable_const.max (measurable_const.min hameas.measurable_mk),
    fun _ ↦ abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩, ?_⟩
  filter_upwards [hameas.ae_eq_mk, ae_restrict_mem hS] with x hfx hxS
  have hMx := abs_le.mp (hbdd x hxS); rw [← hfx, min_eq_right hMx.2, max_eq_right hMx.1]

private lemma isMonotoneCapacity_sqrtMeasure_top {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {S : Set α} (hSfin : μ S ≠ ⊤) :
    @IsMonotoneCapacity α ⊤ (fun A ↦ sqrtMeasureCapacity μ (A ∩ S)) :=
  (@isMonotoneCapacity_iff α ⊤ _).mpr ⟨by simp [sqrtMeasureCapacity_apply], fun _ B _ _ hAB ↦ by
    rw [sqrtMeasureCapacity_apply, sqrtMeasureCapacity_apply]
    exact Real.sqrt_le_sqrt (measureReal_mono (inter_subset_inter_left S hAB)
      (ne_top_of_le_ne_top hSfin (measure_mono inter_subset_right)))⟩

private lemma bdd_indicator_of_bddOn {α : Type*} {S : Set α} {f : α → ℝ}
    (hfb : ∃ M, ∀ x ∈ S, |f x| ≤ M) : ∃ M, ∀ x, |S.indicator f x| ≤ M := by
  classical
  rcases hfb with ⟨M, hM⟩
  refine ⟨max M 0, fun x ↦ ?_⟩
  by_cases hx : x ∈ S
  · simp [Set.indicator_of_mem hx, (hM x hx).trans (le_max_left _ _)]
  · simp [Set.indicator_of_notMem hx]

lemma sqrtVolume_cap_restrict_eq {S : Set ℝ} (hS : MeasurableSet S) (h : ℝ → ℝ) :
    choquetSetIntegral (sqrtMeasureCapacity volume) S h =
      choquetSetIntegral (sqrtMeasureCapacity (volume.restrict S)) S h := by
  simp only [choquetSetIntegral_def, show (fun A ↦ sqrtMeasureCapacity volume (A ∩ S)) =
    (fun A ↦ sqrtMeasureCapacity (volume.restrict S) (A ∩ S)) from funext fun A ↦ by
      simp [sqrtMeasureCapacity_apply, Measure.real, Measure.restrict_apply' hS]]

lemma sqrtVolume_const_eq {S : Set ℝ} (hS : MeasurableSet S) (hSfin : volume S ≠ ⊤) (c : ℝ) :
    choquetSetIntegral (sqrtMeasureCapacity volume) S (fun _ ↦ c) =
      c * sqrtMeasureCapacity volume S := by
  have hν := (isSubmodularCapacity_sqrtMeasureCapacity_restrict volume hSfin).isMonotoneCapacity
  rw [sqrtVolume_cap_restrict_eq hS, choquetSetIntegral_const hν hS c]
  simp [sqrtMeasureCapacity_apply, Measure.real, Measure.restrict_apply' hS]

/-- Subadditivity of `choquetSetIntegral (sqrtMeasureCapacity volume)` on bounded a.e.-continuous
functions on a measurable finite-measure set `S ⊆ ℝ`. -/
theorem choquetSetIntegral_sqrtVolume_add_le_of_ae_continuousWithinAt {S : Set ℝ}
    (hS : MeasurableSet S) (hSfin : volume S ≠ ⊤) {f g : ℝ → ℝ}
    {Mf Mg : ℝ} (hMf : ∀ x ∈ S, |f x| ≤ Mf) (hMg : ∀ x ∈ S, |g x| ≤ Mg)
    (hcf : ∀ᵐ x ∂(volume.restrict S), ContinuousWithinAt f S x)
    (hcg : ∀ᵐ x ∂(volume.restrict S), ContinuousWithinAt g S x) :
    choquetSetIntegral (sqrtMeasureCapacity volume) S (f + g) ≤
      choquetSetIntegral (sqrtMeasureCapacity volume) S f +
        choquetSetIntegral (sqrtMeasureCapacity volume) S g := by
  obtain ⟨f', hf'm, hf'b, hf'ae⟩ := exists_measurable_bdd_ae_eq hS (le_max_right Mf 0)
    (fun x hx ↦ (hMf x hx).trans (le_max_left _ _)) hcf
  obtain ⟨g', hg'm, hg'b, hg'ae⟩ := exists_measurable_bdd_ae_eq hS (le_max_right Mg 0)
    (fun x hx ↦ (hMg x hx).trans (le_max_left _ _)) hcg
  rw [choquetSetIntegral_sqrtVolume_congr_ae hS (hf'ae.add hg'ae),
    choquetSetIntegral_sqrtVolume_congr_ae hS hf'ae,
    choquetSetIntegral_sqrtVolume_congr_ae hS hg'ae,
    sqrtVolume_cap_restrict_eq hS, sqrtVolume_cap_restrict_eq hS, sqrtVolume_cap_restrict_eq hS]
  exact choquetSetIntegral_add_le (isSubmodularCapacity_sqrtMeasureCapacity_restrict volume hSfin)
    hS hf'm hg'm ⟨max Mf 0, hf'b⟩ ⟨max Mg 0, hg'b⟩

/-- Monotonicity of `choquetSetIntegral (sqrtMeasureCapacity μ)` on bounded functions on `S`. -/
theorem choquetSetIntegral_sqrtVolume_mono_on {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {S : Set α} (hSfin : μ S ≠ ⊤) {f g : α → ℝ}
    (hfb : ∃ M, ∀ x ∈ S, |f x| ≤ M) (hgb : ∃ M, ∀ x ∈ S, |g x| ≤ M)
    (hfg : ∀ x ∈ S, f x ≤ g x) :
    choquetSetIntegral (sqrtMeasureCapacity μ) S f ≤
      choquetSetIntegral (sqrtMeasureCapacity μ) S g := by
  classical
  rw [choquetSetIntegral_congr (fun x hx ↦ (Set.indicator_of_mem hx f).symm),
    choquetSetIntegral_congr (fun x hx ↦ (Set.indicator_of_mem hx g).symm),
    choquetSetIntegral_def, choquetSetIntegral_def]
  exact @choquetIntegral_mono α ⊤ (fun A ↦ sqrtMeasureCapacity μ (A ∩ S))
    (isMonotoneCapacity_sqrtMeasure_top μ hSfin) (S.indicator f) (S.indicator g)
    (fun _ _ ↦ trivial) (fun _ _ ↦ trivial) (bdd_indicator_of_bddOn hfb)
    (bdd_indicator_of_bddOn hgb) fun x ↦ by
      by_cases hx : x ∈ S <;> simp [hx, hfg]

lemma choquetSetIntegral_sqrtVolume_const_sandwich {S : Set ℝ} (hS : MeasurableSet S)
    (hSfin : volume S ≠ ⊤) {f : ℝ → ℝ} (hfb : ∃ M, ∀ x ∈ S, |f x| ≤ M) {lo hi : ℝ}
    (hlo : ∀ x ∈ S, lo ≤ f x) (hhi : ∀ x ∈ S, f x ≤ hi) :
    lo * sqrtMeasureCapacity volume S ≤ choquetSetIntegral (sqrtMeasureCapacity volume) S f ∧
      choquetSetIntegral (sqrtMeasureCapacity volume) S f ≤ hi * sqrtMeasureCapacity volume S :=
  ⟨by simpa [sqrtVolume_const_eq hS hSfin] using
      choquetSetIntegral_sqrtVolume_mono_on hSfin ⟨|lo|, fun _ _ ↦ le_rfl⟩ hfb hlo,
    by simpa [sqrtVolume_const_eq hS hSfin] using
      choquetSetIntegral_sqrtVolume_mono_on hSfin hfb ⟨|hi|, fun _ _ ↦ le_rfl⟩ hhi⟩

/-- Translatability of `choquetSetIntegral (sqrtMeasureCapacity μ)` on bounded functions on `S`. -/
theorem choquetSetIntegral_sqrtVolume_add_const_on {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {S : Set α} (hSfin : μ S ≠ ⊤) {f : α → ℝ}
    (hfb : ∃ M, ∀ x ∈ S, |f x| ≤ M) (c : ℝ) :
    choquetSetIntegral (sqrtMeasureCapacity μ) S (fun x ↦ f x + c) =
      choquetSetIntegral (sqrtMeasureCapacity μ) S f + c * sqrtMeasureCapacity μ S := by
  classical
  rw [choquetSetIntegral_congr (g := fun x ↦ S.indicator f x + c)
      (fun x hx ↦ by simp [Set.indicator_of_mem hx]),
    choquetSetIntegral_congr (fun x hx ↦ (Set.indicator_of_mem hx f).symm),
    choquetSetIntegral_def, choquetSetIntegral_def]
  simpa only [univ_inter] using @choquetIntegral_add_const α ⊤
    (fun A ↦ sqrtMeasureCapacity μ (A ∩ S)) (isMonotoneCapacity_sqrtMeasure_top μ hSfin)
    (S.indicator f) (fun _ _ ↦ trivial) (bdd_indicator_of_bddOn hfb) c

/-- Positive homogeneity of `choquetSetIntegral (sqrtMeasureCapacity μ)` on bounded functions. -/
theorem choquetSetIntegral_sqrtVolume_smul_of_nonneg_on {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {S : Set α} (hSfin : μ S ≠ ⊤) {f : α → ℝ}
    (hfb : ∃ M, ∀ x ∈ S, |f x| ≤ M) {c : ℝ} (hc : 0 ≤ c) :
    choquetSetIntegral (sqrtMeasureCapacity μ) S (fun x ↦ c * f x) =
      c * choquetSetIntegral (sqrtMeasureCapacity μ) S f := by
  classical
  rw [choquetSetIntegral_congr (g := fun x ↦ c * S.indicator f x)
      (fun x hx ↦ by simp [Set.indicator_of_mem hx]),
    choquetSetIntegral_congr (fun x hx ↦ (Set.indicator_of_mem hx f).symm),
    choquetSetIntegral_def, choquetSetIntegral_def]
  exact @choquetIntegral_smul_of_nonneg α ⊤ (fun A ↦ sqrtMeasureCapacity μ (A ∩ S))
    (isMonotoneCapacity_sqrtMeasure_top μ hSfin) (S.indicator f) (fun _ _ ↦ trivial)
    (bdd_indicator_of_bddOn hfb) c hc

/-- Tonelli measurability of the inner slice Choquet integral `t₁ ↦ (C)∫_{S₂} f(t₁, t₂) d√ℒ`
for bounded Borel measurable `f : ℝ × ℝ → ℝ`. -/
theorem measurable_choquetSetIntegral_sqrtVolume_prod {S₂ : Set ℝ} (hS₂ : MeasurableSet S₂)
    (hS₂fin : volume S₂ ≠ ⊤) {f : ℝ × ℝ → ℝ} (hf : Measurable f) {M : ℝ}
    (hbdd : ∀ p : ℝ × ℝ, |f p| ≤ M) :
    Measurable (fun t₁ : ℝ ↦
      choquetSetIntegral (sqrtMeasureCapacity volume) S₂ (fun t₂ ↦ f (t₁, t₂))) := by
  have hν := (isSubmodularCapacity_sqrtMeasureCapacity_restrict volume hS₂fin).isMonotoneCapacity
  have hM0 : 0 ≤ max M 0 := le_max_right M 0
  have hcap : ∀ t₁ : ℝ, choquetSetIntegral (sqrtMeasureCapacity volume) S₂ (fun t₂ ↦ f (t₁, t₂)) =
      (-max M 0) * sqrtMeasureCapacity volume S₂ +
        ∫ t in Ioc (-max M 0) (max M 0),
          sqrtMeasureCapacity volume ({t₂ | t ≤ f (t₁, t₂)} ∩ S₂) := fun t₁ ↦ by
    rw [sqrtVolume_cap_restrict_eq hS₂, choquetSetIntegral_def,
      choquetIntegral_eq_add_intervalIntegral (hν.restrict hS₂)
        (f := fun t₂ ↦ f (t₁, t₂)) (hf.comp (measurable_const.prodMk measurable_id))
        (a := -max M 0) (b := max M 0) (by linarith)
        (fun t₂ ↦ (abs_le.mp ((hbdd (t₁, t₂)).trans (le_max_left M 0))).1)
        (fun t₂ ↦ (abs_le.mp ((hbdd (t₁, t₂)).trans (le_max_left M 0))).2),
      univ_inter, intervalIntegral.integral_of_le (a := -max M 0) (b := max M 0) (by linarith)]
    congr 1
    · simp [sqrtMeasureCapacity_apply, Measure.real, Measure.restrict_apply' hS₂]
    · refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
      simp [sqrtMeasureCapacity_apply, Measure.real, Measure.restrict_apply' hS₂]
  simp_rw [hcap]; refine measurable_const.add ?_
  let E : Set ((ℝ × ℝ) × ℝ) := {q : (ℝ × ℝ) × ℝ | q.1.1 ≤ f (q.1.2, q.2) ∧ q.2 ∈ S₂}
  have hE : MeasurableSet E :=
    (measurableSet_le (measurable_fst.comp measurable_fst)
      (hf.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).inter
      (hS₂.preimage measurable_snd)
  have hm_prod : Measurable (fun q : ℝ × ℝ ↦
      sqrtMeasureCapacity volume ({t₂ | q.1 ≤ f (q.2, t₂)} ∩ S₂)) := by
    rw [show (fun q : ℝ × ℝ ↦ sqrtMeasureCapacity volume ({t₂ | q.1 ≤ f (q.2, t₂)} ∩ S₂)) =
        fun q : ℝ × ℝ ↦ Real.sqrt ((volume (Prod.mk q ⁻¹' E)).toReal) from funext fun q ↦ by
      rw [sqrtMeasureCapacity_apply, Measure.real]; congr 2]
    exact Real.continuous_sqrt.measurable.comp
      (measurable_measure_prodMk_left hE).ennreal_toReal
  exact (hm_prod.stronglyMeasurable.integral_prod_left
    (μ := volume.restrict (Ioc (-max M 0) (max M 0)))).measurable

/-- Null-invariance of the 2D iterated `√ℒ`-Choquet integral over a product `S₁ ×ˢ S₂`. -/
theorem choquetSetIntegral_sqrtVolume_iterated_congr_ae {S₁ S₂ : Set ℝ}
    (hS₁ : MeasurableSet S₁) (hS₂ : MeasurableSet S₂) {f g : ℝ × ℝ → ℝ}
    (hfg : f =ᵐ[volume.restrict (S₁ ×ˢ S₂)] g) :
    choquetSetIntegral (sqrtMeasureCapacity volume) S₁
        (fun t₁ ↦ choquetSetIntegral (sqrtMeasureCapacity volume) S₂ (fun t₂ ↦ f (t₁, t₂))) =
      choquetSetIntegral (sqrtMeasureCapacity volume) S₁
        (fun t₁ ↦ choquetSetIntegral (sqrtMeasureCapacity volume) S₂ (fun t₂ ↦ g (t₁, t₂))) := by
  have hD0 : (volume : Measure (ℝ × ℝ)) ({p : ℝ × ℝ | f p ≠ g p} ∩ (S₁ ×ˢ S₂)) = 0 := by
    rw [EventuallyEq, ae_iff, Measure.restrict_apply' (hS₁.prod hS₂)] at hfg; exact hfg
  obtain ⟨N, hDN, hNmeas, hN0⟩ := exists_measurable_superset_of_null hD0
  rw [Measure.volume_eq_prod, Measure.prod_apply hNmeas,
    lintegral_eq_zero_iff (measurable_measure_prodMk_left hNmeas)] at hN0
  refine choquetSetIntegral_sqrtVolume_congr_ae hS₁ ?_
  rw [EventuallyEq, ae_restrict_iff' hS₁]
  filter_upwards [hN0] with t₁ ht₁ ht₁S₁
  refine choquetSetIntegral_sqrtVolume_congr_ae hS₂ ?_
  rw [EventuallyEq, ae_restrict_iff' hS₂, ae_iff]
  refine measure_mono_null (fun t₂ ht₂ ↦ ?_) ht₁
  simp only [mem_ofPred_eq, not_imp] at ht₂; exact hDN ⟨ht₂.2, ht₁S₁, ht₂.1⟩

lemma unitSubIcc_const_sqrt (n k : ℕ) (c : ℝ) :
    choquetSetIntegral (sqrtMeasureCapacity volume) (unitSubIcc n k)
      (fun _ ↦ c) = c * sqrtMeasureCapacity volume (unitSubIcc n k) :=
  sqrtVolume_const_eq measurableSet_Icc (volume_unitSubIcc_ne_top n k) c

lemma unitSubIcc_sandwich (n k : ℕ) {f : ℝ → ℝ}
    (hfb : ∃ M, ∀ x ∈ unitSubIcc n k, |f x| ≤ M) {lo hi : ℝ}
    (hlo : ∀ x ∈ unitSubIcc n k, lo ≤ f x) (hhi : ∀ x ∈ unitSubIcc n k, f x ≤ hi) :
    lo * sqrtMeasureCapacity volume (unitSubIcc n k) ≤
        choquetSetIntegral (sqrtMeasureCapacity volume) (unitSubIcc n k) f ∧
      choquetSetIntegral (sqrtMeasureCapacity volume) (unitSubIcc n k) f ≤
        hi * sqrtMeasureCapacity volume (unitSubIcc n k) :=
  choquetSetIntegral_sqrtVolume_const_sandwich measurableSet_Icc
    (volume_unitSubIcc_ne_top n k) hfb hlo hhi

/-! ### 3. 1D Bernstein–Kantorovich Operators `K_n^{(1)}` and Lorentz's Theorem -/

lemma unitInterval_ae_continuousWithinAt {f : unitInterval → ℝ}
    (hf : f ∈ boundedAEContinuousSublattice unitInterval (volume.comap Subtype.val)) :
    (∃ C : ℝ, ∀ t : unitInterval, |f t| ≤ C) ∧
      ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
        ContinuousWithinAt (extendUnitInterval f) (Set.Icc (0 : ℝ) 1) t := by
  rw [mem_boundedAEContinuousSublattice_iff, Function.isBoundedAEContinuous_iff] at hf
  refine ⟨hf.1, ?_⟩
  rw [ae_restrict_iff_subtype measurableSet_Icc]
  filter_upwards [hf.2] with t ht
  exact (continuousWithinAt_iff_continuousAt_domRestrict _ t.2).mpr
    (ht.congr (Eventually.of_forall fun y ↦ (extendUnitInterval_of_mem y.2).symm))

private lemma unitInterval_intervalIntegrable {f : unitInterval → ℝ}
    (hf : f ∈ boundedAEContinuousSublattice unitInterval (volume.comap Subtype.val))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    IntervalIntegrable (extendUnitInterval f) volume a b := by
  obtain ⟨⟨C, hC⟩, hcont⟩ := unitInterval_ae_continuousWithinAt hf
  have hae := aemeasurable_of_ae_continuousWithinAt measurableSet_Icc hcont
  have hint : IntegrableOn (extendUnitInterval f) (Set.Icc (0 : ℝ) 1) volume := by
    refine Integrable.of_bound hae.aestronglyMeasurable C ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_eq_abs, extendUnitInterval_of_mem ht]; exact hC ⟨t, ht⟩
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
    (hint.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc ha hb)))

/-- Every continuous function on `unitInterval` belongs to
`boundedAEContinuousSublattice unitInterval (volume.comap Subtype.val)`. -/
theorem continuous_mem_unitIntervalAC {f : unitInterval → ℝ} (hf : Continuous f) :
    f ∈ boundedAEContinuousSublattice unitInterval (volume.comap Subtype.val) := by
  obtain ⟨M, hM⟩ := (isCompact_range hf.abs).bddAbove
  exact ⟨⟨M, fun t ↦ hM ⟨t, rfl⟩⟩, Eventually.of_forall fun _ ↦ hf.continuousAt⟩

/-- The one-dimensional **Bernstein–Kantorovich polynomial operator** `K_n^{(1)}`. -/
noncomputable def bernsteinKantorovich1D (n : ℕ) (f : unitInterval → ℝ) (x : unitInterval) : ℝ :=
  ((n : ℝ) + 1) * ∑ k ∈ Finset.range (n + 1), bernsteinWeight n k x *
    ∫ t in ((k : ℝ) / ((n : ℝ) + 1))..(((k : ℝ) + 1) / ((n : ℝ) + 1)), extendUnitInterval f t

/-- Definitional unfolding of `bernsteinKantorovich1D`. -/
theorem bernsteinKantorovich1D_def (n : ℕ) (f : unitInterval → ℝ) (x : unitInterval) :
    bernsteinKantorovich1D n f x =
      ((n : ℝ) + 1) * ∑ k ∈ Finset.range (n + 1), bernsteinWeight n k x *
        ∫ t in ((k : ℝ) / ((n : ℝ) + 1))..(((k : ℝ) + 1) / ((n : ℝ) + 1)),
          extendUnitInterval f t := rfl

/-- `bernsteinKantorovich1D n f` is continuous on `unitInterval`. -/
theorem continuous_bernsteinKantorovich1D (n : ℕ) (f : unitInterval → ℝ) :
    Continuous (bernsteinKantorovich1D n f) := by
  rw [show bernsteinKantorovich1D n f = fun x : unitInterval ↦ ((n : ℝ) + 1) *
      ∑ k ∈ Finset.range (n + 1), bernsteinWeight n k x *
        ∫ t in ((k : ℝ) / ((n : ℝ) + 1))..(((k : ℝ) + 1) / ((n : ℝ) + 1)),
          extendUnitInterval f t from funext fun x ↦ bernsteinKantorovich1D_def n f x]
  exact continuous_const.mul (continuous_finsetSum _ fun k _ ↦
    ((continuous_bernsteinWeight n k).comp continuous_subtype_val).mul continuous_const)

/-- Unitality, linearity, weak nonlinearity, and monotonicity of `bernsteinKantorovich1D n` on
`boundedAEContinuousSublattice unitInterval (volume.comap Subtype.val)` (`ℛ([0, 1])`). -/
theorem bernsteinKantorovich1D_props (n : ℕ) :
    bernsteinKantorovich1D n 1 = 1 ∧
      (∀ {f g : unitInterval → ℝ},
        f ∈ boundedAEContinuousSublattice unitInterval (volume.comap Subtype.val) →
        g ∈ boundedAEContinuousSublattice unitInterval (volume.comap Subtype.val) →
        bernsteinKantorovich1D n (f + g) =
          bernsteinKantorovich1D n f + bernsteinKantorovich1D n g) ∧
      (∀ (c : ℝ) (f : unitInterval → ℝ),
        bernsteinKantorovich1D n (c • f) = c • bernsteinKantorovich1D n f) ∧
      IsWeaklyNonlinear (⟨1, continuous_mem_unitIntervalAC continuous_const⟩ :
          boundedAEContinuousSublattice unitInterval (volume.comap Subtype.val))
        (fun f ↦ (⟨bernsteinKantorovich1D n f, continuous_mem_unitIntervalAC
          (continuous_bernsteinKantorovich1D n f)⟩ :
          boundedAEContinuousSublattice unitInterval (volume.comap Subtype.val))) ∧
      Monotone (fun f : boundedAEContinuousSublattice unitInterval (volume.comap Subtype.val) ↦
        (⟨bernsteinKantorovich1D n f, continuous_mem_unitIntervalAC
          (continuous_bernsteinKantorovich1D n f)⟩ :
          boundedAEContinuousSublattice unitInterval (volume.comap Subtype.val))) := by
  have hone : bernsteinKantorovich1D n 1 = 1 := by
    ext x; rw [bernsteinKantorovich1D_def, Pi.one_apply]
    simp_rw [show (fun t ↦ extendUnitInterval (1 : unitInterval → ℝ) t) = fun _ ↦ (1 : ℝ) from rfl,
      intervalIntegral.integral_const, smul_eq_mul, mul_one, unitSubIcc_sub, ← Finset.sum_mul,
      sum_bernsteinWeight, one_mul]
    field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]
  have hint_k : ∀ {f : unitInterval → ℝ},
      f ∈ boundedAEContinuousSublattice unitInterval (volume.comap Subtype.val) → ∀ k ≤ n,
      IntervalIntegrable (extendUnitInterval f) volume
        ((k : ℝ) / ((n : ℝ) + 1)) (((k : ℝ) + 1) / ((n : ℝ) + 1)) := fun hf k hk ↦
    unitInterval_intervalIntegrable hf (by positivity) (unitSubIcc_le n k)
      ((div_le_one (by positivity)).mpr (by exact_mod_cast Nat.succ_le_succ hk))
  have hadd : ∀ {f g : unitInterval → ℝ},
      f ∈ boundedAEContinuousSublattice unitInterval (volume.comap Subtype.val) →
      g ∈ boundedAEContinuousSublattice unitInterval (volume.comap Subtype.val) →
      bernsteinKantorovich1D n (f + g) =
        bernsteinKantorovich1D n f + bernsteinKantorovich1D n g := by
    intro f g hf hg; ext x; simp only [Pi.add_apply, bernsteinKantorovich1D_def]
    have hterm : ∀ k ∈ Finset.range (n + 1), bernsteinWeight n k x *
        (∫ t in ((k : ℝ) / ((n : ℝ) + 1))..(((k : ℝ) + 1) / ((n : ℝ) + 1)),
          extendUnitInterval (f + g) t) =
        bernsteinWeight n k x * (∫ t in ((k : ℝ) / ((n : ℝ) + 1))..(((k : ℝ) + 1) / ((n : ℝ) + 1)),
          extendUnitInterval f t) + bernsteinWeight n k x *
          (∫ t in ((k : ℝ) / ((n : ℝ) + 1))..(((k : ℝ) + 1) / ((n : ℝ) + 1)),
            extendUnitInterval g t) := fun k hk ↦ by
      have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [show extendUnitInterval (f + g) = extendUnitInterval f + extendUnitInterval g from rfl,
        Pi.add_def, intervalIntegral.integral_add (hint_k hf k hk') (hint_k hg k hk'), mul_add]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, mul_add]
  have hsmul : ∀ (c : ℝ) (f : unitInterval → ℝ),
      bernsteinKantorovich1D n (c • f) = c • bernsteinKantorovich1D n f := fun c f ↦ by
    ext x; simp only [Pi.smul_apply, smul_eq_mul, bernsteinKantorovich1D_def]
    simp_rw [show extendUnitInterval (c • f) = fun t ↦ c * extendUnitInterval f t from rfl,
      intervalIntegral.integral_const_mul,
      show ∀ k : ℕ, bernsteinWeight n k x * (c *
        ∫ t in ((k : ℝ) / ((n : ℝ) + 1))..(((k : ℝ) + 1) / ((n : ℝ) + 1)),
          extendUnitInterval f t) = c * (bernsteinWeight n k x *
        ∫ t in ((k : ℝ) / ((n : ℝ) + 1))..(((k : ℝ) + 1) / ((n : ℝ) + 1)),
          extendUnitInterval f t) from fun _ ↦ by ring,
      ← Finset.mul_sum]; ring
  let u1 : boundedAEContinuousSublattice unitInterval (volume.comap Subtype.val) :=
    ⟨1, continuous_mem_unitIntervalAC continuous_const⟩
  refine ⟨hone, @hadd, hsmul, ?_, fun f g hfg x ↦ ?_⟩
  · rw [isWeaklyNonlinear_iff, isSublinearOperator_iff]
    refine ⟨⟨fun f g x ↦ le_of_eq (congrFun (hadd f.2 g.2) x),
      fun c _ f ↦ Subtype.ext (hsmul c f.1)⟩, fun f α _ ↦ Subtype.ext ?_⟩
    change bernsteinKantorovich1D n (f.1 + α • (1 : unitInterval → ℝ)) =
      bernsteinKantorovich1D n f.1 + α • bernsteinKantorovich1D n 1
    rw [hadd f.2 ((boundedAEContinuousSublattice _ _).smul_mem α u1.2), hsmul α 1, hone]
  · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ ?_) (by positivity)
    have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on (unitSubIcc_le n k)
      (hint_k f.2 k hk') (hint_k g.2 k hk') fun t ht ↦ ?_) (bernsteinWeight_nonneg x.2.1 x.2.2)
    have htI := unitSubIcc_subset hk' ht
    rw [extendUnitInterval_of_mem htI, extendUnitInterval_of_mem htI]; exact hfg ⟨t, htI⟩

/-- Exact formula and uniform error bounds for `bernsteinKantorovich1D n` on `{id, -id, id^2}`. -/
theorem bernsteinKantorovich1D_test_bounds (n : ℕ) (x : unitInterval) :
    bernsteinKantorovich1D n (fun t ↦ (t : ℝ)) x =
        (2 * (n : ℝ) * (x : ℝ) + 1) / (2 * ((n : ℝ) + 1)) ∧
      |bernsteinKantorovich1D n (fun t ↦ (t : ℝ)) x - (x : ℝ)| ≤ 1 / (2 * ((n : ℝ) + 1)) ∧
      |bernsteinKantorovich1D n (fun t ↦ -(t : ℝ)) x - (-(x : ℝ))| ≤ 1 / (2 * ((n : ℝ) + 1)) ∧
      |bernsteinKantorovich1D n (fun t ↦ (t : ℝ) ^ 2) x - (x : ℝ) ^ 2| ≤
        (15 * (n : ℝ) + 4) / (3 * ((n : ℝ) + 1) ^ 2) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hid : bernsteinKantorovich1D n (fun t ↦ (t : ℝ)) x =
      (2 * (n : ℝ) * (x : ℝ) + 1) / (2 * ((n : ℝ) + 1)) := by
    rw [bernsteinKantorovich1D_def]
    have hterm : ∀ k ∈ Finset.range (n + 1), bernsteinWeight n k x *
        (∫ t in ((k : ℝ) / ((n : ℝ) + 1))..(((k : ℝ) + 1) / ((n : ℝ) + 1)),
          extendUnitInterval (fun t ↦ (t : ℝ)) t) =
        (0 * (k : ℝ) ^ 2 + (1 / ((n : ℝ) + 1) ^ 2) * (k : ℝ) + 1 / (2 * ((n : ℝ) + 1) ^ 2)) *
          bernsteinWeight n k x := fun k hk ↦ by
      have hc : EqOn (extendUnitInterval (fun t : unitInterval ↦ (t : ℝ))) (fun t : ℝ ↦ t)
          (uIcc ((k : ℝ) / ((n : ℝ) + 1)) (((k : ℝ) + 1) / ((n : ℝ) + 1))) := fun t ht ↦ by
        rw [uIcc_of_le (unitSubIcc_le n k)] at ht
        exact extendUnitInterval_of_mem
          (unitSubIcc_subset (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) ht)
      rw [intervalIntegral.integral_congr hc, integral_id, mul_comm (bernsteinWeight n k x)]
      field_simp [hn.ne']; ring
    rw [Finset.sum_congr rfl hterm, sum_quad_mul_bernsteinWeight]; field_simp [hn.ne']; ring
  have hid_bd : |bernsteinKantorovich1D n (fun t ↦ (t : ℝ)) x - (x : ℝ)| ≤
      1 / (2 * ((n : ℝ) + 1)) := by
    rw [hid]; exact abs_div_sub_sq_bound (by positivity)
      (by linarith [x.2.1, x.2.2]) (by linarith [x.2.1, x.2.2])
  have hneg_bd : |bernsteinKantorovich1D n (fun t ↦ -(t : ℝ)) x - (-(x : ℝ))| ≤
      1 / (2 * ((n : ℝ) + 1)) := by
    rw [show (fun t : unitInterval ↦ -(t : ℝ)) = (-1 : ℝ) • fun t : unitInterval ↦ (t : ℝ) from
        funext fun t ↦ by simp,
      (bernsteinKantorovich1D_props n).2.2.1 (-1), Pi.smul_apply, smul_eq_mul, neg_one_mul,
      ← abs_neg, show -(-bernsteinKantorovich1D n (fun t ↦ (t : ℝ)) x - -(x : ℝ)) =
        bernsteinKantorovich1D n (fun t ↦ (t : ℝ)) x - (x : ℝ) by ring]
    exact hid_bd
  have hsq_bd : |bernsteinKantorovich1D n (fun t ↦ (t : ℝ) ^ 2) x - (x : ℝ) ^ 2| ≤
      (15 * (n : ℝ) + 4) / (3 * ((n : ℝ) + 1) ^ 2) := by
    have hsq : bernsteinKantorovich1D n (fun t ↦ (t : ℝ) ^ 2) x =
        (3 * (n : ℝ) * ((n : ℝ) - 1) * (x : ℝ) ^ 2 + 6 * (n : ℝ) * (x : ℝ) + 1) /
          (3 * ((n : ℝ) + 1) ^ 2) := by
      rw [bernsteinKantorovich1D_def]
      have hterm : ∀ k ∈ Finset.range (n + 1), bernsteinWeight n k x *
          (∫ t in ((k : ℝ) / ((n : ℝ) + 1))..(((k : ℝ) + 1) / ((n : ℝ) + 1)),
            extendUnitInterval (fun t ↦ (t : ℝ) ^ 2) t) =
          ((1 / ((n : ℝ) + 1) ^ 3) * (k : ℝ) ^ 2 + (1 / ((n : ℝ) + 1) ^ 3) * (k : ℝ) +
            1 / (3 * ((n : ℝ) + 1) ^ 3)) * bernsteinWeight n k x := fun k hk ↦ by
        have hc : EqOn (extendUnitInterval (fun t : unitInterval ↦ (t : ℝ) ^ 2)) (· ^ 2)
            (uIcc ((k : ℝ) / ((n : ℝ) + 1)) (((k : ℝ) + 1) / ((n : ℝ) + 1))) := fun t ht ↦ by
          rw [uIcc_of_le (unitSubIcc_le n k)] at ht
          change extendUnitInterval (fun t : unitInterval ↦ (t : ℝ) ^ 2) t = t ^ 2
          rw [extendUnitInterval_of_mem
            (unitSubIcc_subset (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) ht)]
        rw [intervalIntegral.integral_congr hc, integral_pow, mul_comm (bernsteinWeight n k x)]
        push_cast; field_simp [hn.ne']; ring
      rw [Finset.sum_congr rfl hterm, sum_quad_mul_bernsteinWeight]; field_simp [hn.ne']; ring
    rw [hsq]
    have hxsq : (x : ℝ) ^ 2 ≤ 1 := pow_le_one₀ x.2.1 x.2.2
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    exact abs_div_sub_sq_bound (by positivity)
      (by nlinarith [sq_nonneg (x : ℝ), x.2.1, x.2.2])
      (by nlinarith [sq_nonneg (x : ℝ), x.2.1, x.2.2])
  exact ⟨hid, hid_bd, hneg_bd, hsq_bd⟩

private lemma map_euclid1EquivUnitInterval_symm_volume :
    Measure.map euclid1EquivUnitInterval.symm (volume.comap (Subtype.val : unitInterval → ℝ)) =
      volume.comap
        (Subtype.val : BoxIntegral.euclidBoxSet (BoxIntegral.unitBox 1) →
          EuclideanSpace ℝ (Fin 1)) := by
  ext s hs
  have hXmeas : MeasurableSet (BoxIntegral.euclidBoxSet (BoxIntegral.unitBox 1)) :=
    (BoxIntegral.isCompact_euclidBoxSet _).measurableSet
  rw [Measure.map_apply euclid1EquivUnitInterval.symm.measurable hs,
    (MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply,
    (MeasurableEmbedding.subtype_coe hXmeas).comap_apply]
  let hpi : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.piUnique fun _ : Fin 1 ↦ ℝ
  let imgX : Set (EuclideanSpace ℝ (Fin 1)) := Subtype.val '' s
  have himgX : MeasurableSet imgX :=
    (MeasurableEmbedding.subtype_coe hXmeas).measurableSet_image.mpr hs
  have hcomp : ((Subtype.val : unitInterval → ℝ) '' (euclid1EquivUnitInterval.symm ⁻¹' s)) =
      hpi '' (WithLp.ofLp '' imgX) := by
    ext r; simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right,
      exists_eq_right, imgX]
    constructor
    · rintro ⟨hr, hs'⟩
      have hmemX : WithLp.toLp 2 (fun _ : Fin 1 ↦ r) ∈
          BoxIntegral.euclidBoxSet (BoxIntegral.unitBox 1) := by
        rw [BoxIntegral.mem_euclidBoxSet_iff, BoxIntegral.mem_Icc_unitBox]; exact fun _ ↦ hr
      exact ⟨fun _ ↦ r, ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ r), ⟨hmemX, hs'⟩, rfl⟩, rfl⟩
    · rintro ⟨v, ⟨y, ⟨hyX, hys⟩, rfl⟩, rfl⟩
      have hy0 : hpi y.ofLp ∈ Set.Icc (0 : ℝ) 1 :=
        (BoxIntegral.mem_Icc_unitBox.mp (BoxIntegral.mem_euclidBoxSet_iff.mp hyX)) default
      have hy_eq : euclid1EquivUnitInterval.symm ⟨hpi y.ofLp, hy0⟩ = ⟨y, hyX⟩ :=
        Subtype.ext (WithLp.ofLp_injective 2 (funext fun i ↦ by
          rw [Subsingleton.elim i default]; rfl))
      refine ⟨hy0, ?_⟩; rw [hy_eq]; exact hys
  have hpre : WithLp.ofLp '' imgX = (WithLp.toLp 2) ⁻¹' imgX := by
    ext v
    exact ⟨fun ⟨x, hx, hxv⟩ ↦ by subst hxv; exact hx, fun hv ↦ ⟨WithLp.toLp 2 v, hv, rfl⟩⟩
  have hmeas_img : MeasurableSet (WithLp.ofLp '' imgX) := by
    rw [hpre]
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).measurable himgX
  have hmeas_hpi : MeasurableSet (hpi '' (WithLp.ofLp '' imgX)) :=
    hpi.measurableEmbedding.measurableSet_image.mpr hmeas_img
  rw [hcomp,
    ← (volume_preserving_piUnique (fun _ : Fin 1 ↦ ℝ)).measure_preimage hmeas_hpi.nullMeasurableSet,
    Set.preimage_image_eq _ hpi.injective, hpre]
  exact (PiLp.volume_preserving_toLp (Fin 1)).measure_preimage
    himgX.nullMeasurableSet

private abbrev unitBox1Set : Set (EuclideanSpace ℝ (Fin 1)) :=
  BoxIntegral.euclidBoxSet (BoxIntegral.unitBox 1)

private noncomputable def unitBox1Sublattice : VectorSublattice (unitBox1Set → ℝ) :=
  BoxIntegral.euclidRiemannSublattice (BoxIntegral.unitBox 1)

private lemma mem_unitIntervalAC_of_euclidRiemann (g : unitBox1Sublattice) :
    (fun t : unitInterval ↦ g.1 (euclid1EquivUnitInterval.symm t)) ∈
      boundedAEContinuousSublattice unitInterval (volume.comap Subtype.val) := by
  obtain ⟨⟨B, hB⟩, hgae⟩ :=
    BoxIntegral.mem_euclidRiemannSublattice_iff_isBoundedAEContinuous.mp g.2
  change ∀ᵐ y ∂(volume.comap
    (Subtype.val : unitBox1Set → EuclideanSpace ℝ (Fin 1))),
    ContinuousAt g.1 y at hgae
  refine ⟨⟨B, fun t ↦ hB _⟩, ?_⟩
  rw [← map_euclid1EquivUnitInterval_symm_volume,
    euclid1EquivUnitInterval.symm.isClosedEmbedding.measurableEmbedding.ae_map_iff] at hgae
  filter_upwards [hgae] with t ht
  exact ht.comp euclid1EquivUnitInterval.symm.continuous.continuousAt

private lemma mem_euclidRiemann_of_unitIntervalAC {h : unitInterval → ℝ}
    (hh : h ∈ boundedAEContinuousSublattice unitInterval (volume.comap Subtype.val)) :
    (fun y : unitBox1Set ↦
      h (euclid1EquivUnitInterval y)) ∈
      unitBox1Sublattice := by
  dsimp only [unitBox1Sublattice]
  rw [BoxIntegral.mem_euclidRiemannSublattice_iff_isBoundedAEContinuous]
  obtain ⟨⟨B, hB⟩, hhae⟩ := mem_boundedAEContinuousSublattice_iff.mp hh
  change ∀ᵐ t ∂(volume.comap Subtype.val), ContinuousAt h t at hhae
  refine ⟨⟨B, fun y ↦ hB _⟩, ?_⟩
  have hmap : Measure.map euclid1EquivUnitInterval
      (volume.comap
        (Subtype.val : unitBox1Set →
          EuclideanSpace ℝ (Fin 1))) =
      volume.comap Subtype.val := by
    rw [← map_euclid1EquivUnitInterval_symm_volume, Measure.map_map
      euclid1EquivUnitInterval.measurable euclid1EquivUnitInterval.symm.measurable]
    simp
  rw [← hmap, euclid1EquivUnitInterval.isClosedEmbedding.measurableEmbedding.ae_map_iff] at hhae
  filter_upwards [hhae] with y hy
  exact hy.comp euclid1EquivUnitInterval.continuous.continuousAt

private noncomputable def pullBackUnitIntervalOp (S : (unitInterval → ℝ) → (unitInterval → ℝ))
    (hS : ∀ {f : unitInterval → ℝ},
      f ∈ boundedAEContinuousSublattice unitInterval (volume.comap Subtype.val) →
      S f ∈ boundedAEContinuousSublattice unitInterval (volume.comap Subtype.val))
    (g : unitBox1Sublattice) :
    unitBox1Sublattice :=
  ⟨fun y ↦ S (fun t ↦ g.1 (euclid1EquivUnitInterval.symm t)) (euclid1EquivUnitInterval y),
    mem_euclidRiemann_of_unitIntervalAC (hS (mem_unitIntervalAC_of_euclidRiemann g))⟩

private lemma pullBackUnitIntervalOp_apply_symm
    (S : (unitInterval → ℝ) → (unitInterval → ℝ))
    (hS : ∀ {f : unitInterval → ℝ},
      f ∈ boundedAEContinuousSublattice unitInterval (volume.comap Subtype.val) →
      S f ∈ boundedAEContinuousSublattice unitInterval (volume.comap Subtype.val))
    (g : unitBox1Sublattice) (t : unitInterval) :
    (pullBackUnitIntervalOp S hS g).1 (euclid1EquivUnitInterval.symm t) =
      S (fun s ↦ g.1 (euclid1EquivUnitInterval.symm s)) t :=
  congrArg (S _) (euclid1EquivUnitInterval.apply_symm_apply t)

/-- **Pullback of a `unitInterval` operator family to `euclidBoxSet (unitBox 1)`**: shared bridge
allowing Section 3 Korovkin theorems on `[0, 1] ⊂ ℝ^1` to apply directly to `K_n^{(1)}` and
`K_{n, √ℒ}^{(1)}`. -/
theorem tendsto_unitInterval_of_isWeaklyNonlinear_of_monotone_of_continuousAt
    {T : ℕ → (unitInterval → ℝ) → (unitInterval → ℝ)}
    (hmem : ∀ n : ℕ, ∀ {f : unitInterval → ℝ},
      f ∈ boundedAEContinuousSublattice unitInterval (volume.comap Subtype.val) →
      T n f ∈ boundedAEContinuousSublattice unitInterval (volume.comap Subtype.val))
    (hwnl : ∀ n : ℕ, IsWeaklyNonlinear (⟨1, continuous_mem_unitIntervalAC continuous_const⟩ :
        boundedAEContinuousSublattice unitInterval (volume.comap Subtype.val))
      (fun f : boundedAEContinuousSublattice unitInterval (volume.comap Subtype.val) ↦
        (⟨T n f, hmem n f.2⟩ :
          boundedAEContinuousSublattice unitInterval (volume.comap Subtype.val))))
    (hmono : ∀ n : ℕ, Monotone (fun f : boundedAEContinuousSublattice unitInterval
      (volume.comap Subtype.val) ↦ (⟨T n f, hmem n f.2⟩ :
        boundedAEContinuousSublattice unitInterval (volume.comap Subtype.val))))
    (h1 : ∀ (n : ℕ) (x : unitInterval), T n 1 x = 1)
    (hid : ∀ x : unitInterval, Tendsto (fun n ↦ T n (fun t ↦ (t : ℝ)) x) atTop (𝓝 (x : ℝ)))
    (hneg : ∀ x : unitInterval, Tendsto (fun n ↦ T n (fun t ↦ -(t : ℝ)) x) atTop (𝓝 (-(x : ℝ))))
    (hsq : ∀ x : unitInterval,
      Tendsto (fun n ↦ T n (fun t ↦ (t : ℝ) ^ 2) x) atTop (𝓝 ((x : ℝ) ^ 2)))
    {f : unitInterval → ℝ}
    (hf : f ∈ boundedAEContinuousSublattice unitInterval (volume.comap Subtype.val))
    {x : unitInterval} (hcont : ContinuousAt f x) :
    Tendsto (fun n ↦ T n f x) atTop (𝓝 (f x)) := by
  have hwnl' : ∀ n : ℕ, IsWeaklyNonlinear (⟨1, one_mem_euclidRiemannSublattice _⟩ :
      unitBox1Sublattice)
      (pullBackUnitIntervalOp (T n) (hmem n)) := by
    intro n
    refine ⟨⟨fun g₁ g₂ y ↦
        ((hwnl n).1.1 ⟨_, mem_unitIntervalAC_of_euclidRiemann g₁⟩
          ⟨_, mem_unitIntervalAC_of_euclidRiemann g₂⟩) _,
      fun c hc g ↦ Subtype.ext (funext fun y ↦ ?_)⟩, fun g α hα ↦ Subtype.ext (funext fun y ↦ ?_)⟩
    · exact congrFun
        (congrArg Subtype.val ((hwnl n).1.2 c hc ⟨_, mem_unitIntervalAC_of_euclidRiemann g⟩))
        (euclid1EquivUnitInterval y)
    · exact congrFun
        (congrArg Subtype.val ((hwnl n).2 ⟨_, mem_unitIntervalAC_of_euclidRiemann g⟩ α hα))
        (euclid1EquivUnitInterval y)
  have hmono' : ∀ n : ℕ, Monotone (pullBackUnitIntervalOp (T n) (hmem n)) := fun n g₁ g₂ hle y ↦
    @hmono n ⟨_, mem_unitIntervalAC_of_euclidRiemann g₁⟩ ⟨_, mem_unitIntervalAC_of_euclidRiemann g₂⟩
      (fun t ↦ hle (euclid1EquivUnitInterval.symm t)) (euclid1EquivUnitInterval y)
  have htest' : ∀ h : unitBox1Sublattice,
      EuclideanSpace.MemKorovkinTestSet (unitBox1Set) h.1 →
      Tendsto (fun n ↦ (pullBackUnitIntervalOp (T n) (hmem n) h).1
        (euclid1EquivUnitInterval.symm x)) atTop (𝓝 (h.1 (euclid1EquivUnitInterval.symm x))) := by
    intro h hh
    rcases hh with hh | ⟨k, hh⟩ | ⟨k, hh⟩ | hh
    · have heq : (fun t ↦ h.1 (euclid1EquivUnitInterval.symm t)) = (1 : unitInterval → ℝ) :=
        funext fun t ↦ by rw [hh]; rfl
      have hval : h.1 (euclid1EquivUnitInterval.symm x) = 1 := by rw [hh]; rfl
      rw [hval]
      exact (tendsto_const_nhds (x := (1 : ℝ))).congr fun n ↦ by
        rw [pullBackUnitIntervalOp_apply_symm, heq, h1]
    · fin_cases k
      have heq : (fun t ↦ h.1 (euclid1EquivUnitInterval.symm t)) =
          fun t : unitInterval ↦ (t : ℝ) := funext fun t ↦ by rw [hh]; rfl
      have hval : h.1 (euclid1EquivUnitInterval.symm x) = (x : ℝ) := by rw [hh]; rfl
      rw [hval]
      exact (hid x).congr fun n ↦ by
        rw [pullBackUnitIntervalOp_apply_symm, heq]
    · fin_cases k
      have heq : (fun t ↦ h.1 (euclid1EquivUnitInterval.symm t)) =
          fun t : unitInterval ↦ -(t : ℝ) := funext fun t ↦ by rw [hh]; rfl
      have hval : h.1 (euclid1EquivUnitInterval.symm x) = -(x : ℝ) := by rw [hh]; rfl
      rw [hval]
      exact (hneg x).congr fun n ↦ by
        rw [pullBackUnitIntervalOp_apply_symm, heq]
    · have heq : (fun t ↦ h.1 (euclid1EquivUnitInterval.symm t)) =
          fun t : unitInterval ↦ (t : ℝ) ^ 2 := funext fun t ↦ by
        rw [hh]; simp only [EuclideanSpace.sumSqNorm_apply, Fin.sum_univ_one]; rfl
      have hval : h.1 (euclid1EquivUnitInterval.symm x) = (x : ℝ) ^ 2 := by
        rw [hh]; simp only [EuclideanSpace.sumSqNorm_apply, Fin.sum_univ_one]; rfl
      rw [hval]
      exact (hsq x).congr fun n ↦ by
        rw [pullBackUnitIntervalOp_apply_symm, heq]
  let fE : unitBox1Sublattice :=
    ⟨fun y ↦ f (euclid1EquivUnitInterval y), mem_euclidRiemann_of_unitIntervalAC hf⟩
  have hfE_symm : ∀ t : unitInterval, fE.1 (euclid1EquivUnitInterval.symm t) = f t := fun t ↦
    congrArg f (euclid1EquivUnitInterval.apply_symm_apply t)
  obtain ⟨⟨B, hB⟩, _⟩ := mem_boundedAEContinuousSublattice_iff.mp hf
  have hcont' : ContinuousAt (f ∘ euclid1EquivUnitInterval) (euclid1EquivUnitInterval.symm x) :=
    hcont.comp_of_eq euclid1EquivUnitInterval.continuous.continuousAt
      (euclid1EquivUnitInterval.apply_symm_apply x)
  have hres := tendsto_apply_of_isWeaklyNonlinear_of_monotone_of_continuousAt
    (one_mem_euclidRiemannSublattice _) (coordProj_mem_euclidRiemannSublattice _)
    (sumSqNorm_mem_euclidRiemannSublattice _) hwnl' hmono' htest' ⟨B, fun y ↦ hB _⟩
    (f := fE) hcont'
  rw [hfE_symm x] at hres
  exact hres.congr fun n ↦ by
    rw [pullBackUnitIntervalOp_apply_symm]
    exact congrFun (congrArg (T n) (funext hfE_symm)) x

/-- **Lorentz's Theorem (`\label{thmLorentz}`, Lorentz 1986, Theorem 2.1.1)**:
for any Riemann integrable function `f ∈ ℛ([0, 1])`, `K_n^{(1)}(f)(x) → f(x)` at every point `x`
of continuity of `f` (and hence Lebesgue-a.e. on `[0, 1]`). -/
theorem tendsto_bernsteinKantorovich1D_of_continuousAt
    {f : unitInterval → ℝ}
    (hf : f ∈ boundedAEContinuousSublattice unitInterval (volume.comap Subtype.val))
    {x : unitInterval} (hcont : ContinuousAt f x) :
    Tendsto (fun n ↦ bernsteinKantorovich1D n f x) atTop (𝓝 (f x)) := by
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h12 : Tendsto (fun n : ℕ ↦ 1 / (2 * ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using (hinv.const_mul (2 : ℝ)⁻¹).congr fun _ ↦ by ring
  have hsq_lim :
      Tendsto (fun n : ℕ ↦ (15 * (n : ℝ) + 4) / (3 * ((n : ℝ) + 1) ^ 2)) atTop (𝓝 0) := by
    have hrew : ∀ n : ℕ, (15 * (n : ℝ) + 4) / (3 * ((n : ℝ) + 1) ^ 2) =
        5 * ((n : ℝ) + 1)⁻¹ - (11 / 3 : ℝ) * (((n : ℝ) + 1)⁻¹) ^ 2 := fun n ↦ by
      have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hn]; ring
    simp_rw [hrew]
    simpa using (hinv.const_mul 5).sub ((hinv.pow 2).const_mul (11 / 3 : ℝ))
  have hprops := bernsteinKantorovich1D_props
  have hbnd := bernsteinKantorovich1D_test_bounds
  exact tendsto_unitInterval_of_isWeaklyNonlinear_of_monotone_of_continuousAt
    (T := bernsteinKantorovich1D)
    (fun n {_} _ ↦ continuous_mem_unitIntervalAC (continuous_bernsteinKantorovich1D n _))
    (fun n ↦ (hprops n).2.2.2.1)
    (fun n ↦ (hprops n).2.2.2.2)
    (fun n y ↦ congrFun (hprops n).1 y)
    (fun y ↦ tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ (hbnd n y).2.1) h12))
    (fun y ↦ tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ (hbnd n y).2.2.1) h12))
    (fun y ↦ tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ (hbnd n y).2.2.2) hsq_lim))
    hf hcont

/-- Almost-everywhere convergence of `K_n^{(1)}(f)` for every `f ∈ ℛ([0, 1])`
(`Theorem \ref{thmLorentz}`). -/
theorem tendsto_ae_bernsteinKantorovich1D
    {f : unitInterval → ℝ}
    (hf : f ∈ boundedAEContinuousSublattice unitInterval (volume.comap Subtype.val)) :
    ∀ᵐ x ∂(volume.comap (Subtype.val : unitInterval → ℝ)),
      Tendsto (fun n ↦ bernsteinKantorovich1D n f x) atTop (𝓝 (f x)) := by
  filter_upwards [(mem_boundedAEContinuousSublattice_iff.mp hf).2] with x hx
  exact tendsto_bernsteinKantorovich1D_of_continuousAt hf hx

end arxiv_2206_14102

end Papers
