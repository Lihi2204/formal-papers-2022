module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cong Ma, Reese Pathak, Martin J.
   Wainwright, "Optimally tackling covariate shift in RKHS-based nonparametric regression",
   arXiv:2205.02986, https://arxiv.org/abs/2205.02986, DOI: https://doi.org/10.1214/23-aos2268.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_02986.BoundedUpper
public import Papers.arxiv_2205_02986.LowerBound
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-!
# Finite-Rank Constrained-ERM Model and Covariate-Shift Pair

This module formalizes the rank-`n` hypercube Mercer RKHS model and its covariate-shift
source/target pair used in Section 3.3 and Appendix B of Ma, Pathak, and Wainwright under standard
Lean axioms:

1. **Finite-rank constrained-ERM RKHS**: truncated polynomial spectrum `constrainedEigenval`,
   Mercer system `constrainedMercerSystem`, `√2`-kernel bound `isKappaBoundedKernel_constrained`,
   hard target `constrainedHardFn`, and finite-dimensional coordinate constructors
   `constrainedMkTheta`.
2. **Covariate-shift source measure**: `constrainedSource` (`IsBoundedLR` via
   `isBoundedLR_constrained`), eigenfunction covariance orthogonality
   (`integral_lowerBoundEigenfun_mul_constrainedSource`), and exact diagonal operator form
   (`inner_covOp_constrainedSource`).
-/

public section

open MeasureTheory ProbabilityTheory ContinuousLinearMap
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2205_02986

noncomputable section

/-! ### 1. Finite-Rank Constrained-ERM Instance & Covariate-Shift Pair -/

/-- Truncated inverse-square Mercer eigenvalue sequence `μ_j = 1 / (j + 1)^2` for `j < n`
and `0` for `n ≤ j`. -/
def constrainedEigenval (n j : ℕ) : ℝ :=
  if j < n then 1 / ((j + 1 : ℝ) ^ 2) else 0

/-- Unapplied definitional formula for `constrainedEigenval`. -/
theorem constrainedEigenval_def (n : ℕ) :
    constrainedEigenval n = fun j : ℕ ↦ if j < n then 1 / ((j + 1 : ℝ) ^ 2) else 0 := by rfl

/-- Pointwise formula for `constrainedEigenval`. -/
theorem constrainedEigenval_apply (n j : ℕ) :
    constrainedEigenval n j = if j < n then 1 / ((j + 1 : ℝ) ^ 2) else 0 := by rfl

/-- `constrainedEigenval n` is a Mercer eigenvalue sequence for every `n : ℕ`. -/
theorem isMercerEigenvalueSeq_constrainedEigenval (n : ℕ) :
    RKHS.IsMercerEigenvalueSeq (constrainedEigenval n) := by
  rw [RKHS.isMercerEigenvalueSeq_def]
  refine ⟨fun j ↦ by rw [constrainedEigenval_apply]; split_ifs <;> positivity, ?_, ?_⟩
  · intro a b hab; simp only [constrainedEigenval_apply]
    by_cases hbn : b < n
    · have han : a < n := lt_of_le_of_lt hab hbn
      simp only [hbn, han, ↓reduceIte]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity)
        (pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 1) 2)
    · simp only [hbn, ↓reduceIte]; split_ifs <;> positivity
  · refine summable_of_ne_finset_zero (s := Finset.range n) fun j hj ↦ ?_
    simp only [Finset.mem_range, not_lt] at hj; simp [constrainedEigenval_apply, not_lt.mpr hj]

/-- Telescoping bound `(∑' j : ℕ, constrainedEigenval n j) ≤ 2`. -/
theorem tsum_constrainedEigenval_le_two (n : ℕ) :
    (∑' j : ℕ, constrainedEigenval n j) ≤ 2 := by
  rw [tsum_eq_sum (s := Finset.range n) fun j hj ↦ by
    simp only [Finset.mem_range] at hj; simp [constrainedEigenval_apply, hj]]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hsplit : Finset.range n = insert 0 (Finset.Ico 1 n) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert (by simp), constrainedEigenval_apply]
    simp only [hn, ↓reduceIte, Nat.cast_zero, zero_add, one_pow, div_one]
    have htail : ∑ j ∈ Finset.Ico 1 n, constrainedEigenval n j ≤
        ∑ j ∈ Finset.Ico 1 n, (1 / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ)) := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      rw [Finset.mem_Ico] at hj; simp only [constrainedEigenval_apply, hj.2, ↓reduceIte]
      have hj1 : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj.1
      rw [show 1 / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ) = 1 / ((j : ℝ) * ((j : ℝ) + 1)) by
        push_cast; field_simp; ring]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
    have htele : (∑ j ∈ Finset.Ico 1 n, 1 / ((j + 1 : ℕ) : ℝ)) -
        (∑ j ∈ Finset.Ico 1 n, 1 / (j : ℝ)) = 1 / (n : ℝ) - 1 := by
      simpa using Finset.sum_Ico_sub (fun j : ℕ ↦ (1 / (j : ℝ))) hn
    rw [Finset.sum_sub_distrib] at htail
    have : 0 ≤ 1 / (n : ℝ) := by positivity
    linarith

/-- Canonical `MercerSystem` for the rank-`n` constrained-ERM lower-bound construction. -/
theorem constrainedMercerSystem (n : ℕ) :
    MercerSystem lowerBoundTarget (constrainedEigenval n) lowerBoundEigenfun :=
  lowerBoundMercerSystem (isMercerEigenvalueSeq_constrainedEigenval n)

/-- The finite-rank space `MercerSpace (constrainedMercerSystem n)` has `√2`-bounded kernel. -/
theorem isKappaBoundedKernel_constrained (n : ℕ) :
    IsKappaBoundedKernel (MercerSpace (constrainedMercerSystem n)) (Real.sqrt 2) :=
  (mercerRKHS_mercerSpace (constrainedMercerSystem n)).isKappaBoundedKernel_of_isEigenfunBounded
    isEigenfunBounded_lowerBoundEigenfun (Real.sqrt_pos.mpr zero_lt_two)
    (by rw [Real.sq_sqrt zero_le_two]; exact tsum_constrainedEigenval_le_two n)

/-- First-coordinate unit target parameter `θ⋆ = (1, 0, 0, ...)`. -/
def constrainedHardTheta (j : ℕ) : ℝ := if j = 0 then 1 else 0

/-- Unapplied definitional formula for `constrainedHardTheta`. -/
theorem constrainedHardTheta_def :
    constrainedHardTheta = fun j : ℕ ↦ if j = 0 then 1 else 0 := by rfl

/-- Pointwise formula for `constrainedHardTheta`. -/
@[simp]
theorem constrainedHardTheta_apply (j : ℕ) :
    constrainedHardTheta j = if j = 0 then 1 else 0 := by rfl

/-- `constrainedHardTheta` lies in the unit Mercer ellipsoid whenever `1 ≤ n`. -/
theorem inMercerEllipsoid_constrainedHardTheta {n : ℕ} (hn : 1 ≤ n) :
    RKHS.InMercerEllipsoid (constrainedEigenval n) 1 constrainedHardTheta := by
  rw [RKHS.inMercerEllipsoid_def]
  have hsingle : (fun k : ℕ ↦ constrainedHardTheta k ^ 2 / constrainedEigenval n k) =
      fun k : ℕ ↦ if k = 0 then 1 else 0 := by
    ext k; by_cases hk : k = 0
    · subst hk; have h0n : 0 < n := hn; simp [constrainedEigenval_apply, h0n]
    · simp [hk]
  refine ⟨zero_le_one, fun k hk ↦ ?_, ?_, ?_⟩
  · by_cases hk0 : k = 0
    · subst hk0; have h0n : 0 < n := hn; simp [constrainedEigenval_apply, h0n] at hk
    · simp [hk0]
  · rw [hsingle]; exact summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
      simp [show k ≠ 0 from fun h ↦ hk (Finset.mem_singleton.mpr h)]
  · rw [hsingle, tsum_eq_single 0 (fun k hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hk)]; norm_num

/-- Hard target regression function $f^\star = \phi_0$ in
`MercerSpace (constrainedMercerSystem n)`. -/
def constrainedHardFn {n : ℕ} (hn : 1 ≤ n) : MercerSpace (constrainedMercerSystem n) :=
  (constrainedMercerSystem n).mkFn constrainedHardTheta (inMercerEllipsoid_constrainedHardTheta hn)

/-- The hard target regression function lies in the unit RKHS ball `‖constrainedHardFn hn‖ ≤ 1`. -/
theorem norm_constrainedHardFn_le {n : ℕ} (hn : 1 ≤ n) : ‖constrainedHardFn hn‖ ≤ 1 :=
  (constrainedMercerSystem n).norm_mkFn_le _ _

/-- Mercer coordinates of `constrainedHardFn hn` equal `constrainedHardTheta`. -/
@[simp]
theorem mercerCoord_constrainedHardFn {n : ℕ} (hn : 1 ≤ n) :
    mercerCoord (mercerRKHS_mercerSpace (constrainedMercerSystem n)) (constrainedHardFn hn) =
      constrainedHardTheta :=
  (constrainedMercerSystem n).mercerCoord_mkFn _ _

/-- Pointwise evaluation `constrainedHardFn hn x = lowerBoundEigenfun 0 x`. -/
theorem constrainedHardFn_apply {n : ℕ} (hn : 1 ≤ n) (x : ℕ → ℝ) :
    constrainedHardFn hn x = lowerBoundEigenfun 0 x := by
  rw [constrainedHardFn, MercerSystem.mkFn_apply, tsum_eq_single 0]
  · simp
  · intro j hj; simp [hj]

/-- All Mercer coordinates at indices `j ≥ n` vanish for functions in
`MercerSpace (constrainedMercerSystem n)`. -/
theorem mercerCoord_constrained_eq_zero_of_ge {n : ℕ}
    (f : MercerSpace (constrainedMercerSystem n)) {j : ℕ} (hj : n ≤ j) :
    mercerCoord (mercerRKHS_mercerSpace (constrainedMercerSystem n)) f j = 0 := by
  have h0 : ¬ 0 < constrainedEigenval n j := by
    rw [constrainedEigenval_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hj)]
    exact lt_irrefl 0
  rw [mercerCoord_apply, dite_eq_right_iff.mpr fun h ↦ absurd h h0]

/-- Finite-sum evaluation formula for `f : MercerSpace (constrainedMercerSystem n)`. -/
theorem constrained_apply_eq_sum {n : ℕ} (f : MercerSpace (constrainedMercerSystem n))
    (x : ℕ → ℝ) :
    f x = ∑ j ∈ Finset.range n,
      mercerCoord (mercerRKHS_mercerSpace (constrainedMercerSystem n)) f j *
        lowerBoundEigenfun j x := by
  rw [(mercerRKHS_mercerSpace (constrainedMercerSystem n)).apply_eq_tsum]
  refine tsum_eq_sum fun j hj ↦ ?_
  rw [Finset.mem_range, not_lt] at hj; rw [mercerCoord_constrained_eq_zero_of_ge f hj, zero_mul]

/-- Finite-sum formula for target squared $L^2$ distance on
`MercerSpace (constrainedMercerSystem n)`. -/
theorem l2ErrorSq_lowerBoundTarget_constrained {n : ℕ}
    (f₁ f₂ : MercerSpace (constrainedMercerSystem n)) :
    l2ErrorSq lowerBoundTarget f₁ f₂ = ∑ j ∈ Finset.range n,
      (mercerCoord (mercerRKHS_mercerSpace (constrainedMercerSystem n)) f₁ j -
        mercerCoord (mercerRKHS_mercerSpace (constrainedMercerSystem n)) f₂ j) ^ 2 := by
  rw [(mercerRKHS_mercerSpace (constrainedMercerSystem n)).l2ErrorSq_eq_l2NormSqSeq,
    RKHS.l2NormSqSeq_def]
  refine tsum_eq_sum fun j hj ↦ ?_
  rw [Finset.mem_range, not_lt] at hj
  rw [mercerCoord_constrained_eq_zero_of_ge f₁ hj,
    mercerCoord_constrained_eq_zero_of_ge f₂ hj, sub_zero, sq, mul_zero]

/-- Finite-sum formula for squared RKHS norm on `MercerSpace (constrainedMercerSystem n)`. -/
theorem norm_sq_constrained {n : ℕ} (f : MercerSpace (constrainedMercerSystem n)) :
    ‖f‖ ^ 2 = ∑ j ∈ Finset.range n,
      (mercerCoord (mercerRKHS_mercerSpace (constrainedMercerSystem n)) f j) ^ 2 /
        constrainedEigenval n j := by
  rw [(mercerRKHS_mercerSpace (constrainedMercerSystem n)).norm_sq_eq_mercerNormSqSeq,
    RKHS.mercerNormSqSeq_def]
  refine tsum_eq_sum fun j hj ↦ ?_
  rw [Finset.mem_range, not_lt] at hj
  rw [mercerCoord_constrained_eq_zero_of_ge f hj, sq, zero_mul, zero_div]

private lemma inMercerEllipsoid_finExt (n : ℕ) (θ : Fin n → ℝ) :
    RKHS.InMercerEllipsoid (constrainedEigenval n)
      (Real.sqrt (∑ j : Fin n, (θ j) ^ 2 / constrainedEigenval n j.1))
      (fun j ↦ if h : j < n then θ ⟨j, h⟩ else 0) := by
  rw [RKHS.inMercerEllipsoid_def]
  have hsum_nn : 0 ≤ ∑ j : Fin n, (θ j) ^ 2 / constrainedEigenval n j.1 :=
    Finset.sum_nonneg fun j _ ↦
      div_nonneg (sq_nonneg _) (by rw [constrainedEigenval_apply]; split_ifs <;> positivity)
  have hsumm : Summable (fun k : ℕ ↦
      (if h : k < n then θ ⟨k, h⟩ else 0) ^ 2 / constrainedEigenval n k) :=
    summable_of_ne_finset_zero (s := Finset.range n) fun k hk ↦ by
      simp only [Finset.mem_range] at hk; simp [hk]
  refine ⟨Real.sqrt_nonneg _, fun k hk ↦ ?_, hsumm, ?_⟩
  · by_cases hkn : k < n
    · rw [constrainedEigenval_apply, ite_eq_left_iff.mpr fun h ↦ absurd hkn h] at hk
      have : 0 < 1 / ((k + 1 : ℝ) ^ 2) := by positivity
      linarith
    · simp [hkn]
  · rw [Real.sq_sqrt hsum_nn, tsum_eq_sum (s := Finset.range n) fun k hk ↦ by
      simp only [Finset.mem_range] at hk; simp [hk], ← Fin.sum_univ_eq_sum_range]
    exact (Finset.sum_congr rfl fun j _ ↦ by simp [j.isLt]).le

/-- Construct the RKHS function in `MercerSpace (constrainedMercerSystem n)` with finite-dimensional
coordinate vector `θ : Fin n → ℝ`. -/
def constrainedMkTheta (n : ℕ) (θ : Fin n → ℝ) : MercerSpace (constrainedMercerSystem n) :=
  (constrainedMercerSystem n).mkFn (fun j ↦ if h : j < n then θ ⟨j, h⟩ else 0)
    (inMercerEllipsoid_finExt n θ)

/-- Mercer coordinates of `constrainedMkTheta n θ`. -/
@[simp]
theorem mercerCoord_constrainedMkTheta (n : ℕ) (θ : Fin n → ℝ) (j : ℕ) :
    mercerCoord (mercerRKHS_mercerSpace (constrainedMercerSystem n))
      (constrainedMkTheta n θ) j = if h : j < n then θ ⟨j, h⟩ else 0 := by
  rw [constrainedMkTheta, MercerSystem.mercerCoord_mkFn]

/-- Pointwise evaluation of `constrainedMkTheta n θ`. -/
theorem constrainedMkTheta_apply (n : ℕ) (θ : Fin n → ℝ) (x : ℕ → ℝ) :
    constrainedMkTheta n θ x = ∑ j : Fin n, θ j * lowerBoundEigenfun j.1 x := by
  rw [constrained_apply_eq_sum, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [j.isLt]

/-- Squared RKHS norm of `constrainedMkTheta n θ`. -/
theorem norm_sq_constrainedMkTheta (n : ℕ) (θ : Fin n → ℝ) :
    ‖constrainedMkTheta n θ‖ ^ 2 = ∑ j : Fin n, (θ j) ^ 2 / constrainedEigenval n j.1 := by
  rw [norm_sq_constrained, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [j.isLt]

/-- First-coordinate source distribution `(1 - 1 / B) δ_0 + (1 / B) Unif({±1})`. -/
def constrainedCoord0 (B : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - 1 / B) • Measure.dirac 0 +
    ENNReal.ofReal (1 / B) • TauCeti.Probability.rademacherMeasure

/-- Definitional formula for `constrainedCoord0`. -/
theorem constrainedCoord0_def (B : ℝ) :
    constrainedCoord0 B = ENNReal.ofReal (1 - 1 / B) • Measure.dirac 0 +
      ENNReal.ofReal (1 / B) • TauCeti.Probability.rademacherMeasure := by rfl

/-- Coordinatewise source distribution: `constrainedCoord0 B` at `j = 0`, Rademacher for `j ≥ 1`. -/
def constrainedCoordLaw (B : ℝ) (j : ℕ) : Measure ℝ :=
  if j = 0 then constrainedCoord0 B else TauCeti.Probability.rademacherMeasure

/-- Definitional formula for `constrainedCoordLaw`. -/
theorem constrainedCoordLaw_def (B : ℝ) (j : ℕ) :
    constrainedCoordLaw B j =
      if j = 0 then constrainedCoord0 B else TauCeti.Probability.rademacherMeasure := by rfl

/-- Independent-coordinate source measure `Measure.infinitePi (constrainedCoordLaw B)` on
`ℕ → ℝ`. -/
def constrainedSource (B : ℝ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi (constrainedCoordLaw B)

/-- Definitional formula for `constrainedSource`. -/
theorem constrainedSource_def (B : ℝ) :
    constrainedSource B = Measure.infinitePi (constrainedCoordLaw B) := by rfl

/-- `constrainedCoord0 B` is a probability measure whenever `1 ≤ B`. -/
theorem isProbabilityMeasure_constrainedCoord0 {B : ℝ} (hB : 1 ≤ B) :
    IsProbabilityMeasure (constrainedCoord0 B) := by
  refine ⟨?_⟩; rw [constrainedCoord0_def]
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  have h1 : 0 ≤ 1 - 1 / B := sub_nonneg.mpr ((div_le_one (by linarith)).mpr hB)
  rw [← ENNReal.ofReal_add h1 (by positivity), sub_add_cancel, ENNReal.ofReal_one]

/-- `constrainedCoordLaw B j` is a probability measure for every `j` whenever `1 ≤ B`. -/
theorem isProbabilityMeasure_constrainedCoordLaw {B : ℝ} (hB : 1 ≤ B) (j : ℕ) :
    IsProbabilityMeasure (constrainedCoordLaw B j) := by
  rw [constrainedCoordLaw_def]; split_ifs
  · exact isProbabilityMeasure_constrainedCoord0 hB
  · infer_instance

/-- `constrainedSource B` is a probability measure whenever `1 ≤ B`. -/
theorem isProbabilityMeasure_constrainedSource {B : ℝ} (hB : 1 ≤ B) :
    IsProbabilityMeasure (constrainedSource B) := by
  have _ : ∀ j : ℕ, IsProbabilityMeasure (constrainedCoordLaw B j) :=
    isProbabilityMeasure_constrainedCoordLaw hB
  rw [constrainedSource_def]; infer_instance

/-- The pair `(constrainedSource B, lowerBoundTarget)` has `B`-bounded likelihood ratio
`lowerBoundLR B` for every `1 ≤ B`. -/
theorem isBoundedLR_constrained {B : ℝ} (hB : 1 ≤ B) :
    IsBoundedLR (constrainedSource B) lowerBoundTarget (lowerBoundLR B) B := by
  have _ : IsProbabilityMeasure (constrainedCoord0 B) := isProbabilityMeasure_constrainedCoord0 hB
  have _ : ∀ j : ℕ, IsProbabilityMeasure (constrainedCoordLaw B j) :=
    isProbabilityMeasure_constrainedCoordLaw hB
  have hB_pos : 0 < B := by linarith
  have hmeas : Measurable (lowerBoundLR B) := by
    rw [lowerBoundLR_def]
    exact Measurable.ite ((measurableSet_singleton (0 : ℝ)).preimage (measurable_pi_apply 0))
      measurable_const measurable_const
  refine ⟨⟨hmeas, fun x ↦ by simp only [lowerBoundLR_apply]; split_ifs <;> linarith, ?_⟩,
    hB, fun x ↦ by simp only [lowerBoundLR_apply]; split_ifs <;> linarith⟩
  rw [lowerBoundTarget_def]; refine (Measure.eq_infinitePi _ fun s t ht ↦ ?_).symm
  rw [withDensity_apply _ (MeasurableSet.pi s.countable_toSet fun _ _ ↦ ht _)]
  have hfn : (fun x : ℕ → ℝ ↦ ENNReal.ofReal (lowerBoundLR B x)) =
      Set.indicator {x : ℕ → ℝ | x 0 ≠ 0} (fun _ ↦ ENNReal.ofReal B) := by
    ext x; by_cases hx : x 0 = 0 <;> simp [lowerBoundLR_apply, hx]
  have hmeas0 : MeasurableSet {x : ℕ → ℝ | x 0 ≠ 0} :=
    (measurableSet_singleton (0 : ℝ)).compl.preimage (measurable_pi_apply 0)
  rw [hfn, lintegral_indicator hmeas0, setLIntegral_const, Measure.restrict_apply hmeas0]
  let u : Set ℝ := if 0 ∈ s then t 0 else Set.univ
  let t' : ℕ → Set ℝ := fun i ↦ if i = 0 then u ∩ {0}ᶜ else t i
  have hinter :
      {x : ℕ → ℝ | x 0 ≠ 0} ∩ (s : Set ℕ).pi t = ((insert 0 s : Finset ℕ) : Set ℕ).pi t' := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_pi, Finset.coe_insert,
      Set.mem_insert_iff, Finset.mem_coe, t', u]
    constructor
    · rintro ⟨hx0, hx⟩ i (rfl | hi)
      · exact ⟨by split_ifs with h0 <;> [exact hx 0 h0; trivial], hx0⟩
      · by_cases hi0 : i = 0
        · subst hi0; exact ⟨by simpa [hi] using hx 0 hi, hx0⟩
        · simpa [hi0] using hx i hi
    · intro h
      have h0 : x 0 ∈ (if 0 ∈ s then t 0 else Set.univ) ∩ {0}ᶜ := by simpa using h 0 (Or.inl rfl)
      refine ⟨h0.2, fun i hi ↦ ?_⟩
      by_cases hi0 : i = 0
      · subst hi0; simpa [hi] using h0.1
      · simpa [hi0] using h i (Or.inr hi)
  have ht' : ∀ i ∈ insert 0 s, MeasurableSet (t' i) := fun i _ ↦ by
    dsimp [t', u]; split_ifs
    · exact (ht 0).inter (measurableSet_singleton (0 : ℝ)).compl
    · exact MeasurableSet.univ.inter (measurableSet_singleton (0 : ℝ)).compl
    · exact ht i
  have hs_ins : insert 0 s = insert 0 (s.erase 0) := by ext i; simp
  rw [hinter, constrainedSource_def, Measure.infinitePi_pi _ ht', hs_ins,
    Finset.prod_insert (Finset.notMem_erase 0 s), ← mul_assoc]
  have h0_eq : ENNReal.ofReal B * constrainedCoordLaw B 0 (t' 0) =
      TauCeti.Probability.rademacherMeasure u := by
    rw [constrainedCoordLaw_def, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), constrainedCoord0_def]
    simp only [t', ↓reduceIte, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul]
    have hdir : Measure.dirac (0 : ℝ) (u ∩ {0}ᶜ) = 0 := by simp [Measure.dirac_apply]
    have hrad_null : TauCeti.Probability.rademacherMeasure {(0 : ℝ)} = 0 := by
      rw [TauCeti.Probability.rademacherMeasure_singleton 0]; norm_num
    rw [hdir, mul_zero, zero_add, ← Set.sdiff_eq, measure_sdiff_null hrad_null, ← mul_assoc,
      ← ENNReal.ofReal_mul hB_pos.le, mul_one_div_cancel hB_pos.ne', ENNReal.ofReal_one, one_mul]
  have htail_eq : ∏ i ∈ s.erase 0, constrainedCoordLaw B i (t' i) =
      ∏ i ∈ s.erase 0, TauCeti.Probability.rademacherMeasure (t i) :=
    Finset.prod_congr rfl fun i hi ↦ by
      have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
      rw [constrainedCoordLaw_def, ite_eq_right_iff.mpr fun h ↦ absurd h hi0]
      dsimp [t']; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi0]
  rw [h0_eq, htail_eq]
  by_cases h0 : 0 ∈ s
  · simp only [u, h0, ↓reduceIte]
    exact Finset.mul_prod_erase s (fun i ↦ TauCeti.Probability.rademacherMeasure (t i)) h0
  · simp only [u, h0, ↓reduceIte, measure_univ, one_mul, Finset.erase_eq_of_notMem h0]

/-- Covariance-orthogonality of `lowerBoundEigenfun` under `constrainedSource B`. -/
theorem integral_lowerBoundEigenfun_mul_constrainedSource {B : ℝ} (hB : 1 ≤ B) (j k : ℕ) :
    ∫ x, lowerBoundEigenfun j x * lowerBoundEigenfun k x ∂(constrainedSource B) =
      if j = k then (if j = 0 then 1 / B else 1) else 0 := by
  have _ : ∀ m : ℕ, IsProbabilityMeasure (constrainedCoordLaw B m) :=
    isProbabilityMeasure_constrainedCoordLaw hB
  let clamp : ℝ → ℝ := fun t ↦ max (-1) (min 1 t)
  have hclamp_meas : Measurable clamp := measurable_const.max (measurable_const.min measurable_id)
  have hclamp_bd (t : ℝ) : |clamp t| ≤ 1 :=
    abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hmp (m : ℕ) : MeasurePreserving (Function.eval m) (constrainedSource B)
      (constrainedCoordLaw B m) := by
    rw [constrainedSource_def]; exact measurePreserving_eval_infinitePi (constrainedCoordLaw B) m
  have hint_rad : ∫ t, clamp t ∂TauCeti.Probability.rademacherMeasure = 0 := by
    rw [TauCeti.Probability.integral_rademacherMeasure]; norm_num [clamp]
  have hint_rad_sq : ∫ t, clamp t * clamp t ∂TauCeti.Probability.rademacherMeasure = 1 := by
    rw [TauCeti.Probability.integral_rademacherMeasure]; norm_num [clamp]
  have hint_c0 (g : ℝ → ℝ) (hg : Measurable g) (hb : ∀ t, |g t| ≤ 1) :
      ∫ t, g t ∂constrainedCoord0 B = (1 - 1 / B) * g 0 +
        (1 / B) * ∫ t, g t ∂TauCeti.Probability.rademacherMeasure := by
    have hrad_int : Integrable g TauCeti.Probability.rademacherMeasure :=
      Integrable.of_bound hg.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun t ↦ by
        rw [Real.norm_eq_abs]; exact hb t)
    have h1 : 0 ≤ 1 - 1 / B := sub_nonneg.mpr ((div_le_one (by linarith)).mpr hB)
    rw [constrainedCoord0_def,
      integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
        (hrad_int.smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, integral_dirac, smul_eq_mul, smul_eq_mul,
      ENNReal.toReal_ofReal h1, ENNReal.toReal_ofReal (by positivity)]
  simp_rw [lowerBoundEigenfun_def]
  by_cases hjk : j = k
  · subst hjk; simp only [↓reduceIte]
    have heq : ∫ x, clamp (x j) * clamp (x j) ∂(constrainedSource B) =
        ∫ t, clamp t * clamp t ∂(constrainedCoordLaw B j) := by
      have hmap := integral_map (μ := constrainedSource B) (measurable_pi_apply j).aemeasurable
        (f := fun t ↦ clamp t * clamp t) (by
          rw [(hmp j).map_eq]; exact (hclamp_meas.mul hclamp_meas).aestronglyMeasurable)
      rw [(hmp j).map_eq] at hmap; exact hmap.symm
    rw [heq, constrainedCoordLaw_def]
    by_cases hj0 : j = 0
    · simp only [hj0, ↓reduceIte]
      rw [hint_c0 (fun t ↦ clamp t * clamp t) (hclamp_meas.mul hclamp_meas) (fun t ↦ by
        rw [abs_mul]; exact (mul_le_mul (hclamp_bd t) (hclamp_bd t) (abs_nonneg _)
          zero_le_one).trans_eq (one_mul 1)), hint_rad_sq]
      norm_num [clamp]
    · simp [hj0, hint_rad_sq]
  · simp only [hjk, ↓reduceIte]
    have hind : iIndepFun (fun m (x : ℕ → ℝ) ↦ clamp (x m)) (constrainedSource B) := by
      rw [constrainedSource_def]
      exact iIndepFun_infinitePi (P := constrainedCoordLaw B) (X := fun _ ↦ clamp)
        (fun _ ↦ hclamp_meas)
    rw [(hind.indepFun hjk).integral_fun_mul_eq_mul_integral
      (hclamp_meas.comp (measurable_pi_apply j)).aestronglyMeasurable
      (hclamp_meas.comp (measurable_pi_apply k)).aestronglyMeasurable]
    have hmean : ∫ x, clamp (x j) ∂(constrainedSource B) = 0 := by
      have hmap := integral_map (μ := constrainedSource B) (measurable_pi_apply j).aemeasurable
        (f := clamp) (by rw [(hmp j).map_eq]; exact hclamp_meas.aestronglyMeasurable)
      rw [(hmp j).map_eq] at hmap; rw [← hmap, constrainedCoordLaw_def]
      split_ifs
      · rw [hint_c0 clamp hclamp_meas hclamp_bd, hint_rad]; norm_num [clamp]
      · exact hint_rad
    rw [hmean, zero_mul]

/-- Exact diagonal quadratic form of `RKHS.covOp` on `MercerSpace (constrainedMercerSystem n)`
under `constrainedSource B`. -/
theorem inner_covOp_constrainedSource {B : ℝ} (hB : 1 ≤ B) {n : ℕ}
    (f : MercerSpace (constrainedMercerSystem n)) :
    ⟪RKHS.covOp (MercerSpace (constrainedMercerSystem n)) (constrainedSource B) f, f⟫_ℝ =
      (1 / B) *
          (mercerCoord (mercerRKHS_mercerSpace (constrainedMercerSystem n)) f 0) ^ 2 +
        ∑ j ∈ Finset.Ico 1 n,
          (mercerCoord (mercerRKHS_mercerSpace (constrainedMercerSystem n)) f j) ^ 2 := by
  have _ : IsProbabilityMeasure (constrainedSource B) := isProbabilityMeasure_constrainedSource hB
  let H := MercerSpace (constrainedMercerSystem n)
  let hM := mercerRKHS_mercerSpace (constrainedMercerSystem n)
  let θ := mercerCoord hM f
  have hint_cov := hM.integrable_rankOne_kerFun_of_isKappaBoundedKernel
    (P := constrainedSource B) (isKappaBoundedKernel_constrained n)
  rw [RKHS.inner_covOp_eq_integral H hint_cov]
  have hpair (j k : ℕ) :
      Integrable (fun x ↦ θ j * θ k * (lowerBoundEigenfun j x * lowerBoundEigenfun k x))
        (constrainedSource B) := by
    refine Integrable.of_bound ((measurable_const.mul
      ((measurable_lowerBoundEigenfun j).mul
        (measurable_lowerBoundEigenfun k))).aestronglyMeasurable)
      |θ j * θ k| (Filter.Eventually.of_forall fun x ↦ ?_)
    have hbd (m : ℕ) : |lowerBoundEigenfun m x| ≤ 1 :=
      (isEigenfunBounded_iff lowerBoundEigenfun).mp isEigenfunBounded_lowerBoundEigenfun m x
    rw [Real.norm_eq_abs, abs_mul (θ j * θ k), abs_mul (lowerBoundEigenfun j x)]
    have h1 : |lowerBoundEigenfun j x| * |lowerBoundEigenfun k x| ≤ 1 :=
      (mul_le_mul (hbd j) (hbd k) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    exact (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)).trans_eq (mul_one _)
  have heq_fun (x : ℕ → ℝ) : ⟪f x, f x⟫_ℝ = ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
      θ j * θ k * (lowerBoundEigenfun j x * lowerBoundEigenfun k x) := by
    simp only [RCLike.inner_apply, conj_trivial, ← sq, constrained_apply_eq_sum f x]
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [heq_fun]
  rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hpair j k]
  have hrow (j : ℕ) (hj : j ∈ Finset.range n) :
      (∫ x, ∑ k ∈ Finset.range n, θ j * θ k * (lowerBoundEigenfun j x * lowerBoundEigenfun k x)
        ∂constrainedSource B) = θ j ^ 2 * (if j = 0 then 1 / B else 1) := by
    rw [integral_finsetSum _ fun k _ ↦ hpair j k]
    simp_rw [integral_const_mul, integral_lowerBoundEigenfun_mul_constrainedSource hB]
    rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [Ne.symm hkj]) (fun hn ↦ absurd hj hn)]
    simp [sq]
  rw [Finset.sum_congr rfl hrow]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [θ, mercerCoord_constrained_eq_zero_of_ge f (le_refl 0)]
  · have hsplit : Finset.range n = insert 0 (Finset.Ico 1 n) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    simp only [↓reduceIte, mul_comm (θ 0 ^ 2) (1 / B)]
    congr 1
    exact Finset.sum_congr rfl fun j hj ↦ by
      have hj1 : j ≠ 0 := by rw [Finset.mem_Ico] at hj; omega
      simp [hj1]; rfl

end

end Papers.arxiv_2205_02986
