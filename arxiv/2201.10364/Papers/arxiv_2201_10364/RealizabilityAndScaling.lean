module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steffen Schotthöfer, Tianbai Xiao, Martin
   Frank, Cory D. Hauck, "Neural network-based, structure-preserving entropy closures for the
   Boltzmann moment system", arXiv:2201.10364, https://arxiv.org/abs/2201.10364. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.PerspectiveRecession
public import PaperLib.Analysis.Matrix.Interlacing
public import Papers.arxiv_2201_10364.EntropyClosure

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Dimension Reduction, Scaling, Dual Hessian, Sampling Set, and Kershaw Inequalities

This module formalizes the dimension reduction and scaling relations, perspective convexity
equivalence, dual Hessian positive definiteness, eigenvalue-bounded Lagrange multiplier sampling
set, and 1D Kershaw realizability inequalities up to order four from Schotthöfer, Xiao, Frank,
and Hauck (arXiv:2201.10364). All results are proved under standard Lean axioms.

## Main declarations

* **Dimension reduction and scaling**: `reconstructAlphaZero`, `normalizedMultiplier`,
  `scaledMultiplier`, `laplacePotential_normalizedMultiplier_eq_one`,
  `momentVec_normalizedMultiplier_zero`, `momentVec_scaledMultiplier_eq_smul`,
  `dualObjective_scaled_eq`, `minimalEntropy_scaled_eq`.
* **Perspective convexity equivalence**: `entropyOfNormalized`, `entropyOfNormalized_of_pos`,
  `entropyOfNormalized_joinMoment_one`, `convexOn_entropyOfNormalized_iff`,
  `strictConvexOn_entropyOfNormalized`.
* **Dual Hessian and sampling set**: `dualHessian`, `dualHessian_isHermitian`,
  `dotProduct_dualHessian_mulVec`, `dualHessian_posSemidef`, `integrableOn_dualHessian_entry`,
  `dualHessian_posDef`, `samplingSet`, `isBounded_samplingSet`, `samplingSet_mono`,
  `eigenvaluesInc_gt_of_mem_samplingSet`, `rayleighQuotient_gt_of_mem_samplingSet`.
* **1D Kershaw realizability inequalities**: `moment1D`, `kershaw_order1`, `kershaw_order2`,
  `kershaw_order3_lower`, `kershaw_order3_upper`, `kershaw_order4_lower`,
  `kershaw_order4_upper`.

## Source correspondence

Read against `main.tex` (arXiv:2201.10364):
* , , ,
  , : zeroth multiplier reconstruction, normalized
  and scaled multipliers, and entropy scaling relation.
* Section 3.2 (convexity equivalence between normalized and unnormalized entropy functionals):
  `entropyOfNormalized`, `convexOn_entropyOfNormalized_iff`, `strictConvexOn_entropyOfNormalized`.
* , , : 1D Kershaw
  realizability inequalities up to fourth order, dual Hessian positive definiteness, and
  eigenvalue-bounded sampling set.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped RealInnerProductSpace Matrix

namespace Papers.arxiv_2201_10364

/-! ### Dimension Reduction, Scaling Relations, and Perspective Convexity Equivalence -/

section DimensionReduction

variable {V : Type*} [MeasurableSpace V]

/-- Zeroth multiplier reconstruction `α₀ʳ = -log ∫ v in M, exp ⟪αʳ, mʳ v⟫_ℝ ∂μ`. -/
def reconstructAlphaZero {N : ℕ} (μ : Measure V) (M : Set V)
    (mr : V → EuclideanSpace ℝ (Fin N)) (αr : EuclideanSpace ℝ (Fin N)) : ℝ :=
  -Real.log (TauCeti.laplacePotential μ M mr αr)

/-- Definitional formula for `reconstructAlphaZero`. -/
theorem reconstructAlphaZero_def {N : ℕ} (μ : Measure V) (M : Set V)
    (mr : V → EuclideanSpace ℝ (Fin N)) (αr : EuclideanSpace ℝ (Fin N)) :
    reconstructAlphaZero μ M mr αr = -Real.log (TauCeti.laplacePotential μ M mr αr) := rfl

/-- The normalized Lagrange multiplier `αⁿ = [α₀ʳ, αʳ]` associated with `αʳ`. -/
def normalizedMultiplier {N : ℕ} (μ : Measure V) (M : Set V)
    (mr : V → EuclideanSpace ℝ (Fin N)) (αr : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin (N + 1)) :=
  joinMoment (reconstructAlphaZero μ M mr αr) αr

/-- Definitional formula for `normalizedMultiplier`. -/
theorem normalizedMultiplier_def {N : ℕ} (μ : Measure V) (M : Set V)
    (mr : V → EuclideanSpace ℝ (Fin N)) (αr : EuclideanSpace ℝ (Fin N)) :
    normalizedMultiplier μ M mr αr = joinMoment (reconstructAlphaZero μ M mr αr) αr := rfl

/-- Zeroth coordinate of `normalizedMultiplier`. -/
@[simp]
theorem normalizedMultiplier_zero {N : ℕ} (μ : Measure V) (M : Set V)
    (mr : V → EuclideanSpace ℝ (Fin N)) (αr : EuclideanSpace ℝ (Fin N)) :
    normalizedMultiplier μ M mr αr 0 = reconstructAlphaZero μ M mr αr := rfl

/-- Higher coordinates of `normalizedMultiplier`. -/
@[simp]
theorem normalizedMultiplier_succ {N : ℕ} (μ : Measure V) (M : Set V)
    (mr : V → EuclideanSpace ℝ (Fin N)) (αr : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    normalizedMultiplier μ M mr αr i.succ = αr i := rfl

/-- The scaled Lagrange multiplier `α = [α₀ʳ + log u₀, αʳ]` for a zeroth moment `u₀ > 0`. -/
def scaledMultiplier {N : ℕ} (μ : Measure V) (M : Set V)
    (mr : V → EuclideanSpace ℝ (Fin N)) (αr : EuclideanSpace ℝ (Fin N)) (u₀ : ℝ) :
    EuclideanSpace ℝ (Fin (N + 1)) :=
  joinMoment (reconstructAlphaZero μ M mr αr + Real.log u₀) αr

/-- Definitional formula for `scaledMultiplier`. -/
theorem scaledMultiplier_def {N : ℕ} (μ : Measure V) (M : Set V)
    (mr : V → EuclideanSpace ℝ (Fin N)) (αr : EuclideanSpace ℝ (Fin N)) (u₀ : ℝ) :
    scaledMultiplier μ M mr αr u₀ =
      joinMoment (reconstructAlphaZero μ M mr αr + Real.log u₀) αr := rfl

/-- Zeroth coordinate of `scaledMultiplier`. -/
@[simp]
theorem scaledMultiplier_zero {N : ℕ} (μ : Measure V) (M : Set V)
    (mr : V → EuclideanSpace ℝ (Fin N)) (αr : EuclideanSpace ℝ (Fin N)) (u₀ : ℝ) :
    scaledMultiplier μ M mr αr u₀ 0 = reconstructAlphaZero μ M mr αr + Real.log u₀ := rfl

/-- Higher coordinates of `scaledMultiplier`. -/
@[simp]
theorem scaledMultiplier_succ {N : ℕ} (μ : Measure V) (M : Set V)
    (mr : V → EuclideanSpace ℝ (Fin N)) (αr : EuclideanSpace ℝ (Fin N)) (u₀ : ℝ) (i : Fin N) :
    scaledMultiplier μ M mr αr u₀ i.succ = αr i := rfl

/-- Normalization identity: when `0 < laplacePotential μ M mr αr` and `m v = joinMoment 1 (mr v)`
on measurable `M`, the Laplace potential at `normalizedMultiplier` equals `1`. -/
theorem laplacePotential_normalizedMultiplier_eq_one {N : ℕ} {μ : Measure V} {M : Set V}
    {mr : V → EuclideanSpace ℝ (Fin N)} {m : V → EuclideanSpace ℝ (Fin (N + 1))}
    (hM : MeasurableSet M) (hm : ∀ v ∈ M, m v = joinMoment 1 (mr v))
    {αr : EuclideanSpace ℝ (Fin N)} (hpos : 0 < TauCeti.laplacePotential μ M mr αr) :
    TauCeti.laplacePotential μ M m (normalizedMultiplier μ M mr αr) = 1 := by
  rw [TauCeti.laplacePotential_apply]
  have hcongr : (∫ v in M, Real.exp ⟪normalizedMultiplier μ M mr αr, m v⟫_ℝ ∂μ) =
      ∫ v in M, Real.exp (reconstructAlphaZero μ M mr αr) * Real.exp ⟪αr, mr v⟫_ℝ ∂μ := by
    refine setIntegral_congr_fun hM fun v hv ↦ ?_
    rw [hm v hv, normalizedMultiplier_def, inner_joinMoment, mul_one, Real.exp_add]
  rw [hcongr, integral_const_mul, ← TauCeti.laplacePotential_apply, reconstructAlphaZero_def,
    Real.exp_neg, Real.exp_log hpos, inv_mul_cancel₀ hpos.ne']

/-- The zeroth moment of the reconstruction at `normalizedMultiplier` equals `1`. -/
theorem momentVec_normalizedMultiplier_zero {N : ℕ} {μ : Measure V} {M : Set V}
    {mr : V → EuclideanSpace ℝ (Fin N)} {m : V → EuclideanSpace ℝ (Fin (N + 1))}
    (hM : MeasurableSet M) (hm : ∀ v ∈ M, m v = joinMoment 1 (mr v))
    {αr : EuclideanSpace ℝ (Fin N)} (hpos : 0 < TauCeti.laplacePotential μ M mr αr)
    (hInt : IntegrableOn (fun v ↦
      entropyReconstruction m (normalizedMultiplier μ M mr αr) v • m v) M μ) :
    momentVec μ M m (entropyReconstruction m (normalizedMultiplier μ M mr αr)) 0 = 1 := by
  rw [momentVec_apply hInt 0]
  have hcongr :
      (∫ v in M, entropyReconstruction m (normalizedMultiplier μ M mr αr) v * m v 0 ∂μ) =
        TauCeti.laplacePotential μ M m (normalizedMultiplier μ M mr αr) := by
    rw [TauCeti.laplacePotential_apply]
    refine setIntegral_congr_fun hM fun v hv ↦ ?_
    have hm0 : m v 0 = 1 := by rw [hm v hv, joinMoment_zero]
    rw [hm0, mul_one, entropyReconstruction_def]
  rw [hcongr, laplacePotential_normalizedMultiplier_eq_one hM hm hpos]

/-- Scaling relation for reconstructed moments: shifting the zeroth multiplier by `log u₀`
scales the reconstructed moment vector by `u₀`. -/
theorem momentVec_scaledMultiplier_eq_smul {N : ℕ} {μ : Measure V} {M : Set V}
    {mr : V → EuclideanSpace ℝ (Fin N)} {m : V → EuclideanSpace ℝ (Fin (N + 1))}
    (hM : MeasurableSet M) (hm0 : ∀ v ∈ M, m v 0 = 1)
    (αr : EuclideanSpace ℝ (Fin N)) {u₀ : ℝ} (hu₀ : 0 < u₀) :
    momentVec μ M m (entropyReconstruction m (scaledMultiplier μ M mr αr u₀)) =
      u₀ • momentVec μ M m (entropyReconstruction m (normalizedMultiplier μ M mr αr)) := by
  rw [momentVec_def, momentVec_def, ← integral_smul]
  refine setIntegral_congr_fun hM fun v hv ↦ ?_
  have hinner : ⟪scaledMultiplier μ M mr αr u₀, m v⟫_ℝ =
      Real.log u₀ + ⟪normalizedMultiplier μ M mr αr, m v⟫_ℝ := by
    have hmv : m v = joinMoment 1 (splitMoment (m v)).2 := by
      conv_lhs => rw [← joinMoment_splitMoment (m v), splitMoment_fst, hm0 v hv]
    rw [hmv, scaledMultiplier_def, normalizedMultiplier_def, inner_joinMoment, inner_joinMoment]
    ring
  rw [entropyReconstruction_def, entropyReconstruction_def, hinner, Real.exp_add,
    Real.exp_log hu₀, smul_smul]

/-- Scaling relation for the dual objective: for `u₀ > 0` and normalized `uⁿ` (`uⁿ 0 = 1`),
`dualObjective μ M m (u₀ • uⁿ) [α₀ + log u₀, αʳ] = u₀ * dualObjective μ M m uⁿ [α₀, αʳ] +
u₀ * log u₀`. -/
theorem dualObjective_scaled_eq {N : ℕ} {μ : Measure V} {M : Set V}
    {m : V → EuclideanSpace ℝ (Fin (N + 1))} (hM : MeasurableSet M)
    (hm0 : ∀ v ∈ M, m v 0 = 1) {un : EuclideanSpace ℝ (Fin (N + 1))} (hun0 : un 0 = 1)
    {u₀ : ℝ} (hu₀ : 0 < u₀) (α₀ : ℝ) (αr : EuclideanSpace ℝ (Fin N)) :
    dualObjective μ M m (u₀ • un) (joinMoment (α₀ + Real.log u₀) αr) =
      u₀ * dualObjective μ M m un (joinMoment α₀ αr) + u₀ * Real.log u₀ := by
  have hun : un = joinMoment 1 (splitMoment un).2 := by
    conv_lhs => rw [← joinMoment_splitMoment un, splitMoment_fst, hun0]
  have hinner : ⟪joinMoment (α₀ + Real.log u₀) αr, u₀ • un⟫_ℝ =
      u₀ * ⟪joinMoment α₀ αr, un⟫_ℝ + u₀ * Real.log u₀ := by
    rw [real_inner_smul_right, hun, inner_joinMoment, inner_joinMoment]
    ring
  have hlap : TauCeti.laplacePotential μ M m (joinMoment (α₀ + Real.log u₀) αr) =
      u₀ * TauCeti.laplacePotential μ M m (joinMoment α₀ αr) := by
    rw [TauCeti.laplacePotential_apply, TauCeti.laplacePotential_apply, ← integral_const_mul]
    refine setIntegral_congr_fun hM fun v hv ↦ ?_
    have hmv : m v = joinMoment 1 (splitMoment (m v)).2 := by
      conv_lhs => rw [← joinMoment_splitMoment (m v), splitMoment_fst, hm0 v hv]
    rw [hmv, inner_joinMoment, inner_joinMoment,
      show (α₀ + Real.log u₀) * 1 + ⟪αr, (splitMoment (m v)).2⟫_ℝ =
        Real.log u₀ + (α₀ * 1 + ⟪αr, (splitMoment (m v)).2⟫_ℝ) by ring,
      Real.exp_add, Real.exp_log hu₀]
  rw [dualObjective_def, dualObjective_def, hinner, hlap]
  ring

end DimensionReduction

section MinimalEntropyScaling

variable {V : Type*} [TopologicalSpace V] [MeasurableSpace V] [OpensMeasurableSpace V]

/-- Entropy scaling identity `h(u₀ • uⁿ) = u₀ * h(uⁿ) + u₀ * log u₀` for the minimal entropy
functional at a normalized reconstructed moment `uⁿ`. -/
theorem minimalEntropy_scaled_eq {N : ℕ} {μ : Measure V} {M : Set V}
    {m : V → EuclideanSpace ℝ (Fin (N + 1))} (hM : IsCompact M) (hM_meas : MeasurableSet M)
    [IsFiniteMeasure (μ.restrict M)] (hm : ContinuousOn m M)
    (hpos : ∀ U, IsOpen U → (U ∩ M).Nonempty → 0 < μ (U ∩ M))
    (hspan : Submodule.span ℝ (m '' M) = ⊤)
    (hm0 : ∀ v ∈ M, m v 0 = 1) (α₀ : ℝ) (αr : EuclideanSpace ℝ (Fin N))
    (hun0 : momentVec μ M m (entropyReconstruction m (joinMoment α₀ αr)) 0 = 1)
    {u₀ : ℝ} (hu₀ : 0 < u₀) :
    minimalEntropy μ M m (u₀ • momentVec μ M m (entropyReconstruction m (joinMoment α₀ αr))) =
      u₀ * minimalEntropy μ M m (momentVec μ M m (entropyReconstruction m (joinMoment α₀ αr))) +
        u₀ * Real.log u₀ := by
  have hmom : momentVec μ M m (entropyReconstruction m (joinMoment (α₀ + Real.log u₀) αr)) =
      u₀ • momentVec μ M m (entropyReconstruction m (joinMoment α₀ αr)) := by
    rw [momentVec_def, momentVec_def, ← integral_smul]
    refine setIntegral_congr_fun hM_meas fun v hv ↦ ?_
    have hmv : m v = joinMoment 1 (splitMoment (m v)).2 := by
      conv_lhs => rw [← joinMoment_splitMoment (m v), splitMoment_fst, hm0 v hv]
    rw [entropyReconstruction_def, entropyReconstruction_def, hmv, inner_joinMoment,
      inner_joinMoment, show (α₀ + Real.log u₀) * 1 + ⟪αr, (splitMoment (m v)).2⟫_ℝ =
        Real.log u₀ + (α₀ * 1 + ⟪αr, (splitMoment (m v)).2⟫_ℝ) by ring,
      Real.exp_add, Real.exp_log hu₀, smul_smul]
  rw [← hmom, minimalEntropy_def, minimalEntropy_def,
    fenchelConjugate_laplacePotential_eq_dualObjective hM hM_meas hm hpos hspan,
    fenchelConjugate_laplacePotential_eq_dualObjective hM hM_meas hm hpos hspan, hmom]
  exact dualObjective_scaled_eq hM_meas hm0 hun0 hu₀ α₀ αr

end MinimalEntropyScaling

section PerspectiveConvexity

/-- The unnormalized entropy functional induced from a normalized entropy `hn : ℝ^N → ℝ` via
perspective homogenization plus the `u₀ * log u₀` entropy-scaling term. -/
def entropyOfNormalized {N : ℕ} (hn : EuclideanSpace ℝ (Fin N) → ℝ)
    (u : EuclideanSpace ℝ (Fin (N + 1))) : ℝ :=
  TauCeti.realPerspective hn ((splitMoment u).2, (splitMoment u).1) +
    (splitMoment u).1 * Real.log (splitMoment u).1

/-- Definitional formula for `entropyOfNormalized`. -/
theorem entropyOfNormalized_def {N : ℕ} (hn : EuclideanSpace ℝ (Fin N) → ℝ)
    (u : EuclideanSpace ℝ (Fin (N + 1))) :
    entropyOfNormalized hn u =
      TauCeti.realPerspective hn ((splitMoment u).2, (splitMoment u).1) +
        (splitMoment u).1 * Real.log (splitMoment u).1 := rfl

/-- On `0 < u 0`, `entropyOfNormalized hn u` evaluates to
`u 0 * hn ((u 0)⁻¹ • (splitMoment u).2) + u 0 * log (u 0)`. -/
theorem entropyOfNormalized_of_pos {N : ℕ} (hn : EuclideanSpace ℝ (Fin N) → ℝ)
    {u : EuclideanSpace ℝ (Fin (N + 1))} (hu : 0 < u 0) :
    entropyOfNormalized hn u =
      u 0 * hn ((u 0)⁻¹ • (splitMoment u).2) + u 0 * Real.log (u 0) := by
  rw [entropyOfNormalized_def, splitMoment_fst,
    TauCeti.realPerspective_of_pos hn (p := ((splitMoment u).2, u 0)) hu]

/-- At zeroth moment `1`, `entropyOfNormalized hn (joinMoment 1 ur)` recovers `hn ur`. -/
@[simp]
theorem entropyOfNormalized_joinMoment_one {N : ℕ} (hn : EuclideanSpace ℝ (Fin N) → ℝ)
    (ur : EuclideanSpace ℝ (Fin N)) :
    entropyOfNormalized hn (joinMoment 1 ur) = hn ur := by
  rw [entropyOfNormalized_of_pos hn (by simp)]
  simp

/-- The open moment cone over a convex set `S ⊆ ℝ^N` is convex in `ℝ^(N+1)`. -/
private lemma convex_openMomentCone {N : ℕ} {S : Set (EuclideanSpace ℝ (Fin N))}
    (hS : Convex ℝ S) :
    Convex ℝ {u : EuclideanSpace ℝ (Fin (N + 1)) | 0 < u 0 ∧ (u 0)⁻¹ • (splitMoment u).2 ∈ S} := by
  intro u₁ hu₁ u₂ hu₂ a b ha hb hab
  have hmem := TauCeti.convex_openCone hS
    (x := ((splitMoment u₁).2, u₁ 0)) hu₁ (y := ((splitMoment u₂).2, u₂ 0)) hu₂ ha hb hab
  simpa only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul, PiLp.add_apply, PiLp.smul_apply, splitMoment_add, splitMoment_smul] using hmem

/-- Convexity equivalence: for a convex set `S ⊆ ℝ^N`, the unnormalized entropy functional
`entropyOfNormalized hn` is convex on the open cone over `S` if and only if `hn` is convex on
`S`. -/
theorem convexOn_entropyOfNormalized_iff {N : ℕ} {S : Set (EuclideanSpace ℝ (Fin N))}
    (hS : Convex ℝ S) {hn : EuclideanSpace ℝ (Fin N) → ℝ} :
    ConvexOn ℝ {u : EuclideanSpace ℝ (Fin (N + 1)) | 0 < u 0 ∧ (u 0)⁻¹ • (splitMoment u).2 ∈ S}
      (entropyOfNormalized hn) ↔ ConvexOn ℝ S hn := by
  constructor
  · intro hconv
    refine ⟨hS, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hx' : joinMoment 1 x ∈ {u : EuclideanSpace ℝ (Fin (N + 1)) |
        0 < u 0 ∧ (u 0)⁻¹ • (splitMoment u).2 ∈ S} := by
      simp [hx]
    have hy' : joinMoment 1 y ∈ {u : EuclideanSpace ℝ (Fin (N + 1)) |
        0 < u 0 ∧ (u 0)⁻¹ • (splitMoment u).2 ∈ S} := by
      simp [hy]
    have hstep := hconv.2 hx' hy' ha hb hab
    have hcomb : a • joinMoment 1 x + b • joinMoment 1 y = joinMoment 1 (a • x + b • y) := by
      rw [← joinMoment_smul, ← joinMoment_smul, ← joinMoment_add, mul_one, mul_one, hab]
    simpa only [hcomb, entropyOfNormalized_joinMoment_one] using hstep
  · intro hhn
    refine ⟨convex_openMomentCone hS, fun u₁ hu₁ u₂ hu₂ a b ha hb hab ↦ ?_⟩
    have hpersp := (TauCeti.convexOn_realPerspective hhn).2
      (x := ((splitMoment u₁).2, u₁ 0)) hu₁ (y := ((splitMoment u₂).2, u₂ 0)) hu₂ ha hb hab
    have hmlog := Real.strictConvexOn_mul_log.convexOn.2 hu₁.1.le hu₂.1.le ha hb hab
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hpersp hmlog
    simp only [entropyOfNormalized_def, splitMoment_add, splitMoment_smul, Prod.fst_add,
      Prod.snd_add, Prod.smul_fst, Prod.smul_snd, splitMoment_fst, smul_eq_mul]
    linarith

/-- Strict convexity preservation: if `hn` is strictly convex on `S ⊆ ℝ^N`, then
`entropyOfNormalized hn` is strictly convex on the entire open moment cone over `S` (strictness
along rays is supplied by the `u₀ * log u₀` term). -/
theorem strictConvexOn_entropyOfNormalized {N : ℕ} {S : Set (EuclideanSpace ℝ (Fin N))}
    {hn : EuclideanSpace ℝ (Fin N) → ℝ} (hhn : StrictConvexOn ℝ S hn) :
    StrictConvexOn ℝ
      {u : EuclideanSpace ℝ (Fin (N + 1)) | 0 < u 0 ∧ (u 0)⁻¹ • (splitMoment u).2 ∈ S}
      (entropyOfNormalized hn) := by
  refine ⟨convex_openMomentCone hhn.1, fun u₁ hu₁ u₂ hu₂ hne a b ha hb hab ↦ ?_⟩
  simp only [entropyOfNormalized_def, splitMoment_add, splitMoment_smul, Prod.fst_add,
    Prod.snd_add, Prod.smul_fst, Prod.smul_snd, splitMoment_fst, smul_eq_mul]
  by_cases h0 : u₁ 0 = u₂ 0
  · have hsnd : (u₁ 0)⁻¹ • (splitMoment u₁).2 ≠ (u₂ 0)⁻¹ • (splitMoment u₂).2 := by
      intro heq
      apply hne
      rw [← joinMoment_splitMoment u₁, ← joinMoment_splitMoment u₂, splitMoment_fst,
        splitMoment_fst, h0]
      congr 1
      rw [h0] at heq
      exact smul_right_injective _ (inv_ne_zero hu₂.1.ne') heq
    have hpersp := TauCeti.strictConvex_realPerspective_of_ne hhn
      (p₁ := ((splitMoment u₁).2, u₁ 0)) hu₁ (p₂ := ((splitMoment u₂).2, u₂ 0)) hu₂
      hsnd ha hb hab
    have hlog : (a * u₁ 0 + b * u₂ 0) * Real.log (a * u₁ 0 + b * u₂ 0) =
        a * (u₁ 0 * Real.log (u₁ 0)) + b * (u₂ 0 * Real.log (u₂ 0)) := by
      rw [h0, ← add_mul, hab, one_mul]
      linear_combination -(u₂ 0 * Real.log (u₂ 0)) * hab
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hpersp
    linarith
  · have hpersp := (TauCeti.convexOn_realPerspective hhn.convexOn).2
      (x := ((splitMoment u₁).2, u₁ 0)) hu₁ (y := ((splitMoment u₂).2, u₂ 0)) hu₂
      ha.le hb.le hab
    have hmlog := Real.strictConvexOn_mul_log.2 hu₁.1.le hu₂.1.le h0 ha hb hab
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hpersp hmlog
    linarith

end PerspectiveConvexity

/-! ### Dual Hessian, Eigenvalue Sampling Set, and Kershaw 1D Realizability Inequalities -/

section DualHessianAndSampling

variable {V : Type*} [MeasurableSpace V]

/-- The dual Hessian matrix `H(α)_{ij} = ∫ v in M, m_i(v) m_j(v) exp ⟪α, m v⟫_ℝ ∂μ`. -/
def dualHessian {d : ℕ} (μ : Measure V) (M : Set V)
    (m : V → EuclideanSpace ℝ (Fin d)) (α : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ ∫ v in M, m v i * m v j * Real.exp ⟪α, m v⟫_ℝ ∂μ

/-- Definitional formula for `dualHessian`. -/
theorem dualHessian_def {d : ℕ} (μ : Measure V) (M : Set V)
    (m : V → EuclideanSpace ℝ (Fin d)) (α : EuclideanSpace ℝ (Fin d)) :
    dualHessian μ M m α =
      Matrix.of fun i j ↦ ∫ v in M, m v i * m v j * Real.exp ⟪α, m v⟫_ℝ ∂μ := rfl

/-- Entry `(i, j)` of `dualHessian`. -/
theorem dualHessian_apply {d : ℕ} (μ : Measure V) (M : Set V)
    (m : V → EuclideanSpace ℝ (Fin d)) (α : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    dualHessian μ M m α i j = ∫ v in M, m v i * m v j * Real.exp ⟪α, m v⟫_ℝ ∂μ := rfl

/-- The dual Hessian `dualHessian μ M m α` is symmetric (Hermitian over `ℝ`). -/
theorem dualHessian_isHermitian {d : ℕ} (μ : Measure V) (M : Set V)
    (m : V → EuclideanSpace ℝ (Fin d)) (α : EuclideanSpace ℝ (Fin d)) :
    (dualHessian μ M m α).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, dualHessian_apply]
  exact integral_congr_ae (Eventually.of_forall fun v ↦ by ring)

/-- Quadratic form representation of `dualHessian`:
`star x ⬝ᵥ dualHessian μ M m α *ᵥ x = ∫ v in M, ⟪WithLp.toLp 2 x, m v⟫_ℝ ^ 2 * exp ⟪α, m v⟫_ℝ ∂μ`.
-/
theorem dotProduct_dualHessian_mulVec {d : ℕ} {μ : Measure V} {M : Set V}
    {m : V → EuclideanSpace ℝ (Fin d)} {α : EuclideanSpace ℝ (Fin d)}
    (hInt : ∀ i j, IntegrableOn (fun v ↦ m v i * m v j * Real.exp ⟪α, m v⟫_ℝ) M μ)
    (x : Fin d → ℝ) :
    star x ⬝ᵥ (dualHessian μ M m α) *ᵥ x =
      ∫ v in M, ⟪WithLp.toLp 2 x, m v⟫_ℝ ^ 2 * Real.exp ⟪α, m v⟫_ℝ ∂μ := by
  have hsum : ∀ i, (∫ v in M, ∑ j : Fin d,
      x i * x j * (m v i * m v j * Real.exp ⟪α, m v⟫_ℝ) ∂μ) =
      ∑ j : Fin d, x i * x j * dualHessian μ M m α i j := fun i ↦ by
    rw [integral_finsetSum _ fun j _ ↦ (hInt i j).const_mul (x i * x j)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, dualHessian_apply]
  have hdouble :
      (∫ v in M, ∑ i : Fin d, ∑ j : Fin d,
        x i * x j * (m v i * m v j * Real.exp ⟪α, m v⟫_ℝ) ∂μ) =
      ∑ i : Fin d, ∑ j : Fin d, x i * x j * dualHessian μ M m α i j := by
    rw [integral_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ (hInt i j).const_mul (x i * x j)]
    exact Finset.sum_congr rfl fun i _ ↦ hsum i
  have hlhs : star x ⬝ᵥ (dualHessian μ M m α) *ᵥ x =
      ∑ i : Fin d, ∑ j : Fin d, x i * x j * dualHessian μ M m α i j := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hlhs, ← hdouble]
  refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
  dsimp only
  have hinner : ⟪WithLp.toLp 2 x, m v⟫_ℝ = ∑ i : Fin d, x i * m v i := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hinner, sq, Finset.sum_mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- The dual Hessian is positive semidefinite whenever its entries are integrable on `M`. -/
theorem dualHessian_posSemidef {d : ℕ} {μ : Measure V} {M : Set V}
    {m : V → EuclideanSpace ℝ (Fin d)} {α : EuclideanSpace ℝ (Fin d)}
    (hInt : ∀ i j, IntegrableOn (fun v ↦ m v i * m v j * Real.exp ⟪α, m v⟫_ℝ) M μ) :
    (dualHessian μ M m α).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨dualHessian_isHermitian μ M m α, fun x ↦ ?_⟩
  rw [dotProduct_dualHessian_mulVec hInt x]
  exact integral_nonneg fun v ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le

/-- The eigenvalue- and norm-bounded Lagrange multiplier sampling set
`B_{M, τ} = {αʳ : ‖αʳ‖ < M_bound ∧ τ < λ_min(H(αⁿ))}` for rejection sampling. -/
def samplingSet {N : ℕ} (μ : Measure V) (M : Set V)
    (mr : V → EuclideanSpace ℝ (Fin N)) (M_bound τ : ℝ) : Set (EuclideanSpace ℝ (Fin N)) :=
  {αr : EuclideanSpace ℝ (Fin N) |
    ‖αr‖ < M_bound ∧
      τ < (dualHessian_isHermitian μ M (fun v ↦ joinMoment 1 (mr v))
        (normalizedMultiplier μ M mr αr)).eigenvaluesInc ⟨0, by simp⟩}

/-- Membership characterization of `samplingSet`. -/
@[simp]
theorem mem_samplingSet_iff {N : ℕ} {μ : Measure V} {M : Set V}
    {mr : V → EuclideanSpace ℝ (Fin N)} {M_bound τ : ℝ} {αr : EuclideanSpace ℝ (Fin N)} :
    αr ∈ samplingSet μ M mr M_bound τ ↔
      ‖αr‖ < M_bound ∧
        τ < (dualHessian_isHermitian μ M (fun v ↦ joinMoment 1 (mr v))
          (normalizedMultiplier μ M mr αr)).eigenvaluesInc ⟨0, by simp⟩ := Iff.rfl

/-- Every sampling set `B_{M, τ}` is bounded. -/
theorem isBounded_samplingSet {N : ℕ} (μ : Measure V) (M : Set V)
    (mr : V → EuclideanSpace ℝ (Fin N)) (M_bound τ : ℝ) :
    Bornology.IsBounded (samplingSet μ M mr M_bound τ) :=
  Metric.isBounded_ball (x := (0 : EuclideanSpace ℝ (Fin N))) (r := M_bound) |>.subset
    fun _ hα ↦ by simpa [Metric.mem_ball, dist_zero_right] using hα.1

/-- `samplingSet` is monotone in `M_bound` and antitone in `τ`. -/
theorem samplingSet_mono {N : ℕ} (μ : Measure V) (M : Set V)
    (mr : V → EuclideanSpace ℝ (Fin N)) {M₁ M₂ τ₁ τ₂ : ℝ} (hM : M₁ ≤ M₂) (hτ : τ₂ ≤ τ₁) :
    samplingSet μ M mr M₁ τ₁ ⊆ samplingSet μ M mr M₂ τ₂ := fun _ hα ↦
  ⟨lt_of_lt_of_le hα.1 hM, lt_of_le_of_lt hτ hα.2⟩

/-- Every eigenvalue of the dual Hessian at `αʳ ∈ samplingSet μ M mr M_bound τ` exceeds `τ`. -/
theorem eigenvaluesInc_gt_of_mem_samplingSet {N : ℕ} {μ : Measure V} {M : Set V}
    {mr : V → EuclideanSpace ℝ (Fin N)} {M_bound τ : ℝ} {αr : EuclideanSpace ℝ (Fin N)}
    (hα : αr ∈ samplingSet μ M mr M_bound τ) (i : Fin (Fintype.card (Fin (N + 1)))) :
    τ < (dualHessian_isHermitian μ M (fun v ↦ joinMoment 1 (mr v))
      (normalizedMultiplier μ M mr αr)).eigenvaluesInc i :=
  lt_of_lt_of_le hα.2 ((dualHessian_isHermitian μ M (fun v ↦ joinMoment 1 (mr v))
    (normalizedMultiplier μ M mr αr)).eigenvaluesInc_mono (Fin.zero_le _))

/-- Every Rayleigh quotient of the dual Hessian at `αʳ ∈ samplingSet μ M mr M_bound τ`
strictly exceeds `τ`. -/
theorem rayleighQuotient_gt_of_mem_samplingSet {N : ℕ} {μ : Measure V} {M : Set V}
    {mr : V → EuclideanSpace ℝ (Fin N)} {M_bound τ : ℝ} {αr : EuclideanSpace ℝ (Fin N)}
    (hα : αr ∈ samplingSet μ M mr M_bound τ) {x : Fin (N + 1) → ℝ} (hx : x ≠ 0) :
    τ < Matrix.rayleighQuotient (dualHessian μ M (fun v ↦ joinMoment 1 (mr v))
      (normalizedMultiplier μ M mr αr)) x :=
  lt_of_lt_of_le hα.2 ((dualHessian_isHermitian μ M (fun v ↦ joinMoment 1 (mr v))
    (normalizedMultiplier μ M mr αr)).eigenvaluesInc_zero_le_rayleighQuotient hx)

end DualHessianAndSampling

section DualHessianPosDef

variable {V : Type*} [TopologicalSpace V] [MeasurableSpace V] [OpensMeasurableSpace V]

/-- On a compact measurable set `M` of finite measure with continuous `m`, every entry integrand
of `dualHessian` is integrable on `M`. -/
theorem integrableOn_dualHessian_entry {d : ℕ} {μ : Measure V} {M : Set V}
    {m : V → EuclideanSpace ℝ (Fin d)} (hM : IsCompact M) (hM_meas : MeasurableSet M)
    [IsFiniteMeasure (μ.restrict M)] (hm : ContinuousOn m M)
    (α : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    IntegrableOn (fun v ↦ m v i * m v j * Real.exp ⟪α, m v⟫_ℝ) M μ := by
  have hfin : μ M ≠ ⊤ := by
    rw [← Measure.restrict_apply_univ]
    exact measure_ne_top (μ.restrict M) univ
  have hi : ContinuousOn (fun v ↦ m v i) M :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hm
  have hj : ContinuousOn (fun v ↦ m v j) M :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_continuousOn hm
  have hexp : ContinuousOn (fun v ↦ Real.exp ⟪α, m v⟫_ℝ) M :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.inner hm)
  exact ((hi.mul hj).mul hexp).integrableOn_of_subset_isCompact hM hM_meas Subset.rfl hfin

/-- If `M` is compact and measurable of finite measure, `m` is continuous on `M`, `μ` charges
every nonempty relatively open subset of `M`, and `m '' M` spans `ℝ^d`, then `dualHessian μ M m α`
is strictly positive definite. -/
theorem dualHessian_posDef {d : ℕ} {μ : Measure V} {M : Set V}
    {m : V → EuclideanSpace ℝ (Fin d)} (hM : IsCompact M) (hM_meas : MeasurableSet M)
    [IsFiniteMeasure (μ.restrict M)] (hm : ContinuousOn m M)
    (hpos : ∀ U, IsOpen U → (U ∩ M).Nonempty → 0 < μ (U ∩ M))
    (hspan : Submodule.span ℝ (m '' M) = ⊤) (α : EuclideanSpace ℝ (Fin d)) :
    (dualHessian μ M m α).PosDef := by
  have hfin : μ M ≠ ⊤ := by
    rw [← Measure.restrict_apply_univ]
    exact measure_ne_top (μ.restrict M) univ
  have hInt := integrableOn_dualHessian_entry (μ := μ) hM hM_meas hm α
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨dualHessian_isHermitian μ M m α, fun x hx ↦ ?_⟩
  rw [dotProduct_dualHessian_mulVec hInt x]
  let xe : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
  have hxe : xe ≠ 0 := fun h ↦ hx (by simpa only [xe, WithLp.toLp_eq_zero] using h)
  have hex : ∃ v₀ ∈ M, ⟪xe, m v₀⟫_ℝ ≠ 0 := by
    by_contra h
    push Not at h
    have hker : m '' M ⊆ LinearMap.ker (innerₗ (EuclideanSpace ℝ (Fin d)) xe) := by
      rintro _ ⟨v, hv, rfl⟩
      exact h v hv
    have htop : Submodule.span ℝ (m '' M) ≤ LinearMap.ker (innerₗ (EuclideanSpace ℝ (Fin d)) xe) :=
      Submodule.span_le.2 hker
    rw [hspan] at htop
    have hzero : ⟪xe, xe⟫_ℝ = 0 := htop (Submodule.mem_top : xe ∈ (⊤ : Submodule ℝ _))
    exact hxe (inner_self_eq_zero.1 hzero)
  obtain ⟨v₀, hv₀M, hv₀_ne⟩ := hex
  let φ : V → ℝ := fun v ↦ ⟪xe, m v⟫_ℝ ^ 2 * Real.exp ⟪α, m v⟫_ℝ
  have hφ_cont : ContinuousOn φ M :=
    ((continuousOn_const.inner hm).pow 2).mul
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.inner hm))
  have hφ_int : IntegrableOn φ M μ :=
    hφ_cont.integrableOn_of_subset_isCompact hM hM_meas Subset.rfl hfin
  have hφ_pos : 0 < φ v₀ := mul_pos (sq_pos_of_ne_zero hv₀_ne) (Real.exp_pos _)
  obtain ⟨U, hU_open, hv₀U, hU_sub⟩ :=
    mem_nhdsWithin.1 ((hφ_cont v₀ hv₀M).preimage_mem_nhdsWithin (isOpen_Ioi.mem_nhds hφ_pos))
  have hsupp_pos : 0 < (μ.restrict M) (Function.support φ) := by
    calc (0 : ENNReal) < μ (U ∩ M) := hpos U hU_open ⟨v₀, hv₀U, hv₀M⟩
      _ = (μ.restrict M) (U ∩ M) := by
          rw [Measure.restrict_apply (hU_open.measurableSet.inter hM_meas), inter_assoc, inter_self]
      _ ≤ (μ.restrict M) (Function.support φ) := measure_mono fun v hv ↦ ne_of_gt (hU_sub hv)
  exact (integral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun v ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) hφ_int).2 hsupp_pos

end DualHessianPosDef

section KershawInequalities

/-- The `k`-th monomial moment `∫ v in [-1, 1], v ^ k * g v ∂μ` of a 1D density `g` on `[-1, 1]`. -/
def moment1D (μ : Measure ℝ) (g : ℝ → ℝ) (k : ℕ) : ℝ :=
  ∫ v in Icc (-1 : ℝ) 1, v ^ k * g v ∂μ

/-- Definitional formula for `moment1D`. -/
theorem moment1D_def (μ : Measure ℝ) (g : ℝ → ℝ) (k : ℕ) :
    moment1D μ g k = ∫ v in Icc (-1 : ℝ) 1, v ^ k * g v ∂μ := rfl

/-- The zeroth 1D monomial moment equals `∫ v in [-1, 1], g v ∂μ`. -/
theorem moment1D_zero (μ : Measure ℝ) (g : ℝ → ℝ) :
    moment1D μ g 0 = ∫ v in Icc (-1 : ℝ) 1, g v ∂μ := by
  simp [moment1D_def]

/-- Every monomial `v ↦ v ^ k * g v` is integrable on `[-1, 1]` whenever `g` is. -/
private lemma integrableOn_pow_mul {μ : Measure ℝ} {g : ℝ → ℝ}
    (hg_int : IntegrableOn g (Icc (-1 : ℝ) 1) μ) (k : ℕ) :
    IntegrableOn (fun v ↦ v ^ k * g v) (Icc (-1 : ℝ) 1) μ := by
  refine hg_int.bdd_mul (c := 1) (continuous_pow k).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_one₀ (abs_nonneg v) (abs_le.2 hv)

/-- Positivity of degree-`≤ 4` polynomial integrals against a normalized nonnegative density on
`[-1, 1]`. -/
private lemma kershaw_poly_nonneg {μ : Measure ℝ} {g : ℝ → ℝ}
    (hg_nonneg : ∀ v ∈ Icc (-1 : ℝ) 1, 0 ≤ g v)
    (hg_int : IntegrableOn g (Icc (-1 : ℝ) 1) μ)
    (hg_norm : ∫ v in Icc (-1 : ℝ) 1, g v ∂μ = 1)
    (c₀ c₁ c₂ c₃ c₄ : ℝ)
    (hpoly : ∀ v ∈ Icc (-1 : ℝ) 1,
      0 ≤ c₀ + c₁ * v + c₂ * v ^ 2 + c₃ * v ^ 3 + c₄ * v ^ 4) :
    0 ≤ c₀ + c₁ * moment1D μ g 1 + c₂ * moment1D μ g 2 +
      c₃ * moment1D μ g 3 + c₄ * moment1D μ g 4 := by
  have h0 : IntegrableOn (fun v ↦ c₀ * g v) (Icc (-1 : ℝ) 1) μ := hg_int.const_mul c₀
  have h1 : IntegrableOn (fun v ↦ c₁ * (v ^ 1 * g v)) (Icc (-1 : ℝ) 1) μ :=
    (integrableOn_pow_mul hg_int 1).const_mul c₁
  have h2 : IntegrableOn (fun v ↦ c₂ * (v ^ 2 * g v)) (Icc (-1 : ℝ) 1) μ :=
    (integrableOn_pow_mul hg_int 2).const_mul c₂
  have h3 : IntegrableOn (fun v ↦ c₃ * (v ^ 3 * g v)) (Icc (-1 : ℝ) 1) μ :=
    (integrableOn_pow_mul hg_int 3).const_mul c₃
  have h4 : IntegrableOn (fun v ↦ c₄ * (v ^ 4 * g v)) (Icc (-1 : ℝ) 1) μ :=
    (integrableOn_pow_mul hg_int 4).const_mul c₄
  have h01 : IntegrableOn (fun v ↦ c₀ * g v + c₁ * (v ^ 1 * g v)) (Icc (-1 : ℝ) 1) μ := h0.add h1
  have h02 : IntegrableOn
      (fun v ↦ c₀ * g v + c₁ * (v ^ 1 * g v) + c₂ * (v ^ 2 * g v)) (Icc (-1 : ℝ) 1) μ := h01.add h2
  have h03 : IntegrableOn
      (fun v ↦ c₀ * g v + c₁ * (v ^ 1 * g v) + c₂ * (v ^ 2 * g v) + c₃ * (v ^ 3 * g v))
      (Icc (-1 : ℝ) 1) μ := h02.add h3
  have hnonneg : 0 ≤ ∫ v in Icc (-1 : ℝ) 1,
      (c₀ * g v + c₁ * (v ^ 1 * g v) + c₂ * (v ^ 2 * g v) + c₃ * (v ^ 3 * g v) +
        c₄ * (v ^ 4 * g v)) ∂μ := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
    have hfac : c₀ * g v + c₁ * (v ^ 1 * g v) + c₂ * (v ^ 2 * g v) + c₃ * (v ^ 3 * g v) +
        c₄ * (v ^ 4 * g v) = (c₀ + c₁ * v + c₂ * v ^ 2 + c₃ * v ^ 3 + c₄ * v ^ 4) * g v := by
      ring
    rw [hfac]
    exact mul_nonneg (hpoly v hv) (hg_nonneg v hv)
  have heq : (∫ v in Icc (-1 : ℝ) 1,
      (c₀ * g v + c₁ * (v ^ 1 * g v) + c₂ * (v ^ 2 * g v) + c₃ * (v ^ 3 * g v) +
        c₄ * (v ^ 4 * g v)) ∂μ) =
      c₀ + c₁ * moment1D μ g 1 + c₂ * moment1D μ g 2 +
        c₃ * moment1D μ g 3 + c₄ * moment1D μ g 4 := by
    rw [integral_add h03 h4, integral_add h02 h3, integral_add h01 h2, integral_add h0 h1,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul, hg_norm, mul_one]
    rfl
  linarith

/-- First-order 1D Kershaw realizability inequality: `-1 ≤ u₁ ≤ 1`. -/
theorem kershaw_order1 {μ : Measure ℝ} {g : ℝ → ℝ}
    (hg_nonneg : ∀ v ∈ Icc (-1 : ℝ) 1, 0 ≤ g v)
    (hg_int : IntegrableOn g (Icc (-1 : ℝ) 1) μ)
    (hg_norm : ∫ v in Icc (-1 : ℝ) 1, g v ∂μ = 1) :
    -1 ≤ moment1D μ g 1 ∧ moment1D μ g 1 ≤ 1 := by
  have hlo := kershaw_poly_nonneg hg_nonneg hg_int hg_norm 1 1 0 0 0 fun v hv ↦ by
    linarith [hv.1]
  have hhi := kershaw_poly_nonneg hg_nonneg hg_int hg_norm 1 (-1) 0 0 0 fun v hv ↦ by
    linarith [hv.2]
  constructor <;> linarith

/-- Second-order 1D Kershaw realizability inequality: `u₁ ^ 2 ≤ u₂ ≤ 1`. -/
theorem kershaw_order2 {μ : Measure ℝ} {g : ℝ → ℝ}
    (hg_nonneg : ∀ v ∈ Icc (-1 : ℝ) 1, 0 ≤ g v)
    (hg_int : IntegrableOn g (Icc (-1 : ℝ) 1) μ)
    (hg_norm : ∫ v in Icc (-1 : ℝ) 1, g v ∂μ = 1) :
    moment1D μ g 1 ^ 2 ≤ moment1D μ g 2 ∧ moment1D μ g 2 ≤ 1 := by
  set u₁ := moment1D μ g 1
  have hlo := kershaw_poly_nonneg hg_nonneg hg_int hg_norm (u₁ ^ 2) (-2 * u₁) 1 0 0 fun v _ ↦ by
    nlinarith [sq_nonneg (v - u₁)]
  have hhi := kershaw_poly_nonneg hg_nonneg hg_int hg_norm 1 0 (-1) 0 0 fun v hv ↦ by
    nlinarith [hv.1, hv.2]
  constructor <;> linarith

/-- Third-order 1D Kershaw lower bound: for `-1 < u₁`,
`-u₂ + (u₁ + u₂) ^ 2 / (1 + u₁) ≤ u₃`. -/
theorem kershaw_order3_lower {μ : Measure ℝ} {g : ℝ → ℝ}
    (hg_nonneg : ∀ v ∈ Icc (-1 : ℝ) 1, 0 ≤ g v)
    (hg_int : IntegrableOn g (Icc (-1 : ℝ) 1) μ)
    (hg_norm : ∫ v in Icc (-1 : ℝ) 1, g v ∂μ = 1)
    (hu₁ : -1 < moment1D μ g 1) :
    -moment1D μ g 2 + (moment1D μ g 1 + moment1D μ g 2) ^ 2 / (1 + moment1D μ g 1) ≤
      moment1D μ g 3 := by
  set u₁ := moment1D μ g 1
  set u₂ := moment1D μ g 2
  set u₃ := moment1D μ g 3
  set a := 1 + u₁
  set b := u₁ + u₂
  have ha : 0 < a := by linarith
  have h := kershaw_poly_nonneg hg_nonneg hg_int hg_norm
    (b ^ 2) (b ^ 2 - 2 * a * b) (a ^ 2 - 2 * a * b) (a ^ 2) 0 fun v hv ↦ by
      have hfac : b ^ 2 + (b ^ 2 - 2 * a * b) * v + (a ^ 2 - 2 * a * b) * v ^ 2 +
          a ^ 2 * v ^ 3 + 0 * v ^ 4 = (1 + v) * (a * v - b) ^ 2 := by ring
      rw [hfac]
      exact mul_nonneg (by linarith [hv.1]) (sq_nonneg _)
  have hprod : 0 ≤ a * (a * (u₃ + u₂) - b ^ 2) := by
    have heq : b ^ 2 + (b ^ 2 - 2 * a * b) * u₁ + (a ^ 2 - 2 * a * b) * u₂ +
        a ^ 2 * u₃ + 0 * moment1D μ g 4 = a * (a * (u₃ + u₂) - b ^ 2) := by
      simp only [a, b]; ring
    linarith
  have hmul : b ^ 2 ≤ (u₃ + u₂) * a := by nlinarith
  have hdiv : b ^ 2 / a ≤ u₃ + u₂ := (div_le_iff₀ ha).2 hmul
  linarith

/-- Third-order 1D Kershaw upper bound: for `u₁ < 1`,
`u₃ ≤ u₂ - (u₁ - u₂) ^ 2 / (1 - u₁)`. -/
theorem kershaw_order3_upper {μ : Measure ℝ} {g : ℝ → ℝ}
    (hg_nonneg : ∀ v ∈ Icc (-1 : ℝ) 1, 0 ≤ g v)
    (hg_int : IntegrableOn g (Icc (-1 : ℝ) 1) μ)
    (hg_norm : ∫ v in Icc (-1 : ℝ) 1, g v ∂μ = 1)
    (hu₁ : moment1D μ g 1 < 1) :
    moment1D μ g 3 ≤
      moment1D μ g 2 - (moment1D μ g 1 - moment1D μ g 2) ^ 2 / (1 - moment1D μ g 1) := by
  set u₁ := moment1D μ g 1
  set u₂ := moment1D μ g 2
  set u₃ := moment1D μ g 3
  set a := 1 - u₁
  set b := u₁ - u₂
  have ha : 0 < a := by linarith
  have h := kershaw_poly_nonneg hg_nonneg hg_int hg_norm
    (b ^ 2) (-(b ^ 2) - 2 * a * b) (a ^ 2 + 2 * a * b) (-(a ^ 2)) 0 fun v hv ↦ by
      have hfac : b ^ 2 + (-(b ^ 2) - 2 * a * b) * v + (a ^ 2 + 2 * a * b) * v ^ 2 +
          -(a ^ 2) * v ^ 3 + 0 * v ^ 4 = (1 - v) * (a * v - b) ^ 2 := by ring
      rw [hfac]
      exact mul_nonneg (by linarith [hv.2]) (sq_nonneg _)
  have hprod : 0 ≤ a * (a * (u₂ - u₃) - b ^ 2) := by
    have heq : b ^ 2 + (-(b ^ 2) - 2 * a * b) * u₁ + (a ^ 2 + 2 * a * b) * u₂ +
        -(a ^ 2) * u₃ + 0 * moment1D μ g 4 = a * (a * (u₂ - u₃) - b ^ 2) := by
      simp only [a, b]; ring
    linarith
  have hmul : b ^ 2 ≤ (u₂ - u₃) * a := by nlinarith
  have hdiv : b ^ 2 / a ≤ u₂ - u₃ := (div_le_iff₀ ha).2 hmul
  linarith

/-- Fourth-order 1D Kershaw lower bound: for `u₁ ^ 2 < u₂`,
`(u₂ ^ 3 + u₃ ^ 2 - 2 * u₁ * u₂ * u₃) / (u₂ - u₁ ^ 2) ≤ u₄`. -/
theorem kershaw_order4_lower {μ : Measure ℝ} {g : ℝ → ℝ}
    (hg_nonneg : ∀ v ∈ Icc (-1 : ℝ) 1, 0 ≤ g v)
    (hg_int : IntegrableOn g (Icc (-1 : ℝ) 1) μ)
    (hg_norm : ∫ v in Icc (-1 : ℝ) 1, g v ∂μ = 1)
    (hu₂ : moment1D μ g 1 ^ 2 < moment1D μ g 2) :
    (moment1D μ g 2 ^ 3 + moment1D μ g 3 ^ 2 -
        2 * moment1D μ g 1 * moment1D μ g 2 * moment1D μ g 3) /
        (moment1D μ g 2 - moment1D μ g 1 ^ 2) ≤ moment1D μ g 4 := by
  set u₁ := moment1D μ g 1
  set u₂ := moment1D μ g 2
  set u₃ := moment1D μ g 3
  set u₄ := moment1D μ g 4
  set D := u₂ - u₁ ^ 2
  set A := u₁ * u₂ - u₃
  set B := u₁ * u₃ - u₂ ^ 2
  have hD : 0 < D := sub_pos.2 hu₂
  have h := kershaw_poly_nonneg hg_nonneg hg_int hg_norm
    (B ^ 2) (2 * A * B) (A ^ 2 + 2 * D * B) (2 * D * A) (D ^ 2) fun v _ ↦ by
      have hfac : B ^ 2 + 2 * A * B * v + (A ^ 2 + 2 * D * B) * v ^ 2 + 2 * D * A * v ^ 3 +
          D ^ 2 * v ^ 4 = (D * v ^ 2 + A * v + B) ^ 2 := by ring
      rw [hfac]
      exact sq_nonneg _
  have hprod : 0 ≤ D * (D * u₄ - (u₂ ^ 3 + u₃ ^ 2 - 2 * u₁ * u₂ * u₃)) := by
    have heq : B ^ 2 + 2 * A * B * u₁ + (A ^ 2 + 2 * D * B) * u₂ + 2 * D * A * u₃ +
        D ^ 2 * u₄ = D * (D * u₄ - (u₂ ^ 3 + u₃ ^ 2 - 2 * u₁ * u₂ * u₃)) := by
      simp only [D, A, B]; ring
    linarith
  exact (div_le_iff₀ hD).2 (by nlinarith)

/-- Fourth-order 1D Kershaw upper bound: for `u₂ < 1`,
`u₄ ≤ u₂ - (u₁ - u₃) ^ 2 / (1 - u₂)`. -/
theorem kershaw_order4_upper {μ : Measure ℝ} {g : ℝ → ℝ}
    (hg_nonneg : ∀ v ∈ Icc (-1 : ℝ) 1, 0 ≤ g v)
    (hg_int : IntegrableOn g (Icc (-1 : ℝ) 1) μ)
    (hg_norm : ∫ v in Icc (-1 : ℝ) 1, g v ∂μ = 1)
    (hu₂ : moment1D μ g 2 < 1) :
    moment1D μ g 4 ≤
      moment1D μ g 2 - (moment1D μ g 1 - moment1D μ g 3) ^ 2 / (1 - moment1D μ g 2) := by
  set u₁ := moment1D μ g 1
  set u₂ := moment1D μ g 2
  set u₃ := moment1D μ g 3
  set u₄ := moment1D μ g 4
  set A := 1 - u₂
  set B := u₁ - u₃
  have hA : 0 < A := by linarith
  have h := kershaw_poly_nonneg hg_nonneg hg_int hg_norm
    (B ^ 2) (-2 * A * B) (A ^ 2 - B ^ 2) (2 * A * B) (-(A ^ 2)) fun v hv ↦ by
      have hfac : B ^ 2 + -2 * A * B * v + (A ^ 2 - B ^ 2) * v ^ 2 + 2 * A * B * v ^ 3 +
          -(A ^ 2) * v ^ 4 = (1 - v ^ 2) * (A * v - B) ^ 2 := by ring
      rw [hfac]
      exact mul_nonneg (by nlinarith [hv.1, hv.2]) (sq_nonneg _)
  have hprod : 0 ≤ A * (A * (u₂ - u₄) - B ^ 2) := by
    have heq : B ^ 2 + -2 * A * B * u₁ + (A ^ 2 - B ^ 2) * u₂ + 2 * A * B * u₃ +
        -(A ^ 2) * u₄ = A * (A * (u₂ - u₄) - B ^ 2) := by
      simp only [A, B]; ring
    linarith
  have hdiv : B ^ 2 / A ≤ u₂ - u₄ := (div_le_iff₀ hA).2 (by nlinarith)
  linarith

end KershawInequalities

end Papers.arxiv_2201_10364

end

end
