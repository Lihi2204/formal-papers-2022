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

public import PaperLib.Analysis.Convex.LegendreDuality
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Minimal Entropy Closure, Realizable Moment Sets, and Legendre Duality

This module formalizes the kinetic entropy closure foundations of Schotthöfer, Xiao, Frank, and
Hauck (arXiv:2201.10364), covering the Maxwell–Boltzmann kinetic entropy and its Legendre dual,
the realizable moment cones and normalized/reduced realizable sets, and primal–dual strong
duality, uniqueness, and Legendre gradient inversion of the minimal entropy reconstruction via
`TauCeti.laplacePotential`. All results are proved under standard Lean axioms.

## Main declarations

* **Maxwell–Boltzmann entropy**: `maxwellBoltzmannEntropy`, `hasDerivAt_maxwellBoltzmannEntropy`,
  `strictConvexOn_maxwellBoltzmannEntropy`, `maxwellBoltzmannEntropy_eq_fenchelConjugate_exp`,
  `fenchel_young_maxwellBoltzmann`, `fenchel_young_maxwellBoltzmann_eq_iff`.
* **Realizable moment sets**: `momentVec`, `splitMoment`, `joinMoment`, `realizableSet`,
  `normalizedRealizableSet`, `reducedRealizableSet`, `realizableSet_smul_mem`,
  `convex_realizableSet`, `convex_normalizedRealizableSet`, `convex_reducedRealizableSet`,
  `isBounded_normalizedRealizableSet`, `isBounded_reducedRealizableSet`.
* **Minimal entropy closure and Legendre duality**: `entropyReconstruction`,
  `entropyReconstruction_pos`, `kineticEntropy`, `dualObjective`, `minimalEntropy`,
  `dualObjective_le_kineticEntropy`, `kineticEntropy_entropyReconstruction_eq_dualObjective`,
  `isMinOn_kineticEntropy_entropyReconstruction`, `dualObjective_le_self_of_momentVec_eq`,
  `ae_eq_entropyReconstruction_of_kineticEntropy_eq`, `gradient_laplacePotential_eq_momentVec`,
  `fenchelConjugate_laplacePotential_eq_dualObjective`, `hasGradientAt_minimalEntropy`,
  `gradient_minimalEntropy_eq_multiplier`, `strictConvexOn_minimalEntropy`.

## Source correspondence

Read against `main.tex` (arXiv:2201.10364):
* , , ,
  , ,
  , : moment vectors, realizable set, primal
  and dual minimal entropy problems, strong duality, uniqueness, and Legendre gradient inversion.
* , : Maxwell–Boltzmann entropy, normalized
  and reduced realizable sets, convexity, and boundedness.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2201_10364

/-! ### Maxwell–Boltzmann Kinetic Entropy -/

section MaxwellBoltzmann

/-- The Maxwell–Boltzmann kinetic entropy density `z ↦ z * log z - z`. -/
def maxwellBoltzmannEntropy (z : ℝ) : ℝ := z * Real.log z - z

/-- Definitional formula for `maxwellBoltzmannEntropy`. -/
theorem maxwellBoltzmannEntropy_def (z : ℝ) :
    maxwellBoltzmannEntropy z = z * Real.log z - z := rfl

/-- Evaluation of `maxwellBoltzmannEntropy` at `1`. -/
@[simp]
theorem maxwellBoltzmannEntropy_one : maxwellBoltzmannEntropy 1 = -1 := by
  simp [maxwellBoltzmannEntropy_def]

/-- Evaluation of `maxwellBoltzmannEntropy` at `Real.exp y`. -/
@[simp]
theorem maxwellBoltzmannEntropy_exp (y : ℝ) :
    maxwellBoltzmannEntropy (Real.exp y) = Real.exp y * y - Real.exp y := by
  simp [maxwellBoltzmannEntropy_def]

/-- On `(0, ∞)`, `maxwellBoltzmannEntropy` has derivative `Real.log z` at `z`. -/
theorem hasDerivAt_maxwellBoltzmannEntropy {z : ℝ} (hz : 0 < z) :
    HasDerivAt maxwellBoltzmannEntropy (Real.log z) z := by
  have h : HasDerivAt (fun x : ℝ ↦ x * Real.log x - x) (1 * Real.log z + z * z⁻¹ - 1) z :=
    ((hasDerivAt_id z).mul (Real.hasDerivAt_log hz.ne')).sub (hasDerivAt_id z)
  have hval : 1 * Real.log z + z * z⁻¹ - 1 = Real.log z := by
    rw [one_mul, mul_inv_cancel₀ hz.ne', add_sub_cancel_right]
  rw [hval] at h
  exact h

/-- `maxwellBoltzmannEntropy` is strictly convex on `(0, ∞)`. -/
theorem strictConvexOn_maxwellBoltzmannEntropy :
    StrictConvexOn ℝ (Ioi (0 : ℝ)) maxwellBoltzmannEntropy := by
  have hmul : StrictConvexOn ℝ (Ioi (0 : ℝ)) (fun z : ℝ ↦ z * Real.log z) :=
    Real.strictConvexOn_mul_log.subset Ioi_subset_Ici_self (convex_Ioi 0)
  have hneg : ConvexOn ℝ (Ioi (0 : ℝ)) (fun z : ℝ ↦ -z) :=
    ⟨convex_Ioi 0, fun x _ y _ a b _ _ _ ↦ by simp only [smul_eq_mul]; linarith⟩
  have hadd := hmul.add_convexOn hneg
  have hfun : (fun z : ℝ ↦ z * Real.log z) + (fun z : ℝ ↦ -z) = maxwellBoltzmannEntropy := by
    ext z
    simp [maxwellBoltzmannEntropy_def, sub_eq_add_neg]
  rwa [hfun] at hadd

/-- For `z > 0`, `maxwellBoltzmannEntropy z` equals the real representative of the
Legendre–Fenchel conjugate of `Real.exp` at `z`. -/
theorem maxwellBoltzmannEntropy_eq_fenchelConjugate_exp {z : ℝ} (hz : 0 < z) :
    maxwellBoltzmannEntropy z =
      (TauCeti.fenchelConjugate (innerₗ ℝ) (fun y : ℝ ↦ (Real.exp y : EReal)) z).toReal :=
  (TauCeti.fenchelConjugate_exp_toReal_apply hz).symm

/-- Pointwise Fenchel–Young inequality for the Maxwell–Boltzmann entropy:
`y * z - exp y ≤ z * log z - z` for all `z > 0` and `y : ℝ`. -/
theorem fenchel_young_maxwellBoltzmann {z : ℝ} (hz : 0 < z) (y : ℝ) :
    y * z - Real.exp y ≤ maxwellBoltzmannEntropy z := by
  have hexp : Real.exp y = z * Real.exp (y - Real.log z) := by
    rw [Real.exp_sub, Real.exp_log hz, mul_div_cancel₀ _ hz.ne']
  have hle := Real.add_one_le_exp (y - Real.log z)
  rw [maxwellBoltzmannEntropy_def, hexp]
  nlinarith

/-- Exact equality condition in the Maxwell–Boltzmann Fenchel–Young inequality:
for `z > 0`, `y * z - exp y = z * log z - z` if and only if `z = exp y`. -/
theorem fenchel_young_maxwellBoltzmann_eq_iff {z : ℝ} (hz : 0 < z) (y : ℝ) :
    y * z - Real.exp y = maxwellBoltzmannEntropy z ↔ z = Real.exp y := by
  constructor
  · intro heq
    have hexp : Real.exp y = z * Real.exp (y - Real.log z) := by
      rw [Real.exp_sub, Real.exp_log hz, mul_div_cancel₀ _ hz.ne']
    rw [maxwellBoltzmannEntropy_def, hexp] at heq
    have hzero : y - Real.log z = 0 := by
      by_contra hne
      have hlt := Real.add_one_lt_exp hne
      nlinarith
    have hy : y = Real.log z := sub_eq_zero.mp hzero
    rw [hy, Real.exp_log hz]
  · rintro rfl
    rw [maxwellBoltzmannEntropy_exp]
    ring

end MaxwellBoltzmann

/-! ### Moment Vectors, Coordinate Splitting, and Realizable Moment Sets -/

section MomentSplitting

/-- Split a moment vector `u ∈ ℝ^(N+1)` into its zeroth component `u₀` and reduced vector `uʳ`. -/
def splitMoment {N : ℕ} (u : EuclideanSpace ℝ (Fin (N + 1))) :
    ℝ × EuclideanSpace ℝ (Fin N) :=
  (u 0, WithLp.toLp 2 fun i : Fin N ↦ u i.succ)

/-- Join a zeroth moment `u₀` and reduced moment vector `uʳ ∈ ℝ^N` into `ℝ^(N+1)`. -/
def joinMoment {N : ℕ} (u₀ : ℝ) (ur : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin (N + 1)) :=
  WithLp.toLp 2 (Fin.cons u₀ ur.ofLp)

/-- Definitional formula for `splitMoment`. -/
theorem splitMoment_def {N : ℕ} (u : EuclideanSpace ℝ (Fin (N + 1))) :
    splitMoment u = (u 0, WithLp.toLp 2 fun i : Fin N ↦ u i.succ) := rfl

/-- Definitional formula for `joinMoment`. -/
theorem joinMoment_def {N : ℕ} (u₀ : ℝ) (ur : EuclideanSpace ℝ (Fin N)) :
    joinMoment u₀ ur = WithLp.toLp 2 (Fin.cons u₀ ur.ofLp) := rfl

/-- The first component of `splitMoment u` is `u 0`. -/
@[simp]
theorem splitMoment_fst {N : ℕ} (u : EuclideanSpace ℝ (Fin (N + 1))) :
    (splitMoment u).1 = u 0 := rfl

/-- Coordinate `i` of `(splitMoment u).2` is `u i.succ`. -/
@[simp]
theorem splitMoment_snd_apply {N : ℕ} (u : EuclideanSpace ℝ (Fin (N + 1))) (i : Fin N) :
    (splitMoment u).2 i = u i.succ := rfl

/-- Coordinate `0` of `joinMoment u₀ ur` is `u₀`. -/
@[simp]
theorem joinMoment_zero {N : ℕ} (u₀ : ℝ) (ur : EuclideanSpace ℝ (Fin N)) :
    joinMoment u₀ ur 0 = u₀ := rfl

/-- Coordinate `i.succ` of `joinMoment u₀ ur` is `ur i`. -/
@[simp]
theorem joinMoment_succ {N : ℕ} (u₀ : ℝ) (ur : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    joinMoment u₀ ur i.succ = ur i := rfl

/-- Round-trip identity `splitMoment (joinMoment u₀ ur) = (u₀, ur)`. -/
@[simp]
theorem splitMoment_joinMoment {N : ℕ} (u₀ : ℝ) (ur : EuclideanSpace ℝ (Fin N)) :
    splitMoment (joinMoment u₀ ur) = (u₀, ur) := by
  apply Prod.ext
  · rfl
  · ext i
    rfl

/-- Round-trip identity `joinMoment (splitMoment u).1 (splitMoment u).2 = u`. -/
theorem joinMoment_splitMoment {N : ℕ} (u : EuclideanSpace ℝ (Fin (N + 1))) :
    joinMoment (splitMoment u).1 (splitMoment u).2 = u := by
  ext i
  refine Fin.cases rfl (fun _ ↦ rfl) i

/-- Additivity of `joinMoment`. -/
theorem joinMoment_add {N : ℕ} (a₀ b₀ : ℝ) (ar br : EuclideanSpace ℝ (Fin N)) :
    joinMoment (a₀ + b₀) (ar + br) = joinMoment a₀ ar + joinMoment b₀ br := by
  ext i
  refine Fin.cases rfl (fun _ ↦ rfl) i

/-- Scalar multiplication commutes with `joinMoment`. -/
theorem joinMoment_smul {N : ℕ} (c a₀ : ℝ) (ar : EuclideanSpace ℝ (Fin N)) :
    joinMoment (c * a₀) (c • ar) = c • joinMoment a₀ ar := by
  ext i
  refine Fin.cases rfl (fun _ ↦ rfl) i

/-- Additivity of `splitMoment`. -/
theorem splitMoment_add {N : ℕ} (u v : EuclideanSpace ℝ (Fin (N + 1))) :
    splitMoment (u + v) = splitMoment u + splitMoment v := by
  apply Prod.ext
  · rfl
  · ext i
    rfl

/-- Scalar multiplication commutes with `splitMoment`. -/
theorem splitMoment_smul {N : ℕ} (c : ℝ) (u : EuclideanSpace ℝ (Fin (N + 1))) :
    splitMoment (c • u) = c • splitMoment u := by
  apply Prod.ext
  · rfl
  · ext i
    rfl

/-- Orthogonal decomposition of the Euclidean inner product under `joinMoment`. -/
theorem inner_joinMoment {N : ℕ} (a₀ b₀ : ℝ) (ar br : EuclideanSpace ℝ (Fin N)) :
    ⟪joinMoment a₀ ar, joinMoment b₀ br⟫_ℝ = a₀ * b₀ + ⟪ar, br⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_succ,
    joinMoment_zero, joinMoment_succ, mul_comm]

/-- The Euclidean norm of the reduced part `(splitMoment u).2` is bounded by `‖u‖`. -/
theorem norm_snd_splitMoment_le {N : ℕ} (u : EuclideanSpace ℝ (Fin (N + 1))) :
    ‖(splitMoment u).2‖ ≤ ‖u‖ := by
  have hsq : ‖(splitMoment u).2‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
    simp only [splitMoment_snd_apply]
    linarith [sq_nonneg ‖u 0‖]
  exact le_of_sq_le_sq hsq (norm_nonneg u)

end MomentSplitting

section RealizableSets

variable {V : Type*} [MeasurableSpace V]

/-- The moment vector `∫ v in M, g v • m v ∂μ` of a kinetic density `g` with respect to the
moment basis `m` on velocity domain `M`. -/
def momentVec {d : ℕ} (μ : Measure V) (M : Set V)
    (m : V → EuclideanSpace ℝ (Fin d)) (g : V → ℝ) : EuclideanSpace ℝ (Fin d) :=
  ∫ v in M, g v • m v ∂μ

/-- Definitional formula for `momentVec`. -/
theorem momentVec_def {d : ℕ} (μ : Measure V) (M : Set V)
    (m : V → EuclideanSpace ℝ (Fin d)) (g : V → ℝ) :
    momentVec μ M m g = ∫ v in M, g v • m v ∂μ := rfl

/-- Coordinatewise evaluation of `momentVec` for an integrable moment integrand. -/
theorem momentVec_apply {d : ℕ} {μ : Measure V} {M : Set V}
    {m : V → EuclideanSpace ℝ (Fin d)} {g : V → ℝ}
    (hInt : IntegrableOn (fun v ↦ g v • m v) M μ) (i : Fin d) :
    momentVec μ M m g i = ∫ v in M, g v * m v i ∂μ := by
  have hcomm :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm (μ := μ.restrict M) hInt
  simpa only [momentVec_def, PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul] using hcomm.symm

/-- Scaling a density by a real scalar scales its moment vector. -/
theorem momentVec_smul {d : ℕ} (μ : Measure V) (M : Set V)
    (m : V → EuclideanSpace ℝ (Fin d)) (c : ℝ) (g : V → ℝ) :
    momentVec μ M m (fun v ↦ c * g v) = c • momentVec μ M m g := by
  simp only [momentVec_def, mul_smul, integral_smul]

/-- Additivity of `momentVec` for integrable densities. -/
theorem momentVec_add {d : ℕ} {μ : Measure V} {M : Set V}
    {m : V → EuclideanSpace ℝ (Fin d)} {g₁ g₂ : V → ℝ}
    (h₁ : IntegrableOn (fun v ↦ g₁ v • m v) M μ)
    (h₂ : IntegrableOn (fun v ↦ g₂ v • m v) M μ) :
    momentVec μ M m (fun v ↦ g₁ v + g₂ v) = momentVec μ M m g₁ + momentVec μ M m g₂ := by
  simp only [momentVec_def, add_smul]
  exact integral_add h₁ h₂

/-- Inner product of a dual vector `α` with a moment vector `momentVec μ M m g`. -/
theorem inner_momentVec {d : ℕ} {μ : Measure V} {M : Set V}
    {m : V → EuclideanSpace ℝ (Fin d)} {g : V → ℝ}
    (hInt : IntegrableOn (fun v ↦ g v • m v) M μ) (α : EuclideanSpace ℝ (Fin d)) :
    ⟪α, momentVec μ M m g⟫_ℝ = ∫ v in M, g v * ⟪α, m v⟫_ℝ ∂μ := by
  have hcomm := (innerSL ℝ α).integral_comp_comm (μ := μ.restrict M) hInt
  simpa only [momentVec_def, innerSL_apply_apply, real_inner_smul_right] using hcomm.symm

/-- The set `R` of realizable moment vectors generated by strictly positive measurable kinetic
densities on `M` with integrable moment vector. -/
def realizableSet {d : ℕ} (μ : Measure V) (M : Set V)
    (m : V → EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {u | ∃ g : V → ℝ, Measurable g ∧ (∀ v ∈ M, 0 < g v) ∧
    IntegrableOn (fun v ↦ g v • m v) M μ ∧ momentVec μ M m g = u}

/-- Membership characterization of `realizableSet`. -/
theorem mem_realizableSet_iff {d : ℕ} {μ : Measure V} {M : Set V}
    {m : V → EuclideanSpace ℝ (Fin d)} {u : EuclideanSpace ℝ (Fin d)} :
    u ∈ realizableSet μ M m ↔ ∃ g : V → ℝ, Measurable g ∧ (∀ v ∈ M, 0 < g v) ∧
      IntegrableOn (fun v ↦ g v • m v) M μ ∧ momentVec μ M m g = u := Iff.rfl

/-- The normalized realizable moment set `Rⁿ = {u ∈ R | u 0 = 1}`. -/
def normalizedRealizableSet {N : ℕ} (μ : Measure V) (M : Set V)
    (m : V → EuclideanSpace ℝ (Fin (N + 1))) : Set (EuclideanSpace ℝ (Fin (N + 1))) :=
  {u ∈ realizableSet μ M m | u 0 = 1}

/-- Membership characterization of `normalizedRealizableSet`. -/
@[simp]
theorem mem_normalizedRealizableSet_iff {N : ℕ} {μ : Measure V} {M : Set V}
    {m : V → EuclideanSpace ℝ (Fin (N + 1))} {u : EuclideanSpace ℝ (Fin (N + 1))} :
    u ∈ normalizedRealizableSet μ M m ↔ u ∈ realizableSet μ M m ∧ u 0 = 1 := Iff.rfl

/-- The reduced normalized realizable set `Rʳ = {uʳ ∈ ℝ^N | joinMoment 1 uʳ ∈ Rⁿ}`. -/
def reducedRealizableSet {N : ℕ} (μ : Measure V) (M : Set V)
    (m : V → EuclideanSpace ℝ (Fin (N + 1))) : Set (EuclideanSpace ℝ (Fin N)) :=
  {ur | joinMoment 1 ur ∈ normalizedRealizableSet μ M m}

/-- Membership characterization of `reducedRealizableSet`. -/
@[simp]
theorem mem_reducedRealizableSet_iff {N : ℕ} {μ : Measure V} {M : Set V}
    {m : V → EuclideanSpace ℝ (Fin (N + 1))} {ur : EuclideanSpace ℝ (Fin N)} :
    ur ∈ reducedRealizableSet μ M m ↔ joinMoment 1 ur ∈ realizableSet μ M m := by
  simp [reducedRealizableSet]

/-- The realizable moment set is closed under multiplication by positive scalars. -/
theorem realizableSet_smul_mem {d : ℕ} {μ : Measure V} {M : Set V}
    {m : V → EuclideanSpace ℝ (Fin d)} {c : ℝ} (hc : 0 < c)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ realizableSet μ M m) :
    c • u ∈ realizableSet μ M m := by
  obtain ⟨g, hg_meas, hg_pos, hg_int, rfl⟩ := hu
  refine ⟨fun v ↦ c * g v, hg_meas.const_mul c, fun v hv ↦ mul_pos hc (hg_pos v hv), ?_,
    momentVec_smul μ M m c g⟩
  have h : Integrable (fun v ↦ c • (g v • m v)) (μ.restrict M) := hg_int.smul c
  simpa only [IntegrableOn, mul_smul] using h

/-- The realizable moment set `R` is convex. -/
theorem convex_realizableSet {d : ℕ} (μ : Measure V) (M : Set V)
    (m : V → EuclideanSpace ℝ (Fin d)) : Convex ℝ (realizableSet μ M m) := by
  rintro u₁ ⟨g₁, hm₁, hp₁, hi₁, rfl⟩ u₂ ⟨g₂, hm₂, hp₂, hi₂, rfl⟩ a b ha hb hab
  have h₁ : IntegrableOn (fun v ↦ (a * g₁ v) • m v) M μ := by
    have h : Integrable (fun v ↦ a • (g₁ v • m v)) (μ.restrict M) := hi₁.smul a
    simpa only [IntegrableOn, mul_smul] using h
  have h₂ : IntegrableOn (fun v ↦ (b * g₂ v) • m v) M μ := by
    have h : Integrable (fun v ↦ b • (g₂ v • m v)) (μ.restrict M) := hi₂.smul b
    simpa only [IntegrableOn, mul_smul] using h
  refine ⟨fun v ↦ a * g₁ v + b * g₂ v, (hm₁.const_mul a).add (hm₂.const_mul b),
    fun v hv ↦ ?_, ?_, ?_⟩
  · dsimp only
    rcases eq_or_lt_of_le ha with rfl | ha'
    · rw [zero_add] at hab
      rw [hab, zero_mul, zero_add, one_mul]
      exact hp₂ v hv
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hp₁ v hv)) (mul_nonneg hb (hp₂ v hv).le)
  · have hadd : Integrable (fun v ↦ (a * g₁ v) • m v + (b * g₂ v) • m v) (μ.restrict M) :=
      h₁.add h₂
    simpa only [IntegrableOn, add_smul] using hadd
  · rw [momentVec_add h₁ h₂, momentVec_smul, momentVec_smul]

/-- The normalized realizable set `Rⁿ` is convex. -/
theorem convex_normalizedRealizableSet {N : ℕ} (μ : Measure V) (M : Set V)
    (m : V → EuclideanSpace ℝ (Fin (N + 1))) : Convex ℝ (normalizedRealizableSet μ M m) := by
  intro u₁ hu₁ u₂ hu₂ a b ha hb hab
  refine ⟨convex_realizableSet μ M m hu₁.1 hu₂.1 ha hb hab, ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hu₁.2, hu₂.2, mul_one]
  exact hab

/-- The reduced normalized realizable set `Rʳ` is convex. -/
theorem convex_reducedRealizableSet {N : ℕ} (μ : Measure V) (M : Set V)
    (m : V → EuclideanSpace ℝ (Fin (N + 1))) : Convex ℝ (reducedRealizableSet μ M m) := by
  intro ur₁ hur₁ ur₂ hur₂ a b ha hb hab
  rw [mem_reducedRealizableSet_iff] at hur₁ hur₂ ⊢
  have hcomb : joinMoment 1 (a • ur₁ + b • ur₂) =
      a • joinMoment 1 ur₁ + b • joinMoment 1 ur₂ := by
    rw [← joinMoment_smul, ← joinMoment_smul, ← joinMoment_add, mul_one, mul_one, hab]
  rw [hcomb]
  exact convex_realizableSet μ M m hur₁ hur₂ ha hb hab

/-- Pointwise norm bound on elements of `normalizedRealizableSet`. -/
private lemma norm_le_of_mem_normalizedRealizableSet {N : ℕ} {μ : Measure V} {M : Set V}
    {m : V → EuclideanSpace ℝ (Fin (N + 1))} (hM : MeasurableSet M)
    (hm0 : ∀ v ∈ M, m v 0 = 1) {C : ℝ} (hm_bd : ∀ v ∈ M, ‖m v‖ ≤ C)
    {u : EuclideanSpace ℝ (Fin (N + 1))} (hu : u ∈ normalizedRealizableSet μ M m) :
    ‖u‖ ≤ C := by
  obtain ⟨⟨g, _, hg_pos, hg_int, rfl⟩, hu0⟩ := hu
  have hg_int0 : IntegrableOn (fun v ↦ g v * m v 0) M μ := by
    have h := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (N + 1))).integrable_comp hg_int
    simpa only [IntegrableOn, Function.comp_def, PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul]
      using h
  have hg_int' : IntegrableOn g M μ :=
    hg_int0.congr_fun (fun v hv ↦ by dsimp only; rw [hm0 v hv, mul_one]) hM
  have hg_one : ∫ v in M, g v ∂μ = 1 := by
    rw [← hu0, momentVec_apply hg_int 0]
    exact setIntegral_congr_fun hM fun v hv ↦ by rw [hm0 v hv, mul_one]
  have hle_ae : ∀ᵐ v ∂μ.restrict M, ‖g v • m v‖ ≤ C * g v := by
    filter_upwards [ae_restrict_mem hM] with v hv
    rw [norm_smul, Real.norm_of_nonneg (hg_pos v hv).le, mul_comm]
    exact mul_le_mul_of_nonneg_right (hm_bd v hv) (hg_pos v hv).le
  calc ‖momentVec μ M m g‖
      ≤ ∫ v in M, ‖g v • m v‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ v in M, C * g v ∂μ := integral_mono_ae hg_int.norm (hg_int'.const_mul C) hle_ae
    _ = C := by rw [integral_const_mul, hg_one, mul_one]

/-- When `m v 0 = 1` and `m` is bounded on measurable `M`, `normalizedRealizableSet` is bounded. -/
theorem isBounded_normalizedRealizableSet {N : ℕ} {μ : Measure V} {M : Set V}
    {m : V → EuclideanSpace ℝ (Fin (N + 1))} (hM : MeasurableSet M)
    (hm0 : ∀ v ∈ M, m v 0 = 1) (hbd : ∃ C, ∀ v ∈ M, ‖m v‖ ≤ C) :
    Bornology.IsBounded (normalizedRealizableSet μ M m) := by
  obtain ⟨C, hC⟩ := hbd
  refine Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin (N + 1))))
    (r := max C 0) |>.subset fun u hu ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  exact norm_le_of_mem_normalizedRealizableSet hM hm0
    (fun v hv ↦ (hC v hv).trans (le_max_left C 0)) hu

/-- When `m v 0 = 1` and `m` is bounded on measurable `M`, `reducedRealizableSet` is bounded. -/
theorem isBounded_reducedRealizableSet {N : ℕ} {μ : Measure V} {M : Set V}
    {m : V → EuclideanSpace ℝ (Fin (N + 1))} (hM : MeasurableSet M)
    (hm0 : ∀ v ∈ M, m v 0 = 1) (hbd : ∃ C, ∀ v ∈ M, ‖m v‖ ≤ C) :
    Bornology.IsBounded (reducedRealizableSet μ M m) := by
  obtain ⟨C, hC⟩ := hbd
  refine Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin N)))
    (r := max C 0) |>.subset fun ur hur ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  have hnorm := norm_le_of_mem_normalizedRealizableSet hM hm0
    (fun v hv ↦ (hC v hv).trans (le_max_left C 0)) hur
  have hle : ‖ur‖ ≤ ‖joinMoment 1 ur‖ := by
    simpa only [splitMoment_joinMoment] using norm_snd_splitMoment_le (joinMoment 1 ur)
  exact hle.trans hnorm

end RealizableSets

/-! ### Minimal Entropy Closure: Primal–Dual Optimality, Uniqueness, and Legendre Duality -/

section EntropyReconstruction

variable {V : Type*}

/-- The exponential entropy reconstruction `v ↦ exp ⟪α, m v⟫_ℝ` associated with multiplier `α`. -/
def entropyReconstruction {d : ℕ} (m : V → EuclideanSpace ℝ (Fin d))
    (α : EuclideanSpace ℝ (Fin d)) (v : V) : ℝ :=
  Real.exp ⟪α, m v⟫_ℝ

/-- Definitional formula for `entropyReconstruction`. -/
theorem entropyReconstruction_def {d : ℕ} (m : V → EuclideanSpace ℝ (Fin d))
    (α : EuclideanSpace ℝ (Fin d)) (v : V) :
    entropyReconstruction m α v = Real.exp ⟪α, m v⟫_ℝ := rfl

/-- Invariant range property: the Maxwell–Boltzmann entropy reconstruction is everywhere
strictly positive. -/
theorem entropyReconstruction_pos {d : ℕ} (m : V → EuclideanSpace ℝ (Fin d))
    (α : EuclideanSpace ℝ (Fin d)) (v : V) :
    0 < entropyReconstruction m α v := Real.exp_pos _

end EntropyReconstruction

section MinimalEntropyClosure

variable {V : Type*} [MeasurableSpace V]

/-- The total Maxwell–Boltzmann kinetic entropy functional `∫ v in M, η(g v) ∂μ`. -/
def kineticEntropy (μ : Measure V) (M : Set V) (g : V → ℝ) : ℝ :=
  ∫ v in M, maxwellBoltzmannEntropy (g v) ∂μ

/-- Definitional formula for `kineticEntropy`. -/
theorem kineticEntropy_def (μ : Measure V) (M : Set V) (g : V → ℝ) :
    kineticEntropy μ M g = ∫ v in M, maxwellBoltzmannEntropy (g v) ∂μ := rfl

/-- The dual objective `⟪α, u⟫_ℝ - ∫ v in M, exp ⟪α, m v⟫_ℝ ∂μ` of the minimal entropy problem. -/
def dualObjective {d : ℕ} (μ : Measure V) (M : Set V)
    (m : V → EuclideanSpace ℝ (Fin d)) (u α : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪α, u⟫_ℝ - TauCeti.laplacePotential μ M m α

/-- Definitional formula for `dualObjective`. -/
theorem dualObjective_def {d : ℕ} (μ : Measure V) (M : Set V)
    (m : V → EuclideanSpace ℝ (Fin d)) (u α : EuclideanSpace ℝ (Fin d)) :
    dualObjective μ M m u α = ⟪α, u⟫_ℝ - TauCeti.laplacePotential μ M m α := rfl

/-- The minimal entropy functional `h(u)` defined via the Legendre–Fenchel conjugate of the
Laplace potential `TauCeti.laplacePotential μ M m`. -/
def minimalEntropy {d : ℕ} (μ : Measure V) (M : Set V)
    (m : V → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
    (fun β ↦ (TauCeti.laplacePotential μ M m β : EReal)) u).toReal

/-- Definitional formula for `minimalEntropy`. -/
theorem minimalEntropy_def {d : ℕ} (μ : Measure V) (M : Set V)
    (m : V → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d)) :
    minimalEntropy μ M m u =
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
        (fun β ↦ (TauCeti.laplacePotential μ M m β : EReal)) u).toReal := rfl

/-- Weak duality between the dual objective and the primal kinetic entropy functional. -/
theorem dualObjective_le_kineticEntropy {d : ℕ} {μ : Measure V} {M : Set V}
    {m : V → EuclideanSpace ℝ (Fin d)} (hM : MeasurableSet M)
    {g : V → ℝ} (hg_pos : ∀ v ∈ M, 0 < g v)
    (hg_mom : IntegrableOn (fun v ↦ g v • m v) M μ)
    (hg_ent : IntegrableOn (fun v ↦ maxwellBoltzmannEntropy (g v)) M μ)
    {α : EuclideanSpace ℝ (Fin d)} (hα_exp : IntegrableOn (fun v ↦ Real.exp ⟪α, m v⟫_ℝ) M μ) :
    dualObjective μ M m (momentVec μ M m g) α ≤ kineticEntropy μ M g := by
  have hg_inner : IntegrableOn (fun v ↦ ⟪α, m v⟫_ℝ * g v) M μ := by
    have h := (innerSL ℝ α).integrable_comp hg_mom
    simpa only [IntegrableOn, Function.comp_def, innerSL_apply_apply, real_inner_smul_right,
      mul_comm] using h
  rw [dualObjective_def, kineticEntropy_def, inner_momentVec hg_mom,
    TauCeti.laplacePotential_apply]
  have hcomm : (∫ v in M, g v * ⟪α, m v⟫_ℝ ∂μ) = ∫ v in M, ⟪α, m v⟫_ℝ * g v ∂μ :=
    integral_congr_ae (Eventually.of_forall fun v ↦ mul_comm _ _)
  rw [hcomm, ← integral_sub hg_inner hα_exp]
  refine integral_mono_ae (hg_inner.sub hα_exp) hg_ent ?_
  filter_upwards [ae_restrict_mem hM] with v hv
  exact fenchel_young_maxwellBoltzmann (hg_pos v hv) ⟪α, m v⟫_ℝ

/-- Strong duality at `entropyReconstruction m α`: primal kinetic entropy equals dual objective. -/
theorem kineticEntropy_entropyReconstruction_eq_dualObjective {d : ℕ} {μ : Measure V} {M : Set V}
    {m : V → EuclideanSpace ℝ (Fin d)} {α : EuclideanSpace ℝ (Fin d)}
    (hα_mom : IntegrableOn (fun v ↦ entropyReconstruction m α v • m v) M μ)
    (hα_exp : IntegrableOn (fun v ↦ Real.exp ⟪α, m v⟫_ℝ) M μ) :
    kineticEntropy μ M (entropyReconstruction m α) =
      dualObjective μ M m (momentVec μ M m (entropyReconstruction m α)) α := by
  have hα_inner : IntegrableOn (fun v ↦ entropyReconstruction m α v * ⟪α, m v⟫_ℝ) M μ := by
    have h := (innerSL ℝ α).integrable_comp hα_mom
    simpa only [IntegrableOn, Function.comp_def, innerSL_apply_apply,
      real_inner_smul_right] using h
  rw [kineticEntropy_def, dualObjective_def, inner_momentVec hα_mom,
    TauCeti.laplacePotential_apply]
  simp only [entropyReconstruction_def, maxwellBoltzmannEntropy_exp]
  exact integral_sub hα_inner hα_exp

/-- Primal optimality: `entropyReconstruction m α` minimizes `kineticEntropy` over all admissible
strictly positive densities matching its moment vector. -/
theorem isMinOn_kineticEntropy_entropyReconstruction {d : ℕ} {μ : Measure V} {M : Set V}
    {m : V → EuclideanSpace ℝ (Fin d)} (hM : MeasurableSet M)
    {α : EuclideanSpace ℝ (Fin d)}
    (hα_mom : IntegrableOn (fun v ↦ entropyReconstruction m α v • m v) M μ)
    (hα_exp : IntegrableOn (fun v ↦ Real.exp ⟪α, m v⟫_ℝ) M μ) :
    IsMinOn (kineticEntropy μ M)
      {g : V → ℝ | (∀ v ∈ M, 0 < g v) ∧ IntegrableOn (fun v ↦ g v • m v) M μ ∧
        IntegrableOn (fun v ↦ maxwellBoltzmannEntropy (g v)) M μ ∧
        momentVec μ M m g = momentVec μ M m (entropyReconstruction m α)}
      (entropyReconstruction m α) := by
  rintro g ⟨hg_pos, hg_mom, hg_ent, hmom⟩
  rw [kineticEntropy_entropyReconstruction_eq_dualObjective hα_mom hα_exp, ← hmom]
  exact dualObjective_le_kineticEntropy hM hg_pos hg_mom hg_ent hα_exp

/-- Dual optimality: `α` maximizes `dualObjective` at the moment vector of
`entropyReconstruction m α`. -/
theorem dualObjective_le_self_of_momentVec_eq {d : ℕ} {μ : Measure V} {M : Set V}
    {m : V → EuclideanSpace ℝ (Fin d)} (hM : MeasurableSet M)
    {α β : EuclideanSpace ℝ (Fin d)}
    (hα_mom : IntegrableOn (fun v ↦ entropyReconstruction m α v • m v) M μ)
    (hα_exp : IntegrableOn (fun v ↦ Real.exp ⟪α, m v⟫_ℝ) M μ)
    (hβ_exp : IntegrableOn (fun v ↦ Real.exp ⟪β, m v⟫_ℝ) M μ) :
    dualObjective μ M m (momentVec μ M m (entropyReconstruction m α)) β ≤
      dualObjective μ M m (momentVec μ M m (entropyReconstruction m α)) α := by
  have hα_inner : IntegrableOn (fun v ↦ entropyReconstruction m α v * ⟪α, m v⟫_ℝ) M μ := by
    have h := (innerSL ℝ α).integrable_comp hα_mom
    simpa only [IntegrableOn, Function.comp_def, innerSL_apply_apply,
      real_inner_smul_right] using h
  have hα_ent : IntegrableOn (fun v ↦ maxwellBoltzmannEntropy (entropyReconstruction m α v)) M μ :=
    by
    have hsub : Integrable (fun v ↦ Real.exp ⟪α, m v⟫_ℝ * ⟪α, m v⟫_ℝ - Real.exp ⟪α, m v⟫_ℝ)
        (μ.restrict M) := hα_inner.sub hα_exp
    simpa only [IntegrableOn, entropyReconstruction_def, maxwellBoltzmannEntropy_exp] using hsub
  rw [← kineticEntropy_entropyReconstruction_eq_dualObjective hα_mom hα_exp]
  exact dualObjective_le_kineticEntropy hM (fun v _ ↦ entropyReconstruction_pos m α v)
    hα_mom hα_ent hβ_exp

/-- Almost-everywhere uniqueness of the minimal entropy density: any admissible positive density
with the same moment vector and the same kinetic entropy agrees a.e. on `M` with
`entropyReconstruction m α`. -/
theorem ae_eq_entropyReconstruction_of_kineticEntropy_eq {d : ℕ} {μ : Measure V} {M : Set V}
    {m : V → EuclideanSpace ℝ (Fin d)} (hM : MeasurableSet M)
    {α : EuclideanSpace ℝ (Fin d)}
    (hα_mom : IntegrableOn (fun v ↦ entropyReconstruction m α v • m v) M μ)
    (hα_exp : IntegrableOn (fun v ↦ Real.exp ⟪α, m v⟫_ℝ) M μ)
    {g : V → ℝ} (hg_pos : ∀ v ∈ M, 0 < g v)
    (hg_mom : IntegrableOn (fun v ↦ g v • m v) M μ)
    (hg_ent : IntegrableOn (fun v ↦ maxwellBoltzmannEntropy (g v)) M μ)
    (hmom : momentVec μ M m g = momentVec μ M m (entropyReconstruction m α))
    (heq : kineticEntropy μ M g = kineticEntropy μ M (entropyReconstruction m α)) :
    g =ᵐ[μ.restrict M] entropyReconstruction m α := by
  have hg_inner : IntegrableOn (fun v ↦ ⟪α, m v⟫_ℝ * g v) M μ := by
    have h := (innerSL ℝ α).integrable_comp hg_mom
    simpa only [IntegrableOn, Function.comp_def, innerSL_apply_apply, real_inner_smul_right,
      mul_comm] using h
  have hg_sub : IntegrableOn (fun v ↦ ⟪α, m v⟫_ℝ * g v - Real.exp ⟪α, m v⟫_ℝ) M μ :=
    hg_inner.sub hα_exp
  let Δ : V → ℝ := fun v ↦
    maxwellBoltzmannEntropy (g v) - (⟪α, m v⟫_ℝ * g v - Real.exp ⟪α, m v⟫_ℝ)
  have hΔ_nonneg : 0 ≤ᵐ[μ.restrict M] Δ := by
    filter_upwards [ae_restrict_mem hM] with v hv
    exact sub_nonneg.2 (fenchel_young_maxwellBoltzmann (hg_pos v hv) ⟪α, m v⟫_ℝ)
  have hΔ_int : IntegrableOn Δ M μ := hg_ent.sub hg_sub
  have hΔ_zero : ∫ v in M, Δ v ∂μ = 0 := by
    have hcomm : (∫ v in M, ⟪α, m v⟫_ℝ * g v ∂μ) = ⟪α, momentVec μ M m g⟫_ℝ := by
      rw [inner_momentVec hg_mom]
      exact integral_congr_ae (Eventually.of_forall fun v ↦ mul_comm _ _)
    dsimp only [Δ]
    rw [integral_sub hg_ent hg_sub, integral_sub hg_inner hα_exp, hcomm,
      ← kineticEntropy_def, ← TauCeti.laplacePotential_apply, ← dualObjective_def,
      heq, hmom, kineticEntropy_entropyReconstruction_eq_dualObjective hα_mom hα_exp, sub_self]
  have hΔ_ae := (setIntegral_eq_zero_iff_of_nonneg_ae hΔ_nonneg hΔ_int).1 hΔ_zero
  filter_upwards [ae_restrict_mem hM, hΔ_ae] with v hv hv0
  have hfy : ⟪α, m v⟫_ℝ * g v - Real.exp ⟪α, m v⟫_ℝ = maxwellBoltzmannEntropy (g v) := by
    dsimp only [Δ, Pi.zero_apply] at hv0
    linarith
  exact (fenchel_young_maxwellBoltzmann_eq_iff (hg_pos v hv) ⟪α, m v⟫_ℝ).1 hfy

end MinimalEntropyClosure

section LegendreBridge

variable {V : Type*} [TopologicalSpace V] [MeasurableSpace V] [OpensMeasurableSpace V]

/-- The gradient of `TauCeti.laplacePotential` at `α` equals the reconstructed moment vector
`momentVec μ M m (entropyReconstruction m α)`. -/
theorem gradient_laplacePotential_eq_momentVec {d : ℕ} {μ : Measure V} {M : Set V}
    {m : V → EuclideanSpace ℝ (Fin d)} (hM : IsCompact M) (hM_meas : MeasurableSet M)
    [IsFiniteMeasure (μ.restrict M)] (hm : ContinuousOn m M) (α : EuclideanSpace ℝ (Fin d)) :
    gradient (TauCeti.laplacePotential μ M m) α =
      momentVec μ M m (entropyReconstruction m α) :=
  TauCeti.gradient_laplacePotential hM hM_meas hm α

/-- Legendre–Fenchel conjugate identity: at `u = momentVec μ M m (entropyReconstruction m α)`,
the real conjugate of `TauCeti.laplacePotential` equals `dualObjective μ M m u α`. -/
theorem fenchelConjugate_laplacePotential_eq_dualObjective {d : ℕ} {μ : Measure V} {M : Set V}
    {m : V → EuclideanSpace ℝ (Fin d)} (hM : IsCompact M) (hM_meas : MeasurableSet M)
    [IsFiniteMeasure (μ.restrict M)] (hm : ContinuousOn m M)
    (hpos : ∀ U, IsOpen U → (U ∩ M).Nonempty → 0 < μ (U ∩ M))
    (hspan : Submodule.span ℝ (m '' M) = ⊤) (α : EuclideanSpace ℝ (Fin d)) :
    (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
      (fun β ↦ (TauCeti.laplacePotential μ M m β : EReal))
      (momentVec μ M m (entropyReconstruction m α))).toReal =
      dualObjective μ M m (momentVec μ M m (entropyReconstruction m α)) α := by
  have hstrict := TauCeti.strictConvexOn_laplacePotential hM hM_meas hm hpos hspan
  have hdiff := TauCeti.differentiable_laplacePotential (μ := μ) hM hM_meas hm
  have hgrad := gradient_laplacePotential_eq_momentVec (μ := μ) hM hM_meas hm α
  have hfc := (hstrict.fenchelConjugate_eq_iff_gradient_eq (hdiff α)).2 hgrad
  rw [hfc, EReal.toReal_coe, dualObjective_def]

/-- `minimalEntropy` has gradient `α` at `momentVec μ M m (entropyReconstruction m α)`. -/
theorem hasGradientAt_minimalEntropy {d : ℕ} {μ : Measure V} {M : Set V}
    {m : V → EuclideanSpace ℝ (Fin d)} (hM : IsCompact M) (hM_meas : MeasurableSet M)
    [IsFiniteMeasure (μ.restrict M)] (hm : ContinuousOn m M)
    (hpos : ∀ U, IsOpen U → (U ∩ M).Nonempty → 0 < μ (U ∩ M))
    (hspan : Submodule.span ℝ (m '' M) = ⊤) (α : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (minimalEntropy μ M m) α (momentVec μ M m (entropyReconstruction m α)) := by
  have hstrict := TauCeti.strictConvexOn_laplacePotential hM hM_meas hm hpos hspan
  have hdiff := TauCeti.differentiable_laplacePotential (μ := μ) hM hM_meas hm
  rw [← gradient_laplacePotential_eq_momentVec (μ := μ) hM hM_meas hm α]
  exact hstrict.hasGradientAt_fenchelConjugate_toReal hdiff α

/-- Gradient inversion: the gradient of the minimal entropy functional `h` at
`u = momentVec μ M m (entropyReconstruction m α)` recovers the Lagrange multiplier `α`. -/
theorem gradient_minimalEntropy_eq_multiplier {d : ℕ} {μ : Measure V} {M : Set V}
    {m : V → EuclideanSpace ℝ (Fin d)} (hM : IsCompact M) (hM_meas : MeasurableSet M)
    [IsFiniteMeasure (μ.restrict M)] (hm : ContinuousOn m M)
    (hpos : ∀ U, IsOpen U → (U ∩ M).Nonempty → 0 < μ (U ∩ M))
    (hspan : Submodule.span ℝ (m '' M) = ⊤) (α : EuclideanSpace ℝ (Fin d)) :
    gradient (minimalEntropy μ M m) (momentVec μ M m (entropyReconstruction m α)) = α :=
  (hasGradientAt_minimalEntropy hM hM_meas hm hpos hspan α).gradient

/-- The minimal entropy functional `minimalEntropy μ M m` is strictly convex on the range of the
moment reconstruction map `α ↦ momentVec μ M m (entropyReconstruction m α)`. -/
theorem strictConvexOn_minimalEntropy {d : ℕ} {μ : Measure V} {M : Set V}
    {m : V → EuclideanSpace ℝ (Fin d)} (hM : IsCompact M) (hM_meas : MeasurableSet M)
    [IsFiniteMeasure (μ.restrict M)] (hm : ContinuousOn m M)
    (hpos : ∀ U, IsOpen U → (U ∩ M).Nonempty → 0 < μ (U ∩ M))
    (hspan : Submodule.span ℝ (m '' M) = ⊤) :
    StrictConvexOn ℝ (range fun α ↦ momentVec μ M m (entropyReconstruction m α))
      (minimalEntropy μ M m) := by
  have hstrict := TauCeti.strictConvexOn_laplacePotential hM hM_meas hm hpos hspan
  have hdiff := TauCeti.differentiable_laplacePotential (μ := μ) hM hM_meas hm
  have hrange : range (fun α ↦ momentVec μ M m (entropyReconstruction m α)) =
      range (gradient (TauCeti.laplacePotential μ M m)) := by
    congr 1
    funext α
    exact (gradient_laplacePotential_eq_momentVec (μ := μ) hM hM_meas hm α).symm
  rw [hrange]
  exact hstrict.strictConvexOn_fenchelConjugate_toReal hdiff

end LegendreBridge

end Papers.arxiv_2201_10364

end

end
