module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pandelis Dodos, Konstantinos Tyros,
   "Anticoncentration and Berry–Esseen bounds for random tensors", arXiv:2205.00708,
   https://arxiv.org/abs/2205.00708, DOI: https://doi.org/10.1007/s00440-023-01211-x. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Cdf.KolmogorovGaussian
public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2205_00708.Defs

import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Rate
import Mathlib.Probability.IdentDistrib

/-!
# Oscillation Bounds and Mixture Optimality for Exchangeable Random Vectors

One-dimensional (`d = 1`) vector specializations of the finite random-tensor framework, fourth- and
third-moment upper bounds on the oscillation parameter of exchangeable random vectors, the
zero-Rademacher mixture construction demonstrating optimality of the oscillation error term, and the
uniform zero-sum Rademacher vector (`arXiv:2205.00708v3`).

## Main declarations

- Vector bridges (`d = 1`): `vecToTensor1`, `IsExchangeableVec`,
  `isExchangeableFinTensor_vecToTensor1_iff`, `IsExchangeableVec.identDistrib`,
  `IsExchangeableVec.identDistrib_pair`, `IsIsotropicVec`, `vecOsc`,
  `isTensorA3_vecToTensor1`, `isTensorA2_vecToTensor1_iff`, `tensorInner_vecToTensor1`,
  `tensorSeminorm_zero_vecToTensor1`, `tensorSeminorm_one_vecToTensor1`,
  `tensorDelta_zero_vecToTensor1`, `tensorDelta_one_vecToTensor1`, `tensorPC_vecToTensor1`,
  `vecOsc_eq_integral`, `vecOsc_eq_of_sq_eq_one`.
- Moment bounds on oscillation: `tensorOsc_vec_le_of_fourth_moment`,
  `vecOsc_le_of_fourth_moment_variance`, `tensorOsc_vec_le_of_third_moment`,
  `vecOsc_le_of_third_moment_variance`.
- Mixture optimality construction: `radSign`, `bernoulliSwitchMeasure`,
  `zeroRademacherMixtureMeasure`, `zeroRademacherMixtureVec`,
  `map_zeroRademacherMixtureVec_eq`, `isExchangeableVec_zeroRademacherMixtureVec`,
  `isIsotropicVec_zeroRademacherMixtureVec`, `abs_zeroRademacherMixtureVec_le_sqrt_two`,
  `vecOsc_zeroRademacherMixtureVec_eq`, `kolmogorovSmirnovDist_zeroRademacherMixtureVec_ge`,
  `exists_oscillation_optimality_vec`.
- Uniform zero-sum Rademacher vector: `zeroSumBoolFinset`, `card_zeroSumBoolFinset_of_even`,
  `zeroSumRademacherMeasure`, `zeroSumRademacherVec`, `isExchangeableVec_zeroSumRademacherVec`,
  `integral_zeroSumRademacherVec_eq_zero`, `integral_zeroSumRademacherVec_sq`,
  `integral_zeroSumRademacherVec_mul`, `zeroSumPartialSum`, `iidRademacherPartialSum`.

## Source correspondence

- `Tensors-v3.tex`:
  - `\label{subsec3.1}` (`(i)`–`(iii)`), `\label{subsubsec3.1.1}` (`\label{e3.4}`, `\label{e3.5}`).
  - `\label{subsec12.1}`: `\label{f12.2}` (`\label{e12.1}`, `\label{e12.2}`), `\label{p12.3}`
    (`\label{e12.3}`–`\label{e12.6}`).
  - `\label{subsubsec12.1.1}`: `\label{ex12.4}` (`\label{e12.9}`–`\label{e12.11}`) and the uniform
    zero-sum Rademacher vector of `\label{ex12.5}`.

## Formalization notes

- In `\label{p12.3}` (`\label{e12.3}`, `\label{e12.6}`), `Integrable` of `X_0^2 * X_1^2` is
  included explicitly because Mathlib's Bochner integral totalizes non-integrable functions to `0`
  rather than `+∞` (otherwise identical coordinates `X_0 = ⋯ = X_{n-1} = Z ∈ L^3 \ L^4` would give
  a finite right-hand side independent of `n`). Also, at the end of `\label{e12.6}` the cutoff
  choice is `λ = √n` (giving `√λ = n^{1/4}` in `√(K / λ)` and `√(λ K) / √n = √K / n^{1/4}`) rather
  than the printed `λ = n^{1/4}`.
-/

public section

open MeasureTheory Finset
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2205_00708

open ProbabilityTheory

/-! ## Vector Bridges to the `d = 1` Tensor Framework -/

/-- Canonical identification of a vector `X : Fin n → α` with a `1`-ary tensor
`(Fin 1 → Fin n) → α` via evaluation at `0 : Fin 1`. -/
def vecToTensor1 {n : ℕ} {α : Type*} (X : Fin n → α) : (Fin 1 → Fin n) → α := fun i ↦ X (i 0)

theorem vecToTensor1_def {n : ℕ} {α : Type*} (X : Fin n → α) :
    vecToTensor1 X = fun i : Fin 1 → Fin n ↦ X (i 0) := by rfl

@[simp, grind =] lemma vecToTensor1_apply {n : ℕ} {α : Type*} (X : Fin n → α)
    (i : Fin 1 → Fin n) : vecToTensor1 X i = X (i 0) := by rfl

private def vecTensorMeasurableEquiv (n : ℕ) (α : Type*) [MeasurableSpace α] :
    (Fin n → α) ≃ᵐ ((Fin 1 → Fin n) → α) where
  toFun x i := x (i 0)
  invFun y j := y (fun _ ↦ j)
  left_inv _ := rfl
  right_inv y := funext fun i ↦ congrArg y (funext fun r ↦ by fin_cases r; rfl)
  measurable_toFun := Measurable.of_eval fun i ↦ measurable_pi_apply (i 0)
  measurable_invFun := Measurable.of_eval fun j ↦ measurable_pi_apply (fun _ ↦ j)

section VectorBridges

variable {n : ℕ} {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]

/-- A finite random vector `X : Fin n → Ω → α` is **exchangeable** under `P` if every coordinate
permutation `π : Equiv.Perm (Fin n)` preserves its joint law on `Fin n → α`. -/
def IsExchangeableVec (P : Measure Ω) (X : Fin n → Ω → α) : Prop :=
  ∀ π : Equiv.Perm (Fin n),
    P.map (fun ω (i : Fin n) ↦ X (π i) ω) = P.map (fun ω (i : Fin n) ↦ X i ω)

theorem isExchangeableVec_def (P : Measure Ω) (X : Fin n → Ω → α) :
    IsExchangeableVec P X = ∀ π : Equiv.Perm (Fin n),
      P.map (fun ω (i : Fin n) ↦ X (π i) ω) = P.map (fun ω (i : Fin n) ↦ X i ω) := by rfl

@[simp, grind =] lemma isExchangeableVec_iff {P : Measure Ω} {X : Fin n → Ω → α} :
    IsExchangeableVec P X ↔ ∀ π : Equiv.Perm (Fin n),
      P.map (fun ω (i : Fin n) ↦ X (π i) ω) = P.map (fun ω (i : Fin n) ↦ X i ω) := by rfl

/-- A random vector `X` is exchangeable as a `1`-ary tensor if and only if `IsExchangeableVec P X`
holds. -/
theorem isExchangeableFinTensor_vecToTensor1_iff {P : Measure Ω} {X : Fin n → Ω → α} :
    IsExchangeableFinTensor P (vecToTensor1 X) ↔ IsExchangeableVec P X := by
  let e := vecTensorMeasurableEquiv n α
  have hcomp : ∀ Y : Fin n → Ω → α,
      (fun ω (i : Fin 1 → Fin n) ↦ Y (i 0) ω) = e ∘ (fun ω (j : Fin n) ↦ Y j ω) := fun _ ↦ rfl
  have hae : ∀ Y : Fin n → Ω → α,
      AEMeasurable (fun ω (i : Fin 1 → Fin n) ↦ Y (i 0) ω) P ↔
        AEMeasurable (fun ω (j : Fin n) ↦ Y j ω) P := fun Y ↦
    ⟨fun h ↦ (e.symm.measurable.comp_aemeasurable h).congr
      (Filter.Eventually.of_forall fun _ ↦ rfl), fun h ↦ e.measurable.comp_aemeasurable h⟩
  have hperm_ae : ∀ π : Equiv.Perm (Fin n),
      AEMeasurable (fun ω (j : Fin n) ↦ X (π j) ω) P ↔
        AEMeasurable (fun ω (j : Fin n) ↦ X j ω) P := fun π ↦
    ⟨fun h ↦ ((Measurable.of_eval fun j ↦ measurable_pi_apply (π.symm j)).comp_aemeasurable h).congr
      (Filter.Eventually.of_forall fun _ ↦ funext fun _ ↦ by simp),
     fun h ↦ (Measurable.of_eval fun j ↦ measurable_pi_apply (π j)).comp_aemeasurable h⟩
  rw [isExchangeableFinTensor_iff, isExchangeableVec_iff]
  by_cases hX : AEMeasurable (fun ω (j : Fin n) ↦ X j ω) P
  · constructor <;> intro h π
    · have hπ := (hperm_ae π).mpr hX; have h1 := h π
      simp only [vecToTensor1_apply, Function.comp_apply] at h1
      rw [hcomp (fun j ↦ X (π j)), hcomp X,
        ← AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable hπ,
        ← AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable hX] at h1
      have hinv : e.symm ∘ e = id := funext e.left_inv
      calc P.map (fun ω j ↦ X (π j) ω)
          = ((P.map (fun ω j ↦ X (π j) ω)).map e).map e.symm := by
              rw [Measure.map_map e.symm.measurable e.measurable, hinv, Measure.map_id]
        _ = ((P.map (fun ω j ↦ X j ω)).map e).map e.symm := by rw [h1]
        _ = P.map (fun ω j ↦ X j ω) := by
              rw [Measure.map_map e.symm.measurable e.measurable, hinv, Measure.map_id]
    · simp only [vecToTensor1_apply, Function.comp_apply]
      rw [hcomp (fun j ↦ X (π j)), hcomp X,
        ← AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable ((hperm_ae π).mpr hX),
        ← AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable hX, h π]
  · constructor <;> intro _ π
    · have hπ : ¬AEMeasurable (fun ω (j : Fin n) ↦ X (π j) ω) P := fun h ↦ hX ((hperm_ae π).mp h)
      simp only [Measure.map_def, hπ, hX, ↓reduceDIte]
    · have hX' : ¬AEMeasurable (fun ω (i : Fin 1 → Fin n) ↦ X (i 0) ω) P :=
        fun h ↦ hX ((hae X).mp h)
      have hπ' : ¬AEMeasurable (fun ω (i : Fin 1 → Fin n) ↦ X (π (i 0)) ω) P :=
        fun h ↦ hX ((hperm_ae π).mp ((hae (fun j ↦ X (π j))).mp h))
      simp only [vecToTensor1_apply, Function.comp_apply, Measure.map_def, hπ', hX', ↓reduceDIte]

/-- Under `IsExchangeableVec` and coordinatewise `AEMeasurable`, any two coordinates `X i` and
`X j` are identically distributed. -/
theorem IsExchangeableVec.identDistrib {P : Measure Ω} {X : Fin n → Ω → α}
    (hExch : IsExchangeableVec P X) (hmeas : ∀ k : Fin n, AEMeasurable (X k) P) (i j : Fin n) :
    IdentDistrib (X i) (X j) P P := by
  classical
  let π := Equiv.swap j i
  have heval : Measurable (fun z : Fin n → α ↦ z j) := measurable_pi_apply j
  refine ⟨hmeas i, hmeas j, ?_⟩
  calc P.map (X i) = P.map ((fun z : Fin n → α ↦ z j) ∘ fun ω k ↦ X (π k) ω) := by
          congr 1; funext ω; simp [π]
    _ = (P.map (fun ω k ↦ X (π k) ω)).map (fun z : Fin n → α ↦ z j) :=
          (AEMeasurable.map_map_of_aemeasurable heval.aemeasurable
            (AEMeasurable.of_eval fun k ↦ hmeas (π k))).symm
    _ = (P.map (fun ω k ↦ X k ω)).map (fun z : Fin n → α ↦ z j) := by rw [hExch π]
    _ = P.map (X j) :=
          AEMeasurable.map_map_of_aemeasurable heval.aemeasurable (AEMeasurable.of_eval hmeas)

/-- Under `IsExchangeableVec` and coordinatewise `AEMeasurable`, any distinct pair `(X i, X j)`
(`i ≠ j`, `2 ≤ n`) has the same joint law as `(X 0, X 1)`. -/
theorem IsExchangeableVec.identDistrib_pair (hn : 2 ≤ n) {P : Measure Ω} {X : Fin n → Ω → α}
    (hExch : IsExchangeableVec P X) (hmeas : ∀ k : Fin n, AEMeasurable (X k) P)
    {i j : Fin n} (hij : i ≠ j) :
    IdentDistrib (fun ω ↦ (X i ω, X j ω))
      (fun ω ↦ (X ⟨0, by omega⟩ ω, X ⟨1, by omega⟩ ω)) P P := by
  classical
  let g : Fin 2 → Fin n := ![⟨0, by omega⟩, ⟨1, by omega⟩]
  let f : Fin 2 → Fin n := ![i, j]
  have hg_inj : Function.Injective g := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> first | rfl | exact absurd (congrArg Fin.val hab) (by simp [g])
  have hf_inj : Function.Injective f := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;>
      first | rfl | exact absurd (by simpa [f] using hab) hij |
        exact absurd (by simpa [f] using hab.symm) hij
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair g f hg_inj hf_inj
  have h0 : π ⟨0, by omega⟩ = i := by simpa [g, f] using hπ 0
  have h1 : π ⟨1, by omega⟩ = j := by simpa [g, f] using hπ 1
  let proj : (Fin n → α) → α × α := fun z ↦ (z ⟨0, by omega⟩, z ⟨1, by omega⟩)
  have hproj : Measurable proj := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  refine ⟨(hmeas i).prodMk (hmeas j), (hmeas _).prodMk (hmeas _), ?_⟩
  calc P.map (fun ω ↦ (X i ω, X j ω))
      = P.map (proj ∘ fun ω k ↦ X (π k) ω) := by congr 1; funext ω; simp [proj, h0, h1]
    _ = (P.map (fun ω k ↦ X (π k) ω)).map proj :=
          (AEMeasurable.map_map_of_aemeasurable hproj.aemeasurable
            (AEMeasurable.of_eval fun k ↦ hmeas (π k))).symm
    _ = (P.map (fun ω k ↦ X k ω)).map proj := by rw [hExch π]
    _ = P.map (fun ω ↦ (X ⟨0, by omega⟩ ω, X ⟨1, by omega⟩ ω)) :=
          AEMeasurable.map_map_of_aemeasurable hproj.aemeasurable (AEMeasurable.of_eval hmeas)

end VectorBridges

section RealVectorBridges

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- A finite real random vector `X : Fin n → Ω → ℝ` is **isotropic** under `P` if every entry
belongs to `L^2(P)` with zero mean and unit second moment, and distinct entries are uncorrelated. -/
def IsIsotropicVec (P : Measure Ω) (X : Fin n → Ω → ℝ) : Prop :=
  (∀ i : Fin n, MemLp (X i) 2 P) ∧ (∀ i : Fin n, ∫ ω, X i ω ∂P = 0) ∧
    (∀ i : Fin n, ∫ ω, X i ω ^ 2 ∂P = 1) ∧ (∀ i j : Fin n, i ≠ j → ∫ ω, X i ω * X j ω ∂P = 0)

theorem isIsotropicVec_def (P : Measure Ω) (X : Fin n → Ω → ℝ) :
    IsIsotropicVec P X = ((∀ i : Fin n, MemLp (X i) 2 P) ∧ (∀ i : Fin n, ∫ ω, X i ω ∂P = 0) ∧
      (∀ i : Fin n, ∫ ω, X i ω ^ 2 ∂P = 1) ∧
      (∀ i j : Fin n, i ≠ j → ∫ ω, X i ω * X j ω ∂P = 0)) := by rfl

@[simp, grind =] lemma isIsotropicVec_iff {P : Measure Ω} {X : Fin n → Ω → ℝ} :
    IsIsotropicVec P X ↔ (∀ i : Fin n, MemLp (X i) 2 P) ∧ (∀ i : Fin n, ∫ ω, X i ω ∂P = 0) ∧
      (∀ i : Fin n, ∫ ω, X i ω ^ 2 ∂P = 1) ∧
      (∀ i j : Fin n, i ≠ j → ∫ ω, X i ω * X j ω ∂P = 0) := by rfl

/-- Every coordinate of an isotropic random vector has unit variance. -/
theorem IsIsotropicVec.variance_eq_one {P : Measure Ω} {X : Fin n → Ω → ℝ}
    (hIso : IsIsotropicVec P X) (i : Fin n) :
    variance (X i) P = 1 := by
  obtain ⟨hLp, hmean, hsq, _⟩ := hIso
  rw [variance_eq_integral (hLp i).aestronglyMeasurable.aemeasurable, hmean i]
  simpa using hsq i

/-- Oscillation parameter `vecOsc` of a random vector `X : Fin n → Ω → ℝ` (`2 ≤ n`), defined as
the `d = 1` specialization `tensorOsc (le_refl 1) _ P (vecToTensor1 X)`. -/
noncomputable def vecOsc (hn : 2 ≤ n) (P : Measure Ω) (X : Fin n → Ω → ℝ) : ℝ :=
  tensorOsc (le_refl 1) (by omega : 2 * 1 ≤ n) P (vecToTensor1 X)

theorem vecOsc_def (hn : 2 ≤ n) (P : Measure Ω) (X : Fin n → Ω → ℝ) :
    vecOsc hn P X = tensorOsc (le_refl 1) (by omega : 2 * 1 ≤ n) P (vecToTensor1 X) := by rfl

/-- `vecOsc` is nonnegative. -/
theorem vecOsc_nonneg (hn : 2 ≤ n) (P : Measure Ω) (X : Fin n → Ω → ℝ) : 0 ≤ vecOsc hn P X :=
  tensorOsc_nonneg (le_refl 1) (by omega : 2 * 1 ≤ n) P (vecToTensor1 X)

/-- At `d = 1`, deterministic symmetry and vanishing-diagonal assumption `IsTensorA3` holds
automatically for every vector `θ : Fin n → ℝ`. -/
theorem isTensorA3_vecToTensor1 (θ : Fin n → ℝ) : IsTensorA3 (vecToTensor1 θ) := by
  rw [isTensorA3_iff, isSymmetricTensor_iff, isVanishingDiagTensor_iff]
  exact ⟨fun i τ ↦ by simp [Subsingleton.elim (τ 0) 0],
    fun _ hi ↦ absurd (fun a b _ ↦ Subsingleton.elim a b) hi⟩

/-- At `d = 1`, `IsTensorA2 P (vecToTensor1 X)` is equivalent to `IsExchangeableVec P X`. -/
theorem isTensorA2_vecToTensor1_iff {P : Measure Ω} {X : Fin n → Ω → ℝ} :
    IsTensorA2 P (vecToTensor1 X) ↔ IsExchangeableVec P X := by
  rw [isTensorA2_iff, isExchangeableFinTensor_vecToTensor1_iff]
  exact ⟨fun h ↦ h.2.1, fun h ↦ ⟨fun ω ↦ (isTensorA3_vecToTensor1 (fun i ↦ X i ω)).1, h,
    fun ω ↦ (isTensorA3_vecToTensor1 (fun i ↦ X i ω)).2⟩⟩

/-- Linear pairing `tensorInner` on `vecToTensor1` coincides with the standard dot product on
`Fin n → ℝ`. -/
theorem tensorInner_vecToTensor1 (θ x : Fin n → ℝ) :
    tensorInner (vecToTensor1 θ) (vecToTensor1 x) = ∑ i : Fin n, θ i * x i := by
  rw [tensorInner_def]
  exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin n))
    (fun i ↦ vecToTensor1 θ i * vecToTensor1 x i) (fun j ↦ θ j * x j) (fun _ ↦ by simp)

/-- At `d = 1` and `s = 0`, `tensorSeminorm 0 _ (vecToTensor1 θ) = |∑ i, θ i|`. -/
theorem tensorSeminorm_zero_vecToTensor1 (θ : Fin n → ℝ) :
    tensorSeminorm 0 (Nat.zero_le 1) (vecToTensor1 θ) = |∑ i : Fin n, θ i| := by
  rw [tensorSeminorm_zero]; congr 1
  exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin n))
    (fun i ↦ vecToTensor1 θ i) (fun j ↦ θ j) (fun _ ↦ by simp)

/-- At `d = 1` and `s = 1`, `tensorSeminorm 1 _ (vecToTensor1 θ) = √(∑ i, θ i ^ 2)`. -/
theorem tensorSeminorm_one_vecToTensor1 (θ : Fin n → ℝ) :
    tensorSeminorm 1 (le_refl 1) (vecToTensor1 θ) = Real.sqrt (∑ i : Fin n, θ i ^ 2) := by
  rw [tensorSeminorm_self]; congr 1
  exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin n))
    (fun i ↦ vecToTensor1 θ i ^ 2) (fun j ↦ θ j ^ 2) (fun _ ↦ by simp)

/-- At `d = 1`, `δ_0(vecToTensor1 X) = ∫ ω, X 0 ω * X 1 ω ∂P`. -/
@[simp] theorem tensorDelta_zero_vecToTensor1 (hn : 2 ≤ n) (P : Measure Ω) (X : Fin n → Ω → ℝ) :
    tensorDelta (by omega : 2 * 1 ≤ n) 0 (Nat.zero_le 1) P (vecToTensor1 X) =
      ∫ ω, X ⟨0, by omega⟩ ω * X ⟨1, by omega⟩ ω ∂P := by
  rw [tensorDelta_def]; refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp only [vecToTensor1_apply, show canonIdx₀ (by omega : 2 * 1 ≤ n) 0 = ⟨0, by omega⟩ by
    ext; simp, show canonOverlapIdx (by omega : 2 * 1 ≤ n) 0 (Nat.zero_le 1) 0 = ⟨1, by omega⟩ by
    ext; simp]

/-- At `d = 1`, `δ_1(vecToTensor1 X) = ∫ ω, X 0 ω ^ 2 ∂P`. -/
@[simp] theorem tensorDelta_one_vecToTensor1 (hn : 2 ≤ n) (P : Measure Ω) (X : Fin n → Ω → ℝ) :
    tensorDelta (by omega : 2 * 1 ≤ n) 1 (le_refl 1) P (vecToTensor1 X) =
      ∫ ω, X ⟨0, by omega⟩ ω ^ 2 ∂P := by
  rw [tensorDelta_def]; refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp only [vecToTensor1_apply, show canonIdx₀ (by omega : 2 * 1 ≤ n) 0 = ⟨0, by omega⟩ by
    ext; simp, show canonOverlapIdx (by omega : 2 * 1 ≤ n) 1 (le_refl 1) 0 = ⟨0, by omega⟩ by
    ext; simp, sq]

/-- At `d = 1` (`4 ≤ n`), `tensorPC` equals `|∫ X_0^2 X_1^2 ∂P - (∫ X_0^2 ∂P)^2|`. -/
theorem tensorPC_vecToTensor1 (hn : 4 ≤ n) (P : Measure Ω) (X : Fin n → Ω → ℝ) :
    tensorPC (le_refl 1) (by omega : 4 * 1 ≤ n) P (vecToTensor1 X) =
      |(∫ ω, X ⟨0, by omega⟩ ω ^ 2 * X ⟨1, by omega⟩ ω ^ 2 ∂P) -
        (∫ ω, X ⟨0, by omega⟩ ω ^ 2 ∂P) ^ 2| := by
  rw [tensorPC_def, tensorDelta_one_vecToTensor1 (by omega : 2 ≤ n)]; congr 2
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp only [vecToTensor1_apply, show pcIdx₁ (le_refl 1) (by omega : 4 * 1 ≤ n) 0 = ⟨0, by omega⟩ by
    ext; simp, show pcIdx₂ (le_refl 1) (by omega : 4 * 1 ≤ n) 0 = ⟨0, by omega⟩ by ext; simp,
    show pcIdx₃ (le_refl 1) (by omega : 4 * 1 ≤ n) 0 = ⟨1, by omega⟩ by ext; simp,
    show pcIdx₄ (le_refl 1) (by omega : 4 * 1 ≤ n) 0 = ⟨1, by omega⟩ by ext; simp]; ring

/-- Explicit integral formula for `tensorOsc` on `vecToTensor1 X`. -/
theorem tensorOsc_vecToTensor1_eq_integral (hn : 2 ≤ n) (P : Measure Ω) (X : Fin n → Ω → ℝ) :
    tensorOsc (le_refl 1) (by omega : 2 * 1 ≤ n) P (vecToTensor1 X) =
      ∫ ω, |(1 / (n : ℝ)) * (∑ j : Fin n, X j ω ^ 2) - ∫ ω', X ⟨0, by omega⟩ ω' ^ 2 ∂P| ∂P := by
  have hfilt : ∀ j : Fin n,
      Finset.univ.filter (fun i : Fin 1 → Fin n ↦ i ⟨0, le_refl 1⟩ = j) = {fun _ ↦ j} := fun j ↦ by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h ↦ funext fun r ↦ by fin_cases r; exact h, fun h ↦ congrFun h 0⟩
  rw [tensorOsc_def, tensorDelta_one_vecToTensor1 hn]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only; congr 1; congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hfilt j, Finset.sum_singleton, vecToTensor1_apply]; simp

/-- Explicit integral formula for `vecOsc`. -/
theorem vecOsc_eq_integral (hn : 2 ≤ n) (P : Measure Ω) (X : Fin n → Ω → ℝ) :
    vecOsc hn P X =
      ∫ ω, |(1 / (n : ℝ)) * (∑ j : Fin n, X j ω ^ 2) - ∫ ω', X ⟨0, by omega⟩ ω' ^ 2 ∂P| ∂P := by
  rw [vecOsc_def, tensorOsc_vecToTensor1_eq_integral hn]

/-- When `∫ ω, X 0 ω ^ 2 ∂P = 1`, `tensorOsc` on `vecToTensor1 X` simplifies to
`∫ ω, |(1 / n) * ∑ j, X j ω ^ 2 - 1| ∂P`. -/
theorem tensorOsc_vecToTensor1_eq_of_sq_eq_one (hn : 2 ≤ n) {P : Measure Ω}
    {X : Fin n → Ω → ℝ} (hsq : ∫ ω, X ⟨0, by omega⟩ ω ^ 2 ∂P = 1) :
    tensorOsc (le_refl 1) (by omega : 2 * 1 ≤ n) P (vecToTensor1 X) =
      ∫ ω, |(1 / (n : ℝ)) * (∑ j : Fin n, X j ω ^ 2) - 1| ∂P := by
  rw [tensorOsc_vecToTensor1_eq_integral hn, hsq]

/-- When `∫ ω, X 0 ω ^ 2 ∂P = 1`, `vecOsc hn P X` equals
`∫ ω, |(1 / n) * ∑ j, X j ω ^ 2 - 1| ∂P`. -/
theorem vecOsc_eq_of_sq_eq_one (hn : 2 ≤ n) {P : Measure Ω}
    {X : Fin n → Ω → ℝ} (hsq : ∫ ω, X ⟨0, by omega⟩ ω ^ 2 ∂P = 1) :
    vecOsc hn P X = ∫ ω, |(1 / (n : ℝ)) * (∑ j : Fin n, X j ω ^ 2) - 1| ∂P := by
  rw [vecOsc_def, tensorOsc_vecToTensor1_eq_of_sq_eq_one hn hsq]

end RealVectorBridges

/-! ## Fourth-Moment and Third-Moment Oscillation Bounds -/

section OscillationMomentBounds

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]

private lemma integral_abs_le_sqrt_integral_sq {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → ℝ} (hf2 : MemLp f 2 P) : ∫ ω, |f ω| ∂P ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂P) := by
  rw [← Real.sqrt_sq (integral_nonneg fun _ ↦ abs_nonneg _)]; refine Real.sqrt_le_sqrt ?_
  have hf1 : Integrable (fun ω ↦ |f ω|) P := (hf2.integrable one_le_two).abs
  have hsq : Integrable (fun ω ↦ f ω ^ 2) P := hf2.integrable_sq
  let m : ℝ := ∫ ω, |f ω| ∂P
  have h2m : Integrable (fun ω ↦ 2 * m * |f ω|) P := hf1.const_mul (2 * m)
  have h12 : Integrable (fun ω ↦ f ω ^ 2 - 2 * m * |f ω|) P := hsq.sub h2m
  have hnn : 0 ≤ ∫ ω, (|f ω| - m) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hc : ∫ ω, (|f ω| - m) ^ 2 ∂P = ∫ ω, ((f ω ^ 2 - 2 * m * |f ω|) + m ^ 2) ∂P :=
    integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
      dsimp only; rw [← sq_abs (f ω)]; ring)
  rw [hc, integral_add h12 (integrable_const (m ^ 2)), integral_sub hsq h2m,
    integral_const_mul, integral_const, probReal_univ, one_smul] at hnn
  rw [show ∫ ω, |f ω| ∂P = m from rfl] at hnn ⊢; linarith

private lemma integral_avg_sub_one_sq_exchangeable (hn : 2 ≤ n)
    {P : Measure Ω} [IsProbabilityMeasure P] {G : Fin n → Ω → ℝ} (hG2 : ∀ i, MemLp (G i) 2 P)
    (hG_diag : ∀ i, ∫ ω, G i ω ^ 2 ∂P = ∫ ω, G ⟨0, by omega⟩ ω ^ 2 ∂P)
    (hG_off : ∀ i j, i ≠ j →
      ∫ ω, G i ω * G j ω ∂P = ∫ ω, G ⟨0, by omega⟩ ω * G ⟨1, by omega⟩ ω ∂P)
    (hG_mean : ∀ i, ∫ ω, G i ω ∂P = ∫ ω, G ⟨0, by omega⟩ ω ∂P) :
    ∫ ω, ((1 / (n : ℝ)) * (∑ i : Fin n, G i ω) - 1) ^ 2 ∂P =
      ((∫ ω, G ⟨0, by omega⟩ ω ^ 2 ∂P) -
          ∫ ω, G ⟨0, by omega⟩ ω * G ⟨1, by omega⟩ ω ∂P) / (n : ℝ) +
        (∫ ω, G ⟨0, by omega⟩ ω * G ⟨1, by omega⟩ ω ∂P) + 1 -
        2 * ∫ ω, G ⟨0, by omega⟩ ω ∂P := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let S : Ω → ℝ := fun ω ↦ ∑ i : Fin n, G i ω
  have hS2 : MemLp S 2 P := memLp_finsetSum Finset.univ fun i _ ↦ hG2 i
  have hq1 : Integrable (fun ω ↦ (1 / (n : ℝ) ^ 2) * S ω ^ 2) P := hS2.integrable_sq.const_mul _
  have hq2 : Integrable (fun ω ↦ (2 / (n : ℝ)) * S ω) P := (hS2.integrable one_le_two).const_mul _
  have hq12 : Integrable (fun ω ↦ (1 / (n : ℝ) ^ 2) * S ω ^ 2 - (2 / (n : ℝ)) * S ω) P :=
    hq1.sub hq2
  have hexp : ∫ ω, ((1 / (n : ℝ)) * S ω - 1) ^ 2 ∂P =
      (1 / (n : ℝ) ^ 2) * (∫ ω, S ω ^ 2 ∂P) - (2 / (n : ℝ)) * (∫ ω, S ω ∂P) + 1 := by
    have hc : ∫ ω, ((1 / (n : ℝ)) * S ω - 1) ^ 2 ∂P =
        ∫ ω, (((1 / (n : ℝ) ^ 2) * S ω ^ 2 - (2 / (n : ℝ)) * S ω) + 1) ∂P :=
      integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by dsimp only; ring)
    rw [hc, integral_add hq12 (integrable_const 1), integral_sub hq1 hq2,
      integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]
  have hmean_sum : ∫ ω, S ω ∂P = (n : ℝ) * ∫ ω, G ⟨0, by omega⟩ ω ∂P := by
    rw [integral_finsetSum Finset.univ fun i _ ↦ (hG2 i).integrable one_le_two,
      Finset.sum_congr rfl fun i _ ↦ hG_mean i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hsq_sum : ∫ ω, S ω ^ 2 ∂P = (n : ℝ) * (∫ ω, G ⟨0, by omega⟩ ω ^ 2 ∂P) +
      ((n : ℝ) ^ 2 - (n : ℝ)) * (∫ ω, G ⟨0, by omega⟩ ω * G ⟨1, by omega⟩ ω ∂P) := by
    have hmul_int : ∀ a b : Fin n, Integrable (fun ω ↦ G a ω * G b ω) P :=
      fun a b ↦ (hG2 a).integrable_mul (hG2 b)
    have hprod_eq : ∀ ω, S ω ^ 2 = ∑ a : Fin n, ∑ b : Fin n, G a ω * G b ω := fun ω ↦ by
      dsimp only [S]; rw [sq, Finset.sum_mul_sum]
    rw [integral_congr_ae (Filter.Eventually.of_forall hprod_eq),
      integral_finsetSum Finset.univ fun a _ ↦
        integrable_finsetSum Finset.univ fun b _ ↦ hmul_int a b]
    have hrow : ∀ a ∈ (Finset.univ : Finset (Fin n)), (∫ ω, ∑ b : Fin n, G a ω * G b ω ∂P) =
        (∫ ω, G ⟨0, by omega⟩ ω ^ 2 ∂P) +
          ((n : ℝ) - 1) * (∫ ω, G ⟨0, by omega⟩ ω * G ⟨1, by omega⟩ ω ∂P) := fun a _ ↦ by
      classical
      rw [integral_finsetSum Finset.univ fun b _ ↦ hmul_int a b,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ a),
        show ∫ ω, G a ω * G a ω ∂P = ∫ ω, G ⟨0, by omega⟩ ω ^ 2 ∂P by simpa [sq] using hG_diag a,
        Finset.sum_congr rfl fun b hb ↦ hG_off a b (Finset.ne_of_mem_erase hb).symm,
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
    rw [Finset.sum_congr rfl hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]; ring
  rw [hexp, hsq_sum, hmean_sum]; field_simp [hn_pos.ne']; ring

private lemma sqrt_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b :=
  Real.sqrt_le_iff.mpr ⟨by positivity,
    by nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b]⟩

/-- **Fourth-moment upper bound on vector oscillation**: for `2 ≤ n` and an exchangeable random
vector `X : Fin n → Ω → ℝ` on a probability space `(Ω, P)` with `AEMeasurable` coordinates, unit
second moment `∫ ω, X 0 ω ^ 2 ∂P = 1`, and `MemLp (X 0) 4 P`,
`tensorOsc (le_refl 1) _ P (vecToTensor1 X) ≤ √|∫ X_0^2 X_1^2 ∂P - 1| + √(∫ X_0^4 ∂P) / √n`. -/
theorem tensorOsc_vec_le_of_fourth_moment (hn : 2 ≤ n) {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin n → Ω → ℝ} (hmeas : ∀ i : Fin n, AEMeasurable (X i) P)
    (hExch : IsExchangeableVec P X) (hsq : ∫ ω, X ⟨0, by omega⟩ ω ^ 2 ∂P = 1)
    (h4 : MemLp (X ⟨0, by omega⟩) 4 P) :
    tensorOsc (le_refl 1) (by omega : 2 * 1 ≤ n) P (vecToTensor1 X) ≤
      Real.sqrt |∫ ω, X ⟨0, by omega⟩ ω ^ 2 * X ⟨1, by omega⟩ ω ^ 2 ∂P - 1| +
        Real.sqrt (∫ ω, X ⟨0, by omega⟩ ω ^ 4 ∂P) / Real.sqrt (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let i0 : Fin n := ⟨0, by omega⟩; let G : Fin n → Ω → ℝ := fun i ω ↦ X i ω ^ 2
  have hG2 : ∀ i : Fin n, MemLp (G i) 2 P := fun i ↦ by
    rw [memLp_two_iff_integrable_sq ((hmeas i).pow_const 2).aestronglyMeasurable]
    exact (((hExch.identDistrib hmeas i i0).memLp_iff.mpr h4).integrable_norm_pow
      (by norm_num)).congr (Filter.Eventually.of_forall fun ω ↦ by
        simp only [Real.norm_eq_abs, ← sq_abs (X i ω)]; ring)
  have hG_mean : ∀ i : Fin n, ∫ ω, G i ω ∂P = ∫ ω, G i0 ω ∂P := fun i ↦
    ((hExch.identDistrib hmeas i i0).comp
      (u := fun u : ℝ ↦ u ^ 2) (measurable_id.pow_const 2)).integral_eq
  have hG_diag : ∀ i : Fin n, ∫ ω, G i ω ^ 2 ∂P = ∫ ω, G i0 ω ^ 2 ∂P := fun i ↦
    ((hExch.identDistrib hmeas i i0).comp
      (u := fun u : ℝ ↦ (u ^ 2) ^ 2) ((measurable_id.pow_const 2).pow_const 2)).integral_eq
  have hG_off : ∀ i j : Fin n, i ≠ j →
      ∫ ω, G i ω * G j ω ∂P = ∫ ω, G i0 ω * G ⟨1, by omega⟩ ω ∂P := fun i j hij ↦
    ((hExch.identDistrib_pair hn hmeas hij).comp
      ((measurable_fst.pow_const 2).mul (measurable_snd.pow_const 2))).integral_eq
  let Z : Ω → ℝ := fun ω ↦ (1 / (n : ℝ)) * (∑ i : Fin n, G i ω) - 1
  have hZ2 : MemLp Z 2 P :=
    ((memLp_finsetSum Finset.univ fun i _ ↦ hG2 i).const_mul (1 / (n : ℝ))).sub (memLp_const 1)
  have hL2 := integral_avg_sub_one_sq_exchangeable hn hG2 hG_diag hG_off hG_mean
  change ∫ ω, Z ω ^ 2 ∂P = _ at hL2
  have h4_nn : 0 ≤ ∫ ω, X i0 ω ^ 4 ∂P := integral_nonneg fun _ ↦ by positivity
  rw [show ∫ ω, G i0 ω ∂P = 1 from hsq, show ∫ ω, G i0 ω ^ 2 ∂P = ∫ ω, X i0 ω ^ 4 ∂P from
    integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by dsimp [G]; ring)] at hL2
  have hbound : ∫ ω, Z ω ^ 2 ∂P ≤
      |∫ ω, X i0 ω ^ 2 * X ⟨1, by omega⟩ ω ^ 2 ∂P - 1| + (∫ ω, X i0 ω ^ 4 ∂P) / (n : ℝ) := by
    have hcr : 0 ≤ ∫ ω, X i0 ω ^ 2 * X ⟨1, by omega⟩ ω ^ 2 ∂P :=
      integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have hs := div_le_div_of_nonneg_right (by linarith :
      (∫ ω, X i0 ω ^ 4 ∂P) - ∫ ω, X i0 ω ^ 2 * X ⟨1, by omega⟩ ω ^ 2 ∂P ≤ ∫ ω, X i0 ω ^ 4 ∂P)
      hn_pos.le
    dsimp only [G, i0] at hL2 ⊢
    linarith [le_abs_self ((∫ ω, X ⟨0, by omega⟩ ω ^ 2 * X ⟨1, by omega⟩ ω ^ 2 ∂P) - 1)]
  rw [tensorOsc_vecToTensor1_eq_of_sq_eq_one hn hsq]
  exact (integral_abs_le_sqrt_integral_sq hZ2).trans ((Real.sqrt_le_sqrt hbound).trans
    ((sqrt_add_le (abs_nonneg _) (div_nonneg h4_nn hn_pos.le)).trans_eq
      (by rw [Real.sqrt_div h4_nn])))

/-- Zero-mean, unit-variance phrasing of `tensorOsc_vec_le_of_fourth_moment` on `vecOsc`. -/
theorem vecOsc_le_of_fourth_moment_variance (hn : 2 ≤ n) {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin n → Ω → ℝ} (hmeas : ∀ i : Fin n, AEMeasurable (X i) P)
    (hExch : IsExchangeableVec P X) (hmean : ∫ ω, X ⟨0, by omega⟩ ω ∂P = 0)
    (hvar : variance (X ⟨0, by omega⟩) P = 1) (h4 : MemLp (X ⟨0, by omega⟩) 4 P) :
    vecOsc hn P X ≤
      Real.sqrt |∫ ω, X ⟨0, by omega⟩ ω ^ 2 * X ⟨1, by omega⟩ ω ^ 2 ∂P - 1| +
        Real.sqrt (∫ ω, X ⟨0, by omega⟩ ω ^ 4 ∂P) / Real.sqrt (n : ℝ) := by
  have hsq : ∫ ω, X ⟨0, by omega⟩ ω ^ 2 ∂P = 1 := by
    rw [variance_eq_integral (hmeas ⟨0, by omega⟩), hmean] at hvar; simpa using hvar
  rw [vecOsc_def]; exact tensorOsc_vec_le_of_fourth_moment hn hmeas hExch hsq h4

private noncomputable def truncSqLe (lam u : ℝ) : ℝ := if |u| ≤ lam then u ^ 2 else 0
private noncomputable def truncSqGt (lam u : ℝ) : ℝ := if |u| ≤ lam then 0 else u ^ 2

private lemma measurable_truncSqLe (lam : ℝ) : Measurable (truncSqLe lam) :=
  Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
    (measurable_id.pow_const 2) measurable_const

private lemma measurable_truncSqGt (lam : ℝ) : Measurable (truncSqGt lam) :=
  Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
    measurable_const (measurable_id.pow_const 2)

private lemma truncSq_props {lam : ℝ} (hlam : 0 < lam) (u : ℝ) :
    truncSqLe lam u + truncSqGt lam u = u ^ 2 ∧ 0 ≤ truncSqLe lam u ∧ 0 ≤ truncSqGt lam u ∧
      truncSqLe lam u ≤ u ^ 2 ∧ truncSqLe lam u ≤ lam ^ 2 ∧
      (truncSqLe lam u) ^ 2 ≤ lam * |u| ^ 3 ∧ truncSqGt lam u ≤ |u| ^ 3 / lam := by
  unfold truncSqLe truncSqGt; split_ifs with h
  · refine ⟨by ring, sq_nonneg u, le_rfl, le_rfl, by nlinarith [sq_abs u, abs_nonneg u], ?_,
      by positivity⟩
    calc (u ^ 2) ^ 2 = |u| * |u| ^ 3 := by rw [← sq_abs u]; ring
      _ ≤ lam * |u| ^ 3 := mul_le_mul_of_nonneg_right h (by positivity)
  · have hgt : lam < |u| := not_le.mp h
    refine ⟨by ring, le_rfl, sq_nonneg u, sq_nonneg u, sq_nonneg lam,
      by rw [zero_pow (by norm_num)]; positivity, ?_⟩
    rw [le_div_iff₀ hlam, ← sq_abs u]
    exact (mul_le_mul_of_nonneg_left hgt.le (sq_nonneg _)).trans_eq (by ring)

/-- **Third-moment truncation upper bound on vector oscillation**: for `2 ≤ n` and an exchangeable
random vector `X : Fin n → Ω → ℝ` on a probability space `(Ω, P)` with `AEMeasurable` coordinates,
unit second moment `∫ ω, X 0 ω ^ 2 ∂P = 1`, `MemLp (X 0) 3 P`, and integrable pairwise squared
product `X 0 ^ 2 * X 1 ^ 2`,
`tensorOsc (le_refl 1) _ P (vecToTensor1 X) ≤
  √|∫ X_0^2 X_1^2 ∂P - 1| + 4 * (∫ |X_0|^3 ∂P) / n ^ (1 / 4 : ℝ)`. -/
theorem tensorOsc_vec_le_of_third_moment (hn : 2 ≤ n) {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin n → Ω → ℝ} (hmeas : ∀ i : Fin n, AEMeasurable (X i) P)
    (hExch : IsExchangeableVec P X) (hsq : ∫ ω, X ⟨0, by omega⟩ ω ^ 2 ∂P = 1)
    (h3 : MemLp (X ⟨0, by omega⟩) 3 P)
    (h22 : Integrable (fun ω ↦ X ⟨0, by omega⟩ ω ^ 2 * X ⟨1, by omega⟩ ω ^ 2) P) :
    tensorOsc (le_refl 1) (by omega : 2 * 1 ≤ n) P (vecToTensor1 X) ≤
      Real.sqrt |∫ ω, X ⟨0, by omega⟩ ω ^ 2 * X ⟨1, by omega⟩ ω ^ 2 ∂P - 1| +
        4 * (∫ ω, |X ⟨0, by omega⟩ ω| ^ 3 ∂P) / (n : ℝ) ^ (1 / 4 : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let i0 : Fin n := ⟨0, by omega⟩; let i1 : Fin n := ⟨1, by omega⟩
  let lam : ℝ := Real.sqrt (n : ℝ)
  have hlam_pos : 0 < lam := Real.sqrt_pos.mpr hn_pos
  let K : ℝ := ∫ ω, |X i0 ω| ^ 3 ∂P
  have hX3 : ∀ i : Fin n, MemLp (X i) 3 P := fun i ↦
    (hExch.identDistrib hmeas i i0).memLp_iff.mpr h3
  have hint_cube : ∀ i : Fin n, Integrable (fun ω ↦ |X i ω| ^ 3) P := fun i ↦ by
    simpa [Real.norm_eq_abs] using (hX3 i).integrable_norm_pow (by norm_num)
  have hK_ge_one : 1 ≤ K := by
    have : IsProbabilityMeasure (P.map (X i0)) :=
      (Measure.isProbabilityMeasure_map_iff (hmeas i0)).mpr inferInstance
    have hlyap := ProbabilityTheory.sqrt_integral_sq_pow_three_le
      ((integrable_map_measure (continuous_abs.pow 3).measurable.aestronglyMeasurable
        (hmeas i0)).mpr (hint_cube i0))
    have hsq_m : ∫ x : ℝ, x ^ 2 ∂(P.map (X i0)) = 1 :=
      (integral_map (hmeas i0) (measurable_id.pow_const 2).aestronglyMeasurable).trans hsq
    have hcb_m : ∫ x : ℝ, |x| ^ 3 ∂(P.map (X i0)) = K :=
      integral_map (hmeas i0) (continuous_abs.pow 3).measurable.aestronglyMeasurable
    rw [hsq_m, Real.sqrt_one, one_pow, hcb_m] at hlyap; exact hlyap
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK_ge_one
  let G : Fin n → Ω → ℝ := fun i ω ↦ truncSqLe lam (X i ω)
  let B : Fin n → Ω → ℝ := fun i ω ↦ truncSqGt lam (X i ω)
  have hG2 : ∀ i : Fin n, MemLp (G i) 2 P := fun i ↦
    MemLp.of_bound ((measurable_truncSqLe lam).comp_aemeasurable (hmeas i)).aestronglyMeasurable
      (lam ^ 2) (Filter.Eventually.of_forall fun ω ↦ by
        obtain ⟨_, h1, _, _, h2, _, _⟩ := truncSq_props hlam_pos (X i ω)
        rwa [Real.norm_of_nonneg h1])
  have hB1 : ∀ i : Fin n, Integrable (B i) P := fun i ↦
    ((hint_cube i).div_const lam).mono'
      ((measurable_truncSqGt lam).comp_aemeasurable (hmeas i)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        obtain ⟨_, _, h1, _, _, _, h2⟩ := truncSq_props hlam_pos (X i ω)
        rwa [Real.norm_of_nonneg h1])
  have hG_mean : ∀ i : Fin n, ∫ ω, G i ω ∂P = ∫ ω, G i0 ω ∂P := fun i ↦
    ((hExch.identDistrib hmeas i i0).comp (measurable_truncSqLe lam)).integral_eq
  have hB_mean : ∀ i : Fin n, ∫ ω, B i ω ∂P = ∫ ω, B i0 ω ∂P := fun i ↦
    ((hExch.identDistrib hmeas i i0).comp (measurable_truncSqGt lam)).integral_eq
  have hG_diag : ∀ i : Fin n, ∫ ω, G i ω ^ 2 ∂P = ∫ ω, G i0 ω ^ 2 ∂P := fun i ↦
    ((hExch.identDistrib hmeas i i0).comp (u := fun u : ℝ ↦ (truncSqLe lam u) ^ 2)
      ((measurable_truncSqLe lam).pow_const 2)).integral_eq
  have hG_off : ∀ i j : Fin n, i ≠ j → ∫ ω, G i ω * G j ω ∂P = ∫ ω, G i0 ω * G i1 ω ∂P :=
    fun i j hij ↦ ((hExch.identDistrib_pair hn hmeas hij).comp
      (((measurable_truncSqLe lam).comp measurable_fst).mul
        ((measurable_truncSqLe lam).comp measurable_snd))).integral_eq
  have he12_4 : ∫ ω, G i0 ω ^ 2 ∂P ≤ lam * K :=
    (integral_mono (hG2 i0).integrable_sq ((hint_cube i0).const_mul lam)
      fun ω ↦ (truncSq_props hlam_pos (X i0 ω)).2.2.2.2.2.1).trans_eq (integral_const_mul lam _)
  have he12_5 : ∫ ω, B i0 ω ∂P ≤ K / lam :=
    (integral_mono (hB1 i0) ((hint_cube i0).div_const lam)
      fun ω ↦ (truncSq_props hlam_pos (X i0 ω)).2.2.2.2.2.2).trans_eq (integral_div lam _)
  have hGB_mean : (∫ ω, G i0 ω ∂P) + (∫ ω, B i0 ω ∂P) = 1 :=
    (integral_add ((hG2 i0).integrable one_le_two) (hB1 i0)).symm.trans
      ((integral_congr_ae (Filter.Eventually.of_forall fun ω ↦
        (truncSq_props hlam_pos (X i0 ω)).1)).trans hsq)
  let ZG : Ω → ℝ := fun ω ↦ (1 / (n : ℝ)) * (∑ i : Fin n, G i ω) - 1
  have hZG2 : MemLp ZG 2 P :=
    ((memLp_finsetSum Finset.univ fun i _ ↦ hG2 i).const_mul (1 / (n : ℝ))).sub (memLp_const 1)
  have hB_sum_int : Integrable (fun ω ↦ (1 / (n : ℝ)) * ∑ i : Fin n, B i ω) P :=
    (integrable_finsetSum Finset.univ fun i _ ↦ hB1 i).const_mul _
  have hosc_step1 : tensorOsc (le_refl 1) (by omega : 2 * 1 ≤ n) P (vecToTensor1 X) ≤
      (∫ ω, |ZG ω| ∂P) + ∫ ω, B i0 ω ∂P := by
    rw [tensorOsc_vecToTensor1_eq_of_sq_eq_one hn hsq]
    have hpw : ∀ ω, |(1 / (n : ℝ)) * (∑ j : Fin n, X j ω ^ 2) - 1| ≤
        |ZG ω| + (1 / (n : ℝ)) * ∑ j : Fin n, B j ω := fun ω ↦ by
      have hgb : (∑ j : Fin n, X j ω ^ 2) = (∑ j : Fin n, G j ω) + ∑ j : Fin n, B j ω := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ (truncSq_props hlam_pos (X j ω)).1.symm
      have hb_nn : 0 ≤ (1 / (n : ℝ)) * ∑ j : Fin n, B j ω := mul_nonneg (by positivity)
        (Finset.sum_nonneg fun j _ ↦ (truncSq_props hlam_pos (X j ω)).2.2.1)
      rw [show (1 / (n : ℝ)) * (∑ j : Fin n, X j ω ^ 2) - 1 =
        ZG ω + (1 / (n : ℝ)) * ∑ j : Fin n, B j ω by dsimp only [ZG]; rw [hgb]; ring]
      exact (abs_add_le _ _).trans_eq (by rw [abs_of_nonneg hb_nn])
    have hint_lhs : Integrable (fun ω ↦ |(1 / (n : ℝ)) * (∑ j : Fin n, X j ω ^ 2) - 1|) P :=
      (((integrable_finsetSum Finset.univ fun j _ ↦
        ((hX3 j).mono_exponent (by norm_num)).integrable_sq).const_mul _).sub
        (integrable_const 1)).abs
    have hZG_abs : Integrable (fun ω ↦ |ZG ω|) P := (hZG2.integrable one_le_two).abs
    refine (integral_mono hint_lhs (hZG_abs.add hB_sum_int) hpw).trans_eq ?_
    simp only [Pi.add_apply]; rw [integral_add hZG_abs hB_sum_int, integral_const_mul,
      integral_finsetSum Finset.univ fun i _ ↦ hB1 i, Finset.sum_congr rfl fun i _ ↦ hB_mean i,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hn_pos.ne']
  have hL2 := integral_avg_sub_one_sq_exchangeable hn hG2 hG_diag hG_off hG_mean
  change ∫ ω, ZG ω ^ 2 ∂P = _ at hL2
  have hGG_nn : 0 ≤ ∫ ω, G i0 ω * G i1 ω ∂P := integral_nonneg fun ω ↦
    mul_nonneg (truncSq_props hlam_pos (X i0 ω)).2.1 (truncSq_props hlam_pos (X i1 ω)).2.1
  have hGG_le_XX : ∫ ω, G i0 ω * G i1 ω ∂P ≤ ∫ ω, X i0 ω ^ 2 * X i1 ω ^ 2 ∂P :=
    integral_mono ((hG2 i0).integrable_mul (hG2 i1)) h22 fun ω ↦
      mul_le_mul (truncSq_props hlam_pos (X i0 ω)).2.2.2.1 (truncSq_props hlam_pos (X i1 ω)).2.2.2.1
        (truncSq_props hlam_pos (X i1 ω)).2.1 (sq_nonneg _)
  have hZG_sq_le : ∫ ω, ZG ω ^ 2 ∂P ≤
      |∫ ω, X i0 ω ^ 2 * X i1 ω ^ 2 ∂P - 1| + ((lam * K) / (n : ℝ) + 2 * (K / lam)) := by
    have h1 := div_le_div_of_nonneg_right
      (by linarith : (∫ ω, G i0 ω ^ 2 ∂P) - ∫ ω, G i0 ω * G i1 ω ∂P ≤ lam * K) hn_pos.le
    have h2 : (∫ ω, G i0 ω * G i1 ω ∂P) - 1 ≤ |∫ ω, X i0 ω ^ 2 * X i1 ω ^ 2 ∂P - 1| :=
      (by linarith : _ ≤ (∫ ω, X i0 ω ^ 2 * X i1 ω ^ 2 ∂P) - 1).trans (le_abs_self _)
    dsimp only [i0, i1] at hL2 h1 h2 hGB_mean he12_5 ⊢; linarith
  have hsqrt_split : Real.sqrt (∫ ω, ZG ω ^ 2 ∂P) ≤
      Real.sqrt |∫ ω, X i0 ω ^ 2 * X i1 ω ^ 2 ∂P - 1| +
        Real.sqrt ((lam * K) / (n : ℝ)) + Real.sqrt (2 * (K / lam)) := by
    refine (Real.sqrt_le_sqrt hZG_sq_le).trans ((sqrt_add_le (abs_nonneg _) (by positivity)).trans
      ((add_le_add le_rfl (sqrt_add_le (by positivity) (by positivity))).trans_eq (by ring)))
  have hn14_pos : 0 < (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hn_pos _
  have hsqrt_lam : Real.sqrt lam = (n : ℝ) ^ (1 / 4 : ℝ) := by
    dsimp only [lam]; rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]; norm_num
  have hsqrt_K_le : Real.sqrt K ≤ K := by
    have h1 : 1 ≤ Real.sqrt K := Real.sqrt_one ▸ Real.sqrt_le_sqrt hK_ge_one
    nlinarith [Real.mul_self_sqrt hK_pos.le, Real.sqrt_nonneg K]
  have hterm1 : Real.sqrt ((lam * K) / (n : ℝ)) ≤ K / (n : ℝ) ^ (1 / 4 : ℝ) := by
    have hld : lam / (n : ℝ) = 1 / lam := by
      dsimp only [lam]; field_simp [hlam_pos.ne', hn_pos.ne']
      linarith [Real.mul_self_sqrt hn_pos.le]
    rw [show (lam * K) / (n : ℝ) = K * (lam / (n : ℝ)) by ring, hld, mul_one_div,
      Real.sqrt_div hK_pos.le, hsqrt_lam]
    exact div_le_div_of_nonneg_right hsqrt_K_le hn14_pos.le
  have hterm2 : Real.sqrt (2 * (K / lam)) ≤ 2 * (K / (n : ℝ) ^ (1 / 4 : ℝ)) := by
    rw [Real.sqrt_mul zero_le_two, Real.sqrt_div hK_pos.le, hsqrt_lam]
    exact mul_le_mul (by rw [Real.sqrt_le_iff]; norm_num)
      (div_le_div_of_nonneg_right hsqrt_K_le hn14_pos.le) (by positivity) zero_le_two
  have hterm3 : K / lam ≤ K / (n : ℝ) ^ (1 / 4 : ℝ) :=
    div_le_div_of_nonneg_left hK_pos.le hn14_pos (by
      dsimp only [lam]; rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num))
  linarith [hosc_step1, integral_abs_le_sqrt_integral_sq hZG2, hsqrt_split, he12_5, hterm1, hterm2,
    hterm3, show K / (n : ℝ) ^ (1 / 4 : ℝ) + 2 * (K / (n : ℝ) ^ (1 / 4 : ℝ)) +
      K / (n : ℝ) ^ (1 / 4 : ℝ) = 4 * K / (n : ℝ) ^ (1 / 4 : ℝ) by ring]

/-- Zero-mean, unit-variance phrasing of `tensorOsc_vec_le_of_third_moment` on `vecOsc`. -/
theorem vecOsc_le_of_third_moment_variance (hn : 2 ≤ n) {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin n → Ω → ℝ} (hmeas : ∀ i : Fin n, AEMeasurable (X i) P)
    (hExch : IsExchangeableVec P X) (hmean : ∫ ω, X ⟨0, by omega⟩ ω ∂P = 0)
    (hvar : variance (X ⟨0, by omega⟩) P = 1) (h3 : MemLp (X ⟨0, by omega⟩) 3 P)
    (h22 : Integrable (fun ω ↦ X ⟨0, by omega⟩ ω ^ 2 * X ⟨1, by omega⟩ ω ^ 2) P) :
    vecOsc hn P X ≤
      Real.sqrt |∫ ω, X ⟨0, by omega⟩ ω ^ 2 * X ⟨1, by omega⟩ ω ^ 2 ∂P - 1| +
        4 * (∫ ω, |X ⟨0, by omega⟩ ω| ^ 3 ∂P) / (n : ℝ) ^ (1 / 4 : ℝ) := by
  have hsq : ∫ ω, X ⟨0, by omega⟩ ω ^ 2 ∂P = 1 := by
    rw [variance_eq_integral (hmeas ⟨0, by omega⟩), hmean] at hvar; simpa using hvar
  rw [vecOsc_def]; exact tensorOsc_vec_le_of_third_moment hn hmeas hExch hsq h3 h22

end OscillationMomentBounds

/-! ## Optimality of the Oscillation Term: Zero–Rademacher Mixture Construction -/

section MixtureOptimality

/-- Canonical Rademacher sign map sending `true ↦ 1` and `false ↦ -1`. -/
def radSign (b : Bool) : ℝ := if b then 1 else -1
theorem radSign_def (b : Bool) : radSign b = if b then 1 else -1 := by rfl
@[simp, grind =] lemma radSign_true : radSign true = 1 := by rfl
@[simp, grind =] lemma radSign_false : radSign false = -1 := by rfl
@[simp, grind =] lemma radSign_not (b : Bool) : radSign (!b) = -radSign b := by
  cases b <;> simp [radSign]
@[simp, grind =] lemma radSign_sq (b : Bool) : radSign b ^ 2 = 1 := by
  cases b <;> norm_num [radSign]
@[simp, grind =] lemma abs_radSign (b : Bool) : |radSign b| = 1 := by
  cases b <;> norm_num [radSign]

lemma measurePreserving_uniformOn_equiv {α : Type*} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (S : Finset α) (e : α ≃ α) (hS : ∀ x, e x ∈ S ↔ x ∈ S) :
    MeasurePreserving e (uniformOn (S : Set α)) (uniformOn (S : Set α)) := by
  classical
  refine ⟨Measurable.of_discrete, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply Measurable.of_discrete hs,
    ← uniformOn_inter_self (Set.toFinite (S : Set α)) (t := e ⁻¹' s),
    ← uniformOn_inter_self (Set.toFinite (S : Set α)) (t := s),
    show (S : Set α) ∩ e ⁻¹' s = (S.filter fun x ↦ e x ∈ s : Finset α) by ext x; simp,
    show (S : Set α) ∩ s = (S.filter (· ∈ s) : Finset α) by ext x; simp,
    uniformOn_apply_finset, uniformOn_apply_finset]; congr 2
  refine Finset.card_bij (fun x _ ↦ e x) (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
    (fun y hy ↦ ⟨e.symm y, ?_, e.apply_symm_apply y⟩)
  · simp only [Finset.mem_inter, Finset.mem_filter] at hx ⊢
    exact ⟨(hS x).mpr hx.1, (hS x).mpr hx.2.1, hx.2.2⟩
  · simp only [Finset.mem_inter, Finset.mem_filter] at hy ⊢; rw [e.apply_symm_apply]
    have h1 := (hS (e.symm y)).mp (by simpa using hy.1); exact ⟨h1, h1, hy.2.2⟩

/-- Bernoulli switch measure on `Bool` placing mass `ε` at `false` and `1 - ε` at `true`. -/
noncomputable def bernoulliSwitchMeasure (ε : ℝ) : Measure Bool :=
  ENNReal.ofReal ε • Measure.dirac false + ENNReal.ofReal (1 - ε) • Measure.dirac true

theorem bernoulliSwitchMeasure_def (ε : ℝ) : bernoulliSwitchMeasure ε =
    ENNReal.ofReal ε • Measure.dirac false + ENNReal.ofReal (1 - ε) • Measure.dirac true := by rfl

/-- When `0 ≤ ε ≤ 1`, `bernoulliSwitchMeasure ε` is a probability measure on `Bool`. -/
theorem isProbabilityMeasure_bernoulliSwitchMeasure {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    IsProbabilityMeasure (bernoulliSwitchMeasure ε) := ⟨by
  rw [bernoulliSwitchMeasure_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Measure.dirac_apply' _ MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hε0 (by linarith), add_sub_cancel, ENNReal.ofReal_one]⟩

@[simp] lemma bernoulliSwitchMeasure_real_false {ε : ℝ} (hε0 : 0 ≤ ε) :
    (bernoulliSwitchMeasure ε).real {false} = ε := by
  rw [measureReal_def, bernoulliSwitchMeasure_def, add_apply, smul_apply, smul_apply]
  simp [ENNReal.toReal_ofReal hε0]

@[simp] lemma bernoulliSwitchMeasure_real_true {ε : ℝ} (hε1 : ε ≤ 1) :
    (bernoulliSwitchMeasure ε).real {true} = 1 - ε := by
  rw [measureReal_def, bernoulliSwitchMeasure_def, add_apply, smul_apply, smul_apply]
  simp [ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - ε)]

/-- Product probability measure on `Bool × (Fin n → Bool)` coupling `bernoulliSwitchMeasure ε` with
the uniform distribution on `Fin n → Bool`. -/
noncomputable def zeroRademacherMixtureMeasure (n : ℕ) (ε : ℝ) :
    Measure (Bool × (Fin n → Bool)) :=
  (bernoulliSwitchMeasure ε).prod (uniformOn Set.univ)

theorem zeroRademacherMixtureMeasure_def (n : ℕ) (ε : ℝ) :
    zeroRademacherMixtureMeasure n ε = (bernoulliSwitchMeasure ε).prod (uniformOn Set.univ) := by
  rfl

/-- When `0 ≤ ε ≤ 1`, `zeroRademacherMixtureMeasure n ε` is a probability measure. -/
theorem isProbabilityMeasure_zeroRademacherMixtureMeasure (n : ℕ) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) : IsProbabilityMeasure (zeroRademacherMixtureMeasure n ε) := by
  have := isProbabilityMeasure_bernoulliSwitchMeasure hε0 hε1
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin n → Bool))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  rw [zeroRademacherMixtureMeasure_def]; infer_instance

/-- Mixture random vector on `Bool × (Fin n → Bool)` equal to `0` when `ω.1 = false` and to
`radSign (ω.2 i) / √(1 - ε)` when `ω.1 = true`. -/
noncomputable def zeroRademacherMixtureVec (n : ℕ) (ε : ℝ) :
    Fin n → (Bool × (Fin n → Bool)) → ℝ :=
  fun i ω ↦ if ω.1 then radSign (ω.2 i) / Real.sqrt (1 - ε) else 0

theorem zeroRademacherMixtureVec_def (n : ℕ) (ε : ℝ) : zeroRademacherMixtureVec n ε =
    fun i (ω : Bool × (Fin n → Bool)) ↦
      if ω.1 then radSign (ω.2 i) / Real.sqrt (1 - ε) else 0 := by rfl

@[simp, grind =] lemma zeroRademacherMixtureVec_apply (n : ℕ) (ε : ℝ) (i : Fin n)
    (ω : Bool × (Fin n → Bool)) : zeroRademacherMixtureVec n ε i ω =
      if ω.1 then radSign (ω.2 i) / Real.sqrt (1 - ε) else 0 := by rfl

/-- Exact mixture law decomposition: the law of `zeroRademacherMixtureVec n ε` under
`zeroRademacherMixtureMeasure n ε` is the convex combination `ε • δ_0 + (1 - ε) • Law(R / √(1-ε))`
of the zero vector and scaled uniform Rademacher entries. -/
theorem map_zeroRademacherMixtureVec_eq (n : ℕ) (ε : ℝ) :
    (zeroRademacherMixtureMeasure n ε).map (fun ω i ↦ zeroRademacherMixtureVec n ε i ω) =
      ENNReal.ofReal ε • Measure.dirac (0 : Fin n → ℝ) +
        ENNReal.ofReal (1 - ε) • (uniformOn (Set.univ : Set (Fin n → Bool))).map
          (fun v i ↦ radSign (v i) / Real.sqrt (1 - ε)) := by
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin n → Bool))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  let F : Bool × (Fin n → Bool) → (Fin n → ℝ) := fun ω i ↦ zeroRademacherMixtureVec n ε i ω
  ext s hs
  rw [Measure.map_apply Measurable.of_discrete hs, zeroRademacherMixtureMeasure_def,
    bernoulliSwitchMeasure_def, Measure.add_prod, Measure.prod_smul_left, Measure.prod_smul_left,
    add_apply, smul_apply, smul_apply, add_apply, smul_apply, smul_apply]
  congr 2
  · classical
    rw [Measure.dirac_prod, Measure.map_apply Measurable.of_discrete (Measurable.of_discrete hs),
      Measure.dirac_apply' _ hs, show (Prod.mk false ⁻¹' (F ⁻¹' s)) =
        if (0 : Fin n → ℝ) ∈ s then (Set.univ : Set (Fin n → Bool)) else ∅ by
      ext v; simp only [Set.mem_preimage, F, zeroRademacherMixtureVec_apply, Bool.false_eq_true,
        ↓reduceIte]
      change (0 : Fin n → ℝ) ∈ s ↔ v ∈ (if (0 : Fin n → ℝ) ∈ s then Set.univ else ∅)
      split_ifs with h0 <;> simp [h0]]
    split_ifs with h0 <;> simp [h0]
  · rw [Measure.dirac_prod, Measure.map_apply Measurable.of_discrete (Measurable.of_discrete hs),
      Measure.map_apply Measurable.of_discrete hs]; rfl

private lemma integral_bernoulliSwitch_prod_uniformOn (n : ℕ) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (f : Bool × (Fin n → Bool) → ℝ) :
    ∫ ω, f ω ∂(zeroRademacherMixtureMeasure n ε) =
      ε * (∫ v, f (false, v) ∂(uniformOn (Set.univ : Set (Fin n → Bool)))) +
        (1 - ε) * (∫ v, f (true, v) ∂(uniformOn (Set.univ : Set (Fin n → Bool)))) := by
  have := isProbabilityMeasure_bernoulliSwitchMeasure hε0 hε1
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin n → Bool))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  rw [zeroRademacherMixtureMeasure_def, integral_prod f Integrable.of_finite,
    integral_fintype Integrable.of_finite]
  simp only [Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton, smul_eq_mul,
    bernoulliSwitchMeasure_real_true hε1, bernoulliSwitchMeasure_real_false hε0]; ring

private lemma integral_uniformOn_flip_odd {n : ℕ} (i : Fin n) (g : (Fin n → Bool) → ℝ)
    (hg : ∀ v, g (Function.update v i (!v i)) = -g v) :
    ∫ v : Fin n → Bool, g v ∂(uniformOn Set.univ) = 0 := by
  classical
  let ν : Measure (Fin n → Bool) := uniformOn Set.univ
  have : IsProbabilityMeasure ν := isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
    ⟨fun v ↦ Function.update v i (!v i), fun v ↦ Function.update v i (!v i),
      fun v ↦ by ext k; by_cases hk : k = i <;> simp [hk],
      fun v ↦ by ext k; by_cases hk : k = i <;> simp [hk]⟩
  have hmp : MeasurePreserving flip ν ν := by
    simpa only [Finset.coe_univ] using
      measurePreserving_uniformOn_equiv Finset.univ flip (fun _ ↦ by simp)
  have h := (integral_map (μ := ν) Measurable.of_discrete.aemeasurable
    (f := g) Measurable.of_discrete.aestronglyMeasurable).symm.trans (by rw [hmp.map_eq])
  rw [show (fun v ↦ g (flip v)) = fun v ↦ -g v from funext hg, integral_neg] at h
  change ∫ v, g v ∂ν = 0; linarith

/-- `zeroRademacherMixtureVec n ε` is exchangeable under `zeroRademacherMixtureMeasure n ε`. -/
theorem isExchangeableVec_zeroRademacherMixtureVec (n : ℕ) (ε : ℝ) :
    IsExchangeableVec (zeroRademacherMixtureMeasure n ε) (zeroRademacherMixtureVec n ε) := by
  rw [isExchangeableVec_iff]; intro π
  let e := Equiv.arrowCongr π.symm (Equiv.refl Bool)
  have hmp_u : MeasurePreserving e (uniformOn (Set.univ : Set (Fin n → Bool)))
      (uniformOn Set.univ) := by
    simpa only [Finset.coe_univ] using measurePreserving_uniformOn_equiv
      (Finset.univ : Finset (Fin n → Bool)) e (fun _ ↦ by simp)
  have hmp := (MeasurePreserving.id (bernoulliSwitchMeasure ε)).prod hmp_u
  rw [zeroRademacherMixtureMeasure_def,
    show (fun ω (i : Fin n) ↦ zeroRademacherMixtureVec n ε (π i) ω) =
      (fun ω (i : Fin n) ↦ zeroRademacherMixtureVec n ε i ω) ∘ Prod.map id e by
      funext ω i; simp [Prod.map, e],
    ← Measure.map_map Measurable.of_discrete Measurable.of_discrete, hmp.map_eq]

/-- `zeroRademacherMixtureVec n ε` is isotropic under `zeroRademacherMixtureMeasure n ε` for every
`0 ≤ ε < 1`. -/
theorem isIsotropicVec_zeroRademacherMixtureVec (n : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    IsIsotropicVec (zeroRademacherMixtureMeasure n ε) (zeroRademacherMixtureVec n ε) := by
  have h1m : 0 < 1 - ε := by linarith
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin n → Bool))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have := isProbabilityMeasure_zeroRademacherMixtureMeasure n hε0 hε1.le
  rw [isIsotropicVec_iff]
  refine ⟨fun _ ↦ MemLp.of_discrete, fun i ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [integral_bernoulliSwitch_prod_uniformOn n hε0 hε1.le]
    simp only [zeroRademacherMixtureVec_apply, Bool.false_eq_true, ↓reduceIte, integral_zero,
      mul_zero, zero_add, div_eq_mul_inv]
    rw [integral_mul_const, integral_uniformOn_flip_odd i (fun v ↦ radSign (v i))
      (fun v ↦ by simp), zero_mul, mul_zero]
  · rw [integral_bernoulliSwitch_prod_uniformOn n hε0 hε1.le,
      integral_congr_ae (Filter.Eventually.of_forall fun v : Fin n → Bool ↦ by
        simp [zeroRademacherMixtureVec_apply, div_pow, Real.sq_sqrt h1m.le] :
        ∀ᵐ v ∂uniformOn Set.univ,
          zeroRademacherMixtureVec n ε i (true, v) ^ 2 = 1 / (1 - ε)),
      integral_const, probReal_univ, one_smul,
      show ∫ v : Fin n → Bool, zeroRademacherMixtureVec n ε i (false, v) ^ 2 ∂uniformOn Set.univ = 0
        by simp]
    field_simp [h1m.ne']; ring
  · classical
    rw [integral_bernoulliSwitch_prod_uniformOn n hε0 hε1.le,
      integral_congr_ae (Filter.Eventually.of_forall fun v : Fin n → Bool ↦ by
        simp only [zeroRademacherMixtureVec_apply, ↓reduceIte]
        rw [div_mul_div_comm, Real.mul_self_sqrt h1m.le] :
        ∀ᵐ v ∂uniformOn Set.univ,
          zeroRademacherMixtureVec n ε i (true, v) * zeroRademacherMixtureVec n ε j (true, v) =
            (radSign (v i) * radSign (v j)) / (1 - ε)),
      integral_div, integral_uniformOn_flip_odd i (fun v ↦ radSign (v i) * radSign (v j))
        (fun v ↦ by simp [Function.update_of_ne hij.symm]), zero_div,
      show ∫ v : Fin n → Bool, zeroRademacherMixtureVec n ε i (false, v) *
        zeroRademacherMixtureVec n ε j (false, v) ∂uniformOn Set.univ = 0 by simp]; ring

/-- Pointwise bound `|zeroRademacherMixtureVec n ε i ω| ≤ 1 / √(1 - ε)`, which is at most `√2`
whenever `ε ≤ 1 / 2`. -/
theorem abs_zeroRademacherMixtureVec_le_sqrt_two (n : ℕ) {ε : ℝ} (hε : ε ≤ 1 / 2) (i : Fin n)
    (ω : Bool × (Fin n → Bool)) :
    |zeroRademacherMixtureVec n ε i ω| ≤ 1 / Real.sqrt (1 - ε) ∧
      |zeroRademacherMixtureVec n ε i ω| ≤ Real.sqrt 2 := by
  have hpos : 0 < Real.sqrt (1 - ε) := Real.sqrt_pos.mpr (by linarith)
  have hbound1 : |zeroRademacherMixtureVec n ε i ω| ≤ 1 / Real.sqrt (1 - ε) := by
    cases h : ω.1 <;> simp [zeroRademacherMixtureVec_apply, h, hpos.le, abs_div, abs_of_pos hpos]
  refine ⟨hbound1, hbound1.trans ?_⟩
  rw [div_le_iff₀ hpos, ← Real.sqrt_mul zero_le_two, Real.le_sqrt zero_le_one (by linarith)]
  linarith

/-- Exact oscillation identity `vecOsc hn (zeroRademacherMixtureMeasure n ε)
(zeroRademacherMixtureVec n ε) = 2 * ε` for `2 ≤ n` and `0 ≤ ε < 1`. -/
theorem vecOsc_zeroRademacherMixtureVec_eq {n : ℕ} (hn : 2 ≤ n) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    vecOsc hn (zeroRademacherMixtureMeasure n ε) (zeroRademacherMixtureVec n ε) = 2 * ε := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h1m : 0 < 1 - ε := by linarith
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin n → Bool))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  rw [vecOsc_eq_of_sq_eq_one hn
      ((isIsotropicVec_zeroRademacherMixtureVec n hε0 hε1).2.2.1 ⟨0, by omega⟩),
    integral_bernoulliSwitch_prod_uniformOn n hε0 hε1.le]
  have hfalse : ∀ v : Fin n → Bool,
      |(1 / (n : ℝ)) * (∑ j : Fin n, zeroRademacherMixtureVec n ε j (false, v) ^ 2) - 1| = 1 :=
    fun _ ↦ by simp
  have htrue : ∀ v : Fin n → Bool,
      |(1 / (n : ℝ)) * (∑ j : Fin n, zeroRademacherMixtureVec n ε j (true, v) ^ 2) - 1| =
        ε / (1 - ε) := fun v ↦ by
    have hsq : ∀ j : Fin n, zeroRademacherMixtureVec n ε j (true, v) ^ 2 = 1 / (1 - ε) := fun _ ↦ by
      simp [zeroRademacherMixtureVec_apply, div_pow, Real.sq_sqrt h1m.le]
    simp only [hsq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show (1 / (n : ℝ)) * ((n : ℝ) * (1 / (1 - ε))) - 1 = ε / (1 - ε) by
      field_simp [hn_pos.ne', h1m.ne']; ring, abs_of_nonneg (div_nonneg hε0 h1m.le)]
  rw [integral_congr_ae (Filter.Eventually.of_forall hfalse),
    integral_congr_ae (Filter.Eventually.of_forall htrue),
    integral_const, integral_const, probReal_univ, one_smul, one_smul]
  field_simp [h1m.ne']; ring

/-- **Kolmogorov distance lower bound for the zero–Rademacher mixture**: for every `2 ≤ n`,
`0 < ε < 1`, and `1 ≤ k ≤ n`, the normalized partial sum
`S_k = (∑_{i < k} X_i) / √k` of `zeroRademacherMixtureVec n ε` satisfies
`vecOsc / 4 = ε / 2 ≤ (1 / 2) * P(∑_{i < k} X_i = 0) = (1 / 2) * P(S_k = 0) ≤
  kolmogorovSmirnovDist (Law(S_k)) N(0, 1)`. -/
theorem kolmogorovSmirnovDist_zeroRademacherMixtureVec_ge {n k : ℕ} (hn : 2 ≤ n)
    (hk1 : 1 ≤ k) (hkn : k ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let P := zeroRademacherMixtureMeasure n ε
    let X := zeroRademacherMixtureVec n ε
    let S : Bool × (Fin n → Bool) → ℝ :=
      fun ω ↦ (∑ i : Fin k, X ⟨i.1, by omega⟩ ω) / Real.sqrt (k : ℝ)
    vecOsc hn P X / 4 = ε / 2 ∧
      {ω | S ω = 0} = {ω | ∑ i : Fin k, X ⟨i.1, by omega⟩ ω = 0} ∧
      ε / 2 ≤ (1 / 2 : ℝ) * P.real {ω | S ω = 0} ∧
      (1 / 2 : ℝ) * P.real {ω | S ω = 0} ≤
        kolmogorovSmirnovDist (P.map S) (gaussianReal 0 1) := by
  intro P X S
  have hsqrt_ne : Real.sqrt (k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk1)).ne'
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin n → Bool))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have : IsProbabilityMeasure P := isProbabilityMeasure_zeroRademacherMixtureMeasure n hε0.le hε1.le
  have : IsProbabilityMeasure (P.map S) :=
    (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hosc : vecOsc hn P X / 4 = ε / 2 := by
    dsimp only [P, X]; rw [vecOsc_zeroRademacherMixtureVec_eq hn hε0.le hε1]; ring
  have hset_eq : {ω | S ω = 0} = {ω | ∑ i : Fin k, X ⟨i.1, by omega⟩ ω = 0} := by
    ext ω; simp [S, div_eq_zero_iff, hsqrt_ne]
  have hsub : ({false} : Set Bool) ×ˢ (Set.univ : Set (Fin n → Bool)) ⊆ {ω | S ω = 0} := by
    rintro ⟨b, v⟩ ⟨hb, _⟩; rw [Set.mem_singleton_iff] at hb; subst hb; simp [S, X]
  have hprod_mass : P.real (({false} : Set Bool) ×ˢ (Set.univ : Set (Fin n → Bool))) = ε := by
    dsimp only [P]
    rw [measureReal_def, zeroRademacherMixtureMeasure_def, Measure.prod_prod,
      ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
      bernoulliSwitchMeasure_real_false hε0.le, probReal_univ, mul_one]
  have hmass_ge : ε ≤ P.real {ω | S ω = 0} := hprod_mass ▸ measureReal_mono hsub
  have hmap_zero : (P.map S).real {0} = P.real {ω | S ω = 0} := by
    rw [map_measureReal_apply Measurable.of_discrete (measurableSet_singleton 0)]; rfl
  have hks := measureReal_singleton_le_two_mul_kolmogorovSmirnovDist_of_noAtoms
    (P.map S) (gaussianReal 0 1) 0
  rw [hmap_zero] at hks
  exact ⟨hosc, hset_eq, by linarith, by linarith⟩

/-- **Optimality of the oscillation error term**: for every `2 ≤ n` and `0 < ε ≤ 1 / 2`, there
exists a finite probability space and an exchangeable, isotropic random vector `X` bounded by `√2`
with `vecOsc hn P X = 2 * ε` such that for every `1 ≤ k ≤ n`,
`vecOsc hn P X / 4 ≤ kolmogorovSmirnovDist (Law((X_0 + ⋯ + X_{k-1}) / √k)) N(0, 1)`. -/
theorem exists_oscillation_optimality_vec {n : ℕ} (hn : 2 ≤ n) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Fin n → Ω → ℝ),
      IsExchangeableVec P X ∧ IsIsotropicVec P X ∧ (∀ i ω, |X i ω| ≤ Real.sqrt 2) ∧
        vecOsc hn P X = 2 * ε ∧
        ∀ k : ℕ, 1 ≤ k → (hk : k ≤ n) →
          vecOsc hn P X / 4 ≤ kolmogorovSmirnovDist
            (P.map fun ω ↦ (∑ i : Fin k, X ⟨i.1, by omega⟩ ω) / Real.sqrt (k : ℝ))
            (gaussianReal 0 1) := by
  have hlt1 : ε < 1 := by linarith
  refine ⟨Bool × (Fin n → Bool), inferInstance, zeroRademacherMixtureMeasure n ε,
    isProbabilityMeasure_zeroRademacherMixtureMeasure n hε0.le hlt1.le,
    zeroRademacherMixtureVec n ε, isExchangeableVec_zeroRademacherMixtureVec n ε,
    isIsotropicVec_zeroRademacherMixtureVec n hε0.le hlt1,
    fun i ω ↦ (abs_zeroRademacherMixtureVec_le_sqrt_two n hε1 i ω).2,
    vecOsc_zeroRademacherMixtureVec_eq hn hε0.le hlt1, fun k hk1 hkn ↦ ?_⟩
  obtain ⟨h1, _, h2, h3⟩ := kolmogorovSmirnovDist_zeroRademacherMixtureVec_ge hn hk1 hkn hε0 hlt1
  linarith

end MixtureOptimality

/-! ## Uniform Zero-Sum Rademacher Vector -/

section ZeroSumRademacher

/-- Finset of boolean vectors `x : Fin n → Bool` with balanced coordinates
(`2 * #{i | x i} = n`). -/
def zeroSumBoolFinset (n : ℕ) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun x ↦ (Finset.univ.filter fun i ↦ x i).card * 2 = n
theorem zeroSumBoolFinset_def (n : ℕ) : zeroSumBoolFinset n =
    Finset.univ.filter fun x ↦ (Finset.univ.filter fun i ↦ x i).card * 2 = n := by rfl

lemma sum_radSign_eq_two_mul_card_sub {n : ℕ} (x : Fin n → Bool) :
    ∑ i : Fin n, radSign (x i) = 2 * ((Finset.univ.filter fun i ↦ x i).card : ℝ) - (n : ℝ) := by
  have hpt : ∀ i : Fin n, radSign (x i) = 2 * (if x i = true then (1 : ℝ) else 0) - 1 := fun i ↦ by
    cases x i <;> norm_num
  simp only [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- Membership in `zeroSumBoolFinset n` is equivalent to `∑ i, radSign (x i) = 0`. -/
@[simp] theorem mem_zeroSumBoolFinset_iff_sum_radSign_eq_zero {n : ℕ} {x : Fin n → Bool} :
    x ∈ zeroSumBoolFinset n ↔ ∑ i : Fin n, radSign (x i) = 0 := by
  rw [zeroSumBoolFinset_def, Finset.mem_filter, sum_radSign_eq_two_mul_card_sub]
  simp only [Finset.mem_univ, true_and]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · linarith [show ((Finset.univ.filter fun i ↦ x i).card : ℝ) * 2 = n by exact_mod_cast h]
  · exact_mod_cast (show (((Finset.univ.filter fun i ↦ x i).card * 2 : ℕ) : ℝ) = n by
      push_cast; linarith)

lemma card_filter_card_true_eq (n r : ℕ) :
    (Finset.univ.filter fun x : Fin n → Bool ↦
      (Finset.univ.filter fun i ↦ x i).card = r).card = n.choose r := by
  let toSet : (Fin n → Bool) ≃ Finset (Fin n) :=
    ⟨fun x ↦ Finset.univ.filter fun i ↦ x i, fun s i ↦ decide (i ∈ s),
      fun x ↦ by funext i; simp, fun s ↦ by ext i; simp⟩
  have himg : (Finset.univ.filter fun x : Fin n → Bool ↦ (toSet x).card = r) =
      (Finset.powersetCard r (Finset.univ : Finset (Fin n))).map toSet.symm.toEmbedding := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Finset.mem_powersetCard, Finset.subset_univ, Equiv.coe_toEmbedding]
    exact ⟨fun hx ↦ ⟨toSet x, hx, toSet.symm_apply_apply x⟩,
      fun ⟨s, hs, h⟩ ↦ h ▸ (toSet.apply_symm_apply s).symm ▸ hs⟩
  change (Finset.univ.filter fun x : Fin n → Bool ↦ (toSet x).card = r).card = n.choose r
  rw [himg, Finset.card_map, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- For even `n`, `zeroSumBoolFinset n` has cardinality `n.choose (n / 2)`. -/
theorem card_zeroSumBoolFinset_of_even {n : ℕ} (hn : Even n) :
    (zeroSumBoolFinset n).card = n.choose (n / 2) := by
  obtain ⟨m, rfl⟩ := hn
  rw [zeroSumBoolFinset_def, show (m + m) / 2 = m by omega,
    show (Finset.univ.filter fun x : Fin (m + m) → Bool ↦
        (Finset.univ.filter fun i ↦ x i).card * 2 = m + m) =
      Finset.univ.filter fun x : Fin (m + m) → Bool ↦ (Finset.univ.filter fun i ↦ x i).card = m by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega,
    card_filter_card_true_eq]

lemma zeroSumBoolFinset_nonempty {n : ℕ} (hn : Even n) :
    ((zeroSumBoolFinset n : Set (Fin n → Bool))).Nonempty := by
  rw [Finset.coe_nonempty, ← Finset.card_pos, card_zeroSumBoolFinset_of_even hn]
  exact Nat.choose_pos (Nat.div_le_self n 2)

/-- Uniform probability measure on `zeroSumBoolFinset n`. -/
noncomputable def zeroSumRademacherMeasure (n : ℕ) : Measure (Fin n → Bool) :=
  uniformOn (zeroSumBoolFinset n : Set (Fin n → Bool))
theorem zeroSumRademacherMeasure_def (n : ℕ) :
    zeroSumRademacherMeasure n = uniformOn (zeroSumBoolFinset n : Set (Fin n → Bool)) := by rfl

/-- When `n` is even, `zeroSumRademacherMeasure n` is a probability measure. -/
theorem isProbabilityMeasure_zeroSumRademacherMeasure {n : ℕ} (hn : Even n) :
    IsProbabilityMeasure (zeroSumRademacherMeasure n) :=
  isProbabilityMeasure_uniformOn (Set.toFinite _) (zeroSumBoolFinset_nonempty hn)

/-- Coordinate sign vector `ξ_i(x) = radSign (x i)` on `Fin n → Bool`. -/
def zeroSumRademacherVec (n : ℕ) : Fin n → (Fin n → Bool) → ℝ := fun i x ↦ radSign (x i)
theorem zeroSumRademacherVec_def (n : ℕ) :
    zeroSumRademacherVec n = fun (i : Fin n) (x : Fin n → Bool) ↦ radSign (x i) := by rfl
@[simp, grind =] lemma zeroSumRademacherVec_apply (n : ℕ) (i : Fin n) (x : Fin n → Bool) :
    zeroSumRademacherVec n i x = radSign (x i) := by rfl

lemma measurePreserving_perm_zeroSumRademacherMeasure (n : ℕ) (π : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun x : Fin n → Bool ↦ x ∘ π)
      (zeroSumRademacherMeasure n) (zeroSumRademacherMeasure n) :=
  measurePreserving_uniformOn_equiv (zeroSumBoolFinset n)
    (Equiv.arrowCongr π.symm (Equiv.refl Bool)) fun x ↦ by
      simp only [mem_zeroSumBoolFinset_iff_sum_radSign_eq_zero, Equiv.arrowCongr_apply,
        Equiv.symm_symm, Function.comp_apply, Equiv.refl_apply,
        Equiv.sum_comp π fun i ↦ radSign (x i)]

/-- `zeroSumRademacherVec n` is exchangeable under `zeroSumRademacherMeasure n`. -/
theorem isExchangeableVec_zeroSumRademacherVec (n : ℕ) :
    IsExchangeableVec (zeroSumRademacherMeasure n) (zeroSumRademacherVec n) := by
  rw [isExchangeableVec_iff]; intro π
  change Measure.map ((fun x i ↦ zeroSumRademacherVec n i x) ∘ fun x ↦ x ∘ π) _ = _
  rw [← Measure.map_map Measurable.of_discrete Measurable.of_discrete,
    (measurePreserving_perm_zeroSumRademacherMeasure n π).map_eq]

/-- Each coordinate of `zeroSumRademacherVec n` (`Even n`) has zero expectation. -/
theorem integral_zeroSumRademacherVec_eq_zero {n : ℕ} (hn : Even n) (i : Fin n) :
    ∫ x, zeroSumRademacherVec n i x ∂(zeroSumRademacherMeasure n) = 0 := by
  have := isProbabilityMeasure_zeroSumRademacherMeasure hn
  let negE : (Fin n → Bool) ≃ (Fin n → Bool) :=
    ⟨fun x j ↦ !x j, fun x j ↦ !x j, fun _ ↦ by funext _; simp, fun _ ↦ by funext _; simp⟩
  have hmp : MeasurePreserving negE (zeroSumRademacherMeasure n) (zeroSumRademacherMeasure n) :=
    measurePreserving_uniformOn_equiv (zeroSumBoolFinset n) negE fun x ↦ by
      simp [negE, Finset.sum_neg_distrib]
  have hneg : ∫ x, zeroSumRademacherVec n i (negE x) ∂(zeroSumRademacherMeasure n) =
      ∫ x, zeroSumRademacherVec n i x ∂(zeroSumRademacherMeasure n) :=
    (integral_map Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aestronglyMeasurable).symm.trans (by rw [hmp.map_eq])
  rw [show (fun x ↦ zeroSumRademacherVec n i (negE x)) =
      fun x ↦ -zeroSumRademacherVec n i x from funext fun _ ↦ by simp [negE],
    integral_neg] at hneg; linarith

/-- Each coordinate of `zeroSumRademacherVec n` (`Even n`) has unit second moment. -/
theorem integral_zeroSumRademacherVec_sq {n : ℕ} (hn : Even n) (i : Fin n) :
    ∫ x, zeroSumRademacherVec n i x ^ 2 ∂(zeroSumRademacherMeasure n) = 1 := by
  have := isProbabilityMeasure_zeroSumRademacherMeasure hn; simp [zeroSumRademacherVec_apply]

/-- Distinct coordinates of `zeroSumRademacherVec n` (`Even n`, `2 ≤ n`) have covariance
`-1 / (n - 1)`. -/
theorem integral_zeroSumRademacherVec_mul {n : ℕ} (hn : Even n) (hn2 : 2 ≤ n)
    {i j : Fin n} (hij : i ≠ j) :
    ∫ x, zeroSumRademacherVec n i x * zeroSumRademacherVec n j x ∂(zeroSumRademacherMeasure n) =
      -1 / ((n : ℝ) - 1) := by
  classical
  let μ := zeroSumRademacherMeasure n; let ξ := zeroSumRademacherVec n
  have : IsProbabilityMeasure μ := isProbabilityMeasure_zeroSumRademacherMeasure hn
  let c : ℝ := ∫ x, ξ ⟨0, by omega⟩ x * ξ ⟨1, by omega⟩ x ∂μ
  have hoff : ∀ a b : Fin n, a ≠ b → ∫ x, ξ a x * ξ b x ∂μ = c := fun a b hab ↦
    (((isExchangeableVec_zeroSumRademacherVec n).identDistrib_pair hn2
      (fun _ ↦ Measurable.of_discrete.aemeasurable) hab).comp
      (measurable_fst.mul measurable_snd)).integral_eq
  have hae : ∀ᵐ x ∂μ, (∑ k : Fin n, ξ k x) ^ 2 = 0 :=
    ae_iff.mpr (measure_mono_null (t := ((zeroSumBoolFinset n : Set (Fin n → Bool)))ᶜ)
      (fun x hx hm ↦ hx (by
        change (∑ k : Fin n, radSign (x k)) ^ 2 = 0
        rw [mem_zeroSumBoolFinset_iff_sum_radSign_eq_zero.mp (Finset.mem_coe.mp hm)]; norm_num))
      ((prob_compl_eq_zero_iff (μ := μ) MeasurableSet.of_discrete).mpr
        (uniformOn_self (Set.toFinite _) (zeroSumBoolFinset_nonempty hn))))
  have hexp : (0 : ℝ) = (n : ℝ) + (n : ℝ) * ((n : ℝ) - 1) * c := by
    rw [← (integral_congr_ae hae).trans (by simp : ∫ _x, (0 : ℝ) ∂μ = 0),
      integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
        rw [sq, Finset.sum_mul_sum] : ∀ᵐ x ∂μ, (∑ k, ξ k x) ^ 2 = ∑ a, ∑ b, ξ a x * ξ b x),
      integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
    have hrow : ∀ a ∈ (Finset.univ : Finset (Fin n)),
        (∫ x, ∑ b : Fin n, ξ a x * ξ b x ∂μ) = 1 + ((n : ℝ) - 1) * c := fun a _ ↦ by
      rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ a),
        show ∫ x, ξ a x * ξ a x ∂μ = 1 by
          simpa [ξ, μ, sq] using integral_zeroSumRademacherVec_sq hn a,
        Finset.sum_congr rfl fun b hb ↦ hoff a b (Finset.ne_of_mem_erase hb).symm,
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
    rw [Finset.sum_congr rfl hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]; ring
  have hc_ij := hoff i j hij; dsimp only [ξ, μ] at hc_ij; rw [hc_ij]
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  apply mul_left_cancel₀ (mul_ne_zero (by linarith : (n : ℝ) ≠ 0) (by linarith : (n : ℝ) - 1 ≠ 0))
  rw [show (n : ℝ) * ((n : ℝ) - 1) * (-1 / ((n : ℝ) - 1)) = -(n : ℝ) by
    field_simp [show (n : ℝ) - 1 ≠ 0 by linarith]]; linarith

/-- Partial sum `S_k(x) = ∑_{i < k} radSign (x_i)` of the first `k` coordinates (`k ≤ n`). -/
def zeroSumPartialSum (n k : ℕ) (hkn : k ≤ n) (x : Fin n → Bool) : ℝ :=
  ∑ i : Fin k, radSign (x ⟨i.1, by omega⟩)
theorem zeroSumPartialSum_def (n k : ℕ) (hkn : k ≤ n) (x : Fin n → Bool) :
    zeroSumPartialSum n k hkn x = ∑ i : Fin k, radSign (x ⟨i.1, by omega⟩) := by rfl

/-- Sum `R_k(v) = ∑_{i < k} radSign (v_i)` of `k` independent Rademacher coordinates. -/
def iidRademacherPartialSum (k : ℕ) (v : Fin k → Bool) : ℝ := ∑ i : Fin k, radSign (v i)
theorem iidRademacherPartialSum_def (k : ℕ) (v : Fin k → Bool) :
    iidRademacherPartialSum k v = ∑ i : Fin k, radSign (v i) := by rfl

end ZeroSumRademacher

end Papers.arxiv_2205_00708
