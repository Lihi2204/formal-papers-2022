module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Bobrowski, "Concatenation of dishonest
   Feller processes, exit laws, and limit theorems on graphs", arXiv:2204.09354,
   https://arxiv.org/abs/2204.09354. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Papers.arxiv_2204_09354.AsymptoticSplittable
public import Papers.arxiv_2204_09354.Concatenation

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# An Averaging Principle for Concatenated Feller Processes

Formalizes Section 9.3 (, Theorem `\ref{thm:ap}`, `konkusarchiv.tex`,
ll. 1480–1598) of Adam Bobrowski, *Concatenation of dishonest Feller processes, exit laws, and
limit theorems on graphs*, `arXiv:2204.09354v1`, under standard Lean axioms.

## Formalization Notes

* In `\eqref{nsap:4}` (l. 1581), `(λ - ε A_{0,i})⁻¹` omits the leading factor `ε`
  (`ε (λ - ε A_{0,i})⁻¹ = (λ/ε - A_{0,i})⁻¹`); see `nsap_4_erratum_ne`.
-/

public section
noncomputable section

open Filter MeasureTheory OperatorSemigroup ProbabilityTheory Set TauCeti.Semigroups
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2204_09354

private lemma abs_apply_le_norm {α : Type*} [TopologicalSpace α] [CompactSpace α]
    (f : C(α, ℝ)) (x : α) : |f x| ≤ ‖f‖ := Real.norm_eq_abs _ ▸ f.norm_coe_le_norm x
private lemma abs_pi_le_norm {α : Type*} [Fintype α] (w : α → ℝ) (a : α) : |w a| ≤ ‖w‖ :=
  Real.norm_eq_abs _ ▸ norm_le_pi_norm w a
private lemma measureReal_univ_le_one {α : Type*} [MeasurableSpace α] {ν : Measure α}
    (hν : ν Set.univ ≤ 1) : ν.real Set.univ ≤ 1 := by
  simpa [Measure.real_def] using ENNReal.toReal_mono ENNReal.one_ne_top hν
private lemma sum_sigmaExtend_sigmaMk {ι : Type*} [Fintype ι] (S : ι → Type*)
    [∀ i, TopologicalSpace (S i)] [∀ i, CompactSpace (S i)] (f : ∀ i, C(S i, ℝ))
    (i : ι) (x : S i) : (∑ j : ι, sigmaExtend S j (f j) ⟨i, x⟩) = f i x := by
  rw [Finset.sum_eq_single i (fun _ _ hji ↦ sigmaExtend_apply_ne S _ x hji.symm)
    (fun hi ↦ absurd (Finset.mem_univ i) hi), sigmaExtend_apply_same]

/-! ### 1. Intensity matrix `Q`, flat projection `P`, and limit generator `B` -/

section SetupAndGenerator
variable {ι : Type*} [DecidableEq ι] (S : ι → Type*) [∀ i, MeasurableSpace (S i)]

/-- Intensity matrix `Q` (`\eqref{mequ}`, l. 1531) of the limit finite-state Markov chain. -/
def averagingIntensityMatrix {κ : ι → ℕ} (γ : ι → ℝ) (ρ : (i : ι) → Fin (κ i) → ℝ)
    (μ : (Σ i : ι, Fin (κ i)) → Measure (Σ i, S i)) : Matrix ι ι ℝ :=
  Matrix.of fun i k ↦ if k = i then -γ i
    else γ i * ∑ j : Fin (κ i), ρ i j * (μ ⟨i, j⟩).real (Set.range (Sigma.mk k))
theorem averagingIntensityMatrix_def {κ : ι → ℕ} (γ : ι → ℝ) (ρ : (i : ι) → Fin (κ i) → ℝ)
    (μ : (Σ i : ι, Fin (κ i)) → Measure (Σ i, S i)) : averagingIntensityMatrix S γ ρ μ =
      Matrix.of fun i k ↦ if k = i then -γ i else γ i * ∑ j : Fin (κ i),
        ρ i j * (μ ⟨i, j⟩).real (Set.range (Sigma.mk k)) := by rw [averagingIntensityMatrix]
@[simp] theorem averagingIntensityMatrix_apply {κ : ι → ℕ} (γ : ι → ℝ)
    (ρ : (i : ι) → Fin (κ i) → ℝ) (μ : (Σ i : ι, Fin (κ i)) → Measure (Σ i, S i)) (i k : ι) :
    averagingIntensityMatrix S γ ρ μ i k = if k = i then -γ i
      else γ i * ∑ j : Fin (κ i), ρ i j * (μ ⟨i, j⟩).real (Set.range (Sigma.mk k)) := by
  rw [averagingIntensityMatrix_def]; rfl
theorem averagingIntensityMatrix_diag {κ : ι → ℕ} (γ : ι → ℝ)
    (ρ : (i : ι) → Fin (κ i) → ℝ) (μ : (Σ i : ι, Fin (κ i)) → Measure (Σ i, S i)) (i : ι) :
    averagingIntensityMatrix S γ ρ μ i i = -γ i :=
  (averagingIntensityMatrix_apply S γ ρ μ i i).trans (ite_eq_left_iff.mpr fun h ↦ absurd rfl h)
theorem averagingIntensityMatrix_offDiag {κ : ι → ℕ} (γ : ι → ℝ)
    (ρ : (i : ι) → Fin (κ i) → ℝ) (μ : (Σ i : ι, Fin (κ i)) → Measure (Σ i, S i))
    {i k : ι} (hki : k ≠ i) : averagingIntensityMatrix S γ ρ μ i k =
      γ i * ∑ j : Fin (κ i), ρ i j * (μ ⟨i, j⟩).real (Set.range (Sigma.mk k)) :=
  (averagingIntensityMatrix_apply S γ ρ μ i k).trans (ite_eq_right_iff.mpr fun h ↦ absurd h hki)
end SetupAndGenerator

section FlatProjAndGenerator
variable {ι : Type*} [Fintype ι] (S : ι → Type*) [∀ i, TopologicalSpace (S i)]
  [∀ i, CompactSpace (S i)]

/-- Flat projection `P = ∑ i, sigmaExtend S i ∘ P_i ∘ sigmaRestrict S i` (l. 1540). -/
def averagingFlatProj (P_i : ∀ i : ι, C(S i, ℝ) →L[ℝ] C(S i, ℝ)) :
    C(Σ i, S i, ℝ) →L[ℝ] C(Σ i, S i, ℝ) :=
  ∑ i : ι, (sigmaExtend S i).comp ((P_i i).comp (sigmaRestrict S i))
theorem averagingFlatProj_def (P_i : ∀ i : ι, C(S i, ℝ) →L[ℝ] C(S i, ℝ)) :
    averagingFlatProj S P_i =
      ∑ i : ι, (sigmaExtend S i).comp ((P_i i).comp (sigmaRestrict S i)) := by
  rw [averagingFlatProj]
@[simp] theorem averagingFlatProj_apply (P_i : ∀ i : ι, C(S i, ℝ) →L[ℝ] C(S i, ℝ))
    (g : C(Σ i, S i, ℝ)) : averagingFlatProj S P_i g =
      ∑ i : ι, sigmaExtend S i (P_i i (sigmaRestrict S i g)) := by simp [averagingFlatProj_def]
theorem averagingFlatProj_apply_sigmaMk (P_i : ∀ i : ι, C(S i, ℝ) →L[ℝ] C(S i, ℝ))
    (g : C(Σ j, S j, ℝ)) (i : ι) (x : S i) :
    averagingFlatProj S P_i g ⟨i, x⟩ = P_i i (sigmaRestrict S i g) x := by
  rw [averagingFlatProj_apply, ContinuousMap.coe_sum, Finset.sum_apply, sum_sigmaExtend_sigmaMk]
theorem averagingFlatProj_comp_self (P_i : ∀ i : ι, C(S i, ℝ) →L[ℝ] C(S i, ℝ))
    (hP : ∀ i f, ∃ a : ℝ, P_i i f = a • (1 : C(S i, ℝ))) (hP1 : ∀ i, P_i i 1 = 1) :
    (averagingFlatProj S P_i).comp (averagingFlatProj S P_i) = averagingFlatProj S P_i := by
  ext g ⟨i, x⟩; obtain ⟨a, ha⟩ := hP i (sigmaRestrict S i g)
  simp only [ContinuousLinearMap.comp_apply, averagingFlatProj_apply_sigmaMk]
  rw [show sigmaRestrict S i (averagingFlatProj S P_i g) = P_i i (sigmaRestrict S i g) from
    ContinuousMap.ext fun y ↦ averagingFlatProj_apply_sigmaMk S P_i g i y, ha, map_smul, hP1 i]
private lemma flat_mem_apply_eq_eval [∀ i, Nonempty (S i)]
    (P_i : ∀ i : ι, C(S i, ℝ) →L[ℝ] C(S i, ℝ))
    (hP : ∀ i f, ∃ a : ℝ, P_i i f = a • (1 : C(S i, ℝ)))
    {g : C(Σ i, S i, ℝ)} (hg : g ∈ LinearMap.range (averagingFlatProj S P_i).toLinearMap)
    (i : ι) (x : S i) : g ⟨i, x⟩ = g ⟨i, Classical.arbitrary (S i)⟩ := by
  rcases hg with ⟨f, rfl⟩; obtain ⟨a, ha⟩ := hP i (sigmaRestrict S i f)
  change averagingFlatProj S P_i f ⟨i, x⟩ = averagingFlatProj S P_i f ⟨i, Classical.arbitrary (S i)⟩
  rw [averagingFlatProj_apply_sigmaMk, averagingFlatProj_apply_sigmaMk, ha]; rfl
private lemma sum_sigmaExtend_smul_one_mem_range (P_i : ∀ i : ι, C(S i, ℝ) →L[ℝ] C(S i, ℝ))
    (hP1 : ∀ i, P_i i 1 = 1) (v : ι → ℝ) :
    (∑ i : ι, sigmaExtend S i (v i • (1 : C(S i, ℝ)))) ∈
      LinearMap.range (averagingFlatProj S P_i).toLinearMap := by
  refine ⟨∑ i : ι, sigmaExtend S i (v i • (1 : C(S i, ℝ))), ContinuousMap.ext fun ⟨i, x⟩ ↦ ?_⟩
  change averagingFlatProj S P_i (∑ j : ι, sigmaExtend S j (v j • (1 : C(S j, ℝ)))) ⟨i, x⟩ = _
  rw [averagingFlatProj_apply_sigmaMk, map_sum, Finset.sum_eq_single i
    (fun j _ hji ↦ sigmaRestrict_sigmaExtend_ne S _ hji.symm)
    (fun hi ↦ absurd (Finset.mem_univ i) hi), sigmaRestrict_sigmaExtend_self, map_smul,
    hP1 i, ContinuousMap.coe_sum, Finset.sum_apply, sum_sigmaExtend_sigmaMk]

/-- Isometric equivalence between `range P` and `ι → ℝ` with the max norm (l. 1541). -/
def averagingFlatEquiv [∀ i, Nonempty (S i)] (P_i : ∀ i : ι, C(S i, ℝ) →L[ℝ] C(S i, ℝ))
    (hP : ∀ i f, ∃ a : ℝ, P_i i f = a • (1 : C(S i, ℝ))) (hP1 : ∀ i, P_i i 1 = 1) :
    LinearMap.range (averagingFlatProj S P_i).toLinearMap ≃ₗᵢ[ℝ] (ι → ℝ) where
  toFun u i := (u : C(Σ j, S j, ℝ)) ⟨i, Classical.arbitrary (S i)⟩
  invFun v := ⟨∑ i : ι, sigmaExtend S i (v i • (1 : C(S i, ℝ))),
    sum_sigmaExtend_smul_one_mem_range S P_i hP1 v⟩
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  left_inv u := by
    ext ⟨i, x⟩; simp only [ContinuousMap.coe_sum, Finset.sum_apply, sum_sigmaExtend_sigmaMk]
    simpa using (flat_mem_apply_eq_eval S P_i hP u.2 i x).symm
  right_inv v := by
    ext i; dsimp only; rw [ContinuousMap.coe_sum, Finset.sum_apply, sum_sigmaExtend_sigmaMk]; simp
  norm_map' u := le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr fun i ↦
    abs_apply_le_norm (u : C(Σ j, S j, ℝ)) ⟨i, Classical.arbitrary (S i)⟩)
    ((ContinuousMap.norm_le_iff_abs_le (norm_nonneg _)).mpr fun ⟨i, x⟩ ↦ by
      change |(u : C(Σ j, S j, ℝ)) ⟨i, x⟩| ≤ _; rw [flat_mem_apply_eq_eval S P_i hP u.2 i x]
      exact abs_pi_le_norm (fun j ↦ (u : C(Σ k, S k, ℝ)) ⟨j, Classical.arbitrary (S j)⟩) i)
@[simp] theorem averagingFlatEquiv_apply [∀ i, Nonempty (S i)]
    (P_i : ∀ i : ι, C(S i, ℝ) →L[ℝ] C(S i, ℝ))
    (hP : ∀ i f, ∃ a : ℝ, P_i i f = a • (1 : C(S i, ℝ))) (hP1 : ∀ i, P_i i 1 = 1)
    (u : LinearMap.range (averagingFlatProj S P_i).toLinearMap) (i : ι) :
    averagingFlatEquiv S P_i hP hP1 u i =
      (u : C(Σ j, S j, ℝ)) ⟨i, Classical.arbitrary (S i)⟩ := by rw [averagingFlatEquiv]; rfl
theorem averagingFlatEquiv_proj_apply [∀ i, Nonempty (S i)]
    (P_i : ∀ i : ι, C(S i, ℝ) →L[ℝ] C(S i, ℝ))
    (hP : ∀ i f, ∃ a : ℝ, P_i i f = a • (1 : C(S i, ℝ))) (hP1 : ∀ i, P_i i 1 = 1)
    (g : C(Σ j, S j, ℝ)) (i : ι) :
    averagingFlatEquiv S P_i hP hP1 ⟨averagingFlatProj S P_i g, g, rfl⟩ i =
      projFunctional (P_i i) (sigmaRestrict S i g) := by
  rw [averagingFlatEquiv_apply, averagingFlatProj_apply_sigmaMk, projFunctional_apply]
private def matrixMulVecCLM [DecidableEq ι] (Q : Matrix ι ι ℝ) : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  LinearMap.mkContinuous (Matrix.toLin' Q) (open scoped Matrix.Norms.Operator in ‖Q‖) fun v ↦ by
    open scoped Matrix.Norms.Operator in
    rw [Matrix.toLin'_apply]; exact Matrix.linfty_opNorm_mulVec Q v

/-- Bounded generator `B` on `LinearMap.range (averagingFlatProj S P_i).toLinearMap` (l. 1541). -/
def averagingLimitGenerator [DecidableEq ι] [∀ i, MeasurableSpace (S i)] [∀ i, Nonempty (S i)]
    (P_i : ∀ i : ι, C(S i, ℝ) →L[ℝ] C(S i, ℝ)) (γ : ι → ℝ) {κ : ι → ℕ}
    (ρ : (i : ι) → Fin (κ i) → ℝ) (μ : (Σ i : ι, Fin (κ i)) → Measure (Σ i, S i))
    (hP : ∀ i f, ∃ a : ℝ, P_i i f = a • (1 : C(S i, ℝ))) (hP1 : ∀ i, P_i i 1 = 1) :
    LinearMap.range (averagingFlatProj S P_i).toLinearMap →L[ℝ]
      LinearMap.range (averagingFlatProj S P_i).toLinearMap :=
  let e := (averagingFlatEquiv S P_i hP hP1).toContinuousLinearEquiv
  (e.symm.toContinuousLinearMap).comp
    ((matrixMulVecCLM (averagingIntensityMatrix S γ ρ μ)).comp e.toContinuousLinearMap)
@[simp] theorem averagingFlatEquiv_averagingLimitGenerator [DecidableEq ι]
    [∀ i, MeasurableSpace (S i)] [∀ i, Nonempty (S i)] (P_i : ∀ i : ι, C(S i, ℝ) →L[ℝ] C(S i, ℝ))
    (γ : ι → ℝ) {κ : ι → ℕ} (ρ : (i : ι) → Fin (κ i) → ℝ)
    (μ : (Σ i : ι, Fin (κ i)) → Measure (Σ i, S i))
    (hP : ∀ i f, ∃ a : ℝ, P_i i f = a • (1 : C(S i, ℝ))) (hP1 : ∀ i, P_i i 1 = 1)
    (u : LinearMap.range (averagingFlatProj S P_i).toLinearMap) :
    averagingFlatEquiv S P_i hP hP1 (averagingLimitGenerator S P_i γ ρ μ hP hP1 u) =
      (averagingIntensityMatrix S γ ρ μ).mulVec (averagingFlatEquiv S P_i hP hP1 u) := by
  rw [averagingLimitGenerator]; dsimp only [ContinuousLinearMap.comp_apply]
  exact ((averagingFlatEquiv S P_i hP hP1).apply_symm_apply _).trans rfl
private lemma averagingLimitGenerator_pow_apply [DecidableEq ι] [∀ i, MeasurableSpace (S i)]
    [∀ i, Nonempty (S i)] (P_i : ∀ i : ι, C(S i, ℝ) →L[ℝ] C(S i, ℝ)) (γ : ι → ℝ) {κ : ι → ℕ}
    (ρ : (i : ι) → Fin (κ i) → ℝ) (μ : (Σ i : ι, Fin (κ i)) → Measure (Σ i, S i))
    (hP : ∀ i f, ∃ a : ℝ, P_i i f = a • (1 : C(S i, ℝ))) (hP1 : ∀ i, P_i i 1 = 1) (t : ℝ)
    (n : ℕ) (u : LinearMap.range (averagingFlatProj S P_i).toLinearMap) :
    averagingFlatEquiv S P_i hP hP1 (((t • averagingLimitGenerator S P_i γ ρ μ hP hP1) ^ n) u) =
      ((t • averagingIntensityMatrix S γ ρ μ) ^ n).mulVec
        (averagingFlatEquiv S P_i hP hP1 u) := by
  induction n with
  | zero => simp [Matrix.one_mulVec]
  | succ n ih => rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      smul_apply, map_smul, averagingFlatEquiv_averagingLimitGenerator, ih, ← Matrix.smul_mulVec,
      Matrix.mulVec_mulVec, ← pow_succ']

/-- **Matrix exponential representation of `exp (t • B)` (`\ref{thm:ap}`, l. 1541)**. -/
theorem exp_averagingLimitGenerator_apply [DecidableEq ι] [∀ i, MeasurableSpace (S i)]
    [∀ i, Nonempty (S i)] (P_i : ∀ i : ι, C(S i, ℝ) →L[ℝ] C(S i, ℝ)) (γ : ι → ℝ) {κ : ι → ℕ}
    (ρ : (i : ι) → Fin (κ i) → ℝ) (μ : (Σ i : ι, Fin (κ i)) → Measure (Σ i, S i))
    (hP : ∀ i f, ∃ a : ℝ, P_i i f = a • (1 : C(S i, ℝ))) (hP1 : ∀ i, P_i i 1 = 1)
    (hclosed : IsClosed ((LinearMap.range (averagingFlatProj S P_i).toLinearMap :
      Submodule ℝ C(Σ j, S j, ℝ)) : Set C(Σ j, S j, ℝ))) (t : ℝ) (g : C(Σ j, S j, ℝ)) (i : ι)
    (x : S i) : ((NormedSpace.exp (t • averagingLimitGenerator S P_i γ ρ μ hP hP1)
      ⟨averagingFlatProj S P_i g, g, rfl⟩ :
        LinearMap.range (averagingFlatProj S P_i).toLinearMap) : C(Σ j, S j, ℝ)) ⟨i, x⟩ =
      (NormedSpace.exp (t • averagingIntensityMatrix S γ ρ μ)).mulVec
        (fun k ↦ projFunctional (P_i k) (sigmaRestrict S k g)) i := by
  let E₀ := LinearMap.range (averagingFlatProj S P_i).toLinearMap
  have : CompleteSpace E₀ := hclosed.completeSpace_coe
  let e := averagingFlatEquiv S P_i hP hP1; let B := averagingLimitGenerator S P_i γ ρ μ hP hP1
  let Q := averagingIntensityMatrix S γ ρ μ; let u : E₀ := ⟨averagingFlatProj S P_i g, g, rfl⟩
  let v₀ : ι → ℝ := fun k ↦ projFunctional (P_i k) (sigmaRestrict S k g)
  have he_exp : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹) • (e (((t • B) ^ n) u)))
      (e (NormedSpace.exp (t • B) u)) := by
    simpa only [Function.comp_def, ContinuousLinearMap.apply_apply, smul_apply, map_smul,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe] using
      ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • B)).map
        (ContinuousLinearMap.apply ℝ E₀ u) (ContinuousLinearMap.apply ℝ E₀ u).continuous).map
          e.toContinuousLinearEquiv.toContinuousLinearMap e.toContinuousLinearEquiv.continuous
  have hQ_vec : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹) • (((t • Q) ^ n).mulVec v₀))
      ((NormedSpace.exp (t • Q)).mulVec v₀) := by
    open scoped Matrix.Norms.Operator in
    exact ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • Q)).map
      (⟨⟨fun A ↦ A.mulVec v₀, Matrix.zero_mulVec v₀⟩,
        fun A M ↦ Matrix.add_mulVec A M v₀⟩ : Matrix ι ι ℝ →+ (ι → ℝ))
      (continuous_pi fun a ↦ continuous_finsetSum _ fun b _ ↦
        (continuous_apply_apply a b).mul continuous_const)).congr_fun fun n ↦
          (Matrix.smul_mulVec _ _ _).symm
  simp_rw [show ∀ n : ℕ, ((n.factorial : ℝ)⁻¹) • (e (((t • B) ^ n) u)) =
      ((n.factorial : ℝ)⁻¹) • (((t • Q) ^ n).mulVec v₀) from fun n ↦ by
    rw [averagingLimitGenerator_pow_apply]; congr 2; ext k
    exact averagingFlatEquiv_proj_apply S P_i hP hP1 g k] at he_exp
  exact (averagingFlatEquiv_apply S P_i hP hP1 _ i ▸ flat_mem_apply_eq_eval S P_i hP
    (NormedSpace.exp (t • B) u).2 i x).trans (congrFun (he_exp.unique hQ_vec) i)
end FlatProjAndGenerator

/-! ### 2. Accelerated concatenated resolvent and limit consistency system -/

section AcceleratedConcat
variable {ι : Type*} (S : ι → Type*) [∀ i, TopologicalSpace (S i)] [∀ i, CompactSpace (S i)]

/-- Accelerated component exit law `ℓ_{λ, ε}^{i,j}` (l. 1507). -/
def accelExitLaw {κ : ι → ℕ} (T_eps : (i : ι) → ℝ → ContractionSemigroup C(S i, ℝ))
    (nad_eps : (i : ι) → ℝ → Fin (κ i) → C(S i, ℝ)) (ε : ℝ) (i : ι) (j : Fin (κ i))
    (lam : ℝ) : C(S i, ℝ) :=
  excessiveExitLaw ((T_eps i ε).rescale ε⁻¹.toNNReal).resolventFun (nad_eps i ε j) lam
theorem accelExitLaw_def {κ : ι → ℕ} (T_eps : (i : ι) → ℝ → ContractionSemigroup C(S i, ℝ))
    (nad_eps : (i : ι) → ℝ → Fin (κ i) → C(S i, ℝ)) (ε : ℝ) (i : ι) (j : Fin (κ i))
    (lam : ℝ) : accelExitLaw S T_eps nad_eps ε i j lam =
      excessiveExitLaw ((T_eps i ε).rescale ε⁻¹.toNNReal).resolventFun (nad_eps i ε j) lam := by
  rw [accelExitLaw]

section SigmaHelpers
variable [Finite ι] [∀ i, MeasurableSpace (S i)] [∀ i, OpensMeasurableSpace (S i)]

private lemma abs_integral_sigma_le_norm {ν : Measure (Σ i, S i)} [IsFiniteMeasure ν]
    (hν : ν Set.univ ≤ 1) (f : C(Σ i, S i, ℝ)) : |∫ p, f p ∂ν| ≤ ‖f‖ :=
  ((Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _ (μ := ν)).trans
    ((integral_mono (integrable_continuous_sigma S ν f).norm (integrable_const _) fun p ↦
      f.norm_coe_le_norm p).trans_eq (by rw [integral_const, smul_eq_mul, mul_comm]))).trans
    (mul_le_of_le_one_right (norm_nonneg _) (measureReal_univ_le_one hν))

private lemma integral_sigmaExtend_one_eq_measureReal {ν : Measure (Σ i, S i)} (k : ι) :
    ∫ p, sigmaExtend S k (1 : C(S k, ℝ)) p ∂ν = ν.real (Set.range (Sigma.mk k)) := by
  have : OpensMeasurableSpace (Σ a, S a) := opensMeasurableSpace_sigma S
  rw [show (fun p : Σ a, S a ↦ sigmaExtend S k (1 : C(S k, ℝ)) p) =
      (Set.range (Sigma.mk k : S k → Σ a, S a)).indicator 1 from funext fun ⟨j, x⟩ ↦ by
    by_cases hj : j = k
    · subst hj; simp [sigmaExtend_apply_same]
    · rw [sigmaExtend_apply_ne S _ x hj,
        Set.indicator_of_notMem (by rintro ⟨y, hy⟩; exact hj (congrArg Sigma.fst hy).symm)],
    integral_indicator_one Topology.IsOpenEmbedding.sigmaMk.isOpen_range.measurableSet]

private lemma abs_integral_sigmaExtend_sub_le {ν : Measure (Σ i, S i)} [IsFiniteMeasure ν]
    (hν : ν Set.univ ≤ 1) (k : ι) (f : C(S k, ℝ)) (c : ℝ) :
    |∫ p, sigmaExtend S k f p ∂ν - c * ν.real (Set.range (Sigma.mk k))| ≤
      ‖f - c • (1 : C(S k, ℝ))‖ := by
  rw [show c * ν.real (Set.range (Sigma.mk k)) = ∫ p, sigmaExtend S k (c • (1 : C(S k, ℝ))) p ∂ν
      from by rw [map_smul, ← integral_sigmaExtend_one_eq_measureReal S k,
        ← MeasureTheory.integral_const_mul c]; rfl,
    ← integral_sub (integrable_continuous_sigma S ν _) (integrable_continuous_sigma S ν _),
    show (fun p ↦ sigmaExtend S k f p - sigmaExtend S k (c • (1 : C(S k, ℝ))) p) = fun p ↦
      sigmaExtend S k (f - c • (1 : C(S k, ℝ))) p from funext fun p ↦ by rw [map_sub]; rfl]
  exact (abs_integral_sigma_le_norm S hν _).trans_eq (norm_sigmaExtend S k _)
end SigmaHelpers

variable [Fintype ι] [∀ i, MeasurableSpace (S i)]

/-- Limit consistency operator `N_{λ, 0}` (`\eqref{nsap:2}`, l. 1550). -/
def limitConsistencyOp {κ : ι → ℕ} (γ : ι → ℝ) (ρ : (i : ι) → Fin (κ i) → ℝ)
    (μ : (Σ i : ι, Fin (κ i)) → Measure (Σ i, S i)) [∀ c, IsFiniteMeasure (μ c)] (lam : ℝ) :
    ((Σ i : ι, Fin (κ i)) → ℝ) →L[ℝ] ((Σ i : ι, Fin (κ i)) → ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun w c ↦ ∑ k : ι, ∑ l : Fin (κ k), w ⟨k, l⟩ *
        (ρ k l * γ k / (lam + γ k)) * (μ c).real (Set.range (Sigma.mk k))
      map_add' := fun _ _ ↦ by ext; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by ext; simp [Finset.mul_sum, smul_eq_mul, mul_assoc] }
    ((∑ k : ι, ∑ l : Fin (κ k), |ρ k l * γ k / (lam + γ k)|) *
      ‖fun c : Σ i : ι, Fin (κ i) ↦ (μ c).real Set.univ‖) fun w ↦
    (pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg (Finset.sum_nonneg fun k _ ↦
      Finset.sum_nonneg fun l _ ↦ abs_nonneg _) (norm_nonneg _)) (norm_nonneg w))).mpr fun c ↦ by
    rw [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs]
    have hm (k : ι) : (μ c).real (Set.range (Sigma.mk k)) ≤
        ‖fun d : Σ i : ι, Fin (κ i) ↦ (μ d).real Set.univ‖ :=
      (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans
        (by simpa only [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg] using
          norm_le_pi_norm (fun d : Σ i : ι, Fin (κ i) ↦ (μ d).real Set.univ) c)
    have hle : |∑ k : ι, ∑ l : Fin (κ k), w ⟨k, l⟩ * (ρ k l * γ k / (lam + γ k)) *
        (μ c).real (Set.range (Sigma.mk k))| ≤ ∑ k : ι, ∑ l : Fin (κ k), ‖w‖ *
          |ρ k l * γ k / (lam + γ k)| * ‖fun d : Σ i : ι, Fin (κ i) ↦ (μ d).real Set.univ‖ :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ by
          rw [abs_mul, abs_mul, abs_of_nonneg measureReal_nonneg]
          exact mul_le_mul (mul_le_mul_of_nonneg_right (abs_pi_le_norm w ⟨k, l⟩) (abs_nonneg _))
            (hm k) measureReal_nonneg (mul_nonneg (norm_nonneg w) (abs_nonneg _))))
    exact hle.trans_eq (by simp_rw [← Finset.sum_mul, ← Finset.mul_sum]; ring)

omit [∀ i, TopologicalSpace (S i)] [∀ i, CompactSpace (S i)] in
@[simp] theorem limitConsistencyOp_apply {κ : ι → ℕ} (γ : ι → ℝ) (ρ : (i : ι) → Fin (κ i) → ℝ)
    (μ : (Σ i : ι, Fin (κ i)) → Measure (Σ i, S i)) [∀ c, IsFiniteMeasure (μ c)] (lam : ℝ)
    (w : (Σ i : ι, Fin (κ i)) → ℝ) (c : Σ i : ι, Fin (κ i)) :
    limitConsistencyOp S γ ρ μ lam w c = ∑ k : ι, ∑ l : Fin (κ k),
      w ⟨k, l⟩ * (ρ k l * γ k / (lam + γ k)) * (μ c).real (Set.range (Sigma.mk k)) := by
  rw [limitConsistencyOp]; rfl
variable [∀ i, OpensMeasurableSpace (S i)]

/-- Accelerated concatenated resolvent `R_{λ, ε}^{co}` (`\eqref{nsap:0}`, l. 1523). -/
def accelConcatResolvent {κ : ι → ℕ} (T_eps : (i : ι) → ℝ → ContractionSemigroup C(S i, ℝ))
    (nad_eps : (i : ι) → ℝ → Fin (κ i) → C(S i, ℝ))
    (μ : (Σ i : ι, Fin (κ i)) → Measure (Σ i, S i)) [∀ c, IsFiniteMeasure (μ c)] (ε lam : ℝ) :
    C(Σ i, S i, ℝ) →L[ℝ] C(Σ i, S i, ℝ) :=
  concatResolvent S (fun i ↦ ((T_eps i ε).rescale ε⁻¹.toNNReal).resolventFun)
    (accelExitLaw S T_eps nad_eps ε) μ lam
theorem accelConcatResolvent_def {κ : ι → ℕ}
    (T_eps : (i : ι) → ℝ → ContractionSemigroup C(S i, ℝ))
    (nad_eps : (i : ι) → ℝ → Fin (κ i) → C(S i, ℝ))
    (μ : (Σ i : ι, Fin (κ i)) → Measure (Σ i, S i)) [∀ c, IsFiniteMeasure (μ c)] (ε lam : ℝ) :
    accelConcatResolvent S T_eps nad_eps μ ε lam = concatResolvent S
      (fun i ↦ ((T_eps i ε).rescale ε⁻¹.toNNReal).resolventFun)
      (accelExitLaw S T_eps nad_eps ε) μ lam := by rw [accelConcatResolvent]

/-- For `ε ∈ (0, 1]`, `accelConcatResolvent` is a Feller resolvent and admits a unique Feller
contraction semigroup `T_co ε` on `C(Σ i, S i, ℝ)`. -/
theorem isFellerResolvent_accelConcatResolvent {κ : ι → ℕ}
    (T_eps : (i : ι) → ℝ → ContractionSemigroup C(S i, ℝ))
    (nad_eps : (i : ι) → ℝ → Fin (κ i) → C(S i, ℝ))
    (μ : (Σ i : ι, Fin (κ i)) → Measure (Σ i, S i)) [∀ c, IsFiniteMeasure (μ c)]
    (hμ : ∀ c, μ c Set.univ ≤ 1) {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1)
    (hT : ∀ i, IsFellerSemigroupC (T_eps i ε))
    (hfb : ∀ i, IsFellerBoundaryFamily (T_eps i ε).resolventFun (nad_eps i ε)) :
    IsFellerResolvent (accelConcatResolvent S T_eps nad_eps μ ε) ∧
      ∃! T_co : ContractionSemigroup C(Σ i, S i, ℝ), IsFellerSemigroupC T_co ∧ ∀ lam : ℝ,
        0 < lam → T_co.resolventFun lam = accelConcatResolvent S T_eps nad_eps μ ε lam := by
  have hε_eq : ε⁻¹.toNNReal = ⟨ε⁻¹, inv_nonneg.mpr hε.1.le⟩ :=
    Subtype.ext (Real.coe_toNNReal ε⁻¹ (inv_nonneg.mpr hε.1.le))
  rw [show accelConcatResolvent S T_eps nad_eps μ ε = concatResolvent S
      (fun i ↦ ((T_eps i ε).rescale ε⁻¹.toNNReal).resolventFun)
      (fun i j ↦ excessiveExitLaw ((T_eps i ε).rescale ε⁻¹.toNNReal).resolventFun (nad_eps i ε j))
      μ from funext fun lam ↦ by rw [accelConcatResolvent_def]; rfl]
  refine isFellerResolvent_concatResolvent_of_boundary S (fun i ↦ nad_eps i ε)
    (fun i ↦ isFellerResolvent_rescale (hT i) ε⁻¹.toNNReal) hμ fun i ↦ Or.inr ?_
  rw [hε_eq]; exact (isFellerBoundaryFamily_rescale_inv_iff hε.1).mpr (hfb i)

omit [∀ i, CompactSpace (S i)] in
private lemma sum_measureReal_range_sigmaMk {κ : ι → ℕ}
    (μ : (Σ i : ι, Fin (κ i)) → Measure (Σ i, S i)) [∀ c, IsFiniteMeasure (μ c)]
    (c : Σ i : ι, Fin (κ i)) :
    ∑ k : ι, (μ c).real (Set.range (Sigma.mk k : S k → Σ a, S a)) = (μ c).real Set.univ := by
  have : OpensMeasurableSpace (Σ a, S a) := opensMeasurableSpace_sigma S
  rw [← measureReal_iUnion_fintype (fun _ _ h ↦ Set.disjoint_range_iff.mpr fun _ _ e ↦
        h (congrArg Sigma.fst e))
      (fun k ↦ Topology.IsOpenEmbedding.sigmaMk.isOpen_range.measurableSet),
    Set.iUnion_eq_univ_iff.mpr fun ⟨k, x⟩ ↦ ⟨k, x, rfl⟩]

omit [∀ i, CompactSpace (S i)] in
/-- **Strict contraction `‖N_{λ, 0}‖ < 1`** (l. 1552). -/
theorem norm_limitConsistencyOp_lt_one {κ : ι → ℕ} {γ : ι → ℝ} {ρ : (i : ι) → Fin (κ i) → ℝ}
    {μ : (Σ i : ι, Fin (κ i)) → Measure (Σ i, S i)} [∀ c, IsFiniteMeasure (μ c)]
    (hγ : ∀ k, 0 < γ k) (hρ_nn : ∀ k l, 0 ≤ ρ k l) (hρ_sum : ∀ k, ∑ l : Fin (κ k), ρ k l = 1)
    (hμ : ∀ c, μ c Set.univ ≤ 1) {lam : ℝ} (hlam : 0 < lam) :
    ‖limitConsistencyOp S γ ρ μ lam‖ < 1 := by
  rcases isEmpty_or_nonempty (Σ i : ι, Fin (κ i)) with _ | hNE
  · exact (ContinuousLinearMap.opNorm_le_bound _ le_rfl fun w ↦ by
      rw [Subsingleton.elim w 0, map_zero, norm_zero, mul_zero]).trans_lt zero_lt_one
  · have hι : (Finset.univ : Finset ι).Nonempty := ⟨hNE.some.1, Finset.mem_univ _⟩
    let M : ℝ := Finset.univ.sup' hι fun k : ι ↦ γ k / (lam + γ k)
    have hM_nn : 0 ≤ M := le_trans (div_nonneg (hγ hNE.some.1).le
      (add_pos hlam (hγ hNE.some.1)).le)
      (Finset.le_sup' (fun k : ι ↦ γ k / (lam + γ k)) (Finset.mem_univ hNE.some.1))
    refine (ContinuousLinearMap.opNorm_le_bound _ hM_nn fun w ↦
      (pi_norm_le_iff_of_nonneg (mul_nonneg hM_nn (norm_nonneg w))).mpr fun c ↦ ?_).trans_lt
      ((Finset.sup'_lt_iff hι).mpr fun k _ ↦ (div_lt_one (add_pos hlam (hγ k))).mpr (by linarith))
    rw [limitConsistencyOp_apply, Real.norm_eq_abs]
    have h1 : |∑ k : ι, ∑ l : Fin (κ k), w ⟨k, l⟩ * (ρ k l * γ k / (lam + γ k)) *
        (μ c).real (Set.range (Sigma.mk k))| ≤ ∑ k : ι, ∑ l : Fin (κ k),
          ‖w‖ * (ρ k l * (γ k / (lam + γ k))) * (μ c).real (Set.range (Sigma.mk k)) :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ by
          have hp := div_nonneg (hγ k).le (add_pos hlam (hγ k)).le
          rw [abs_mul, abs_mul, mul_div_assoc (ρ k l) (γ k) (lam + γ k),
            abs_of_nonneg (mul_nonneg (hρ_nn k l) hp), abs_of_nonneg measureReal_nonneg]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (abs_pi_le_norm w ⟨k, l⟩)
            (mul_nonneg (hρ_nn k l) hp)) measureReal_nonneg))
    have h2 : ∑ k : ι, ∑ l : Fin (κ k), ‖w‖ * (ρ k l * (γ k / (lam + γ k))) *
        (μ c).real (Set.range (Sigma.mk k)) = ‖w‖ * ∑ k : ι, (γ k / (lam + γ k)) *
          (μ c).real (Set.range (Sigma.mk k)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp_rw [show ∀ l : Fin (κ k), ‖w‖ * (ρ k l * (γ k / (lam + γ k))) *
          (μ c).real (Set.range (Sigma.mk k)) = ρ k l * (‖w‖ * ((γ k / (lam + γ k)) *
          (μ c).real (Set.range (Sigma.mk k)))) from fun _ ↦ by ring,
        ← Finset.sum_mul, hρ_sum k, one_mul]
    have h3 : ∑ k : ι, (γ k / (lam + γ k)) * (μ c).real (Set.range (Sigma.mk k)) ≤ M := by
      have hterm (k : ι) (hk : k ∈ Finset.univ) :
          (γ k / (lam + γ k)) * (μ c).real (Set.range (Sigma.mk k)) ≤
            M * (μ c).real (Set.range (Sigma.mk k)) :=
        mul_le_mul_of_nonneg_right (Finset.le_sup' (fun j : ι ↦ γ j / (lam + γ j)) hk)
          measureReal_nonneg
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.mul_sum, sum_measureReal_range_sigmaMk]
      exact (mul_le_mul_of_nonneg_left (measureReal_univ_le_one (hμ c)) hM_nn).trans_eq (mul_one M)
    exact (h1.trans_eq h2).trans ((mul_le_mul_of_nonneg_left h3 (norm_nonneg w)).trans_eq
      (mul_comm _ _))

/-- Vector-input limit RHS `v_{λ, 0}(w)` for solving `(λ I - Q) f = w`. -/
def limitConcatRHS_vec {κ : ι → ℕ} (γ : ι → ℝ)
    (μ : (Σ i : ι, Fin (κ i)) → Measure (Σ i, S i)) (lam : ℝ) (w : ι → ℝ)
    (c : Σ i : ι, Fin (κ i)) : ℝ :=
  ∑ k : ι, (μ c).real (Set.range (Sigma.mk k)) * w k / (lam + γ k)
/-- Vector-input limit coefficients `u_{λ, 0}(w) = (I - N_{λ, 0})⁻¹ v_{λ, 0}(w)`. -/
def limitConcatCoeff_vec {κ : ι → ℕ} (γ : ι → ℝ) (ρ : (i : ι) → Fin (κ i) → ℝ)
    (μ : (Σ i : ι, Fin (κ i)) → Measure (Σ i, S i)) [∀ c, IsFiniteMeasure (μ c)] (lam : ℝ)
    (w : ι → ℝ) : (Σ i : ι, Fin (κ i)) → ℝ :=
  Ring.inverse (1 - limitConsistencyOp S γ ρ μ lam) (limitConcatRHS_vec S γ μ lam w)
/-- Vector-input component values `f(i)` of `R_{λ, 0}^{co}` (`\eqref{nsap:3}`, l. 1566). -/
def limitConcatSol_vec {κ : ι → ℕ} (γ : ι → ℝ) (ρ : (i : ι) → Fin (κ i) → ℝ)
    (μ : (Σ i : ι, Fin (κ i)) → Measure (Σ i, S i)) [∀ c, IsFiniteMeasure (μ c)] (lam : ℝ)
    (w : ι → ℝ) (i : ι) : ℝ := w i / (lam + γ i) +
  ∑ j : Fin (κ i), limitConcatCoeff_vec S γ ρ μ lam w ⟨i, j⟩ * (ρ i j * γ i / (lam + γ i))
/-- Limit right-hand side `v_{λ, 0}(g)` (l. 1559). -/
def limitConcatRHS [∀ i, Nonempty (S i)] {κ : ι → ℕ}
    (P_i : ∀ i : ι, C(S i, ℝ) →L[ℝ] C(S i, ℝ)) (γ : ι → ℝ)
    (μ : (Σ i : ι, Fin (κ i)) → Measure (Σ i, S i)) (lam : ℝ) (g : C(Σ i, S i, ℝ)) :
    (Σ i : ι, Fin (κ i)) → ℝ :=
  limitConcatRHS_vec S γ μ lam (fun k ↦ projFunctional (P_i k) (sigmaRestrict S k g))
/-- Limit coefficient vector `u_{λ, 0}(g) = (I - N_{λ, 0})⁻¹ v_{λ, 0}(g)` (l. 1558). -/
def limitConcatCoeff [∀ i, Nonempty (S i)] {κ : ι → ℕ}
    (P_i : ∀ i : ι, C(S i, ℝ) →L[ℝ] C(S i, ℝ)) (γ : ι → ℝ) (ρ : (i : ι) → Fin (κ i) → ℝ)
    (μ : (Σ i : ι, Fin (κ i)) → Measure (Σ i, S i)) [∀ c, IsFiniteMeasure (μ c)] (lam : ℝ)
    (g : C(Σ i, S i, ℝ)) : (Σ i : ι, Fin (κ i)) → ℝ :=
  limitConcatCoeff_vec S γ ρ μ lam (fun k ↦ projFunctional (P_i k) (sigmaRestrict S k g))
/-- Limit concatenated resolvent `R_{λ, 0}^{co} g` (l. 1561). -/
def limitConcatResolvent [∀ i, Nonempty (S i)] {κ : ι → ℕ}
    (P_i : ∀ i : ι, C(S i, ℝ) →L[ℝ] C(S i, ℝ)) (γ : ι → ℝ) (ρ : (i : ι) → Fin (κ i) → ℝ)
    (μ : (Σ i : ι, Fin (κ i)) → Measure (Σ i, S i)) [∀ c, IsFiniteMeasure (μ c)] (lam : ℝ)
    (g : C(Σ i, S i, ℝ)) : C(Σ i, S i, ℝ) :=
  ∑ i : ι, sigmaExtend S i (limitConcatSol_vec S γ ρ μ lam
    (fun k ↦ projFunctional (P_i k) (sigmaRestrict S k g)) i • (1 : C(S i, ℝ)))

/-- **Step 1 (`tendsto_accelConcatResolvent`, ll. 1546–1561)**: as `ε → 0⁺`,
`N_{λ, ε} → N_{λ, 0}`, `(I - N_{λ, ε})⁻¹ → (I - N_{λ, 0})⁻¹`, and
`R_{λ, ε}^{co} g → R_{λ, 0}^{co} g` in `C(Σ i, S i, ℝ)`. -/
theorem tendsto_accelConcatResolvent [∀ i, Nonempty (S i)] {κ : ι → ℕ}
    (T_eps : (i : ι) → ℝ → ContractionSemigroup C(S i, ℝ))
    (nad_eps : (i : ι) → ℝ → Fin (κ i) → C(S i, ℝ))
    (S₀ : (i : ι) → ContractionSemigroup C(S i, ℝ)) (P_i : ∀ i : ι, C(S i, ℝ) →L[ℝ] C(S i, ℝ))
    (γ : ι → ℝ) (ρ : (i : ι) → Fin (κ i) → ℝ)
    (μ : (Σ i : ι, Fin (κ i)) → Measure (Σ i, S i)) [∀ c, IsFiniteMeasure (μ c)]
    (has : ∀ i, IsAsymptoticallySplittable (T_eps i) (nad_eps i) (S₀ i) (P_i i) (γ i) (ρ i))
    (hμ : ∀ c, μ c Set.univ ≤ 1) {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun ε : ℝ ↦ concatConsistencyOp S (accelExitLaw S T_eps nad_eps ε) μ lam)
      (𝓝[>] 0) (𝓝 (limitConsistencyOp S γ ρ μ lam)) ∧
    Tendsto (fun ε : ℝ ↦ concatConsistencyInv S (accelExitLaw S T_eps nad_eps ε) μ lam)
      (𝓝[>] 0) (𝓝 (Ring.inverse (1 - limitConsistencyOp S γ ρ μ lam))) ∧
    ∀ g : C(Σ i, S i, ℝ), Tendsto (fun ε : ℝ ↦ accelConcatResolvent S T_eps nad_eps μ ε lam g)
      (𝓝[>] 0) (𝓝 (limitConcatResolvent S P_i γ ρ μ lam g)) := by
  let N0 := limitConsistencyOp S γ ρ μ lam; let eL := accelExitLaw S T_eps nad_eps
  let r₀ : (b : Σ i : ι, Fin (κ i)) → ℝ := fun b ↦ ρ b.1 b.2 * γ b.1 / (lam + γ b.1)
  have hN_tend : Tendsto (fun ε : ℝ ↦ concatConsistencyOp S (eL ε) μ lam) (𝓝[>] 0) (𝓝 N0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun ε ↦ ContinuousLinearMap.opNorm_le_bound _
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun w ↦ (pi_norm_le_iff_of_nonneg (mul_nonneg
        (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (norm_nonneg w))).mpr fun c ↦ by
      rw [Real.norm_eq_abs, sub_apply, Pi.sub_apply, concatConsistencyOp_apply,
        limitConsistencyOp_apply, ← Fintype.sum_sigma (f := fun b : Σ i : ι, Fin (κ i) ↦
          w b * r₀ b * (μ c).real (Set.range (Sigma.mk b.1))), ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun b _ ↦ ?_).trans_eq
        (Finset.sum_mul _ _ _).symm)
      rw [mul_assoc (w b), ← mul_sub, abs_mul]
      exact (mul_le_mul (abs_pi_le_norm w b) (abs_integral_sigmaExtend_sub_le S (hμ c) b.1
        (eL ε b.1 b.2 lam) (r₀ b)) (abs_nonneg _) (norm_nonneg w)).trans_eq (mul_comm _ _)) (by
      simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ fun b _ ↦
        tendsto_iff_norm_sub_tendsto_zero.mp (by
          simpa only [eL, accelExitLaw_def] using (has b.1).tendsto_excessiveExitLaw b.2 hlam))
  have hinv_tend : Tendsto (fun ε : ℝ ↦ concatConsistencyInv S (eL ε) μ lam) (𝓝[>] 0)
      (𝓝 (Ring.inverse (1 - N0))) := (NormedRing.inverse_continuousAt
    (isUnit_one_sub_of_norm_lt_one (norm_limitConsistencyOp_lt_one S (fun i ↦ (has i).gamma_pos)
      (fun i j ↦ (has i).rho_nonneg j) (fun i ↦ (has i).sum_rho_eq_one) hμ
      hlam)).unit).tendsto.comp (tendsto_const_nhds.sub hN_tend)
  refine ⟨hN_tend, hinv_tend, fun g ↦ ?_⟩
  let R_eps : ℝ → (i : ι) → ℝ → C(S i, ℝ) →L[ℝ] C(S i, ℝ) :=
    fun ε i ↦ ((T_eps i ε).rescale ε⁻¹.toNNReal).resolventFun
  let v₀ := fun k ↦ projFunctional (P_i k) (sigmaRestrict S k g)
  have hdu_tend : Tendsto (fun ε : ℝ ↦ disjointUnionResolvent (R_eps ε) lam g) (𝓝[>] 0)
      (𝓝 (∑ i : ι, sigmaExtend S i ((v₀ i / (lam + γ i)) • (1 : C(S i, ℝ))))) := by
    simp_rw [disjointUnionResolvent_apply]; refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
    rw [show (v₀ i / (lam + γ i)) • (1 : C(S i, ℝ)) = (lam + γ i)⁻¹ • P_i i (sigmaRestrict S i g)
      by rw [(has i).apply_eq_projFunctional_smul_one (sigmaRestrict S i g), smul_smul,
        div_eq_inv_mul]]
    exact (sigmaExtend S i).continuous.continuousAt.tendsto.comp
      ((has i).tendsto_resolventFun_rescale_inv (sigmaRestrict S i g) hlam)
  have hRHS_tend : Tendsto (fun ε : ℝ ↦ concatRHS S (R_eps ε) μ lam g) (𝓝[>] 0)
      (𝓝 (limitConcatRHS S P_i γ μ lam g)) := by
    rw [tendsto_pi_nhds]; intro c; simp_rw [concatRHS_apply, limitConcatRHS, limitConcatRHS_vec]
    rw [← show ∫ p, (∑ k : ι, sigmaExtend S k ((v₀ k / (lam + γ k)) • (1 : C(S k, ℝ)))) p ∂(μ c)
        = ∑ k : ι, (μ c).real (Set.range (Sigma.mk k)) * v₀ k / (lam + γ k) by
      simp_rw [ContinuousMap.coe_sum, Finset.sum_apply, integral_finsetSum Finset.univ fun k _ ↦
        integrable_continuous_sigma S (μ c) _, map_smul, ContinuousMap.smul_apply, smul_eq_mul,
        MeasureTheory.integral_const_mul, integral_sigmaExtend_one_eq_measureReal,
        mul_div_assoc, mul_comm]]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ ‖g‖ * lam⁻¹ + 1)
      (Eventually.of_forall fun _ ↦ (integrable_continuous_sigma S (μ c) _).aestronglyMeasurable)
      ?_ (integrable_const _) (Eventually.of_forall fun p ↦
        ((ContinuousMap.evalCLM ℝ p).continuous.tendsto _).comp hdu_tend)
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε hε; refine Eventually.of_forall fun p ↦ ?_
    have hbd : ‖(lam • disjointUnionResolvent (R_eps ε) lam) g‖ ≤ ‖g‖ :=
      ((lam • disjointUnionResolvent (R_eps ε) lam).le_opNorm g).trans
        (mul_le_of_le_one_left (norm_nonneg g) ((isFellerResolvent_disjointUnionResolvent
          (fun i ↦ isFellerResolvent_rescale ((has i).isFellerSemigroupC hε)
            ε⁻¹.toNNReal)).norm_smul_le_one hlam))
    rw [smul_apply, norm_smul, Real.norm_of_nonneg hlam.le] at hbd
    have hbd' := mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr hlam.le)
    rw [inv_mul_cancel_left₀ hlam.ne', mul_comm] at hbd'
    exact (abs_apply_le_norm _ p).trans (hbd'.trans (le_add_of_nonneg_right zero_le_one))
  have hcoeff_tend : Tendsto (fun ε : ℝ ↦ concatCoeff S (R_eps ε) (eL ε) μ lam g) (𝓝[>] 0)
      (𝓝 (limitConcatCoeff S P_i γ ρ μ lam g)) := by
    simp_rw [concatCoeff_def]
    exact isBoundedBilinearMap_apply.continuous.continuousAt.tendsto.comp
      (hinv_tend.prodMk_nhds hRHS_tend)
  have hsum_tend : Tendsto (fun ε : ℝ ↦ ∑ b : Σ i : ι, Fin (κ i),
      concatCoeff S (R_eps ε) (eL ε) μ lam g b • sigmaExtend S b.1 (eL ε b.1 b.2 lam)) (𝓝[>] 0)
      (𝓝 (∑ i : ι, sigmaExtend S i ((∑ j : Fin (κ i),
        limitConcatCoeff S P_i γ ρ μ lam g ⟨i, j⟩ * r₀ ⟨i, j⟩) • (1 : C(S i, ℝ))))) := by
    rw [← show (∑ b : Σ i : ι, Fin (κ i), limitConcatCoeff S P_i γ ρ μ lam g b •
        sigmaExtend S b.1 (r₀ b • (1 : C(S b.1, ℝ)))) = ∑ i : ι, sigmaExtend S i
          ((∑ j : Fin (κ i), limitConcatCoeff S P_i γ ρ μ lam g ⟨i, j⟩ * r₀ ⟨i, j⟩) •
            (1 : C(S i, ℝ))) by
      simp_rw [Fintype.sum_sigma, Finset.sum_smul, map_sum, ← map_smul, smul_smul]]
    exact tendsto_finsetSum Finset.univ fun b _ ↦ ((continuous_apply b).tendsto _ |>.comp
      hcoeff_tend).smul ((sigmaExtend S b.1).continuous.continuousAt.tendsto.comp (by
        simpa only [eL, accelExitLaw_def] using (has b.1).tendsto_excessiveExitLaw b.2 hlam))
  rw [show limitConcatResolvent S P_i γ ρ μ lam g = (∑ i : ι, sigmaExtend S i
      ((v₀ i / (lam + γ i)) • (1 : C(S i, ℝ)))) + ∑ i : ι, sigmaExtend S i ((∑ j : Fin (κ i),
        limitConcatCoeff S P_i γ ρ μ lam g ⟨i, j⟩ * r₀ ⟨i, j⟩) • (1 : C(S i, ℝ))) by
    simp_rw [limitConcatResolvent, ← Finset.sum_add_distrib, ← map_add, ← add_smul]; rfl]
  exact (hdu_tend.add hsum_tend).congr fun ε ↦ by
    rw [accelConcatResolvent_def, concatResolvent_apply]

omit [∀ i, CompactSpace (S i)] in
private lemma mulVec_limitConcatSol_vec [DecidableEq ι] {κ : ι → ℕ} {γ : ι → ℝ}
    {ρ : (i : ι) → Fin (κ i) → ℝ} {μ : (Σ i : ι, Fin (κ i)) → Measure (Σ i, S i)}
    [∀ c, IsFiniteMeasure (μ c)] (hγ : ∀ k, 0 < γ k) (hρ_nn : ∀ k l, 0 ≤ ρ k l)
    (hρ_sum : ∀ k, ∑ l : Fin (κ k), ρ k l = 1) (hμ : ∀ c, μ c Set.univ ≤ 1)
    (hμ_diag : ∀ i j, μ ⟨i, j⟩ (Set.range (Sigma.mk i)) = 0) {lam : ℝ} (hlam : 0 < lam)
    (w : ι → ℝ) : (lam • (1 : Matrix ι ι ℝ) - averagingIntensityMatrix S γ ρ μ).mulVec
      (limitConcatSol_vec S γ ρ μ lam w) = w := by
  let N0 := limitConsistencyOp S γ ρ μ lam; let u := limitConcatCoeff_vec S γ ρ μ lam w
  let v := limitConcatRHS_vec S γ μ lam w; let f := limitConcatSol_vec S γ ρ μ lam w
  have hu_eq (c) : v c + N0 u c = u c := by
    have h1 := congrArg (fun L ↦ L v c) (Ring.mul_inverse_cancel _
      (isUnit_one_sub_of_norm_lt_one (norm_limitConsistencyOp_lt_one S hγ hρ_nn hρ_sum hμ hlam)))
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, sub_apply,
      ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, Pi.sub_apply] at h1
    change u c - N0 u c = v c at h1; linarith
  ext i; rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i), averagingIntensityMatrix_diag]
  have hrow : ∑ k ∈ Finset.univ.erase i, averagingIntensityMatrix S γ ρ μ i k * f k =
      γ i * ∑ l : Fin (κ i), ρ i l *
        ∑ k : ι, (μ ⟨i, l⟩).real (Set.range (Sigma.mk k)) * f k := by
    have h0 : (γ i * ∑ l : Fin (κ i), ρ i l * (μ ⟨i, l⟩).real (Set.range (Sigma.mk i))) *
        f i = 0 := by
      simp_rw [Measure.real_def, hμ_diag, ENNReal.toReal_zero, mul_zero, Finset.sum_const_zero,
        mul_zero, zero_mul]
    rw [Finset.sum_congr rfl fun k hk ↦ congrArg (· * f k)
        (averagingIntensityMatrix_offDiag S γ ρ μ (Finset.ne_of_mem_erase hk)),
      ← zero_add (∑ k ∈ Finset.univ.erase i, _), ← h0, Finset.add_sum_erase _ (fun k ↦ (γ i *
        ∑ l : Fin (κ i), ρ i l * (μ ⟨i, l⟩).real (Set.range (Sigma.mk k))) * f k)
        (Finset.mem_univ i)]
    simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hinner (l : Fin (κ i)) :
      ∑ k : ι, (μ ⟨i, l⟩).real (Set.range (Sigma.mk k)) * f k = u ⟨i, l⟩ := by
    have h0 := hu_eq ⟨i, l⟩; simp_rw [v, limitConcatRHS_vec, N0, limitConsistencyOp_apply] at h0
    rw [← h0, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [f, limitConcatSol_vec]; rw [mul_add, Finset.mul_sum, mul_div_assoc]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by ring)
  have hf_mul : (lam + γ i) * f i = w i + γ i * ∑ l : Fin (κ i), ρ i l * u ⟨i, l⟩ := by
    have hpos : lam + γ i ≠ 0 := (add_pos hlam (hγ i)).ne'; dsimp [f, limitConcatSol_vec]
    rw [mul_add, mul_div_cancel₀ _ hpos, Finset.mul_sum, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by dsimp [u]; field_simp)
  rw [hrow]; simp_rw [hinner]; linear_combination hf_mul

/-- **Step 2 (`limitConcatResolvent_eq_resolvent_limitGenerator`, ll. 1564–1577)**:
under `\eqref{nsap:-1}`, `limitConcatSol_vec` solves `(λ I - Q) f = (F_i g_i)` and
`limitConcatResolvent` equals `(λ I - B)⁻¹ (P g)` on `range P`. -/
theorem limitConcatResolvent_eq_resolvent_limitGenerator [DecidableEq ι] [∀ i, Nonempty (S i)]
    {κ : ι → ℕ} (P_i : ∀ i : ι, C(S i, ℝ) →L[ℝ] C(S i, ℝ)) (γ : ι → ℝ)
    (ρ : (i : ι) → Fin (κ i) → ℝ) (μ : (Σ i : ι, Fin (κ i)) → Measure (Σ i, S i))
    [∀ c, IsFiniteMeasure (μ c)] (hγ : ∀ k, 0 < γ k) (hρ_nn : ∀ k l, 0 ≤ ρ k l)
    (hρ_sum : ∀ k, ∑ l : Fin (κ k), ρ k l = 1) (hμ : ∀ c, μ c Set.univ ≤ 1)
    (hμ_diag : ∀ i j, μ ⟨i, j⟩ (Set.range (Sigma.mk i)) = 0)
    (hP : ∀ i f, ∃ a : ℝ, P_i i f = a • (1 : C(S i, ℝ))) (hP1 : ∀ i, P_i i 1 = 1)
    {lam : ℝ} (hlam : 0 < lam) :
    let E₀ := LinearMap.range (averagingFlatProj S P_i).toLinearMap
    let B := averagingLimitGenerator S P_i γ ρ μ hP hP1; ∃ R_B : E₀ →L[ℝ] E₀,
      (lam • ContinuousLinearMap.id ℝ E₀ - B).comp R_B = ContinuousLinearMap.id ℝ E₀ ∧
      R_B.comp (lam • ContinuousLinearMap.id ℝ E₀ - B) = ContinuousLinearMap.id ℝ E₀ ∧
      ∀ g : C(Σ i, S i, ℝ), (lam • (1 : Matrix ι ι ℝ) - averagingIntensityMatrix S γ ρ μ).mulVec
          (limitConcatSol_vec S γ ρ μ lam
            (fun k ↦ projFunctional (P_i k) (sigmaRestrict S k g))) =
          (fun i ↦ projFunctional (P_i i) (sigmaRestrict S i g)) ∧
        (R_B ⟨averagingFlatProj S P_i g, g, rfl⟩ : C(Σ i, S i, ℝ)) =
          limitConcatResolvent S P_i γ ρ μ lam g := by
  intro E₀ B; let L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    Matrix.toLin' (lam • (1 : Matrix ι ι ℝ) - averagingIntensityMatrix S γ ρ μ)
  have hsurj : Function.Surjective L := fun w ↦ ⟨limitConcatSol_vec S γ ρ μ lam w, by
    rw [Matrix.toLin'_apply]; exact mulVec_limitConcatSol_vec S hγ hρ_nn hρ_sum hμ hμ_diag hlam w⟩
  let Leq : (ι → ℝ) ≃L[ℝ] (ι → ℝ) := (LinearEquiv.ofBijective L
    ⟨LinearMap.injective_iff_surjective.mpr hsurj, hsurj⟩).toContinuousLinearEquiv
  let e := (averagingFlatEquiv S P_i hP hP1).toContinuousLinearEquiv
  let R_B : E₀ →L[ℝ] E₀ := (e.symm.toContinuousLinearMap).comp
    ((Leq.symm.toContinuousLinearMap).comp e.toContinuousLinearMap)
  have hL_eq (u : E₀) : e ((lam • ContinuousLinearMap.id ℝ E₀ - B) u) = L (e u) := by
    rw [sub_apply, smul_apply, ContinuousLinearMap.id_apply, map_sub, map_smul]
    change lam • (averagingFlatEquiv S P_i hP hP1 u) - averagingFlatEquiv S P_i hP hP1 (B u) = _
    rw [averagingFlatEquiv_averagingLimitGenerator]; ext i
    simp only [L, Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; rfl
  have hleft : R_B.comp (lam • ContinuousLinearMap.id ℝ E₀ - B) = ContinuousLinearMap.id ℝ E₀ :=
    ContinuousLinearMap.ext fun u ↦ e.injective (by
      change e (e.symm (Leq.symm (e ((lam • ContinuousLinearMap.id ℝ E₀ - B) u)))) = e u
      rw [e.apply_symm_apply, hL_eq]; exact Leq.symm_apply_apply (e u))
  refine ⟨R_B, ContinuousLinearMap.ext fun u ↦ e.injective (by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hL_eq]
    change L (e (e.symm (Leq.symm (e u)))) = e u
    rw [e.apply_symm_apply]; exact Leq.apply_symm_apply (e u)), hleft, fun g ↦
    ⟨mulVec_limitConcatSol_vec S hγ hρ_nn hρ_sum hμ hμ_diag hlam _, ?_⟩⟩
  let u_sol : E₀ := ⟨limitConcatResolvent S P_i γ ρ μ lam g,
    sum_sigmaExtend_smul_one_mem_range S P_i hP1 _⟩
  have he_sol : e u_sol = limitConcatSol_vec S γ ρ μ lam
      (fun k ↦ projFunctional (P_i k) (sigmaRestrict S k g)) := by
    ext i; change u_sol.1 ⟨i, Classical.arbitrary (S i)⟩ = _; dsimp [u_sol, limitConcatResolvent]
    rw [ContinuousMap.coe_sum, Finset.sum_apply, sum_sigmaExtend_sigmaMk]; simp
  have hres : (lam • ContinuousLinearMap.id ℝ E₀ - B) u_sol =
      ⟨averagingFlatProj S P_i g, g, rfl⟩ := e.injective (by
    rw [hL_eq, he_sol, Matrix.toLin'_apply,
      mulVec_limitConcatSol_vec S hγ hρ_nn hρ_sum hμ hμ_diag hlam]
    ext k; exact (averagingFlatEquiv_proj_apply S P_i hP hP1 g k).symm)
  rw [← hres]; exact congrArg (fun M : E₀ →L[ℝ] E₀ ↦ (M u_sol : C(Σ i, S i, ℝ))) hleft
end AcceleratedConcat

/-! ### 3. Disjoint-union limit semigroup `S₀^{du}`, Step 3, and `\eqref{nsap:4}` erratum -/

section DisjointUnionSemigroupAndStep3
variable {ι : Type*} [Fintype ι] (S : ι → Type*) [∀ i, TopologicalSpace (S i)]
  [∀ i, CompactSpace (S i)]

/-- Disjoint-union contraction semigroup `S₀^{du}` on `C(Σ i, S i, ℝ)` (l. 1582). -/
def disjointUnionSemigroup (S₀ : ∀ i : ι, ContractionSemigroup C(S i, ℝ)) :
    ContractionSemigroup C(Σ i, S i, ℝ) where
  toFun t := ∑ i : ι, (sigmaExtend S i).comp (((S₀ i) t).comp (sigmaRestrict S i))
  map_zero' := by
    ext f ⟨i, x⟩; simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousMap.coe_sum, ContinuousLinearMap.id_apply, sum_sigmaExtend_sigmaMk]
    rw [← ContractionSemigroup.toStronglyContinuousSemigroup_apply,
      (S₀ i).toStronglyContinuousSemigroup.map_zero]; rfl
  map_add' s t := by
    ext f ⟨i, x⟩; simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousMap.coe_sum, sum_sigmaExtend_sigmaMk]
    rw [show sigmaRestrict S i (∑ j : ι, sigmaExtend S j (S₀ j t (sigmaRestrict S j f))) =
        S₀ i t (sigmaRestrict S i f) by
      rw [map_sum, Finset.sum_eq_single i (fun _ _ hji ↦ sigmaRestrict_sigmaExtend_ne S _ hji.symm)
        (fun hi ↦ absurd (Finset.mem_univ i) hi), sigmaRestrict_sigmaExtend_self]]
    change (S₀ i).toStronglyContinuousSemigroup (s + t) (sigmaRestrict S i f) x = _
    rw [(S₀ i).toStronglyContinuousSemigroup.map_add_apply]; rfl
  continuousAt_zero' f := by
    have h0 (i) : S₀ i 0 (sigmaRestrict S i f) = sigmaRestrict S i f := by
      rw [← ContractionSemigroup.toStronglyContinuousSemigroup_apply,
        (S₀ i).toStronglyContinuousSemigroup.map_zero]; rfl
    have hlim : Tendsto (fun t : ℝ≥0 ↦ ∑ i : ι,
        sigmaExtend S i ((S₀ i t) (sigmaRestrict S i f))) (𝓝 0)
        (𝓝 (∑ i : ι, sigmaExtend S i (sigmaRestrict S i f))) := tendsto_finsetSum Finset.univ
      fun i _ ↦ (sigmaExtend S i).continuous.continuousAt.tendsto.comp (by
        simpa only [ContinuousAt, h0 i, ContractionSemigroup.toStronglyContinuousSemigroup_apply]
          using (S₀ i).continuousAt_zero (sigmaRestrict S i f))
    simpa only [ContinuousAt, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
      h0] using hlim
  contracting t := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    rw [one_mul, ContinuousMap.norm_le_iff_abs_le (norm_nonneg f)]; rintro ⟨i, x⟩
    simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousMap.coe_sum, sum_sigmaExtend_sigmaMk]
    exact ((abs_apply_le_norm _ x).trans (((S₀ i t).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) ((S₀ i).contracting t)))).trans
      ((ContinuousMap.norm_le_iff_abs_le (norm_nonneg f)).mpr fun y ↦ abs_apply_le_norm f ⟨i, y⟩)
@[simp] theorem disjointUnionSemigroup_apply (S₀ : ∀ i : ι, ContractionSemigroup C(S i, ℝ))
    (t : ℝ≥0) (f : C(Σ i, S i, ℝ)) : disjointUnionSemigroup S S₀ t f =
      ∑ i : ι, sigmaExtend S i (S₀ i t (sigmaRestrict S i f)) := by
  change (∑ i : ι, (sigmaExtend S i).comp (((S₀ i) t).comp (sigmaRestrict S i))) f = _
  simp only [sum_apply, ContinuousLinearMap.comp_apply]
theorem disjointUnionSemigroup_realOperator_apply (S₀ : ∀ i : ι, ContractionSemigroup C(S i, ℝ))
    (t : ℝ) (f : C(Σ i, S i, ℝ)) : (disjointUnionSemigroup S S₀).realOperator t f =
      ∑ i : ι, sigmaExtend S i ((S₀ i).realOperator t (sigmaRestrict S i f)) := by
  simp only [StronglyContinuousSemigroup.realOperator_def,
    ContractionSemigroup.toStronglyContinuousSemigroup_apply, disjointUnionSemigroup_apply]

/-- Resolvent of `disjointUnionSemigroup S S₀` equals `disjointUnionResolvent`. -/
theorem resolventFun_disjointUnionSemigroup (S₀ : ∀ i : ι, ContractionSemigroup C(S i, ℝ))
    (lam : ℝ) : (disjointUnionSemigroup S S₀).resolventFun lam =
      disjointUnionResolvent (fun i ↦ (S₀ i).resolventFun) lam := by
  rcases le_or_gt lam 0 with hlam | hlam
  · rw [(disjointUnionSemigroup S S₀).resolventFun_of_nonpos hlam]; ext f ⟨i, x⟩
    simp [disjointUnionResolvent_apply_sigmaMk, (S₀ i).resolventFun_of_nonpos hlam]
  · ext f p; rw [ContractionSemigroup.resolventFun_eq,
      (disjointUnionSemigroup S S₀).toStronglyContinuousSemigroup.resolventFun_apply
        (disjointUnionSemigroup S S₀).hasGrowthBound hlam f,
      disjointUnionResolvent_apply, ContinuousMap.coe_sum, Finset.sum_apply]
    have hint (i) := ((S₀ i).toStronglyContinuousSemigroup.integrableOn_resolvent_integrand
      (S₀ i).hasGrowthBound lam hlam (sigmaRestrict S i f)).integrable
    simp_rw [show ∀ i : ι, sigmaExtend S i ((S₀ i).resolventFun lam (sigmaRestrict S i f)) p =
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) •
          sigmaExtend S i ((S₀ i).realOperator t (sigmaRestrict S i f)) p from fun i ↦ by
      rw [ContractionSemigroup.resolventFun_eq,
        (S₀ i).toStronglyContinuousSemigroup.resolventFun_apply (S₀ i).hasGrowthBound hlam]
      simpa only [ContinuousLinearMap.comp_apply, ContinuousMap.evalCLM_apply, map_smul] using
        (((ContinuousMap.evalCLM ℝ p).comp (sigmaExtend S i)).integral_comp_comm (hint i)).symm]
    rw [← integral_finsetSum Finset.univ fun i _ ↦ by
      simpa only [ContinuousLinearMap.comp_apply, ContinuousMap.evalCLM_apply, map_smul] using
        ((ContinuousMap.evalCLM ℝ p).comp (sigmaExtend S i)).integrable_comp (hint i)]
    have hcomm := (ContinuousMap.evalCLM ℝ p).integral_comp_comm
      ((disjointUnionSemigroup S S₀).toStronglyContinuousSemigroup.integrableOn_resolvent_integrand
        (disjointUnionSemigroup S S₀).hasGrowthBound lam hlam f).integrable
    rw [ContinuousMap.evalCLM_apply] at hcomm; rw [← hcomm]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      simp only [ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply, Finset.smul_sum,
        disjointUnionSemigroup_realOperator_apply, ContinuousMap.coe_sum, Finset.sum_apply]

/-- `disjointUnionSemigroup S S₀` converges to `averagingFlatProj S P_i` as `t → ∞` (l. 1583). -/
theorem tendsto_disjointUnionSemigroup_atTop
    (S₀ : ∀ i : ι, ContractionSemigroup C(S i, ℝ)) (P_i : ∀ i : ι, C(S i, ℝ) →L[ℝ] C(S i, ℝ))
    (hS₀ : ∀ i g, Tendsto (fun t : ℝ ↦ (S₀ i).realOperator t g) atTop (𝓝 (P_i i g)))
    (f : C(Σ i, S i, ℝ)) : Tendsto (fun t : ℝ ↦ (disjointUnionSemigroup S S₀).realOperator t f)
      atTop (𝓝 (averagingFlatProj S P_i f)) := by
  simp_rw [disjointUnionSemigroup_realOperator_apply, averagingFlatProj_apply]
  exact tendsto_finsetSum Finset.univ fun i _ ↦
    (sigmaExtend S i).continuous.continuousAt.tendsto.comp (hS₀ i (sigmaRestrict S i f))

/-- **Step 3 (`tendsto_inv_eps_accelConcatResolvent_div`, ll. 1580–1597)**:
`ε⁻¹ • R_{lam / ε, ε}^{co} g → (S₀^{du}).resolventFun lam g` as `ε → 0⁺`. -/
theorem tendsto_inv_eps_accelConcatResolvent_div [∀ i, MeasurableSpace (S i)]
    [∀ i, OpensMeasurableSpace (S i)] {κ : ι → ℕ}
    (T_eps : (i : ι) → ℝ → ContractionSemigroup C(S i, ℝ))
    (nad_eps : (i : ι) → ℝ → Fin (κ i) → C(S i, ℝ))
    (S₀ : ∀ i : ι, ContractionSemigroup C(S i, ℝ)) (P_i : ∀ i : ι, C(S i, ℝ) →L[ℝ] C(S i, ℝ))
    (γ : ι → ℝ) (ρ : (i : ι) → Fin (κ i) → ℝ)
    (μ : (Σ i : ι, Fin (κ i)) → Measure (Σ i, S i)) [∀ c, IsFiniteMeasure (μ c)]
    (has : ∀ i, IsAsymptoticallySplittable (T_eps i) (nad_eps i) (S₀ i) (P_i i) (γ i) (ρ i))
    (hμ : ∀ c, μ c Set.univ ≤ 1) {lam : ℝ} (hlam : 0 < lam) (g : C(Σ i, S i, ℝ)) :
    Tendsto (fun ε : ℝ ↦ ε⁻¹ • accelConcatResolvent S T_eps nad_eps μ ε (lam / ε) g) (𝓝[>] 0)
      (𝓝 ((disjointUnionSemigroup S S₀).resolventFun lam g)) := by
  rw [resolventFun_disjointUnionSemigroup]; let eL := accelExitLaw S T_eps nad_eps
  let R_eps : ℝ → (i : ι) → ℝ → C(S i, ℝ) →L[ℝ] C(S i, ℝ) :=
    fun ε i ↦ ((T_eps i ε).rescale ε⁻¹.toNNReal).resolventFun
  let coeff := fun ε ↦ concatCoeff S (R_eps ε) (eL ε) μ (lam / ε) g
  have hdu0 : Tendsto (fun ε : ℝ ↦ disjointUnionResolvent (fun i ↦ (T_eps i ε).resolventFun) lam g)
      (𝓝[>] 0) (𝓝 (disjointUnionResolvent (fun i ↦ (S₀ i).resolventFun) lam g)) := by
    simp_rw [disjointUnionResolvent_apply]; exact tendsto_finsetSum Finset.univ fun i _ ↦
      (sigmaExtend S i).continuous.continuousAt.tendsto.comp
        ((has i).tendsto_resolventFun (sigmaRestrict S i g) hlam)
  have hdu_tend : Tendsto (fun ε : ℝ ↦ ε⁻¹ • disjointUnionResolvent (R_eps ε) (lam / ε) g)
      (𝓝[>] 0) (𝓝 (disjointUnionResolvent (fun i ↦ (S₀ i).resolventFun) lam g)) :=
    hdu0.congr' (Eventually.mono self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ by
      dsimp; rw [disjointUnionResolvent_apply, disjointUnionResolvent_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp [R_eps]
      rw [← map_smul, resolventFun_rescale_toNNReal_inv (T_eps i ε) hε (div_pos hlam hε),
        mul_div_cancel₀ lam hε.ne', smul_apply, smul_smul, inv_mul_cancel₀ hε.ne', one_smul])
  have htail : Tendsto (fun ε : ℝ ↦ ∑ b : Σ i : ι, Fin (κ i),
      (ε⁻¹ * coeff ε b) • sigmaExtend S b.1 (eL ε b.1 b.2 (lam / ε))) (𝓝[>] 0) (𝓝 0) := by
    rw [show (0 : C(Σ i, S i, ℝ)) = ∑ _b : Σ i : ι, Fin (κ i), 0 from Finset.sum_const_zero.symm]
    refine tendsto_finsetSum Finset.univ fun b _ ↦ tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (by
        simpa only [mul_zero] using (tendsto_zero_iff_norm_tendsto_zero.mp (by
          simpa only [eL, accelExitLaw_def] using
            (has b.1).tendsto_excessiveExitLaw_div b.2 hlam)).const_mul (lam⁻¹ * ‖g‖)))
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε hε
    have hR := fun i ↦ isFellerResolvent_rescale ((has i).isFellerSemigroupC hε) ε⁻¹.toNNReal
    have hdiv := div_pos hlam hε.1
    have hnorm_res : ‖(lam / ε) • accelConcatResolvent S T_eps nad_eps μ ε (lam / ε) g‖ ≤ ‖g‖ :=
      ((lam / ε) • accelConcatResolvent S T_eps nad_eps μ ε (lam / ε)).le_opNorm g |>.trans
        (mul_le_of_le_one_left (norm_nonneg g) ((isFellerResolvent_accelConcatResolvent S T_eps
          nad_eps μ hμ hε (fun i ↦ (has i).isFellerSemigroupC hε)
          (fun i ↦ (has i).isFellerBoundaryFamily hε)).1.norm_smul_le_one hdiv))
    have hfb' (i) : IsFellerBoundaryFamily (R_eps ε i) (nad_eps i ε) := by
      dsimp [R_eps]; rw [(Subtype.ext (Real.coe_toNNReal ε⁻¹ (inv_nonneg.mpr hε.1.le)) :
        ε⁻¹.toNNReal = ⟨ε⁻¹, inv_nonneg.mpr hε.1.le⟩)]
      exact (isFellerBoundaryFamily_rescale_inv_iff hε.1).mpr ((has i).isFellerBoundaryFamily hε)
    have hbound_c : |(lam / ε) * coeff ε b| ≤ ‖g‖ := by
      dsimp only [coeff]
      rw [← integral_concatResolvent_eq_concatCoeff S hR hμ hdiv
          (fun i j ↦ by simpa only [eL, accelExitLaw_def] using
            ((hfb' i).isExitLaw_excessiveExitLaw (hR i) j).nonneg hdiv)
          (fun i ↦ by simpa only [eL, accelExitLaw_def] using
            (hfb' i).sum_excessiveExitLaw_eq_lifetimeExitLaw _) g b,
        ← accelConcatResolvent_def, ← MeasureTheory.integral_const_mul (lam / ε)]
      exact (abs_integral_sigma_le_norm S (hμ b) _).trans hnorm_res
    rw [norm_smul, Real.norm_eq_abs, norm_sigmaExtend, show ε⁻¹ * coeff ε b =
        lam⁻¹ * ((lam / ε) * coeff ε b) by field_simp [hlam.ne', hε.1.ne'],
      abs_mul, abs_of_nonneg (inv_nonneg.mpr hlam.le)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbound_c
      (inv_nonneg.mpr hlam.le)) (norm_nonneg _)
  simpa only [add_zero] using (hdu_tend.add htail).congr fun ε ↦ by
    rw [accelConcatResolvent_def, concatResolvent_apply, smul_add, Finset.smul_sum]
    congr 1; exact Finset.sum_congr rfl fun b _ ↦ by rw [smul_smul]

/-- **Erratum `\eqref{nsap:4}` (l. 1581)**: for any Feller generator `A₀` on `C(S, ℝ)`,
`g ∈ A₀.domain` with `A₀ g ≠ 0`, `lam > 0`, and `ε ∈ (0, 1)`, `(lam - ε A₀)⁻¹ g` differs from
both `ε • (lam - ε A₀)⁻¹ g` and `(lam - A₀)⁻¹ g`. -/
theorem nsap_4_erratum_ne {S : Type*} [TopologicalSpace S] [CompactSpace S]
    {A₀ : C(S, ℝ) →ₗ.[ℝ] C(S, ℝ)} (hA : IsFellerGeneratorC A₀)
    {g : A₀.domain} (hg : A₀ g ≠ 0) {lam ε : ℝ} (hlam : 0 < lam) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    LinearPMap.resolvent (ε • A₀) lam (g : C(S, ℝ)) ≠
      ε • LinearPMap.resolvent (ε • A₀) lam (g : C(S, ℝ)) ∧
    LinearPMap.resolvent (ε • A₀) lam (g : C(S, ℝ)) ≠
      LinearPMap.resolvent A₀ lam (g : C(S, ℝ)) := by
  obtain ⟨T₀, _, hT₀_gen⟩ := hA.exists_isFellerSemigroupC
  have hmem (mu) (hmu : 0 < mu) : mu ∈ LinearPMap.resolventSet A₀ := hT₀_gen ▸
    T₀.toStronglyContinuousSemigroup.mem_resolventSet_generator T₀.hasGrowthBound hmu
  have hmem_eps := mem_resolventSet_smul_linearPMap A₀ hε.1.ne' (hmem _ (div_pos hlam hε.1))
  let r := LinearPMap.resolvent (ε • A₀) lam (g : C(S, ℝ))
  have hr_dom : r ∈ (ε • A₀).domain := LinearPMap.resolvent_mem_domain hmem_eps (g : C(S, ℝ))
  have hr_eq := LinearPMap.smul_sub_apply_resolvent hmem_eps (g : C(S, ℝ))
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hr0 : r = 0 := (smul_eq_zero.mp (by rw [sub_smul, one_smul, ← h, sub_self])).resolve_left
      (sub_ne_zero.mpr hε.2.ne')
    have hAr0 : (ε • A₀) ⟨r, hr_dom⟩ = 0 := by
      rw [(Subtype.ext hr0 : (⟨r, hr_dom⟩ : (ε • A₀).domain) = 0), LinearPMap.map_zero]
    change lam • r - (ε • A₀) ⟨r, hr_dom⟩ = (g : C(S, ℝ)) at hr_eq
    rw [hAr0, hr0, smul_zero, sub_zero] at hr_eq
    exact hg (by rw [(Subtype.ext hr_eq.symm : g = 0), LinearPMap.map_zero])
  · have hr_eq0 : lam • r - A₀ ⟨r, hr_dom⟩ = (g : C(S, ℝ)) := by
      have h0 := LinearPMap.smul_sub_apply_resolvent (hmem lam hlam) (g : C(S, ℝ))
      rw [congrArg A₀ (Subtype.ext h : (⟨r, hr_dom⟩ : A₀.domain) =
        ⟨LinearPMap.resolvent A₀ lam (g : C(S, ℝ)),
          LinearPMap.resolvent_mem_domain (hmem lam hlam) (g : C(S, ℝ))⟩)]
      dsimp [r]; rw [h]; exact h0
    have hAr0 : A₀ ⟨r, hr_dom⟩ = 0 := (smul_eq_zero.mp (by
      rw [sub_smul, one_smul]; change A₀ ⟨r, hr_dom⟩ - (ε • A₀) ⟨r, hr_dom⟩ = 0
      linear_combination (hr_eq - hr_eq0))).resolve_left (sub_ne_zero.mpr hε.2.ne')
    exact hg (by rw [(Subtype.ext (by rw [← hr_eq0, hAr0, sub_zero]; rfl) :
      g = lam • ⟨r, hr_dom⟩), A₀.map_smul, hAr0, smul_zero])

/-- Explicit `Bool` witness for `nsap_4_erratum_ne` using `boolFlipGenerator`. -/
theorem exists_nsap_4_erratum_boolFlip_witness :
    ∃ (g : boolFlipGenerator.domain), IsFellerGeneratorC boolFlipGenerator ∧
      (∃ h1 : (1 : C(Bool, ℝ)) ∈ boolFlipGenerator.domain, boolFlipGenerator ⟨1, h1⟩ = 0) ∧
      boolFlipGenerator g ≠ 0 ∧
      LinearPMap.resolvent ((1 / 2 : ℝ) • boolFlipGenerator) 1 (g : C(Bool, ℝ)) ≠
        (1 / 2 : ℝ) • LinearPMap.resolvent ((1 / 2 : ℝ) • boolFlipGenerator) 1 (g : C(Bool, ℝ)) ∧
      LinearPMap.resolvent ((1 / 2 : ℝ) • boolFlipGenerator) 1 (g : C(Bool, ℝ)) ≠
        LinearPMap.resolvent boolFlipGenerator 1 (g : C(Bool, ℝ)) := by
  obtain ⟨T₀, hT₀, hgen, _, _⟩ := exists_boolFlip_conservative_fellerSemigroupC
  let g₀ : C(Bool, ℝ) := ⟨fun b ↦ if b then 1 else 0, continuous_of_discreteTopology⟩
  let g : boolFlipGenerator.domain :=
    ⟨g₀, Semigroups.twoStateFlipGenerator_domain ▸ Submodule.mem_top⟩
  have hne0 : boolFlipGenerator g ≠ 0 := fun h ↦ by
    have hv := congrArg (fun f : C(Bool, ℝ) ↦ f true) h
    change Semigroups.twoStateFlipGenerator g true = 0 at hv
    rw [Semigroups.twoStateFlipGenerator_apply] at hv
    simp [g, g₀] at hv
  have hA := hgen ▸ hT₀.isFellerGeneratorC_generator
  have hne := nsap_4_erratum_ne hA hne0 (lam := 1) (ε := 1 / 2) one_pos ⟨by norm_num, by norm_num⟩
  exact ⟨g, hA, ⟨Semigroups.twoStateFlipGenerator_domain ▸ Submodule.mem_top, by
    ext b
    change Semigroups.twoStateFlipGenerator
      ⟨1, Semigroups.twoStateFlipGenerator_domain ▸ Submodule.mem_top⟩ b = 0
    rw [Semigroups.twoStateFlipGenerator_apply]; simp⟩, hne0, hne.1, hne.2⟩
end DisjointUnionSemigroupAndStep3

/-! ### 4. Main averaging theorem (`\ref{thm:ap}`) and joint-hypothesis witness -/

section MainTheoremAndWitness
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ι → Type*)
  [∀ i, TopologicalSpace (S i)] [∀ i, CompactSpace (S i)]
  [∀ i, MeasurableSpace (S i)] [∀ i, OpensMeasurableSpace (S i)] [∀ i, Nonempty (S i)]

/-- **Main Theorem (`\ref{thm:ap}`, `averaging_principle`, ll. 1535–1542)**. -/
theorem averaging_principle {κ : ι → ℕ}
    (T_eps : (i : ι) → ℝ → ContractionSemigroup C(S i, ℝ))
    (nad_eps : (i : ι) → ℝ → Fin (κ i) → C(S i, ℝ))
    (S₀ : (i : ι) → ContractionSemigroup C(S i, ℝ)) (P_i : ∀ i : ι, C(S i, ℝ) →L[ℝ] C(S i, ℝ))
    (γ : ι → ℝ) (ρ : (i : ι) → Fin (κ i) → ℝ)
    (μ : (Σ i : ι, Fin (κ i)) → Measure (Σ i, S i)) [∀ c, IsFiniteMeasure (μ c)]
    (has : ∀ i, IsAsymptoticallySplittable (T_eps i) (nad_eps i) (S₀ i) (P_i i) (γ i) (ρ i))
    (hμ : ∀ c, μ c Set.univ ≤ 1) (hμ_diag : ∀ i j, μ ⟨i, j⟩ (Set.range (Sigma.mk i)) = 0)
    (T_co : ℝ → ContractionSemigroup C(Σ i, S i, ℝ))
    (hT_co : ∀ ε ∈ Set.Ioc (0 : ℝ) 1, ∀ lam > 0,
      (T_co ε).resolventFun lam = accelConcatResolvent S T_eps nad_eps μ ε lam) :
    let P := averagingFlatProj S P_i; let Q := averagingIntensityMatrix S γ ρ μ
    let B := averagingLimitGenerator S P_i γ ρ μ
      (fun i f ↦ (has i).exists_apply_eq_smul_one f) (fun i ↦ (has i).proj_apply_one)
    (∀ t > 0, ∀ g : C(Σ i, S i, ℝ), Tendsto (fun ε : ℝ ↦ (T_co ε).realOperator t g) (𝓝[>] 0)
      (𝓝 ((NormedSpace.exp (t • B) ⟨P g, g, rfl⟩ : LinearMap.range P.toLinearMap) :
        C(Σ i, S i, ℝ)))) ∧
    (∀ (g : C(Σ i, S i, ℝ)) {K : Set ℝ}, K ⊆ Set.Ioi (0 : ℝ) → IsCompact K →
      TendstoUniformlyOn (fun (ε t : ℝ) ↦ (T_co ε).realOperator t g)
        (fun t : ℝ ↦ ((NormedSpace.exp (t • B) ⟨P g, g, rfl⟩ :
          LinearMap.range P.toLinearMap) : C(Σ i, S i, ℝ))) (𝓝[>] 0) K) ∧
    (∀ {g : C(Σ i, S i, ℝ)} (hg : g ∈ LinearMap.range P.toLinearMap) {K : Set ℝ},
      K ⊆ Set.Ici (0 : ℝ) → IsCompact K →
      TendstoUniformlyOn (fun (ε t : ℝ) ↦ (T_co ε).realOperator t g)
        (fun t : ℝ ↦ ((NormedSpace.exp (t • B) ⟨g, hg⟩ :
          LinearMap.range P.toLinearMap) : C(Σ i, S i, ℝ))) (𝓝[>] 0) K) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ (g : C(Σ i, S i, ℝ)) (i : ι) (x : S i),
      ((NormedSpace.exp (t • B) ⟨P g, g, rfl⟩ :
        LinearMap.range P.toLinearMap) : C(Σ j, S j, ℝ)) ⟨i, x⟩ =
        (NormedSpace.exp (t • Q)).mulVec
          (fun k ↦ projFunctional (P_i k) (sigmaRestrict S k g)) i) := by
  intro P Q B; have hP := fun i f ↦ (has i).exists_apply_eq_smul_one f
  have hP1 := fun i ↦ (has i).proj_apply_one
  have hS₀_lim := tendsto_disjointUnionSemigroup_atTop S S₀ P_i
    fun i g ↦ (has i).tendsto_realOperator_limit g
  have hres₀ (f : C(Σ i, S i, ℝ)) : Tendsto (fun ε : ℝ ↦ ε⁻¹ • (T_co ε).resolventFun (1 / ε) f)
      (𝓝[>] 0) (𝓝 ((disjointUnionSemigroup S S₀).resolventFun 1 f)) :=
    (tendsto_inv_eps_accelConcatResolvent_div S T_eps nad_eps S₀ P_i γ ρ μ has hμ one_pos f).congr'
      (Eventually.mono (Ioc_mem_nhdsGT zero_lt_one) fun ε hε ↦ by
        dsimp; rw [hT_co ε hε (1 / ε) (div_pos one_pos hε.1)])
  obtain ⟨R_B, hright, hleft, hsol⟩ := limitConcatResolvent_eq_resolvent_limitGenerator S P_i γ ρ μ
    (fun i ↦ (has i).gamma_pos) (fun i j ↦ (has i).rho_nonneg j) (fun i ↦ (has i).sum_rho_eq_one)
    hμ hμ_diag hP hP1 one_pos
  have hres₁ (f : C(Σ i, S i, ℝ)) : Tendsto (fun ε : ℝ ↦ (T_co ε).resolventFun 1 f) (𝓝[>] 0)
      (𝓝 ((R_B (P.codRestrict (LinearMap.range P.toLinearMap) (fun y ↦ ⟨y, rfl⟩) f) :
        LinearMap.range P.toLinearMap) : C(Σ i, S i, ℝ))) := by
    rw [show (R_B (P.codRestrict (LinearMap.range P.toLinearMap) (fun y ↦ ⟨y, rfl⟩) f) :
      C(Σ i, S i, ℝ)) = limitConcatResolvent S P_i γ ρ μ 1 f from (hsol f).2]
    exact ((tendsto_accelConcatResolvent S T_eps nad_eps S₀ P_i γ ρ μ has hμ one_pos).2.2 f).congr'
      (Eventually.mono (Ioc_mem_nhdsGT zero_lt_one) fun ε hε ↦ by
        dsimp; rw [hT_co ε hε 1 one_pos])
  obtain ⟨hpt, hIoi, hIci⟩ := kurtz_contraction_ofBounded hS₀_lim one_pos hres₀ B R_B one_pos
    hright hleft hres₁
  have hclosed := isClosed_range_limitProjection hS₀_lim
  exact ⟨fun t ht g ↦ hpt t ht g, fun g _ hKpos hK ↦ hIoi g hKpos hK,
    fun {g} hg _ hK0 hK ↦ hIci hg hK0 hK, fun t _ g i x ↦ by
      dsimp [P, Q, B]; exact exp_averagingLimitGenerator_apply S P_i γ ρ μ hP hP1 hclosed t g i x⟩

private def boolDampedSemigroup (S : ContractionSemigroup C(Bool, ℝ)) (a : ℝ≥0) :
    ContractionSemigroup C(Bool, ℝ) where
  toFun t := Real.exp (-(a : ℝ) * (t : ℝ)) • S t
  map_zero' := by ext b; simp [← ContractionSemigroup.toStronglyContinuousSemigroup_apply,
    S.toStronglyContinuousSemigroup.map_zero]
  map_add' s t := by
    ext b; simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousMap.smul_apply,
      smul_eq_mul, map_smul, ← ContractionSemigroup.toStronglyContinuousSemigroup_apply]
    rw [S.toStronglyContinuousSemigroup.map_add_apply, NNReal.coe_add, show Real.exp (-(a : ℝ) *
      ((s : ℝ) + (t : ℝ))) = Real.exp (-(a : ℝ) * s) * Real.exp (-(a : ℝ) * t) by
        rw [← Real.exp_add]; congr 1; ring]; ring
  continuousAt_zero' f := (ContinuousAt.smul ((Real.continuous_exp.comp
    (continuous_const.mul NNReal.continuous_coe)).continuousAt (x := 0))
    (S.continuousAt_zero f)).congr (Eventually.of_forall fun _ ↦ rfl)
  contracting t := by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (neg_mul (a : ℝ) t ▸
      neg_nonpos.mpr (mul_nonneg a.coe_nonneg t.coe_nonneg)))).trans (S.contracting t)
private def boolAvgProj : C(Bool, ℝ) →L[ℝ] C(Bool, ℝ) := LinearMap.mkContinuous
  { toFun := fun f ↦ ((f true + f false) / 2) • (1 : C(Bool, ℝ))
    map_add' := fun _ _ ↦ by ext; simp; ring
    map_smul' := fun _ _ ↦ by ext; simp; ring } 1 fun f ↦ by
  rw [one_mul, ContinuousMap.norm_le_iff_abs_le (norm_nonneg f)]; intro b
  simp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.smul_apply, ContinuousMap.one_apply,
    smul_eq_mul, mul_one, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith [abs_apply_le_norm f true, abs_apply_le_norm f false, abs_add_le (f true) (f false)]
private def boolFlipCLM : C(Bool, ℝ) →L[ℝ] C(Bool, ℝ) := LinearMap.mkContinuous
  { toFun := fun f ↦ ⟨fun b ↦ f (!b) - f b, continuous_of_discreteTopology⟩
    map_add' := fun _ _ ↦ by ext; simp; ring
    map_smul' := fun _ _ ↦ by ext; simp; ring } 2 fun f ↦
  (ContinuousMap.norm_le_iff_abs_le (mul_nonneg (by norm_num) (norm_nonneg f))).mpr fun b ↦
    (abs_sub _ _).trans (by linarith [abs_apply_le_norm f (!b), abs_apply_le_norm f b])

/-- **Non-vacuity witness (`exists_averaging_principle_witness`)**: two-component cyclic
averaging system on `Fin 2 → Bool` (`κ _ = 1`, `μ ⟨0, 0⟩ = δ_{⟨1, true⟩}`,
`μ ⟨1, 0⟩ = δ_{⟨0, false⟩}`) satisfying every hypothesis of `averaging_principle`, with
`Q ≠ 0` and `⊥ < LinearMap.range P.toLinearMap < ⊤`. -/
theorem exists_averaging_principle_witness :
    let S : Fin 2 → Type := fun _ ↦ Bool; let κ : Fin 2 → ℕ := fun _ ↦ 1
    ∃ (T_eps : (i : Fin 2) → ℝ → ContractionSemigroup C(S i, ℝ))
      (nad_eps : (i : Fin 2) → ℝ → Fin (κ i) → C(S i, ℝ))
      (S₀ : (i : Fin 2) → ContractionSemigroup C(S i, ℝ))
      (P_i : ∀ i : Fin 2, C(S i, ℝ) →L[ℝ] C(S i, ℝ)) (γ : Fin 2 → ℝ)
      (ρ : (i : Fin 2) → Fin (κ i) → ℝ)
      (μ : (Σ i : Fin 2, Fin (κ i)) → Measure (Σ i : Fin 2, S i))
      (T_co : ℝ → ContractionSemigroup C(Σ i : Fin 2, S i, ℝ)),
      (∀ i, IsAsymptoticallySplittable (T_eps i) (nad_eps i) (S₀ i) (P_i i) (γ i) (ρ i)) ∧
      (∀ c, IsFiniteMeasure (μ c) ∧ μ c Set.univ ≤ 1) ∧
      (∀ i j, μ ⟨i, j⟩ (Set.range (Sigma.mk i)) = 0) ∧
      (∀ (_hfin : ∀ c, IsFiniteMeasure (μ c)) (ε : ℝ), ε ∈ Set.Ioc (0 : ℝ) 1 → ∀ lam > 0,
        (T_co ε).resolventFun lam = accelConcatResolvent S T_eps nad_eps μ ε lam) ∧
      averagingIntensityMatrix S γ ρ μ ≠ 0 ∧
      ⊥ < LinearMap.range (averagingFlatProj S P_i).toLinearMap ∧
      LinearMap.range (averagingFlatProj S P_i).toLinearMap < ⊤ := by
  intro S κ; obtain ⟨S₀_b, hS₀_feller, hS₀_gen, hS₀_cons, _⟩ :=
    exists_boolFlip_conservative_fellerSemigroupC
  have hS₀_eq : S₀_b.toStronglyContinuousSemigroup =
      StronglyContinuousSemigroup.ofBounded boolFlipCLM :=
    StronglyContinuousSemigroup.eq_of_generator_eq (by
      rw [hS₀_gen, StronglyContinuousSemigroup.ofBounded_generator]
      exact LinearPMap.ext Semigroups.twoStateFlipGenerator_domain fun _ _ _ ↦
        ContinuousMap.ext fun _ ↦ by rw [Semigroups.twoStateFlipGenerator_apply]; rfl)
  have hS₀_real (t : ℝ) (f : C(Bool, ℝ)) (ht : 0 ≤ t) :
      S₀_b.realOperator t f = boolAvgProj f + Real.exp (-2 * t) • (f - boolAvgProj f) := by
    rw [hS₀_eq, StronglyContinuousSemigroup.ofBounded_realOperator_apply_of_nonneg boolFlipCLM ht]
    conv_lhs => rw [(add_sub_cancel (boolAvgProj f) f).symm]
    rw [map_add, ContinuousLinearMap.exp_apply_of_apply_eq_smul (t • boolFlipCLM) (by
        rw [smul_apply, show boolFlipCLM (boolAvgProj f) = 0 by
          ext; simp [boolFlipCLM, boolAvgProj], smul_zero, zero_smul]),
      ← Real.exp_eq_exp_ℝ, Real.exp_zero, one_smul,
      ContinuousLinearMap.exp_apply_of_apply_eq_smul (t • boolFlipCLM) (by
        rw [smul_apply, show boolFlipCLM (f - boolAvgProj f) = (-2 : ℝ) • (f - boolAvgProj f) by
            ext b; cases b <;> simp [boolFlipCLM, boolAvgProj] <;> ring,
          smul_smul, mul_comm t (-2)]), ← Real.exp_eq_exp_ℝ]
  have hS₀_res {mu : ℝ} (hmu : 0 < mu) (f : C(Bool, ℝ)) :
      S₀_b.resolventFun mu f = mu⁻¹ • boolAvgProj f + (mu + 2)⁻¹ • (f - boolAvgProj f) := by
    let R₀ := mu⁻¹ • boolAvgProj f + (mu + 2)⁻¹ • (f - boolAvgProj f)
    have hmem2 : R₀ ∈ boolFlipGenerator.domain :=
      Semigroups.twoStateFlipGenerator_domain ▸ Submodule.mem_top
    have hmem : R₀ ∈ S₀_b.toStronglyContinuousSemigroup.generator.domain := by
      rw [hS₀_gen]; exact hmem2
    have hleft := S₀_b.resolventLeftInv mu hmu ⟨R₀, by
      rwa [← S₀_b.toStronglyContinuousSemigroup.generator_domain]⟩
    rw [show mu • R₀ - S₀_b.toStronglyContinuousSemigroup.generator ⟨R₀, hmem⟩ = f by
      have hgen_eq : S₀_b.toStronglyContinuousSemigroup.generator ⟨R₀, hmem⟩ = boolFlipCLM R₀ := by
        have h1 := (LinearPMap.ext_iff.mp hS₀_gen).2 (x := R₀) (hf := hmem) (hg := hmem2)
        rw [h1]; ext b
        change Semigroups.twoStateFlipGenerator ⟨R₀, hmem2⟩ b = boolFlipCLM R₀ b
        rw [Semigroups.twoStateFlipGenerator_apply]; rfl
      rw [hgen_eq]; have : mu + 2 ≠ 0 := (by linarith)
      ext b; cases b <;> simp [R₀, boolFlipCLM, boolAvgProj] <;> field_simp <;> ring] at hleft
    rw [S₀_b.resolventFun_of_pos hmu, hleft]
  let D : ℝ → ContractionSemigroup C(Bool, ℝ) := fun ε ↦ boolDampedSemigroup S₀_b ε.toNNReal
  let nad_eps : (i : Fin 2) → ℝ → Fin (κ i) → C(S i, ℝ) := fun _ _ _ ↦ 1
  let μ : (Σ i : Fin 2, Fin (κ i)) → Measure (Σ i : Fin 2, S i) := fun c ↦
    if c.1 = 0 then Measure.dirac ⟨1, true⟩ else Measure.dirac ⟨0, false⟩
  have hP1 : boolAvgProj (1 : C(Bool, ℝ)) = 1 := by ext; simp [boolAvgProj]
  have hT_res {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 < lam) (f : C(Bool, ℝ)) :
      (D ε).resolventFun lam f =
        (lam + ε)⁻¹ • boolAvgProj f + (lam + ε + 2)⁻¹ • (f - boolAvgProj f) := by
    have hlamε := add_pos hlam hε; rw [ContractionSemigroup.resolventFun_eq,
      (D ε).toStronglyContinuousSemigroup.resolventFun_apply (D ε).hasGrowthBound hlam f,
      ← hS₀_res hlamε f, ContractionSemigroup.resolventFun_eq,
      S₀_b.toStronglyContinuousSemigroup.resolventFun_apply S₀_b.hasGrowthBound hlamε f]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    simp only [StronglyContinuousSemigroup.realOperator_def,
      ContractionSemigroup.toStronglyContinuousSemigroup_apply, D, boolDampedSemigroup]
    change Real.exp (-(lam * t)) • (Real.exp (-(ε.toNNReal : ℝ) * (t.toNNReal : ℝ)) •
        S₀_b t.toNNReal f) = Real.exp (-((lam + ε) * t)) • S₀_b t.toNNReal f
    rw [Real.coe_toNNReal t ht.le, Real.coe_toNNReal ε hε.le, smul_smul, ← Real.exp_add]; congr 2
    ring
  have has : ∀ i : Fin 2, IsAsymptoticallySplittable
      (fun ε ↦ D ε) (nad_eps i) S₀_b boolAvgProj 1 (fun _ ↦ 1) := fun _ ↦ by
    have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds continuous_id.continuousAt
    have hTf (ε) : IsFellerSemigroupC (D ε) := isFellerSemigroupC_iff.mpr fun t f hf ↦
      ContinuousMap.zero_le_iff.mpr fun b ↦
        mul_nonneg (Real.exp_pos _).le ((hS₀_feller.isNonnegativeOp t).apply_apply_nonneg hf b)
    rw [isAsymptoticallySplittable_iff]
    refine ⟨fun ε hε ↦ ⟨hTf ε, ?_⟩, fun _ ↦ by simp [nad_eps], fun f lam hlam ↦ ?_,
      ⟨hS₀_feller, hS₀_cons, fun f ↦ ?_, fun f ↦ ⟨(f true + f false) / 2, rfl⟩⟩,
      ⟨one_pos, fun f lam hlam ↦ ?_⟩⟩
    · have hT1 {mu : ℝ} (hmu : 0 < mu) : (D ε).resolventFun mu 1 = (mu + ε)⁻¹ • (1 : C(Bool, ℝ)) :=
        by rw [hT_res hε.1 hmu 1, hP1, sub_self, smul_zero, add_zero]
      refine ⟨fun f ⟨lam, hlam, hf⟩ ↦ by_contra fun hne ↦ ?_, fun _ ↦ isExcessive_iff.mpr
        ⟨ContinuousMap.zero_le_iff.mpr fun _ ↦ zero_le_one, le_rfl, fun lam hlam ↦ by
          rw [hT1 hlam, smul_smul]; exact ContinuousMap.le_def.mpr fun _ ↦ by
            simp only [ContinuousMap.smul_apply, ContinuousMap.one_apply, smul_eq_mul, mul_one,
              nad_eps]; rw [← div_eq_mul_inv, div_le_one (add_pos hlam hε.1)]; linarith [hε.1]⟩,
        fun _ ↦ ⟨1, one_pos, fun heq ↦ by
          have hv := congrArg (fun g : C(Bool, ℝ) ↦ g true) heq; rw [one_smul, hT1 one_pos] at hv
          simp only [ContinuousMap.smul_apply, ContinuousMap.one_apply, smul_eq_mul, mul_one,
            nad_eps] at hv; have h1ε := congrArg ((1 + ε) * ·) hv
          rw [mul_inv_cancel₀ (by linarith [hε.1]), mul_one] at h1ε; linarith [hε.1]⟩,
        by simp [nad_eps]⟩
      have hnorm : ‖lam • (D ε).resolventFun lam‖ = lam * (lam + ε)⁻¹ := by
        rw [((IsFellerResolvent.of_semigroup (hTf ε)).isNonnegativeOp_smul
            hlam).opNorm_eq_norm_apply_one, smul_apply, hT1 hlam, smul_smul, norm_smul,
          Real.norm_of_nonneg (mul_nonneg hlam.le (inv_nonneg.mpr (add_pos hlam hε.1).le)),
          le_antisymm ContinuousMap.norm_one_le (by simp), mul_one]
      have hle : ‖f‖ ≤ (lam * (lam + ε)⁻¹) * ‖f‖ := by
        simpa only [smul_apply, hf, hnorm] using (lam • (D ε).resolventFun lam).le_opNorm f
      have hlt : lam * (lam + ε)⁻¹ < 1 :=
        div_eq_mul_inv lam _ ▸ (div_lt_one (add_pos hlam hε.1)).mpr (by linarith [hε.1])
      nlinarith [norm_pos_iff.mpr hne]
    · rw [hS₀_res hlam f]; exact (((by simpa only [add_zero] using
        (tendsto_const_nhds.add hid).inv₀ (by linarith) :
          Tendsto (fun ε : ℝ ↦ (lam + ε)⁻¹) _ _).smul_const (boolAvgProj f)).add
        ((by simpa only [add_zero] using ((tendsto_const_nhds.add hid).add
          tendsto_const_nhds).inv₀ (by linarith) :
          Tendsto (fun ε : ℝ ↦ (lam + ε + 2)⁻¹) _ _).smul_const (f - boolAvgProj f))).congr'
        (Eventually.mono self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ (hT_res hε hlam f).symm)
    · have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-2 * t)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, neg_mul, id_eq] using
          Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (by norm_num))
      simpa only [zero_smul, add_zero] using (tendsto_const_nhds.add (hexp.smul_const
        (f - boolAvgProj f))).congr' (Eventually.mono (eventually_ge_atTop (0 : ℝ)) fun t ht0 ↦
          (hS₀_real t f ht0).symm)
    · have h2 : Tendsto (fun ε : ℝ ↦ ε * (ε * lam + ε + 2)⁻¹) (𝓝[>] 0) (𝓝 0) := by
        simpa only [zero_mul, zero_add] using
          hid.mul ((((hid.mul_const lam).add hid).add tendsto_const_nhds).inv₀ (by norm_num))
      simpa only [zero_smul, add_zero] using (tendsto_const_nhds.add (h2.smul_const
        (f - boolAvgProj f))).congr' (Eventually.mono (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))
          fun ε (hε : 0 < ε) ↦ by
            rw [hT_res hε (mul_pos hε hlam) f, smul_add, smul_smul, smul_smul]; congr 1; congr 1
            have := hε.ne'; have : lam + 1 ≠ 0 := (by linarith)
            have : ε * lam + ε ≠ 0 := (by nlinarith); field_simp)
  have hμ_le (c) : μ c Set.univ ≤ 1 := by dsimp [μ]; split_ifs <;> simp
  have hT_ex (ε : ℝ) : ∃ T : ContractionSemigroup C(Σ i : Fin 2, S i, ℝ),
      ε ∈ Set.Ioc (0 : ℝ) 1 → ∀ lam > 0,
        T.resolventFun lam = accelConcatResolvent S (fun _ ↦ D) nad_eps μ ε lam := by
    by_cases hε : ε ∈ Set.Ioc (0 : ℝ) 1
    · obtain ⟨T, ⟨_, hT⟩, _⟩ := (isFellerResolvent_accelConcatResolvent S (fun _ ↦ D) nad_eps μ
        hμ_le hε (fun i ↦ (has i).isFellerSemigroupC hε)
        (fun i ↦ (has i).isFellerBoundaryFamily hε)).2; exact ⟨T, fun _ ↦ hT⟩
    · exact ⟨ContractionSemigroup.id _, fun h ↦ absurd h hε⟩
  refine ⟨fun _ ↦ D, nad_eps, fun _ ↦ S₀_b, fun _ ↦ boolAvgProj, fun _ ↦ 1, fun _ _ ↦ 1, μ,
    fun ε ↦ Classical.choose (hT_ex ε), has, fun c ↦ ⟨by dsimp [μ]; split_ifs <;> infer_instance,
      hμ_le c⟩, fun i j ↦ by
      have : OpensMeasurableSpace (Σ a : Fin 2, S a) := opensMeasurableSpace_sigma S
      fin_cases i <;> simp [μ], fun _ ε hε lam hl ↦ Classical.choose_spec (hT_ex ε) hε lam hl,
    fun h ↦ by simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h, ?_, ?_⟩
  · rw [bot_lt_iff_ne_bot, Submodule.ne_bot_iff]; exact ⟨1, ⟨1, by ext ⟨i, x⟩; simp [hP1]⟩,
      fun h0 ↦ by simpa using congrArg (fun g : C(Σ i : Fin 2, S i, ℝ) ↦ g ⟨0, true⟩) h0⟩
  · rw [lt_top_iff_ne_top]; intro heq; let g₀ : C(Σ i : Fin 2, S i, ℝ) :=
      ⟨fun p ↦ if p.2 then 1 else 0, continuous_of_discreteTopology⟩
    obtain ⟨f, hf⟩ := (heq ▸ Submodule.mem_top :
      g₀ ∈ LinearMap.range (averagingFlatProj S (fun _ ↦ boolAvgProj)).toLinearMap)
    have ht := congrArg (fun g : C(Σ i : Fin 2, S i, ℝ) ↦ g ⟨0, true⟩) hf
    have hf' := congrArg (fun g : C(Σ i : Fin 2, S i, ℝ) ↦ g ⟨0, false⟩) hf
    simp [g₀, boolAvgProj] at ht hf'; linarith
end MainTheoremAndWitness
end Papers.arxiv_2204_09354
end
