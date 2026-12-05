module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rémi Abgrall, Pratik Rai, Florent Renac, "A
   discontinuous Galerkin spectral element method for a nonconservative compressible
   multicomponent flow model", arXiv:2203.11184, https://arxiv.org/abs/2203.11184, DOI:
   https://doi.org/10.1016/j.jcp.2022.111693. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_11184.HLLCSolver
public import Papers.arxiv_2203_11184.SemiDiscreteDGSEM

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.2: Joint Non-Vacuity Witnesses for Semi-Discrete Derivative Theorems

Formalization of `P = 2`, `d = 2` joint-hypothesis non-vacuity witnesses under standard Lean
axioms for `thm_dgsem_high_order_accuracy_pde` (Theorem 3.1 (i)) and
`thm_dgsem_cell_averaged_scheme_hasDerivAt` (Theorem 3.1 (iii), eq. (36)) from Abgrall, Rai,
Renac (`arXiv:2203.11184`).
-/

public section

namespace Papers.arxiv_2203_11184

noncomputable section

open Filter Topology NumericalAnalysis.SummationByParts
open scoped ContDiff Matrix Matrix.Norms.Elementwise

/-! ### Curvilinear Map and Regularity Helpers -/

private def curvTilde (p : ℝ × ℝ) : Fin 2 → ℝ := ![p.1 + (1 / 8 : ℝ) * p.2 ^ 2, p.2]

private def curvMap (hStep : ℝ) (ξη : ℝ × ℝ) : Fin 2 → ℝ :=
  ![hStep * ξη.1 + hStep ^ 2 * (1 / 8 : ℝ) * ξη.2 ^ 2, hStep * ξη.2]

private lemma curvMap_eq_curvTilde_smul (hStep : ℝ) (ξη : ℝ × ℝ) :
    curvMap hStep ξη = curvTilde (hStep • ξη) := by
  ext i; fin_cases i
  · simp [curvMap, curvTilde]; ring
  · simp [curvMap, curvTilde]

private lemma contDiff_curvTilde : ContDiff ℝ (⊤ : WithTop ℕ∞) curvTilde := by
  refine contDiff_pi.mpr fun i => ?_; fin_cases i
  · change ContDiff ℝ (⊤ : WithTop ℕ∞) (fun p : ℝ × ℝ => p.1 + (1 / 8 : ℝ) * p.2 ^ 2); fun_prop
  · change ContDiff ℝ (⊤ : WithTop ℕ∞) (fun p : ℝ × ℝ => p.2); fun_prop

private lemma contDiff_curvMap (hStep : ℝ) : ContDiff ℝ (⊤ : WithTop ℕ∞) (curvMap hStep) := by
  rw [show curvMap hStep = curvTilde ∘ (hStep • ContinuousLinearMap.id ℝ (ℝ × ℝ)) from
    funext fun ξη => curvMap_eq_curvTilde_smul hStep ξη]
  exact contDiff_curvTilde.comp (hStep • ContinuousLinearMap.id ℝ (ℝ × ℝ)).contDiff

private lemma fderiv_curvMap (hStep ξ η : ℝ) :
    fderiv ℝ (curvMap hStep) (ξ, η) = ContinuousLinearMap.pi
      ![hStep • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (hStep ^ 2 * (1 / 4 : ℝ) * η) • ContinuousLinearMap.snd ℝ ℝ ℝ,
        hStep • ContinuousLinearMap.snd ℝ ℝ ℝ] := by
  refine (hasFDerivAt_pi.mpr fun i => ?_).fderiv; fin_cases i
  · have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (ξ, η))).const_mul hStep
    have h2 := ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (ξ, η))).pow 2).const_mul
      (hStep ^ 2 * (1 / 8 : ℝ))
    refine (h1.add h2).congr_fderiv (ContinuousLinearMap.ext fun p => ?_)
    simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', add_apply, smul_apply,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    change hStep * p.1 + hStep ^ 2 * (1 / 8 : ℝ) * (2 * η ^ (2 - 1) * p.2) =
      hStep * p.1 + hStep ^ 2 * (1 / 4 : ℝ) * η * p.2; ring
  · exact (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (ξ, η))).const_mul hStep

private lemma curvMap_jacDet (hStep ξ η : ℝ) : jacDet (curvMap hStep) (ξ, η) = hStep ^ 2 := by
  rw [jacDet_apply, fderiv_curvMap]; simp [ContinuousLinearMap.pi_apply]; ring

private lemma curvMap_covMetricXi (hStep ξ η : ℝ) :
    covMetricXi (curvMap hStep) (ξ, η) = ![hStep, -(hStep ^ 2 * (1 / 4 : ℝ) * η)] := by
  rw [covMetricXi_apply, fderiv_curvMap]
  ext i; fin_cases i <;> simp [ContinuousLinearMap.pi_apply]

private lemma curvMap_covMetricEta (hStep ξ η : ℝ) :
    covMetricEta (curvMap hStep) (ξ, η) = ![0, hStep] := by
  rw [covMetricEta_apply, fderiv_curvMap]
  ext i; fin_cases i <;> simp [ContinuousLinearMap.pi_apply]

private lemma curvTilde_iteratedFDeriv_bound :
    ∃ C_x ≥ 0, ∀ p ∈ Metric.closedBall (0 : ℝ × ℝ) 1, ∀ r : ℕ, r ≤ 4 →
      ‖iteratedFDeriv ℝ r curvTilde p‖ ≤ C_x := by
  have hEx : ∀ r : Fin 5, ∃ B ≥ 0, ∀ p ∈ Metric.closedBall (0 : ℝ × ℝ) 1,
      ‖iteratedFDeriv ℝ r.1 curvTilde p‖ ≤ B := fun r => by
    obtain ⟨B₀, hB₀⟩ := (isCompact_closedBall (0 : ℝ × ℝ) 1).exists_bound_of_continuousOn
      (contDiff_curvTilde.continuous_iteratedFDeriv (m := r.1) le_top).continuousOn
    exact ⟨max 0 B₀, le_max_left 0 B₀, fun p hp => (hB₀ p hp).trans (le_max_right 0 B₀)⟩
  let B : Fin 5 → ℝ := fun r => Classical.choose (hEx r)
  refine ⟨∑ r : Fin 5, B r, Finset.sum_nonneg fun r _ => (Classical.choose_spec (hEx r)).1,
    fun p hp r hr => ((Classical.choose_spec (hEx ⟨r, Nat.lt_succ_of_le hr⟩)).2 p hp).trans
      (Finset.single_le_sum (fun j _ => (Classical.choose_spec (hEx j)).1)
        (Finset.mem_univ (⟨r, Nat.lt_succ_of_le hr⟩ : Fin 5)))⟩

private lemma curvMap_geom_bound {C_x : ℝ}
    (hBound : ∀ p ∈ Metric.closedBall (0 : ℝ × ℝ) 1, ∀ r : ℕ, r ≤ 4 →
      ‖iteratedFDeriv ℝ r curvTilde p‖ ≤ C_x)
    {hStep : ℝ} (hh0 : 0 < hStep) (hh4 : hStep ≤ 1 / 4)
    {ξη : ℝ × ℝ} (hξη : ξη ∈ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) :
    curvMap hStep ξη ∈ Metric.closedBall (0 : Fin 2 → ℝ) (1 / 2) ∧
      ∀ r : ℕ, 1 ≤ r → r ≤ 4 → ‖iteratedFDeriv ℝ r (curvMap hStep) ξη‖ ≤ C_x * |hStep| ^ r := by
  have h1 : |ξη.1| ≤ 1 := abs_le.mpr hξη.1
  have h2 : |ξη.2| ≤ 1 := abs_le.mpr hξη.2
  have hNorm : ‖ξη‖ ≤ 1 := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]; exact max_le h1 h2
  constructor
  · rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i; fin_cases i
    · change |hStep * ξη.1 + hStep ^ 2 * (1 / 8 : ℝ) * ξη.2 ^ 2| ≤ 1 / 2
      have hab := abs_add_le (hStep * ξη.1) (hStep ^ 2 * (1 / 8 : ℝ) * ξη.2 ^ 2)
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hh0, abs_of_nonneg (sq_nonneg hStep),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8), abs_of_nonneg (sq_nonneg ξη.2)] at hab
      have hsq : ξη.2 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg ξη.2]
      have h1t : hStep * |ξη.1| ≤ hStep := mul_le_of_le_one_right hh0.le h1
      have h2t : hStep ^ 2 * (1 / 8 : ℝ) * ξη.2 ^ 2 ≤ hStep ^ 2 * (1 / 8 : ℝ) :=
        mul_le_of_le_one_right (by positivity) hsq
      nlinarith [sq_nonneg hStep]
    · change |hStep * ξη.2| ≤ 1 / 2; rw [abs_mul, abs_of_pos hh0]; nlinarith
  · intro r _ hr4
    let S : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := hStep • ContinuousLinearMap.id ℝ (ℝ × ℝ)
    have hComp : curvMap hStep = curvTilde ∘ S :=
      funext fun p => curvMap_eq_curvTilde_smul hStep p
    have hSmul : S ξη ∈ Metric.closedBall (0 : ℝ × ℝ) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right]; change ‖hStep • ξη‖ ≤ 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh0]; nlinarith
    have hS : ‖S‖ ≤ |hStep| := by
      calc ‖S‖ = ‖hStep‖ * ‖ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ := norm_smul _ _
        _ ≤ |hStep| * 1 := mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (norm_nonneg _)
        _ = |hStep| := mul_one _
    have hProd (k : ℕ) : ∏ _ : Fin k, ‖S‖ ≤ |hStep| ^ k := by
      simp only [Finset.prod_const, Finset.card_fin]
      exact pow_le_pow_left₀ (norm_nonneg _) hS k
    rw [hComp, S.iteratedFDeriv_comp_right contDiff_curvTilde ξη le_top]
    exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
      (mul_le_mul (hBound (S ξη) hSmul r hr4) (hProd r) (by positivity)
        ((norm_nonneg _).trans (hBound (S ξη) hSmul r hr4)))

private def accWOpen : Set (Fin 6 → ℝ) :=
  {v | 0 < density v ∧ 0 < gammaParam v ∧ 0 < piParam v ∧ piParam v * density v <
    (gammaParam v + 1) * (totalEnergy v * density v - (1 / 2 : ℝ) * ∑ i : Fin 2, momentum v i ^ 2)}

private lemma isOpen_accWOpen : IsOpen accWOpen := by
  have heq : accWOpen = {v : Fin 6 → ℝ | 0 < v 0} ∩ ({v : Fin 6 → ℝ | 0 < v 4} ∩
      ({v : Fin 6 → ℝ | 0 < v 5} ∩ {v : Fin 6 → ℝ | v 5 * v 0 <
        (v 4 + 1) * (v 3 * v 0 - (1 / 2 : ℝ) * (v 1 ^ 2 + v 2 ^ 2))})) := by
    ext v; simp only [accWOpen, Set.mem_inter_iff, Set.mem_ofPred_eq, density_def, gammaParam_def,
      piParam_def, totalEnergy_def, momentum_def, Fin.sum_univ_two, Fin.isValue]; rfl
  rw [heq]
  exact (isOpen_lt (by fun_prop) (by fun_prop)).inter ((isOpen_lt (by fun_prop) (by fun_prop)).inter
    ((isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop))))

private lemma accWOpen_subset_admissibleSet : accWOpen ⊆ admissibleSet 2 := by
  intro v ⟨hρ, hΓ, _, hIne⟩; rw [mem_admissibleSet_iff]
  refine admissible_iff.mpr ⟨hρ, ?_, hΓ, by linarith⟩
  rw [pInf_def, pInfOfParams_def, internalEnergyDensity_def, div_lt_iff₀ (by linarith),
    ← mul_lt_mul_iff_right₀ hρ]
  have hEq : (totalEnergy v - (∑ i : Fin 2, momentum v i ^ 2) / (2 * density v)) *
      (gammaParam v + 1) * density v = (gammaParam v + 1) *
      (totalEnergy v * density v - (1 / 2 : ℝ) * ∑ i : Fin 2, momentum v i ^ 2) := by
    field_simp [hρ.ne']
  linarith [hIne, hEq]

private lemma contDiffOn_velocity_accWOpen (i : Fin 2) :
    ContDiffOn ℝ (⊤ : WithTop ℕ∞) (fun v : Fin 6 → ℝ => velocity v i) accWOpen := by
  simp_rw [velocity_def, momentum_def, density_def]
  exact (ContinuousLinearMap.proj (⟨i.1 + 1, by omega⟩ : Fin 6) :
      (Fin 6 → ℝ) →L[ℝ] ℝ).contDiff.contDiffOn.div
    (ContinuousLinearMap.proj (0 : Fin 6) : (Fin 6 → ℝ) →L[ℝ] ℝ).contDiff.contDiffOn
    fun v hv => by rw [← density_def v]; exact hv.1.ne'

private lemma contDiffOn_pressure_accWOpen :
    ContDiffOn ℝ (⊤ : WithTop ℕ∞) (fun v : Fin 6 → ℝ => pressure v) accWOpen := by
  simp_rw [pressure_def, internalEnergyDensity_def, totalEnergy_def, momentum_def, density_def,
    piParam_def, gammaParam_def]
  have hNum : ContDiffOn ℝ (⊤ : WithTop ℕ∞)
      (fun v : Fin 6 → ℝ => ∑ i : Fin 2, v ⟨i.1 + 1, by omega⟩ ^ 2) accWOpen :=
    ContDiffOn.sum fun i _ => by fun_prop
  have hDen : ContDiffOn ℝ (⊤ : WithTop ℕ∞) (fun v : Fin 6 → ℝ => 2 * v ⟨0, by omega⟩) accWOpen :=
    by fun_prop
  have hIE := (ContinuousLinearMap.proj (3 : Fin 6) : (Fin 6 → ℝ) →L[ℝ] ℝ
    ).contDiff.contDiffOn.sub (hNum.div hDen fun v hv =>
      mul_ne_zero two_ne_zero (by rw [← density_def v]; exact hv.1.ne'))
  exact (hIE.sub
    (ContinuousLinearMap.proj (5 : Fin 6) : (Fin 6 → ℝ) →L[ℝ] ℝ).contDiff.contDiffOn).div
    (ContinuousLinearMap.proj (4 : Fin 6) : (Fin 6 → ℝ) →L[ℝ] ℝ).contDiff.contDiffOn
    fun v hv => by rw [← gammaParam_def v]; exact hv.2.1.ne'

private lemma contDiffOn_mkState {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {f0 : E → ℝ} {f1 : E → Fin 2 → ℝ} {f2 f3 f4 : E → ℝ}
    (h0 : ContDiffOn ℝ (⊤ : WithTop ℕ∞) f0 S)
    (h10 : ContDiffOn ℝ (⊤ : WithTop ℕ∞) (fun p => f1 p 0) S)
    (h11 : ContDiffOn ℝ (⊤ : WithTop ℕ∞) (fun p => f1 p 1) S)
    (h2 : ContDiffOn ℝ (⊤ : WithTop ℕ∞) f2 S)
    (h3 : ContDiffOn ℝ (⊤ : WithTop ℕ∞) f3 S) (h4 : ContDiffOn ℝ (⊤ : WithTop ℕ∞) f4 S) :
    ContDiffOn ℝ (⊤ : WithTop ℕ∞) (fun p => mkState (f0 p) (f1 p) (f2 p) (f3 p) (f4 p)) S := by
  refine contDiffOn_pi.mpr fun ⟨k, hk⟩ => ?_; interval_cases k
  · rw [show (fun p => mkState (f0 p) (f1 p) (f2 p) (f3 p) (f4 p) ⟨0, hk⟩) = f0 from
      funext fun p => (density_def _).symm.trans (density_mkState _ _ _ _ _)]; exact h0
  · rw [show (fun p => mkState (f0 p) (f1 p) (f2 p) (f3 p) (f4 p) ⟨1, hk⟩) = fun p => f1 p 0 from
      funext fun p => (momentum_def _ 0).symm.trans (momentum_mkState _ _ _ _ _ 0)]; exact h10
  · rw [show (fun p => mkState (f0 p) (f1 p) (f2 p) (f3 p) (f4 p) ⟨2, hk⟩) = fun p => f1 p 1 from
      funext fun p => (momentum_def _ 1).symm.trans (momentum_mkState _ _ _ _ _ 1)]; exact h11
  · rw [show (fun p => mkState (f0 p) (f1 p) (f2 p) (f3 p) (f4 p) ⟨3, hk⟩) = f2 from
      funext fun p => (totalEnergy_def _).symm.trans (totalEnergy_mkState _ _ _ _ _)]; exact h2
  · rw [show (fun p => mkState (f0 p) (f1 p) (f2 p) (f3 p) (f4 p) ⟨4, hk⟩) = f3 from
      funext fun p => (gammaParam_def _).symm.trans (gammaParam_mkState _ _ _ _ _)]; exact h3
  · rw [show (fun p => mkState (f0 p) (f1 p) (f2 p) (f3 p) (f4 p) ⟨5, hk⟩) = f4 from
      funext fun p => (piParam_def _).symm.trans (piParam_mkState _ _ _ _ _)]; exact h4

private lemma contDiffOn_hCP_accWOpen :
    ContDiffOn ℝ (⊤ : WithTop ℕ∞)
      (fun p : (Fin 6 → ℝ) × (Fin 6 → ℝ) × (Fin 2 → ℝ) => hCP p.1 p.2.1 p.2.2)
      (accWOpen ×ˢ accWOpen ×ˢ Set.univ) := by
  let S := accWOpen ×ˢ accWOpen ×ˢ (Set.univ : Set (Fin 2 → ℝ))
  let fstP : ((Fin 6 → ℝ) × (Fin 6 → ℝ) × (Fin 2 → ℝ)) →L[ℝ] Fin 6 → ℝ :=
    ContinuousLinearMap.fst ℝ _ _
  let sndP : ((Fin 6 → ℝ) × (Fin 6 → ℝ) × (Fin 2 → ℝ)) →L[ℝ] Fin 6 → ℝ :=
    (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  have hp1 : ContDiffOn ℝ (⊤ : WithTop ℕ∞) (fun p => pressure p.1) S :=
    contDiffOn_pressure_accWOpen.comp fstP.contDiff.contDiffOn fun _ hp => hp.1
  have hp2 : ContDiffOn ℝ (⊤ : WithTop ℕ∞) (fun p => pressure p.2.1) S :=
    contDiffOn_pressure_accWOpen.comp sndP.contDiff.contDiffOn fun _ hp => hp.2.1
  have hv1 : ∀ i : Fin 2, ContDiffOn ℝ (⊤ : WithTop ℕ∞) (fun p => velocity p.1 i) S := fun i =>
    (contDiffOn_velocity_accWOpen i).comp fstP.contDiff.contDiffOn fun _ hp => hp.1
  have hv2 : ∀ i : Fin 2, ContDiffOn ℝ (⊤ : WithTop ℕ∞) (fun p => velocity p.2.1 i) S := fun i =>
    (contDiffOn_velocity_accWOpen i).comp sndP.contDiff.contDiffOn fun _ hp => hp.2.1
  have hρ1 : ContDiffOn ℝ (⊤ : WithTop ℕ∞) (fun p => density p.1) S := by
    simp_rw [density_def]; fun_prop
  have hρ2 : ContDiffOn ℝ (⊤ : WithTop ℕ∞) (fun p => density p.2.1) S := by
    simp_rw [density_def]; fun_prop
  have hE1 : ContDiffOn ℝ (⊤ : WithTop ℕ∞) (fun p => totalEnergy p.1) S := by
    simp_rw [totalEnergy_def]; fun_prop
  have hE2 : ContDiffOn ℝ (⊤ : WithTop ℕ∞) (fun p => totalEnergy p.2.1) S := by
    simp_rw [totalEnergy_def]; fun_prop
  rw [show (fun p : (Fin 6 → ℝ) × (Fin 6 → ℝ) × (Fin 2 → ℝ) => hCP p.1 p.2.1 p.2.2) =
      fun p => mkState (arithMean (density p.1) (density p.2.1) *
          (vecArithMean (velocity p.1) (velocity p.2.1) ⬝ᵥ p.2.2))
        ((arithMean (density p.1) (density p.2.1) *
            (vecArithMean (velocity p.1) (velocity p.2.1) ⬝ᵥ p.2.2)) •
            vecArithMean (velocity p.1) (velocity p.2.1) +
          arithMean (pressure p.1) (pressure p.2.1) • p.2.2)
        ((arithMean (totalEnergy p.1) (totalEnergy p.2.1) +
            arithMean (pressure p.1) (pressure p.2.1)) *
          (vecArithMean (velocity p.1) (velocity p.2.1) ⬝ᵥ p.2.2)) 0 0 from
    funext fun p => hCP_def p.1 p.2.1 p.2.2]
  refine (contDiffOn_mkState ?_ ?_ ?_ ?_ contDiffOn_const contDiffOn_const) <;>
    · simp only [dotProduct, Fin.sum_univ_two, vecArithMean_apply, arithMean_def,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      fun_prop

private def nonconsBasisMatrix : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j => if i = j ∧ (i.1 = 4 ∨ i.1 = 5) then (1 : ℝ) else 0

private lemma nonconsMatrix_eq_smul_basis (u : Fin 6 → ℝ) (n : Fin 2 → ℝ) :
    nonconsMatrix u n = (velocity u 0 * n 0 + velocity u 1 * n 1) • nonconsBasisMatrix := by
  ext i j; rw [nonconsMatrix_def, Matrix.sum_apply, Fin.sum_univ_two]
  simp only [Matrix.smul_apply, nonconsTensorDir_def, nonconsBasisMatrix, Matrix.of_apply,
    smul_eq_mul]; split_ifs <;> ring

private lemma hCP_smul_normal {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) (a : ℝ) :
    hCP uL uR (a • n) = a • hCP uL uR n := by
  apply state_ext
  · simp [dotProduct_smul, smul_eq_mul]; ring
  · ext i; simp [dotProduct_smul, smul_eq_mul]; ring
  · simp [dotProduct_smul, smul_eq_mul]; ring
  · simp
  · simp

private lemma nonconsMatrix_smul_normal {d : ℕ} (u : Fin (d + 4) → ℝ) (n : Fin d → ℝ) (a : ℝ) :
    nonconsMatrix u (a • n) = a • nonconsMatrix u n := by
  rw [nonconsMatrix_def, nonconsMatrix_def, Finset.smul_sum]
  exact Finset.sum_congr rfl fun dir _ => by simp only [Pi.smul_apply, smul_eq_mul, smul_smul]

private lemma contDiffOn_nonconsMatrix_comp
    {g : ((Fin 6 → ℝ) × (Fin 6 → ℝ) × (Fin 2 → ℝ)) → Fin 6 → ℝ}
    (hgCD : ContDiff ℝ (⊤ : WithTop ℕ∞) g)
    (hgMaps : Set.MapsTo g (accWOpen ×ˢ accWOpen ×ˢ Set.univ) accWOpen) :
    ContDiffOn ℝ (⊤ : WithTop ℕ∞)
      (fun p : (Fin 6 → ℝ) × (Fin 6 → ℝ) × (Fin 2 → ℝ) =>
        (1 / 2 : ℝ) • nonconsMatrix (g p) p.2.2) (accWOpen ×ˢ accWOpen ×ˢ Set.univ) := by
  let S := accWOpen ×ˢ accWOpen ×ˢ (Set.univ : Set (Fin 2 → ℝ))
  have hv0 := (contDiffOn_velocity_accWOpen 0).comp hgCD.contDiffOn hgMaps
  have hv1 := (contDiffOn_velocity_accWOpen 1).comp hgCD.contDiffOn hgMaps
  simp_rw [nonconsMatrix_eq_smul_basis, smul_smul]
  exact (by fun_prop : ContDiffOn ℝ (⊤ : WithTop ℕ∞) (fun p =>
    (1 / 2 : ℝ) * (velocity (g p) 0 * p.2.2 0 + velocity (g p) 1 * p.2.2 1)) S).smul
    contDiffOn_const

private lemma witness_fluct_props :
    ConsistentFluctuations (admissibleSet 2) hCP dCPMinus dCPPlus ∧
    ConsistentFluctuations (admissibleSet 2) (fun a _ n => physFluxDot a n)
      dHLLCMinus dHLLCPlus ∧
    StructuralMatrixCondition (admissibleSet 2) dCPMinus dCPPlus
      nonconsSplitMinus nonconsSplitPlus :=
  ⟨fun v hv n => ⟨isConsistentFlux_hCP 2 n v hv, dCPMinus_self v n, dCPPlus_self v n⟩,
    fun v hv n => ⟨rfl, dHLLC_consistent (mem_admissibleSet_iff.mp hv) n⟩,
    ⟨fun uM uP n => ⟨dCPMinus_eq_split uM uP n, dCPPlus_eq_split uM uP n⟩,
      fun uM uP n => by simpa only [← nonconsSplitSum_def] using nonconsSplitSum_add_swap uM uP n,
      fun v _ n => by simpa only [← nonconsSplitSum_def] using nonconsSplitSum_self v n⟩⟩

/-! ### Exact Smooth Traveling-Wave Solution and Witness (A) -/

private def waveU (t : ℝ) (x : Fin 2 → ℝ) : Fin 6 → ℝ :=
  mkState (2 + (x 0 - t)) ((2 + (x 0 - t)) • ![1, 2])
    (9 + (7 / 2 : ℝ) * (x 0 - t) + (x 1 - 2 * t)) (2 + (x 0 - t)) (2 + (x 1 - 2 * t))

private lemma waveU_zero_eq : waveU 0 = fun y =>
    mkState 2 ![2, 4] 9 2 2 + y 0 • mkState 1 ![1, 2] (7 / 2) 1 0 +
      y 1 • mkState 0 ![0, 0] 1 0 1 := by
  funext y; apply state_ext
  · simp [waveU]
  · ext i; fin_cases i
    · simp [waveU]
    · simp [waveU]; ring
  · simp [waveU]; ring
  · simp [waveU]
  · simp [waveU]

private lemma waveU_zero_mem_accWOpen {x : Fin 2 → ℝ} (hx : x ∈ Metric.ball (0 : Fin 2 → ℝ) 1) :
    waveU 0 x ∈ accWOpen := by
  rw [Metric.mem_ball, dist_zero_right] at hx
  obtain ⟨hx0L, _⟩ :=
    abs_lt.mp (by simpa [Real.norm_eq_abs] using (norm_le_pi_norm x 0).trans_lt hx)
  obtain ⟨hx1L, _⟩ :=
    abs_lt.mp (by simpa [Real.norm_eq_abs] using (norm_le_pi_norm x 1).trans_lt hx)
  refine ⟨by simp [waveU]; linarith, by simp [waveU]; linarith, by simp [waveU]; linarith, ?_⟩
  simp only [waveU, sub_zero, mul_zero, piParam_mkState, density_mkState, gammaParam_mkState,
    totalEnergy_mkState, momentum_mkState, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h1 : 1 < 2 + x 0 := by linarith
  have h2 : 1 < 2 + x 1 := by linarith
  nlinarith

private lemma waveU_zero_vel_press {x : Fin 2 → ℝ} (hx : -2 < x 0) :
    velocity (waveU 0 x) = ![1, 2] ∧ pressure (waveU 0 x) = 1 := by
  have hρ : 2 + x 0 ≠ 0 := by linarith
  refine ⟨by
    ext i; rw [velocity_def]
    have hmom : momentum (waveU 0 x) i = (2 + x 0) * ![1, 2] i := by
      fin_cases i <;> simp [waveU]
    have hdens : density (waveU 0 x) = 2 + x 0 := by simp [waveU]
    rw [hmom, hdens, mul_div_cancel_left₀ _ hρ], ?_⟩
  rw [pressure_def, internalEnergyDensity_def, Fin.sum_univ_two]
  simp only [waveU, sub_zero, mul_zero, density_mkState, momentum_mkState, totalEnergy_mkState,
    gammaParam_mkState, piParam_mkState, Pi.smul_apply, smul_eq_mul, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hρ]; ring

private lemma fderiv_affine_state (a b c : Fin 6 → ℝ) (x v : Fin 2 → ℝ) :
    fderiv ℝ (fun y : Fin 2 → ℝ => a + y 0 • b + y 1 • c) x v = v 0 • b + v 1 • c := by
  have h1 : HasFDerivAt (fun y : Fin 2 → ℝ => y 0 • b)
      ((ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ).smulRight b) x :=
    (ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ).hasFDerivAt.smul_const b
  have h2 : HasFDerivAt (fun y : Fin 2 → ℝ => y 1 • c)
      ((ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ).smulRight c) x :=
    (ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ).hasFDerivAt.smul_const c
  have h : HasFDerivAt (fun y : Fin 2 → ℝ => a + y 0 • b + y 1 • c)
      ((0 + (ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ).smulRight b) +
       (ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ).smulRight c) x :=
    (((hasFDerivAt_const a x).add h1).add h2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => by simp only [Pi.add_apply])
  rw [h.fderiv]; simp

private lemma nonconsTensorDir_eq_nonconsMatrix_single {d : ℕ} (α : Fin d)
    (u : Fin (d + 4) → ℝ) :
    nonconsTensorDir α u = nonconsMatrix u (Pi.single α 1) := by
  rw [nonconsMatrix_def, Finset.sum_eq_single α]
  · simp
  · intro dir _ hdir; simp [Pi.single_eq_of_ne hdir]
  · intro h; exact absurd (Finset.mem_univ α) h

private lemma waveU_pde_zero {x : Fin 2 → ℝ} (hx : x ∈ Metric.ball (0 : Fin 2 → ℝ) 1) (c : Fin 6) :
    deriv (fun t => waveU t x c) 0 + physDivFlux (waveU 0) x c + nonconsGrad (waveU 0) x c = 0 := by
  have hx0_neg : ∀ y ∈ Metric.ball (0 : Fin 2 → ℝ) 1, -2 < y 0 := fun y hy => by
    rw [Metric.mem_ball, dist_zero_right] at hy
    linarith [(abs_lt.mp (by simpa [Real.norm_eq_abs] using (norm_le_pi_norm y 0).trans_lt hy)).1]
  have hBallNhds : Metric.ball (0 : Fin 2 → ℝ) 1 ∈ 𝓝 x := Metric.isOpen_ball.mem_nhds hx
  have hAffF0 : (fun y => physFlux 0 (waveU 0 y)) =ᶠ[𝓝 x] fun y =>
      mkState 2 ![3, 4] 10 0 0 + y 0 • mkState 1 ![1, 2] (7 / 2) 0 0 +
        y 1 • mkState 0 ![0, 0] 1 0 0 :=
    Filter.eventually_of_mem hBallNhds fun y hy => by
      obtain ⟨hv, hp⟩ := waveU_zero_vel_press (hx0_neg y hy)
      apply state_ext
      · simp [waveU]
      · ext i; rw [momentum_physFlux, hv, hp]; fin_cases i <;> simp [waveU] <;> ring
      · rw [totalEnergy_physFlux, hv, hp]; simp [waveU]; ring
      · simp
      · simp
  have hAffF1 : (fun y => physFlux 1 (waveU 0 y)) =ᶠ[𝓝 x] fun y =>
      mkState 4 ![4, 9] 20 0 0 + y 0 • mkState 2 ![2, 4] 7 0 0 +
        y 1 • mkState 0 ![0, 0] 2 0 0 :=
    Filter.eventually_of_mem hBallNhds fun y hy => by
      obtain ⟨hv, hp⟩ := waveU_zero_vel_press (hx0_neg y hy)
      apply state_ext
      · simp [waveU]; ring
      · ext i; rw [momentum_physFlux, hv, hp]; fin_cases i <;> simp [waveU] <;> ring
      · rw [totalEnergy_physFlux, hv, hp]; simp [waveU]; ring
      · simp
      · simp
  have h00 : (Pi.single 0 (1 : ℝ) : Fin 2 → ℝ) 0 = 1 := Pi.single_eq_same 0 1
  have h01 : (Pi.single 0 (1 : ℝ) : Fin 2 → ℝ) 1 = 0 :=
    Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0) 1
  have h10 : (Pi.single 1 (1 : ℝ) : Fin 2 → ℝ) 0 = 0 :=
    Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1) 1
  have h11 : (Pi.single 1 (1 : ℝ) : Fin 2 → ℝ) 1 = 1 := Pi.single_eq_same 1 1
  have hDiv : physDivFlux (waveU 0) x c = mkState 1 ![1, 2] (11 / 2) 0 0 c := by
    rw [physDivFlux_apply, Fin.sum_univ_two, hAffF0.fderiv_eq, hAffF1.fderiv_eq,
      fderiv_affine_state, fderiv_affine_state, h00, h01, h10, h11]
    simp only [one_smul, zero_smul, add_zero, zero_add]
    have hV : mkState 1 ![1, 2] (7 / 2) 0 0 + mkState 0 ![0, 0] 2 0 0 =
        mkState 1 ![1, 2] (11 / 2) 0 0 := by
      apply state_ext
      · simp
      · ext i; fin_cases i <;> simp
      · simp; norm_num
      · simp
      · simp
    rw [← Pi.add_apply, hV]
  have hNC : nonconsGrad (waveU 0) x c = mkState 0 ![0, 0] 0 1 2 c := by
    rw [nonconsGrad_apply, Fin.sum_univ_two]
    simp_rw [nonconsTensorDir_eq_nonconsMatrix_single, nonconsMatrix_mulVec,
      (waveU_zero_vel_press (hx0_neg x hx)).1]
    rw [waveU_zero_eq, fderiv_affine_state, fderiv_affine_state]
    simp_rw [dotProduct, Fin.sum_univ_two]
    rw [h00, h01, h10, h11]
    simp only [one_smul, zero_smul, add_zero, zero_add, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one, mul_zero, gammaParam_mkState, piParam_mkState]
    have hV : mkState (0 : ℝ) 0 0 1 0 + mkState 0 0 0 0 2 = mkState 0 ![0, 0] 0 1 2 := by
      apply state_ext
      · simp
      · ext i; fin_cases i <;> simp
      · simp
      · simp
      · simp
    rw [← Pi.add_apply, hV]
  have hWaveLin : ∀ t, waveU t x =
      waveU 0 x + t • mkState (-1) ![-1, -2] (-11 / 2) (-1) (-2) := fun t => by
    apply state_ext
    · simp [waveU]; ring
    · ext i; fin_cases i <;> simp [waveU] <;> ring
    · simp [waveU]; ring
    · simp [waveU]; ring
    · simp [waveU]; ring
  have hDt : deriv (fun t => waveU t x c) 0 = mkState (-1) ![-1, -2] (-11 / 2) (-1) (-2) c := by
    rw [show (fun t => waveU t x c) = fun t =>
        waveU 0 x c + mkState (-1) ![-1, -2] (-11 / 2) (-1) (-2) c * t from
      funext fun t => by simpa [smul_eq_mul, mul_comm] using congrFun (hWaveLin t) c]
    exact (((hasDerivAt_const (0 : ℝ) (waveU 0 x c)).add
      ((hasDerivAt_id (0 : ℝ)).const_mul _)).congr_deriv (by simp)).deriv
  have hSum : mkState (-1) ![-1, -2] (-11 / 2) (-1) (-2) + mkState 1 ![1, 2] (11 / 2) 0 0 +
      mkState 0 ![0, 0] 0 1 2 = (0 : Fin 6 → ℝ) := by
    apply state_ext
    · simp
    · ext i; fin_cases i <;> simp
    · simp; ring
    · simp
    · simp
  rw [hDt, hDiv, hNC, ← Pi.add_apply, ← Pi.add_apply, hSum, Pi.zero_apply]

/-- Joint-hypothesis non-vacuity witness (`P = 2`, `d = 2`, genuinely curved element family
`xMap n`, GLL weights/nodes/differentiation matrix, nonzero velocity `![1, 2]`, `Π > 0`,
non-constant `(Γ, Π)`, and exact smooth traveling-wave solution satisfying `∂_t u + ∇ · f(u) +
c(u) ∇u = 0` on `K_phys`) for `thm_dgsem_high_order_accuracy_pde` (Theorem 3.1 (i)) with
`(hCP, dCPMinus, dCPPlus)` and `(physFluxDot, dHLLCMinus, dHLLCPlus)`. -/
theorem witness_dgsem_high_order_accuracy_pde :
    let h : ℕ → ℝ := fun n => ((n : ℝ) + 4)⁻¹
    let xMap : ℕ → (ℝ × ℝ) → Fin 2 → ℝ := fun n ξη =>
      ![h n * ξη.1 + (h n) ^ 2 * (1 / 8 : ℝ) * ξη.2 ^ 2, h n * ξη.2]
    let w : ℕ → Fin 3 → ℝ := fun _ => NumericalAnalysis.DiscontinuousGalerkin.gllRefWeights 2
    let jac : ℕ → Fin 3 → Fin 3 → ℝ := fun n i j =>
      jacDet (xMap n) (gllRefNodes 2 i, gllRefNodes 2 j)
    let metricXi : ℕ → Fin 3 → Fin 3 → Fin 2 → ℝ := fun n i j =>
      covMetricXi (xMap n) (gllRefNodes 2 i, gllRefNodes 2 j)
    let metricEta : ℕ → Fin 3 → Fin 3 → Fin 2 → ℝ := fun n i j =>
      covMetricEta (xMap n) (gllRefNodes 2 i, gllRefNodes 2 j)
    let JEdge : ℕ → QuadEdge → Fin 3 → ℝ := fun _ _ _ => 1
    let nEdge : ℕ → QuadEdge → Fin 3 → Fin 2 → ℝ := fun n e k => match e with
      | .xiNeg => -metricXi n 0 k | .xiPos => metricXi n (Fin.last 2) k
      | .etaNeg => -metricEta n k 0 | .etaPos => metricEta n k (Fin.last 2)
    let u : ℝ → (Fin 2 → ℝ) → Fin 6 → ℝ := fun t x =>
      mkState (2 + (x 0 - t)) ((2 + (x 0 - t)) • ![1, 2])
        (9 + (7 / 2 : ℝ) * (x 0 - t) + (x 1 - 2 * t)) (2 + (x 0 - t)) (2 + (x 1 - 2 * t))
    let K_phys : Set (Fin 2 → ℝ) := Metric.closedBall (0 : Fin 2 → ℝ) (1 / 2)
    let Ω : Set (Fin 6 → ℝ) := admissibleSet 2
    let hBnd : (Fin 6 → ℝ) → (Fin 6 → ℝ) → (Fin 2 → ℝ) → Fin 6 → ℝ :=
      fun a _ n => physFluxDot a n
    metricXi 0 0 0 ≠ metricXi 0 0 2 ∧
    velocity (u 0 (xMap 0 (gllRefNodes 2 0, gllRefNodes 2 0))) ≠ 0 ∧
    0 < piParam (u 0 (xMap 0 (gllRefNodes 2 0, gllRefNodes 2 0))) ∧
    gammaParam (u 0 (xMap 0 (gllRefNodes 2 0, gllRefNodes 2 0))) ≠
      gammaParam (u 0 (xMap 0 (gllRefNodes 2 2, gllRefNodes 2 2))) ∧
    piParam (u 0 (xMap 0 (gllRefNodes 2 0, gllRefNodes 2 0))) ≠
      piParam (u 0 (xMap 0 (gllRefNodes 2 2, gllRefNodes 2 2))) ∧
    (∀ n : ℕ, 0 < h n) ∧ (∀ n : ℕ, ∀ i : Fin 3, 0 < w n i) ∧
    (∀ n : ℕ, ∀ i j : Fin 3, 0 < jac n i j) ∧
    (∀ n : ℕ, EdgeMetricLink (metricXi n) (metricEta n) (JEdge n) (nEdge n)) ∧
    ConsistentFluctuations Ω hCP dCPMinus dCPPlus ∧
    ConsistentFluctuations Ω hBnd dHLLCMinus dHLLCPlus ∧
    StructuralMatrixCondition Ω dCPMinus dCPPlus nonconsSplitMinus nonconsSplitPlus ∧
    (∀ n : ℕ, ∀ i j : Fin 3, ∑ k : Fin 3,
      (gllDiffMatrix 2 i k • metricXi n k j + gllDiffMatrix 2 j k • metricEta n i k) = 0) ∧
    (∃ C_x ≥ 0, ∃ c_J > 0, ∀ᶠ n in Filter.atTop,
      0 < h n ∧ (∀ i : Fin 3, w n i ≠ 0) ∧
      (∀ ξη ∈ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1, xMap n ξη ∈ K_phys ∧
        (∀ r : ℕ, 1 ≤ r → r ≤ 4 → ‖iteratedFDeriv ℝ r (xMap n) ξη‖ ≤ C_x * |h n| ^ r)) ∧
      (∀ i j : Fin 3, jac n i j = jacDet (xMap n) (gllRefNodes 2 i, gllRefNodes 2 j) ∧
        c_J * |h n| ^ 2 ≤ |jac n i j| ∧
        metricXi n i j = covMetricXi (xMap n) (gllRefNodes 2 i, gllRefNodes 2 j) ∧
        metricEta n i j = covMetricEta (xMap n) (gllRefNodes 2 i, gllRefNodes 2 j)) ∧
      (∀ i j : Fin 3, ∑ k : Fin 3,
        (gllDiffMatrix 2 i k • metricXi n k j + gllDiffMatrix 2 j k • metricEta n i k) = 0)) ∧
    (∀ x ∈ K_phys, ∀ c : Fin 6,
      deriv (fun t => u t x c) 0 + physDivFlux (u 0) x c + nonconsGrad (u 0) x c = 0) ∧
    ∃ C ≥ 0, ∀ᶠ n in Filter.atTop, ∀ (i j : Fin 3) (c : Fin 6),
      let x_ij := xMap n (gllRefNodes 2 i, gllRefNodes 2 j)
      let U_n : Fin 3 → Fin 3 → Fin 6 → ℝ :=
        fun a b => u 0 (xMap n (gllRefNodes 2 a, gllRefNodes 2 b))
      let uPlus_n : QuadEdge → Fin 3 → Fin 6 → ℝ := fun e k => edgeState 2 U_n e k
      |deriv (fun t => u t x_ij c) 0 + (w n i * w n j * jac n i j)⁻¹ *
        dgsemSpatialResidual (w n) hCP dCPMinus dCPPlus hBnd dHLLCMinus
          (metricXi n) (metricEta n) (JEdge n) (nEdge n) U_n uPlus_n i j c| ≤ C * |h n| ^ 2 := by
  intro h xMap w jac metricXi metricEta JEdge nEdge u K_phys Ω hBnd
  have huEq : u = waveU := rfl
  have hhPos : ∀ n : ℕ, 0 < h n := fun n => by dsimp only [h]; positivity
  have hhLe : ∀ n : ℕ, h n ≤ 1 / 4 := fun n => by
    dsimp only [h]; rw [inv_le_comm₀ (by positivity) (by norm_num)]
    linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
  have hwPos : ∀ n : ℕ, ∀ i : Fin 3, 0 < w n i := fun _ i =>
    NumericalAnalysis.DiscontinuousGalerkin.gllRefWeights_pos (by omega : 1 ≤ 2) i
  have hJacEq : ∀ n i j, jac n i j = (h n) ^ 2 := fun n i j =>
    curvMap_jacDet (h n) (gllRefNodes 2 i) (gllRefNodes 2 j)
  have hMetXiEq : ∀ n i j, metricXi n i j =
      ![h n, -((h n) ^ 2 * (1 / 4 : ℝ) * gllRefNodes 2 j)] := fun n i j =>
    curvMap_covMetricXi (h n) (gllRefNodes 2 i) (gllRefNodes 2 j)
  have hMetEtaEq : ∀ n i j, metricEta n i j = ![0, h n] := fun n i j =>
    curvMap_covMetricEta (h n) (gllRefNodes 2 i) (gllRefNodes 2 j)
  have hLast : gllRefNodes 2 2 = 1 := gllRefNodes_last (P := 2) (by omega : 1 ≤ 2)
  have hCurved : metricXi 0 0 0 ≠ metricXi 0 0 2 := fun hEq => by
    have h1 := congrFun hEq 1
    simp only [hMetXiEq, gllRefNodes_zero, hLast, Fin.isValue, Matrix.cons_val_one] at h1
    dsimp only [h] at h1; norm_num at h1
  obtain ⟨C_x, hCx0, hBoundTilde⟩ := curvTilde_iteratedFDeriv_bound
  have hx0Ball : xMap 0 (gllRefNodes 2 0, gllRefNodes 2 0) ∈ Metric.ball (0 : Fin 2 → ℝ) 1 :=
    Metric.closedBall_subset_ball (by norm_num) ((curvMap_geom_bound hBoundTilde (hhPos 0) (hhLe 0)
      ⟨gllRefNodes_mem_Icc 2 0, gllRefNodes_mem_Icc 2 0⟩).1)
  have hv0 : velocity (u 0 (xMap 0 (gllRefNodes 2 0, gllRefNodes 2 0))) ≠ 0 := by
    rw [huEq, (waveU_zero_vel_press (by simp [xMap, h, gllRefNodes_zero]; norm_num)).1]
    intro hv; have h0 := congrFun hv 0; norm_num at h0
  have hPi0 : 0 < piParam (u 0 (xMap 0 (gllRefNodes 2 0, gllRefNodes 2 0))) := by
    rw [huEq]; exact (waveU_zero_mem_accWOpen hx0Ball).2.2.1
  have hΓNe : gammaParam (u 0 (xMap 0 (gllRefNodes 2 0, gllRefNodes 2 0))) ≠
      gammaParam (u 0 (xMap 0 (gllRefNodes 2 2, gllRefNodes 2 2))) := by
    rw [huEq]; simp [waveU, xMap, h, gllRefNodes_zero, hLast]; norm_num
  have hPiNe : piParam (u 0 (xMap 0 (gllRefNodes 2 0, gllRefNodes 2 0))) ≠
      piParam (u 0 (xMap 0 (gllRefNodes 2 2, gllRefNodes 2 2))) := by
    rw [huEq]; simp [waveU, xMap, h, gllRefNodes_zero, hLast]; norm_num
  obtain ⟨hConsVol, hConsBnd, hStruct⟩ := witness_fluct_props
  have hMet20 : ∀ n : ℕ, ∀ i j : Fin 3, ∑ k : Fin 3,
      (gllDiffMatrix 2 i k • metricXi n k j + gllDiffMatrix 2 j k • metricEta n i k) = 0 := by
    intro n i j; simp_rw [hMetXiEq, hMetEtaEq]
    rw [Finset.sum_add_distrib, ← Finset.sum_smul, sum_gllDiffMatrix_row, zero_smul, zero_add,
      ← Finset.sum_smul, sum_gllDiffMatrix_row, zero_smul]
  have hxGeom : ∃ C_x ≥ 0, ∃ c_J > 0, ∀ᶠ n in Filter.atTop,
      0 < h n ∧ (∀ i : Fin 3, w n i ≠ 0) ∧
      (∀ ξη ∈ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1, xMap n ξη ∈ K_phys ∧
        (∀ r : ℕ, 1 ≤ r → r ≤ 4 → ‖iteratedFDeriv ℝ r (xMap n) ξη‖ ≤ C_x * |h n| ^ r)) ∧
      (∀ i j : Fin 3, jac n i j = jacDet (xMap n) (gllRefNodes 2 i, gllRefNodes 2 j) ∧
        c_J * |h n| ^ 2 ≤ |jac n i j| ∧
        metricXi n i j = covMetricXi (xMap n) (gllRefNodes 2 i, gllRefNodes 2 j) ∧
        metricEta n i j = covMetricEta (xMap n) (gllRefNodes 2 i, gllRefNodes 2 j)) ∧
      (∀ i j : Fin 3, ∑ k : Fin 3,
        (gllDiffMatrix 2 i k • metricXi n k j + gllDiffMatrix 2 j k • metricEta n i k) = 0) :=
    ⟨C_x, hCx0, 1, zero_lt_one, Filter.Eventually.of_forall fun n =>
      ⟨hhPos n, fun i => (hwPos n i).ne',
        fun ξη hξη => curvMap_geom_bound hBoundTilde (hhPos n) (hhLe n) hξη,
        fun i j => ⟨rfl, by rw [hJacEq n i j, one_mul, sq_abs]; exact le_abs_self _, rfl, rfl⟩,
        hMet20 n⟩⟩
  have hPDE : ∀ x ∈ K_phys, ∀ c : Fin 6,
      deriv (fun t => u t x c) 0 + physDivFlux (u 0) x c + nonconsGrad (u 0) x c = 0 := by
    rw [huEq]; exact fun x hx c => waveU_pde_zero (Metric.closedBall_subset_ball (by norm_num) hx) c
  let fstP : ((Fin 6 → ℝ) × (Fin 6 → ℝ) × (Fin 2 → ℝ)) →L[ℝ] Fin 6 → ℝ :=
    ContinuousLinearMap.fst ℝ _ _
  let sndP : ((Fin 6 → ℝ) × (Fin 6 → ℝ) × (Fin 2 → ℝ)) →L[ℝ] Fin 6 → ℝ :=
    (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  have hAcc := thm_dgsem_high_order_accuracy_pde (ι := ℕ) (l := Filter.atTop) (P := 2)
    (by omega : 1 ≤ 2) (U_phys := Metric.ball (0 : Fin 2 → ℝ) 1) (K_phys := K_phys)
    Metric.isOpen_ball (isCompact_closedBall 0 (1 / 2))
    (Metric.closedBall_subset_ball (by norm_num))
    isOpen_accWOpen accWOpen_subset_admissibleSet (fun v hv => ⟨hv.1.ne', hv.2.1.ne'⟩)
    xMap w jac metricXi metricEta JEdge nEdge hCP dCPMinus dCPPlus hBnd dHLLCMinus dHLLCPlus
    nonconsSplitMinus nonconsSplitPlus 0
    ((show ContDiff ℝ (⊤ : WithTop ℕ∞) (u 0) from by
        rw [huEq, waveU_zero_eq]; refine contDiff_pi.mpr fun k => ?_; fun_prop
      ).contDiffOn.of_le le_top)
    (fun x hx => by rw [huEq]; exact waveU_zero_mem_accWOpen hx)
    (contDiffOn_hCP_accWOpen.of_le le_top)
    (by simp_rw [nonconsSplitMinus_def]; exact (contDiffOn_nonconsMatrix_comp fstP.contDiff
      fun _ hp => hp.1).of_le le_top)
    (by simp_rw [nonconsSplitPlus_def]; exact (contDiffOn_nonconsMatrix_comp sndP.contDiff
      fun _ hp => hp.2.1).of_le le_top)
    (fun uL _ uR _ n a _ => hCP_smul_normal uL uR n a)
    (fun uL _ uR _ n a _ => by
      rw [nonconsSplitMinus_def, nonconsSplitMinus_def, nonconsMatrix_smul_normal, smul_comm])
    (fun uL _ uR _ n a _ => by
      rw [nonconsSplitPlus_def, nonconsSplitPlus_def, nonconsMatrix_smul_normal, smul_comm])
    hConsVol hConsBnd hStruct
    (Filter.Eventually.of_forall fun n => (contDiff_curvMap (h n)).of_le le_top) hxGeom hPDE
  exact ⟨hCurved, hv0, hPi0, hΓNe, hPiNe, hhPos, hwPos,
    fun n i j => by rw [hJacEq]; exact pow_pos (hhPos n) 2,
    fun n => by rw [EdgeMetricLink_iff]; exact ⟨fun j => by simp [JEdge, nEdge],
      fun i => by simp [JEdge, nEdge]⟩,
    hConsVol, hConsBnd, hStruct, hMet20, hxGeom, hPDE, hAcc⟩

/-! ### Witness (B): Cell-Averaged Semi-Discrete Derivative Identity (eq. (36)) -/

private lemma gllCellState_admissible (i : Fin 3) :
    Admissible (mkState (2 + gllRefNodes 2 i) ((2 + gllRefNodes 2 i) • ![1, 2]) 20 1 1) := by
  have hMem := gllRefNodes_mem_Icc 2 i
  have hρPos : 0 < density (mkState (2 + gllRefNodes 2 i)
      ((2 + gllRefNodes 2 i) • ![1, 2]) 20 1 1) := by rw [density_mkState]; linarith [hMem.1]
  refine admissible_iff.mpr ⟨hρPos, ?_, by simp, by simp⟩
  rw [pInf_def, pInfOfParams_def, internalEnergyDensity_def, Fin.sum_univ_two]
  simp only [density_mkState, momentum_mkState, totalEnergy_mkState, gammaParam_mkState,
    piParam_mkState, Pi.smul_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  have hρNe : 2 + gllRefNodes 2 i ≠ 0 := by linarith [hMem.1]
  rw [show (20 - (((2 + gllRefNodes 2 i) * 1) ^ 2 + ((2 + gllRefNodes 2 i) * 2) ^ 2) /
      (2 * (2 + gllRefNodes 2 i))) = 20 - (5 / 2 : ℝ) * (2 + gllRefNodes 2 i) by
    field_simp [hρNe]; ring]
  linarith [hMem.2]

/-- Joint-hypothesis non-vacuity witness (`P = 2`, `d = 2`, `t = 0`, unit-square GLL grid,
nonzero velocity `![1, 2]`, `Π = 1 > 0`, non-constant initial nodal field `U₀`, nonzero time
derivative `dU 0 ≠ 0`) for `thm_dgsem_cell_averaged_scheme_hasDerivAt` (Theorem 3.1 (iii),
eq. (36)) with `(hCP, dCPMinus, dCPPlus)` and `(physFluxDot, dHLLCMinus, dHLLCPlus)`. -/
theorem witness_dgsem_cell_averaged_scheme_hasDerivAt :
    let w := NumericalAnalysis.DiscontinuousGalerkin.gllRefWeights 2
    let jac : Fin 3 → Fin 3 → ℝ := fun _ _ => (1 / 4 : ℝ)
    let metricXi : Fin 3 → Fin 3 → Fin 2 → ℝ := fun _ _ => ![(1 / 2 : ℝ), 0]
    let metricEta : Fin 3 → Fin 3 → Fin 2 → ℝ := fun _ _ => ![0, (1 / 2 : ℝ)]
    let JEdge : QuadEdge → Fin 3 → ℝ := fun _ _ => (1 / 2 : ℝ)
    let nEdge : QuadEdge → Fin 3 → Fin 2 → ℝ := fun e _ => match e with
      | .xiNeg => ![-1, 0] | .xiPos => ![1, 0] | .etaNeg => ![0, -1] | .etaPos => ![0, 1]
    let hBnd : (Fin 6 → ℝ) → (Fin 6 → ℝ) → (Fin 2 → ℝ) → Fin 6 → ℝ :=
      fun a _ n => physFluxDot a n
    let U₀ : Fin 3 → Fin 3 → Fin 6 → ℝ := fun i _ =>
      mkState (2 + gllRefNodes 2 i) ((2 + gllRefNodes 2 i) • ![1, 2]) 20 1 1
    let uPlus : ℝ → QuadEdge → Fin 3 → Fin 6 → ℝ := fun _ _ k => U₀ k 0
    let dU : ℝ → Fin 3 → Fin 3 → Fin 6 → ℝ := fun _ i j =>
      -(w i * w j * jac i j)⁻¹ • dgsemSpatialResidual w hCP dCPMinus dCPPlus hBnd dHLLCMinus
        metricXi metricEta JEdge nEdge U₀ (uPlus 0) i j
    let U : ℝ → Fin 3 → Fin 3 → Fin 6 → ℝ := fun s i j => U₀ i j + s • dU 0 i j
    let Ω : Set (Fin 6 → ℝ) := admissibleSet 2
    U 0 0 0 ≠ U 0 2 0 ∧ dU 0 ≠ 0 ∧ velocity (U 0 0 0) ≠ 0 ∧ 0 < piParam (U 0 0 0) ∧
    (∀ k l : Fin 3, w k * gllDiffMatrix 2 k l + w l * gllDiffMatrix 2 l k =
      (if k = Fin.last 2 ∧ l = Fin.last 2 then 1 else 0) - (if k = 0 ∧ l = 0 then 1 else 0)) ∧
    elementVolume w jac ≠ 0 ∧ EdgeMetricLink metricXi metricEta JEdge nEdge ∧
    (∀ i j : Fin 3, ∑ k : Fin 3,
      (gllDiffMatrix 2 i k • metricXi k j + gllDiffMatrix 2 j k • metricEta i k) = 0) ∧
    ConsistentFluctuations Ω hCP dCPMinus dCPPlus ∧
    ConsistentFluctuations Ω hBnd dHLLCMinus dHLLCPlus ∧
    StructuralMatrixCondition Ω dCPMinus dCPPlus nonconsSplitMinus nonconsSplitPlus ∧
    dgsemSemiDiscrete w jac hCP dCPMinus dCPPlus hBnd dHLLCMinus
      metricXi metricEta JEdge nEdge U dU uPlus 0 ∧
    (∀ i j : Fin 3, U 0 i j ∈ Ω) ∧
    (∀ i j : Fin 3, HasDerivAt (fun s => U s i j) (dU 0 i j) 0) ∧
    HasDerivAt (fun s => cellAverage w jac (U s)) (cellAverage w jac (dU 0)) 0 ∧
    elementVolume w jac • deriv (fun s => cellAverage w jac (U s)) 0 +
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, (w i * w j) •
        (gllDiffMatrix 2 i k •
            (nonconsMatrix (U 0 i j) (normalAvgXi metricXi i k j) *ᵥ U 0 k j) +
         gllDiffMatrix 2 j k •
            (nonconsMatrix (U 0 i j) (normalAvgEta metricEta i j k) *ᵥ U 0 i k)) +
      ∑ e : QuadEdge, ∑ k : Fin 3, (w k * JEdge e k) •
        (hBnd (edgeState 2 (U 0) e k) (uPlus 0 e k) (nEdge e k) +
          dHLLCMinus (edgeState 2 (U 0) e k) (uPlus 0 e k) (nEdge e k)) = 0 := by
  intro w jac metricXi metricEta JEdge nEdge hBnd U₀ uPlus dU U Ω
  have hwPos : ∀ i : Fin 3, 0 < w i :=
    NumericalAnalysis.DiscontinuousGalerkin.gllRefWeights_pos (by omega : 1 ≤ 2)
  have hSBP := gllSBP (by omega : 1 ≤ 2)
  have hVolNe : elementVolume w jac ≠ 0 :=
    elementVolume_ne_zero hwPos (fun _ _ => by norm_num [jac])
  have hLink : EdgeMetricLink metricXi metricEta JEdge nEdge := by
    rw [EdgeMetricLink_iff]; refine ⟨fun j => ⟨?_, ?_⟩, fun i => ⟨?_, ?_⟩⟩ <;>
      ext dir <;> fin_cases dir <;> simp [metricXi, metricEta, JEdge, nEdge]
  have hMet20 : ∀ i j : Fin 3, ∑ k : Fin 3,
      (gllDiffMatrix 2 i k • metricXi k j + gllDiffMatrix 2 j k • metricEta i k) = 0 := by
    intro i j; dsimp only [metricXi, metricEta]
    rw [Finset.sum_add_distrib, ← Finset.sum_smul, sum_gllDiffMatrix_row, zero_smul, zero_add,
      ← Finset.sum_smul, sum_gllDiffMatrix_row, zero_smul]
  obtain ⟨hConsVol, hConsBnd, hStruct⟩ := witness_fluct_props
  have hU0Eq : U 0 = U₀ := by ext i j c; simp [U]
  have hSemi : dgsemSemiDiscrete w jac hCP dCPMinus dCPPlus hBnd dHLLCMinus
      metricXi metricEta JEdge nEdge U dU uPlus 0 := by
    rw [dgsemSemiDiscrete_def]; intro i j
    have hm : w i * w j * jac i j ≠ 0 :=
      (mul_pos (mul_pos (hwPos i) (hwPos j)) (by norm_num [jac])).ne'
    dsimp only [dU]
    rw [hU0Eq, smul_smul, mul_neg, mul_inv_cancel₀ hm, neg_smul, one_smul, neg_add_cancel]
  have hU : ∀ i j : Fin 3, U 0 i j ∈ Ω := fun i _ => by
    rw [hU0Eq]; exact mem_admissibleSet_iff.mpr (gllCellState_admissible i)
  have hNe : U 0 0 0 ≠ U 0 2 0 := fun h => by
    have hd := congrArg density h
    have hLast : gllRefNodes 2 2 = 1 := gllRefNodes_last (P := 2) (by omega : 1 ≤ 2)
    simp only [U, U₀, zero_smul, add_zero, density_mkState, gllRefNodes_zero, hLast] at hd
    norm_num at hd
  have hv0 : velocity (U 0 0 0) ≠ 0 := fun h => by
    have h0 := congrFun h 0; have hρ := (gllCellState_admissible 0).density_ne_zero
    simp only [U, U₀, zero_smul, add_zero, velocity_def, momentum_mkState, density_mkState,
      Pi.smul_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val_zero, Pi.zero_apply] at h0 hρ
    rw [mul_div_cancel_left₀ _ hρ] at h0; norm_num at h0
  have hdUNe : dU 0 ≠ 0 := fun hZero => by
    have hd := congrArg (fun f => density (f 1 1)) hZero
    dsimp only [dU] at hd
    rw [Pi.zero_apply, Pi.zero_apply, density_zero, density_smul] at hd
    have hBnd11 : ∑ e : QuadEdge, ∑ k : Fin 3, (phiEdge 2 e 1 1 k * w k * JEdge e k) •
        fluctMinus hBnd dHLLCMinus (U₀ 1 1) (uPlus 0 e k) (nEdge e k) = 0 :=
      Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun k _ => by cases e <;> simp
    have hVel : ∀ a b : Fin 3, velocity (U₀ a b) = ![1, 2] := fun a b => by
      have hρ : 2 + gllRefNodes 2 a ≠ 0 := by
        simpa using (gllCellState_admissible a).density_ne_zero
      ext m
      have hmom : momentum (U₀ a b) m = (2 + gllRefNodes 2 a) * ![1, 2] m := by
        fin_cases m <;> simp [U₀]
      have hdens : density (U₀ a b) = 2 + gllRefNodes 2 a := by simp [U₀]
      rw [velocity_def, hmom, hdens, mul_div_cancel_left₀ _ hρ]
    have hVol11 : density (dgsemVolumeFluctSum hCP dCPMinus dCPPlus U₀
        (normalAvgXi metricXi) (normalAvgEta metricEta) 1 1) = 1 / 2 := by
      rw [dgsemVolumeFluctSum_def, density_sum]
      have hEtaZero (k : Fin 3) : density (gllDiffMatrix 2 1 k •
          fluctTilde hCP dCPMinus dCPPlus (U₀ 1 1) (U₀ 1 k) (normalAvgEta metricEta 1 1 k)) =
            0 := by
        rcases hConsVol (U₀ 1 1) (mem_admissibleSet_iff.mpr (gllCellState_admissible 1))
          (normalAvgEta metricEta 1 1 k) with ⟨hh, hdM, hdP⟩
        rw [show U₀ 1 k = U₀ 1 1 from rfl, fluctTilde_eq, hh, hdM, hdP, two_smul]; simp
      have hFluctDens (k : Fin 3) :
          density (fluctTilde hCP dCPMinus dCPPlus (U₀ 1 1) (U₀ k 1)
            (normalAvgXi metricXi 1 k 1)) =
            (1 / 2 : ℝ) * gllRefNodes 2 k - (1 / 2 : ℝ) * gllRefNodes 2 1 := by
        have hn : normalAvgXi metricXi 1 k 1 = ![(1 / 2 : ℝ), 0] := by
          ext m; fin_cases m
          · simp [normalAvgXi_apply, metricXi]; norm_num
          · simp [normalAvgXi_apply, metricXi]
        have hDens (a b : Fin 3) : density (hCP (U₀ a 1) (U₀ b 1) ![(1 / 2 : ℝ), 0]) =
            ((2 + gllRefNodes 2 a) + (2 + gllRefNodes 2 b)) / 4 := by
          rw [density_hCP, hVel a 1, hVel b 1, vecArithMean_self]
          simp [U₀, arithMean_def, dotProduct, Fin.sum_univ_two]; ring
        have hPhys : density (physFluxDot (U₀ 1 1) ![(1 / 2 : ℝ), 0]) =
            (2 + gllRefNodes 2 1) / 2 := by
          have h := congrArg density (hConsVol (U₀ 1 1)
            (mem_admissibleSet_iff.mpr (gllCellState_admissible 1)) ![(1 / 2 : ℝ), 0]).1
          rw [← h, hDens 1 1]; ring
        rw [fluctTilde_eq, hn]
        simp only [density_sub, density_add, density_smul, density_dCPMinus, density_dCPPlus,
          sub_zero, add_zero, hDens 1 k, hDens k 1, hPhys]
        ring
      have hSummand (k : Fin 3) :
          density (gllDiffMatrix 2 1 k •
              fluctTilde hCP dCPMinus dCPPlus (U₀ 1 1) (U₀ k 1) (normalAvgXi metricXi 1 k 1) +
            gllDiffMatrix 2 1 k •
              fluctTilde hCP dCPMinus dCPPlus (U₀ 1 1) (U₀ 1 k) (normalAvgEta metricEta 1 1 k)) =
            (1 / 2 : ℝ) * (gllDiffMatrix 2 1 k * gllRefNodes 2 k) +
              (-(1 / 2 : ℝ) * gllRefNodes 2 1) * gllDiffMatrix 2 1 k := by
        rw [density_add, hEtaZero k, add_zero, density_smul, hFluctDens k]; ring
      rw [Finset.sum_congr rfl fun k _ => hSummand k, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, sum_gllDiffMatrix_row, mul_zero, add_zero]
      have hId := congr_fun (gllDiffMatrix_mulVec_eval_poly (P := 2) (p := Polynomial.X)
        (by simp)) 1
      simp only [Matrix.mulVec, dotProduct, Polynomial.eval_X, Polynomial.derivative_X,
        Polynomial.eval_one] at hId
      rw [hId, mul_one]
    rw [dgsemSpatialResidual_def, hBnd11, add_zero, density_smul, hVol11] at hd
    have hw1 := hwPos 1; have hj11 : (0 : ℝ) < jac 1 1 := by norm_num [jac]
    exact absurd hd (mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (by positivity))) (by positivity))
  have hOde : ∀ i j : Fin 3, HasDerivAt (fun s => U s i j) (dU 0 i j) 0 := fun i j =>
    (((hasDerivAt_const (0 : ℝ) (U₀ i j)).add ((hasDerivAt_id (0 : ℝ)).smul_const (dU 0 i j))
      ).congr_deriv (by simp))
  obtain ⟨hDeriv, hEq36⟩ := thm_dgsem_cell_averaged_scheme_hasDerivAt (by omega : 1 ≤ 2) w jac
    hSBP hVolNe hCP dCPMinus dCPPlus hBnd dHLLCMinus nonconsSplitMinus nonconsSplitPlus
    metricXi metricEta JEdge nEdge hLink hMet20 hConsVol hStruct U dU uPlus 0 hSemi hU hOde
  exact ⟨hNe, hdUNe, hv0, by simp [U, U₀], hSBP, hVolNe, hLink, hMet20, hConsVol, hConsBnd,
    hStruct, hSemi, hU, hOde, hDeriv, hEq36⟩

end

end Papers.arxiv_2203_11184
