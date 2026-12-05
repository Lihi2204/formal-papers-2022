module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurens T. Ligthart, David Gross, "The
   inflation hierarchy and the polarization hierarchy are complete for the quantum bilocal
   scenario", arXiv:2212.11299 (v2), https://arxiv.org/abs/2212.11299, DOI:
   https://doi.org/10.1063/5.0143792. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_11299.Defs
public import Papers.arxiv_2212_11299.FactorizationToBilocal

import PaperLib.Analysis.VonNeumannAlgebra.KaplanskyDensity
import PaperLib.Analysis.VonNeumannAlgebra.TensorProduct.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.InnerProductSpace.WeakOperatorTopology
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Group.FunctionSeries
import TauCeti.Analysis.VonNeumannAlgebra.Bicommutant

/-!
# Bilocal Model Equivalences (Steps 1–3 and Corollaries 6–8)

This module completes the arbitrary-dimension implication cycle of Fig. 2 / Sec. III.E
(Steps 1–3) of `arXiv:2212.11299v2` and establishes Corollaries 6, 7, and 8 equating the
commuting-observables, reduced, mixed, and Renou–Xu bilocal correlation models under standard
Lean axioms.

## Source correspondence
- `bilocal_arxiv_v2.tex`, Sec. III.C & Sec. III.E
  (lines 431–547, 724–817):
  - Step 1 (Tensor / Commuting / Renou–Xu / Mixed → Reduced):
    `IsBilocalTensorCorrelation.to_reduced`, `IsBilocalCommutingCorrelation.to_reduced`,
    `IsBilocalCommutingNormCorrelation.to_reduced`, `IsBilocalRenouXuCorrelation.to_reduced`,
    `IsBilocalMixedCorrelation.to_reduced`.
  - Step 2 (Reduced → Mixed via Theorem 10): `reduced_to_gnsMixed_of_algebras`,
    `reduced_to_gnsMixed_witness`, `IsBilocalReducedCorrelation.to_mixed`.
  - Step 3 (Mixed / Reduced → Commuting and Renou–Xu): `IsBilocalMixedCorrelation.to_commuting`,
    `IsBilocalReducedCorrelation.to_commuting`, `IsBilocalReducedCorrelation.to_renouXu`,
    `IsBilocalMixedCorrelation.to_renouXu`, `IsBilocalTensorCorrelation.to_mixed`,
    `IsBilocalTensorCorrelation.to_commuting`, `IsBilocalTensorCorrelation.to_renouXu`.
  - Corollary 6 (`cor:reduced`): `isBilocalCommutingCorrelation_iff_reduced`.
  - Corollary 7 (`cor:mixed`): `isBilocalCommutingCorrelation_iff_mixed`.
  - Corollary 8 (`cor:renou-xu`): `isBilocalCommutingCorrelation_iff_renouXu`.
-/

public section
noncomputable section

namespace Papers.arxiv_2212_11299

open Set Filter WeakDual TopologicalSpace CStarAlgebra InnerProductSpace
open scoped ComplexOrder ENNReal InnerProductSpace Topology

/-! ### 1. Shared POVM, Subalgebra, and GNS-WOT Continuity Helpers -/

section Helpers

private lemma commute_povmCStarSubalgebra_of_gens {D ι₁ κ₁ ι₂ κ₂ : Type*} [CStarAlgebra D]
    {E₁ : ι₁ → κ₁ → D} {E₂ : ι₂ → κ₂ → D}
    (hE₁_sa : ∀ i k, IsSelfAdjoint (E₁ i k))
    (hcomm : ∀ i₁ k₁ i₂ k₂, Commute (E₁ i₁ k₁) (E₂ i₂ k₂)) :
    ∀ u ∈ povmCStarSubalgebra E₁, ∀ v ∈ povmCStarSubalgebra E₂, Commute u v := by
  have h1 (i₁ : ι₁) (k₁ : κ₁) : ∀ v ∈ povmCStarSubalgebra E₂, Commute (E₁ i₁ k₁) v := by
    have hle : StarAlgebra.adjoin ℂ {u : D | ∃ i k, u = E₂ i k} ≤
        StarSubalgebra.centralizer ℂ ({E₁ i₁ k₁} : Set D) := by
      rw [StarAlgebra.adjoin_le_iff]
      rintro _ ⟨i₂, k₂, rfl⟩ w (hw | hw)
      · rw [Set.mem_singleton_iff.mp hw]; exact (hcomm i₁ k₁ i₂ k₂).eq
      · rw [← star_star w, Set.mem_singleton_iff.mp hw, (hE₁_sa i₁ k₁).star_eq]
        exact (hcomm i₁ k₁ i₂ k₂).eq
    intro v hv
    rw [povmCStarSubalgebra_def] at hv
    exact StarSubalgebra.topologicalClosure_minimal hle (Set.isClosed_centralizer _) hv _
      (Or.inl rfl)
  intro u hu v hv
  have hle : StarAlgebra.adjoin ℂ {w : D | ∃ i k, w = E₁ i k} ≤
      StarSubalgebra.centralizer ℂ ({v} : Set D) := by
    rw [StarAlgebra.adjoin_le_iff]
    rintro _ ⟨i₁, k₁, rfl⟩ w (hw | hw)
    · rw [Set.mem_singleton_iff.mp hw]; exact (h1 i₁ k₁ v hv).symm.eq
    · rw [← star_star w, Set.mem_singleton_iff.mp hw]
      exact (h1 i₁ k₁ (star v) (star_mem hv)).symm.eq
  rw [povmCStarSubalgebra_def] at hu
  exact (StarSubalgebra.topologicalClosure_minimal hle (Set.isClosed_centralizer _) hu v
    (Or.inl rfl)).symm

private lemma commute_povmCStarSubalgebra_right {D ι κ : Type*} [CStarAlgebra D]
    {E : ι → κ → D} {Q : D} (hQ : IsSelfAdjoint Q) (hcomm : ∀ i k, Commute (E i k) Q) :
    ∀ u ∈ povmCStarSubalgebra E, Commute u Q := by
  have hle : StarAlgebra.adjoin ℂ {w : D | ∃ i k, w = E i k} ≤
      StarSubalgebra.centralizer ℂ ({Q} : Set D) := by
    rw [StarAlgebra.adjoin_le_iff]
    rintro _ ⟨i, k, rfl⟩ w (hw | hw)
    · rw [Set.mem_singleton_iff.mp hw]; exact (hcomm i k).symm.eq
    · rw [← star_star w, Set.mem_singleton_iff.mp hw, hQ.star_eq]; exact (hcomm i k).symm.eq
  intro u hu
  rw [povmCStarSubalgebra_def] at hu
  exact (StarSubalgebra.topologicalClosure_minimal hle (Set.isClosed_centralizer _) hu Q
    (Or.inl rfl)).symm

private lemma isPOVM_mapL_one_right {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {α : Type*} [Fintype α] {E : α → H₁ →L[ℂ] H₁} (hE : IsPOVM E) :
    IsPOVM (fun a ↦ HilbertTensor.mapL (E a) (1 : H₂ →L[ℂ] H₂)) := by
  have h := hE.map_starAlgHom (HilbertTensor.includeLeftStarAlgHom ℂ H₁ H₂)
  simpa only [HilbertTensor.includeLeftStarAlgHom_apply, ContinuousLinearMap.one_def] using h

private lemma isPOVM_mapL_one_left {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {α : Type*} [Fintype α] {E : α → H₂ →L[ℂ] H₂} (hE : IsPOVM E) :
    IsPOVM (fun a ↦ HilbertTensor.mapL (1 : H₁ →L[ℂ] H₁) (E a)) := by
  have h := hE.map_starAlgHom (HilbertTensor.includeRightStarAlgHom ℂ H₁ H₂)
  simpa only [HilbertTensor.includeRightStarAlgHom_apply, ContinuousLinearMap.one_def] using h

private lemma isPOVM_map_cp {B₁ B₂ : Type*} [CStarAlgebra B₁] [PartialOrder B₁]
    [StarOrderedRing B₁] [CStarAlgebra B₂] [PartialOrder B₂] [StarOrderedRing B₂]
    {α : Type*} [Fintype α] (Λ : B₁ →CP B₂) (hΛ1 : Λ 1 = 1) {E : α → B₁} (hE : IsPOVM E) :
    IsPOVM (fun b ↦ Λ (E b)) :=
  (isPOVM_iff _).mpr ⟨fun b ↦ map_nonneg Λ (hE.nonneg b), by
    rw [← map_sum Λ, hE.sum_eq_one, hΛ1]⟩

private lemma tensor_densityState_factorizes {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    [CompleteSpace H₂] {σ₁ : H₁ →L[ℂ] H₁} {σ₂ : H₂ →L[ℂ] H₂} (hσ₁ : IsDensityOperator σ₁)
    (hσ₂ : IsDensityOperator σ₂)
    (S₁ S₂ : StarSubalgebra ℂ (HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂))
    (hS₁ : S₁ ≤ (HilbertTensor.includeLeftStarAlgHom ℂ H₁ H₂).range.topologicalClosure)
    (hS₂ : S₂ ≤ (HilbertTensor.includeRightStarAlgHom ℂ H₁ H₂).range.topologicalClosure)
    {u v : HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂} (hu : u ∈ S₁) (hv : v ∈ S₂) :
    densityState (HilbertTensor.mapL σ₁ σ₂) (isDensityOperator_mapL hσ₁ hσ₂) (u * v) =
      densityState (HilbertTensor.mapL σ₁ σ₂) (isDensityOperator_mapL hσ₁ hσ₂) u *
        densityState (HilbertTensor.mapL σ₁ σ₂) (isDensityOperator_mapL hσ₁ hσ₂) v := by
  let ρ := densityState (HilbertTensor.mapL σ₁ σ₂) (isDensityOperator_mapL hσ₁ hσ₂)
  have hρ_cont : Continuous ρ := (WeakDual.toStrongDual ρ).continuous
  have hbase (a : H₁ →L[ℂ] H₁) (c : H₂ →L[ℂ] H₂) :
      ρ (HilbertTensor.includeLeftStarAlgHom ℂ H₁ H₂ a *
          HilbertTensor.includeRightStarAlgHom ℂ H₁ H₂ c) =
        ρ (HilbertTensor.includeLeftStarAlgHom ℂ H₁ H₂ a) *
          ρ (HilbertTensor.includeRightStarAlgHom ℂ H₁ H₂ c) := by
    have hL : HilbertTensor.includeLeftStarAlgHom ℂ H₁ H₂ a = HilbertTensor.mapL a 1 := by
      simp [HilbertTensor.includeLeftStarAlgHom_apply, ContinuousLinearMap.one_def]
    have hR : HilbertTensor.includeRightStarAlgHom ℂ H₁ H₂ c = HilbertTensor.mapL 1 c := by
      simp [HilbertTensor.includeRightStarAlgHom_apply, ContinuousLinearMap.one_def]
    rw [hL, hR, ← HilbertTensor.mapL_mul, mul_one, one_mul]
    simp only [ρ, densityState_apply, operatorTrace_mapL_mul_mapL hσ₁ hσ₂, mul_one,
      hσ₁.operatorTrace_eq_one, hσ₂.operatorTrace_eq_one, one_mul]
  have hstep1 (c : H₂ →L[ℂ] H₂) :
      ρ (u * HilbertTensor.includeRightStarAlgHom ℂ H₁ H₂ c) =
        ρ u * ρ (HilbertTensor.includeRightStarAlgHom ℂ H₁ H₂ c) := by
    have hcl : IsClosed {w | ρ (w * HilbertTensor.includeRightStarAlgHom ℂ H₁ H₂ c) =
        ρ w * ρ (HilbertTensor.includeRightStarAlgHom ℂ H₁ H₂ c)} :=
      isClosed_eq (hρ_cont.comp (continuous_id.mul continuous_const))
        (hρ_cont.mul continuous_const)
    have hsub : ((HilbertTensor.includeLeftStarAlgHom ℂ H₁ H₂).range : Set _) ⊆
        {w | ρ (w * HilbertTensor.includeRightStarAlgHom ℂ H₁ H₂ c) =
          ρ w * ρ (HilbertTensor.includeRightStarAlgHom ℂ H₁ H₂ c)} := by
      rintro _ ⟨a, rfl⟩; exact hbase a c
    exact closure_minimal hsub hcl (hS₁ hu)
  have hcl2 : IsClosed {w | ρ (u * w) = ρ u * ρ w} :=
    isClosed_eq (hρ_cont.comp (continuous_const.mul continuous_id))
      (continuous_const.mul hρ_cont)
  have hsub2 : ((HilbertTensor.includeRightStarAlgHom ℂ H₁ H₂).range : Set _) ⊆
      {w | ρ (u * w) = ρ u * ρ w} := by
    rintro _ ⟨c, rfl⟩; exact hstep1 c
  exact closure_minimal hsub2 hcl2 (hS₂ hv)

private lemma nonneg_inner_of_nonneg_op {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {T : H →L[ℂ] H} (hT : 0 ≤ T) (x : H) :
    0 ≤ ⟪x, T x⟫_ℂ := by
  have hp := (ContinuousLinearMap.isPositive_iff_complex T).mp
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hT) x
  have hconj : ⟪x, T x⟫_ℂ = star ⟪T x, x⟫_ℂ := (inner_conj_symm _ _).symm
  rw [hconj, ← hp.1, Complex.star_def, Complex.conj_ofReal, Complex.nonneg_iff]
  exact ⟨by simpa using hp.2, (Complex.ofReal_im _).symm⟩

private lemma isHilbertSchmidt_sqrt_of_density {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {σ : H →L[ℂ] H} (hσ : IsDensityOperator σ) :
    (CFC.sqrt σ).IsHilbertSchmidt := by
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ H
  rw [ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ b,
    ContinuousLinearMap.hilbertSchmidtEnergy_ne_top_iff_summable]
  refine (ContinuousLinearMap.summable_norm_inner_apply_of_mem_traceClass
    hσ.mem_traceClass b).congr fun i ↦ ?_
  have hadj := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg σ)).adjoint_eq
  calc ‖⟪b i, σ (b i)⟫_ℂ‖
    _ = (⟪b i, σ (b i)⟫_ℂ).re :=
      congrArg Complex.re
        (Complex.eq_coe_norm_of_nonneg (nonneg_inner_of_nonneg_op hσ.nonneg (b i))).symm
    _ = (⟪b i, (CFC.sqrt σ * CFC.sqrt σ) (b i)⟫_ℂ).re := by
      rw [CFC.sqrt_mul_sqrt_self σ hσ.nonneg]
    _ = (⟪ContinuousLinearMap.adjoint (CFC.sqrt σ) (b i), CFC.sqrt σ (b i)⟫_ℂ).re := by
      rw [ContinuousLinearMap.adjoint_inner_left]; rfl
    _ = ‖CFC.sqrt σ (b i)‖ ^ 2 := by rw [hadj, inner_self_eq_norm_sq_to_K]; norm_cast

private lemma inner_gnsStarAlgHom_eq_tsum_sqrt {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {σ : H →L[ℂ] H} (hσ : IsDensityOperator σ)
    (e : HilbertBasis ι ℂ H) (x y T : H →L[ℂ] H) :
    let ω := stateToPositiveLinearMap (densityState σ hσ) (densityState_mem_stateSpace σ hσ)
    ⟪ω.toGNS x, ω.gnsStarAlgHom T (ω.toGNS y)⟫_ℂ =
      ∑' i : ι, ⟪x (CFC.sqrt σ (e i)), T (y (CFC.sqrt σ (e i)))⟫_ℂ := by
  intro ω
  let π := ω.gnsStarAlgHom
  let s : H →L[ℂ] H := CFC.sqrt σ
  have hs := isHilbertSchmidt_sqrt_of_density hσ
  have hs_adj : ContinuousLinearMap.adjoint s = s :=
    (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg σ)).adjoint_eq
  have h1 : ω.toGNS x = π x ω.gnsVector := by
    rw [ω.toGNS_apply, ← ω.gnsNonUnitalStarAlgHom_apply_gnsVector x]; rfl
  have h2 : ω.toGNS y = π y ω.gnsVector := by
    rw [ω.toGNS_apply, ← ω.gnsNonUnitalStarAlgHom_apply_gnsVector y]; rfl
  have h3 : π T (π y ω.gnsVector) = π (T * y) ω.gnsVector := by
    rw [map_mul]; rfl
  rw [h1, h2, h3, ω.inner_gnsStarAlgHom_gnsVector, stateToPositiveLinearMap_apply,
    ← mul_assoc, densityState_apply]
  have hcomm : (σ * (star x * T * y)).operatorTrace =
      (s * (star x * T * y) * s).operatorTrace := by
    rw [← CFC.sqrt_mul_sqrt_self σ hσ.nonneg, mul_assoc]
    exact hs.operatorTrace_comp_comm (hs.comp_right (star x * T * y))
  have htr : s * (star x * T * y) * s ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule :=
    hs.comp_mem_traceClass (hs.comp_left (star x * T * y))
  rw [hcomm, ← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass htr e]
  refine tsum_congr fun i ↦ ?_
  change ⟪e i, s (star x (T (y (s (e i)))))⟫_ℂ = ⟪x (s (e i)), T (y (s (e i)))⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_left, hs_adj, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]

private lemma continuousOn_wot_gns_inner_dense {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {σ : H →L[ℂ] H} (hσ : IsDensityOperator σ)
    (x y : H →L[ℂ] H) :
    let ω := stateToPositiveLinearMap (densityState σ hσ) (densityState_mem_stateSpace σ hσ)
    ContinuousOn
      (fun W : H →WOT[ℂ] H ↦
        ⟪ω.toGNS x, ContinuousLinearMapWOT.ofCLM (ω.gnsStarAlgHom W.toCLM) (ω.toGNS y)⟫_ℂ)
      (ContinuousLinearMapWOT.ofCLM '' Metric.closedBall (0 : H →L[ℂ] H) 1) := by
  intro ω
  obtain ⟨ι, e, _⟩ := exists_hilbertBasis ℂ H
  let s : H →L[ℂ] H := CFC.sqrt σ
  have hs := isHilbertSchmidt_sqrt_of_density hσ
  have heq : (fun W : H →WOT[ℂ] H ↦
        ⟪ω.toGNS x, ContinuousLinearMapWOT.ofCLM (ω.gnsStarAlgHom W.toCLM) (ω.toGNS y)⟫_ℂ) =
      fun W : H →WOT[ℂ] H ↦ ∑' i : ι, ⟪x (s (e i)), W (y (s (e i)))⟫_ℂ := by
    ext W; exact inner_gnsStarAlgHom_eq_tsum_sqrt hσ e x y W.toCLM
  rw [heq]
  refine continuousOn_tsum (u := fun i ↦ (‖x‖ * ‖y‖) * ‖s (e i)‖ ^ 2)
    (fun i ↦ (ContinuousLinearMapWOT.continuous_iff.mp continuous_id
      (y (s (e i))) (x (s (e i)))).continuousOn)
    ((hs.summable_norm_sq_apply e).mul_left _) fun i W hW ↦ ?_
  rcases hW with ⟨T, hT, rfl⟩
  rw [ContinuousLinearMapWOT.ofCLM_apply]
  rw [Metric.mem_closedBall, dist_zero_right] at hT
  calc ‖⟪x (s (e i)), T (y (s (e i)))⟫_ℂ‖
    _ ≤ ‖x (s (e i))‖ * ‖T (y (s (e i)))‖ := norm_inner_le_norm _ _
    _ ≤ (‖x‖ * ‖s (e i)‖) * (‖T‖ * ‖y (s (e i))‖) :=
      mul_le_mul (x.le_opNorm _) (T.le_opNorm _) (norm_nonneg _) (by positivity)
    _ ≤ (‖x‖ * ‖s (e i)‖) * (1 * (‖y‖ * ‖s (e i)‖)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hT (y.le_opNorm _) (norm_nonneg _) zero_le_one) (by positivity)
    _ = (‖x‖ * ‖y‖) * ‖s (e i)‖ ^ 2 := by ring

private lemma wot_inner_sub_decomp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →L[ℂ] E) (v x u y : E) :
    ⟪v, T u⟫_ℂ - ⟪x, T y⟫_ℂ = ⟪v - x, T u⟫_ℂ + ⟪x, T (u - y)⟫_ℂ := by
  rw [inner_sub_left, map_sub, inner_sub_right]; ring

private lemma wot_mul_lt_div_six {ε a b : ℝ} (hε : 0 < ε) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hba : b < ε / (6 * (a + 1))) : b * a < ε / 6 := by
  have ha1 : (0 : ℝ) < a + 1 := by linarith
  calc b * a ≤ b * (a + 1) := mul_le_mul_of_nonneg_left (by linarith) hb
    _ < (ε / (6 * (a + 1))) * (a + 1) := mul_lt_mul_of_pos_right hba ha1
    _ = ε / 6 := by field_simp [ha1.ne']

private lemma wot_approx_inner_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {T : E →L[ℂ] E} (hT : ‖T‖ ≤ 1) {v x u y : E} {ε : ℝ} (hε : 0 < ε)
    (hx : ‖v - x‖ < ε / (6 * (‖u‖ + 1))) (hy : ‖u - y‖ < ε / (6 * (‖x‖ + 1))) :
    ‖⟪v, T u⟫_ℂ - ⟪x, T y⟫_ℂ‖ < ε / 3 := by
  have hx' : ‖v - x‖ * ‖u‖ < ε / 6 := wot_mul_lt_div_six hε (norm_nonneg u) (norm_nonneg _) hx
  have hy' : ‖x‖ * ‖u - y‖ < ε / 6 := by
    rw [mul_comm]
    exact wot_mul_lt_div_six hε (norm_nonneg x) (norm_nonneg _) hy
  calc ‖⟪v, T u⟫_ℂ - ⟪x, T y⟫_ℂ‖
    _ = ‖⟪v - x, T u⟫_ℂ + ⟪x, T (u - y)⟫_ℂ‖ := by rw [wot_inner_sub_decomp]
    _ ≤ ‖⟪v - x, T u⟫_ℂ‖ + ‖⟪x, T (u - y)⟫_ℂ‖ := norm_add_le _ _
    _ ≤ ‖v - x‖ * ‖T u‖ + ‖x‖ * ‖T (u - y)‖ :=
      add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
    _ ≤ ‖v - x‖ * ‖u‖ + ‖x‖ * ‖u - y‖ :=
      add_le_add
        (mul_le_mul_of_nonneg_left
          ((T.le_opNorm u).trans (mul_le_of_le_one_left (norm_nonneg u) hT)) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left
          ((T.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hT)) (norm_nonneg _))
    _ < ε / 6 + ε / 6 := add_lt_add hx' hy'
    _ = ε / 3 := by ring

private lemma continuousOn_wot_of_starAlgHom_dense {H G : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    (toGNS : (H →L[ℂ] H) → G) (ht : DenseRange toGNS)
    (π : (H →L[ℂ] H) →⋆ₐ[ℂ] (G →L[ℂ] G))
    (hinner : ∀ x y : H →L[ℂ] H,
      ContinuousOn
        (fun W : H →WOT[ℂ] H ↦
          ⟪toGNS x, ContinuousLinearMapWOT.ofCLM (π W.toCLM) (toGNS y)⟫_ℂ)
        (ContinuousLinearMapWOT.ofCLM '' Metric.closedBall (0 : H →L[ℂ] H) 1)) :
    ContinuousOn
      (fun W : H →WOT[ℂ] H ↦ ContinuousLinearMapWOT.ofCLM (π W.toCLM))
      (ContinuousLinearMapWOT.ofCLM '' Metric.closedBall (0 : H →L[ℂ] H) 1) := by
  let K : Set (H →WOT[ℂ] H) :=
    ContinuousLinearMapWOT.ofCLM '' Metric.closedBall (0 : H →L[ℂ] H) 1
  let Φ : (H →WOT[ℂ] H) → (G →WOT[ℂ] G) := fun W ↦ ContinuousLinearMapWOT.ofCLM (π W.toCLM)
  have hK_norm : ∀ W ∈ K, ‖W.toCLM‖ ≤ 1 := by
    rintro _ ⟨T, hT, rfl⟩
    rw [ContinuousLinearMapWOT.toCLM_ofCLM]
    rwa [Metric.mem_closedBall, dist_zero_right] at hT
  rw [ContinuousLinearMapWOT.continuousOn_iff]
  intro u v W₀ hW₀
  rw [Metric.continuousWithinAt_iff']
  intro ε hε
  obtain ⟨x, hx⟩ := Metric.denseRange_iff.mp ht v (ε / (6 * (‖u‖ + 1))) (by positivity)
  obtain ⟨y, hy⟩ := Metric.denseRange_iff.mp ht u (ε / (6 * (‖toGNS x‖ + 1))) (by positivity)
  rw [dist_eq_norm] at hx hy
  have hxy := Metric.continuousWithinAt_iff'.mp (hinner x y W₀ hW₀) (ε / 3) (by positivity)
  have hbound (W : H →WOT[ℂ] H) (hW : W ∈ K) :
      ‖⟪v, Φ W u⟫_ℂ - ⟪toGNS x, Φ W (toGNS y)⟫_ℂ‖ < ε / 3 := by
    change ‖⟪v, π W.toCLM u⟫_ℂ - ⟪toGNS x, π W.toCLM (toGNS y)⟫_ℂ‖ < ε / 3
    have hT1 : ‖π W.toCLM‖ ≤ 1 :=
      (NonUnitalStarAlgHom.norm_apply_le π W.toCLM).trans (hK_norm W hW)
    exact wot_approx_inner_bound hT1 hε hx hy
  filter_upwards [eventually_mem_nhdsWithin, hxy] with W hWK hmid
  rw [dist_eq_norm] at hmid ⊢
  have htri : ‖⟪v, Φ W u⟫_ℂ - ⟪v, Φ W₀ u⟫_ℂ‖ ≤
      ‖⟪v, Φ W u⟫_ℂ - ⟪toGNS x, Φ W (toGNS y)⟫_ℂ‖ +
        ‖⟪toGNS x, Φ W (toGNS y)⟫_ℂ - ⟪toGNS x, Φ W₀ (toGNS y)⟫_ℂ‖ +
        ‖⟪toGNS x, Φ W₀ (toGNS y)⟫_ℂ - ⟪v, Φ W₀ u⟫_ℂ‖ := by
    have heq : ⟪v, Φ W u⟫_ℂ - ⟪v, Φ W₀ u⟫_ℂ =
        (⟪v, Φ W u⟫_ℂ - ⟪toGNS x, Φ W (toGNS y)⟫_ℂ) +
          (⟪toGNS x, Φ W (toGNS y)⟫_ℂ - ⟪toGNS x, Φ W₀ (toGNS y)⟫_ℂ) +
          (⟪toGNS x, Φ W₀ (toGNS y)⟫_ℂ - ⟪v, Φ W₀ u⟫_ℂ) := by ring
    rw [heq]; exact norm_add₃_le
  have hb1 := hbound W hWK
  have hb2 := hbound W₀ hW₀
  rw [norm_sub_rev] at hb2
  linarith

private lemma continuousOn_wot_gnsStarAlgHom {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {σ : H →L[ℂ] H} (hσ : IsDensityOperator σ) :
    let ω := stateToPositiveLinearMap (densityState σ hσ) (densityState_mem_stateSpace σ hσ)
    ContinuousOn
      (fun W : H →WOT[ℂ] H ↦ ContinuousLinearMapWOT.ofCLM (ω.gnsStarAlgHom W.toCLM))
      (ContinuousLinearMapWOT.ofCLM '' Metric.closedBall (0 : H →L[ℂ] H) 1) := by
  intro ω
  exact continuousOn_wot_of_starAlgHom_dense ω.toGNS ω.denseRange_toGNS ω.gnsStarAlgHom
    (continuousOn_wot_gns_inner_dense hσ)

private lemma gnsStarAlgHom_mem_adjoin_of_densityState {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {σ : H →L[ℂ] H} (hσ : IsDensityOperator σ)
    (S : StarSubalgebra ℂ (H →L[ℂ] H)) {b : H →L[ℂ] H}
    (hb : b ∈ VonNeumannAlgebra.adjoin (S : Set (H →L[ℂ] H))) :
    let hρ := densityState_mem_stateSpace σ hσ
    (stateToPositiveLinearMap (densityState σ hσ) hρ).gnsStarAlgHom b ∈
      VonNeumannAlgebra.adjoin
        ((stateToPositiveLinearMap (densityState σ hσ) hρ).gnsStarAlgHom ''
          (S : Set (H →L[ℂ] H))) := by
  let ρ := densityState σ hσ
  let hρ := densityState_mem_stateSpace σ hσ
  let ω := stateToPositiveLinearMap ρ hρ
  let π := ω.gnsStarAlgHom
  let M : VonNeumannAlgebra ω.GNS := VonNeumannAlgebra.adjoin (π '' (S : Set (H →L[ℂ] H)))
  let r : ℝ := max 1 ‖b‖
  have hr : 0 < r := zero_lt_one.trans_le (le_max_left 1 ‖b‖)
  let b₀ : H →L[ℂ] H := ((r⁻¹ : ℝ) : ℂ) • b
  have hb₀_mem : b₀ ∈ (S : Set (H →L[ℂ] H)).centralizer.centralizer := by
    rw [← VonNeumannAlgebra.coe_adjoin_of_star_subset (StarMemClass.star_coe_eq S).subset]
    exact SMulMemClass.smul_mem _ hb
  have hb₀_ball : b₀ ∈ Metric.closedBall (0 : H →L[ℂ] H) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_inv, abs_of_pos hr]
    exact inv_mul_le_one_of_le₀ (le_max_right 1 ‖b‖) hr.le
  have hb₀_wot : ContinuousLinearMapWOT.ofCLM b₀ ∈
      closure (ContinuousLinearMapWOT.ofCLM ''
        ((S : Set (H →L[ℂ] H)) ∩ Metric.closedBall 0 1)) := by
    rw [S.closure_image_ofCLM_inter_closedBall]; exact ⟨b₀, ⟨hb₀_mem, hb₀_ball⟩, rfl⟩
  let K : Set (H →WOT[ℂ] H) :=
    ContinuousLinearMapWOT.ofCLM '' Metric.closedBall (0 : H →L[ℂ] H) 1
  let Φ : (H →WOT[ℂ] H) → (ω.GNS →WOT[ℂ] ω.GNS) :=
    fun W ↦ ContinuousLinearMapWOT.ofCLM (π W.toCLM)
  let t : Set (H →WOT[ℂ] H) :=
    ContinuousLinearMapWOT.ofCLM '' ((S : Set (H →L[ℂ] H)) ∩ Metric.closedBall 0 1)
  have hsub_K : t ⊆ K := Set.image_mono Set.inter_subset_right
  have hb₀_in_K : ContinuousLinearMapWOT.ofCLM b₀ ∈ K := ⟨b₀, hb₀_ball, rfl⟩
  have hne : (𝓝[t] (ContinuousLinearMapWOT.ofCLM b₀)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp hb₀_wot
  have htend : Tendsto Φ (𝓝[t] (ContinuousLinearMapWOT.ofCLM b₀))
      (𝓝 (Φ (ContinuousLinearMapWOT.ofCLM b₀))) :=
    ((continuousOn_wot_gnsStarAlgHom hσ _ hb₀_in_K).mono hsub_K).tendsto
  have hmem_cl : Φ (ContinuousLinearMapWOT.ofCLM b₀) ∈
      closure (ContinuousLinearMapWOT.ofCLM '' (M : Set (ω.GNS →L[ℂ] ω.GNS))) :=
    @mem_closure_of_tendsto _ _ _ _ _ Φ _ hne htend <|
      eventually_nhdsWithin_of_forall fun _ hw ↦ by
        rcases hw with ⟨x, ⟨hxS, _⟩, rfl⟩
        exact ⟨π x, VonNeumannAlgebra.subset_adjoin _ ⟨x, hxS, rfl⟩, by simp [Φ]⟩
  rw [(VonNeumannAlgebra.isClosed_image_ofCLM M).closure_eq,
    ContinuousLinearMapWOT.ofCLM_injective.mem_set_image] at hmem_cl
  have hb₀_M : π b₀ ∈ M := by
    simpa [Φ, ContinuousLinearMapWOT.toCLM_ofCLM] using hmem_cl
  have hb_eq : b = (r : ℂ) • b₀ := by
    simp only [b₀, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hr.ne', Complex.ofReal_one,
      one_smul]
  change π b ∈ M
  rw [hb_eq, map_smul]
  exact SMulMemClass.smul_mem _ hb₀_M

private lemma spatialVNAlgTensor_eq_adjoin_map_union {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (calBA : StarSubalgebra ℂ (H₁ →L[ℂ] H₁)) (calBC : StarSubalgebra ℂ (H₂ →L[ℂ] H₂)) :
    spatialVNAlgTensor calBA calBC =
      VonNeumannAlgebra.adjoin
        ((StarAlgebra.adjoin ℂ
          (((calBA.map (HilbertTensor.includeLeftStarAlgHom ℂ H₁ H₂)).topologicalClosure :
              Set (HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂)) ∪
            (calBC.map (HilbertTensor.includeRightStarAlgHom ℂ H₁ H₂)).topologicalClosure) :
            StarSubalgebra ℂ _) : Set _) := by
  let calBA' := (calBA.map (HilbertTensor.includeLeftStarAlgHom ℂ H₁ H₂)).topologicalClosure
  let calBC' := (calBC.map (HilbertTensor.includeRightStarAlgHom ℂ H₁ H₂)).topologicalClosure
  let S : StarSubalgebra ℂ _ := StarAlgebra.adjoin ℂ
    ((calBA' : Set (HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂)) ∪ (calBC' : Set _))
  refine le_antisymm ?_ ?_
  · rw [spatialVNAlgTensor_eq_adjoin_mapL, VonNeumannAlgebra.adjoin_le_iff]
    rintro _ ⟨bA, hbA, bC, hbC, rfl⟩
    have hmul : HilbertTensor.mapL bA bC =
        HilbertTensor.includeLeftStarAlgHom ℂ H₁ H₂ bA *
          HilbertTensor.includeRightStarAlgHom ℂ H₁ H₂ bC := by
      simp only [HilbertTensor.includeLeftStarAlgHom_apply,
        HilbertTensor.includeRightStarAlgHom_apply, ← ContinuousLinearMap.one_def,
        ← HilbertTensor.mapL_mul, mul_one, one_mul]
    rw [hmul]
    exact VonNeumannAlgebra.subset_adjoin _ <| S.mul_mem
      (StarAlgebra.subset_adjoin ℂ _ (Or.inl (StarSubalgebra.le_topologicalClosure _
        ⟨bA, hbA, rfl⟩)))
      (StarAlgebra.subset_adjoin ℂ _ (Or.inr (StarSubalgebra.le_topologicalClosure _
        ⟨bC, hbC, rfl⟩)))
  · rw [VonNeumannAlgebra.adjoin_le_iff]
    change S ≤ (spatialVNAlgTensor calBA calBC).toStarSubalgebra
    rw [StarAlgebra.adjoin_le_iff]
    rintro _ (hx | hx)
    · have hle : calBA' ≤ (spatialVNAlgTensor calBA calBC).toStarSubalgebra :=
        StarSubalgebra.topologicalClosure_minimal (by
          rintro _ ⟨bA, hbA, rfl⟩
          change HilbertTensor.includeLeftStarAlgHom ℂ H₁ H₂ bA ∈
            (spatialVNAlgTensor calBA calBC).toStarSubalgebra
          rw [HilbertTensor.includeLeftStarAlgHom_apply, ← ContinuousLinearMap.one_def,
            spatialVNAlgTensor_def]
          exact VonNeumannAlgebra.mapL_one_right_mem_tensor
            (VonNeumannAlgebra.adjoin (calBC : Set (H₂ →L[ℂ] H₂)))
            (VonNeumannAlgebra.subset_adjoin _ hbA))
          (VonNeumannAlgebra.isClosed _)
      exact hle hx
    · have hle : calBC' ≤ (spatialVNAlgTensor calBA calBC).toStarSubalgebra :=
        StarSubalgebra.topologicalClosure_minimal (by
          rintro _ ⟨bC, hbC, rfl⟩
          change HilbertTensor.includeRightStarAlgHom ℂ H₁ H₂ bC ∈
            (spatialVNAlgTensor calBA calBC).toStarSubalgebra
          rw [HilbertTensor.includeRightStarAlgHom_apply, ← ContinuousLinearMap.one_def,
            spatialVNAlgTensor_def]
          exact VonNeumannAlgebra.mapL_one_left_mem_tensor
            (VonNeumannAlgebra.adjoin (calBA : Set (H₁ →L[ℂ] H₁)))
            (VonNeumannAlgebra.subset_adjoin _ hbC))
          (VonNeumannAlgebra.isClosed _)
      exact hle hx

private lemma gnsStarAlgHom_mem_adjoin_union_of_spatialVNAlgTensor {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {σ : HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂} (hσ : IsDensityOperator σ)
    (calBA : StarSubalgebra ℂ (H₁ →L[ℂ] H₁)) (calBC : StarSubalgebra ℂ (H₂ →L[ℂ] H₂))
    {b : HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂}
    (hb : b ∈ spatialVNAlgTensor calBA calBC) :
    let hρ := densityState_mem_stateSpace σ hσ
    let ω := stateToPositiveLinearMap (densityState σ hσ) hρ
    let calBA' := (calBA.map (HilbertTensor.includeLeftStarAlgHom ℂ H₁ H₂)).topologicalClosure
    let calBC' := (calBC.map (HilbertTensor.includeRightStarAlgHom ℂ H₁ H₂)).topologicalClosure
    ω.gnsStarAlgHom b ∈
      VonNeumannAlgebra.adjoin (ω.gnsStarAlgHom ''
        ((calBA' : Set (HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂)) ∪
          (calBC' : Set _))) := by
  intro hρ ω calBA' calBC'
  let S : StarSubalgebra ℂ _ := StarAlgebra.adjoin ℂ
    ((calBA' : Set (HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂)) ∪ (calBC' : Set _))
  rw [spatialVNAlgTensor_eq_adjoin_map_union calBA calBC] at hb
  have hmem := gnsStarAlgHom_mem_adjoin_of_densityState hσ S hb
  refine (VonNeumannAlgebra.adjoin_le_iff.mpr ?_) hmem
  rintro _ ⟨x, hxS, rfl⟩
  let N := VonNeumannAlgebra.adjoin (ω.gnsStarAlgHom ''
    ((calBA' : Set (HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂)) ∪ (calBC' : Set _)))
  change ω.gnsStarAlgHom x ∈ N
  exact (StarAlgebra.adjoin_le_iff.mpr fun w hw ↦
    VonNeumannAlgebra.subset_adjoin _ ⟨w, hw, rfl⟩ :
      S ≤ N.toStarSubalgebra.comap ω.gnsStarAlgHom) hxS

private lemma commute_incL_spatialVNAlgTensor {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {calA calBA : StarSubalgebra ℂ (H₁ →L[ℂ] H₁)} (calBC : StarSubalgebra ℂ (H₂ →L[ℂ] H₂))
    (hABA : ∀ a ∈ calA, ∀ bA ∈ calBA, Commute a bA)
    {a : H₁ →L[ℂ] H₁} (ha : a ∈ calA)
    {b : HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂}
    (hb : b ∈ spatialVNAlgTensor calBA calBC) :
    Commute (HilbertTensor.mapL a 1) b := by
  have hmem : HilbertTensor.mapL a (1 : H₂ →L[ℂ] H₂) ∈
      (spatialVNAlgTensor calBA calBC).commutant := by
    rw [spatialVNAlgTensor_def, VonNeumannAlgebra.mem_commutant_tensor_iff_factors]
    refine ⟨fun bA hbA ↦ ?_, fun bC _ ↦ by
      simp only [Commute, SemiconjBy, ← HilbertTensor.mapL_mul, mul_one, one_mul]⟩
    have ha_comm : a ∈ (VonNeumannAlgebra.adjoin (calBA : Set _)).commutant := by
      rw [← SetLike.mem_coe, VonNeumannAlgebra.coe_commutant_adjoin,
        Set.union_eq_left.mpr (StarMemClass.star_coe_eq _).subset, Set.mem_centralizer_iff]
      exact fun bA' hbA' ↦ (hABA a ha bA' hbA').symm.eq
    have hac := VonNeumannAlgebra.mem_commutant_iff.mp ha_comm bA hbA
    simp only [Commute, SemiconjBy, ← HilbertTensor.mapL_mul, hac.symm, mul_one]
  exact (VonNeumannAlgebra.mem_commutant_iff.mp hmem b hb).symm

private lemma commute_spatialVNAlgTensor_incR {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (calBA : StarSubalgebra ℂ (H₁ →L[ℂ] H₁)) {calBC calC : StarSubalgebra ℂ (H₂ →L[ℂ] H₂)}
    (hBCC : ∀ bC ∈ calBC, ∀ c ∈ calC, Commute bC c)
    {b : HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂}
    (hb : b ∈ spatialVNAlgTensor calBA calBC) {c : H₂ →L[ℂ] H₂} (hc : c ∈ calC) :
    Commute b (HilbertTensor.mapL 1 c) := by
  have hmem : HilbertTensor.mapL (1 : H₁ →L[ℂ] H₁) c ∈
      (spatialVNAlgTensor calBA calBC).commutant := by
    rw [spatialVNAlgTensor_def, VonNeumannAlgebra.mem_commutant_tensor_iff_factors]
    refine ⟨fun bA _ ↦ by
      simp only [Commute, SemiconjBy, ← HilbertTensor.mapL_mul, mul_one, one_mul], fun bC hbC ↦ ?_⟩
    have hc_comm : c ∈ (VonNeumannAlgebra.adjoin (calBC : Set _)).commutant := by
      rw [← SetLike.mem_coe, VonNeumannAlgebra.coe_commutant_adjoin,
        Set.union_eq_left.mpr (StarMemClass.star_coe_eq _).subset, Set.mem_centralizer_iff]
      exact fun bC' hbC' ↦ (hBCC bC' hbC' c hc).eq
    have hcc := VonNeumannAlgebra.mem_commutant_iff.mp hc_comm bC hbC
    simp only [Commute, SemiconjBy, ← HilbertTensor.mapL_mul, hcc.symm, mul_one]
  exact VonNeumannAlgebra.mem_commutant_iff.mp hmem b hb

private lemma commute_topologicalClosure_incL_incR {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (S₁ : StarSubalgebra ℂ (H₁ →L[ℂ] H₁)) (S₂ : StarSubalgebra ℂ (H₂ →L[ℂ] H₂)) :
    ∀ u ∈ (S₁.map (HilbertTensor.includeLeftStarAlgHom ℂ H₁ H₂)).topologicalClosure,
      ∀ v ∈ (S₂.map (HilbertTensor.includeRightStarAlgHom ℂ H₁ H₂)).topologicalClosure,
        Commute u v := fun u hu v hv ↦ by
  let incL := HilbertTensor.includeLeftStarAlgHom ℂ H₁ H₂
  let incR := HilbertTensor.includeRightStarAlgHom ℂ H₁ H₂
  have h1 (y : H₂ →L[ℂ] H₂) : Commute u (incR y) :=
    closure_minimal (by
      rintro _ ⟨x, _, rfl⟩
      change Commute (incL x) (incR y)
      simp only [incL, incR, Commute, SemiconjBy, HilbertTensor.includeLeftStarAlgHom_apply,
        HilbertTensor.includeRightStarAlgHom_apply, ← ContinuousLinearMap.one_def,
        ← HilbertTensor.mapL_mul, mul_one, one_mul])
      (isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)) hu
  exact closure_minimal (by rintro _ ⟨y, _, rfl⟩; exact h1 y)
    (isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)) hv

private lemma commute_topologicalClosure_incL_incL {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (S₁ S₂ : StarSubalgebra ℂ (H₁ →L[ℂ] H₁)) (h : ∀ u ∈ S₁, ∀ v ∈ S₂, Commute u v) :
    ∀ u ∈ (S₁.map (HilbertTensor.includeLeftStarAlgHom ℂ H₁ H₂)).topologicalClosure,
      ∀ v ∈ (S₂.map (HilbertTensor.includeLeftStarAlgHom ℂ H₁ H₂)).topologicalClosure,
        Commute u v := fun u hu v hv ↦ by
  let incL := HilbertTensor.includeLeftStarAlgHom ℂ H₁ H₂
  have h1 (y : H₁ →L[ℂ] H₁) (hy : y ∈ S₂) : Commute u (incL y) :=
    closure_minimal (by rintro _ ⟨x, hx, rfl⟩; exact (h x hx y hy).map incL)
      (isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)) hu
  exact closure_minimal (by rintro _ ⟨y, hy, rfl⟩; exact h1 y hy)
    (isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)) hv

private lemma commute_topologicalClosure_incR_incR {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (S₁ S₂ : StarSubalgebra ℂ (H₂ →L[ℂ] H₂)) (h : ∀ u ∈ S₁, ∀ v ∈ S₂, Commute u v) :
    ∀ u ∈ (S₁.map (HilbertTensor.includeRightStarAlgHom ℂ H₁ H₂)).topologicalClosure,
      ∀ v ∈ (S₂.map (HilbertTensor.includeRightStarAlgHom ℂ H₁ H₂)).topologicalClosure,
        Commute u v := fun u hu v hv ↦ by
  let incR := HilbertTensor.includeRightStarAlgHom ℂ H₁ H₂
  have h1 (y : H₂ →L[ℂ] H₂) (hy : y ∈ S₂) : Commute u (incR y) :=
    closure_minimal (by rintro _ ⟨x, hx, rfl⟩; exact (h x hx y hy).map incR)
      (isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)) hu
  exact closure_minimal (by rintro _ ⟨y, hy, rfl⟩; exact h1 y hy)
    (isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)) hv

private lemma isStarProjection_rankOne_of_norm_eq_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {ψ : E} (hψ : ‖ψ‖ = 1) :
    IsStarProjection (InnerProductSpace.rankOne ℂ ψ ψ) :=
  ⟨by change InnerProductSpace.rankOne ℂ ψ ψ * InnerProductSpace.rankOne ℂ ψ ψ = _
      rw [ContinuousLinearMap.mul_def, InnerProductSpace.rankOne_comp_rankOne,
        inner_self_eq_norm_sq_to_K, hψ]; simp,
   by rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, InnerProductSpace.adjoint_rankOne]⟩

private lemma mapL_rankOne_rankOne {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (x : E) (y : F) :
    HilbertTensor.mapL (InnerProductSpace.rankOne ℂ x x) (InnerProductSpace.rankOne ℂ y y) =
      InnerProductSpace.rankOne ℂ (HilbertTensor.tmul ℂ x y) (HilbertTensor.tmul ℂ x y) :=
  HilbertTensor.hom_ext fun u v ↦ by
    rw [HilbertTensor.mapL_tmul, InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply,
      InnerProductSpace.rankOne_apply, HilbertTensor.smul_tmul', HilbertTensor.tmul_smul,
      smul_smul, HilbertTensor.inner_tmul, mul_comm]

private lemma threePartyTensorOp_left {H_A H_BA H_BC H_C : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A]
    [NormedAddCommGroup H_BA] [InnerProductSpace ℂ H_BA]
    [NormedAddCommGroup H_BC] [InnerProductSpace ℂ H_BC]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C] (a : H_A →L[ℂ] H_A) :
    threePartyTensorOp a (1 : HilbertTensor ℂ H_BA H_BC →L[ℂ] HilbertTensor ℂ H_BA H_BC)
      (1 : H_C →L[ℂ] H_C) = HilbertTensor.mapL (HilbertTensor.mapL a 1) 1 := by
  rw [← HilbertTensor.mapL_one_one (𝕜 := ℂ) (E := H_BA) (F := H_BC), threePartyTensorOp_mapL,
    HilbertTensor.mapL_one_one]

private lemma threePartyTensorOp_right {H_A H_BA H_BC H_C : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A]
    [NormedAddCommGroup H_BA] [InnerProductSpace ℂ H_BA]
    [NormedAddCommGroup H_BC] [InnerProductSpace ℂ H_BC]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C] (c : H_C →L[ℂ] H_C) :
    threePartyTensorOp (1 : H_A →L[ℂ] H_A)
      (1 : HilbertTensor ℂ H_BA H_BC →L[ℂ] HilbertTensor ℂ H_BA H_BC) c =
      HilbertTensor.mapL 1 (HilbertTensor.mapL 1 c) := by
  rw [← HilbertTensor.mapL_one_one (𝕜 := ℂ) (E := H_BA) (F := H_BC), threePartyTensorOp_mapL,
    HilbertTensor.mapL_one_one]

private lemma povmCStarSubalgebra_le_includeLeft {H₁ H₂ X A : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (EA : X → A → HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂)
    (hEA : ∀ x a, ∃ a₀ : H₁ →L[ℂ] H₁, EA x a = HilbertTensor.includeLeftStarAlgHom ℂ H₁ H₂ a₀) :
    povmCStarSubalgebra EA ≤
      (HilbertTensor.includeLeftStarAlgHom ℂ H₁ H₂).range.topologicalClosure := by
  rw [povmCStarSubalgebra_def]
  refine StarSubalgebra.topologicalClosure_minimal ?_ (StarSubalgebra.isClosed_topologicalClosure _)
  rw [StarAlgebra.adjoin_le_iff]
  rintro _ ⟨x, a, rfl⟩
  obtain ⟨a₀, ha₀⟩ := hEA x a
  exact StarSubalgebra.le_topologicalClosure _ ⟨a₀, ha₀.symm⟩

private lemma povmCStarSubalgebra_le_includeRight {H₁ H₂ Z C : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (EC : Z → C → HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂)
    (hEC : ∀ z c, ∃ c₀ : H₂ →L[ℂ] H₂, EC z c = HilbertTensor.includeRightStarAlgHom ℂ H₁ H₂ c₀) :
    povmCStarSubalgebra EC ≤
      (HilbertTensor.includeRightStarAlgHom ℂ H₁ H₂).range.topologicalClosure := by
  rw [povmCStarSubalgebra_def]
  refine StarSubalgebra.topologicalClosure_minimal ?_ (StarSubalgebra.isClosed_topologicalClosure _)
  rw [StarAlgebra.adjoin_le_iff]
  rintro _ ⟨z, c, rfl⟩
  obtain ⟨c₀, hc₀⟩ := hEC z c
  exact StarSubalgebra.le_topologicalClosure _ ⟨c₀, hc₀.symm⟩

end Helpers

/-! ### 2. Steps 1, 2, 3 and Corollaries 6–8 (Arbitrary Dimension) -/

section ArbitraryDimEquivalences

universe uX uY uZ uA uB uC w

variable {X : Type uX} {Y : Type uY} {Z : Type uZ}
  {A : Type uA} {B : Type uB} {C : Type uC}
  [Fintype A] [Fintype B] [Fintype C]

private lemma isBilocalTensorRealization_to_reduced {p : X → Y → Z → A → B → C → ℝ}
    {H_A H_BA H_BC H_C : Type w} [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A]
    [CompleteSpace H_A] [NormedAddCommGroup H_BA] [InnerProductSpace ℂ H_BA] [CompleteSpace H_BA]
    [NormedAddCommGroup H_BC] [InnerProductSpace ℂ H_BC] [CompleteSpace H_BC]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C] [CompleteSpace H_C]
    {EA : X → A → H_A →L[ℂ] H_A}
    {EB : Y → B → HilbertTensor ℂ H_BA H_BC →L[ℂ] HilbertTensor ℂ H_BA H_BC}
    {EC : Z → C → H_C →L[ℂ] H_C}
    {σ_ABA : HilbertTensor ℂ H_A H_BA →L[ℂ] HilbertTensor ℂ H_A H_BA}
    {σ_BCC : HilbertTensor ℂ H_BC H_C →L[ℂ] HilbertTensor ℂ H_BC H_C}
    (hreal : IsBilocalTensorRealization p EA EB EC σ_ABA σ_BCC) :
    IsBilocalReducedCorrelation.{uX, uY, uZ, uA, uB, uC, w} p := by
  obtain ⟨hEA, hEB, hEC, hσA, hσC, hp_eq⟩ :=
    (isBilocalTensorRealization_iff p EA EB EC σ_ABA σ_BCC).mp hreal
  let H1 := HilbertTensor ℂ H_A H_BA
  let H2 := HilbertTensor ℂ H_BC H_C
  let H := HilbertTensor ℂ H1 H2
  let EA' : X → A → H →L[ℂ] H := fun x a ↦ threePartyTensorOp (EA x a) 1 1
  let EB' : Y → B → H →L[ℂ] H := fun y b ↦ threePartyTensorOp 1 (EB y b) 1
  let EC' : Z → C → H →L[ℂ] H := fun z c ↦ threePartyTensorOp 1 1 (EC z c)
  have hEA'_eq (x : X) (a : A) :
      EA' x a = HilbertTensor.includeLeftStarAlgHom ℂ H1 H2
        (HilbertTensor.includeLeftStarAlgHom ℂ H_A H_BA (EA x a)) := by
    dsimp only [EA', H1, H2]
    rw [threePartyTensorOp_left]
    simp only [HilbertTensor.includeLeftStarAlgHom_apply, ContinuousLinearMap.one_def]
  have hEC'_eq (z : Z) (c : C) :
      EC' z c = HilbertTensor.includeRightStarAlgHom ℂ H1 H2
        (HilbertTensor.includeRightStarAlgHom ℂ H_BC H_C (EC z c)) := by
    dsimp only [EC', H1, H2]
    rw [threePartyTensorOp_right]
    simp only [HilbertTensor.includeRightStarAlgHom_apply, ContinuousLinearMap.one_def]
  have hEA'_povm (x : X) : IsPOVM (EA' x) := by
    have h := (hEA x).map_starAlgHom ((HilbertTensor.includeLeftStarAlgHom ℂ H1 H2).comp
      (HilbertTensor.includeLeftStarAlgHom ℂ H_A H_BA))
    have hfun : EA' x = fun a ↦
        ((HilbertTensor.includeLeftStarAlgHom ℂ H1 H2).comp
          (HilbertTensor.includeLeftStarAlgHom ℂ H_A H_BA)) (EA x a) := funext (hEA'_eq x)
    rw [hfun]; exact h
  have hEC'_povm (z : Z) : IsPOVM (EC' z) := by
    have h := (hEC z).map_starAlgHom ((HilbertTensor.includeRightStarAlgHom ℂ H1 H2).comp
      (HilbertTensor.includeRightStarAlgHom ℂ H_BC H_C))
    have hfun : EC' z = fun c ↦
        ((HilbertTensor.includeRightStarAlgHom ℂ H1 H2).comp
          (HilbertTensor.includeRightStarAlgHom ℂ H_BC H_C)) (EC z c) := funext (hEC'_eq z)
    rw [hfun]; exact h
  have hEB'_povm (y : Y) : IsPOVM (EB' y) := by
    refine (isPOVM_iff _).mpr ⟨fun b ↦
      threePartyTensorOp_nonneg zero_le_one ((hEB y).isPOVM.nonneg b) zero_le_one, ?_⟩
    have hsum : ∑ b : B, EB' y b = threePartyTensorOp 1 (∑ b : B, EB y b) 1 := by
      have hlin : ∀ s : Finset B, ∑ b ∈ s, EB' y b = threePartyTensorOp 1 (∑ b ∈ s, EB y b) 1 := by
        intro s; classical
        induction s using Finset.induction_on with
        | empty =>
          ext v; simp [threePartyTensorOp_def, HilbertTensor.mapL_zero_left,
            HilbertTensor.mapL_zero_right]
        | insert b s hb ih =>
          rw [Finset.sum_insert hb, ih, Finset.sum_insert hb]
          ext v; simp [EB', threePartyTensorOp_def, HilbertTensor.mapL_add_left,
            HilbertTensor.mapL_add_right]
      exact hlin Finset.univ
    rw [hsum, (hEB y).isPOVM.sum_eq_one, threePartyTensorOp_one]
  let ρ := densityState (HilbertTensor.mapL σ_ABA σ_BCC) (isDensityOperator_mapL hσA hσC)
  have hleL : povmCStarSubalgebra EA' ≤
      (HilbertTensor.includeLeftStarAlgHom ℂ H1 H2).range.topologicalClosure :=
    povmCStarSubalgebra_le_includeLeft EA' fun x a ↦ ⟨_, hEA'_eq x a⟩
  have hleR : povmCStarSubalgebra EC' ≤
      (HilbertTensor.includeRightStarAlgHom ℂ H1 H2).range.topologicalClosure :=
    povmCStarSubalgebra_le_includeRight EC' fun z c ↦ ⟨_, hEC'_eq z c⟩
  refine (isBilocalReducedCorrelation_iff p).mpr
    ⟨H →L[ℂ] H, inferInstance, inferInstance, inferInstance,
      povmCStarSubalgebra EA', povmCStarSubalgebra EB', povmCStarSubalgebra EC',
      isClosed_povmCStarSubalgebra EA', isClosed_povmCStarSubalgebra EB',
      isClosed_povmCStarSubalgebra EC', EA', EB', EC', ρ,
      (isBilocalReducedRealization_iff _ _ _ _ _ _ _ _).mpr
      ⟨commute_povmCStarSubalgebra_of_gens
          (fun x a ↦ IsSelfAdjoint.of_nonneg ((hEA'_povm x).nonneg a))
          fun x a y b ↦ by
            rw [Commute, SemiconjBy, ← threePartyTensorOp_mul, ← threePartyTensorOp_mul]; simp,
        commute_povmCStarSubalgebra_of_gens
          (fun y b ↦ IsSelfAdjoint.of_nonneg ((hEB'_povm y).nonneg b))
          fun y b z c ↦ by
            rw [Commute, SemiconjBy, ← threePartyTensorOp_mul, ← threePartyTensorOp_mul]; simp,
        commute_povmCStarSubalgebra_of_gens
          (fun x a ↦ IsSelfAdjoint.of_nonneg ((hEA'_povm x).nonneg a))
          fun x a z c ↦ by
            rw [Commute, SemiconjBy, ← threePartyTensorOp_mul, ← threePartyTensorOp_mul]; simp,
        fun x ↦ (isSubalgebraPOVM_iff _ _).mpr ⟨hEA'_povm x, mem_povmCStarSubalgebra EA' x⟩,
        fun y ↦ (isSubalgebraPOVM_iff _ _).mpr ⟨hEB'_povm y, mem_povmCStarSubalgebra EB' y⟩,
        fun z ↦ (isSubalgebraPOVM_iff _ _).mpr ⟨hEC'_povm z, mem_povmCStarSubalgebra EC' z⟩,
        densityState_mem_stateSpace _ _,
        fun a ha c hc ↦ tensor_densityState_factorizes hσA hσC _ _ hleL hleR ha hc,
        fun x y z a b c ↦ by
          rw [densityState_apply, hp_eq x y z a b c]
          congr 2
          change threePartyTensorOp (EA x a) (EB y b) (EC z c) =
            threePartyTensorOp (EA x a) 1 1 * threePartyTensorOp 1 (EB y b) 1 *
              threePartyTensorOp 1 1 (EC z c)
          rw [← threePartyTensorOp_mul, ← threePartyTensorOp_mul]; simp⟩⟩

/-- Step 1 (tensor product → reduced): every correlation in the bilocal tensor-product model
(Definition 4) admits a reduced bilocal realization (Corollary 6). -/
theorem IsBilocalTensorCorrelation.to_reduced {p : X → Y → Z → A → B → C → ℝ}
    (hp : IsBilocalTensorCorrelation.{uX, uY, uZ, uA, uB, uC, w} p) :
    IsBilocalReducedCorrelation.{uX, uY, uZ, uA, uB, uC, w} p := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hreal⟩ :=
    (isBilocalTensorCorrelation_iff p).mp hp
  exact isBilocalTensorRealization_to_reduced hreal

/-- Step 1 (commuting observables → reduced): every correlation in the commuting-observables
bilocal model (Definition 5) admits a reduced bilocal realization (Corollary 6). -/
theorem IsBilocalCommutingCorrelation.to_reduced {p : X → Y → Z → A → B → C → ℝ}
    (hp : IsBilocalCommutingCorrelation.{uX, uY, uZ, uA, uB, uC, w} p) :
    IsBilocalReducedCorrelation.{uX, uY, uZ, uA, uB, uC, w} p := by
  obtain ⟨D, _, _, _, calA, calBA, calBC, calB, calC, _, _, _, _, _, EA, EB, EC, ρ, hρ, hreal⟩ :=
    (isBilocalCommutingCorrelation_iff p).mp hp
  obtain ⟨_, _, hAB, hBC, _, _, hAC, _, _, _, _, hEA, hEB, hEC, hcov, hp_eq⟩ :=
    (isBilocalCommutingRealization_iff p calA calBA calBC calB calC EA EB EC ρ hρ).mp hreal
  exact (isBilocalReducedCorrelation_iff p).mpr
    ⟨D, inferInstance, inferInstance, inferInstance, calA, calB, calC,
      inferInstance, inferInstance, inferInstance, EA, EB, EC, ρ,
      (isBilocalReducedRealization_iff _ _ _ _ _ _ _ _).mpr
      ⟨hAB, hBC, hAC, hEA, hEB, hEC, hρ, fun a ha c hc ↦ by
        simpa [mul_one, one_mul] using hcov a ha 1 (one_mem calBA) 1 (one_mem calBC) c hc,
      hp_eq⟩⟩

/-- Every correlation in the literal norm-closed commuting bilocal model admits a reduced
bilocal realization. -/
theorem IsBilocalCommutingNormCorrelation.to_reduced {p : X → Y → Z → A → B → C → ℝ}
    (hp : IsBilocalCommutingNormCorrelation.{uX, uY, uZ, uA, uB, uC, w} p) :
    IsBilocalReducedCorrelation.{uX, uY, uZ, uA, uB, uC, w} p :=
  hp.to_isBilocalCommutingCorrelation.to_reduced

/-- Step 1 (Renou–Xu → reduced): every correlation in the Renou–Xu commuting-projections model
(Corollary 8) admits a reduced bilocal realization (Corollary 6), via the trace identity
`ρ(ac) = Tr(PQ ac) = Tr(PPQQ ac) = Tr(PQ a QP c) = ⟨ψ, a ψ⟩ ⟨ψ, c ψ⟩ = ρ(a) ρ(c)`. -/
theorem IsBilocalRenouXuCorrelation.to_reduced {p : X → Y → Z → A → B → C → ℝ}
    (hp : IsBilocalRenouXuCorrelation.{uX, uY, uZ, uA, uB, uC, w} p) :
    IsBilocalReducedCorrelation.{uX, uY, uZ, uA, uB, uC, w} p := by
  obtain ⟨H, _, _, _, P, Q, EA, EB, EC, hreal⟩ := (isBilocalRenouXuCorrelation_iff p).mp hp
  obtain ⟨hP, hQ, hPQ_comm, ⟨ψ, hψ_norm, hPQ⟩, hEA, hEB, hEC, hAB, hBC, hAC, hAQ, hPC, hp_eq⟩ :=
    (isBilocalRenouXuRealization_iff p P Q EA EB EC).mp hreal
  let ρ := densityState (InnerProductSpace.rankOne ℂ ψ ψ) (isDensityOperator_rankOne hψ_norm)
  have haQ : ∀ a ∈ povmCStarSubalgebra EA, Commute a Q :=
    commute_povmCStarSubalgebra_right hQ.isSelfAdjoint hAQ
  have hPc : ∀ c ∈ povmCStarSubalgebra EC, Commute P c := fun c hc ↦
    (commute_povmCStarSubalgebra_right hP.isSelfAdjoint (fun z c' ↦ (hPC z c').symm) c hc).symm
  refine (isBilocalReducedCorrelation_iff p).mpr
    ⟨H →L[ℂ] H, inferInstance, inferInstance, inferInstance,
      povmCStarSubalgebra EA, povmCStarSubalgebra EB, povmCStarSubalgebra EC,
      isClosed_povmCStarSubalgebra EA, isClosed_povmCStarSubalgebra EB,
      isClosed_povmCStarSubalgebra EC, EA, EB, EC, ρ,
      (isBilocalReducedRealization_iff _ _ _ _ _ _ _ _).mpr
      ⟨commute_povmCStarSubalgebra_of_gens (fun x a ↦ IsSelfAdjoint.of_nonneg ((hEA x).nonneg a))
          hAB,
        commute_povmCStarSubalgebra_of_gens (fun y b ↦ IsSelfAdjoint.of_nonneg ((hEB y).nonneg b))
          hBC,
        commute_povmCStarSubalgebra_of_gens (fun x a ↦ IsSelfAdjoint.of_nonneg ((hEA x).nonneg a))
          hAC,
        fun x ↦ (isSubalgebraPOVM_iff _ _).mpr ⟨hEA x, mem_povmCStarSubalgebra EA x⟩,
        fun y ↦ (isSubalgebraPOVM_iff _ _).mpr ⟨hEB y, mem_povmCStarSubalgebra EB y⟩,
        fun z ↦ (isSubalgebraPOVM_iff _ _).mpr ⟨hEC z, mem_povmCStarSubalgebra EC z⟩,
        densityState_mem_stateSpace _ _, ?_, fun x y z a b c ↦ by
          rw [densityState_apply, ← hPQ, hp_eq x y z a b c]⟩⟩
  intro a ha c hc
  have hQP : Q * P = InnerProductSpace.rankOne ℂ ψ ψ := by rw [← hPQ_comm.eq, hPQ]
  have hP_psi : P ψ = ψ := by
    have h := congrArg (fun T : H →L[ℂ] H ↦ T ψ) (show P * (P * Q) = P * Q by
      rw [← mul_assoc, hP.isIdempotentElem.eq])
    change P ((P * Q) ψ) = (P * Q) ψ at h
    simp only [hPQ, InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, hψ_norm] at h
    simpa using h
  have hQ_psi : Q ψ = ψ := by
    calc Q ψ = (Q * P) ψ := by rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
          hP_psi]
      _ = ψ := by
        rw [hQP, InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, hψ_norm]; simp
  simp only [ρ, densityState_apply, operatorTrace_rankOne_mul]
  have h1 : Q (P (c ψ)) = ⟪ψ, c ψ⟫_ℂ • ψ := by
    change (Q * P) (c ψ) = _; rw [hQP, InnerProductSpace.rankOne_apply]
  have hadjQ : Q ((ContinuousLinearMap.adjoint a) ψ) = (ContinuousLinearMap.adjoint a) ψ := by
    have haQ_adj : Commute (ContinuousLinearMap.adjoint a) Q := by
      rw [← ContinuousLinearMap.star_eq_adjoint]
      exact haQ (star a) (star_mem ha)
    calc Q ((ContinuousLinearMap.adjoint a) ψ)
      _ = (Q * ContinuousLinearMap.adjoint a) ψ := rfl
      _ = (ContinuousLinearMap.adjoint a * Q) ψ := by rw [haQ_adj.symm.eq]
      _ = ContinuousLinearMap.adjoint a (Q ψ) := rfl
      _ = ContinuousLinearMap.adjoint a ψ := by rw [hQ_psi]
  have hP_c : P (c ψ) = c ψ := by
    calc P (c ψ) = (P * c) ψ := rfl
      _ = (c * P) ψ := by rw [(hPc c hc).eq]
      _ = c (P ψ) := rfl
      _ = c ψ := by rw [hP_psi]
  calc ⟪ψ, (a * c) ψ⟫_ℂ
    _ = ⟪ContinuousLinearMap.adjoint a ψ, c ψ⟫_ℂ := by
      change ⟪ψ, a (c ψ)⟫_ℂ = _; rw [← ContinuousLinearMap.adjoint_inner_left]
    _ = ⟪Q (ContinuousLinearMap.adjoint a ψ), P (c ψ)⟫_ℂ := by rw [hadjQ, hP_c]
    _ = ⟪ContinuousLinearMap.adjoint a ψ, Q (P (c ψ))⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, hQ.isSelfAdjoint.adjoint_eq]
    _ = ⟪ContinuousLinearMap.adjoint a ψ, ⟪ψ, c ψ⟫_ℂ • ψ⟫_ℂ := by rw [h1]
    _ = ⟪ψ, c ψ⟫_ℂ * ⟪ContinuousLinearMap.adjoint a ψ, ψ⟫_ℂ := by rw [inner_smul_right]
    _ = ⟪ψ, a ψ⟫_ℂ * ⟪ψ, c ψ⟫_ℂ := by
      rw [ContinuousLinearMap.adjoint_inner_left, mul_comm]

/-- Every correlation in the mixed bilocal model (Corollary 7) admits a reduced bilocal
realization (Corollary 6). -/
theorem IsBilocalMixedCorrelation.to_reduced {p : X → Y → Z → A → B → C → ℝ}
    (hp : IsBilocalMixedCorrelation.{uX, uY, uZ, uA, uB, uC, w} p) :
    IsBilocalReducedCorrelation.{uX, uY, uZ, uA, uB, uC, w} p := by
  obtain ⟨H_ABA, H_BCC, _, _, _, _, _, _, calA, calBA, calBC, calC, _, _, _, _,
    EA, EB, EC, σ_ABA, σ_BCC, hreal⟩ := (isBilocalMixedCorrelation_iff p).mp hp
  obtain ⟨hABA, hBCC, hEA, hEB, hEC, hσA, hσC, hp_eq⟩ :=
    (isBilocalMixedRealization_iff p calA calBA calBC calC EA EB EC σ_ABA σ_BCC).mp hreal
  let incL := HilbertTensor.includeLeftStarAlgHom ℂ H_ABA H_BCC
  let incR := HilbertTensor.includeRightStarAlgHom ℂ H_ABA H_BCC
  let H := HilbertTensor ℂ H_ABA H_BCC
  let calA' : StarSubalgebra ℂ (H →L[ℂ] H) := (calA.map incL).topologicalClosure
  let calB' : StarSubalgebra ℂ (H →L[ℂ] H) := (spatialVNAlgTensor calBA calBC).toStarSubalgebra
  let calC' : StarSubalgebra ℂ (H →L[ℂ] H) := (calC.map incR).topologicalClosure
  let ρ := densityState (HilbertTensor.mapL σ_ABA σ_BCC) (isDensityOperator_mapL hσA hσC)
  have hcomm_AB : ∀ u ∈ calA', ∀ b ∈ calB', Commute u b := fun u hu b hb ↦
    closure_minimal (by
      rintro _ ⟨a, ha, rfl⟩
      change Commute (incL a) b
      rw [show incL a = HilbertTensor.mapL a 1 by
        simp only [incL, HilbertTensor.includeLeftStarAlgHom_apply, ContinuousLinearMap.one_def]]
      exact commute_incL_spatialVNAlgTensor calBC hABA ha hb)
      (isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)) hu
  have hcomm_BC : ∀ b ∈ calB', ∀ v ∈ calC', Commute b v := fun b hb v hv ↦
    closure_minimal (by
      rintro _ ⟨c, hc, rfl⟩
      change Commute b (incR c)
      rw [show incR c = HilbertTensor.mapL 1 c by
        simp only [incR, HilbertTensor.includeRightStarAlgHom_apply, ContinuousLinearMap.one_def]]
      exact commute_spatialVNAlgTensor_incR calBA hBCC hb hc)
      (isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)) hv
  refine (isBilocalReducedCorrelation_iff p).mpr
    ⟨H →L[ℂ] H, inferInstance, inferInstance, inferInstance, calA', calB', calC',
      StarSubalgebra.isClosed_topologicalClosure _,
      VonNeumannAlgebra.isClosed (spatialVNAlgTensor calBA calBC),
      StarSubalgebra.isClosed_topologicalClosure _,
      fun x a ↦ HilbertTensor.mapL (EA x a) 1, EB, fun z c ↦ HilbertTensor.mapL 1 (EC z c), ρ,
      (isBilocalReducedRealization_iff _ _ _ _ _ _ _ _).mpr
      ⟨hcomm_AB, hcomm_BC, commute_topologicalClosure_incL_incR calA calC,
        fun x ↦ (isSubalgebraPOVM_iff _ _).mpr ⟨isPOVM_mapL_one_right (hEA x).isPOVM, fun a ↦
          StarSubalgebra.le_topologicalClosure _ ⟨EA x a, (hEA x).mem a, by
            simp [incL, HilbertTensor.includeLeftStarAlgHom_apply, ContinuousLinearMap.one_def]⟩⟩,
        hEB,
        fun z ↦ (isSubalgebraPOVM_iff _ _).mpr ⟨isPOVM_mapL_one_left (hEC z).isPOVM, fun c ↦
          StarSubalgebra.le_topologicalClosure _ ⟨EC z c, (hEC z).mem c, by
            simp [incR, HilbertTensor.includeRightStarAlgHom_apply, ContinuousLinearMap.one_def]⟩⟩,
        densityState_mem_stateSpace _ _,
        fun u hu v hv ↦ tensor_densityState_factorizes hσA hσC calA' calC'
          (StarSubalgebra.topologicalClosure_mono (by rintro _ ⟨a, _, rfl⟩; exact ⟨a, rfl⟩))
          (StarSubalgebra.topologicalClosure_mono (by rintro _ ⟨c, _, rfl⟩; exact ⟨c, rfl⟩))
          hu hv,
        fun x y z a b c ↦ by rw [densityState_apply, hp_eq x y z a b c]⟩⟩

private lemma mixedRealization_of_cp_witness {p : X → Y → Z → A → B → C → ℝ}
    {CA CB CC : Type w} [CStarAlgebra CA] [CStarAlgebra CB] [CStarAlgebra CC]
    [PartialOrder CB] [StarOrderedRing CB]
    {H_ABA H_BCC : Type w} [NormedAddCommGroup H_ABA] [InnerProductSpace ℂ H_ABA]
    [CompleteSpace H_ABA] [NormedAddCommGroup H_BCC] [InnerProductSpace ℂ H_BCC]
    [CompleteSpace H_BCC]
    (πA : CA →⋆ₐ[ℂ] (H_ABA →L[ℂ] H_ABA)) (πC : CC →⋆ₐ[ℂ] (H_BCC →L[ℂ] H_BCC))
    {EA : X → A → CA} {EB : Y → B → CB} {EC : Z → C → CC}
    (hEA : ∀ x, IsPOVM (fun a ↦ πA (EA x a))) (hEB : ∀ y, IsPOVM (EB y))
    (hEC : ∀ z, IsPOVM (fun c ↦ πC (EC z c)))
    (ΩA : H_ABA) (ΩC : H_BCC) (hΩA : ‖ΩA‖ = 1) (hΩC : ‖ΩC‖ = 1)
    (Λ : CB →CP (HilbertTensor ℂ H_ABA H_BCC →L[ℂ] HilbertTensor ℂ H_ABA H_BCC))
    (hΛ1 : Λ 1 = 1)
    (hΛmem : ∀ b : CB, Λ b ∈
      (VonNeumannAlgebra.adjoin
        ((πA.range : StarSubalgebra ℂ _) : Set (H_ABA →L[ℂ] H_ABA))).commutant.tensor
      (VonNeumannAlgebra.adjoin
        ((πC.range : StarSubalgebra ℂ _) : Set (H_BCC →L[ℂ] H_BCC))).commutant)
    (hΛexp : ∀ x y z a b c, (p x y z a b c : ℂ) =
      ((HilbertTensor.mapL (InnerProductSpace.rankOne ℂ ΩA ΩA)
          (InnerProductSpace.rankOne ℂ ΩC ΩC)) *
        (HilbertTensor.mapL (πA (EA x a)) (1 : H_BCC →L[ℂ] H_BCC) * Λ (EB y b) *
          HilbertTensor.mapL (1 : H_ABA →L[ℂ] H_ABA) (πC (EC z c)))).operatorTrace) :
    ∃ (calA_m calBA_m : StarSubalgebra ℂ (H_ABA →L[ℂ] H_ABA))
      (calBC_m calC_m : StarSubalgebra ℂ (H_BCC →L[ℂ] H_BCC))
      (_ : IsClosed (calA_m : Set (H_ABA →L[ℂ] H_ABA)))
      (_ : IsClosed (calBA_m : Set (H_ABA →L[ℂ] H_ABA)))
      (_ : IsClosed (calBC_m : Set (H_BCC →L[ℂ] H_BCC)))
      (_ : IsClosed (calC_m : Set (H_BCC →L[ℂ] H_BCC)))
      (EA_m : X → A → H_ABA →L[ℂ] H_ABA)
      (EB_m : Y → B → HilbertTensor ℂ H_ABA H_BCC →L[ℂ] HilbertTensor ℂ H_ABA H_BCC)
      (EC_m : Z → C → H_BCC →L[ℂ] H_BCC),
      IsBilocalMixedRealization p calA_m calBA_m calBC_m calC_m EA_m EB_m EC_m
        (InnerProductSpace.rankOne ℂ ΩA ΩA) (InnerProductSpace.rankOne ℂ ΩC ΩC) := by
  let vnA : VonNeumannAlgebra H_ABA :=
    VonNeumannAlgebra.adjoin ((πA.range : StarSubalgebra ℂ _) : Set (H_ABA →L[ℂ] H_ABA))
  let vnC : VonNeumannAlgebra H_BCC :=
    VonNeumannAlgebra.adjoin ((πC.range : StarSubalgebra ℂ _) : Set (H_BCC →L[ℂ] H_BCC))
  let calA_m := πA.range.topologicalClosure
  let calBA_m := vnA.commutant.toStarSubalgebra
  let calBC_m := vnC.commutant.toStarSubalgebra
  let calC_m := πC.range.topologicalClosure
  let EA_m : X → A → H_ABA →L[ℂ] H_ABA := fun x a ↦ πA (EA x a)
  let EB_m : Y → B → HilbertTensor ℂ H_ABA H_BCC →L[ℂ] HilbertTensor ℂ H_ABA H_BCC :=
    fun y b ↦ Λ (EB y b)
  let EC_m : Z → C → H_BCC →L[ℂ] H_BCC := fun z c ↦ πC (EC z c)
  have hcomm_A_BA : ∀ u ∈ calA_m, ∀ v ∈ calBA_m, Commute u v := fun u hu v hv ↦ by
    have hcl : IsClosed {w : H_ABA →L[ℂ] H_ABA | Commute w v} :=
      isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)
    refine closure_minimal (fun w hw ↦ ?_) hcl hu
    exact (VonNeumannAlgebra.mem_commutant_iff.mp hv) w (VonNeumannAlgebra.subset_adjoin _ hw)
  have hcomm_BC_C : ∀ u ∈ calBC_m, ∀ v ∈ calC_m, Commute u v := fun u hu v hv ↦ by
    have hcl : IsClosed {w : H_BCC →L[ℂ] H_BCC | Commute u w} :=
      isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)
    refine closure_minimal (fun w hw ↦ ?_) hcl hv
    exact ((VonNeumannAlgebra.mem_commutant_iff.mp hu) w
      (VonNeumannAlgebra.subset_adjoin _ hw)).symm
  have h1 : VonNeumannAlgebra.adjoin (calBA_m : Set (H_ABA →L[ℂ] H_ABA)) = vnA.commutant :=
    le_antisymm (VonNeumannAlgebra.adjoin_le_iff.mpr Set.Subset.rfl)
      (VonNeumannAlgebra.subset_adjoin _)
  have h2 : VonNeumannAlgebra.adjoin (calBC_m : Set (H_BCC →L[ℂ] H_BCC)) = vnC.commutant :=
    le_antisymm (VonNeumannAlgebra.adjoin_le_iff.mpr Set.Subset.rfl)
      (VonNeumannAlgebra.subset_adjoin _)
  have hB_mem : ∀ y b, EB_m y b ∈ spatialVNAlgTensor calBA_m calBC_m := fun y b ↦ by
    simpa only [spatialVNAlgTensor_def, h1, h2] using hΛmem (EB y b)
  refine ⟨calA_m, calBA_m, calBC_m, calC_m, StarSubalgebra.isClosed_topologicalClosure _,
    vnA.commutant.isClosed, vnC.commutant.isClosed, StarSubalgebra.isClosed_topologicalClosure _,
    EA_m, EB_m, EC_m,
    (isBilocalMixedRealization_iff p calA_m calBA_m calBC_m calC_m EA_m EB_m EC_m
      (InnerProductSpace.rankOne ℂ ΩA ΩA) (InnerProductSpace.rankOne ℂ ΩC ΩC)).mpr
    ⟨hcomm_A_BA, hcomm_BC_C,
      fun x ↦ (isSubalgebraPOVM_iff _ _).mpr
        ⟨hEA x, fun a ↦ StarSubalgebra.le_topologicalClosure _ ⟨EA x a, rfl⟩⟩,
      fun y ↦ (isSubalgebraPOVM_iff _ _).mpr ⟨isPOVM_map_cp Λ hΛ1 (hEB y), hB_mem y⟩,
      fun z ↦ (isSubalgebraPOVM_iff _ _).mpr
        ⟨hEC z, fun c ↦ StarSubalgebra.le_topologicalClosure _ ⟨EC z c, rfl⟩⟩,
      isDensityOperator_rankOne hΩA, isDensityOperator_rankOne hΩC, hΛexp⟩⟩

/-- Constructive GNS witness for Step 2 (Theorem 10) over abstract $C^*$-algebras `CA`, `CB`, `CC`
mapping into `D`: produces a mixed bilocal realization on the GNS spaces `ωA.GNS` and `ωC.GNS`
with pure rank-one states `|Ω_A⟩⟨Ω_A|` and `|Ω_C⟩⟨Ω_C|`. -/
theorem reduced_to_gnsMixed_of_algebras {p : X → Y → Z → A → B → C → ℝ}
    {D CA CB CC : Type w} [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
    [CStarAlgebra CA] [PartialOrder CA] [StarOrderedRing CA]
    [CStarAlgebra CB] [PartialOrder CB] [StarOrderedRing CB]
    [CStarAlgebra CC] [PartialOrder CC] [StarOrderedRing CC]
    (ιA : CA →⋆ₐ[ℂ] D) (ιB : CB →⋆ₐ[ℂ] D) (ιC : CC →⋆ₐ[ℂ] D)
    {EA : X → A → CA} {EB : Y → B → CB} {EC : Z → C → CC}
    {ρ : WeakDual ℂ D} (hρ : ρ ∈ TauCeti.stateSpace D)
    (hAB : ∀ a b, Commute (ιA a) (ιB b))
    (hBC : ∀ b c, Commute (ιB b) (ιC c))
    (hAC : ∀ a c, Commute (ιA a) (ιC c))
    (hEA : ∀ x, IsPOVM (EA x))
    (hEB : ∀ y, IsPOVM (EB y))
    (hEC : ∀ z, IsPOVM (EC z))
    (hfact : ∀ a c, ρ (ιA a * ιC c) = ρ (ιA a) * ρ (ιC c))
    (hp_eq : ∀ x y z a b c, (p x y z a b c : ℂ) = ρ (ιA (EA x a) * ιB (EB y b) * ιC (EC z c))) :
    let ωA := stateToPositiveLinearMap (TauCeti.pullbackFunctional CA ιA ρ)
      (TauCeti.mapsTo_pullbackFunctional_stateSpace ιA hρ)
    let ωC := stateToPositiveLinearMap (TauCeti.pullbackFunctional CC ιC ρ)
      (TauCeti.mapsTo_pullbackFunctional_stateSpace ιC hρ)
    ∃ (calA_m calBA_m : StarSubalgebra ℂ (ωA.GNS →L[ℂ] ωA.GNS))
      (calBC_m calC_m : StarSubalgebra ℂ (ωC.GNS →L[ℂ] ωC.GNS))
      (_ : IsClosed (calA_m : Set (ωA.GNS →L[ℂ] ωA.GNS)))
      (_ : IsClosed (calBA_m : Set (ωA.GNS →L[ℂ] ωA.GNS)))
      (_ : IsClosed (calBC_m : Set (ωC.GNS →L[ℂ] ωC.GNS)))
      (_ : IsClosed (calC_m : Set (ωC.GNS →L[ℂ] ωC.GNS)))
      (EA_m : X → A → ωA.GNS →L[ℂ] ωA.GNS)
      (EB_m : Y → B → HilbertTensor ℂ ωA.GNS ωC.GNS →L[ℂ] HilbertTensor ℂ ωA.GNS ωC.GNS)
      (EC_m : Z → C → ωC.GNS →L[ℂ] ωC.GNS),
      IsBilocalMixedRealization p calA_m calBA_m calBC_m calC_m EA_m EB_m EC_m
        (InnerProductSpace.rankOne ℂ ωA.gnsVector ωA.gnsVector)
        (InnerProductSpace.rankOne ℂ ωC.gnsVector ωC.gnsVector) := by
  intro ωA ωC
  obtain ⟨Λ, hΛ1, hΛmem, hΛexp⟩ := factorizationToBilocal hρ ιA ιB ιC hAB hBC hAC hfact
  have hres := mixedRealization_of_cp_witness (p := p)
    (stateToPositiveLinearMap (TauCeti.pullbackFunctional CA ιA ρ)
      (TauCeti.mapsTo_pullbackFunctional_stateSpace ιA hρ)).gnsStarAlgHom
    (stateToPositiveLinearMap (TauCeti.pullbackFunctional CC ιC ρ)
      (TauCeti.mapsTo_pullbackFunctional_stateSpace ιC hρ)).gnsStarAlgHom
    (fun x ↦ (hEA x).map_starAlgHom _) hEB (fun z ↦ (hEC z).map_starAlgHom _) _ _
    (norm_gnsVector_stateToPositiveLinearMap _ _) (norm_gnsVector_stateToPositiveLinearMap _ _)
    Λ hΛ1 hΛmem fun x y z a b c ↦ (hp_eq x y z a b c).trans (hΛexp (EA x a) (EB y b) (EC z c))
  rcases hres with ⟨calA_m, calBA_m, calBC_m, calC_m, h1, h2, h3, h4, EA_m, EB_m, EC_m, hmix⟩
  exact ⟨calA_m, calBA_m, calBC_m, calC_m, h1, h2, h3, h4, EA_m, EB_m, EC_m, hmix⟩

private lemma reduced_to_gnsMixed_witness_of_algebras {p : X → Y → Z → A → B → C → ℝ}
    {D CA CB CC : Type w} [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
    [CStarAlgebra CA] [PartialOrder CA] [StarOrderedRing CA]
    [CStarAlgebra CB] [PartialOrder CB] [StarOrderedRing CB]
    [CStarAlgebra CC] [PartialOrder CC] [StarOrderedRing CC]
    (ιA : CA →⋆ₐ[ℂ] D) (ιB : CB →⋆ₐ[ℂ] D) (ιC : CC →⋆ₐ[ℂ] D)
    {EA : X → A → CA} {EB : Y → B → CB} {EC : Z → C → CC}
    {ρ : WeakDual ℂ D} (hρ : ρ ∈ TauCeti.stateSpace D)
    (hAB : ∀ a b, Commute (ιA a) (ιB b))
    (hBC : ∀ b c, Commute (ιB b) (ιC c))
    (hAC : ∀ a c, Commute (ιA a) (ιC c))
    (hEA : ∀ x, IsPOVM (EA x))
    (hEB : ∀ y, IsPOVM (EB y))
    (hEC : ∀ z, IsPOVM (EC z))
    (hfact : ∀ a c, ρ (ιA a * ιC c) = ρ (ιA a) * ρ (ιC c))
    (hp_eq : ∀ x y z a b c, (p x y z a b c : ℂ) = ρ (ιA (EA x a) * ιB (EB y b) * ιC (EC z c))) :
    ∃ (H_ABA H_BCC : Type w) (_ : NormedAddCommGroup H_ABA) (_ : InnerProductSpace ℂ H_ABA)
      (_ : CompleteSpace H_ABA) (_ : NormedAddCommGroup H_BCC) (_ : InnerProductSpace ℂ H_BCC)
      (_ : CompleteSpace H_BCC)
      (calA_m calBA_m : StarSubalgebra ℂ (H_ABA →L[ℂ] H_ABA))
      (calBC_m calC_m : StarSubalgebra ℂ (H_BCC →L[ℂ] H_BCC))
      (_ : IsClosed (calA_m : Set (H_ABA →L[ℂ] H_ABA)))
      (_ : IsClosed (calBA_m : Set (H_ABA →L[ℂ] H_ABA)))
      (_ : IsClosed (calBC_m : Set (H_BCC →L[ℂ] H_BCC)))
      (_ : IsClosed (calC_m : Set (H_BCC →L[ℂ] H_BCC)))
      (EA_m : X → A → H_ABA →L[ℂ] H_ABA)
      (EB_m : Y → B → HilbertTensor ℂ H_ABA H_BCC →L[ℂ] HilbertTensor ℂ H_ABA H_BCC)
      (EC_m : Z → C → H_BCC →L[ℂ] H_BCC) (ΩA : H_ABA) (ΩC : H_BCC),
      ‖ΩA‖ = 1 ∧ ‖ΩC‖ = 1 ∧
      (FiniteDimensional ℂ CA → FiniteDimensional ℂ H_ABA) ∧
      (FiniteDimensional ℂ CC → FiniteDimensional ℂ H_BCC) ∧
      IsBilocalMixedRealization p calA_m calBA_m calBC_m calC_m EA_m EB_m EC_m
        (InnerProductSpace.rankOne ℂ ΩA ΩA)
        (InnerProductSpace.rankOne ℂ ΩC ΩC) := by
  let ωA := stateToPositiveLinearMap (TauCeti.pullbackFunctional CA ιA ρ)
    (TauCeti.mapsTo_pullbackFunctional_stateSpace ιA hρ)
  let ωC := stateToPositiveLinearMap (TauCeti.pullbackFunctional CC ιC ρ)
    (TauCeti.mapsTo_pullbackFunctional_stateSpace ιC hρ)
  obtain ⟨calA_m, calBA_m, calBC_m, calC_m, hclA_m, hclBA_m, hclBC_m, hclC_m,
    EA_m, EB_m, EC_m, hmix⟩ :=
    reduced_to_gnsMixed_of_algebras ιA ιB ιC hρ hAB hBC hAC hEA hEB hEC hfact hp_eq
  have hfdA : FiniteDimensional ℂ CA → FiniteDimensional ℂ ωA.GNS := fun _ ↦ by
    have _ := LinearMap.finiteDimensional_range ωA.toGNS.toLinearMap
    have htop : LinearMap.range ωA.toGNS.toLinearMap = ⊤ := Submodule.eq_top_iff'.mpr fun v ↦
      (Submodule.isClosed_of_finiteDimensional _).closure_subset (by
        change v ∈ closure (Set.range ωA.toGNS); rw [ωA.denseRange_toGNS.closure_range]; trivial)
    exact (LinearEquiv.ofTop _ htop).finiteDimensional
  have hfdC : FiniteDimensional ℂ CC → FiniteDimensional ℂ ωC.GNS := fun _ ↦ by
    have _ := LinearMap.finiteDimensional_range ωC.toGNS.toLinearMap
    have htop : LinearMap.range ωC.toGNS.toLinearMap = ⊤ := Submodule.eq_top_iff'.mpr fun v ↦
      (Submodule.isClosed_of_finiteDimensional _).closure_subset (by
        change v ∈ closure (Set.range ωC.toGNS); rw [ωC.denseRange_toGNS.closure_range]; trivial)
    exact (LinearEquiv.ofTop _ htop).finiteDimensional
  exact ⟨ωA.GNS, ωC.GNS, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, calA_m, calBA_m, calBC_m, calC_m,
    hclA_m, hclBA_m, hclBC_m, hclC_m, EA_m, EB_m, EC_m, ωA.gnsVector, ωC.gnsVector,
    norm_gnsVector_stateToPositiveLinearMap _ _, norm_gnsVector_stateToPositiveLinearMap _ _,
    hfdA, hfdC, hmix⟩

/-- Constructive GNS witness for Step 2 (Theorem 10): given a reduced bilocal realization on
`(calA, calB, calC, ρ)`, produces a mixed bilocal realization on GNS Hilbert spaces `H_ABA`,
`H_BCC` with pure rank-one states `|ΩA⟩⟨ΩA|` and `|ΩC⟩⟨ΩC|` and finite-dimensionality
preservation. -/
theorem reduced_to_gnsMixed_witness {p : X → Y → Z → A → B → C → ℝ}
    {D : Type w} [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
    {calA calB calC : StarSubalgebra ℂ D} (hclA : IsClosed (calA : Set D))
    (hclB : IsClosed (calB : Set D)) (hclC : IsClosed (calC : Set D))
    {EA : X → A → D} {EB : Y → B → D} {EC : Z → C → D}
    {ρ : WeakDual ℂ D} (hρ : ρ ∈ TauCeti.stateSpace D)
    (hreal : IsBilocalReducedRealization p calA calB calC EA EB EC ρ) :
    ∃ (H_ABA H_BCC : Type w) (_ : NormedAddCommGroup H_ABA) (_ : InnerProductSpace ℂ H_ABA)
      (_ : CompleteSpace H_ABA) (_ : NormedAddCommGroup H_BCC) (_ : InnerProductSpace ℂ H_BCC)
      (_ : CompleteSpace H_BCC)
      (calA_m calBA_m : StarSubalgebra ℂ (H_ABA →L[ℂ] H_ABA))
      (calBC_m calC_m : StarSubalgebra ℂ (H_BCC →L[ℂ] H_BCC))
      (_ : IsClosed (calA_m : Set (H_ABA →L[ℂ] H_ABA)))
      (_ : IsClosed (calBA_m : Set (H_ABA →L[ℂ] H_ABA)))
      (_ : IsClosed (calBC_m : Set (H_BCC →L[ℂ] H_BCC)))
      (_ : IsClosed (calC_m : Set (H_BCC →L[ℂ] H_BCC)))
      (EA_m : X → A → H_ABA →L[ℂ] H_ABA)
      (EB_m : Y → B → HilbertTensor ℂ H_ABA H_BCC →L[ℂ] HilbertTensor ℂ H_ABA H_BCC)
      (EC_m : Z → C → H_BCC →L[ℂ] H_BCC) (ΩA : H_ABA) (ΩC : H_BCC),
      ‖ΩA‖ = 1 ∧ ‖ΩC‖ = 1 ∧
      (FiniteDimensional ℂ calA → FiniteDimensional ℂ H_ABA) ∧
      (FiniteDimensional ℂ calC → FiniteDimensional ℂ H_BCC) ∧
      IsBilocalMixedRealization p calA_m calBA_m calBC_m calC_m EA_m EB_m EC_m
        (InnerProductSpace.rankOne ℂ ΩA ΩA)
        (InnerProductSpace.rankOne ℂ ΩC ΩC) := by
  have : IsClosed (calA : Set D) := hclA
  have : IsClosed (calB : Set D) := hclB
  have : IsClosed (calC : Set D) := hclC
  let _ : PartialOrder calA := CStarAlgebra.spectralOrder calA
  have _ : StarOrderedRing calA := CStarAlgebra.spectralOrderedRing calA
  let _ : PartialOrder calB := CStarAlgebra.spectralOrder calB
  have _ : StarOrderedRing calB := CStarAlgebra.spectralOrderedRing calB
  let _ : PartialOrder calC := CStarAlgebra.spectralOrder calC
  have _ : StarOrderedRing calC := CStarAlgebra.spectralOrderedRing calC
  obtain ⟨hAB, hBC, hAC, hEA, hEB, hEC, _, hfact, hp_eq⟩ :=
    (isBilocalReducedRealization_iff p calA calB calC EA EB EC ρ).mp hreal
  exact reduced_to_gnsMixed_witness_of_algebras
    (calA.subtype : calA →⋆ₐ[ℂ] D) (calB.subtype : calB →⋆ₐ[ℂ] D)
    (calC.subtype : calC →⋆ₐ[ℂ] D) hρ
    (fun a b ↦ hAB a.1 a.2 b.1 b.2) (fun b c ↦ hBC b.1 b.2 c.1 c.2)
    (fun a c ↦ hAC a.1 a.2 c.1 c.2)
    (fun x ↦ isPOVM_subtype_of_isSubalgebraPOVM calA (hEA x))
    (fun y ↦ isPOVM_subtype_of_isSubalgebraPOVM calB (hEB y))
    (fun z ↦ isPOVM_subtype_of_isSubalgebraPOVM calC (hEC z))
    (fun a c ↦ hfact a.1 a.2 c.1 c.2)
    (fun x y z a b c ↦ hp_eq x y z a b c)

/-- Step 2 (reduced → mixed): every reduced bilocal correlation (Corollary 6) admits a mixed
bilocal realization (Corollary 7), with pure GNS rank-one states `|Ω_A⟩⟨Ω_A|` and `|Ω_C⟩⟨Ω_C|`.
-/
theorem IsBilocalReducedCorrelation.to_mixed {p : X → Y → Z → A → B → C → ℝ}
    (hp : IsBilocalReducedCorrelation.{uX, uY, uZ, uA, uB, uC, w} p) :
    IsBilocalMixedCorrelation.{uX, uY, uZ, uA, uB, uC, w} p := by
  obtain ⟨D, _, _, _, calA, calB, calC, hclA, hclB, hclC, EA, EB, EC, ρ, hreal⟩ :=
    (isBilocalReducedCorrelation_iff p).mp hp
  have hρ := ((isBilocalReducedRealization_iff p calA calB calC EA EB EC ρ).mp hreal).2.2.2.2.2.2.1
  obtain ⟨_, _, _, _, _, _, _, _, calA_m, calBA_m, calBC_m, calC_m, _, _, _, _,
    EA_m, EB_m, EC_m, _, _, _, _, _, _, hmix⟩ :=
    reduced_to_gnsMixed_witness hclA hclB hclC hρ hreal
  exact (isBilocalMixedCorrelation_iff p).mpr
    ⟨_, _, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      calA_m, calBA_m, calBC_m, calC_m, inferInstance, inferInstance, inferInstance, inferInstance,
      EA_m, EB_m, EC_m, _, _, hmix⟩

/-- Step 3 (mixed → commuting observables): every mixed bilocal correlation (Corollary 7)
admits a GNS-WOT commuting-observables bilocal realization (Definition 5). Note that literal
norm-closed Definition 5 fails on infinite-dimensional spaces (see
`StepThreeObstruction.stepThree_normClosure_obstruction`). -/
theorem IsBilocalMixedCorrelation.to_commuting {p : X → Y → Z → A → B → C → ℝ}
    (hp : IsBilocalMixedCorrelation.{uX, uY, uZ, uA, uB, uC, w} p) :
    IsBilocalCommutingCorrelation.{uX, uY, uZ, uA, uB, uC, w} p := by
  obtain ⟨H_ABA, H_BCC, _, _, _, _, _, _, calA, calBA, calBC, calC, _, _, _, _,
    EA, EB, EC, σ_ABA, σ_BCC, hreal⟩ := (isBilocalMixedCorrelation_iff p).mp hp
  obtain ⟨hABA, hBCC, hEA, hEB, hEC, hσA, hσC, hp_eq⟩ :=
    (isBilocalMixedRealization_iff p calA calBA calBC calC EA EB EC σ_ABA σ_BCC).mp hreal
  let incL := HilbertTensor.includeLeftStarAlgHom ℂ H_ABA H_BCC
  let incR := HilbertTensor.includeRightStarAlgHom ℂ H_ABA H_BCC
  let H := HilbertTensor ℂ H_ABA H_BCC
  let calA' : StarSubalgebra ℂ (H →L[ℂ] H) := (calA.map incL).topologicalClosure
  let calBA' : StarSubalgebra ℂ (H →L[ℂ] H) := (calBA.map incL).topologicalClosure
  let calBC' : StarSubalgebra ℂ (H →L[ℂ] H) := (calBC.map incR).topologicalClosure
  let calB' : StarSubalgebra ℂ (H →L[ℂ] H) := (spatialVNAlgTensor calBA calBC).toStarSubalgebra
  let calC' : StarSubalgebra ℂ (H →L[ℂ] H) := (calC.map incR).topologicalClosure
  let σ := HilbertTensor.mapL σ_ABA σ_BCC
  have hσ : IsDensityOperator σ := isDensityOperator_mapL hσA hσC
  let ρ := densityState σ hσ
  have hρ := densityState_mem_stateSpace σ hσ
  have hcomm_AB : ∀ u ∈ calA', ∀ b ∈ calB', Commute u b := fun u hu b hb ↦
    closure_minimal (by
      rintro _ ⟨a, ha, rfl⟩
      change Commute (incL a) b
      rw [show incL a = HilbertTensor.mapL a 1 by
        simp only [incL, HilbertTensor.includeLeftStarAlgHom_apply, ContinuousLinearMap.one_def]]
      exact commute_incL_spatialVNAlgTensor calBC hABA ha hb)
      (isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)) hu
  have hcomm_BC : ∀ b ∈ calB', ∀ v ∈ calC', Commute b v := fun b hb v hv ↦
    closure_minimal (by
      rintro _ ⟨c, hc, rfl⟩
      change Commute b (incR c)
      rw [show incR c = HilbertTensor.mapL 1 c by
        simp only [incR, HilbertTensor.includeRightStarAlgHom_apply, ContinuousLinearMap.one_def]]
      exact commute_spatialVNAlgTensor_incR calBA hBCC hb hc)
      (isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)) hv
  have hBA_le : calBA' ≤ calB' := StarSubalgebra.topologicalClosure_minimal
    (by
      rintro _ ⟨bA, hbA, rfl⟩
      change incL bA ∈ calB'
      rw [show incL bA = HilbertTensor.mapL bA 1 by
        simp only [incL, HilbertTensor.includeLeftStarAlgHom_apply, ContinuousLinearMap.one_def]]
      rw [show calB' = (spatialVNAlgTensor calBA calBC).toStarSubalgebra from rfl,
        spatialVNAlgTensor_def]
      exact VonNeumannAlgebra.mapL_one_right_mem_tensor
        (VonNeumannAlgebra.adjoin (calBC : Set (H_BCC →L[ℂ] H_BCC)))
        (VonNeumannAlgebra.subset_adjoin _ hbA))
    (VonNeumannAlgebra.isClosed _)
  have hBC_le : calBC' ≤ calB' := StarSubalgebra.topologicalClosure_minimal
    (by
      rintro _ ⟨bC, hbC, rfl⟩
      change incR bC ∈ calB'
      rw [show incR bC = HilbertTensor.mapL 1 bC by
        simp only [incR, HilbertTensor.includeRightStarAlgHom_apply, ContinuousLinearMap.one_def]]
      rw [show calB' = (spatialVNAlgTensor calBA calBC).toStarSubalgebra from rfl,
        spatialVNAlgTensor_def]
      exact VonNeumannAlgebra.mapL_one_left_mem_tensor
        (VonNeumannAlgebra.adjoin (calBA : Set (H_ABA →L[ℂ] H_ABA)))
        (VonNeumannAlgebra.subset_adjoin _ hbC))
    (VonNeumannAlgebra.isClosed _)
  refine (isBilocalCommutingCorrelation_iff p).mpr
    ⟨H →L[ℂ] H, inferInstance, inferInstance, inferInstance,
      calA', calBA', calBC', calB', calC',
      StarSubalgebra.isClosed_topologicalClosure _,
      StarSubalgebra.isClosed_topologicalClosure _,
      StarSubalgebra.isClosed_topologicalClosure _,
      VonNeumannAlgebra.isClosed (spatialVNAlgTensor calBA calBC),
      StarSubalgebra.isClosed_topologicalClosure _,
      fun x a ↦ HilbertTensor.mapL (EA x a) 1, EB, fun z c ↦ HilbertTensor.mapL 1 (EC z c),
      ρ, hρ, (isBilocalCommutingRealization_iff _ _ _ _ _ _ _ _ _ _ _).mpr
      ⟨hBA_le, hBC_le, hcomm_AB, hcomm_BC,
        commute_topologicalClosure_incL_incL calA calBA hABA,
        commute_topologicalClosure_incL_incR calA calBC,
        commute_topologicalClosure_incL_incR calA calC,
        commute_topologicalClosure_incL_incR calBA calBC,
        commute_topologicalClosure_incL_incR calBA calC,
        commute_topologicalClosure_incR_incR calBC calC hBCC,
        fun b hb ↦ gnsStarAlgHom_mem_adjoin_union_of_spatialVNAlgTensor hσ calBA calBC hb,
        fun x ↦ (isSubalgebraPOVM_iff _ _).mpr ⟨isPOVM_mapL_one_right (hEA x).isPOVM, fun a ↦
          StarSubalgebra.le_topologicalClosure _ ⟨EA x a, (hEA x).mem a, by
            simp [incL, HilbertTensor.includeLeftStarAlgHom_apply, ContinuousLinearMap.one_def]⟩⟩,
        hEB,
        fun z ↦ (isSubalgebraPOVM_iff _ _).mpr ⟨isPOVM_mapL_one_left (hEC z).isPOVM, fun c ↦
          StarSubalgebra.le_topologicalClosure _ ⟨EC z c, (hEC z).mem c, by
            simp [incR, HilbertTensor.includeRightStarAlgHom_apply, ContinuousLinearMap.one_def]⟩⟩,
        fun u hu bA hbA bC hbC v hv ↦ by
          have hu_sub : calA' ≤
              (HilbertTensor.includeLeftStarAlgHom ℂ H_ABA H_BCC).range.topologicalClosure :=
            StarSubalgebra.topologicalClosure_mono (by rintro _ ⟨a, _, rfl⟩; exact ⟨a, rfl⟩)
          have hbA_sub : calBA' ≤
              (HilbertTensor.includeLeftStarAlgHom ℂ H_ABA H_BCC).range.topologicalClosure :=
            StarSubalgebra.topologicalClosure_mono (by rintro _ ⟨a, _, rfl⟩; exact ⟨a, rfl⟩)
          have hbC_sub : calBC' ≤
              (HilbertTensor.includeRightStarAlgHom ℂ H_ABA H_BCC).range.topologicalClosure :=
            StarSubalgebra.topologicalClosure_mono (by rintro _ ⟨c, _, rfl⟩; exact ⟨c, rfl⟩)
          have hv_sub : calC' ≤
              (HilbertTensor.includeRightStarAlgHom ℂ H_ABA H_BCC).range.topologicalClosure :=
            StarSubalgebra.topologicalClosure_mono (by rintro _ ⟨c, _, rfl⟩; exact ⟨c, rfl⟩)
          rw [mul_assoc (u * bA) bC v]
          exact tensor_densityState_factorizes hσA hσC
            (HilbertTensor.includeLeftStarAlgHom ℂ H_ABA H_BCC).range.topologicalClosure
            (HilbertTensor.includeRightStarAlgHom ℂ H_ABA H_BCC).range.topologicalClosure
            le_rfl le_rfl (mul_mem (hu_sub hu) (hbA_sub hbA)) (mul_mem (hbC_sub hbC) (hv_sub hv)),
        fun x y z a b c ↦ by rw [densityState_apply, hp_eq x y z a b c]⟩⟩

private lemma pureMixed_to_renouXu_of_realization {p : X → Y → Z → A → B → C → ℝ}
    {H_ABA H_BCC : Type w} [NormedAddCommGroup H_ABA] [InnerProductSpace ℂ H_ABA]
    [CompleteSpace H_ABA] [NormedAddCommGroup H_BCC] [InnerProductSpace ℂ H_BCC]
    [CompleteSpace H_BCC] {calA calBA : StarSubalgebra ℂ (H_ABA →L[ℂ] H_ABA)}
    {calBC calC : StarSubalgebra ℂ (H_BCC →L[ℂ] H_BCC)}
    {EA : X → A → H_ABA →L[ℂ] H_ABA}
    {EB : Y → B → HilbertTensor ℂ H_ABA H_BCC →L[ℂ] HilbertTensor ℂ H_ABA H_BCC}
    {EC : Z → C → H_BCC →L[ℂ] H_BCC} {ΩA : H_ABA} {ΩC : H_BCC}
    (hΩA : ‖ΩA‖ = 1) (hΩC : ‖ΩC‖ = 1)
    (hreal : IsBilocalMixedRealization p calA calBA calBC calC EA EB EC
      (InnerProductSpace.rankOne ℂ ΩA ΩA) (InnerProductSpace.rankOne ℂ ΩC ΩC)) :
    IsBilocalRenouXuCorrelation.{uX, uY, uZ, uA, uB, uC, w} p := by
  obtain ⟨hABA, hBCC, hEA, hEB, hEC, _, _, hp_eq⟩ :=
    (isBilocalMixedRealization_iff p calA calBA calBC calC EA EB EC _ _).mp hreal
  let H := HilbertTensor ℂ H_ABA H_BCC
  let PA := InnerProductSpace.rankOne ℂ ΩA ΩA
  let QC := InnerProductSpace.rankOne ℂ ΩC ΩC
  let P : H →L[ℂ] H := HilbertTensor.mapL PA (1 : H_BCC →L[ℂ] H_BCC)
  let Q : H →L[ℂ] H := HilbertTensor.mapL (1 : H_ABA →L[ℂ] H_ABA) QC
  have hPA := isStarProjection_rankOne_of_norm_eq_one hΩA
  have hQC := isStarProjection_rankOne_of_norm_eq_one hΩC
  have hP_proj : IsStarProjection P :=
    ⟨by change HilbertTensor.mapL PA (1 : H_BCC →L[ℂ] H_BCC) *
            HilbertTensor.mapL PA (1 : H_BCC →L[ℂ] H_BCC) = _
        rw [← HilbertTensor.mapL_mul, hPA.isIdempotentElem.eq, mul_one],
     by rw [IsSelfAdjoint, HilbertTensor.star_mapL, hPA.isSelfAdjoint.star_eq, star_one]⟩
  have hQ_proj : IsStarProjection Q :=
    ⟨by change HilbertTensor.mapL (1 : H_ABA →L[ℂ] H_ABA) QC *
            HilbertTensor.mapL (1 : H_ABA →L[ℂ] H_ABA) QC = _
        rw [← HilbertTensor.mapL_mul, hQC.isIdempotentElem.eq, mul_one],
     by rw [IsSelfAdjoint, HilbertTensor.star_mapL, hQC.isSelfAdjoint.star_eq, star_one]⟩
  have hPQ : P * Q = InnerProductSpace.rankOne ℂ (HilbertTensor.tmul ℂ ΩA ΩC)
      (HilbertTensor.tmul ℂ ΩA ΩC) := by
    dsimp only [P, Q]
    rw [← HilbertTensor.mapL_mul, mul_one, one_mul, mapL_rankOne_rankOne]
  have hcomm_LR (u : H_ABA →L[ℂ] H_ABA) (v : H_BCC →L[ℂ] H_BCC) :
      Commute (HilbertTensor.mapL u (1 : H_BCC →L[ℂ] H_BCC))
        (HilbertTensor.mapL (1 : H_ABA →L[ℂ] H_ABA) v) := by
    rw [Commute, SemiconjBy, ← HilbertTensor.mapL_mul, ← HilbertTensor.mapL_mul,
      mul_one, one_mul, one_mul, mul_one]
  exact (isBilocalRenouXuCorrelation_iff p).mpr
    ⟨H, inferInstance, inferInstance, inferInstance, P, Q,
      fun x a ↦ HilbertTensor.mapL (EA x a) 1, EB, fun z c ↦ HilbertTensor.mapL 1 (EC z c),
      (isBilocalRenouXuRealization_iff _ _ _ _ _ _).mpr
      ⟨hP_proj, hQ_proj, hcomm_LR PA QC,
        ⟨HilbertTensor.tmul ℂ ΩA ΩC, by rw [HilbertTensor.norm_tmul, hΩA, hΩC, mul_one], hPQ⟩,
        fun x ↦ isPOVM_mapL_one_right (hEA x).isPOVM,
        fun y ↦ (hEB y).isPOVM,
        fun z ↦ isPOVM_mapL_one_left (hEC z).isPOVM,
        fun x a y b ↦ commute_incL_spatialVNAlgTensor calBC hABA ((hEA x).mem a) ((hEB y).mem b),
        fun y b z c ↦ commute_spatialVNAlgTensor_incR calBA hBCC ((hEB y).mem b) ((hEC z).mem c),
        fun x a z c ↦ hcomm_LR (EA x a) (EC z c),
        fun x a ↦ hcomm_LR (EA x a) QC,
        fun z c ↦ hcomm_LR PA (EC z c),
        fun x y z a b c ↦ by
          rw [hPQ, ← mapL_rankOne_rankOne, hp_eq x y z a b c]⟩⟩

/-- Step 3 (reduced → Renou–Xu): every reduced bilocal correlation (Corollary 6) admits a
Renou–Xu commuting-projections realization (Corollary 8), with `P = |Ω_A⟩⟨Ω_A| ⊗ 1` and
`Q = 1 ⊗ |Ω_C⟩⟨Ω_C|` on `H_{AB_A} ⊗ H_{B_C C}`. -/
theorem IsBilocalReducedCorrelation.to_renouXu {p : X → Y → Z → A → B → C → ℝ}
    (hp : IsBilocalReducedCorrelation.{uX, uY, uZ, uA, uB, uC, w} p) :
    IsBilocalRenouXuCorrelation.{uX, uY, uZ, uA, uB, uC, w} p := by
  obtain ⟨D, _, _, _, calA, calB, calC, hclA, hclB, hclC, EA, EB, EC, ρ, hreal⟩ :=
    (isBilocalReducedCorrelation_iff p).mp hp
  have hρ := ((isBilocalReducedRealization_iff p calA calB calC EA EB EC ρ).mp hreal).2.2.2.2.2.2.1
  obtain ⟨_, _, _, _, _, _, _, _, calA_m, calBA_m, calBC_m, calC_m, _, _, _, _,
    EA_m, EB_m, EC_m, ΩA, ΩC, hΩA, hΩC, _, _, hmix⟩ :=
    reduced_to_gnsMixed_witness hclA hclB hclC hρ hreal
  exact pureMixed_to_renouXu_of_realization hΩA hΩC hmix

/-- Step 3 (mixed → Renou–Xu): every mixed bilocal correlation (Corollary 7) admits a
Renou–Xu commuting-projections realization (Corollary 8). -/
theorem IsBilocalMixedCorrelation.to_renouXu {p : X → Y → Z → A → B → C → ℝ}
    (hp : IsBilocalMixedCorrelation.{uX, uY, uZ, uA, uB, uC, w} p) :
    IsBilocalRenouXuCorrelation.{uX, uY, uZ, uA, uB, uC, w} p :=
  hp.to_reduced.to_renouXu

/-- Every reduced bilocal correlation admits a commuting-observables bilocal realization. -/
theorem IsBilocalReducedCorrelation.to_commuting {p : X → Y → Z → A → B → C → ℝ}
    (hp : IsBilocalReducedCorrelation.{uX, uY, uZ, uA, uB, uC, w} p) :
    IsBilocalCommutingCorrelation.{uX, uY, uZ, uA, uB, uC, w} p :=
  hp.to_mixed.to_commuting

/-- Every commuting-observables bilocal correlation admits a mixed bilocal realization. -/
theorem IsBilocalCommutingCorrelation.to_mixed {p : X → Y → Z → A → B → C → ℝ}
    (hp : IsBilocalCommutingCorrelation.{uX, uY, uZ, uA, uB, uC, w} p) :
    IsBilocalMixedCorrelation.{uX, uY, uZ, uA, uB, uC, w} p :=
  hp.to_reduced.to_mixed

/-- Every commuting-observables bilocal correlation admits a Renou–Xu realization. -/
theorem IsBilocalCommutingCorrelation.to_renouXu {p : X → Y → Z → A → B → C → ℝ}
    (hp : IsBilocalCommutingCorrelation.{uX, uY, uZ, uA, uB, uC, w} p) :
    IsBilocalRenouXuCorrelation.{uX, uY, uZ, uA, uB, uC, w} p :=
  hp.to_reduced.to_renouXu

/-- Every Renou–Xu bilocal correlation admits a mixed bilocal realization. -/
theorem IsBilocalRenouXuCorrelation.to_mixed {p : X → Y → Z → A → B → C → ℝ}
    (hp : IsBilocalRenouXuCorrelation.{uX, uY, uZ, uA, uB, uC, w} p) :
    IsBilocalMixedCorrelation.{uX, uY, uZ, uA, uB, uC, w} p :=
  hp.to_reduced.to_mixed

/-- Every Renou–Xu bilocal correlation admits a commuting-observables bilocal realization. -/
theorem IsBilocalRenouXuCorrelation.to_commuting {p : X → Y → Z → A → B → C → ℝ}
    (hp : IsBilocalRenouXuCorrelation.{uX, uY, uZ, uA, uB, uC, w} p) :
    IsBilocalCommutingCorrelation.{uX, uY, uZ, uA, uB, uC, w} p :=
  hp.to_reduced.to_commuting

/-- Every tensor-product bilocal correlation admits a mixed bilocal realization. -/
theorem IsBilocalTensorCorrelation.to_mixed {p : X → Y → Z → A → B → C → ℝ}
    (hp : IsBilocalTensorCorrelation.{uX, uY, uZ, uA, uB, uC, w} p) :
    IsBilocalMixedCorrelation.{uX, uY, uZ, uA, uB, uC, w} p :=
  hp.to_reduced.to_mixed

/-- Every tensor-product bilocal correlation admits a commuting-observables bilocal realization. -/
theorem IsBilocalTensorCorrelation.to_commuting {p : X → Y → Z → A → B → C → ℝ}
    (hp : IsBilocalTensorCorrelation.{uX, uY, uZ, uA, uB, uC, w} p) :
    IsBilocalCommutingCorrelation.{uX, uY, uZ, uA, uB, uC, w} p :=
  hp.to_reduced.to_commuting

/-- Every tensor-product bilocal correlation admits a Renou–Xu realization. -/
theorem IsBilocalTensorCorrelation.to_renouXu {p : X → Y → Z → A → B → C → ℝ}
    (hp : IsBilocalTensorCorrelation.{uX, uY, uZ, uA, uB, uC, w} p) :
    IsBilocalRenouXuCorrelation.{uX, uY, uZ, uA, uB, uC, w} p :=
  hp.to_reduced.to_renouXu

/-- **Corollary 6 (`cor:reduced`)**: the commuting-observables bilocal model (Definition 5) is
equivalent to the reduced bilocal model. -/
theorem isBilocalCommutingCorrelation_iff_reduced (p : X → Y → Z → A → B → C → ℝ) :
    IsBilocalCommutingCorrelation.{uX, uY, uZ, uA, uB, uC, w} p ↔
      IsBilocalReducedCorrelation.{uX, uY, uZ, uA, uB, uC, w} p :=
  ⟨IsBilocalCommutingCorrelation.to_reduced, IsBilocalReducedCorrelation.to_commuting⟩

/-- **Corollary 7 (`cor:mixed`)**: the commuting-observables bilocal model (Definition 5) is
equivalent to the mixed bilocal model. -/
theorem isBilocalCommutingCorrelation_iff_mixed (p : X → Y → Z → A → B → C → ℝ) :
    IsBilocalCommutingCorrelation.{uX, uY, uZ, uA, uB, uC, w} p ↔
      IsBilocalMixedCorrelation.{uX, uY, uZ, uA, uB, uC, w} p :=
  ⟨IsBilocalCommutingCorrelation.to_mixed, IsBilocalMixedCorrelation.to_commuting⟩

/-- **Corollary 8 (`cor:renou-xu`)**: the commuting-observables bilocal model (Definition 5) is
equivalent to the Renou–Xu commuting-projections model. -/
theorem isBilocalCommutingCorrelation_iff_renouXu (p : X → Y → Z → A → B → C → ℝ) :
    IsBilocalCommutingCorrelation.{uX, uY, uZ, uA, uB, uC, w} p ↔
      IsBilocalRenouXuCorrelation.{uX, uY, uZ, uA, uB, uC, w} p :=
  ⟨IsBilocalCommutingCorrelation.to_renouXu, IsBilocalRenouXuCorrelation.to_commuting⟩

/-- Equivalence between the reduced bilocal model (Corollary 6) and the mixed bilocal model
(Corollary 7). -/
theorem isBilocalReducedCorrelation_iff_mixed (p : X → Y → Z → A → B → C → ℝ) :
    IsBilocalReducedCorrelation.{uX, uY, uZ, uA, uB, uC, w} p ↔
      IsBilocalMixedCorrelation.{uX, uY, uZ, uA, uB, uC, w} p :=
  ⟨IsBilocalReducedCorrelation.to_mixed, IsBilocalMixedCorrelation.to_reduced⟩

/-- Equivalence between the reduced bilocal model (Corollary 6) and the Renou–Xu model
(Corollary 8). -/
theorem isBilocalReducedCorrelation_iff_renouXu (p : X → Y → Z → A → B → C → ℝ) :
    IsBilocalReducedCorrelation.{uX, uY, uZ, uA, uB, uC, w} p ↔
      IsBilocalRenouXuCorrelation.{uX, uY, uZ, uA, uB, uC, w} p :=
  ⟨IsBilocalReducedCorrelation.to_renouXu, IsBilocalRenouXuCorrelation.to_reduced⟩

end ArbitraryDimEquivalences

end Papers.arxiv_2212_11299
