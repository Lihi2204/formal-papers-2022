/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masao Hirokawa, "Can quantum Rabi model
   with A^2-term avoid no-go theorem for spontaneous SUSY breaking?", arXiv:2209.04546 (v3),
   https://arxiv.org/abs/2209.04546. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnboundedOperator.FormPerturbation
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.CompactResolvent

import Mathlib.Topology.MetricSpace.Pseudo.Basic
import TauCeti.Analysis.Normed.Operator.Compact.HilbertAdjoint
import TauCeti.Analysis.Normed.Operator.Compact.StrongConvergence

/-!
# General Norm-Resolvent Convergence Principles

Norm-resolvent convergence principles for unbounded self-adjoint operators under standard Lean
axioms: bounded perturbations, compact-operator WOT/strong lifting, lower-semibounded real-point
transfer, unitary conjugations, and scalar rescalings.

## Main declarations

* `Papers.«arxiv-2209.04546».isSelfAdjoint_vadd`, `norm_comp_clm_comp_tendsto_zero`,
  `tendsto_norm_comp_of_tendsto_strong_isCompactOperator`,
  `tendsto_norm_comp_of_tendsto_strong_adjoint`, `tendsto_norm_resolvent_vadd_of_wot_zero`,
  `norm_resolvent_ofReal_le_of_hasLowerBound`, `tendsto_norm_resolvent_ofReal_of_hasLowerBound`,
  `norm_unitaryConj_resolvent_sub`, `tendsto_norm_resolvent_unitaryConj_at`,
  `tendsto_norm_resolvent_unitaryConj_of_hasCompactResolvent`, `tendsto_norm_resolvent_vadd_smul`.

## Source correspondence

`hirokawa_comment_rev2.tex` (`arXiv:2209.04546v3`), lines 200–392
(`eq:approx1`, `eq:approx2`, `eq:approx3`). Formalization notes: None.
-/

public section

noncomputable section

open Filter Topology
open scoped InnerProductSpace LinearPMap

namespace Papers.arxiv_2209_04546

/-! ### 1. Self-Adjointness of Bounded Perturbations -/

/-- Adding a bounded self-adjoint operator preserves self-adjointness. -/
theorem isSelfAdjoint_vadd {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) {B : H →L[ℂ] H}
    (hB : IsSelfAdjoint B) :
    IsSelfAdjoint ((B : H →ₗ[ℂ] H) +ᵥ A) :=
  LinearPMap.isSelfAdjoint_perturb_bounded hA hB

/-! ### 2. Compact-Operator WOT-to-Norm and Strong-to-Norm Convergence -/

private lemma opNorm_le_of_closedBall_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {T : H →L[ℂ] H} {C : ℝ} (hC : 0 ≤ C) (hball : ∀ x : H, ‖x‖ ≤ 1 → ‖T x‖ ≤ C) :
    ‖T‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound T hC fun x ↦ ?_
  by_cases hx : x = 0
  · subst hx; simp
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hb := hball (((‖x‖⁻¹ : ℝ) : ℂ) • x) (by simp [norm_smul, hx_pos.ne'])
    rwa [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le),
      inv_mul_le_iff₀ hx_pos, mul_comm ‖x‖ C] at hb

/-- A bounded family with `⟪x, V i y⟫ → 0` converges in norm when sandwiched by `K₁, K₂`. -/
theorem norm_comp_clm_comp_tendsto_zero {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {l : Filter ι}
    {K₁ K₂ : H →L[ℂ] H} (hK₁ : IsCompactOperator K₁) (hK₂ : IsCompactOperator K₂)
    {V : ι → H →L[ℂ] H} (hV_bd : ∃ M : ℝ, ∀ᶠ i in l, ‖V i‖ ≤ M)
    (hV_wot : ∀ x y : H, Tendsto (fun i ↦ ⟪x, V i y⟫_ℂ) l (𝓝 0)) :
    Tendsto (fun i ↦ K₁ ∘L V i ∘L K₂) l (𝓝 0) := by
  obtain ⟨M, hM_ev⟩ := hV_bd
  let C : ℝ := max M 0 + 1; let B : ℝ := C * (‖K₁‖ + ‖K₂‖ + 1)
  have hC_pos : 0 < C := by positivity
  have hB_pos : 0 < B := by positivity
  rw [Metric.tendsto_nhds]; intro ε hε
  let δ : ℝ := (ε / 2) / (3 * B); have hδ : 0 < δ := by positivity
  have hδB : δ * B = (ε / 2) / 3 := by dsimp only [δ]; field_simp [hB_pos.ne']
  obtain ⟨t₁, ht₁_sub, ht₁_fin, hcov₁⟩ := exists_finite_cover_balls_of_isCompact_closure
    ((isCompactOperator_iff_isCompact_closure_image_closedBall (K₁.adjoint : H →ₗ[ℂ] H)
      one_pos).mp (ContinuousLinearMap.isCompactOperator_adjoint_iff.mpr hK₁)) hδ
  obtain ⟨t₂, _, ht₂_fin, hcov₂⟩ := exists_finite_cover_balls_of_isCompact_closure
    ((isCompactOperator_iff_isCompact_closure_image_closedBall (K₂ : H →ₗ[ℂ] H) one_pos).mp hK₂) hδ
  have hwot_fin : ∀ᶠ i in l, ∀ p ∈ t₁ ×ˢ t₂, ‖⟪p.1, V i p.2⟫_ℂ‖ < (ε / 2) / 3 :=
    (ht₁_fin.prod ht₂_fin).eventually_all.mpr fun p _ ↦
      (tendsto_zero_iff_norm_tendsto_zero.mp (hV_wot p.1 p.2)).eventually
        (gt_mem_nhds (by positivity))
  filter_upwards [hM_ev, hwot_fin] with i hi_M hi_wot
  have hi_C : ‖V i‖ ≤ C := hi_M.trans ((le_max_left M 0).trans (le_add_of_nonneg_right zero_le_one))
  have hinner_lt : ∀ x y : H, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖⟪y, (K₁ ∘L V i ∘L K₂) x⟫_ℂ‖ < ε / 2 := by
    intro x y hx hy
    obtain ⟨u, hu_mem, hu_dist⟩ := Set.mem_iUnion₂.mp (hcov₁
      ⟨y, Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hy), rfl⟩)
    obtain ⟨v, hv_mem, hv_dist⟩ := Set.mem_iUnion₂.mp (hcov₂
      ⟨x, Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hx), rfl⟩)
    rw [Metric.mem_ball, dist_eq_norm] at hu_dist hv_dist
    have hu_norm : ‖u‖ ≤ ‖K₁‖ := by
      obtain ⟨y₀, hy₀, rfl⟩ := ht₁_sub hu_mem; rw [Metric.mem_closedBall, dist_zero_right] at hy₀
      exact (ContinuousLinearMap.le_opNorm K₁.adjoint y₀).trans <| by
        rw [ContinuousLinearMap.adjoint.norm_map]; exact mul_le_of_le_one_right (norm_nonneg K₁) hy₀
    have hsplit : ⟪y, (K₁ ∘L V i ∘L K₂) x⟫_ℂ = ⟪K₁.adjoint y - u, V i (K₂ x)⟫_ℂ +
        ⟪u, V i (K₂ x - v)⟫_ℂ + ⟪u, V i v⟫_ℂ := by
      simp only [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left K₁]
      rw [inner_sub_left, map_sub, inner_sub_right]; ring
    have hVK₂ : ‖V i (K₂ x)‖ ≤ B := (ContinuousLinearMap.le_opNorm _ _).trans <|
      (mul_le_mul hi_C ((K₂.le_opNorm x).trans (mul_le_of_le_one_right (norm_nonneg K₂) hx))
        (norm_nonneg _) hC_pos.le).trans (by nlinarith [norm_nonneg K₁, hC_pos.le])
    have ht1 : ‖⟪K₁.adjoint y - u, V i (K₂ x)⟫_ℂ‖ ≤ (ε / 2) / 3 :=
      (norm_inner_le_norm _ _).trans
        ((mul_le_mul hu_dist.le hVK₂ (norm_nonneg _) hδ.le).trans_eq hδB)
    have ht2 : ‖⟪u, V i (K₂ x - v)⟫_ℂ‖ ≤ (ε / 2) / 3 := by
      have hVuv := ((V i).le_opNorm _).trans
        (mul_le_mul hi_C hv_dist.le (norm_nonneg _) hC_pos.le)
      have huC : ‖u‖ * C ≤ B := by dsimp only [B]; nlinarith [norm_nonneg K₂, hu_norm, hC_pos.le]
      refine (norm_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_left hVuv (norm_nonneg _)).trans ?_)
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_right huC hδ.le).trans_eq (by rw [mul_comm, hδB])
    rw [hsplit]
    exact (norm_add_le _ _).trans_lt ((add_lt_add_of_le_of_lt ((norm_add_le _ _).trans
      (add_le_add ht1 ht2)) (hi_wot (u, v) (Set.mk_mem_prod hu_mem hv_mem))).trans_eq (by ring))
  rw [dist_zero_right]
  refine (opNorm_le_of_closedBall_le (half_pos hε).le fun x hx ↦ ?_).trans_lt (half_lt_self hε)
  set z : H := (K₁ ∘L V i ∘L K₂) x
  by_cases hz : z = 0
  · simp [hz, (half_pos hε).le]
  · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hlt : ‖⟪((‖z‖⁻¹ : ℝ) : ℂ) • z, z⟫_ℂ‖ < ε / 2 :=
      hinner_lt x (((‖z‖⁻¹ : ℝ) : ℂ) • z) hx (by simp [norm_smul, hz_pos.ne'])
    have hinner : ⟪((‖z‖⁻¹ : ℝ) : ℂ) • z, z⟫_ℂ = (‖z‖ : ℂ) := by
      rw [inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K, Complex.ofReal_inv, sq]
      exact inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hz_pos.ne') _
    rw [hinner, Complex.norm_real, Real.norm_of_nonneg hz_pos.le] at hlt; exact hlt.le

/-- Uniformly bounded, strongly convergent operators converge in norm after a compact map. -/
theorem tendsto_norm_comp_of_tendsto_strong_isCompactOperator
    {H H' H'' ι : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup H'] [NormedSpace ℂ H'] [NormedAddCommGroup H''] [NormedSpace ℂ H'']
    {l : Filter ι} {B : ι → H' →L[ℂ] H''} {B₀ : H' →L[ℂ] H''} {K : H →L[ℂ] H'}
    (hB_bd : ∃ M : ℝ, ∀ᶠ i in l, ‖B i‖ ≤ M)
    (hB_str : ∀ y : H', Tendsto (fun i ↦ B i y) l (𝓝 (B₀ y)))
    (hK : IsCompactOperator K) :
    Tendsto (fun i ↦ B i ∘L K) l (𝓝 (B₀ ∘L K)) := by
  classical
  obtain ⟨M, hM⟩ := hB_bd
  let A : ι → H' →L[ℂ] H'' := fun i ↦ if ‖B i‖ ≤ M then B i - B₀ else 0
  have hA_bd : ∀ i, ‖A i‖ ≤ max M 0 + ‖B₀‖ := fun i ↦ by
    by_cases hi : ‖B i‖ ≤ M <;> simp only [A, hi, ↓reduceIte, norm_zero]
    · exact (norm_sub_le _ _).trans (add_le_add (hi.trans (le_max_left M 0)) le_rfl)
    · positivity
  have hA_lim : ∀ y : H', Tendsto (fun i ↦ A i y) l (𝓝 0) := fun y ↦
    (tendsto_sub_nhds_zero_iff.mpr (hB_str y)).congr' <|
      hM.mono fun i hi ↦ by simp only [A, hi, ↓reduceIte, _root_.sub_apply]
  exact tendsto_sub_nhds_zero_iff.mp <|
    (ContinuousLinearMap.tendsto_comp_zero_of_isCompactOperator hA_bd hA_lim K hK).congr' <|
      hM.mono fun i hi ↦ by simp only [A, hi, ↓reduceIte, ContinuousLinearMap.sub_comp]

/-- Uniformly bounded operators with strongly convergent adjoints converge in norm before `K`. -/
theorem tendsto_norm_comp_of_tendsto_strong_adjoint
    {H H' H'' ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
    [NormedAddCommGroup H''] [InnerProductSpace ℂ H''] [CompleteSpace H'']
    {l : Filter ι} {B : ι → H' →L[ℂ] H''} {B₀ : H' →L[ℂ] H''} {K : H'' →L[ℂ] H}
    (hB_bd : ∃ M : ℝ, ∀ᶠ i in l, ‖B i‖ ≤ M)
    (hB_adj_str : ∀ y : H'', Tendsto (fun i ↦ (B i).adjoint y) l (𝓝 (B₀.adjoint y)))
    (hK : IsCompactOperator K) :
    Tendsto (fun i ↦ K ∘L B i) l (𝓝 (K ∘L B₀)) := by
  obtain ⟨M, hM⟩ := hB_bd
  have hadj_lim := tendsto_norm_comp_of_tendsto_strong_isCompactOperator
    ⟨M, hM.mono fun _ hi ↦ by rwa [ContinuousLinearMap.adjoint.norm_map]⟩ hB_adj_str
    (ContinuousLinearMap.isCompactOperator_adjoint_iff.mpr hK)
  rw [tendsto_iff_norm_sub_tendsto_zero] at hadj_lim ⊢
  exact hadj_lim.congr fun i ↦ by
    rw [← ContinuousLinearMap.adjoint_comp, ← ContinuousLinearMap.adjoint_comp,
      ← map_sub ContinuousLinearMap.adjoint, ContinuousLinearMap.adjoint.norm_map]

/-! ### 3. Norm-Resolvent Convergence Under WOT-Null Perturbations -/

/-- If `A` is self-adjoint with compact resolvent and `V i → 0` weakly with bounded norms,
`((V i) +ᵥ A).resolvent z → A.resolvent z` in norm at every nonreal `z`. -/
theorem tendsto_norm_resolvent_vadd_of_wot_zero {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {l : Filter ι}
    {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (hcomp : A.HasCompactResolvent)
    {V : ι → H →L[ℂ] H} (hV_sa : ∀ᶠ i in l, IsSelfAdjoint (V i))
    (hV_bd : ∃ M : ℝ, ∀ᶠ i in l, ‖V i‖ ≤ M)
    (hV_wot : ∀ x y : H, Tendsto (fun i ↦ ⟪x, V i y⟫_ℂ) l (𝓝 0))
    {z : ℂ} (hz : z.im ≠ 0) :
    Tendsto (fun i ↦ ((V i : H →ₗ[ℂ] H) +ᵥ A).resolvent z) l (𝓝 (A.resolvent z)) := by
  obtain ⟨M, hM⟩ := hV_bd
  have hz_im : RCLike.im z ≠ 0 := by simpa using hz
  have hz₀ : z ∈ A.resolventSet := hA.mem_resolventSet_of_im_ne_zero hz_im
  let R₀ : H →L[ℂ] H := A.resolvent z; let C : ℝ := 1 + max M 0 * |z.im|⁻¹
  have hsand : Tendsto (fun i ↦ R₀ ∘L V i ∘L R₀) l (𝓝 0) :=
    norm_comp_clm_comp_tendsto_zero (hcomp.isCompactOperator_resolvent hz₀)
      (hcomp.isCompactOperator_resolvent hz₀) ⟨M, hM⟩ hV_wot
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa only [zero_mul] using (tendsto_zero_iff_norm_tendsto_zero.mp hsand).mul_const C)
  filter_upwards [hV_sa, hM] with i hi_sa hi_M
  have hpert_sa := isSelfAdjoint_vadd hA hi_sa
  have hz_i := hpert_sa.mem_resolventSet_of_im_ne_zero hz_im
  let R_i : H →L[ℂ] H := ((V i : H →ₗ[ℂ] H) +ᵥ A).resolvent z
  have hres_eq : R_i - R₀ = R₀ ∘L V i ∘L R_i := by
    ext y
    have hmem_A : R_i y ∈ A.domain :=
      (LinearPMap.vadd_domain (V i : H →ₗ[ℂ] H) A) ▸ LinearPMap.resolvent_mem_domain hz_i y
    have hsmul_i := LinearPMap.smul_sub_apply_resolvent hz_i y
    rw [LinearPMap.vadd_apply, ContinuousLinearMap.coe_coe] at hsmul_i
    have hA_eq : z • R_i y - A ⟨R_i y, hmem_A⟩ = y + V i (R_i y) :=
      eq_add_of_sub_eq ((sub_add_eq_sub_sub_swap _ _ _).symm.trans hsmul_i)
    have happ := congrArg R₀ hA_eq
    rw [LinearPMap.resolvent_smul_sub_apply hz₀ ⟨R_i y, hmem_A⟩, map_add] at happ
    simpa only [_root_.sub_apply, ContinuousLinearMap.comp_apply] using sub_eq_iff_eq_add'.mpr happ
  have hfactor : R_i - R₀ = (R₀ ∘L V i ∘L R₀) ∘L ((1 : H →L[ℂ] H) + V i ∘L R_i) := by
    have hR_i : R_i = R₀ ∘L ((1 : H →L[ℂ] H) + V i ∘L R_i) := by
      rw [ContinuousLinearMap.comp_add, show R₀ ∘L (1 : H →L[ℂ] H) = R₀ from rfl, ← hres_eq]; abel
    nth_rw 1 [hres_eq, hR_i]; simp only [ContinuousLinearMap.comp_assoc]
  have hnorm_fac : ‖(1 : H →L[ℂ] H) + V i ∘L R_i‖ ≤ C := (norm_add_le _ _).trans <|
    add_le_add ContinuousLinearMap.norm_id_le ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hi_M.trans (le_max_left M 0)) (by simpa using hpert_sa.norm_resolvent_le hz_im)
        (norm_nonneg _) (by positivity)))
  rw [hfactor]; exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by gcongr)

/-! ### 4. Lower-Semibounded Resolvent Norm Bounds and Real-Point Transfer -/

/-- Resolvent norm bound `(γ - lam)⁻¹` for `A` self-adjoint with lower bound `γ > lam`. -/
theorem norm_resolvent_ofReal_le_of_hasLowerBound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {γ lam : ℝ} (hA_lb : A.HasLowerBound γ) (hlam : lam < γ) :
    ‖A.resolvent (lam : ℂ)‖ ≤ (γ - lam)⁻¹ :=
  hA.norm_resolvent_le_of_norm_le (sub_pos.mpr hlam) fun x ↦ by
    rw [norm_sub_rev]; exact hA_lb.mul_norm_le_norm_sub_smul lam x

/-- Norm-resolvent convergence at `z₀` transfers to real points `lam < γ` below a lower bound. -/
theorem tendsto_norm_resolvent_ofReal_of_hasLowerBound {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {l : Filter ι}
    {T : ι → H →ₗ.[ℂ] H} {T₀ : H →ₗ.[ℂ] H}
    (hT : ∀ᶠ i in l, IsSelfAdjoint (T i)) (hT₀ : IsSelfAdjoint T₀)
    {γ : ℝ} (hT_lb : ∀ᶠ i in l, (T i).HasLowerBound γ) (hT₀_lb : T₀.HasLowerBound γ)
    {z₀ : ℂ} (hz₀ : ∀ᶠ i in l, z₀ ∈ (T i).resolventSet) (hz₀_0 : z₀ ∈ T₀.resolventSet)
    (hconv : Tendsto (fun i ↦ (T i).resolvent z₀) l (𝓝 (T₀.resolvent z₀)))
    {lam : ℝ} (hlam : lam < γ) :
    Tendsto (fun i ↦ (T i).resolvent (lam : ℂ)) l (𝓝 (T₀.resolvent (lam : ℂ))) := by
  have hz_0 : (lam : ℂ) ∈ T₀.resolventSet := hT₀_lb.ofReal_mem_resolventSet hT₀ hlam
  let K : ℝ := 1 + ‖z₀ - (lam : ℂ)‖ * (γ - lam)⁻¹
  have hK_nn : 0 ≤ K :=
    add_nonneg zero_le_one (mul_nonneg (norm_nonneg _) (inv_nonneg.mpr (sub_pos.mpr hlam).le))
  have hbd : ∀ {S : H →ₗ.[ℂ] H}, IsSelfAdjoint S → S.HasLowerBound γ →
      ‖(1 : H →L[ℂ] H) + (z₀ - (lam : ℂ)) • S.resolvent (lam : ℂ)‖ ≤ K := fun hS hS_lb ↦
    (norm_add_le _ _).trans <| by
      rw [norm_smul]; dsimp only [K]; gcongr; exacts [ContinuousLinearMap.norm_id_le,
        norm_resolvent_ofReal_le_of_hasLowerBound hS hS_lb hlam]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa only [mul_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp hconv).const_mul (K ^ 2))
  filter_upwards [hT, hT_lb, hz₀] with i hi_sa hi_lb hi_z₀
  have hz_i : (lam : ℂ) ∈ (T i).resolventSet := hi_lb.ofReal_mem_resolventSet hi_sa hlam
  rw [LinearPMap.resolvent_sub_resolvent_factor hz_i hi_z₀ hz_0 hz₀_0]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
    (mul_le_mul ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right
      (hbd hi_sa hi_lb) (norm_nonneg _))) (hbd hT₀ hT₀_lb) (norm_nonneg _)
      (mul_nonneg hK_nn (norm_nonneg _))).trans_eq (by ring)

/-! ### 5. Norm-Resolvent Convergence Under Unitary Conjugation -/

private lemma norm_lie_comp_clm_comp_symm {H H' : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    (U : H ≃ₗᵢ[ℂ] H') (S : H →L[ℂ] H) :
    ‖(U : H →L[ℂ] H') ∘L S ∘L (U.symm : H' →L[ℂ] H)‖ = ‖S‖ := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg S) fun y ↦ ?_)
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_)
  · simpa [U.norm_map, U.symm.norm_map] using S.le_opNorm (U.symm y)
  · simpa [U.norm_map, U.symm_apply_apply] using
      ((U : H →L[ℂ] H') ∘L S ∘L (U.symm : H' →L[ℂ] H)).le_opNorm (U x)

private lemma lie_symm_adjoint_eq {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
    (U : H ≃ₗᵢ[ℂ] H') : (U.symm : H' →L[ℂ] H).adjoint = (U : H →L[ℂ] H') := by
  ext x; refine ext_inner_right ℂ fun y ↦ ?_
  simpa [ContinuousLinearMap.adjoint_inner_left, U.apply_symm_apply] using
    (U.inner_map_map x (U.symm y)).symm

/-- Unitary conjugation preserves the operator-norm distance between resolvents. -/
theorem norm_unitaryConj_resolvent_sub {H H' : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] (U : H ≃ₗᵢ[ℂ] H')
    {T₁ T₂ : H →ₗ.[ℂ] H} {z : ℂ} (hz₁ : z ∈ T₁.resolventSet) (hz₂ : z ∈ T₂.resolventSet) :
    ‖(LinearPMap.unitaryConj U T₁).resolvent z - (LinearPMap.unitaryConj U T₂).resolvent z‖ =
      ‖T₁.resolvent z - T₂.resolvent z‖ := by
  rw [LinearPMap.resolvent_unitaryConj U hz₁, LinearPMap.resolvent_unitaryConj U hz₂,
    ← ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.sub_comp]
  exact norm_lie_comp_clm_comp_symm U (T₁.resolvent z - T₂.resolvent z)

/-- Norm-resolvent convergence at `z` with compact `T₀.resolvent z` and `U i → U₀` strongly
implies norm-resolvent convergence of `unitaryConj (U i) (T i)` at `z`. -/
theorem tendsto_norm_resolvent_unitaryConj_at {H H' ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] [CompleteSpace H'] {l : Filter ι}
    {U : ι → H ≃ₗᵢ[ℂ] H'} {U₀ : H ≃ₗᵢ[ℂ] H'} {T : ι → H →ₗ.[ℂ] H} {T₀ : H →ₗ.[ℂ] H}
    {z : ℂ} (hz : ∀ᶠ i in l, z ∈ (T i).resolventSet) (hz₀ : z ∈ T₀.resolventSet)
    (hcomp : IsCompactOperator (T₀.resolvent z))
    (hR : Tendsto (fun i ↦ (T i).resolvent z) l (𝓝 (T₀.resolvent z)))
    (hU : ∀ x : H, Tendsto (fun i ↦ U i x) l (𝓝 (U₀ x))) :
    Tendsto (fun i ↦ (LinearPMap.unitaryConj (U i) (T i)).resolvent z) l
      (𝓝 ((LinearPMap.unitaryConj U₀ T₀).resolvent z)) := by
  let W : ι → H →L[ℂ] H' := fun i ↦ (U i : H →L[ℂ] H'); let W₀ : H →L[ℂ] H' := (U₀ : H →L[ℂ] H')
  let Ws : ι → H' →L[ℂ] H := fun i ↦ ((U i).symm : H' →L[ℂ] H)
  let Ws₀ : H' →L[ℂ] H := (U₀.symm : H' →L[ℂ] H)
  have hleft : Tendsto (fun i ↦ W i ∘L T₀.resolvent z) l (𝓝 (W₀ ∘L T₀.resolvent z)) :=
    tendsto_norm_comp_of_tendsto_strong_isCompactOperator ⟨1, Eventually.of_forall fun i ↦
      (U i).toLinearIsometry.norm_toContinuousLinearMap_le⟩ hU hcomp
  have hright : Tendsto (fun i ↦ T₀.resolvent z ∘L Ws i) l (𝓝 (T₀.resolvent z ∘L Ws₀)) :=
    tendsto_norm_comp_of_tendsto_strong_adjoint ⟨1, Eventually.of_forall fun i ↦
      (U i).symm.toLinearIsometry.norm_toContinuousLinearMap_le⟩
      (fun x ↦ by simp only [Ws, Ws₀, lie_symm_adjoint_eq]; exact hU x) hcomp
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ <| by
    simpa only [add_zero] using ((tendsto_iff_norm_sub_tendsto_zero.mp hR).add
      (tendsto_iff_norm_sub_tendsto_zero.mp hleft)).add
        (tendsto_iff_norm_sub_tendsto_zero.mp hright)
  filter_upwards [hz] with i hi_z
  rw [LinearPMap.resolvent_unitaryConj (U i) hi_z, LinearPMap.resolvent_unitaryConj U₀ hz₀]
  have hsplit : W i ∘L (T i).resolvent z ∘L Ws i - W₀ ∘L T₀.resolvent z ∘L Ws₀ =
      W i ∘L ((T i).resolvent z - T₀.resolvent z) ∘L Ws i +
        (W i ∘L T₀.resolvent z - W₀ ∘L T₀.resolvent z) ∘L Ws i +
        W₀ ∘L (T₀.resolvent z ∘L Ws i - T₀.resolvent z ∘L Ws₀) := by
    simp only [W, W₀, Ws, Ws₀, ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp,
      ContinuousLinearMap.comp_assoc]; abel
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    (norm_lie_comp_clm_comp_symm (U i) _).le ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _)
        (U i).symm.toLinearIsometry.norm_toContinuousLinearMap_le))))
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _)
      U₀.toLinearIsometry.norm_toContinuousLinearMap_le)))

/-- Norm-resolvent convergence at `z₀` with `T₀.HasCompactResolvent` and `U i → U₀` strongly
implies norm-resolvent convergence of `unitaryConj (U i) (T i)` at every nonreal `z`. -/
theorem tendsto_norm_resolvent_unitaryConj_of_hasCompactResolvent
    {H H' ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H'] {l : Filter ι}
    {U : ι → H ≃ₗᵢ[ℂ] H'} {U₀ : H ≃ₗᵢ[ℂ] H'} {T : ι → H →ₗ.[ℂ] H} {T₀ : H →ₗ.[ℂ] H}
    (hT : ∀ᶠ i in l, IsSelfAdjoint (T i)) (hT₀ : IsSelfAdjoint T₀)
    (hcomp : T₀.HasCompactResolvent)
    {z₀ : ℂ} (hz₀ : ∀ᶠ i in l, z₀ ∈ (T i).resolventSet) (hz₀_0 : z₀ ∈ T₀.resolventSet)
    (hR : Tendsto (fun i ↦ (T i).resolvent z₀) l (𝓝 (T₀.resolvent z₀)))
    (hU : ∀ x : H, Tendsto (fun i ↦ U i x) l (𝓝 (U₀ x)))
    {z : ℂ} (hz : z.im ≠ 0) :
    Tendsto (fun i ↦ (LinearPMap.unitaryConj (U i) (T i)).resolvent z) l
      (𝓝 ((LinearPMap.unitaryConj U₀ T₀).resolvent z)) := by
  have hz_im : RCLike.im z ≠ 0 := by simpa using hz
  have hz_0 : z ∈ T₀.resolventSet := hT₀.mem_resolventSet_of_im_ne_zero hz_im
  exact tendsto_norm_resolvent_unitaryConj_at (hT.mono fun _ hi ↦
    hi.mem_resolventSet_of_im_ne_zero hz_im) hz_0 (hcomp.isCompactOperator_resolvent hz_0)
    (tendsto_iff_norm_sub_tendsto_zero.mpr
      (LinearPMap.tendsto_norm_resolvent_of_tendsto_norm_resolvent_at hT hT₀ hz₀ hz₀_0
        (tendsto_iff_norm_sub_tendsto_zero.mp hR) hz_im)) hU

/-! ### 6. Norm-Resolvent Convergence Under Scalar Rescaling and Norm-Vanishing Perturbations -/

/-- If `A` is self-adjoint, `c i → c₀ ≠ 0`, and self-adjoint `V i → 0` in norm, then
`(V i +ᵥ (c i • A)).resolvent z → (c₀ • A).resolvent z` in norm at every nonreal `z`. -/
theorem tendsto_norm_resolvent_vadd_smul {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {l : Filter ι}
    {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {c : ι → ℝ} {c₀ : ℝ} (hc₀ : c₀ ≠ 0) (hc : Tendsto c l (𝓝 c₀))
    {V : ι → H →L[ℂ] H} (hV_sa : ∀ᶠ i in l, IsSelfAdjoint (V i))
    (hV_norm : Tendsto V l (𝓝 0)) {z : ℂ} (hz : z.im ≠ 0) :
    Tendsto (fun i ↦ ((V i : H →ₗ[ℂ] H) +ᵥ ((c i : ℂ) • A)).resolvent z) l
      (𝓝 (((c₀ : ℂ) • A).resolvent z)) := by
  have hz_im : RCLike.im z ≠ 0 := by simpa using hz
  have hc₀A_sa := LinearPMap.isSelfAdjoint_real_smul hA hc₀
  have hz₀ := hc₀A_sa.mem_resolventSet_of_im_ne_zero hz_im
  let R₀ : H →L[ℂ] H := ((c₀ : ℂ) • A).resolvent z; let K : ℝ := ‖z‖ * |z.im|⁻¹ + 1 + |z.im|⁻¹
  have hR₀_norm : ‖R₀‖ ≤ |z.im|⁻¹ := by simpa using hc₀A_sa.norm_resolvent_le hz_im
  have hcoeff : Tendsto (fun i ↦ ‖(1 : ℂ) - ((c₀ / c i : ℝ) : ℂ)‖) l (𝓝 0) := by
    have hdiv : Tendsto (fun i ↦ c₀ / c i) l (𝓝 1) := by
      rw [← div_self hc₀]; exact (tendsto_const_nhds (x := c₀)).div hc hc₀
    simpa only [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      sub_self, abs_zero] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hdiv).abs
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (by
    simpa only [mul_zero, add_zero] using ((tendsto_zero_iff_norm_tendsto_zero.mp
      hV_norm).const_mul (|z.im|⁻¹ ^ 2)).add (hcoeff.const_mul (|z.im|⁻¹ * K)))
  filter_upwards [hV_sa, hc.eventually (eventually_ne_nhds hc₀),
    (tendsto_zero_iff_norm_tendsto_zero.mp hV_norm).eventually (Iic_mem_nhds zero_lt_one)] with
    i hi_sa hi_c hi_Vbd
  have hpert_sa := isSelfAdjoint_vadd (LinearPMap.isSelfAdjoint_real_smul hA hi_c) hi_sa
  have hz_i := hpert_sa.mem_resolventSet_of_im_ne_zero hz_im
  let R_i : H →L[ℂ] H := ((V i : H →ₗ[ℂ] H) +ᵥ ((c i : ℂ) • A)).resolvent z
  have hR_i_norm : ‖R_i‖ ≤ |z.im|⁻¹ := by simpa using hpert_sa.norm_resolvent_le hz_im
  have hdiff_eq : R_i - R₀ = R₀ ∘L V i ∘L R_i +
      ((1 : ℂ) - ((c₀ / c i : ℝ) : ℂ)) • (R₀ ∘L (z • R_i - 1 - V i ∘L R_i)) := by
    ext y
    have hmem_A : R_i y ∈ A.domain := by
      simpa [LinearPMap.vadd_domain, LinearPMap.smul_domain] using
        LinearPMap.resolvent_mem_domain hz_i y
    have hmem_c0 : R_i y ∈ ((c₀ : ℂ) • A).domain :=
      (LinearPMap.smul_domain (c₀ : ℂ) A).symm ▸ hmem_A
    have hsmul_i := LinearPMap.smul_sub_apply_resolvent hz_i y
    rw [LinearPMap.vadd_apply, LinearPMap.smul_apply, ContinuousLinearMap.coe_coe] at hsmul_i
    have hci_apply : (c i : ℂ) • A ⟨R_i y, hmem_A⟩ = z • R_i y - y - V i (R_i y) := by
      have h1 : z • R_i y - (z • R_i y - (V i (R_i y) + (c i : ℂ) • A ⟨R_i y, hmem_A⟩)) -
          V i (R_i y) = (c i : ℂ) • A ⟨R_i y, hmem_A⟩ := by abel
      rw [hsmul_i] at h1; exact h1.symm
    have hc0 : ((c₀ : ℂ) • A) ⟨R_i y, hmem_c0⟩ =
        ((c₀ / c i : ℝ) : ℂ) • (z • R_i y - y - V i (R_i y)) := by
      rw [LinearPMap.smul_apply, show (⟨R_i y, hmem_c0⟩ : A.domain) = ⟨R_i y, hmem_A⟩ from rfl,
        ← hci_apply, smul_smul, Complex.ofReal_div]
      congr 1; field_simp [Complex.ofReal_ne_zero.mpr hi_c]
    have happ := congrArg R₀ (show z • R_i y - ((c₀ : ℂ) • A) ⟨R_i y, hmem_c0⟩ =
        y + V i (R_i y) + ((1 : ℂ) - ((c₀ / c i : ℝ) : ℂ)) • (z • R_i y - y - V i (R_i y)) by
      rw [hc0, sub_smul, one_smul]; abel)
    rw [LinearPMap.resolvent_smul_sub_apply hz₀ ⟨R_i y, hmem_c0⟩, map_add, map_add, map_smul]
      at happ
    simpa only [_root_.sub_apply, _root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.comp_apply, one_apply_eq_self] using
      sub_eq_iff_eq_add'.mpr (happ.trans (by abel))
  have hnorm_mid : ‖z • R_i - 1 - V i ∘L R_i‖ ≤ K := by
    have h1 : ‖z • R_i - (1 : H →L[ℂ] H)‖ ≤ ‖z‖ * |z.im|⁻¹ + 1 := (norm_sub_le _ _).trans
      (add_le_add (by rw [norm_smul]; gcongr) ContinuousLinearMap.norm_id_le)
    have h2 : ‖V i ∘L R_i‖ ≤ |z.im|⁻¹ := (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
      (mul_le_mul hi_Vbd hR_i_norm (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
  rw [hdiff_eq]; refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
      (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))).trans
      ((mul_le_mul hR₀_norm (mul_le_mul_of_nonneg_left hR_i_norm (norm_nonneg _))
        (by positivity) (by positivity)).trans_eq (by ring))
  · rw [norm_smul]; exact ((mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _)
      (norm_nonneg _)).trans (mul_le_mul_of_nonneg_left (mul_le_mul hR₀_norm hnorm_mid
        (norm_nonneg _) (by positivity)) (norm_nonneg _))).trans_eq (by ring)

end Papers.arxiv_2209_04546

end
