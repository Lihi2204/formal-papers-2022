module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Harold Alcantara, Ching-pei Lee,
   "Global convergence and acceleration of projection methods for feasibility problems involving
   union convex sets", arXiv:2202.10052, https://arxiv.org/abs/2202.10052. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_10052.PdmcDefs

import PaperLib.Optimization.FirstOrder.StrongSmooth

/-!
# Proximal Difference-of-Min-Convex Optimization: Full-Sequence and $Q$-Linear Convergence

Formalizes Section 5.2 (Theorem ,
Remark , Remark , and
Proposition ) of Jan Harold Alcantara and Ching-pei Lee, *Global
convergence and acceleration of projection methods for feasibility problems involving union convex
sets* (`arXiv:2202.10052v4`, `pm-lcp.tex`, lines 2637–2949), under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2202_10052.tendsto_of_pdmcOp_of_nonexpansive_grad_h`,
  `Papers.arxiv_2202_10052.tendsto_of_pdmcOp_of_h_eq_zero`,
  `Papers.arxiv_2202_10052.tendsto_of_pdmcOp`,
  `Papers.arxiv_2202_10052.tendsto_of_pdmcOp_of_convex_g_le`.
- `Papers.arxiv_2202_10052.lipschitzWith_one_gradStep_of_convexOn`,
  `Papers.arxiv_2202_10052.isMinConvexAssump_charIndicator`,
  `Papers.arxiv_2202_10052.eventually_mem_biUnion_of_psOp`,
  `Papers.arxiv_2202_10052.tendsto_and_eventually_mem_biUnion_of_psOp`,
  `Papers.arxiv_2202_10052.tendsto_qLinear_of_psOp`.
- `Papers.arxiv_2202_10052.pdmcWitness_isMinConvexAssump`,
  `Papers.arxiv_2202_10052.psWitness_prop_linear_ps`.

## Source correspondence

- : `tendsto_of_pdmcOp_of_nonexpansive_grad_h`,
  `tendsto_of_pdmcOp_of_h_eq_zero`, `tendsto_of_pdmcOp`, `tendsto_of_pdmcOp_of_convex_g_le`.
- , :
  `lipschitzWith_one_gradStep_of_convexOn`, `isMinConvexAssump_charIndicator`,
  `eventually_mem_biUnion_of_psOp`, `tendsto_and_eventually_mem_biUnion_of_psOp`.
- : `tendsto_qLinear_of_psOp`.

## Source notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2202_10052

open Filter Set Topology Optimization SetValuedMap
open scoped ENNReal NNReal RealInnerProductSpace

section FullSequenceAndLinearRate

variable {E ιI ιJ ιM : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nonempty ιI] [Finite ιI] [Nonempty ιJ] [Finite ιJ] [Nonempty ιM] [Finite ιM]
  {fᵢ : ιI → E → ℝ} {gradfᵢ : ιI → E → E} {Lᵢ : ιI → ℝ} {gⱼ : ιJ → E → EReal} {ρ : ℝ}
  {hₘ : ιM → E → ℝ} {gradhₘ : ιM → E → E}

omit [FiniteDimensional ℝ E] [Nonempty ιI] [Finite ιI] [Nonempty ιJ] [Finite ιJ]
  [Nonempty ιM] in
private lemma grad_h_eq_zero_of_iSup_eq_zero (h : IsMinConvexAssump fᵢ gradfᵢ Lᵢ gⱼ ρ hₘ gradhₘ)
    (hh0 : ∀ w, (⨆ m, hₘ m w) = 0) (m : ιM) (w : E) : gradhₘ m w = 0 := by
  by_contra hne
  have hnorm_pos : 0 < ‖gradhₘ m w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hne)
  let t : ℝ := max 1 ((-hₘ m w + 1) / ‖gradhₘ m w‖ ^ 2)
  have htan := (h.convexOn_h m).add_inner_le_of_hasFDerivAt
    (h.hasFDerivAt_h m w) (w + t • gradhₘ m w)
  have hsup := le_ciSup (Set.Finite.bddAbove (Set.finite_range fun k ↦ hₘ k (w + t • gradhₘ m w))) m
  rw [hh0 (w + t • gradhₘ m w)] at hsup
  rw [add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq] at htan
  have hmul : -hₘ m w + 1 ≤ t * ‖gradhₘ m w‖ ^ 2 := (div_le_iff₀ hnorm_pos).1 (le_max_right _ _)
  linarith

private lemma tendsto_of_pdmcOp_of_comp_lip (h : IsMinConvexAssump fᵢ gradfᵢ Lᵢ gⱼ ρ hₘ gradhₘ)
    {lam : ℝ≥0} (hlam_pos : 0 < lam) (hρ0 : 0 ≤ ρ)
    {κ₀ : ℝ} (hκ₀_nonneg : 0 ≤ κ₀) (hκ₀_le_one : κ₀ ≤ 1)
    (hcomp_lip : ∀ k : {k : ιI × ιJ × ιM // (pdmcDom fᵢ gradfᵢ gⱼ hₘ gradhₘ lam k).Nonempty},
      LipschitzWith (Real.toNNReal κ₀) (fun x ↦ TauCeti.proximalMap (gⱼ k.1.2.1) lam
        (x - (lam : ℝ) • gradfᵢ k.1.1 x + (lam : ℝ) • gradhₘ k.1.2.2 x)))
    {w : ℕ → E} (hw : SetValuedMap.IsFixedPtSeq (pdmcOp fᵢ gradfᵢ gⱼ hₘ gradhₘ lam) w)
    {wStar : E} (hwStar : MapClusterPt wStar atTop w)
    (hwStar_fix : wStar ∈ SetValuedMap.fixedPoints (pdmcOp fᵢ gradfᵢ gⱼ hₘ gradhₘ lam))
    (hsingle : (pdmcOp fᵢ gradfᵢ gⱼ hₘ gradhₘ lam wStar).Subsingleton) :
    Tendsto w atTop (𝓝 wStar) ∧
      (∃ N, ∀ k ≥ N, SetValuedMap.activeIndices
        (fun k : {k : ιI × ιJ × ιM // (pdmcDom fᵢ gradfᵢ gⱼ hₘ gradhₘ lam k).Nonempty} ↦
          pdmcDom fᵢ gradfᵢ gⱼ hₘ gradhₘ lam k.1) (w k) ⊆
        SetValuedMap.activeIndices
          (fun k : {k : ιI × ιJ × ιM // (pdmcDom fᵢ gradfᵢ gⱼ hₘ gradhₘ lam k).Nonempty} ↦
            pdmcDom fᵢ gradfᵢ gⱼ hₘ gradhₘ lam k.1) wStar) ∧
      (κ₀ < 1 → ∃ N, ∃ κ ∈ Set.Ico (0 : ℝ) 1, ∀ k ≥ N,
        ‖w (k + 1) - wStar‖ ≤ κ * ‖w k - wStar‖) := by
  have hlam_rho : ((lam : ℝ) : EReal) < rhoStepThreshold ρ := by
    rw [rhoStepThreshold_of_nonneg hρ0]; exact EReal.coe_lt_top _
  have hcalm_of : ∀ (k : {k : ιI × ιJ × ιM // (pdmcDom fᵢ gradfᵢ gⱼ hₘ gradhₘ lam k).Nonempty})
      (_ : wStar ∈ pdmcDom fᵢ gradfᵢ gⱼ hₘ gradhₘ lam k.1),
      SetValuedMap.IsCalmAtWithin (pdmcComp gradfᵢ gⱼ gradhₘ lam k.1)
        (pdmcDom fᵢ gradfᵢ gⱼ hₘ gradhₘ lam k.1) κ₀ wStar := fun k hk ↦ by
    have hcalm := SetValuedMap.isCalmAtWithin_singleton_of_lipschitzWith hk (hcomp_lip k)
    rw [Real.coe_toNNReal κ₀ hκ₀_nonneg] at hcalm
    rw [funext (pdmcComp_def gradfᵢ gⱼ gradhₘ lam k.1)]; exact hcalm
  have hfull := SetValuedMap.tendsto_of_isFixedPtSeq_of_eq_singleton_of_isCalmAtWithin
    (pdmcOp_isUnionUscDecomp h hlam_pos hlam_rho) hw hwStar
    (hsingle.eq_singleton_of_mem (mem_fixedPoints_iff.mp hwStar_fix)) fun k hk ↦
      ⟨κ₀, ⟨hκ₀_nonneg, hκ₀_le_one⟩,
        hcalm_of k (by simpa only [SetValuedMap.mem_activeIndices_iff] using hk)⟩
  exact ⟨hfull.1, hfull.2.1, fun hκ₀_lt ↦ hfull.2.2 fun k hk ↦
    ⟨κ₀, ⟨hκ₀_nonneg, hκ₀_lt⟩,
      hcalm_of k (by simpa only [SetValuedMap.mem_activeIndices_iff] using hk)⟩⟩

omit [Nonempty ιI] [Finite ιI] [Nonempty ιJ] [Finite ιJ]
  [Nonempty ιM] [Finite ιM] in
private lemma pdmcOp_comp_lip_case_a (h : IsMinConvexAssump fᵢ gradfᵢ Lᵢ gⱼ ρ hₘ gradhₘ)
    {lam : ℝ≥0} (hlam_pos : 0 < lam) (hρ : 1 ≤ ρ)
    (hf_nonexp : ∀ i, LipschitzWith 1 (fun x ↦ x - (lam : ℝ) • gradfᵢ i x))
    (hh_nonexp : ∀ m, LipschitzWith 1 (gradhₘ m))
    (k : {k : ιI × ιJ × ιM // (pdmcDom fᵢ gradfᵢ gⱼ hₘ gradhₘ lam k).Nonempty}) :
    LipschitzWith (Real.toNNReal ((1 + (lam : ℝ)) / (1 + ρ * (lam : ℝ))))
      (fun x ↦ TauCeti.proximalMap (gⱼ k.1.2.1) lam
        (x - (lam : ℝ) • gradfᵢ k.1.1 x + (lam : ℝ) • gradhₘ k.1.2.2 x)) := by
  have hρlam : 0 < 1 + ρ * (lam : ℝ) := by nlinarith [NNReal.coe_nonneg lam]
  let κ₀ : ℝ := (1 + (lam : ℝ)) / (1 + ρ * (lam : ℝ))
  have hprox := lipschitzWith_proximalMap_of_isRhoConvex (h.isRhoConvex k.1.2.1)
    (h.lowerSemicontinuous_piece k.1.2.1) hlam_pos hρlam
  have hstep : LipschitzWith (1 + lam)
      (fun x ↦ x - (lam : ℝ) • gradfᵢ k.1.1 x + (lam : ℝ) • gradhₘ k.1.2.2 x) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      have h1 := (hf_nonexp k.1.1).dist_le_mul x y
      have h2 := (hh_nonexp k.1.2.2).dist_le_mul x y
      simp only [NNReal.coe_one, one_mul, dist_eq_norm, NNReal.coe_add] at h1 h2 ⊢
      calc ‖(x - (lam : ℝ) • gradfᵢ k.1.1 x + (lam : ℝ) • gradhₘ k.1.2.2 x) -
            (y - (lam : ℝ) • gradfᵢ k.1.1 y + (lam : ℝ) • gradhₘ k.1.2.2 y)‖
          = ‖((x - (lam : ℝ) • gradfᵢ k.1.1 x) - (y - (lam : ℝ) • gradfᵢ k.1.1 y)) +
              (lam : ℝ) • (gradhₘ k.1.2.2 x - gradhₘ k.1.2.2 y)‖ := by rw [smul_sub]; abel_nf
        _ ≤ ‖(x - (lam : ℝ) • gradfᵢ k.1.1 x) - (y - (lam : ℝ) • gradfᵢ k.1.1 y)‖ +
              (lam : ℝ) * ‖gradhₘ k.1.2.2 x - gradhₘ k.1.2.2 y‖ :=
            (norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_of_nonneg lam.coe_nonneg])
        _ ≤ (1 + (lam : ℝ)) * ‖x - y‖ := by nlinarith [lam.coe_nonneg]
  refine (hprox.comp hstep).weaken ?_
  rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_one,
    Real.coe_toNNReal _ (by positivity),
    Real.coe_toNNReal κ₀ (div_nonneg (by positivity) hρlam.le)]
  simp only [κ₀]; field_simp; exact le_rfl

omit [Nonempty ιI] [Finite ιI] [Nonempty ιJ] [Finite ιJ] [Nonempty ιM] in
private lemma pdmcOp_comp_lip_of_h_eq_zero (h : IsMinConvexAssump fᵢ gradfᵢ Lᵢ gⱼ ρ hₘ gradhₘ)
    {lam : ℝ≥0} (hlam_pos : 0 < lam) (hρ : 0 ≤ ρ)
    (hf_nonexp : ∀ i, LipschitzWith 1 (fun x ↦ x - (lam : ℝ) • gradfᵢ i x))
    (hh0 : ∀ w, (⨆ m, hₘ m w) = 0)
    (k : {k : ιI × ιJ × ιM // (pdmcDom fᵢ gradfᵢ gⱼ hₘ gradhₘ lam k).Nonempty}) :
    LipschitzWith (Real.toNNReal (1 + ρ * (lam : ℝ))⁻¹)
      (fun x ↦ TauCeti.proximalMap (gⱼ k.1.2.1) lam
        (x - (lam : ℝ) • gradfᵢ k.1.1 x + (lam : ℝ) • gradhₘ k.1.2.2 x)) := by
  have hρlam : 0 < 1 + ρ * (lam : ℝ) := by nlinarith [mul_nonneg hρ lam.coe_nonneg]
  have hprox := lipschitzWith_proximalMap_of_isRhoConvex (h.isRhoConvex k.1.2.1)
    (h.lowerSemicontinuous_piece k.1.2.1) hlam_pos hρlam
  have hgrad_h0 := grad_h_eq_zero_of_iSup_eq_zero h hh0
  simpa only [mul_one, Function.comp_def, hgrad_h0, smul_zero, add_zero] using
    hprox.comp (hf_nonexp k.1.1)

/-- **Global full-sequence and linear convergence of PDMC (case (a))**: when `Id - lam • gradfᵢ i`
and `gradhₘ m` are `1`-Lipschitz, `1 ≤ ρ`, `0 < lam < L⁻¹`, and `pdmcOp ... lam wStar` is a
singleton at cluster point `wStar`, the full sequence converges to `wStar`, with a local
$Q$-linear rate when `1 < ρ`. -/
theorem tendsto_of_pdmcOp_of_nonexpansive_grad_h
    (h : IsMinConvexAssump fᵢ gradfᵢ Lᵢ gⱼ ρ hₘ gradhₘ)
    {lam : ℝ≥0} (hlam_pos : 0 < lam) (hlam_lt : (lam : ℝ) < (pdmcLipMax Lᵢ)⁻¹)
    (hf_nonexp : ∀ i, LipschitzWith 1 (fun x ↦ x - (lam : ℝ) • gradfᵢ i x))
    (hh_nonexp : ∀ m, LipschitzWith 1 (gradhₘ m)) (hρ : 1 ≤ ρ)
    {w : ℕ → E} (hw : SetValuedMap.IsFixedPtSeq (pdmcOp fᵢ gradfᵢ gⱼ hₘ gradhₘ lam) w)
    {wStar : E} (hwStar : MapClusterPt wStar atTop w)
    (hsingle : (pdmcOp fᵢ gradfᵢ gⱼ hₘ gradhₘ lam wStar).Subsingleton) :
    Tendsto w atTop (𝓝 wStar) ∧
      (1 < ρ → ∃ N, ∃ κ ∈ Set.Ico (0 : ℝ) 1, ∀ k ≥ N, ‖w (k + 1) - wStar‖ ≤ κ * ‖w k - wStar‖) := by
  have hρlam : 0 < 1 + ρ * (lam : ℝ) := by nlinarith [NNReal.coe_nonneg lam]
  have hlam_rho : ((lam : ℝ) : EReal) < rhoStepThreshold ρ := by
    rw [rhoStepThreshold_of_nonneg (by linarith)]; exact EReal.coe_lt_top _
  have hwStar_fix := (bounded_and_cluster_mem_fixedPoints_of_pdmcOp h hlam_pos
    (lt_min hlam_rho (EReal.coe_lt_coe_iff.2 hlam_lt)) hw).2 wStar hwStar
  have hres := tendsto_of_pdmcOp_of_comp_lip h hlam_pos (by linarith)
    (div_nonneg (by positivity) hρlam.le)
    ((div_le_one hρlam).2 (by nlinarith [lam.coe_nonneg]))
    (pdmcOp_comp_lip_case_a h hlam_pos hρ hf_nonexp hh_nonexp) hw hwStar hwStar_fix hsingle
  exact ⟨hres.1, fun hρ1 ↦ hres.2.2 ((div_lt_one hρlam).2
    (by nlinarith [NNReal.coe_pos.2 hlam_pos]))⟩

/-- **Global full-sequence and linear convergence of PDMC (case (b))**: when `h ≡ 0`,
`Id - lam • gradfᵢ i` is `1`-Lipschitz, `0 ≤ ρ`, `0 < lam < L⁻¹`, and `pdmcOp ... lam wStar` is a
singleton at cluster point `wStar`, the full sequence converges to `wStar`, with a local
$Q$-linear rate when `0 < ρ`. -/
theorem tendsto_of_pdmcOp_of_h_eq_zero (h : IsMinConvexAssump fᵢ gradfᵢ Lᵢ gⱼ ρ hₘ gradhₘ)
    {lam : ℝ≥0} (hlam_pos : 0 < lam) (hlam_lt : (lam : ℝ) < (pdmcLipMax Lᵢ)⁻¹)
    (hf_nonexp : ∀ i, LipschitzWith 1 (fun x ↦ x - (lam : ℝ) • gradfᵢ i x))
    (hh0 : ∀ w, (⨆ m, hₘ m w) = 0) (hρ : 0 ≤ ρ)
    {w : ℕ → E} (hw : SetValuedMap.IsFixedPtSeq (pdmcOp fᵢ gradfᵢ gⱼ hₘ gradhₘ lam) w)
    {wStar : E} (hwStar : MapClusterPt wStar atTop w)
    (hsingle : (pdmcOp fᵢ gradfᵢ gⱼ hₘ gradhₘ lam wStar).Subsingleton) :
    Tendsto w atTop (𝓝 wStar) ∧
      (0 < ρ → ∃ N, ∃ κ ∈ Set.Ico (0 : ℝ) 1, ∀ k ≥ N, ‖w (k + 1) - wStar‖ ≤ κ * ‖w k - wStar‖) := by
  have hρlam : 0 < 1 + ρ * (lam : ℝ) := by nlinarith [mul_nonneg hρ lam.coe_nonneg]
  have hlam_rho : ((lam : ℝ) : EReal) < rhoStepThreshold ρ := by
    rw [rhoStepThreshold_of_nonneg hρ]; exact EReal.coe_lt_top _
  have hwStar_fix := (bounded_and_cluster_mem_fixedPoints_of_pdmcOp h hlam_pos
    (lt_min hlam_rho (EReal.coe_lt_coe_iff.2 hlam_lt)) hw).2 wStar hwStar
  have hres := tendsto_of_pdmcOp_of_comp_lip h hlam_pos hρ (inv_nonneg.2 hρlam.le)
    (inv_le_one_of_one_le₀ (by linarith [mul_nonneg hρ lam.coe_nonneg]))
    (pdmcOp_comp_lip_of_h_eq_zero h hlam_pos hρ hf_nonexp hh0) hw hwStar hwStar_fix hsingle
  exact ⟨hres.1, fun hρ_pos ↦
    hres.2.2 (inv_lt_one_of_one_lt₀ (by nlinarith [NNReal.coe_pos.2 hlam_pos]))⟩

/-- **Global full-sequence and linear convergence of PDMC**:
combined disjunction of cases (a) and (b) under `IsMinConvexAssump`, `0 < lam < L⁻¹`, nonexpansive
gradient steps `Id - lam • gradfᵢ i`, and single-valuedness of `pdmcOp ... lam` at cluster point
`wStar`. -/
theorem tendsto_of_pdmcOp (h : IsMinConvexAssump fᵢ gradfᵢ Lᵢ gⱼ ρ hₘ gradhₘ)
    {lam : ℝ≥0} (hlam_pos : 0 < lam) (hlam_lt : (lam : ℝ) < (pdmcLipMax Lᵢ)⁻¹)
    (hf_nonexp : ∀ i, LipschitzWith 1 (fun x ↦ x - (lam : ℝ) • gradfᵢ i x))
    {w : ℕ → E} (hw : SetValuedMap.IsFixedPtSeq (pdmcOp fᵢ gradfᵢ gⱼ hₘ gradhₘ lam) w)
    {wStar : E} (hwStar : MapClusterPt wStar atTop w)
    (hsingle : (pdmcOp fᵢ gradfᵢ gⱼ hₘ gradhₘ lam wStar).Subsingleton)
    (hcase : ((∀ m, LipschitzWith 1 (gradhₘ m)) ∧ 1 ≤ ρ) ∨
      ((∀ x, (⨆ m, hₘ m x) = 0) ∧ 0 ≤ ρ)) :
    Tendsto w atTop (𝓝 wStar) ∧
      ((((∀ m, LipschitzWith 1 (gradhₘ m)) ∧ 1 < ρ) ∨ ((∀ x, (⨆ m, hₘ m x) = 0) ∧ 0 < ρ)) →
        ∃ N, ∃ κ ∈ Set.Ico (0 : ℝ) 1, ∀ k ≥ N, ‖w (k + 1) - wStar‖ ≤ κ * ‖w k - wStar‖) := by
  rcases hcase with ⟨hh_nonexp, hρ⟩ | ⟨hh0, hρ⟩
  · have ha := tendsto_of_pdmcOp_of_nonexpansive_grad_h h hlam_pos hlam_lt hf_nonexp hh_nonexp hρ
      hw hwStar hsingle
    exact ⟨ha.1, fun hs ↦ hs.elim (fun h1 ↦ ha.2 h1.2) fun h2 ↦
      (tendsto_of_pdmcOp_of_h_eq_zero h hlam_pos hlam_lt hf_nonexp h2.1 h2.2.le hw hwStar
        hsingle).2 h2.2⟩
  · have hb := tendsto_of_pdmcOp_of_h_eq_zero h hlam_pos hlam_lt hf_nonexp hh0 hρ hw hwStar hsingle
    exact ⟨hb.1, fun hs ↦ hs.elim (fun h1 ↦
      (tendsto_of_pdmcOp_of_nonexpansive_grad_h h hlam_pos hlam_lt hf_nonexp h1.1 h1.2.le hw hwStar
        hsingle).2 h1.2) fun h2 ↦ hb.2 h2.2⟩

/-- **Full-sequence convergence up to $\lambda = L^{-1}$ when $g$ is convex**: combining Corollary
 with Theorem  extends full-sequence and
$Q$-linear convergence to `0 < lam ≤ L⁻¹` whenever $g = \inf_j g_j$ has convex epigraph. -/
theorem tendsto_of_pdmcOp_of_convex_g_le (h : IsMinConvexAssump fᵢ gradfᵢ Lᵢ gⱼ ρ hₘ gradhₘ)
    (hconv : Convex ℝ {p : E × ℝ | (⨅ j, gⱼ j p.1) ≤ (p.2 : EReal)})
    {lam : ℝ≥0} (hlam_pos : 0 < lam) (hlam_le : (lam : ℝ) ≤ (pdmcLipMax Lᵢ)⁻¹)
    (hf_nonexp : ∀ i, LipschitzWith 1 (fun x ↦ x - (lam : ℝ) • gradfᵢ i x))
    {w : ℕ → E} (hw : SetValuedMap.IsFixedPtSeq (pdmcOp fᵢ gradfᵢ gⱼ hₘ gradhₘ lam) w)
    {wStar : E} (hwStar : MapClusterPt wStar atTop w)
    (hsingle : (pdmcOp fᵢ gradfᵢ gⱼ hₘ gradhₘ lam wStar).Subsingleton)
    (hcase : ((∀ m, LipschitzWith 1 (gradhₘ m)) ∧ 1 ≤ ρ) ∨
      ((∀ x, (⨆ m, hₘ m x) = 0) ∧ 0 ≤ ρ)) :
    Tendsto w atTop (𝓝 wStar) ∧
      ((((∀ m, LipschitzWith 1 (gradhₘ m)) ∧ 1 < ρ) ∨ ((∀ x, (⨆ m, hₘ m x) = 0) ∧ 0 < ρ)) →
        ∃ N, ∃ κ ∈ Set.Ico (0 : ℝ) 1, ∀ k ≥ N, ‖w (k + 1) - wStar‖ ≤ κ * ‖w k - wStar‖) := by
  have hwStar_fix := (bounded_and_cluster_mem_fixedPoints_of_pdmcOp_of_convex
    h.toBaseAssump h.isMinRhoConvex.isProper h.isMinRhoConvex.lowerSemicontinuous
    hconv hlam_pos hlam_le hw).2 wStar hwStar
  rcases hcase with ⟨hh_nonexp, hρ⟩ | ⟨hh0, hρ⟩
  · have hρlam : 0 < 1 + ρ * (lam : ℝ) := by nlinarith [NNReal.coe_nonneg lam]
    have hres := tendsto_of_pdmcOp_of_comp_lip h hlam_pos (by linarith)
      (div_nonneg (by positivity) hρlam.le)
      ((div_le_one hρlam).2 (by nlinarith [lam.coe_nonneg]))
      (pdmcOp_comp_lip_case_a h hlam_pos hρ hf_nonexp hh_nonexp) hw hwStar hwStar_fix hsingle
    refine ⟨hres.1, fun hs ↦ hs.elim (fun h1 ↦ hres.2.2 ((div_lt_one hρlam).2
      (by nlinarith [NNReal.coe_pos.2 hlam_pos, h1.2]))) fun h2 ↦ ?_⟩
    have hρlam' : 0 < 1 + ρ * (lam : ℝ) := by nlinarith [NNReal.coe_nonneg lam]
    exact (tendsto_of_pdmcOp_of_comp_lip h hlam_pos h2.2.le (inv_nonneg.2 hρlam'.le)
      (inv_le_one_of_one_le₀ (by linarith [mul_nonneg h2.2.le lam.coe_nonneg]))
      (pdmcOp_comp_lip_of_h_eq_zero h hlam_pos h2.2.le hf_nonexp h2.1) hw hwStar hwStar_fix
      hsingle).2.2 (inv_lt_one_of_one_lt₀ (by nlinarith [NNReal.coe_pos.2 hlam_pos, h2.2]))
  · have hρlam : 0 < 1 + ρ * (lam : ℝ) := by nlinarith [mul_nonneg hρ lam.coe_nonneg]
    have hres := tendsto_of_pdmcOp_of_comp_lip h hlam_pos hρ (inv_nonneg.2 hρlam.le)
      (inv_le_one_of_one_le₀ (by linarith [mul_nonneg hρ lam.coe_nonneg]))
      (pdmcOp_comp_lip_of_h_eq_zero h hlam_pos hρ hf_nonexp hh0) hw hwStar hwStar_fix hsingle
    refine ⟨hres.1, fun hs ↦ hs.elim (fun h1 ↦ ?_) (fun h2 ↦ hres.2.2
      (inv_lt_one_of_one_lt₀ (by nlinarith [NNReal.coe_pos.2 hlam_pos, h2.2])))⟩
    have hρlam' : 0 < 1 + ρ * (lam : ℝ) := by nlinarith [NNReal.coe_nonneg lam, h1.2]
    exact (tendsto_of_pdmcOp_of_comp_lip h hlam_pos (by linarith [h1.2])
      (div_nonneg (by positivity) hρlam'.le)
      ((div_le_one hρlam').2 (by nlinarith [lam.coe_nonneg, h1.2]))
      (pdmcOp_comp_lip_case_a h hlam_pos h1.2.le hf_nonexp h1.1) hw hwStar hwStar_fix
      hsingle).2.2 ((div_lt_one hρlam').2 (by nlinarith [NNReal.coe_pos.2 hlam_pos, h1.2]))

omit [FiniteDimensional ℝ E] [Nonempty ιI] [Finite ιI] [Nonempty ιJ] [Finite ιJ]
  [Nonempty ιM] [Finite ιM] in
/-- **Baillon–Haddad gradient-step nonexpansiveness**: if
`f : E → ℝ` is convex with `L`-Lipschitz gradient `gradf` (`0 ≤ L`) and `0 ≤ α` satisfies
`α * L ≤ 2` (in particular `α ≤ L⁻¹` when `0 < L`), then `x ↦ x - α • gradf x` is `1`-Lipschitz. -/
theorem lipschitzWith_one_gradStep_of_convexOn {L α : ℝ} {f : E → ℝ} {gradf : E → E}
    (hf : ConvexOn ℝ Set.univ f) (hgrad : TauCeti.HasLipschitzGrad L f gradf)
    (hα0 : 0 ≤ α) (hαL : α * L ≤ 2) :
    LipschitzWith 1 (fun x ↦ x - α • gradf x) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  rcases hgrad.nonneg.eq_or_lt with hL0 | hLpos
  · have hlip := hgrad.lipschitz x y
    rw [← hL0, zero_mul, norm_le_zero_iff, sub_eq_zero] at hlip
    rw [show (x - α • gradf x) - (y - α • gradf y) = x - y by rw [hlip]; abel]
  · have hbh := TauCeti.baillon_haddad_of_convexOn_of_quad_upper_bound hLpos hf hgrad.hasFDerivAt
      hgrad.apply_le_add_inner_add_div_norm_sq x y
    have hexp : ‖(x - α • gradf x) - (y - α • gradf y)‖ ^ 2 =
        ‖x - y‖ ^ 2 - 2 * α * ⟪gradf x - gradf y, x - y⟫ + α ^ 2 * ‖gradf x - gradf y‖ ^ 2 := by
      rw [show (x - α • gradf x) - (y - α • gradf y) = (x - y) - α • (gradf x - gradf y) by
          rw [smul_sub]; abel,
        norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hα0, real_inner_smul_right,
        real_inner_comm (x - y), mul_pow]
      ring
    have hin : 0 ≤ ⟪gradf x - gradf y, x - y⟫ :=
      nonneg_of_mul_nonneg_right ((sq_nonneg _).trans hbh) hLpos
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbh hα0) hα0
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hαL hin) hα0
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by simpa [sq] using show
      ‖(x - α • gradf x) - (y - α • gradf y)‖ ^ 2 ≤ ‖x - y‖ ^ 2 by linarith)

omit [FiniteDimensional ℝ E] [Nonempty ιI] [Finite ιI] [Nonempty ιJ] [Finite ιJ]
  [Nonempty ιM] [Finite ιM] in
/-- Bridge constructing `IsMinConvexAssump` for the union-convex-set constrained problem
(`gⱼ j = charIndicator (R j)`, `ρ = 0`, `hₘ = 0`). -/
theorem isMinConvexAssump_charIndicator {fᵢ : ιI → E → ℝ} {gradfᵢ : ιI → E → E} {Lᵢ : ιI → ℝ}
    {R : ιJ → Set E} (hf : ∀ i, 0 < Lᵢ i ∧ TauCeti.HasLipschitzGrad (Lᵢ i) (fᵢ i) (gradfᵢ i))
    (hR : ∀ j, (R j).Nonempty ∧ IsClosed (R j) ∧ Convex ℝ (R j))
    (hcoerc : ∀ i j, Tendsto (fun w ↦ (fᵢ i w : EReal) + VariationalAnalysis.charIndicator (R j) w)
      (cocompact E) (𝓝 ⊤)) :
    IsMinConvexAssump fᵢ gradfᵢ Lᵢ (fun j ↦ VariationalAnalysis.charIndicator (R j)) 0
      (0 : Fin 1 → E → ℝ) (0 : Fin 1 → E → E) := by
  refine isMinConvexAssump_iff.mpr
    ⟨hf, fun j ↦ ?_, fun _ ↦ ?_, fun i j _ ↦ by simpa using hcoerc i j⟩
  · rw [VariationalAnalysis.setOf_charIndicator_ne_top (R j)]
    exact ⟨(hR j).2.1, isRhoConvex_charIndicator (hR j).1 (hR j).2.2,
      continuousOn_const.congr fun w hw ↦ by
        dsimp only; rw [VariationalAnalysis.charIndicator_of_mem hw, EReal.toReal_zero]⟩
  · refine ⟨convexOn_const 0 convex_univ, fun w ↦ ?_, continuous_const⟩
    change HasFDerivAt (fun _ : E ↦ (0 : ℝ)) (innerSL ℝ 0) w
    simpa using hasFDerivAt_const (0 : ℝ) w

omit [FiniteDimensional ℝ E] [Nonempty ιI] [Finite ιI] [Nonempty ιJ]
  [Nonempty ιM] [Finite ιM] in
/-- **Active constraint-set identification for `(PS)`** ( (c)): if each
`R j` is closed, `w` is an `IsFixedPtSeq (psOp fᵢ gradfᵢ R lam) w` (`0 < lam`),
`(⋃ j, R j).Nonempty`, and `w k → wStar`, then eventually
`w k ∈ ⋃ (j : ιJ) (_ : wStar ∈ R j), R j`. -/
theorem eventually_mem_biUnion_of_psOp {fᵢ : ιI → E → ℝ} {gradfᵢ : ιI → E → E} {R : ιJ → Set E}
    (hR_closed : ∀ j, IsClosed (R j)) (hne : (⋃ j, R j).Nonempty)
    {lam : ℝ≥0} (hlam_pos : 0 < lam) {w : ℕ → E}
    (hw : SetValuedMap.IsFixedPtSeq (psOp fᵢ gradfᵢ R lam) w) {wStar : E}
    (hw_lim : Tendsto w atTop (𝓝 wStar)) :
    ∃ N, ∀ k ≥ N, w k ∈ ⋃ (j : ιJ) (_ : wStar ∈ R j), R j := by
  have hw_step := isFixedPtSeq_iff.mp hw
  obtain ⟨U, hU_nhds, hU_sub⟩ := SetValuedMap.exists_nhds_activeIndices_subset hR_closed wStar
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hw_lim.eventually hU_nhds)
  refine ⟨max N₀ 1, fun k hk ↦ ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hstep := hw_step m; rw [psOp_eq_metricProjSet hne hlam_pos] at hstep
  obtain ⟨y, _, hy⟩ := Set.mem_iUnion₂.1 hstep
  obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (Metric.metricProjSet_subset _ _ hy)
  exact Set.mem_iUnion₂.mpr ⟨j, mem_activeIndices_iff.mp
    (hU_sub (w (m + 1)) (hN₀ (m + 1) (le_trans (le_max_left _ _) hk))
      (mem_activeIndices_iff.mpr hj)), hj⟩

/-- Combined convergence and active constraint-set identification for `(PS)` under
`IsMinConvexAssump` with `gⱼ j = charIndicator (R j)`. -/
theorem tendsto_and_eventually_mem_biUnion_of_psOp
    {fᵢ : ιI → E → ℝ} {gradfᵢ : ιI → E → E} {Lᵢ : ιI → ℝ} {R : ιJ → Set E}
    (h : IsMinConvexAssump fᵢ gradfᵢ Lᵢ (fun j ↦ VariationalAnalysis.charIndicator (R j)) 0
      (0 : Fin 1 → E → ℝ) (0 : Fin 1 → E → E))
    {lam : ℝ≥0} (hlam_pos : 0 < lam) (hlam_lt : (lam : ℝ) < (pdmcLipMax Lᵢ)⁻¹)
    (hf_nonexp : ∀ i, LipschitzWith 1 (fun x ↦ x - (lam : ℝ) • gradfᵢ i x))
    {w : ℕ → E} (hw : SetValuedMap.IsFixedPtSeq (psOp fᵢ gradfᵢ R lam) w)
    {wStar : E} (hwStar : MapClusterPt wStar atTop w)
    (hsingle : (psOp fᵢ gradfᵢ R lam wStar).Subsingleton) :
    Tendsto w atTop (𝓝 wStar) ∧ ∃ N, ∀ k ≥ N, w k ∈ ⋃ (j : ιJ) (_ : wStar ∈ R j), R j := by
  have hR_closed : ∀ j, IsClosed (R j) := fun j ↦ by
    simpa only [VariationalAnalysis.setOf_charIndicator_ne_top] using h.isClosed_dom j
  have hR_ne : (⋃ j, R j).Nonempty := by
    obtain ⟨x₀, hx₀⟩ := (h.isRhoConvex (Classical.arbitrary ιJ)).exists_ne_top
    rw [ne_eq, VariationalAnalysis.charIndicator_eq_top_iff, not_not] at hx₀
    exact ⟨x₀, Set.mem_iUnion.2 ⟨Classical.arbitrary ιJ, hx₀⟩⟩
  have hps_eq : psOp fᵢ gradfᵢ R lam = pdmcOp fᵢ gradfᵢ
      (fun j ↦ VariationalAnalysis.charIndicator (R j)) (0 : Fin 1 → E → ℝ) (0 : Fin 1 → E → E)
      lam := funext fun x ↦ (psOp_def fᵢ gradfᵢ R lam x).trans (fbOp_def fᵢ gradfᵢ _ lam x)
  rw [hps_eq] at hw hsingle
  have hconv := (tendsto_of_pdmcOp_of_h_eq_zero h hlam_pos hlam_lt hf_nonexp
    (fun _ ↦ by simp) le_rfl hw hwStar hsingle).1
  rw [← hps_eq] at hw
  exact ⟨hconv, eventually_mem_biUnion_of_psOp hR_closed hR_ne hlam_pos hw hconv⟩

/-- **Local $Q$-linear convergence of `(PS)`**: under `IsMinConvexAssump`
with `gⱼ j = charIndicator (R j)`, `0 < lam < L⁻¹`, `1`-Lipschitz gradient steps
`Id - lam • gradfᵢ i`, single-valuedness at cluster point `wStar`, and `κᵢⱼ`-contractive
`Id - lam • gradfᵢ i` on each `R j` (`κᵢⱼ ∈ [0, 1)`), the sequence converges locally $Q$-linearly
to `wStar`. -/
theorem tendsto_qLinear_of_psOp
    {fᵢ : ιI → E → ℝ} {gradfᵢ : ιI → E → E} {Lᵢ : ιI → ℝ} {R : ιJ → Set E}
    (h : IsMinConvexAssump fᵢ gradfᵢ Lᵢ (fun j ↦ VariationalAnalysis.charIndicator (R j)) 0
      (0 : Fin 1 → E → ℝ) (0 : Fin 1 → E → E))
    {lam : ℝ≥0} (hlam_pos : 0 < lam) (hlam_lt : (lam : ℝ) < (pdmcLipMax Lᵢ)⁻¹)
    (hf_nonexp : ∀ i, LipschitzWith 1 (fun x ↦ x - (lam : ℝ) • gradfᵢ i x))
    (hκ_on : ∀ i j, ∃ κᵢⱼ ∈ Set.Ico (0 : ℝ) 1,
      LipschitzOnWith (Real.toNNReal κᵢⱼ) (fun x ↦ x - (lam : ℝ) • gradfᵢ i x) (R j))
    {w : ℕ → E} (hw : SetValuedMap.IsFixedPtSeq (psOp fᵢ gradfᵢ R lam) w)
    {wStar : E} (hwStar : MapClusterPt wStar atTop w)
    (hsingle : (psOp fᵢ gradfᵢ R lam wStar).Subsingleton) :
    Tendsto w atTop (𝓝 wStar) ∧
      ∃ N, ∃ κ ∈ Set.Ico (0 : ℝ) 1, ∀ k ≥ N, ‖w (k + 1) - wStar‖ ≤ κ * ‖w k - wStar‖ := by
  classical
  have hw_step := isFixedPtSeq_iff.mp hw
  have hps_eq : psOp fᵢ gradfᵢ R lam = pdmcOp fᵢ gradfᵢ
      (fun j ↦ VariationalAnalysis.charIndicator (R j)) (0 : Fin 1 → E → ℝ) (0 : Fin 1 → E → E)
      lam := funext fun x ↦ (psOp_def fᵢ gradfᵢ R lam x).trans (fbOp_def fᵢ gradfᵢ _ lam x)
  have hR_closed : ∀ j, IsClosed (R j) := fun j ↦ by
    simpa only [VariationalAnalysis.setOf_charIndicator_ne_top] using h.isClosed_dom j
  have hR_conv : ∀ j, Convex ℝ (R j) := fun j ↦
    VariationalAnalysis.convex_epigraph_charIndicator_iff.1
      ((isRhoConvex_zero_iff_convex_epigraph.1 (h.isRhoConvex j)).2)
  have hR_ne_j : ∀ j, (R j).Nonempty := fun j ↦ by
    obtain ⟨x₀, hx₀⟩ := (h.isRhoConvex j).exists_ne_top
    rw [ne_eq, VariationalAnalysis.charIndicator_eq_top_iff, not_not] at hx₀; exact ⟨x₀, hx₀⟩
  have hR_ne : (⋃ j, R j).Nonempty :=
    let ⟨x₀, hx₀⟩ := hR_ne_j (Classical.arbitrary ιJ)
    ⟨x₀, Set.mem_iUnion.2 ⟨Classical.arbitrary ιJ, hx₀⟩⟩
  have hcomp_lip : ∀ k : {k : ιI × ιJ × Fin 1 //
      (pdmcDom fᵢ gradfᵢ (fun j ↦ VariationalAnalysis.charIndicator (R j)) 0 0 lam k).Nonempty},
      LipschitzWith (Real.toNNReal 1) (fun x ↦ TauCeti.proximalMap
        (VariationalAnalysis.charIndicator (R k.1.2.1)) lam
        (x - (lam : ℝ) • gradfᵢ k.1.1 x + (lam : ℝ) • (0 : Fin 1 → E → E) k.1.2.2 x)) :=
    fun k ↦ by
      simpa using pdmcOp_comp_lip_of_h_eq_zero h hlam_pos le_rfl hf_nonexp (fun _ ↦ by simp) k
  have hlam_rho : ((lam : ℝ) : EReal) < rhoStepThreshold 0 := by
    rw [rhoStepThreshold_of_nonneg le_rfl]; exact EReal.coe_lt_top _
  have hw_pdmc : SetValuedMap.IsFixedPtSeq
      (pdmcOp fᵢ gradfᵢ (fun j ↦ VariationalAnalysis.charIndicator (R j)) 0 0 lam) w :=
    hps_eq ▸ hw
  have hwStar_fix := (bounded_and_cluster_mem_fixedPoints_of_pdmcOp h hlam_pos
    (lt_min hlam_rho (EReal.coe_lt_coe_iff.2 hlam_lt)) hw_pdmc).2 wStar hwStar
  obtain ⟨htend, ⟨N₁, hact⟩, _⟩ := tendsto_of_pdmcOp_of_comp_lip h hlam_pos le_rfl
    (κ₀ := 1) zero_le_one le_rfl hcomp_lip hw_pdmc hwStar hwStar_fix (hps_eq ▸ hsingle)
  obtain ⟨N₂, hmem⟩ := eventually_mem_biUnion_of_psOp hR_closed hR_ne hlam_pos hw htend
  have hdecomp := pdmcOp_isUnionUscDecomp h hlam_pos hlam_rho
  have hTwStar : psOp fᵢ gradfᵢ R lam wStar = {wStar} := hsingle.eq_singleton_of_mem
    (hps_eq.symm ▸ mem_fixedPoints_iff.mp hwStar_fix)
  choose κᵢⱼ hκᵢⱼ_mem hκᵢⱼ_lip using hκ_on
  cases nonempty_fintype ιI; cases nonempty_fintype ιJ
  let κ : ℝ := Finset.univ.sup' Finset.univ_nonempty fun p : ιI × ιJ ↦ κᵢⱼ p.1 p.2
  have hκ_mem : κ ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨(hκᵢⱼ_mem (Classical.arbitrary ιI) (Classical.arbitrary ιJ)).1.trans
        (Finset.le_sup' (fun p : ιI × ιJ ↦ κᵢⱼ p.1 p.2)
          (Finset.mem_univ (Classical.arbitrary ιI, Classical.arbitrary ιJ))),
      (Finset.sup'_lt_iff Finset.univ_nonempty).2 fun p _ ↦ (hκᵢⱼ_mem p.1 p.2).2⟩
  refine ⟨htend, max N₁ N₂, κ, hκ_mem, fun k hk ↦ ?_⟩
  have hk1 := hw_step k; rw [psOp_def, fbOp_def, hdecomp.apply_eq (w k)] at hk1
  obtain ⟨p, hp_act, hp_mem⟩ := Set.mem_iUnion₂.1 hk1
  have hp_eq_wStar : TauCeti.proximalMap (VariationalAnalysis.charIndicator (R p.1.2.1)) lam
      (wStar - (lam : ℝ) • gradfᵢ p.1.1 wStar) = wStar := by
    have hmem_star : TauCeti.proximalMap (VariationalAnalysis.charIndicator (R p.1.2.1)) lam
        (wStar - (lam : ℝ) • gradfᵢ p.1.1 wStar) ∈ psOp fᵢ gradfᵢ R lam wStar := by
      rw [psOp_def, fbOp_def, hdecomp.apply_eq wStar]
      exact Set.mem_biUnion (hact k (le_trans (le_max_left _ _) hk) hp_act) (by simp [pdmcComp_def])
    rwa [hTwStar, Set.mem_singleton_iff] at hmem_star
  have hp_eq_wk : w (k + 1) =
      TauCeti.proximalMap (VariationalAnalysis.charIndicator (R p.1.2.1)) lam
        (w k - (lam : ℝ) • gradfᵢ p.1.1 (w k)) := by simpa [pdmcComp_def] using hp_mem
  have hprox_lip := TauCeti.lipschitzWith_proximalMap
    (isRhoConvex_charIndicator (hR_ne_j p.1.2.1) (hR_conv p.1.2.1)).isProper
    (VariationalAnalysis.convex_epigraph_charIndicator_iff.2 (hR_conv p.1.2.1))
    (VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.2 (hR_closed p.1.2.1)) hlam_pos
  have hstep1 : ‖w (k + 1) - wStar‖ ≤
      ‖(w k - (lam : ℝ) • gradfᵢ p.1.1 (w k)) - (wStar - (lam : ℝ) • gradfᵢ p.1.1 wStar)‖ := by
    conv_lhs => rw [hp_eq_wk, ← hp_eq_wStar]
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using hprox_lip.dist_le_mul _ _
  obtain ⟨jStar, hjStar_wStar, hjStar_wk⟩ :=
    Set.mem_iUnion₂.1 (hmem k (le_trans (le_max_right _ _) hk))
  have hstep2 :
      ‖(w k - (lam : ℝ) • gradfᵢ p.1.1 (w k)) - (wStar - (lam : ℝ) • gradfᵢ p.1.1 wStar)‖ ≤
      κᵢⱼ p.1.1 jStar * ‖w k - wStar‖ := by
    simpa only [dist_eq_norm, Real.coe_toNNReal _ (hκᵢⱼ_mem p.1.1 jStar).1] using
      (hκᵢⱼ_lip p.1.1 jStar).dist_le_mul (w k) hjStar_wk wStar hjStar_wStar
  exact hstep1.trans (hstep2.trans (mul_le_mul_of_nonneg_right
    (Finset.le_sup' (fun q : ιI × ιJ ↦ κᵢⱼ q.1 q.2) (Finset.mem_univ (p.1.1, jStar)))
    (norm_nonneg _)))

end FullSequenceAndLinearRate

section Witnesses

private lemma witnessQuad_hasLipGrad :
    let fᵢ : Fin 2 → ℝ → ℝ := fun i x ↦ if i.1 = 0 then (1 / 2) * (x - 1) ^ 2 else
      (1 / 2) * (x + 1) ^ 2
    let gradfᵢ : Fin 2 → ℝ → ℝ := fun i x ↦ if i.1 = 0 then x - 1 else x + 1
    ∀ i, TauCeti.HasLipschitzGrad 1 (fᵢ i) (gradfᵢ i) := fun i ↦ by
  refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
  · fin_cases i <;> simp only [↓reduceIte, one_ne_zero]
    · have hd := (((hasDerivAt_id x).sub_const 1).mul ((hasDerivAt_id x).sub_const 1)).const_mul
        (1 / 2 : ℝ)
      have hd' : HasDerivAt (fun z : ℝ ↦ (1 / 2) * (z - 1) ^ 2) (x - 1) x := by
        convert hd using 1 <;> [ext z; skip] <;> [dsimp; simp] <;> ring
      exact hd'.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
        simp [innerSL_apply_apply]; ring)
    · have hd := (((hasDerivAt_id x).add_const 1).mul ((hasDerivAt_id x).add_const 1)).const_mul
        (1 / 2 : ℝ)
      have hd' : HasDerivAt (fun z : ℝ ↦ (1 / 2) * (z + 1) ^ 2) (x + 1) x := by
        convert hd using 1 <;> [ext z; skip] <;> [dsimp; simp] <;> ring
      exact hd'.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
        simp [innerSL_apply_apply]; ring)
  · fin_cases i <;> simp

private lemma witnessQuad_half_step_lip :
    let gradfᵢ : Fin 2 → ℝ → ℝ := fun i x ↦ if i.1 = 0 then x - 1 else x + 1
    ∀ i, LipschitzWith (1 / 2 : ℝ≥0)
      (fun x : ℝ ↦ x - ((1 / 2 : ℝ≥0) : ℝ) • gradfᵢ i x) := fun i ↦
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    fin_cases i
    · simp only [Real.dist_eq, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, smul_eq_mul,
        ↓reduceIte]
      exact le_of_eq (by
        rw [show x - 1 / 2 * (x - 1) - (y - 1 / 2 * (y - 1)) = 1 / 2 * (x - y) by ring,
          abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)])
    · simp only [Real.dist_eq, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, smul_eq_mul,
        one_ne_zero, ↓reduceIte]
      exact le_of_eq (by
        rw [show x - 1 / 2 * (x + 1) - (y - 1 / 2 * (y + 1)) = 1 / 2 * (x - y) by ring,
          abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)])

/-- Joint non-vacuity witness on `ℝ`: a nonconvex, nonsmooth 2-piece problem satisfying
`IsMinConvexAssump` with $\rho = 2 > 1$, convex nonsmooth $h(x) = |x| / 2$, and nonexpansive
gradient steps for $\lambda = 1 / 2 < 1 = L^{-1}$. -/
theorem pdmcWitness_isMinConvexAssump :
    let fᵢ : Fin 2 → ℝ → ℝ := fun i x ↦ if i.1 = 0 then (1 / 2) * (x - 1) ^ 2 else
      (1 / 2) * (x + 1) ^ 2
    let gradfᵢ : Fin 2 → ℝ → ℝ := fun i x ↦ if i.1 = 0 then x - 1 else x + 1
    let Lᵢ : Fin 2 → ℝ := fun _ ↦ 1
    let gⱼ : Fin 2 → ℝ → EReal := fun j x ↦ if j.1 = 0 then ((x ^ 2 : ℝ) : EReal) else
      (((x - 1) ^ 2 : ℝ) : EReal)
    let hₘ : Fin 2 → ℝ → ℝ := fun m x ↦ if m.1 = 0 then x / 2 else -x / 2
    let gradhₘ : Fin 2 → ℝ → ℝ := fun m _ ↦ if m.1 = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)
    IsMinConvexAssump fᵢ gradfᵢ Lᵢ gⱼ 2 hₘ gradhₘ ∧
      (∀ i, LipschitzWith 1 (fun x ↦ x - ((1 / 2 : ℝ≥0) : ℝ) • gradfᵢ i x)) ∧
      (∀ m, LipschitzWith 1 (gradhₘ m)) ∧
      ((1 / 2 : ℝ≥0) : ℝ) < (pdmcLipMax Lᵢ)⁻¹ := by
  dsimp only
  refine ⟨isMinConvexAssump_iff.mpr ⟨fun i ↦ ⟨zero_lt_one, witnessQuad_hasLipGrad i⟩,
    fun j ↦ ⟨?_, isRhoConvex_iff.mpr ⟨TauCeti.isProper_iff.2 ⟨fun x ↦ ?_, 0, ?_⟩, ?_⟩, ?_⟩,
    fun m ↦ ⟨?_, fun w ↦ ?_, continuous_const⟩, fun i j m ↦ ?_⟩,
    fun i ↦ (witnessQuad_half_step_lip i).weaken (by norm_num),
    fun m ↦ (LipschitzWith.const _).weaken (by norm_num), by norm_num⟩
  · fin_cases j <;> simp only [↓reduceIte, one_ne_zero, ne_eq, EReal.coe_ne_top,
      not_false_eq_true, Set.ofPred_true, isClosed_univ]
  · fin_cases j <;> simp only [↓reduceIte, one_ne_zero, ne_eq, EReal.coe_ne_bot, not_false_eq_true]
  · fin_cases j <;> simp only [↓reduceIte, one_ne_zero, ne_eq, EReal.coe_ne_top, not_false_eq_true]
  · fin_cases j <;> refine fun p hp q hq a b ha hb hab ↦ ?_
    · simp only [↓reduceIte, Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add,
        Prod.smul_snd, smul_eq_mul, ← EReal.coe_sub, EReal.coe_le_coe_iff, Real.norm_eq_abs,
        sq_abs] at hp hq ⊢; nlinarith
    · simp only [one_ne_zero, ↓reduceIte, Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst,
        Prod.snd_add, Prod.smul_snd, smul_eq_mul, ← EReal.coe_sub, EReal.coe_le_coe_iff,
        Real.norm_eq_abs, sq_abs] at hp hq ⊢; nlinarith
  · fin_cases j
    · exact (continuous_pow 2).continuousOn.congr fun w _ ↦ by
        simp only [↓reduceIte, EReal.toReal_coe]
    · exact ((continuous_id.sub continuous_const).pow 2).continuousOn.congr fun w _ ↦ by
        simp only [one_ne_zero, ↓reduceIte, EReal.toReal_coe]; rfl
  · fin_cases m
    · exact ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by simp only [↓reduceIte, smul_eq_mul]; linarith⟩
    · exact ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by
        simp only [one_ne_zero, ↓reduceIte, smul_eq_mul]; linarith⟩
  · fin_cases m
    · exact ((hasDerivAt_id w).div_const 2).hasFDerivAt.congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by simp [innerSL_apply_apply])
    · exact ((hasDerivAt_id w).neg.div_const 2).hasFDerivAt.congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by simp [innerSL_apply_apply]; ring)
  · rw [EReal.tendsto_nhds_top_iff_real]; intro M
    have hc : Tendsto (fun x : ℝ ↦ (x ^ 2 / 4 : ℝ)) (cocompact ℝ) atTop := by
      convert ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
        (tendsto_norm_cocompact_atTop (E := ℝ))).atTop_div_const (by norm_num : (0 : ℝ) < 4) using 1
      ext x; simp [Real.norm_eq_abs, sq_abs]
    refine (hc.eventually (eventually_gt_atTop (M + 10))).mono fun x hx ↦ ?_
    have hlow : (x ^ 2 / 4 : ℝ) ≤ (if i.1 = 0 then (1 / 2) * (x - 1) ^ 2 else
        (1 / 2) * (x + 1) ^ 2) - (if m.1 = 0 then x / 2 else -x / 2) +
        (if j.1 = 0 then x ^ 2 else (x - 1) ^ 2) + 10 := by
      fin_cases i <;> fin_cases j <;> fin_cases m <;>
        simp only [↓reduceIte, one_ne_zero] <;>
        nlinarith [sq_nonneg (x - 2), sq_nonneg (x + 2), sq_nonneg x]
    have hval : (((if i.1 = 0 then (1 / 2) * (x - 1) ^ 2 else (1 / 2) * (x + 1) ^ 2) -
          (if m.1 = 0 then x / 2 else -x / 2) : ℝ) : EReal) +
          (if j.1 = 0 then ((x ^ 2 : ℝ) : EReal) else (((x - 1) ^ 2 : ℝ) : EReal)) =
        (((if i.1 = 0 then (1 / 2) * (x - 1) ^ 2 else (1 / 2) * (x + 1) ^ 2) -
          (if m.1 = 0 then x / 2 else -x / 2) +
          (if j.1 = 0 then x ^ 2 else (x - 1) ^ 2) : ℝ) : EReal) := by
      fin_cases j <;> simp only [↓reduceIte, one_ne_zero, ← EReal.coe_add]
    rw [hval, EReal.coe_lt_coe_iff]; linarith

/-- Joint non-vacuity witness on `ℝ` for `tendsto_qLinear_of_psOp`: a nonconvex union of two
closed intervals `R 0 = Set.Icc (-2) (-1)` and `R 1 = Set.Icc 1 2` with `(1/2)`-contractive
gradient steps on each piece. -/
theorem psWitness_prop_linear_ps :
    let fᵢ : Fin 2 → ℝ → ℝ := fun i x ↦ if i.1 = 0 then (1 / 2) * (x - 1) ^ 2 else
      (1 / 2) * (x + 1) ^ 2
    let gradfᵢ : Fin 2 → ℝ → ℝ := fun i x ↦ if i.1 = 0 then x - 1 else x + 1
    let Lᵢ : Fin 2 → ℝ := fun _ ↦ 1
    let R : Fin 2 → Set ℝ := fun j ↦ if j.1 = 0 then Set.Icc (-2) (-1) else Set.Icc 1 2
    IsMinConvexAssump fᵢ gradfᵢ Lᵢ (fun j ↦ VariationalAnalysis.charIndicator (R j)) 0
      (0 : Fin 1 → ℝ → ℝ) (0 : Fin 1 → ℝ → ℝ) ∧
      ((1 / 2 : ℝ≥0) : ℝ) < (pdmcLipMax Lᵢ)⁻¹ ∧
      (∀ i, LipschitzWith 1 (fun x ↦ x - ((1 / 2 : ℝ≥0) : ℝ) • gradfᵢ i x)) ∧
      (∀ i j, ∃ κᵢⱼ ∈ Set.Ico (0 : ℝ) 1,
        LipschitzOnWith (Real.toNNReal κᵢⱼ)
          (fun x ↦ x - ((1 / 2 : ℝ≥0) : ℝ) • gradfᵢ i x) (R j)) := by
  dsimp only
  refine ⟨isMinConvexAssump_charIndicator (fun i ↦ ⟨zero_lt_one, witnessQuad_hasLipGrad i⟩)
    (fun j ↦ ?_) (fun i j ↦ ?_), by norm_num,
    fun i ↦ (witnessQuad_half_step_lip i).weaken (by norm_num),
    fun i j ↦ ⟨1 / 2, by norm_num, ?_⟩⟩
  · fin_cases j
    · exact ⟨⟨-1, by simp⟩, by simp [isClosed_Icc], by simp [convex_Icc]⟩
    · exact ⟨⟨1, by simp⟩, by simp [isClosed_Icc], by simp [convex_Icc]⟩
  · rw [EReal.tendsto_nhds_top_iff_real]; intro M
    have hcocompact : (Set.Icc (-2 : ℝ) 2)ᶜ ∈ cocompact ℝ :=
      Filter.mem_cocompact.2 ⟨Set.Icc (-2) 2, isCompact_Icc, Subset.rfl⟩
    refine (Filter.eventually_mem_set.mpr hcocompact).mono fun x hx ↦ ?_
    have hnot : x ∉ if j.1 = 0 then Set.Icc (-2) (-1) else Set.Icc 1 2 := by
      fin_cases j
      · exact fun hmem ↦ hx ⟨hmem.1, hmem.2.trans (by norm_num)⟩
      · exact fun hmem ↦ hx ⟨(by norm_num : (-2 : ℝ) ≤ 1).trans hmem.1, hmem.2⟩
    rw [VariationalAnalysis.charIndicator_of_notMem hnot, EReal.coe_add_top]
    exact EReal.coe_lt_top M
  · convert (witnessQuad_half_step_lip i).lipschitzOnWith (s := if j.1 = 0 then Set.Icc (-2) (-1)
        else Set.Icc 1 2)
    ext; norm_num

end Witnesses

end Papers.arxiv_2202_10052

end
