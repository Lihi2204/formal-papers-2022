module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes O. Royset, "On Robustness in
   Nonconvex Optimization with Application to Defense Planning", arXiv:2208.09725,
   https://arxiv.org/abs/2208.09725. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_09725.ParametricSubdiff

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Envelope Subdifferential Calculus and Multiplier Representation

Compact $C^1$ envelope subdifferential inclusion (Danskin / Rockafellar–Wets Prop. 6.30),
blockwise active-index reduction, and exact subgradient multiplier representation for
`arXiv:2208.09725` (Section 4, ).

## Main declarations

- `Papers.arxiv_2208_09725.innerLimitingSubdiff_compact_sup_subset_convexHull`:
  compact $C^1$ Danskin limiting-subdifferential inclusion.
- `Papers.arxiv_2208_09725.exists_block_multipliers_of_mem_innerLimitingSubdiff_psiBlock`:
  blockwise active-index multiplier representation for $\partial \psi_k(\bar u^k, 0, \bar x)$.
- `Papers.arxiv_2208_09725.exists_multipliers_of_mem_innerLimitingSubdiff_minValueFun`:
  exact multiplier decomposition of $(g, \gamma) \in \partial p(\bar u, 0)$ in Theorem 2.1.

## Source correspondence

Anchored to `Royset_elastic_rev_arxiv.tex` (`arXiv:2208.09725`,
Section 4, ):

- Subdifferential formula for $\psi_{ik}$ and $\psi_k$ (`\eqref{eqn:psik}`–`\eqref{eqn:fk}`):
  `innerLimitingSubdiff_compact_sup_subset_convexHull`,
  `exists_block_multipliers_of_mem_innerLimitingSubdiff_psiBlock`.
- Existence of active-index multipliers $(y_i^k, w_i^k)$ for $(g, \gamma) \in \partial p(\bar u, 0)$
  (Theorem 2.1): `exists_multipliers_of_mem_innerLimitingSubdiff_minValueFun`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal BigOperators InnerProductSpace

namespace Papers.arxiv_2208_09725

private lemma withLp_prod_norm_sq' {A B : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] (q : WithLp 2 (A × B)) :
    ‖q‖ ^ 2 = ‖q.ofLp.1‖ ^ 2 + ‖q.ofLp.2‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    WithLp.prod_inner_apply]

/-! ### Compact $C^1$ Envelope Subdifferential Inclusion -/

section DanskinSubdiff

/-- Compact $C^1$ Danskin limiting-subdifferential inclusion: for
`Ψ(z) = sSup ((fun w ↦ F(z, w)) '' K)` over a nonempty compact set `K`, every limiting subgradient
of `Ψ` at `zBar` lies in the convex hull of
`{gradient (fun z ↦ F(z, w)) zBar | w ∈ K ∧ F(zBar, w) = Ψ(zBar)}`. -/
theorem innerLimitingSubdiff_compact_sup_subset_convexHull {H W : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup W]
    {K : Set W} (hK_ne : K.Nonempty) (hK_comp : IsCompact K)
    {F : H × W → ℝ} (hF_cont : Continuous F)
    (hF_diff : ∀ z : H, ∀ w ∈ K, DifferentiableAt ℝ (fun z' : H ↦ F (z', w)) z)
    (hF_grad_cont : Continuous (fun p : H × W ↦ gradient (fun z' : H ↦ F (z', p.2)) p.1))
    {zBar : H}
    (hΨ_lip : VariationalAnalysis.IsLocallyLipschitzAt
      (fun z : H ↦ sSup ((fun w : W ↦ F (z, w)) '' K)) zBar) :
    VariationalAnalysis.innerLimitingSubdiff
      (fun z : H ↦ (sSup ((fun w : W ↦ F (z, w)) '' K) : EReal)) zBar ⊆
      convexHull ℝ
        {v : H | ∃ w ∈ K,
          F (zBar, w) = sSup ((fun w' : W ↦ F (zBar, w')) '' K) ∧
          v = gradient (fun z' : H ↦ F (z', w)) zBar} := by
  classical
  let Ψ : H → ℝ := fun z ↦ sSup ((fun w : W ↦ F (z, w)) '' K)
  let A : Set W := {w ∈ K | F (zBar, w) = Ψ zBar}
  let S₀ : Set H := {v : H | ∃ w ∈ K, F (zBar, w) = Ψ zBar ∧
    v = gradient (fun z' : H ↦ F (z', w)) zBar}
  have hΨ_cont : Continuous Ψ := by
    refine continuous_iff_continuousAt.2 fun z₀ ↦ Metric.continuousAt_iff.2 fun ε hε ↦ ?_
    have hcov : ∀ w ∈ K, ∃ (δw rw : ℝ), 0 < δw ∧ 0 < rw ∧
        ∀ z ∈ Metric.ball z₀ δw, ∀ w' ∈ Metric.ball w rw, |F (z, w') - F (z₀, w)| < ε / 4 := by
      intro w _
      obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.1
        (hF_cont.continuousAt (x := (z₀, w))) (ε / 4) (by positivity)
      refine ⟨r, r, hr, hr, fun z hz w' hw' ↦ ?_⟩
      exact hball (Metric.mem_ball.2 (Prod.dist_eq.trans_lt (max_lt hz hw')))
    choose δw rw hδw hrw hball using fun w : K ↦ hcov w.1 w.2
    obtain ⟨F₀, hF₀_cov⟩ := hK_comp.elim_finite_subcover
      (fun w : K ↦ Metric.ball w.1 (rw w)) (fun _ ↦ Metric.isOpen_ball)
      (fun w hw ↦ mem_iUnion.2 ⟨⟨w, hw⟩, Metric.mem_ball_self (hrw ⟨w, hw⟩)⟩)
    have hF₀_ne : F₀.Nonempty := by
      rcases F₀.eq_empty_or_nonempty with rfl | hne
      · simpa using hF₀_cov hK_ne.choose_spec
      · exact hne
    let δ : ℝ := F₀.inf' hF₀_ne δw
    have hδ : 0 < δ := (Finset.lt_inf'_iff hF₀_ne).2 fun w _ ↦ hδw w
    refine ⟨δ, hδ, fun z hz ↦ ?_⟩
    have hcont_w : ∀ z' : H, Continuous (fun w : W ↦ F (z', w)) := fun z' ↦
      hF_cont.comp (continuous_const.prodMk continuous_id)
    have hpt : ∀ w ∈ K, |F (z, w) - F (z₀, w)| < ε / 2 := by
      intro w hw
      obtain ⟨wj, hwjF, hw_in⟩ := mem_iUnion₂.1 (hF₀_cov hw)
      have h1 := hball wj z (Metric.ball_subset_ball (Finset.inf'_le δw hwjF) hz) w hw_in
      have h2 := hball wj z₀ (Metric.mem_ball_self (hδw wj)) w hw_in
      have htri : |F (z, w) - F (z₀, w)| ≤
          |F (z, w) - F (z₀, wj.1)| + |F (z₀, w) - F (z₀, wj.1)| := by
        rw [abs_sub_comm (F (z₀, w)) (F (z₀, wj.1))]
        exact abs_sub_le (F (z, w)) (F (z₀, wj.1)) (F (z₀, w))
      linarith
    have h_side : ∀ z₁ z₂ : H, (∀ w ∈ K, F (z₁, w) ≤ F (z₂, w) + ε / 2) →
        Ψ z₁ ≤ Ψ z₂ + ε / 2 := by
      intro z₁ z₂ hle
      refine csSup_le (hK_ne.image _) ?_
      rintro _ ⟨w, hw, rfl⟩
      have hbd : BddAbove ((fun w' : W ↦ F (z₂, w')) '' K) := (hK_comp.image (hcont_w z₂)).bddAbove
      exact (hle w hw).trans (add_le_add (le_csSup hbd ⟨w, hw, rfl⟩) le_rfl)
    have h1 := h_side z z₀ fun w hw ↦ by
      have habs := abs_le.1 (hpt w hw).le
      linarith [habs.2]
    have h2 := h_side z₀ z fun w hw ↦ by
      have habs := abs_le.1 (hpt w hw).le
      linarith [habs.1]
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hA_comp : IsCompact A :=
    hK_comp.inter_right (isClosed_eq (hF_cont.comp (continuous_const.prodMk continuous_id))
      continuous_const)
  have hS₀_eq : S₀ = (fun w : W ↦ gradient (fun z' : H ↦ F (z', w)) zBar) '' A := by
    ext v
    simp only [S₀, A, mem_ofPred_eq, mem_image]
    exact ⟨fun ⟨w, hwK, hw_eq, hv⟩ ↦ ⟨w, ⟨hwK, hw_eq⟩, hv.symm⟩,
      fun ⟨w, ⟨hwK, hw_eq⟩, hv⟩ ↦ ⟨w, hwK, hw_eq, hv.symm⟩⟩
  have hS₀_comp : IsCompact S₀ := by
    rw [hS₀_eq]
    exact hA_comp.image (hF_grad_cont.comp (continuous_const.prodMk continuous_id))
  have hconv_closed : IsClosed (convexHull ℝ S₀) := hS₀_comp.convexHull.isClosed
  intro g hg
  have hsup_ereal : (fun z : H ↦ sSup ((fun w : W ↦ (F (z, w) : EReal)) '' K)) =
      fun z : H ↦ (Ψ z : EReal) := by
    ext z
    refine le_antisymm (sSup_le ?_) (le_sSup ?_)
    · rintro _ ⟨w, hwK, rfl⟩
      exact EReal.coe_le_coe_iff.2
        (le_csSup (hK_comp.image (hF_cont.comp (continuous_const.prodMk continuous_id))).bddAbove
          ⟨w, hwK, rfl⟩)
    · have hcont_w : Continuous (fun w : W ↦ F (z, w)) :=
        hF_cont.comp (continuous_const.prodMk continuous_id)
      obtain ⟨w₀, hw₀K, hw₀_max⟩ := hK_comp.exists_isMaxOn hK_ne hcont_w.continuousOn
      have hΨ_eq : Ψ z = F (z, w₀) :=
        le_antisymm (csSup_le (hK_ne.image _) (by rintro _ ⟨w, hw, rfl⟩; exact hw₀_max hw))
          (le_csSup (hK_comp.image hcont_w).bddAbove ⟨w₀, hw₀K, rfl⟩)
      rw [hΨ_eq]
      exact ⟨w₀, hw₀K, rfl⟩
  rw [hsup_ereal] at hg
  have hg_clarke : g ∈ VariationalAnalysis.clarkeGradSubdiff Ψ zBar := by
    rw [VariationalAnalysis.clarkeGradSubdiff_eq_convexHull_innerLimitingSubdiff hΨ_lip]
    exact subset_convexHull ℝ _ hg
  by_contra hg_notMem
  obtain ⟨L, u, hLg, hu⟩ :=
    geometric_hahn_banach_point_closed (convex_convexHull ℝ S₀) hconv_closed hg_notMem
  let d : H := -((InnerProductSpace.toDual ℝ H).symm L)
  let b : ℝ := -u
  have hd_inner : ∀ v : H, ⟪d, v⟫_ℝ = -(L v) := by
    intro v
    simp only [d, inner_neg_left, InnerProductSpace.toDual_symm_apply]
  have hdg : b < ⟪d, g⟫_ℝ := by
    rw [hd_inner]
    dsimp [b]
    linarith
  have hd_A : ∀ w ∈ A, ⟪d, gradient (fun z' : H ↦ F (z', w)) zBar⟫_ℝ < b := by
    intro w hw
    have hv_mem : gradient (fun z' : H ↦ F (z', w)) zBar ∈ convexHull ℝ S₀ :=
      subset_convexHull ℝ S₀ (hS₀_eq ▸ ⟨w, hw, rfl⟩)
    rw [hd_inner]
    dsimp [b]
    linarith [hu _ hv_mem]
  have hA_ne : A.Nonempty := by
    have hcont_w : Continuous (fun w : W ↦ F (zBar, w)) :=
      hF_cont.comp (continuous_const.prodMk continuous_id)
    obtain ⟨w₀, hw₀K, hw₀_max⟩ := hK_comp.exists_isMaxOn hK_ne hcont_w.continuousOn
    refine ⟨w₀, hw₀K, le_antisymm ?_ ?_⟩
    · exact le_csSup (hK_comp.image hcont_w).bddAbove ⟨w₀, hw₀K, rfl⟩
    · exact csSup_le (hK_ne.image _) (by rintro _ ⟨w, hw, rfl⟩; exact hw₀_max hw)
  have hd_ne : d ≠ 0 := by
    intro hd0
    obtain ⟨w₀, hw₀A⟩ := hA_ne
    have h1 := hd_A w₀ hw₀A
    rw [hd0, inner_zero_left] at h1
    rw [hd0, inner_zero_left] at hdg
    linarith
  have hdir : (⟪g, d⟫_ℝ : EReal) ≤ VariationalAnalysis.clarkeDirDeriv Ψ zBar d := hg_clarke d
  have hex_seq : ∀ n : ℕ, ∃ (z : H) (t : ℝ),
      dist z zBar < ((n : ℝ) + 1)⁻¹ ∧ 0 < t ∧ t < ((n : ℝ) + 1)⁻¹ ∧
      ⟪d, g⟫_ℝ - ((n : ℝ) + 1)⁻¹ < (Ψ (z + t • d) - Ψ z) / t := by
    intro n
    let ε : ℝ := ((n : ℝ) + 1)⁻¹
    have hε : 0 < ε := by positivity
    by_contra! hno
    have hlim_le : VariationalAnalysis.clarkeDirDeriv Ψ zBar d ≤
        ((⟪d, g⟫_ℝ - ε : ℝ) : EReal) := by
      rw [VariationalAnalysis.clarkeDirDeriv_def]
      have hnebot : (𝓝 zBar ×ˢ 𝓝[>] (0 : ℝ)).NeBot :=
        Filter.prod_neBot.2 ⟨inferInstance, inferInstance⟩
      have h_ev : ∀ᶠ p : H × ℝ in 𝓝 zBar ×ˢ 𝓝[>] (0 : ℝ),
          (((Ψ (p.1 + p.2 • d) - Ψ p.1) / p.2 : ℝ) : EReal) ≤
            ((⟪d, g⟫_ℝ - ε : ℝ) : EReal) := by
        have h1 : Metric.ball zBar ε ∈ 𝓝 zBar := Metric.ball_mem_nhds zBar hε
        have h2 : Metric.ball (0 : ℝ) ε ∩ Set.Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ) :=
          Filter.inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hε)) self_mem_nhdsWithin
        filter_upwards [Filter.prod_mem_prod h1 h2] with p ⟨hp1, hp2_ball, hp2_pos⟩
        have hp2_lt : p.2 < ε := by
          have h := Metric.mem_ball.1 hp2_ball
          rw [Real.dist_eq, sub_zero, abs_of_pos hp2_pos] at h
          exact h
        exact EReal.coe_le_coe_iff.2 (hno p.1 p.2 hp1 hp2_pos hp2_lt)
      have hcobdd : Filter.IsCoboundedUnder (· ≤ ·) (𝓝 zBar ×ˢ 𝓝[>] (0 : ℝ))
          (fun p : H × ℝ ↦ (((Ψ (p.1 + p.2 • d) - Ψ p.1) / p.2 : ℝ) : EReal)) :=
        ⟨⊥, fun _ _ ↦ bot_le⟩
      exact Filter.limsup_le_of_le hcobdd h_ev
    have hle := hdir.trans hlim_le
    rw [real_inner_comm, EReal.coe_le_coe_iff] at hle
    linarith
  choose zSeq tSeq hz_dist ht_pos ht_lt hslope_gt using hex_seq
  have hex_w : ∀ n : ℕ, ∃ w ∈ K,
      Ψ (zSeq n + tSeq n • d) = F (zSeq n + tSeq n • d, w) := by
    intro n
    have hcont_w : Continuous (fun w : W ↦ F (zSeq n + tSeq n • d, w)) :=
      hF_cont.comp (continuous_const.prodMk continuous_id)
    obtain ⟨w, hwK, hw_max⟩ := hK_comp.exists_isMaxOn hK_ne hcont_w.continuousOn
    refine ⟨w, hwK, le_antisymm ?_ ?_⟩
    · exact csSup_le (hK_ne.image _) (by rintro _ ⟨w', hw', rfl⟩; exact hw_max hw')
    · exact le_csSup (hK_comp.image hcont_w).bddAbove ⟨w, hwK, rfl⟩
  choose wSeq hwSeq_K hwSeq_eq using hex_w
  have hmvt : ∀ n : ℕ, ∃ θ ∈ Ioo (0 : ℝ) (tSeq n),
      ⟪d, g⟫_ℝ - ((n : ℝ) + 1)⁻¹ <
        ⟪gradient (fun z' : H ↦ F (z', wSeq n)) (zSeq n + θ • d), d⟫_ℝ := by
    intro n
    let γ : ℝ → ℝ := fun s ↦ F (zSeq n + s • d, wSeq n)
    let γ' : ℝ → ℝ := fun s ↦ ⟪gradient (fun z' : H ↦ F (z', wSeq n)) (zSeq n + s • d), d⟫_ℝ
    have hγ_cont : ContinuousOn γ (Icc 0 (tSeq n)) :=
      ((hF_cont.comp ((continuous_const.add (continuous_id.smul continuous_const)).prodMk
        continuous_const))).continuousOn
    have hγ_deriv : ∀ s ∈ Ioo 0 (tSeq n), HasDerivAt γ (γ' s) s := by
      intro s _
      have hf_grad : HasGradientAt (fun z' : H ↦ F (z', wSeq n))
          (gradient (fun z' : H ↦ F (z', wSeq n)) (zSeq n + s • d)) (zSeq n + s • d) :=
        (hF_diff (zSeq n + s • d) (wSeq n) (hwSeq_K n)).hasGradientAt
      have hline : HasDerivAt (fun s' : ℝ ↦ zSeq n + s' • d) d s := by
        simpa using ((hasDerivAt_id s).smul_const d).const_add (zSeq n)
      exact (hasGradientAt_iff_hasFDerivAt.1 hf_grad).comp_hasDerivAt s hline
    obtain ⟨θ, hθ_mem, hθ_eq⟩ := exists_hasDerivAt_eq_slope γ γ' (ht_pos n) hγ_cont hγ_deriv
    have hcont_w : Continuous (fun w : W ↦ F (zSeq n, w)) :=
      hF_cont.comp (continuous_const.prodMk continuous_id)
    have hΨ_ge : F (zSeq n, wSeq n) ≤ Ψ (zSeq n) :=
      le_csSup (hK_comp.image hcont_w).bddAbove ⟨wSeq n, hwSeq_K n, rfl⟩
    have hdiv_le : (Ψ (zSeq n + tSeq n • d) - Ψ (zSeq n)) / tSeq n ≤
        (γ (tSeq n) - γ 0) / (tSeq n - 0) := by
      have hnum : Ψ (zSeq n + tSeq n • d) - Ψ (zSeq n) ≤ γ (tSeq n) - γ 0 := by
        dsimp [γ]
        rw [zero_smul, add_zero, hwSeq_eq n]
        linarith
      rw [sub_zero]
      exact div_le_div_of_nonneg_right hnum (ht_pos n).le
    refine ⟨θ, hθ_mem, ?_⟩
    change ⟪d, g⟫_ℝ - ((n : ℝ) + 1)⁻¹ < γ' θ
    rw [hθ_eq]
    exact (hslope_gt n).trans_le hdiv_le
  choose θSeq hθ_mem hθ_gt using hmvt
  obtain ⟨wBar, hwBarK, φ, hφ_mono, hwBar_lim⟩ := hK_comp.tendsto_subseq hwSeq_K
  have hz_lim : Tendsto zSeq atTop (𝓝 zBar) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hz_dist n).le) ?_
    simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have ht_lim : Tendsto tSeq atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ (ht_pos n).le) (fun n ↦ (ht_lt n).le)
      (by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hθ_lim : Tendsto θSeq atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ (hθ_mem n).1.le) (fun n ↦ (hθ_mem n).2.le) ht_lim
  have hzt_lim : Tendsto (fun k ↦ zSeq (φ k) + tSeq (φ k) • d) atTop (𝓝 zBar) := by
    simpa using (hz_lim.comp hφ_mono.tendsto_atTop).add
      ((ht_lim.comp hφ_mono.tendsto_atTop).smul_const d)
  have hzθ_lim : Tendsto (fun k ↦ zSeq (φ k) + θSeq (φ k) • d) atTop (𝓝 zBar) := by
    simpa using (hz_lim.comp hφ_mono.tendsto_atTop).add
      ((hθ_lim.comp hφ_mono.tendsto_atTop).smul_const d)
  have hwBar_A : wBar ∈ A := by
    refine ⟨hwBarK, ?_⟩
    have hF_lim : Tendsto (fun k ↦ F (zSeq (φ k) + tSeq (φ k) • d, wSeq (φ k)))
        atTop (𝓝 (F (zBar, wBar))) :=
      (hF_cont.tendsto (zBar, wBar)).comp (hzt_lim.prodMk_nhds hwBar_lim)
    have hΨ_lim : Tendsto (fun k ↦ Ψ (zSeq (φ k) + tSeq (φ k) • d))
        atTop (𝓝 (Ψ zBar)) :=
      (hΨ_cont.tendsto zBar).comp hzt_lim
    exact tendsto_nhds_unique hF_lim (hΨ_lim.congr fun k ↦ hwSeq_eq (φ k))
  have hgrad_lim : Tendsto
      (fun k ↦ ⟪gradient (fun z' : H ↦ F (z', wSeq (φ k)))
        (zSeq (φ k) + θSeq (φ k) • d), d⟫_ℝ)
      atTop (𝓝 ⟪gradient (fun z' : H ↦ F (z', wBar)) zBar, d⟫_ℝ) :=
    ((hF_grad_cont.tendsto (zBar, wBar)).comp (hzθ_lim.prodMk_nhds hwBar_lim)).inner
      tendsto_const_nhds
  have hlhs_lim : Tendsto (fun k ↦ ⟪d, g⟫_ℝ - ((φ k : ℝ) + 1)⁻¹)
      atTop (𝓝 ⟪d, g⟫_ℝ) := by
    have h0_base : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h0 : Tendsto (fun k : ℕ ↦ ((φ k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      h0_base.comp hφ_mono.tendsto_atTop
    simpa using tendsto_const_nhds.sub h0
  have hle_bar : ⟪d, g⟫_ℝ ≤ ⟪gradient (fun z' : H ↦ F (z', wBar)) zBar, d⟫_ℝ :=
    le_of_tendsto_of_tendsto hlhs_lim hgrad_lim
      (Eventually.of_forall fun k ↦ (hθ_gt (φ k)).le)
  rw [real_inner_comm d (gradient (fun z' : H ↦ F (z', wBar)) zBar)] at hle_bar
  linarith [hd_A wBar hwBar_A]

end DanskinSubdiff

/-! ### Blockwise Active-Index Reduction and Multiplier Representation -/

section MultiplierCalculus

/-- Exact blockwise active-index multiplier representation for any limiting subgradient
`v ∈ ∂ ψ_k((uBar k, 0), xBar)`: there exist convex multipliers `yk i ≥ 0` supported on
`activeIndices f uBar xBar k` summing to `1`, and perturbation directions
`wk i ∈ blockUnitBall normK k`, such that `v.ofLp.1.ofLp.1` and `v.ofLp.1.ofLp.2` are the
`yk`-weighted sums of `partialGrad1 f k i (uBar k) xBar` and
`⟪partialGrad1 f k i (uBar k) xBar, wk i⟫_ℝ`. -/
theorem exists_block_multipliers_of_mem_innerLimitingSubdiff_psiBlock
    {s n : ℕ} {m : Fin s → ℕ} {r : Fin s → ℕ}
    (hr : ∀ k : Fin s, 0 < r k)
    {f : ∀ k : Fin s, Fin (r k) → BlockSpace m k → DecisionSpace n → ℝ}
    {normK : ∀ k : Fin s, Seminorm ℝ (BlockSpace m k)}
    (hnormK : ∀ k : Fin s, IsNormOn (normK k))
    (hf_c1 : ∀ k : Fin s, ∀ i : Fin (r k), ContDiff ℝ 1 (Function.uncurry (f k i)))
    (k : Fin s) (uBar : ParamSpace m) (xBar : DecisionSpace n)
    {v : WithLp 2 (WithLp 2 (BlockSpace m k × ℝ) × DecisionSpace n)}
    (hv : v ∈ VariationalAnalysis.innerLimitingSubdiff
      (fun q : WithLp 2 (WithLp 2 (BlockSpace m k × ℝ) × DecisionSpace n) ↦
        (psiBlock hr f normK k q.ofLp.1.ofLp.1 q.ofLp.1.ofLp.2 q.ofLp.2 : EReal))
      (WithLp.toLp 2 (WithLp.toLp 2 (uBar k, (0 : ℝ)), xBar))) :
    ∃ (yk : Fin (r k) → ℝ) (wk : Fin (r k) → BlockSpace m k),
      (∀ i : Fin (r k), 0 ≤ yk i) ∧
      (∀ i : Fin (r k), i ∉ activeIndices f uBar xBar k → yk i = 0) ∧
      (∑ i ∈ activeIndices f uBar xBar k, yk i = 1) ∧
      (∀ i : Fin (r k), wk i ∈ blockUnitBall normK k) ∧
      v.ofLp.1.ofLp.1 = ∑ i ∈ activeIndices f uBar xBar k,
        yk i • partialGrad1 f k i (uBar k) xBar ∧
      v.ofLp.1.ofLp.2 = ∑ i ∈ activeIndices f uBar xBar k,
        yk i * ⟪partialGrad1 f k i (uBar k) xBar, wk i⟫_ℝ := by
  classical
  let H := WithLp 2 (WithLp 2 (BlockSpace m k × ℝ) × DecisionSpace n)
  let qBar : H := WithLp.toLp 2 (WithLp.toLp 2 (uBar k, (0 : ℝ)), xBar)
  have hofLp_cont : Continuous (fun q : H ↦ q.ofLp) :=
    ((WithLp.linearEquiv 2 ℝ _).toContinuousLinearEquiv).continuous
  have hofLp1_cont : Continuous (fun z : WithLp 2 (BlockSpace m k × ℝ) ↦ z.ofLp) :=
    ((WithLp.linearEquiv 2 ℝ _).toContinuousLinearEquiv).continuous
  let mkLw : BlockSpace m k → H →L[ℝ] BlockSpace m k × DecisionSpace n := fun w ↦
    { toFun := fun q' ↦ (q'.ofLp.1.ofLp.1 + q'.ofLp.1.ofLp.2 • w, q'.ofLp.2)
      map_add' := fun a b ↦ Prod.ext
        (by
          have h1 : (a + b).ofLp = a.ofLp + b.ofLp := rfl
          have h2 : (a.ofLp.1 + b.ofLp.1).ofLp = a.ofLp.1.ofLp + b.ofLp.1.ofLp := rfl
          change (a + b).ofLp.1.ofLp.1 + (a + b).ofLp.1.ofLp.2 • w =
            (a.ofLp.1.ofLp.1 + a.ofLp.1.ofLp.2 • w) + (b.ofLp.1.ofLp.1 + b.ofLp.1.ofLp.2 • w)
          rw [h1, Prod.fst_add, h2, Prod.fst_add, Prod.snd_add, add_smul]
          abel)
        rfl
      map_smul' := fun c a ↦ Prod.ext
        (by
          change (c • a).ofLp.1.ofLp.1 + (c • a).ofLp.1.ofLp.2 • w =
            c • (a.ofLp.1.ofLp.1 + a.ofLp.1.ofLp.2 • w)
          calc (c • a).ofLp.1.ofLp.1 + (c • a).ofLp.1.ofLp.2 • w
              = c • a.ofLp.1.ofLp.1 + (c * a.ofLp.1.ofLp.2) • w := rfl
            _ = c • a.ofLp.1.ofLp.1 + c • (a.ofLp.1.ofLp.2 • w) := by rw [smul_smul]
            _ = c • (a.ofLp.1.ofLp.1 + a.ofLp.1.ofLp.2 • w) := (smul_add _ _ _).symm)
        rfl
      cont := ((continuous_fst.comp (hofLp1_cont.comp (continuous_fst.comp hofLp_cont))).add
        ((continuous_snd.comp (hofLp1_cont.comp (continuous_fst.comp hofLp_cont))).smul
          continuous_const)).prodMk (continuous_snd.comp hofLp_cont) }
  let Fi : Fin (r k) → H × BlockSpace m k → ℝ := fun i p ↦
    f k i (p.1.ofLp.1.ofLp.1 + p.1.ofLp.1.ofLp.2 • p.2) p.1.ofLp.2
  have hFi_cont : ∀ i : Fin (r k), Continuous (Fi i) := by
    intro i
    have hmap : Continuous (fun p : H × BlockSpace m k ↦
        (p.1.ofLp.1.ofLp.1 + p.1.ofLp.1.ofLp.2 • p.2, p.1.ofLp.2)) :=
      ((continuous_fst.comp (hofLp1_cont.comp (continuous_fst.comp (hofLp_cont.comp
        continuous_fst)))).add
        ((continuous_snd.comp (hofLp1_cont.comp (continuous_fst.comp (hofLp_cont.comp
          continuous_fst)))).smul continuous_snd)).prodMk
        (continuous_snd.comp (hofLp_cont.comp continuous_fst))
    exact (hf_c1 k i).continuous.comp hmap
  have hFi_diff : ∀ (i : Fin (r k)) (q : H) (w : BlockSpace m k),
      DifferentiableAt ℝ (fun q' : H ↦ Fi i (q', w)) q := by
    intro i q w
    have h1 : DifferentiableAt ℝ (Function.uncurry (f k i)) (mkLw w q) :=
      (hf_c1 k i).differentiable one_ne_zero (mkLw w q)
    exact h1.comp q (mkLw w).differentiableAt
  have hFi_grad_cont : ∀ i : Fin (r k), Continuous (fun p : H × BlockSpace m k ↦
      gradient (fun q' : H ↦ Fi i (q', p.2)) p.1) := by
    intro i
    let Φ : H × BlockSpace m k → BlockSpace m k × DecisionSpace n := fun p ↦ mkLw p.2 p.1
    have hΦ_cont : Continuous Φ :=
      ((continuous_fst.comp (hofLp1_cont.comp (continuous_fst.comp (hofLp_cont.comp
        continuous_fst)))).add
        ((continuous_snd.comp (hofLp1_cont.comp (continuous_fst.comp (hofLp_cont.comp
          continuous_fst)))).smul continuous_snd)).prodMk
        (continuous_snd.comp (hofLp_cont.comp continuous_fst))
    have hfderiv_cont : Continuous (fderiv ℝ (Function.uncurry (f k i))) :=
      (hf_c1 k i).continuous_fderiv one_ne_zero
    let adjMap : BlockSpace m k → (BlockSpace m k × DecisionSpace n →L[ℝ] ℝ) → H :=
      fun w D ↦ WithLp.toLp 2 (WithLp.toLp 2
        ((InnerProductSpace.toDual ℝ (BlockSpace m k)).symm
          (D.comp (ContinuousLinearMap.inl ℝ (BlockSpace m k) (DecisionSpace n))),
        D (w, 0)),
        (InnerProductSpace.toDual ℝ (DecisionSpace n)).symm
          (D.comp (ContinuousLinearMap.inr ℝ (BlockSpace m k) (DecisionSpace n))))
    have hadj_cont : Continuous (fun p : H × BlockSpace m k ↦
        adjMap p.2 (fderiv ℝ (Function.uncurry (f k i)) (Φ p))) := by
      have hemb : Continuous (fun t : (BlockSpace m k × ℝ) × DecisionSpace n ↦
          WithLp.toLp 2 (WithLp.toLp 2 t.1, t.2)) :=
        (((WithLp.linearEquiv 2 ℝ _).symm.toContinuousLinearEquiv).continuous).comp
          ((((WithLp.linearEquiv 2 ℝ _).symm.toContinuousLinearEquiv).continuous.comp
            continuous_fst).prodMk continuous_snd)
      have hc1 : Continuous (fun p : H × BlockSpace m k ↦
          (InnerProductSpace.toDual ℝ (BlockSpace m k)).symm
            ((fderiv ℝ (Function.uncurry (f k i)) (Φ p)).comp
              (ContinuousLinearMap.inl ℝ (BlockSpace m k) (DecisionSpace n)))) :=
        (InnerProductSpace.toDual ℝ (BlockSpace m k)).symm.continuous.comp
          (((ContinuousLinearMap.compL ℝ (BlockSpace m k)
            (BlockSpace m k × DecisionSpace n) ℝ).flip
            (ContinuousLinearMap.inl ℝ (BlockSpace m k) (DecisionSpace n))).continuous.comp
            (hfderiv_cont.comp hΦ_cont))
      have hc2 : Continuous (fun p : H × BlockSpace m k ↦
          fderiv ℝ (Function.uncurry (f k i)) (Φ p) (p.2, 0)) :=
        (hfderiv_cont.comp hΦ_cont).clm_apply (continuous_snd.prodMk continuous_const)
      have hc3 : Continuous (fun p : H × BlockSpace m k ↦
          (InnerProductSpace.toDual ℝ (DecisionSpace n)).symm
            ((fderiv ℝ (Function.uncurry (f k i)) (Φ p)).comp
              (ContinuousLinearMap.inr ℝ (BlockSpace m k) (DecisionSpace n)))) :=
        (InnerProductSpace.toDual ℝ (DecisionSpace n)).symm.continuous.comp
          (((ContinuousLinearMap.compL ℝ (DecisionSpace n)
            (BlockSpace m k × DecisionSpace n) ℝ).flip
            (ContinuousLinearMap.inr ℝ (BlockSpace m k) (DecisionSpace n))).continuous.comp
            (hfderiv_cont.comp hΦ_cont))
      exact hemb.comp ((hc1.prodMk hc2).prodMk hc3)
    refine hadj_cont.congr fun p ↦ ?_
    have hdF : HasFDerivAt (fun q' : H ↦ Fi i (q', p.2))
        ((fderiv ℝ (Function.uncurry (f k i)) (Φ p)).comp (mkLw p.2)) p.1 := by
      have hd0 : HasFDerivAt (Function.uncurry (f k i) ∘ mkLw p.2)
          ((fderiv ℝ (Function.uncurry (f k i)) (Φ p)).comp (mkLw p.2)) p.1 :=
        (((hf_c1 k i).differentiable one_ne_zero (Φ p)).hasFDerivAt).comp p.1
          (mkLw p.2).hasFDerivAt
      exact hd0
    have hdF_adj : HasFDerivAt (fun q' : H ↦ Fi i (q', p.2))
        (innerSL ℝ (adjMap p.2 (fderiv ℝ (Function.uncurry (f k i)) (Φ p)))) p.1 := by
      refine hdF.congr_fderiv (ContinuousLinearMap.ext fun q' ↦ ?_)
      have hdecomp : mkLw p.2 q' = (q'.ofLp.1.ofLp.1, (0 : DecisionSpace n)) +
          q'.ofLp.1.ofLp.2 • (p.2, (0 : DecisionSpace n)) +
          ((0 : BlockSpace m k), q'.ofLp.2) := by
        ext <;> simp [mkLw]
      have hlhs : ((fderiv ℝ (Function.uncurry (f k i)) (Φ p)).comp (mkLw p.2)) q' =
          fderiv ℝ (Function.uncurry (f k i)) (Φ p) (q'.ofLp.1.ofLp.1, 0) +
            q'.ofLp.1.ofLp.2 * fderiv ℝ (Function.uncurry (f k i)) (Φ p) (p.2, 0) +
            fderiv ℝ (Function.uncurry (f k i)) (Φ p) (0, q'.ofLp.2) := by
        rw [ContinuousLinearMap.comp_apply, hdecomp, map_add, map_add, map_smul, smul_eq_mul]
      have hrhs : innerSL ℝ (adjMap p.2 (fderiv ℝ (Function.uncurry (f k i)) (Φ p))) q' =
          fderiv ℝ (Function.uncurry (f k i)) (Φ p) (q'.ofLp.1.ofLp.1, 0) +
            fderiv ℝ (Function.uncurry (f k i)) (Φ p) (p.2, 0) * q'.ofLp.1.ofLp.2 +
            fderiv ℝ (Function.uncurry (f k i)) (Φ p) (0, q'.ofLp.2) := by
        rw [innerSL_apply_apply, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
        simp [adjMap, InnerProductSpace.toDual_symm_apply, RCLike.inner_apply, conj_trivial]
        ring
      rw [hlhs, hrhs]
      ring
    exact (hasGradientAt_iff_hasFDerivAt.2 hdF_adj).gradient.symm
  have hFi_grad_eval : ∀ (i : Fin (r k)) (w : BlockSpace m k),
      (gradient (fun q' : H ↦ Fi i (q', w)) qBar).ofLp.1.ofLp.1 =
        partialGrad1 f k i (uBar k) xBar ∧
      (gradient (fun q' : H ↦ Fi i (q', w)) qBar).ofLp.1.ofLp.2 =
        ⟪partialGrad1 f k i (uBar k) xBar, w⟫_ℝ := by
    intro i w
    let gGrad : H := gradient (fun q' : H ↦ Fi i (q', w)) qBar
    have hgGrad_deriv : HasFDerivAt (fun q' : H ↦ Fi i (q', w)) (innerSL ℝ gGrad) qBar :=
      (hFi_diff i qBar w).hasGradientAt.hasFDerivAt
    have hgrad1_deriv : HasFDerivAt (fun z : BlockSpace m k ↦ f k i z xBar)
        (innerSL ℝ (partialGrad1 f k i (uBar k) xBar)) (uBar k) := by
      let L0 : BlockSpace m k →L[ℝ] BlockSpace m k × DecisionSpace n :=
        (ContinuousLinearMap.id ℝ (BlockSpace m k)).prod 0
      let adj1 : (BlockSpace m k × DecisionSpace n →L[ℝ] ℝ) → BlockSpace m k := fun D ↦
        (InnerProductSpace.toDual ℝ (BlockSpace m k)).symm (D.comp L0)
      let emb0 : BlockSpace m k → BlockSpace m k × DecisionSpace n := fun z ↦ (z, xBar)
      have hemb0 : HasFDerivAt emb0 L0 (uBar k) :=
        (hasFDerivAt_id (uBar k)).prodMk (hasFDerivAt_const xBar (uBar k))
      have hd : HasFDerivAt (fun z : BlockSpace m k ↦ f k i z xBar)
          ((fderiv ℝ (Function.uncurry (f k i)) (uBar k, xBar)).comp L0) (uBar k) := by
        change HasFDerivAt (Function.uncurry (f k i) ∘ emb0)
          ((fderiv ℝ (Function.uncurry (f k i)) (uBar k, xBar)).comp L0) (uBar k)
        exact (((hf_c1 k i).differentiable one_ne_zero (uBar k, xBar)).hasFDerivAt).comp
          (uBar k) hemb0
      have hd_adj : HasFDerivAt (fun z : BlockSpace m k ↦ f k i z xBar)
          (innerSL ℝ (adj1 (fderiv ℝ (Function.uncurry (f k i)) (uBar k, xBar)))) (uBar k) := by
        refine hd.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
        simp [adj1, innerSL_apply_apply, InnerProductSpace.toDual_symm_apply]
      have hgrad_eq : partialGrad1 f k i (uBar k) xBar =
          adj1 (fderiv ℝ (Function.uncurry (f k i)) (uBar k, xBar)) :=
        (hasGradientAt_iff_hasFDerivAt.2 hd_adj).gradient
      rw [hgrad_eq]
      exact hd_adj
    constructor
    · refine ext_inner_right ℝ fun Δu ↦ ?_
      let embU : BlockSpace m k → H := fun z ↦ WithLp.toLp 2 (WithLp.toLp 2 (z, (0 : ℝ)), xBar)
      let LU : BlockSpace m k →L[ℝ] H :=
        { toFun := fun z ↦ WithLp.toLp 2 (WithLp.toLp 2 (z, (0 : ℝ)), (0 : DecisionSpace n))
          map_add' := fun a b ↦ (WithLp.linearEquiv 2 ℝ _).injective
            (Prod.ext
              ((WithLp.linearEquiv 2 ℝ _).injective (Prod.ext rfl (add_zero _).symm))
              (add_zero _).symm)
          map_smul' := fun c a ↦ (WithLp.linearEquiv 2 ℝ _).injective
            (Prod.ext
              ((WithLp.linearEquiv 2 ℝ _).injective (Prod.ext rfl (smul_zero c).symm))
              (smul_zero c).symm)
          cont := (((WithLp.linearEquiv 2 ℝ _).symm.toContinuousLinearEquiv).continuous).comp
            ((((WithLp.linearEquiv 2 ℝ _).symm.toContinuousLinearEquiv).continuous.comp
              (continuous_id.prodMk continuous_const)).prodMk continuous_const) }
      have hembU_eq : embU = fun z ↦ qBar + LU (z - uBar k) := by
        ext z
        refine (WithLp.linearEquiv 2 ℝ _).injective (Prod.ext ?_ ?_)
        · refine (WithLp.linearEquiv 2 ℝ _).injective (Prod.ext ?_ ?_)
          · change z = uBar k + (z - uBar k)
            exact (add_sub_cancel _ _).symm
          · exact (add_zero (0 : ℝ)).symm
        · exact (add_zero xBar).symm
      have hembU_deriv : HasFDerivAt embU LU (uBar k) := by
        rw [hembU_eq]
        have h1 : HasFDerivAt (fun x : BlockSpace m k ↦ qBar + (LU ∘ fun x ↦ id x - uBar k) x)
            LU (uBar k) := by
          simpa only [ContinuousLinearMap.comp_id] using
            (LU.hasFDerivAt.comp (uBar k)
              ((hasFDerivAt_id (uBar k)).sub_const (uBar k))).const_add qBar
        exact h1
      have hcompU : HasFDerivAt (fun z : BlockSpace m k ↦ f k i z xBar)
          ((innerSL ℝ gGrad).comp LU) (uBar k) := by
        have hfeq : (fun z : BlockSpace m k ↦ f k i z xBar) =
            (fun q' : H ↦ Fi i (q', w)) ∘ embU := by
          ext z
          simp [Fi, embU]
        rw [hfeq]
        exact hgGrad_deriv.comp (uBar k) hembU_deriv
      have huniq := hgrad1_deriv.unique hcompU
      have happ := DFunLike.congr_fun huniq Δu
      simp only [innerSL_apply_apply, ContinuousLinearMap.comp_apply, LU, gGrad] at happ
      rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply] at happ
      symm at happ
      change ⟪gGrad.ofLp.1.ofLp.1, Δu⟫_ℝ +
          ⟪gGrad.ofLp.1.ofLp.2, (0 : ℝ)⟫_ℝ +
          ⟪gGrad.ofLp.2, (0 : DecisionSpace n)⟫_ℝ =
        ⟪partialGrad1 f k i (uBar k) xBar, Δu⟫_ℝ at happ
      simp only [inner_zero_right, add_zero] at happ
      exact happ
    · let embD : ℝ → H := fun t ↦ WithLp.toLp 2 (WithLp.toLp 2 (uBar k, t), xBar)
      let LD : ℝ →L[ℝ] H :=
        { toFun := fun t ↦ WithLp.toLp 2 (WithLp.toLp 2 ((0 : BlockSpace m k), t),
            (0 : DecisionSpace n))
          map_add' := fun a b ↦ (WithLp.linearEquiv 2 ℝ _).injective
            (Prod.ext
              ((WithLp.linearEquiv 2 ℝ _).injective (Prod.ext (add_zero _).symm rfl))
              (add_zero _).symm)
          map_smul' := fun c a ↦ (WithLp.linearEquiv 2 ℝ _).injective
            (Prod.ext
              ((WithLp.linearEquiv 2 ℝ _).injective (Prod.ext (smul_zero c).symm rfl))
              (smul_zero c).symm)
          cont := (((WithLp.linearEquiv 2 ℝ _).symm.toContinuousLinearEquiv).continuous).comp
            ((((WithLp.linearEquiv 2 ℝ _).symm.toContinuousLinearEquiv).continuous.comp
              (continuous_const.prodMk continuous_id)).prodMk continuous_const) }
      have hembD_eq : embD = fun t ↦ qBar + LD (t - (0 : ℝ)) := by
        ext t
        refine (WithLp.linearEquiv 2 ℝ _).injective (Prod.ext ?_ ?_)
        · refine (WithLp.linearEquiv 2 ℝ _).injective (Prod.ext ?_ ?_)
          · exact (add_zero (uBar k)).symm
          · change t = 0 + (t - 0)
            ring
        · exact (add_zero xBar).symm
      have hembD_deriv : HasFDerivAt embD LD 0 := by
        rw [hembD_eq]
        have h1 : HasFDerivAt (fun x : ℝ ↦ qBar + (LD ∘ fun x ↦ id x - (0 : ℝ)) x)
            LD (0 : ℝ) := by
          simpa only [ContinuousLinearMap.comp_id] using
            (LD.hasFDerivAt.comp (0 : ℝ)
              ((hasFDerivAt_id (0 : ℝ)).sub_const (0 : ℝ))).const_add qBar
        exact h1
      have hcompD : HasFDerivAt (fun t : ℝ ↦ f k i (uBar k + t • w) xBar)
          ((innerSL ℝ gGrad).comp LD) 0 := by
        have hfeq : (fun t : ℝ ↦ f k i (uBar k + t • w) xBar) =
            (fun q' : H ↦ Fi i (q', w)) ∘ embD := by
          ext t
          simp [Fi, embD]
        rw [hfeq]
        exact hgGrad_deriv.comp 0 hembD_deriv
      have hlineW : HasFDerivAt (fun t : ℝ ↦ uBar k + t • w)
          ((ContinuousLinearMap.id ℝ ℝ).smulRight w) 0 :=
        ((hasFDerivAt_id (0 : ℝ)).smul_const w).const_add (uBar k)
      have hcompW : HasFDerivAt (fun t : ℝ ↦ f k i (uBar k + t • w) xBar)
          ((innerSL ℝ (partialGrad1 f k i (uBar k) xBar)).comp
            ((ContinuousLinearMap.id ℝ ℝ).smulRight w)) 0 := by
        have h0 : uBar k + (0 : ℝ) • w = uBar k := by simp
        have hgrad1_deriv' : HasFDerivAt (fun z : BlockSpace m k ↦ f k i z xBar)
            (innerSL ℝ (partialGrad1 f k i (uBar k + (0 : ℝ) • w) xBar))
            (uBar k + (0 : ℝ) • w) := by
          rw [h0]
          exact hgrad1_deriv
        have hcomp0 := hgrad1_deriv'.comp 0 hlineW
        rw [h0] at hcomp0
        exact hcomp0
      have huniq := hcompD.unique hcompW
      have happ := DFunLike.congr_fun huniq (1 : ℝ)
      simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, LD, gGrad,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul] at happ
      rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply] at happ
      change ⟪gGrad.ofLp.1.ofLp.1, (0 : BlockSpace m k)⟫_ℝ +
          ⟪gGrad.ofLp.1.ofLp.2, (1 : ℝ)⟫_ℝ +
          ⟪gGrad.ofLp.2, (0 : DecisionSpace n)⟫_ℝ =
        ⟪partialGrad1 f k i (uBar k) xBar, w⟫_ℝ at happ
      simp only [inner_zero_right, zero_add, add_zero, RCLike.inner_apply, conj_trivial,
        one_mul] at happ
      exact happ
  let bump : Fin (r k) → ℝ → ℝ := fun i t ↦ max (1 - |t - (i.1 : ℝ)|) 0
  have hbump_cont : ∀ i : Fin (r k), Continuous (bump i) := fun i ↦
    (continuous_const.sub (continuous_id.sub continuous_const).abs).max continuous_const
  have hbump_diag : ∀ i j : Fin (r k), bump i (j.1 : ℝ) = if j = i then 1 else 0 := by
    intro i j
    by_cases hji : j = i
    · subst hji
      simp [bump]
    · simp only [hji, ↓reduceIte, bump, max_eq_right_iff, sub_nonpos]
      have hval : j.1 ≠ i.1 := Fin.val_ne_of_ne hji
      rcases Nat.lt_or_gt_of_ne hval with hlt | hgt
      · have h1 : (j.1 : ℝ) + 1 ≤ (i.1 : ℝ) := by exact_mod_cast hlt
        rw [abs_of_nonpos (by linarith)]
        linarith
      · have h1 : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast hgt
        rw [abs_of_nonneg (by linarith)]
        linarith
  let W := ℝ × BlockSpace m k
  let idxSet : Set ℝ := Set.range (fun i : Fin (r k) ↦ (i.1 : ℝ))
  let K : Set W := idxSet ×ˢ blockUnitBall normK k
  have hidx_ne : idxSet.Nonempty := ⟨(0 : ℝ), ⟨⟨0, hr k⟩, Nat.cast_zero⟩⟩
  have hidx_comp : IsCompact idxSet := (Set.finite_range _).isCompact
  have hK_ne : K.Nonempty := hidx_ne.prod (nonempty_blockUnitBall normK k)
  have hK_comp : IsCompact K := hidx_comp.prod (IsNormOn.isCompact_blockUnitBall hnormK k)
  let F : H × W → ℝ := fun p ↦ ∑ i : Fin (r k), bump i p.2.1 * Fi i (p.1, p.2.2)
  have hF_cont : Continuous F := by
    have hsum : ∀ (S : Finset (Fin (r k))),
        Continuous (fun p : H × W ↦ ∑ i ∈ S, bump i p.2.1 * Fi i (p.1, p.2.2)) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a t hat ih =>
        have heq : (fun p : H × W ↦ ∑ i ∈ insert a t, bump i p.2.1 * Fi i (p.1, p.2.2)) =
            fun p : H × W ↦ bump a p.2.1 * Fi a (p.1, p.2.2) +
              ∑ i ∈ t, bump i p.2.1 * Fi i (p.1, p.2.2) := by
          ext p
          exact Finset.sum_insert hat
        rw [heq]
        exact (((hbump_cont a).comp (continuous_fst.comp continuous_snd)).mul
          ((hFi_cont a).comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))).add ih
    exact hsum Finset.univ
  have hF_diff : ∀ (q : H) (p₂ : W), DifferentiableAt ℝ (fun q' : H ↦ F (q', p₂)) q :=
    fun q p₂ ↦ DifferentiableAt.fun_sum fun i _ ↦ (hFi_diff i q p₂.2).const_mul (bump i p₂.1)
  have hF_grad_eq : ∀ (q : H) (p₂ : W),
      gradient (fun q' : H ↦ F (q', p₂)) q =
        ∑ i : Fin (r k), bump i p₂.1 • gradient (fun q' : H ↦ Fi i (q', p₂.2)) q := by
    intro q p₂
    have hd : HasFDerivAt (fun q' : H ↦ F (q', p₂))
        (innerSL ℝ
          (∑ i : Fin (r k), bump i p₂.1 • gradient (fun q' : H ↦ Fi i (q', p₂.2)) q)) q := by
      have hsum : HasFDerivAt (fun q' : H ↦ ∑ i : Fin (r k), bump i p₂.1 * Fi i (q', p₂.2))
          (∑ i : Fin (r k), bump i p₂.1 •
            innerSL ℝ (gradient (fun q' : H ↦ Fi i (q', p₂.2)) q)) q :=
        HasFDerivAt.fun_sum fun i _ ↦
          ((hFi_diff i q p₂.2).hasGradientAt.hasFDerivAt).const_mul (bump i p₂.1)
      refine hsum.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp [innerSL_apply_apply]
    exact (hasGradientAt_iff_hasFDerivAt.2 hd).gradient
  have hF_grad_cont : Continuous (fun p : H × W ↦
      gradient (fun q' : H ↦ F (q', p.2)) p.1) := by
    have heq : (fun p : H × W ↦ gradient (fun q' : H ↦ F (q', p.2)) p.1) =
        fun p : H × W ↦ ∑ i : Fin (r k), bump i p.2.1 •
          gradient (fun q' : H ↦ Fi i (q', p.2.2)) p.1 := by
      ext p
      exact hF_grad_eq p.1 p.2
    rw [heq]
    have hsum : ∀ (S : Finset (Fin (r k))),
        Continuous (fun p : H × W ↦ ∑ i ∈ S, bump i p.2.1 •
          gradient (fun q' : H ↦ Fi i (q', p.2.2)) p.1) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a t hat ih =>
        have heq' : (fun p : H × W ↦ ∑ i ∈ insert a t, bump i p.2.1 •
              gradient (fun q' : H ↦ Fi i (q', p.2.2)) p.1) =
            fun p : H × W ↦ bump a p.2.1 • gradient (fun q' : H ↦ Fi a (q', p.2.2)) p.1 +
              ∑ i ∈ t, bump i p.2.1 • gradient (fun q' : H ↦ Fi i (q', p.2.2)) p.1 := by
          ext p
          exact Finset.sum_insert hat
        rw [heq']
        exact (((hbump_cont a).comp (continuous_fst.comp continuous_snd)).smul
          ((hFi_grad_cont a).comp
            (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))).add ih
    exact hsum Finset.univ
  have hF_slice : ∀ (q : H) (i : Fin (r k)) (w : BlockSpace m k),
      F (q, ((i.1 : ℝ), w)) = Fi i (q, w) := by
    intro q i w
    dsimp [F]
    rw [Finset.sum_eq_single i]
    · simp [hbump_diag]
    · intro j _ hji
      have hne : i ≠ j := hji.symm
      simp [hbump_diag, hne]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hF_grad_slice : ∀ (q : H) (i : Fin (r k)) (w : BlockSpace m k),
      gradient (fun q' : H ↦ F (q', ((i.1 : ℝ), w))) q =
        gradient (fun q' : H ↦ Fi i (q', w)) q := by
    intro q i w
    rw [hF_grad_eq]
    rw [Finset.sum_eq_single i]
    · simp [hbump_diag]
    · intro j _ hji
      have hne : i ≠ j := hji.symm
      simp [hbump_diag, hne]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hsup_eq : ∀ q : H, sSup ((fun p₂ : W ↦ F (q, p₂)) '' K) =
      psiBlock hr f normK k q.ofLp.1.ofLp.1 q.ofLp.1.ofLp.2 q.ofLp.2 := by
    intro q
    have hne : (Finset.univ : Finset (Fin (r k))).Nonempty :=
      Finset.univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 (hr k))
    refine le_antisymm ?_ ?_
    · refine csSup_le (hK_ne.image _) ?_
      rintro _ ⟨⟨t, w⟩, ⟨⟨i, rfl⟩, hwB⟩, rfl⟩
      dsimp only
      rw [hF_slice]
      have hbdd : BddAbove ((fun w' : BlockSpace m k ↦ Fi i (q, w')) '' blockUnitBall normK k) :=
        ((IsNormOn.isCompact_blockUnitBall hnormK k).image
          ((hFi_cont i).comp (continuous_const.prodMk continuous_id))).bddAbove
      exact (le_csSup hbdd ⟨w, hwB, rfl⟩).trans
        (Finset.le_sup' (fun j ↦ psiBlockItem f normK k j q.ofLp.1.ofLp.1 q.ofLp.1.ofLp.2 q.ofLp.2)
          (Finset.mem_univ i))
    · rw [psiBlock_def, Finset.sup'_le_iff]
      intro i _
      refine csSup_le ((nonempty_blockUnitBall normK k).image _) ?_
      rintro _ ⟨w, hwB, rfl⟩
      dsimp only
      change Fi i (q, w) ≤ _
      rw [← hF_slice q i w]
      have hbdd : BddAbove ((fun p₂ : W ↦ F (q, p₂)) '' K) :=
        (hK_comp.image (hF_cont.comp (continuous_const.prodMk continuous_id))).bddAbove
      exact le_csSup hbdd ⟨((i.1 : ℝ), w), ⟨⟨i, rfl⟩, hwB⟩, rfl⟩
  have hΨ_lip : VariationalAnalysis.IsLocallyLipschitzAt
      (fun q : H ↦ sSup ((fun p₂ : W ↦ F (q, p₂)) '' K)) qBar := by
    obtain ⟨K₀, hK₀, U, hU, hLip⟩ :=
      isLocallyLipschitzAt_psiBlock hr hnormK hf_c1 k ((uBar k, (0 : ℝ)), xBar)
    let proj : H → (BlockSpace m k × ℝ) × DecisionSpace n :=
      fun q ↦ ((q.ofLp.1.ofLp.1, q.ofLp.1.ofLp.2), q.ofLp.2)
    have hproj_cont : Continuous proj :=
      ((continuous_fst.comp (hofLp1_cont.comp (continuous_fst.comp hofLp_cont))).prodMk
        (continuous_snd.comp (hofLp1_cont.comp (continuous_fst.comp hofLp_cont)))).prodMk
        (continuous_snd.comp hofLp_cont)
    refine ⟨K₀, hK₀, proj ⁻¹' U, hproj_cont.continuousAt hU, fun p hp q hq ↦ ?_⟩
    dsimp only
    rw [hsup_eq p, hsup_eq q]
    have hnorm : ‖proj p - proj q‖ ≤ ‖p - q‖ := by
      rw [Prod.norm_def, Prod.norm_def]
      have hsq1 := withLp_prod_norm_sq' (p - q)
      have hsq2 := withLp_prod_norm_sq' (p.ofLp.1 - q.ofLp.1)
      have hsub_of : (p - q).ofLp = p.ofLp - q.ofLp := rfl
      have hsub1_of : (p.ofLp.1 - q.ofLp.1).ofLp = p.ofLp.1.ofLp - q.ofLp.1.ofLp := rfl
      rw [hsub_of, Prod.fst_sub, Prod.snd_sub] at hsq1
      rw [hsub1_of, Prod.fst_sub, Prod.snd_sub] at hsq2
      have h1 : ‖p.ofLp.1.ofLp.1 - q.ofLp.1.ofLp.1‖ ≤ ‖p - q‖ :=
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
          (by linarith [sq_nonneg ‖p.ofLp.1.ofLp.2 - q.ofLp.1.ofLp.2‖,
            sq_nonneg ‖p.ofLp.2 - q.ofLp.2‖])
      have h2 : ‖p.ofLp.1.ofLp.2 - q.ofLp.1.ofLp.2‖ ≤ ‖p - q‖ :=
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
          (by linarith [sq_nonneg ‖p.ofLp.1.ofLp.1 - q.ofLp.1.ofLp.1‖,
            sq_nonneg ‖p.ofLp.2 - q.ofLp.2‖])
      have h3 : ‖p.ofLp.2 - q.ofLp.2‖ ≤ ‖p - q‖ :=
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
          (by linarith [sq_nonneg ‖p.ofLp.1 - q.ofLp.1‖])
      exact max_le (max_le h1 h2) h3
    exact (hLip (proj p) hp (proj q) hq).trans (mul_le_mul_of_nonneg_left hnorm hK₀)
  have hpsi_sup_eq :
      (fun q : H ↦ (psiBlock hr f normK k q.ofLp.1.ofLp.1 q.ofLp.1.ofLp.2 q.ofLp.2 : EReal)) =
        fun q : H ↦ sSup ((fun p₂ : W ↦ (F (q, p₂) : EReal)) '' K) := by
    ext q
    rw [← hsup_eq q]
    refine le_antisymm (le_sSup ?_) (sSup_le ?_)
    · have hcont_q : Continuous (fun p₂ : W ↦ F (q, p₂)) :=
        hF_cont.comp (continuous_const.prodMk continuous_id)
      obtain ⟨p₀, hp₀K, hp₀_max⟩ := hK_comp.exists_isMaxOn hK_ne hcont_q.continuousOn
      have hsup_q : sSup ((fun p₂ : W ↦ F (q, p₂)) '' K) = F (q, p₀) :=
        le_antisymm (csSup_le (hK_ne.image _) (by rintro _ ⟨p₂, hp₂, rfl⟩; exact hp₀_max hp₂))
          (le_csSup (hK_comp.image hcont_q).bddAbove ⟨p₀, hp₀K, rfl⟩)
      rw [hsup_q]
      exact ⟨p₀, hp₀K, rfl⟩
    · rintro _ ⟨p₂, hp₂, rfl⟩
      exact EReal.coe_le_coe_iff.2
        (le_csSup (hK_comp.image (hF_cont.comp (continuous_const.prodMk continuous_id))).bddAbove
          ⟨p₂, hp₂, rfl⟩)
  rw [hpsi_sup_eq] at hv
  have hsub := innerLimitingSubdiff_compact_sup_subset_convexHull
    hK_ne hK_comp hF_cont (fun q p₂ _ ↦ hF_diff q p₂) hF_grad_cont hΨ_lip hv
  rw [mem_convexHull_iff_exists_fintype] at hsub
  obtain ⟨ι, _, lam, pts, hlam_nn, hlam_sum, hpts_mem, hv_eq⟩ := hsub
  have hpts_ex : ∀ α : ι, ∃ (i : Fin (r k)) (w : BlockSpace m k),
      i ∈ activeIndices f uBar xBar k ∧
      w ∈ blockUnitBall normK k ∧
      pts α = gradient (fun q' : H ↦ Fi i (q', w)) qBar := by
    intro α
    obtain ⟨⟨t, w⟩, ⟨⟨i, rfl⟩, hwB⟩, hval_eq, hgrad_eq⟩ := hpts_mem α
    rw [hF_slice, hsup_eq] at hval_eq
    have hi_act : i ∈ activeIndices f uBar xBar k := by
      have h2 : Fi i (qBar, w) = f k i (uBar k) xBar := by
        simp [Fi, qBar]
      simp only [psiBlock_def, psiBlockItem_def, qBar] at hval_eq
      rw [h2] at hval_eq
      simp only [mem_activeIndices_iff]
      intro j
      have hne : (Finset.univ : Finset (Fin (r k))).Nonempty :=
        Finset.univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 (hr k))
      have hitem_j : f k j (uBar k) xBar ≤
          sSup ((fun a : BlockSpace m k ↦ f k j (uBar k + (0 : ℝ) • a) xBar) ''
            blockUnitBall normK k) := by
        have hbdd : BddAbove ((fun a : BlockSpace m k ↦ f k j (uBar k + (0 : ℝ) • a) xBar) ''
            blockUnitBall normK k) := by
          refine ⟨f k j (uBar k) xBar, ?_⟩
          rintro _ ⟨a, _, rfl⟩
          simp
        exact le_csSup hbdd ⟨0, zero_mem_blockUnitBall normK k, by simp⟩
      have hsup_j := hitem_j.trans (Finset.le_sup' (fun j' ↦
        sSup ((fun a : BlockSpace m k ↦ f k j' (uBar k + (0 : ℝ) • a) xBar) ''
          blockUnitBall normK k)) (Finset.mem_univ j))
      exact hsup_j.trans_eq hval_eq.symm
    refine ⟨i, w, hi_act, hwB, ?_⟩
    rw [hgrad_eq, hF_grad_slice]
  choose iPts wPts hiPts_act hwPts_B hpts_grad using hpts_ex
  let yk : Fin (r k) → ℝ := fun i ↦
    ∑ α ∈ Finset.univ.filter (fun α : ι ↦ iPts α = i), lam α
  let wk : Fin (r k) → BlockSpace m k := fun i ↦
    if h : yk i = 0 then 0
    else (yk i)⁻¹ • ∑ α ∈ Finset.univ.filter (fun α : ι ↦ iPts α = i), lam α • wPts α
  refine ⟨yk, wk, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact Finset.sum_nonneg fun α _ ↦ hlam_nn α
  · intro i hi
    have hemp : Finset.univ.filter (fun α : ι ↦ iPts α = i) = ∅ := by
      ext α
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hα
      exact hi (hα ▸ hiPts_act α)
    simp [yk, hemp]
  · have hsub_act : activeIndices f uBar xBar k ⊆ Finset.univ := Finset.subset_univ _
    have hzero_out : ∀ i ∈ (Finset.univ : Finset (Fin (r k))),
        i ∉ activeIndices f uBar xBar k → yk i = 0 := by
      intro i _ hi
      have hemp : Finset.univ.filter (fun α : ι ↦ iPts α = i) = ∅ := by
        ext α
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hα
        exact hi (hα ▸ hiPts_act α)
      simp [yk, hemp]
    rw [Finset.sum_subset hsub_act hzero_out]
    dsimp [yk]
    rw [Finset.sum_fiberwise_of_maps_to (g := iPts) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    exact hlam_sum
  · intro i
    dsimp [wk]
    split_ifs with hy0
    · exact zero_mem_blockUnitBall normK k
    · let S := Finset.univ.filter (fun α : ι ↦ iPts α = i)
      have hy_pos : 0 < yk i :=
        lt_of_le_of_ne (Finset.sum_nonneg fun α _ ↦ hlam_nn α) (Ne.symm hy0)
      have hconv := (convex_blockUnitBall normK k).sum_mem (t := S)
        (w := fun α ↦ (yk i)⁻¹ * lam α) (z := wPts)
        (fun α _ ↦ mul_nonneg (inv_nonneg.2 hy_pos.le) (hlam_nn α))
        (by
          rw [← Finset.mul_sum]
          exact inv_mul_cancel₀ hy0)
        (fun α _ ↦ hwPts_B α)
      have heq : (yk i)⁻¹ • ∑ α ∈ S, lam α • wPts α =
          ∑ α ∈ S, ((yk i)⁻¹ * lam α) • wPts α := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [mul_smul]
      rwa [heq]
  · have hsum_1 : ∀ (S : Finset ι) (G : ι → H),
        (∑ α ∈ S, G α).ofLp.1.ofLp.1 = ∑ α ∈ S, (G α).ofLp.1.ofLp.1 := by
      intro S G
      induction S using Finset.induction_on with
      | empty => simp [WithLp.ofLp_zero]
      | insert a t hat ih =>
        rw [Finset.sum_insert hat, Finset.sum_insert hat, ← ih]
        rfl
    have hv1 : v.ofLp.1.ofLp.1 = ∑ α : ι, lam α • partialGrad1 f k (iPts α) (uBar k) xBar := by
      rw [← hv_eq, hsum_1]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      change lam α • (pts α).ofLp.1.ofLp.1 = _
      rw [hpts_grad α, (hFi_grad_eval (iPts α) (wPts α)).1]
    rw [hv1, ← Finset.sum_fiberwise_of_maps_to (g := iPts) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    have hsub_act : activeIndices f uBar xBar k ⊆ Finset.univ := Finset.subset_univ _
    symm
    rw [Finset.sum_subset hsub_act]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [yk]
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun α hα ↦ ?_
      rw [(Finset.mem_filter.1 hα).2]
    · intro i _ hi
      have hemp : Finset.univ.filter (fun α : ι ↦ iPts α = i) = ∅ := by
        ext α
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hα
        exact hi (hα ▸ hiPts_act α)
      simp [yk, hemp]
  · have hsum_2 : ∀ (S : Finset ι) (G : ι → H),
        (∑ α ∈ S, G α).ofLp.1.ofLp.2 = ∑ α ∈ S, (G α).ofLp.1.ofLp.2 := by
      intro S G
      induction S using Finset.induction_on with
      | empty => simp [WithLp.ofLp_zero]
      | insert a t hat ih =>
        rw [Finset.sum_insert hat, Finset.sum_insert hat, ← ih]
        rfl
    have hv2 : v.ofLp.1.ofLp.2 =
        ∑ α : ι, lam α * ⟪partialGrad1 f k (iPts α) (uBar k) xBar, wPts α⟫_ℝ := by
      rw [← hv_eq, hsum_2]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      change lam α * (pts α).ofLp.1.ofLp.2 = _
      rw [hpts_grad α, (hFi_grad_eval (iPts α) (wPts α)).2]
    rw [hv2, ← Finset.sum_fiberwise_of_maps_to (g := iPts) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    have hsub_act : activeIndices f uBar xBar k ⊆ Finset.univ := Finset.subset_univ _
    symm
    rw [Finset.sum_subset hsub_act]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      let S := Finset.univ.filter (fun α : ι ↦ iPts α = i)
      by_cases hy0 : yk i = 0
      · have hlam0 : ∀ α ∈ S, lam α = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun α _ ↦ hlam_nn α).1 hy0
        rw [hy0, zero_mul]
        symm
        exact Finset.sum_eq_zero fun α hα ↦ by simp [hlam0 α hα]
      · have hw_eq : yk i • wk i = ∑ α ∈ S, lam α • wPts α := by
          dsimp [wk]
          rw [ite_eq_right hy0, smul_smul, mul_inv_cancel₀ hy0, one_smul]
        calc yk i * ⟪partialGrad1 f k i (uBar k) xBar, wk i⟫_ℝ
            = ⟪partialGrad1 f k i (uBar k) xBar, yk i • wk i⟫_ℝ :=
              (real_inner_smul_right _ _ _).symm
          _ = ⟪partialGrad1 f k i (uBar k) xBar, ∑ α ∈ S, lam α • wPts α⟫_ℝ := by
              rw [hw_eq]
          _ = ∑ α ∈ S, lam α * ⟪partialGrad1 f k i (uBar k) xBar, wPts α⟫_ℝ := by
              rw [inner_sum]
              refine Finset.sum_congr rfl fun α _ ↦ ?_
              rw [real_inner_smul_right]
          _ = ∑ α ∈ S, lam α * ⟪partialGrad1 f k (iPts α) (uBar k) xBar, wPts α⟫_ℝ := by
              refine Finset.sum_congr rfl fun α hα ↦ ?_
              rw [(Finset.mem_filter.1 hα).2]
    · intro i _ hi
      have hemp : Finset.univ.filter (fun α : ι ↦ iPts α = i) = ∅ := by
        ext α
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hα
        exact hi (hα ▸ hiPts_act α)
      simp [yk, hemp]

private lemma ereal_coe_finset_sum {α : Type*} (S : Finset α) (φ : α → ℝ) :
    ((∑ i ∈ S, φ i : ℝ) : EReal) = ∑ i ∈ S, (φ i : EReal) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a t hat ih => simp [Finset.sum_insert hat, EReal.coe_add, ih]

private lemma innerLimitingSubdiff_finset_sum_subset {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (S : Finset ι) {g : ι → H → ℝ} {x : H}
    (hg : ∀ i ∈ S, VariationalAnalysis.IsLocallyLipschitzAt (g i) x) :
    VariationalAnalysis.innerLimitingSubdiff (fun z : H ↦ (∑ i ∈ S, g i z : EReal)) x ⊆
      {v : H | ∃ c : ι → H, (∀ i ∈ S, c i ∈ VariationalAnalysis.innerLimitingSubdiff
        (fun z : H ↦ (g i z : EReal)) x) ∧ v = ∑ i ∈ S, c i} := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro v hv
    have hconst : (fun z : H ↦ ∑ i ∈ (∅ : Finset ι), (g i z : EReal)) =
        fun _ : H ↦ ((0 : ℝ) : EReal) := by ext z; simp
    rw [hconst] at hv
    have h0 : v = 0 := by
      have hcl : v ∈ VariationalAnalysis.clarkeGradSubdiff (fun _ : H ↦ (0 : ℝ)) x := by
        rw [VariationalAnalysis.clarkeGradSubdiff_eq_convexHull_innerLimitingSubdiff
          ⟨0, le_rfl, univ, univ_mem, fun _ _ _ _ ↦ by simp⟩]
        exact subset_convexHull ℝ _ hv
      simpa using hcl
    exact ⟨fun _ ↦ 0, by simp, by simp [h0]⟩
  | insert a t hat ih =>
    intro v hv
    have hsum_eq : (fun z : H ↦ ∑ i ∈ insert a t, (g i z : EReal)) =
        fun z : H ↦ (g a z : EReal) + ∑ i ∈ t, (g i z : EReal) := by
      ext z
      exact Finset.sum_insert hat
    rw [hsum_eq] at hv
    have ha_lip := hg a (Finset.mem_insert_self a t)
    have ht_lip : VariationalAnalysis.IsLocallyLipschitzAt (fun z : H ↦ ∑ i ∈ t, g i z) x :=
      isLocallyLipschitzAt_finset_sum t fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hv' : v ∈ VariationalAnalysis.innerLimitingSubdiff
        (fun z : H ↦ (g a z : EReal) + ((∑ i ∈ t, g i z : ℝ) : EReal)) x := by
      convert hv using 2
      ext z
      rw [ereal_coe_finset_sum]
    obtain ⟨va, hva, vt, hvt, hv_eq⟩ :=
      VariationalAnalysis.innerLimitingSubdiff_add_subset_of_isLocallyLipschitzAt ha_lip ht_lip hv'
    have hvt' : vt ∈ VariationalAnalysis.innerLimitingSubdiff
        (fun z : H ↦ ∑ i ∈ t, (g i z : EReal)) x := by
      convert hvt using 2
      ext z
      exact (ereal_coe_finset_sum t (fun i ↦ g i z)).symm
    obtain ⟨ct, hct_mem, hvt_eq⟩ := ih (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)) hvt'
    refine ⟨fun i ↦ if i = a then va else ct i, fun i hi ↦ ?_, ?_⟩
    · rcases Finset.mem_insert.1 hi with rfl | hit
      · simpa using hva
      · have hne : i ≠ a := fun h ↦ hat (h ▸ hit)
        simp only [hne, ite_false]
        exact hct_mem i hit
    · change va + vt = v at hv_eq
      rw [Finset.sum_insert hat, ite_eq_left rfl, ← hv_eq, hvt_eq]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : i ≠ a := fun h ↦ hat (h ▸ hi)
      exact (ite_eq_right fun h ↦ absurd h hne).symm

/-- Exact multiplier representation for subgradients `(g, γ) ∈ ∂p(uBar, 0)` in Theorem 2.1:
there exist a nominal minimizer `xBar ∈ minimizerSet hr f₀ f X uBar` and
multipliers `y k i ≥ 0`, `w k i ∈ blockUnitBall normK k` supported on `activeIndices f uBar xBar k`
with `∑ i ∈ activeIndices f uBar xBar k, y k i = 1` representing `g` and `γ`. -/
theorem exists_multipliers_of_mem_innerLimitingSubdiff_minValueFun
    {s n : ℕ} {m : Fin s → ℕ} {r : Fin s → ℕ}
    (hr : ∀ k : Fin s, 0 < r k)
    {f₀ : DecisionSpace n → ℝ}
    (hf₀ : LocallyLipschitz f₀)
    {f : ∀ k : Fin s, Fin (r k) → BlockSpace m k → DecisionSpace n → ℝ}
    {normK : ∀ k : Fin s, Seminorm ℝ (BlockSpace m k)}
    (hnormK : ∀ k : Fin s, IsNormOn (normK k))
    (hf_c1 : ∀ k : Fin s, ∀ i : Fin (r k), ContDiff ℝ 1 (Function.uncurry (f k i)))
    {X : Set (DecisionSpace n)} (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    (uBar : ParamSpace m) {g : ParamSpace m} {γ : ℝ}
    (hsub : WithLp.toLp 2 (g, γ) ∈ VariationalAnalysis.innerLimitingSubdiff
      (fun z : PerturbSpace m ↦ (minValueFun hr f₀ f X normK z : EReal))
      (WithLp.toLp 2 (uBar, (0 : ℝ)))) :
    ∃ (xBar : DecisionSpace n)
      (w : ∀ k : Fin s, Fin (r k) → BlockSpace m k)
      (y : ∀ k : Fin s, Fin (r k) → ℝ),
      xBar ∈ minimizerSet hr f₀ f X uBar ∧
      (∀ k : Fin s, ∀ i : Fin (r k), 0 ≤ y k i) ∧
      (∀ k : Fin s, ∀ i : Fin (r k), i ∉ activeIndices f uBar xBar k → y k i = 0) ∧
      (∀ k : Fin s, ∑ i ∈ activeIndices f uBar xBar k, y k i = 1) ∧
      (∀ k : Fin s, ∀ i : Fin (r k), w k i ∈ blockUnitBall normK k) ∧
      g = WithLp.toLp 2 (fun k : Fin s ↦
        ∑ i ∈ activeIndices f uBar xBar k, y k i • partialGrad1 f k i (uBar k) xBar) ∧
      γ = ∑ k : Fin s, ∑ i ∈ activeIndices f uBar xBar k,
        y k i * ⟪partialGrad1 f k i (uBar k) xBar, w k i⟫_ℝ := by
  have hf_cont_1 : ∀ k i x, Continuous (fun uk : BlockSpace m k ↦ f k i uk x) := fun k i x ↦
    (hf_c1 k i).continuous.comp (continuous_id.prodMk continuous_const)
  let ψProd : PerturbSpace m × DecisionSpace n → ℝ :=
    fun q ↦ psi hr f₀ f normK q.1.ofLp.1 q.1.ofLp.2 q.2
  have hmin_eq : (fun z : PerturbSpace m ↦ (minValueFun hr f₀ f X normK z : EReal)) =
      fun z : PerturbSpace m ↦ (sInf ((fun x : DecisionSpace n ↦ ψProd (z, x)) '' X) : EReal) := by
    ext z
    have hψ_cont : Continuous (fun x : DecisionSpace n ↦ ψProd (z, x)) :=
      (continuous_psi hr hf₀ hnormK hf_c1).comp (continuous_const.prodMk continuous_id)
    obtain ⟨x₀, hx₀X, hx₀_min⟩ := hX_comp.exists_isMinOn hX_ne hψ_cont.continuousOn
    have hreal : minValueFun hr f₀ f X normK z = ψProd (z, x₀) := by
      refine le_antisymm ?_ ?_
      · refine csInf_le ⟨ψProd (z, x₀), ?_⟩ ⟨x₀, hx₀X, ?_⟩
        · rintro _ ⟨x, hxX, rfl⟩
          exact (robustInnerObj_eq_psi hr f₀ f hnormK hf_cont_1 z.ofLp.1 z.ofLp.2 x).symm ▸
            hx₀_min hxX
        · exact robustInnerObj_eq_psi hr f₀ f hnormK hf_cont_1 z.ofLp.1 z.ofLp.2 x₀
      · refine le_csInf ⟨robustInnerObj hr f₀ f normK z.ofLp.1 z.ofLp.2 x₀, ⟨x₀, hx₀X, rfl⟩⟩ ?_
        rintro _ ⟨x, hxX, rfl⟩
        exact (robustInnerObj_eq_psi hr f₀ f hnormK hf_cont_1 z.ofLp.1 z.ofLp.2 x).symm ▸
          hx₀_min hxX
    have hereal : (sInf ((fun x : DecisionSpace n ↦ ψProd (z, x)) '' X) : EReal) =
        (ψProd (z, x₀) : EReal) := by
      refine le_antisymm (sInf_le ⟨x₀, hx₀X, rfl⟩) (le_sInf ?_)
      rintro _ ⟨x, hxX, rfl⟩
      exact EReal.coe_le_coe_iff.2 (hx₀_min hxX)
    rw [hereal]
    exact congrArg Real.toEReal hreal
  rw [hmin_eq] at hsub
  obtain ⟨xBar, hxBarX, _, hxBar_min, hpair⟩ :=
    exists_isMinOn_and_pair_zero_mem_innerLimitingSubdiff hX_ne hX_comp
      (isLocallyLipschitzAt_psi hr hf₀ hnormK hf_c1) hsub
  have hxBar_M : xBar ∈ minimizerSet hr f₀ f X uBar := by
    refine ⟨hxBarX, fun x hxX ↦ ?_⟩
    have h1 := hxBar_min x hxX
    dsimp [ψProd] at h1
    simpa [psi_zero] using h1
  obtain ⟨η, _, hψ_sub⟩ :=
    exists_mem_innerLimitingNormalCone_of_mem_innerLimitingSubdiff_add_charIndicator_prod
      (isLocallyLipschitzAt_psi hr hf₀ hnormK hf_c1) hX_comp.isClosed hpair
  let HAll := WithLp 2 (PerturbSpace m × DecisionSpace n)
  let qBar : HAll := WithLp.toLp 2 (WithLp.toLp 2 (uBar, (0 : ℝ)), xBar)
  have hofLp_all : Continuous (fun q : HAll ↦ q.ofLp) :=
    ((WithLp.linearEquiv 2 ℝ _).toContinuousLinearEquiv).continuous
  have hofLp_pert : Continuous (fun z : PerturbSpace m ↦ z.ofLp) :=
    ((WithLp.linearEquiv 2 ℝ _).toContinuousLinearEquiv).continuous
  let g₀ : HAll → ℝ := fun q ↦ f₀ q.ofLp.2
  let gk : Fin s → HAll → ℝ := fun k q ↦
    psiBlock hr f normK k (q.ofLp.1.ofLp.1 k) q.ofLp.1.ofLp.2 q.ofLp.2
  have hg₀_lip : VariationalAnalysis.IsLocallyLipschitzAt g₀ qBar := by
    obtain ⟨K, U, hU, hLip⟩ := hf₀ qBar.ofLp.2
    refine ⟨(K : ℝ), K.coe_nonneg, (fun q : HAll ↦ q.ofLp.2) ⁻¹' U,
      (continuous_snd.comp hofLp_all).continuousAt hU, fun p hp q hq ↦ ?_⟩
    have hd := hLip.dist_le_mul p.ofLp.2 hp q.ofLp.2 hq
    rw [Real.dist_eq, dist_eq_norm] at hd
    have hnorm : ‖p.ofLp.2 - q.ofLp.2‖ ≤ ‖p - q‖ := by
      have hsq := withLp_prod_norm_sq' (p - q)
      have hsub_of : (p - q).ofLp = p.ofLp - q.ofLp := rfl
      rw [hsub_of, Prod.fst_sub, Prod.snd_sub] at hsq
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
        (by linarith [sq_nonneg ‖p.ofLp.1 - q.ofLp.1‖])
    exact hd.trans (mul_le_mul_of_nonneg_left hnorm K.coe_nonneg)
  let πk : ∀ k : Fin s, HAll →L[ℝ] WithLp 2 (WithLp 2 (BlockSpace m k × ℝ) × DecisionSpace n) :=
    fun k ↦
      { toFun := fun q ↦
          WithLp.toLp 2 (WithLp.toLp 2 (q.ofLp.1.ofLp.1 k, q.ofLp.1.ofLp.2), q.ofLp.2)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        cont := (((WithLp.linearEquiv 2 ℝ _).symm.toContinuousLinearEquiv).continuous).comp
          ((((WithLp.linearEquiv 2 ℝ _).symm.toContinuousLinearEquiv).continuous.comp
            (((PiLp.continuous_apply 2 (fun j ↦ BlockSpace m j) k).comp
              (continuous_fst.comp (hofLp_pert.comp (continuous_fst.comp hofLp_all)))).prodMk
              (continuous_snd.comp (hofLp_pert.comp (continuous_fst.comp hofLp_all))))).prodMk
            (continuous_snd.comp hofLp_all)) }
  have hgk_lip : ∀ k : Fin s, VariationalAnalysis.IsLocallyLipschitzAt (gk k) qBar := by
    intro k
    obtain ⟨K, hK, U, hU, hLip⟩ :=
      isLocallyLipschitzAt_psiBlock hr hnormK hf_c1 k ((uBar k, (0 : ℝ)), xBar)
    let proj : HAll → (BlockSpace m k × ℝ) × DecisionSpace n :=
      fun q ↦ ((q.ofLp.1.ofLp.1 k, q.ofLp.1.ofLp.2), q.ofLp.2)
    have hproj_cont : Continuous proj :=
      (((PiLp.continuous_apply 2 (fun j ↦ BlockSpace m j) k).comp
        (continuous_fst.comp (hofLp_pert.comp (continuous_fst.comp hofLp_all)))).prodMk
        (continuous_snd.comp (hofLp_pert.comp (continuous_fst.comp hofLp_all)))).prodMk
        (continuous_snd.comp hofLp_all)
    refine ⟨K, hK, proj ⁻¹' U, hproj_cont.continuousAt hU, fun p hp q hq ↦ ?_⟩
    have hnorm : ‖proj p - proj q‖ ≤ ‖p - q‖ := by
      rw [Prod.norm_def, Prod.norm_def]
      have hsq1 := withLp_prod_norm_sq' (p - q)
      have hsq2 := withLp_prod_norm_sq' (p.ofLp.1 - q.ofLp.1)
      have hsub_of : (p - q).ofLp = p.ofLp - q.ofLp := rfl
      have hsub1_of : (p.ofLp.1 - q.ofLp.1).ofLp = p.ofLp.1.ofLp - q.ofLp.1.ofLp := rfl
      rw [hsub_of, Prod.fst_sub, Prod.snd_sub] at hsq1
      rw [hsub1_of, Prod.fst_sub, Prod.snd_sub] at hsq2
      have h1 : ‖p.ofLp.1.ofLp.1 k - q.ofLp.1.ofLp.1 k‖ ≤ ‖p - q‖ :=
        (PiLp.norm_apply_le (p.ofLp.1.ofLp.1 - q.ofLp.1.ofLp.1) k).trans
          ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
            (by linarith [sq_nonneg ‖p.ofLp.1.ofLp.2 - q.ofLp.1.ofLp.2‖,
              sq_nonneg ‖p.ofLp.2 - q.ofLp.2‖]))
      have h2 : ‖p.ofLp.1.ofLp.2 - q.ofLp.1.ofLp.2‖ ≤ ‖p - q‖ :=
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
          (by linarith [sq_nonneg ‖p.ofLp.1.ofLp.1 - q.ofLp.1.ofLp.1‖,
            sq_nonneg ‖p.ofLp.2 - q.ofLp.2‖])
      have h3 : ‖p.ofLp.2 - q.ofLp.2‖ ≤ ‖p - q‖ :=
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
          (by linarith [sq_nonneg ‖p.ofLp.1 - q.ofLp.1‖])
      exact max_le (max_le h1 h2) h3
    exact (hLip (proj p) hp (proj q) hq).trans (mul_le_mul_of_nonneg_left hnorm hK)
  have hsum_lip : VariationalAnalysis.IsLocallyLipschitzAt
      (fun q : HAll ↦ ∑ k : Fin s, gk k q) qBar :=
    isLocallyLipschitzAt_finset_sum Finset.univ fun k _ ↦ hgk_lip k
  have hψ_split : (fun q : HAll ↦ (ψProd q.ofLp : EReal)) =
      fun q : HAll ↦ ((g₀ q + ∑ k : Fin s, gk k q : ℝ) : EReal) := by
    ext q
    simp only [ψProd, psi_def, g₀, gk]
  rw [hψ_split] at hψ_sub
  obtain ⟨v₀, hv₀, vSum, hvSum, hv_tot⟩ :=
    VariationalAnalysis.innerLimitingSubdiff_add_subset_of_isLocallyLipschitzAt
      hg₀_lip hsum_lip hψ_sub
  have hv₀_fst : v₀.ofLp.1 = 0 := by
    let πX : HAll →L[ℝ] DecisionSpace n :=
      { toFun := fun q ↦ q.ofLp.2
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        cont := continuous_snd.comp hofLp_all }
    obtain ⟨K, U, hU, hLip⟩ := hf₀ qBar.ofLp.2
    have hcomp := VariationalAnalysis.innerLimitingSubdiff_comp_subset_of_hasStrictFDerivAt
      (f := f₀) (G := πX)
      ⟨(K : ℝ), K.coe_nonneg, U, hU, fun a ha b hb ↦ by
        simpa [Real.dist_eq, dist_eq_norm] using hLip.dist_le_mul a ha b hb⟩
      πX.hasStrictFDerivAt hv₀
    obtain ⟨ξ₀, _, hξ₀_adj⟩ := hcomp
    refine ext_inner_right ℝ fun z ↦ ?_
    have h1 : ⟪v₀, WithLp.toLp 2 (z, (0 : DecisionSpace n))⟫_ℝ = ⟪v₀.ofLp.1, z⟫_ℝ := by
      rw [WithLp.prod_inner_apply]
      simp
    rw [← h1, ← hξ₀_adj, ContinuousLinearMap.adjoint_inner_left]
    simp [πX]
  have hvSum_fst : vSum.ofLp.1 = WithLp.toLp 2 (g, γ) := by
    have h1 := congrArg (fun q : HAll ↦ q.ofLp.1) hv_tot
    change v₀.ofLp.1 + vSum.ofLp.1 = WithLp.toLp 2 (g, γ) at h1
    rw [hv₀_fst, zero_add] at h1
    exact h1
  have hvSum' : vSum ∈ VariationalAnalysis.innerLimitingSubdiff
      (fun q : HAll ↦ ∑ k : Fin s, (gk k q : EReal)) qBar := by
    convert hvSum using 2
    ext q
    rw [ereal_coe_finset_sum]
  obtain ⟨ck, hck_mem, hvSum_eq⟩ := innerLimitingSubdiff_finset_sum_subset Finset.univ
    (fun k _ ↦ hgk_lip k) hvSum'
  have hpsiBlock_withLp : ∀ k : Fin s,
      VariationalAnalysis.IsLocallyLipschitzAt
        (fun q : WithLp 2 (WithLp 2 (BlockSpace m k × ℝ) × DecisionSpace n) ↦
          psiBlock hr f normK k q.ofLp.1.ofLp.1 q.ofLp.1.ofLp.2 q.ofLp.2)
        (WithLp.toLp 2 (WithLp.toLp 2 (uBar k, (0 : ℝ)), xBar)) := by
    intro k
    let Hk := WithLp 2 (WithLp 2 (BlockSpace m k × ℝ) × DecisionSpace n)
    have hofLp_k : Continuous (fun q : Hk ↦ q.ofLp) :=
      ((WithLp.linearEquiv 2 ℝ _).toContinuousLinearEquiv).continuous
    have hofLp_k1 : Continuous (fun z : WithLp 2 (BlockSpace m k × ℝ) ↦ z.ofLp) :=
      ((WithLp.linearEquiv 2 ℝ _).toContinuousLinearEquiv).continuous
    obtain ⟨K, hK, U, hU, hLip⟩ :=
      isLocallyLipschitzAt_psiBlock hr hnormK hf_c1 k ((uBar k, (0 : ℝ)), xBar)
    let proj : Hk → (BlockSpace m k × ℝ) × DecisionSpace n :=
      fun q ↦ ((q.ofLp.1.ofLp.1, q.ofLp.1.ofLp.2), q.ofLp.2)
    have hproj_cont : Continuous proj :=
      ((continuous_fst.comp (hofLp_k1.comp (continuous_fst.comp hofLp_k))).prodMk
        (continuous_snd.comp (hofLp_k1.comp (continuous_fst.comp hofLp_k)))).prodMk
        (continuous_snd.comp hofLp_k)
    refine ⟨K, hK, proj ⁻¹' U, hproj_cont.continuousAt hU, fun p hp q hq ↦ ?_⟩
    have hnorm : ‖proj p - proj q‖ ≤ ‖p - q‖ := by
      rw [Prod.norm_def, Prod.norm_def]
      have hsq1 := withLp_prod_norm_sq' (p - q)
      have hsq2 := withLp_prod_norm_sq' (p.ofLp.1 - q.ofLp.1)
      have hsub_of : (p - q).ofLp = p.ofLp - q.ofLp := rfl
      have hsub1_of : (p.ofLp.1 - q.ofLp.1).ofLp = p.ofLp.1.ofLp - q.ofLp.1.ofLp := rfl
      rw [hsub_of, Prod.fst_sub, Prod.snd_sub] at hsq1
      rw [hsub1_of, Prod.fst_sub, Prod.snd_sub] at hsq2
      have h1 : ‖p.ofLp.1.ofLp.1 - q.ofLp.1.ofLp.1‖ ≤ ‖p - q‖ :=
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
          (by linarith [sq_nonneg ‖p.ofLp.1.ofLp.2 - q.ofLp.1.ofLp.2‖,
            sq_nonneg ‖p.ofLp.2 - q.ofLp.2‖])
      have h2 : ‖p.ofLp.1.ofLp.2 - q.ofLp.1.ofLp.2‖ ≤ ‖p - q‖ :=
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
          (by linarith [sq_nonneg ‖p.ofLp.1.ofLp.1 - q.ofLp.1.ofLp.1‖,
            sq_nonneg ‖p.ofLp.2 - q.ofLp.2‖])
      have h3 : ‖p.ofLp.2 - q.ofLp.2‖ ≤ ‖p - q‖ :=
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
          (by linarith [sq_nonneg ‖p.ofLp.1 - q.ofLp.1‖])
      exact max_le (max_le h1 h2) h3
    exact (hLip (proj p) hp (proj q) hq).trans (mul_le_mul_of_nonneg_left hnorm hK)
  have hzk_ex : ∀ k : Fin s,
      ∃ zk ∈ VariationalAnalysis.innerLimitingSubdiff
        (fun q : WithLp 2 (WithLp 2 (BlockSpace m k × ℝ) × DecisionSpace n) ↦
          (psiBlock hr f normK k q.ofLp.1.ofLp.1 q.ofLp.1.ofLp.2 q.ofLp.2 : EReal))
        (WithLp.toLp 2 (WithLp.toLp 2 (uBar k, (0 : ℝ)), xBar)),
        ContinuousLinearMap.adjoint (πk k) zk = ck k := by
    intro k
    have hcomp := VariationalAnalysis.innerLimitingSubdiff_comp_subset_of_hasStrictFDerivAt
      (f := fun q : WithLp 2 (WithLp 2 (BlockSpace m k × ℝ) × DecisionSpace n) ↦
        psiBlock hr f normK k q.ofLp.1.ofLp.1 q.ofLp.1.ofLp.2 q.ofLp.2)
      (G := πk k)
      (hpsiBlock_withLp k)
      (πk k).hasStrictFDerivAt (hck_mem k (Finset.mem_univ k))
    obtain ⟨zk, hzk_mem, hzk_adj⟩ := hcomp
    exact ⟨zk, hzk_mem, hzk_adj⟩
  choose zk hzk_mem hzk_adj using hzk_ex
  have hck_comp : ∀ k : Fin s,
      (∀ j : Fin s, (ck k).ofLp.1.ofLp.1 j =
        if h : j = k then h ▸ (zk k).ofLp.1.ofLp.1 else 0) ∧
      (ck k).ofLp.1.ofLp.2 = (zk k).ofLp.1.ofLp.2 := by
    intro k
    constructor
    · intro j
      refine ext_inner_right ℝ fun Δu ↦ ?_
      let qTest : HAll := WithLp.toLp 2
        (WithLp.toLp 2 (WithLp.toLp 2 (Pi.single j Δu), (0 : ℝ)), (0 : DecisionSpace n))
      have h1 : ⟪ck k, qTest⟫_ℝ = ⟪(ck k).ofLp.1.ofLp.1 j, Δu⟫_ℝ := by
        rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
        simp only [qTest, inner_zero_right, add_zero, PiLp.inner_apply]
        rw [Finset.sum_eq_single j]
        · simp
        · intro l _ hlj
          simp [hlj]
        · intro hj
          exact absurd (Finset.mem_univ j) hj
      have h2 : ⟪ck k, qTest⟫_ℝ = ⟪zk k, πk k qTest⟫_ℝ := by
        rw [← hzk_adj k, ContinuousLinearMap.adjoint_inner_left]
      rw [h1] at h2
      rw [h2]
      simp only [πk, qTest, WithLp.prod_inner_apply]
      by_cases hjk : j = k
      · subst hjk
        simp
      · simp [hjk]
    · have h1 : ⟪ck k, WithLp.toLp 2
          (WithLp.toLp 2 ((0 : ParamSpace m), (1 : ℝ)), (0 : DecisionSpace n))⟫_ℝ =
          (ck k).ofLp.1.ofLp.2 := by
        rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
        simp [RCLike.inner_apply, conj_trivial]
      have h2 : ⟪ck k, WithLp.toLp 2
          (WithLp.toLp 2 ((0 : ParamSpace m), (1 : ℝ)), (0 : DecisionSpace n))⟫_ℝ =
          (zk k).ofLp.1.ofLp.2 := by
        rw [← hzk_adj k, ContinuousLinearMap.adjoint_inner_left]
        simp [πk, WithLp.prod_inner_apply, RCLike.inner_apply, conj_trivial]
      linarith
  have hitem_ex : ∀ k : Fin s, ∃ (yk : Fin (r k) → ℝ) (wk : Fin (r k) → BlockSpace m k),
      (∀ i : Fin (r k), 0 ≤ yk i) ∧
      (∀ i : Fin (r k), i ∉ activeIndices f uBar xBar k → yk i = 0) ∧
      (∑ i ∈ activeIndices f uBar xBar k, yk i = 1) ∧
      (∀ i : Fin (r k), wk i ∈ blockUnitBall normK k) ∧
      (zk k).ofLp.1.ofLp.1 = ∑ i ∈ activeIndices f uBar xBar k,
        yk i • partialGrad1 f k i (uBar k) xBar ∧
      (zk k).ofLp.1.ofLp.2 = ∑ i ∈ activeIndices f uBar xBar k,
        yk i * ⟪partialGrad1 f k i (uBar k) xBar, wk i⟫_ℝ := fun k ↦
    exists_block_multipliers_of_mem_innerLimitingSubdiff_psiBlock
      hr hnormK hf_c1 k uBar xBar (hzk_mem k)
  choose y w hy_nn hy_supp hy_sum hw_B hzk_g hzk_γ using hitem_ex
  refine ⟨xBar, w, y, hxBar_M, hy_nn, hy_supp, hy_sum, hw_B, ?_, ?_⟩
  · refine (WithLp.linearEquiv 2 ℝ (∀ k : Fin s, BlockSpace m k)).injective (funext fun j ↦ ?_)
    have hg_j : g.ofLp j = vSum.ofLp.1.ofLp.1.ofLp j := by
      rw [hvSum_fst]
    have hsum_fst_j : ∀ (S : Finset (Fin s)) (F : Fin s → HAll),
        (∑ i ∈ S, F i).ofLp.1.ofLp.1.ofLp j = ∑ i ∈ S, (F i).ofLp.1.ofLp.1.ofLp j := by
      intro S F
      induction S using Finset.induction_on with
      | empty => simp [WithLp.ofLp_zero]
      | insert a t hat ih =>
        rw [Finset.sum_insert hat, Finset.sum_insert hat, ← ih]
        rfl
    change g.ofLp j = ∑ i ∈ activeIndices f uBar xBar j, y j i • partialGrad1 f j i (uBar j) xBar
    rw [hg_j, hvSum_eq, hsum_fst_j]
    simp only [(hck_comp _).1 j]
    rw [Finset.sum_eq_single j]
    · simp only [dite_eq_left, hzk_g j]
    · intro k _ hne
      exact dite_eq_right fun h ↦ absurd h.symm hne
    · intro hnot
      exact absurd (Finset.mem_univ j) hnot
  · have hγ_eq : γ = vSum.ofLp.1.ofLp.2 := by
      rw [hvSum_fst]
    have hsum_snd : ∀ (S : Finset (Fin s)) (F : Fin s → HAll),
        (∑ i ∈ S, F i).ofLp.1.ofLp.2 = ∑ i ∈ S, (F i).ofLp.1.ofLp.2 := by
      intro S F
      induction S using Finset.induction_on with
      | empty => simp [WithLp.ofLp_zero]
      | insert a t hat ih =>
        rw [Finset.sum_insert hat, Finset.sum_insert hat, ← ih]
        rfl
    rw [hγ_eq, hvSum_eq, hsum_snd]
    simp only [(hck_comp _).2, hzk_γ]

end MultiplierCalculus

end Papers.arxiv_2208_09725
