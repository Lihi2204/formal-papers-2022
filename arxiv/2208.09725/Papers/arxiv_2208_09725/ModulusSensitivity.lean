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

public import PaperLib.Optimization.VariationalAnalysis.Coderivative
public import Papers.arxiv_2208_09725.EnvelopeCalculus

import TauCeti.Analysis.Convex.Caratheodory

/-!
# Local Lipschitz Regularity and Modulus Bounds for Parametric Min-Value Functions

Local Lipschitz continuity of parametric infima over compact sets, the limiting-subdifferential
upper bound on the local Lipschitz modulus `localLipschitzModulus`, Euclidean norm simplifications
for `sensitivityRadiusBound` and `radiusSensitivityBound`, and the chain-rule reduction for
`radiusMinValueFun` in `arXiv:2208.09725` (Sections 2 and 4).

## Main declarations

- `Papers.arxiv_2208_09725.isLocallyLipschitzAt_sInf_compact`: local Lipschitz continuity of
  `z ↦ sInf ((ψ z) '' X)` when `X` is nonempty and compact and `ψ` is jointly locally Lipschitz.
- `Papers.arxiv_2208_09725.isLocallyLipschitzAt_minValueFun`,
  `Papers.arxiv_2208_09725.isLocallyLipschitzAt_radiusMinValueFun`: local Lipschitz regularity of
  $p(u, \delta)$ and $q(\delta) = p(\bar u, \delta)$.
- `Papers.arxiv_2208_09725.localLipschitzModulus_le_sSup_innerLimitingSubdiff`:
  $\mathrm{lip} f(\bar z) \leq \sup_{w \in \partial f(\bar z)} \|w\|$ for locally Lipschitz
  functions on finite-dimensional real inner product spaces.
- `Papers.arxiv_2208_09725.sensitivityRadiusBound_euclidean`,
  `Papers.arxiv_2208_09725.radiusSensitivityBound_euclidean`: Euclidean-norm simplifications in
  Theorem 2.1 and Corollary 2.2.
- `Papers.arxiv_2208_09725.mem_innerLimitingSubdiff_radiusMinValueFun_zero`: chain-rule
  characterization of $\partial q(0)$ from $\partial p(\bar u, 0)$.

## Source correspondence

Anchored to `Royset_elastic_rev_arxiv.tex` (`arXiv:2208.09725`,
Sections 2 and 4):

- Local Lipschitz continuity and modulus bound of $p(\bar u, 0)$:
  `isLocallyLipschitzAt_minValueFun`, `localLipschitzModulus_le_sSup_innerLimitingSubdiff`,
  `sensitivityRadiusBound_euclidean`.
- Local Lipschitz continuity and modulus bound of $q(0)$:
  `isLocallyLipschitzAt_radiusMinValueFun`,
  `mem_innerLimitingSubdiff_radiusMinValueFun_zero`, `radiusSensitivityBound_euclidean`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal BigOperators InnerProductSpace

namespace Papers.arxiv_2208_09725

/-! ### Local Lipschitz Continuity of Compact Parametric Infima -/

section CompactInfRegularity

/-- If `X` is nonempty and compact and `ψ : Z × X → ℝ` is locally Lipschitz everywhere, then the
parametric infimum `z ↦ sInf ((fun x ↦ ψ (z, x)) '' X)` is locally Lipschitz at every `zBar`. -/
theorem isLocallyLipschitzAt_sInf_compact {Z X : Type*} [SeminormedAddCommGroup Z]
    [SeminormedAddCommGroup X] {S : Set X} (hS_ne : S.Nonempty) (hS_comp : IsCompact S)
    {ψ : Z × X → ℝ} (hψ : ∀ q : Z × X, VariationalAnalysis.IsLocallyLipschitzAt ψ q)
    (zBar : Z) :
    VariationalAnalysis.IsLocallyLipschitzAt
      (fun z : Z ↦ sInf ((fun x : X ↦ ψ (z, x)) '' S)) zBar := by
  classical
  have hcover : ∀ x ∈ S, ∃ (Kx : ℝ) (rx : ℝ), 0 ≤ Kx ∧ 0 < rx ∧
      ∀ z₁ z₂ : Z, ∀ y₁ y₂ : X,
        dist z₁ zBar < rx → dist z₂ zBar < rx → dist y₁ x < rx → dist y₂ x < rx →
        |ψ (z₁, y₁) - ψ (z₂, y₂)| ≤ Kx * ‖(z₁, y₁) - (z₂, y₂)‖ := by
    intro x _
    obtain ⟨Kx, hKx, U, hU, hLip⟩ := hψ (zBar, x)
    obtain ⟨rx, hrx, hball⟩ := Metric.mem_nhds_iff.1 hU
    refine ⟨Kx, rx, hKx, hrx, fun z₁ z₂ y₁ y₂ hz₁ hz₂ hy₁ hy₂ ↦ ?_⟩
    have h1 : (z₁, y₁) ∈ U := hball (Metric.mem_ball.2 (Prod.dist_eq.trans_lt (max_lt hz₁ hy₁)))
    have h2 : (z₂, y₂) ∈ U := hball (Metric.mem_ball.2 (Prod.dist_eq.trans_lt (max_lt hz₂ hy₂)))
    exact hLip (z₁, y₁) h1 (z₂, y₂) h2
  choose Kx rx hKx hrx hball using fun x : S ↦ hcover x.1 x.2
  have hopen : ∀ x : S, IsOpen (Metric.ball x.1 (rx x)) := fun _ ↦ Metric.isOpen_ball
  have hsub : S ⊆ ⋃ x : S, Metric.ball x.1 (rx x) := fun x hx ↦
    mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self (hrx ⟨x, hx⟩)⟩
  obtain ⟨F, hF_cov⟩ := hS_comp.elim_finite_subcover _ hopen hsub
  have hF_ne : F.Nonempty := by
    rcases F.eq_empty_or_nonempty with rfl | hne
    · simpa using hF_cov hS_ne.choose_spec
    · exact hne
  let L : ℝ := F.sup' hF_ne Kx
  let ρ : ℝ := F.inf' hF_ne rx
  have hL : 0 ≤ L := le_trans (hKx hF_ne.choose) (Finset.le_sup' Kx hF_ne.choose_spec)
  have hρ : 0 < ρ := (Finset.lt_inf'_iff hF_ne).2 fun x _ ↦ hrx x
  have hpt : ∀ z₁ ∈ Metric.ball zBar ρ, ∀ z₂ ∈ Metric.ball zBar ρ, ∀ y ∈ S,
      |ψ (z₁, y) - ψ (z₂, y)| ≤ L * ‖z₁ - z₂‖ := by
    intro z₁ hz₁ z₂ hz₂ y hy
    obtain ⟨xj, hxjF, hy_in⟩ := mem_iUnion₂.1 (hF_cov hy)
    have hρj : ρ ≤ rx xj := Finset.inf'_le rx hxjF
    have hLj : Kx xj ≤ L := Finset.le_sup' Kx hxjF
    have hdiff := hball xj z₁ z₂ y y
      ((Metric.mem_ball.1 hz₁).trans_le hρj) ((Metric.mem_ball.1 hz₂).trans_le hρj)
      (Metric.mem_ball.1 hy_in) (Metric.mem_ball.1 hy_in)
    have hnorm : ‖(z₁, y) - (z₂, y)‖ = ‖z₁ - z₂‖ := by
      rw [Prod.norm_def]
      simp
    rw [hnorm] at hdiff
    exact hdiff.trans (mul_le_mul_of_nonneg_right hLj (norm_nonneg _))
  have hcont_x : ∀ z : Z, Continuous (fun y : X ↦ ψ (z, y)) := fun z ↦
    (continuous_iff_continuousAt.2 fun q ↦ (hψ q).continuousAt).comp
      (continuous_const.prodMk continuous_id)
  have h_one_side : ∀ z₁ ∈ Metric.ball zBar ρ, ∀ z₂ ∈ Metric.ball zBar ρ,
      sInf ((fun y : X ↦ ψ (z₁, y)) '' S) - sInf ((fun y : X ↦ ψ (z₂, y)) '' S) ≤
        L * ‖z₁ - z₂‖ := by
    intro z₁ hz₁ z₂ hz₂
    obtain ⟨y₂, hy₂S, hy₂_min⟩ := hS_comp.exists_isMinOn hS_ne (hcont_x z₂).continuousOn
    have hinf₂ : ψ (z₂, y₂) ≤ sInf ((fun y : X ↦ ψ (z₂, y)) '' S) :=
      le_csInf (hS_ne.image _) (by rintro _ ⟨y, hyS, rfl⟩; exact hy₂_min hyS)
    have hinf₁ : sInf ((fun y : X ↦ ψ (z₁, y)) '' S) ≤ ψ (z₁, y₂) :=
      csInf_le (hS_comp.image (hcont_x z₁)).bddBelow ⟨y₂, hy₂S, rfl⟩
    have hd := (abs_le.1 (hpt z₁ hz₁ z₂ hz₂ y₂ hy₂S)).2
    linarith
  refine ⟨L, hL, Metric.ball zBar ρ, Metric.ball_mem_nhds zBar hρ, fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  rw [abs_le]
  refine ⟨?_, h_one_side z₁ hz₁ z₂ hz₂⟩
  have hswap := h_one_side z₂ hz₂ z₁ hz₁
  rw [norm_sub_rev] at hswap
  linarith

/-- The min-value function `minValueFun` is locally Lipschitz everywhere on `PerturbSpace m`. -/
theorem isLocallyLipschitzAt_minValueFun {s n : ℕ} {m : Fin s → ℕ} {r : Fin s → ℕ}
    (hr : ∀ k : Fin s, 0 < r k)
    {f₀ : DecisionSpace n → ℝ}
    (hf₀ : LocallyLipschitz f₀)
    {f : ∀ k : Fin s, Fin (r k) → BlockSpace m k → DecisionSpace n → ℝ}
    {normK : ∀ k : Fin s, Seminorm ℝ (BlockSpace m k)}
    (hnormK : ∀ k : Fin s, IsNormOn (normK k))
    (hf_c1 : ∀ k : Fin s, ∀ i : Fin (r k), ContDiff ℝ 1 (Function.uncurry (f k i)))
    {X : Set (DecisionSpace n)} (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    (zBar : PerturbSpace m) :
    VariationalAnalysis.IsLocallyLipschitzAt (minValueFun hr f₀ f X normK) zBar := by
  have hf_cont_1 : ∀ k i x, Continuous (fun uk : BlockSpace m k ↦ f k i uk x) := fun k i x ↦
    (hf_c1 k i).continuous.comp (continuous_id.prodMk continuous_const)
  have heq : minValueFun hr f₀ f X normK =
      fun z : PerturbSpace m ↦
        sInf ((fun x : DecisionSpace n ↦ psi hr f₀ f normK z.ofLp.1 z.ofLp.2 x) '' X) := by
    ext z
    simp only [minValueFun_def]
    congr 1
    ext y
    simp only [mem_image]
    exact ⟨fun ⟨x, hxX, hx⟩ ↦ ⟨x, hxX,
        (robustInnerObj_eq_psi hr f₀ f hnormK hf_cont_1 z.ofLp.1 z.ofLp.2 x) ▸ hx⟩,
      fun ⟨x, hxX, hx⟩ ↦ ⟨x, hxX,
        (robustInnerObj_eq_psi hr f₀ f hnormK hf_cont_1 z.ofLp.1 z.ofLp.2 x).symm ▸ hx⟩⟩
  rw [heq]
  exact isLocallyLipschitzAt_sInf_compact hX_ne hX_comp
    (isLocallyLipschitzAt_psi hr hf₀ hnormK hf_c1) zBar

/-- The radius-only min-value function `q(δ) = p(uBar, δ)` is locally Lipschitz at every `δ₀`. -/
theorem isLocallyLipschitzAt_radiusMinValueFun {s n : ℕ} {m : Fin s → ℕ} {r : Fin s → ℕ}
    (hr : ∀ k : Fin s, 0 < r k)
    {f₀ : DecisionSpace n → ℝ}
    (hf₀ : LocallyLipschitz f₀)
    {f : ∀ k : Fin s, Fin (r k) → BlockSpace m k → DecisionSpace n → ℝ}
    {normK : ∀ k : Fin s, Seminorm ℝ (BlockSpace m k)}
    (hnormK : ∀ k : Fin s, IsNormOn (normK k))
    (hf_c1 : ∀ k : Fin s, ∀ i : Fin (r k), ContDiff ℝ 1 (Function.uncurry (f k i)))
    {X : Set (DecisionSpace n)} (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    (uBar : ParamSpace m) (δ₀ : ℝ) :
    VariationalAnalysis.IsLocallyLipschitzAt
      (radiusMinValueFun hr f₀ f X normK uBar) δ₀ := by
  let emb : ℝ → PerturbSpace m := fun δ ↦ WithLp.toLp 2 (uBar, δ)
  have hemb_cont : Continuous emb :=
    (((WithLp.linearEquiv 2 ℝ (ParamSpace m × ℝ)).symm.toContinuousLinearEquiv).continuous).comp
      (continuous_const.prodMk continuous_id)
  have hemb_dist : ∀ δ₁ δ₂ : ℝ, ‖emb δ₁ - emb δ₂‖ = |δ₁ - δ₂| := by
    intro δ₁ δ₂
    have hdiff : emb δ₁ - emb δ₂ = WithLp.toLp 2 ((0 : ParamSpace m), δ₁ - δ₂) :=
      (WithLp.linearEquiv 2 ℝ (ParamSpace m × ℝ)).injective
        (Prod.ext (by simp [emb]) (by simp [emb]))
    rw [hdiff]
    have hsq : ‖WithLp.toLp 2 ((0 : ParamSpace m), δ₁ - δ₂)‖ ^ 2 = |δ₁ - δ₂| ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
      simp [sq_abs]
    exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).1 hsq
  obtain ⟨K, hK, U, hU, hLip⟩ :=
    isLocallyLipschitzAt_minValueFun hr hf₀ hnormK hf_c1 hX_ne hX_comp (emb δ₀)
  refine ⟨K, hK, emb ⁻¹' U, hemb_cont.continuousAt hU, fun δ₁ hδ₁ δ₂ hδ₂ ↦ ?_⟩
  have hd := hLip (emb δ₁) hδ₁ (emb δ₂) hδ₂
  rw [hemb_dist] at hd
  rwa [Real.norm_eq_abs]

end CompactInfRegularity

/-! ### Local Lipschitz Modulus Bound via Limiting Subdifferentials -/

section ModulusUpperBound

private lemma tendsto_of_dist_lt_inv_succ {α : Type*} [PseudoMetricSpace α]
    {a b : ℕ → α} {c : α}
    (hab : ∀ k : ℕ, dist (a k) (b k) < ((k : ℝ) + 1)⁻¹)
    (hbc : Tendsto b atTop (𝓝 c)) :
    Tendsto a atTop (𝓝 c) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg)
    (fun k ↦ (dist_triangle (a k) (b k) c).trans (add_le_add (hab k).le le_rfl)) ?_)
  have h0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  simpa using h0.add (tendsto_iff_dist_tendsto_zero.1 hbc)

private lemma mem_innerLimitingSubdiff_of_tendsto {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} {c : ℕ → H} {w : ℕ → H}
    {zBar wBar : H} (hf_cont : ContinuousAt f zBar)
    (hc : Tendsto c atTop (𝓝 zBar))
    (hw_mem : ∀ n : ℕ, w n ∈ VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (f z : EReal)) (c n))
    (hw : Tendsto w atTop (𝓝 wBar)) :
    wBar ∈ VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (f z : EReal)) zBar := by
  have hex : ∀ k : ℕ, ∃ u d : H,
      dist u (c k) < ((k : ℝ) + 1)⁻¹ ∧
      dist (f u) (f (c k)) < ((k : ℝ) + 1)⁻¹ ∧
      d ∈ VariationalAnalysis.innerFrechetSubdiff (fun z ↦ (f z : EReal)) u ∧
      dist d (w k) < ((k : ℝ) + 1)⁻¹ := by
    intro k
    obtain ⟨_, _, uSeq, dSeq, hd_mem, hu_lim, hf_lim, hd_lim⟩ :=
      VariationalAnalysis.mem_innerLimitingSubdiff_iff_exists_seq.1 (hw_mem k)
    have hpos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
    obtain ⟨N, hN1, hN2, hN3⟩ := ((hu_lim.eventually (Metric.ball_mem_nhds (c k) hpos)).and
      ((hf_lim.eventually (Metric.ball_mem_nhds (f (c k)) hpos)).and
        (hd_lim.eventually (Metric.ball_mem_nhds (w k) hpos)))).exists
    exact ⟨uSeq N, dSeq N, Metric.mem_ball.1 hN1, Metric.mem_ball.1 hN2, hd_mem N,
      Metric.mem_ball.1 hN3⟩
  choose u d hu_dist hf_dist hd_mem hd_dist using hex
  refine VariationalAnalysis.mem_innerLimitingSubdiff_iff_exists_seq.2
    ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, u, d, hd_mem,
      tendsto_of_dist_lt_inv_succ hu_dist hc, ?_, tendsto_of_dist_lt_inv_succ hd_dist hw⟩
  simpa only [EReal.toReal_coe] using
    tendsto_of_dist_lt_inv_succ hf_dist (hf_cont.tendsto.comp hc)

/-- For a locally Lipschitz function `f : H → ℝ` on a finite-dimensional real inner product space,
its limiting subdifferential at `zBar` is nonempty. -/
theorem nonempty_innerLimitingSubdiff_of_isLocallyLipschitzAt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {f : H → ℝ} {zBar : H}
    (hf : VariationalAnalysis.IsLocallyLipschitzAt f zBar) :
    (VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (f z : EReal)) zBar).Nonempty := by
  have hne_c : (VariationalAnalysis.clarkeGradSubdiff f zBar).Nonempty :=
    hf.nonempty_clarkeGradSubdiff
  rw [VariationalAnalysis.clarkeGradSubdiff_eq_convexHull_innerLimitingSubdiff hf] at hne_c
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  simp [hemp] at hne_c

/-- For a locally Lipschitz function `f : H → ℝ` on a finite-dimensional real inner product space,
the norms of elements of its limiting subdifferential at `zBar` are bounded above. -/
theorem bddAbove_norm_innerLimitingSubdiff_of_isLocallyLipschitzAt {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {f : H → ℝ} {zBar : H}
    (hf : VariationalAnalysis.IsLocallyLipschitzAt f zBar) :
    BddAbove ((fun w : H ↦ ‖w‖) ''
      VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (f z : EReal)) zBar) := by
  obtain ⟨K, hK, U, hU, hLip⟩ := hf
  have hK' : VariationalAnalysis.IsLocallyLipschitzWithAt K f zBar := ⟨hK, U, hU, hLip⟩
  refine ⟨K, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  have hwc : w ∈ VariationalAnalysis.clarkeGradSubdiff f zBar := by
    rw [VariationalAnalysis.clarkeGradSubdiff_eq_convexHull_innerLimitingSubdiff ⟨K, hK'⟩]
    exact subset_convexHull ℝ _ hw
  exact hK'.norm_le_of_mem_clarkeGradSubdiff hwc

/-- On a finite-dimensional real inner product space, the local Lipschitz modulus of a locally
Lipschitz function `f` at `zBar` is bounded above by the supremum of norms of limiting
subgradients at `zBar`. -/
theorem localLipschitzModulus_le_sSup_innerLimitingSubdiff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {f : H → ℝ} {zBar : H}
    (hf : VariationalAnalysis.IsLocallyLipschitzAt f zBar) :
    localLipschitzModulus f zBar ≤
      sSup ((fun w : H ↦ ‖w‖) ''
        VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (f z : EReal)) zBar) := by
  let limSub := VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (f z : EReal)) zBar
  let B : ℝ := sSup ((fun w : H ↦ ‖w‖) '' limSub)
  obtain ⟨K, hK, U, hU, hLip⟩ := hf
  have hf' : VariationalAnalysis.IsLocallyLipschitzAt f zBar := ⟨K, hK, U, hU, hLip⟩
  obtain ⟨ρ, hρ, hρ_ball⟩ := Metric.mem_nhds_iff.1 hU
  have hlip_ball : ∀ z ∈ Metric.ball zBar ρ,
      VariationalAnalysis.IsLocallyLipschitzWithAt K f z := fun z hz ↦
    ⟨hK, Metric.ball zBar ρ, Metric.isOpen_ball.mem_nhds hz,
      fun y₁ hy₁ y₂ hy₂ ↦ hLip y₁ (hρ_ball hy₁) y₂ (hρ_ball hy₂)⟩
  have hstep : ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), δ ≤ ρ / 2 ∧
      ∀ z₁ ∈ Metric.ball zBar δ, ∀ z₂ ∈ Metric.ball zBar δ, z₁ ≠ z₂ →
        |f z₁ - f z₂| / ‖z₁ - z₂‖ ≤ B + ε := by
    intro ε hε
    by_contra! hno
    choose z₁ hz₁ z₂ hz₂ hne hgt using fun n : ℕ ↦
      hno (min (ρ / 2) (((n : ℝ) + 1)⁻¹)) (lt_min (half_pos hρ) (by positivity))
        (min_le_left _ _)
    have hseg_lip : ∀ n : ℕ, ∀ c ∈ segment ℝ (z₁ n) (z₂ n),
        VariationalAnalysis.IsLocallyLipschitzAt f c := by
      intro n c hc
      have hconv := (convex_ball zBar (min (ρ / 2) (((n : ℝ) + 1)⁻¹))).segment_subset
        (hz₁ n) (hz₂ n) hc
      have hc_ball : c ∈ Metric.ball zBar ρ :=
        Metric.ball_subset_ball ((min_le_left _ _).trans (half_le_self hρ.le)) hconv
      exact (hlip_ball c hc_ball).isLocallyLipschitzAt
    choose c hc_seg v hv_clarke hmvt using fun n : ℕ ↦
      VariationalAnalysis.exists_mem_openSegment_inner_clarkeGradSubdiff_eq (hne n) (hseg_lip n)
    have hc_in : ∀ n : ℕ, c n ∈ Metric.ball zBar (min (ρ / 2) (((n : ℝ) + 1)⁻¹)) := fun n ↦
      (convex_ball zBar (min (ρ / 2) (((n : ℝ) + 1)⁻¹))).openSegment_subset
        (hz₁ n) (hz₂ n) (hc_seg n)
    have hv_gt : ∀ n : ℕ, B + ε < ‖v n‖ := fun n ↦ by
      have hdiff : |f (z₁ n) - f (z₂ n)| ≤ ‖v n‖ * ‖z₁ n - z₂ n‖ := by
        rw [abs_sub_comm, hmvt n]
        exact (abs_real_inner_le_norm (v n) (z₂ n - z₁ n)).trans_eq (by rw [norm_sub_rev])
      have hpos : 0 < ‖z₁ n - z₂ n‖ := norm_sub_pos_iff.2 (hne n)
      have hdiv : |f (z₁ n) - f (z₂ n)| / ‖z₁ n - z₂ n‖ ≤ ‖v n‖ :=
        (div_le_iff₀ hpos).2 hdiff
      exact (hgt n).trans_le hdiv
    have hw_ex : ∀ n : ℕ,
        ∃ w ∈ VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (f z : EReal)) (c n),
          B + ε < ‖w‖ := by
      intro n
      have hvn := hv_clarke n
      rw [VariationalAnalysis.clarkeGradSubdiff_eq_convexHull_innerLimitingSubdiff
        ((hlip_ball (c n) (Metric.ball_subset_ball
          ((min_le_left _ _).trans (half_le_self hρ.le)) (hc_in n))).isLocallyLipschitzAt)] at hvn
      obtain ⟨ι, _, lam, pts, hlam_nn, hlam_sum, hpts_mem, hvn_eq⟩ :=
        mem_convexHull_iff_exists_fintype.1 hvn
      by_contra! hall
      have hle : ‖v n‖ ≤ B + ε := calc
        ‖v n‖ = ‖∑ i : ι, lam i • pts i‖ := by rw [← hvn_eq]
        _ ≤ ∑ i : ι, ‖lam i • pts i‖ := norm_sum_le _ _
        _ = ∑ i : ι, lam i * ‖pts i‖ := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [norm_smul, Real.norm_of_nonneg (hlam_nn i)]
        _ ≤ ∑ i : ι, lam i * (B + ε) :=
            Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left (hall (pts i) (hpts_mem i)) (hlam_nn i)
        _ = (∑ i : ι, lam i) * (B + ε) := (Finset.sum_mul _ _ _).symm
        _ = B + ε := by rw [hlam_sum, one_mul]
      linarith [hv_gt n]
    choose w hw_mem hw_gt using hw_ex
    have hw_bdd : ∀ n : ℕ, w n ∈ Metric.closedBall (0 : H) K := fun n ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hc_ball : c n ∈ Metric.ball zBar ρ :=
        Metric.ball_subset_ball ((min_le_left _ _).trans (half_le_self hρ.le)) (hc_in n)
      have hwc : w n ∈ VariationalAnalysis.clarkeGradSubdiff f (c n) := by
        rw [VariationalAnalysis.clarkeGradSubdiff_eq_convexHull_innerLimitingSubdiff
          (hlip_ball (c n) hc_ball).isLocallyLipschitzAt]
        exact subset_convexHull ℝ _ (hw_mem n)
      exact (hlip_ball (c n) hc_ball).norm_le_of_mem_clarkeGradSubdiff hwc
    obtain ⟨wBar, _, φ, hφ_mono, hwBar_lim⟩ :=
      (isCompact_closedBall (0 : H) K).tendsto_subseq hw_bdd
    have hc_lim : Tendsto c atTop (𝓝 zBar) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
        (by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      exact ((Metric.mem_ball.1 (hc_in n)).trans_le (min_le_right _ _)).le
    have hwBar_mem : wBar ∈ limSub :=
      mem_innerLimitingSubdiff_of_tendsto hf'.continuousAt
        (hc_lim.comp hφ_mono.tendsto_atTop) (fun k ↦ hw_mem (φ k)) hwBar_lim
    have hwBar_le : ‖wBar‖ ≤ B :=
      le_csSup (bddAbove_norm_innerLimitingSubdiff_of_isLocallyLipschitzAt hf')
        ⟨wBar, hwBar_mem, rfl⟩
    have hwBar_ge : B + ε ≤ ‖wBar‖ :=
      ge_of_tendsto' (hwBar_lim.norm) fun k ↦ (hw_gt (φ k)).le
    linarith
  by_cases hnt : Nontrivial H
  · obtain ⟨v₀, hv₀⟩ := exists_ne (0 : H)
    have hnebot : (𝓝 (zBar, zBar) ⊓ Filter.principal {p : H × H | p.1 ≠ p.2}).NeBot := by
      rw [Filter.neBot_iff]
      intro hbot
      have hev : ∀ᶠ p : H × H in 𝓝 (zBar, zBar), p.1 = p.2 := by
        have h1 : {p : H × H | p.1 ≠ p.2}ᶜ ∈ 𝓝 (zBar, zBar) :=
          Filter.inf_principal_eq_bot.1 hbot
        exact Filter.eventually_of_mem h1 fun _ hp ↦ Classical.not_not.1 hp
      have hseq : Tendsto (fun k : ℕ ↦ (zBar + (((k : ℝ) + 1)⁻¹) • v₀, zBar))
          atTop (𝓝 (zBar, zBar)) := by
        have h0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
          simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
        simpa using (tendsto_const_nhds.add (h0.smul_const v₀)).prodMk_nhds tendsto_const_nhds
      obtain ⟨N, hN⟩ := (hseq.eventually hev).exists
      have hsmul : (((N : ℝ) + 1)⁻¹) • v₀ = 0 := sub_eq_zero.1 (by simpa using hN)
      rcases smul_eq_zero.1 hsmul with hinv | hv0'
      · exact absurd hinv (by positivity)
      · exact hv₀ hv0'
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨δ, hδ, _, hδ_bd⟩ := hstep ε hε
    rw [localLipschitzModulus_def]
    have hcobdd : Filter.IsCoboundedUnder (· ≤ ·)
        (𝓝 (zBar, zBar) ⊓ Filter.principal {p : H × H | p.1 ≠ p.2})
        (fun p : H × H ↦ |f p.1 - f p.2| / ‖p.1 - p.2‖) :=
      Filter.IsBoundedUnder.isCoboundedUnder_le
        ⟨0, Filter.eventually_map.2 (Filter.eventually_of_mem Filter.univ_mem fun q _ ↦
          div_nonneg (abs_nonneg _) (norm_nonneg _))⟩
    refine Filter.limsup_le_of_le hcobdd ?_
    have hnhds : Metric.ball zBar δ ×ˢ Metric.ball zBar δ ∈ 𝓝 (zBar, zBar) :=
      prod_mem_nhds (Metric.ball_mem_nhds zBar hδ) (Metric.ball_mem_nhds zBar hδ)
    filter_upwards [Filter.inter_mem_inf hnhds (Filter.mem_principal_self _)]
      with p ⟨hp_ball, hp_ne⟩
    exact hδ_bd p.1 hp_ball.1 p.2 hp_ball.2 hp_ne
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have hemp : {p : H × H | p.1 ≠ p.2} = ∅ :=
      Set.eq_empty_of_forall_notMem fun p hp ↦ hp (Subsingleton.elim p.1 p.2)
    rw [localLipschitzModulus_def, hemp, Filter.principal_empty, inf_bot_eq, Filter.limsup_eq]
    simp only [Filter.eventually_bot, Set.ofPred_true, Real.sInf_univ]
    obtain ⟨w₀, hw₀⟩ := nonempty_innerLimitingSubdiff_of_isLocallyLipschitzAt hf'
    have hbdd : BddAbove ((fun w : H ↦ ‖w‖) '' limSub) :=
      bddAbove_norm_innerLimitingSubdiff_of_isLocallyLipschitzAt hf'
    exact (norm_nonneg w₀).trans (le_csSup hbdd ⟨w₀, hw₀, rfl⟩)

end ModulusUpperBound

/-! ### Euclidean Norm Simplifications and Radius Chain Rule -/

section EuclideanAndRadius

private lemma sSup_const_mul_image {c : ℝ} (hc : 0 ≤ c) {S : Set ℝ}
    (hne : S.Nonempty) (hbdd : BddAbove S) :
    sSup ((fun y : ℝ ↦ c * y) '' S) = c * sSup S := by
  have hbdd' : BddAbove ((fun y : ℝ ↦ c * y) '' S) := by
    obtain ⟨M, hM⟩ := hbdd
    refine ⟨c * M, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact mul_le_mul_of_nonneg_left (hM hy) hc
  refine le_antisymm ?_ ?_
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact mul_le_mul_of_nonneg_left (le_csSup hbdd hy) hc
  · rcases eq_or_lt_of_le hc with rfl | hc_pos
    · obtain ⟨y₀, hy₀⟩ := hne
      simpa using le_csSup hbdd' ⟨y₀, hy₀, rfl⟩
    · rw [← le_div_iff₀' hc_pos]
      refine csSup_le hne fun y hy ↦ ?_
      rw [le_div_iff₀' hc_pos]
      exact le_csSup hbdd' ⟨y, hy, rfl⟩

/-- For the Euclidean norm on `BlockSpace m k`,
`sSup {Real.sqrt (‖g‖^2 + ⟪g, w⟫^2) | ‖w‖ ≤ 1} = Real.sqrt 2 * ‖g‖`. -/
theorem sSup_sqrt_norm_sq_add_inner_sq_euclidean {s : ℕ} {m : Fin s → ℕ} (k : Fin s)
    (g : BlockSpace m k) :
    sSup ((fun w : BlockSpace m k ↦ Real.sqrt (‖g‖ ^ 2 + (⟪g, w⟫_ℝ) ^ 2)) ''
      blockUnitBall (fun _ ↦ normSeminorm ℝ _) k) = Real.sqrt 2 * ‖g‖ := by
  have hupper : ∀ w ∈ blockUnitBall (fun _ ↦ normSeminorm ℝ _) k,
      Real.sqrt (‖g‖ ^ 2 + (⟪g, w⟫_ℝ) ^ 2) ≤ Real.sqrt 2 * ‖g‖ := by
    intro w hw
    rw [mem_blockUnitBall_iff, coe_normSeminorm] at hw
    have hinner : |⟪g, w⟫_ℝ| ≤ ‖g‖ :=
      (abs_real_inner_le_norm g w).trans (mul_le_of_le_one_right (norm_nonneg g) hw)
    have hsq : (⟪g, w⟫_ℝ) ^ 2 ≤ ‖g‖ ^ 2 := by
      nlinarith [sq_abs ⟪g, w⟫_ℝ, abs_nonneg ⟪g, w⟫_ℝ]
    calc Real.sqrt (‖g‖ ^ 2 + (⟪g, w⟫_ℝ) ^ 2)
        ≤ Real.sqrt (2 * ‖g‖ ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = Real.sqrt 2 * Real.sqrt (‖g‖ ^ 2) := Real.sqrt_mul (by norm_num) _
      _ = Real.sqrt 2 * ‖g‖ := by rw [Real.sqrt_sq (norm_nonneg g)]
  have hbdd : BddAbove ((fun w : BlockSpace m k ↦ Real.sqrt (‖g‖ ^ 2 + (⟪g, w⟫_ℝ) ^ 2)) ''
      blockUnitBall (fun _ ↦ normSeminorm ℝ _) k) := by
    refine ⟨Real.sqrt 2 * ‖g‖, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact hupper w hw
  refine le_antisymm (csSup_le ((nonempty_blockUnitBall _ k).image _) fun _ ⟨w, hw, heq⟩ ↦
    heq ▸ hupper w hw) ?_
  by_cases hg : g = 0
  · subst hg
    refine le_csSup hbdd ⟨0, zero_mem_blockUnitBall _ k, by simp⟩
  · have hng : 0 < ‖g‖ := norm_pos_iff.2 hg
    let w₀ : BlockSpace m k := ‖g‖⁻¹ • g
    have hw₀ : w₀ ∈ blockUnitBall (fun _ ↦ normSeminorm ℝ _) k := by
      rw [mem_blockUnitBall_iff, coe_normSeminorm, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 hng.le), inv_mul_cancel₀ hng.ne']
    have hval : Real.sqrt (‖g‖ ^ 2 + (⟪g, w₀⟫_ℝ) ^ 2) = Real.sqrt 2 * ‖g‖ := by
      have hinner : ⟪g, w₀⟫_ℝ = ‖g‖ := by
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [hng.ne']
      rw [hinner]
      calc Real.sqrt (‖g‖ ^ 2 + ‖g‖ ^ 2)
          = Real.sqrt (2 * ‖g‖ ^ 2) := by ring_nf
        _ = Real.sqrt 2 * Real.sqrt (‖g‖ ^ 2) := Real.sqrt_mul (by norm_num) _
        _ = Real.sqrt 2 * ‖g‖ := by rw [Real.sqrt_sq (norm_nonneg g)]
    exact hval ▸ le_csSup hbdd ⟨w₀, hw₀, rfl⟩

/-- For the Euclidean norm on `BlockSpace m k`,
`sSup {|⟪g, w⟫| | ‖w‖ ≤ 1} = ‖g‖`. -/
theorem sSup_abs_inner_euclidean {s : ℕ} {m : Fin s → ℕ} (k : Fin s)
    (g : BlockSpace m k) :
    sSup ((fun w : BlockSpace m k ↦ |⟪g, w⟫_ℝ|) ''
      blockUnitBall (fun _ ↦ normSeminorm ℝ _) k) = ‖g‖ := by
  have hupper : ∀ w ∈ blockUnitBall (fun _ ↦ normSeminorm ℝ _) k, |⟪g, w⟫_ℝ| ≤ ‖g‖ := by
    intro w hw
    rw [mem_blockUnitBall_iff, coe_normSeminorm] at hw
    exact (abs_real_inner_le_norm g w).trans (mul_le_of_le_one_right (norm_nonneg g) hw)
  have hbdd : BddAbove ((fun w : BlockSpace m k ↦ |⟪g, w⟫_ℝ|) ''
      blockUnitBall (fun _ ↦ normSeminorm ℝ _) k) := by
    refine ⟨‖g‖, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact hupper w hw
  refine le_antisymm (csSup_le ((nonempty_blockUnitBall _ k).image _) fun _ ⟨w, hw, heq⟩ ↦
    heq ▸ hupper w hw) ?_
  by_cases hg : g = 0
  · subst hg
    refine le_csSup hbdd ⟨0, zero_mem_blockUnitBall _ k, by simp⟩
  · have hng : 0 < ‖g‖ := norm_pos_iff.2 hg
    let w₀ : BlockSpace m k := ‖g‖⁻¹ • g
    have hw₀ : w₀ ∈ blockUnitBall (fun _ ↦ normSeminorm ℝ _) k := by
      rw [mem_blockUnitBall_iff, coe_normSeminorm, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 hng.le), inv_mul_cancel₀ hng.ne']
    have hval : |⟪g, w₀⟫_ℝ| = ‖g‖ := by
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq,
        show ‖g‖⁻¹ * ‖g‖ ^ 2 = ‖g‖ by field_simp [hng.ne'], abs_of_pos hng]
    exact hval ▸ le_csSup hbdd ⟨w₀, hw₀, rfl⟩

/-- Euclidean-norm simplification of `sensitivityRadiusBound` in Theorem 2.1. -/
theorem sensitivityRadiusBound_euclidean {s n : ℕ} {m : Fin s → ℕ} {r : Fin s → ℕ}
    (hr : ∀ k : Fin s, 0 < r k)
    (f₀ : DecisionSpace n → ℝ)
    (f : ∀ k : Fin s, Fin (r k) → BlockSpace m k → DecisionSpace n → ℝ)
    (X : Set (DecisionSpace n)) (uBar : ParamSpace m) :
    sensitivityRadiusBound hr f₀ f X (fun _ ↦ normSeminorm ℝ _) uBar =
      Real.sqrt 2 * sSup ((fun xBar : DecisionSpace n ↦
        ∑ k : Fin s, ∑ i ∈ activeIndices f uBar xBar k,
          ‖partialGrad1 f k i (uBar k) xBar‖) '' minimizerSet hr f₀ f X uBar) := by
  simp only [sensitivityRadiusBound_def, sSup_sqrt_norm_sq_add_inner_sq_euclidean,
    ← Finset.mul_sum]
  let S : Set ℝ := (fun xBar : DecisionSpace n ↦
    ∑ k : Fin s, ∑ i ∈ activeIndices f uBar xBar k,
      ‖partialGrad1 f k i (uBar k) xBar‖) '' minimizerSet hr f₀ f X uBar
  have himg : ((fun xBar : DecisionSpace n ↦ Real.sqrt 2 * ∑ k : Fin s,
      ∑ i ∈ activeIndices f uBar xBar k,
        ‖partialGrad1 f k i (uBar k) xBar‖) '' minimizerSet hr f₀ f X uBar) =
      (fun y : ℝ ↦ Real.sqrt 2 * y) '' S := by
    ext z
    simp only [mem_image, S]
    exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨_, ⟨x, hx, rfl⟩, h⟩, fun ⟨_, ⟨x, hx, rfl⟩, h⟩ ↦ ⟨x, hx, h⟩⟩
  change sSup ((fun xBar : DecisionSpace n ↦ Real.sqrt 2 * ∑ k : Fin s,
    ∑ i ∈ activeIndices f uBar xBar k,
      ‖partialGrad1 f k i (uBar k) xBar‖) '' minimizerSet hr f₀ f X uBar) = Real.sqrt 2 * sSup S
  rw [himg]
  rcases S.eq_empty_or_nonempty with hS_emp | hS_ne
  · simp [hS_emp]
  · by_cases hS_bdd : BddAbove S
    · exact sSup_const_mul_image (Real.sqrt_nonneg 2) hS_ne hS_bdd
    · have hS_bdd' : ¬ BddAbove ((fun y : ℝ ↦ Real.sqrt 2 * y) '' S) := by
        rintro ⟨M, hM⟩
        refine hS_bdd ⟨M / Real.sqrt 2, ?_⟩
        rintro y hy
        rw [le_div_iff₀' (Real.sqrt_pos.2 (by norm_num))]
        exact hM ⟨y, hy, rfl⟩
      rw [Real.sSup_of_not_bddAbove hS_bdd', Real.sSup_of_not_bddAbove hS_bdd, mul_zero]

/-- Euclidean-norm simplification of `radiusSensitivityBound` in Corollary 2.2. -/
theorem radiusSensitivityBound_euclidean {s n : ℕ} {m : Fin s → ℕ} {r : Fin s → ℕ}
    (hr : ∀ k : Fin s, 0 < r k)
    (f₀ : DecisionSpace n → ℝ)
    (f : ∀ k : Fin s, Fin (r k) → BlockSpace m k → DecisionSpace n → ℝ)
    (X : Set (DecisionSpace n)) (uBar : ParamSpace m) :
    radiusSensitivityBound hr f₀ f X (fun _ ↦ normSeminorm ℝ _) uBar =
      sSup ((fun xBar : DecisionSpace n ↦
        ∑ k : Fin s, ∑ i ∈ activeIndices f uBar xBar k,
          ‖partialGrad1 f k i (uBar k) xBar‖) '' minimizerSet hr f₀ f X uBar) := by
  simp only [radiusSensitivityBound_def, sSup_abs_inner_euclidean]

/-- Limiting subdifferential chain rule for `q(δ) = p(uBar, δ)` at `δ = 0`: every `γ ∈ ∂q(0)`
is the second component of some `(g, γ) ∈ ∂p(uBar, 0)`. -/
theorem mem_innerLimitingSubdiff_radiusMinValueFun_zero {s n : ℕ} {m : Fin s → ℕ} {r : Fin s → ℕ}
    (hr : ∀ k : Fin s, 0 < r k)
    {f₀ : DecisionSpace n → ℝ}
    (hf₀ : LocallyLipschitz f₀)
    {f : ∀ k : Fin s, Fin (r k) → BlockSpace m k → DecisionSpace n → ℝ}
    {normK : ∀ k : Fin s, Seminorm ℝ (BlockSpace m k)}
    (hnormK : ∀ k : Fin s, IsNormOn (normK k))
    (hf_c1 : ∀ k : Fin s, ∀ i : Fin (r k), ContDiff ℝ 1 (Function.uncurry (f k i)))
    {X : Set (DecisionSpace n)} (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    (uBar : ParamSpace m) {γ : ℝ}
    (hγ : γ ∈ VariationalAnalysis.innerLimitingSubdiff
      (fun δ : ℝ ↦ (radiusMinValueFun hr f₀ f X normK uBar δ : EReal)) 0) :
    ∃ w ∈ VariationalAnalysis.innerLimitingSubdiff
      (fun z : PerturbSpace m ↦ (minValueFun hr f₀ f X normK z : EReal))
      (WithLp.toLp 2 (uBar, (0 : ℝ))), w.ofLp.2 = γ := by
  let emb : ℝ → PerturbSpace m := fun δ ↦ WithLp.toLp 2 (uBar, δ)
  let L : ℝ →L[ℝ] PerturbSpace m :=
    ((WithLp.linearEquiv 2 ℝ (ParamSpace m × ℝ)).symm.toContinuousLinearEquiv :
      (ParamSpace m × ℝ) →L[ℝ] PerturbSpace m).comp (ContinuousLinearMap.inr ℝ (ParamSpace m) ℝ)
  have hL_apply : ∀ t : ℝ, L t = WithLp.toLp 2 ((0 : ParamSpace m), t) := fun _ ↦ rfl
  have hemb_deriv : HasStrictFDerivAt emb L 0 := by
    have haff : emb = fun δ : ℝ ↦ WithLp.toLp 2 (uBar, (0 : ℝ)) + L δ := by
      ext δ
      exact (WithLp.linearEquiv 2 ℝ (ParamSpace m × ℝ)).injective
        (Prod.ext (by simp [emb, hL_apply]) (by simp [emb, hL_apply]))
    rw [haff]
    exact (L.hasStrictFDerivAt (x := (0 : ℝ))).const_add (WithLp.toLp 2 (uBar, (0 : ℝ)))
  have hsub := VariationalAnalysis.innerLimitingSubdiff_comp_subset_of_hasStrictFDerivAt
    (isLocallyLipschitzAt_minValueFun hr hf₀ hnormK hf_c1 hX_ne hX_comp (emb 0)) hemb_deriv hγ
  obtain ⟨w, hw_mem, hw_adj⟩ := hsub
  refine ⟨w, hw_mem, ?_⟩
  have hinner : ContinuousLinearMap.adjoint L w = w.ofLp.2 := by
    have h1 : ⟪ContinuousLinearMap.adjoint L w, (1 : ℝ)⟫_ℝ = w.ofLp.2 := by
      rw [ContinuousLinearMap.adjoint_inner_left, hL_apply]
      simp [WithLp.prod_inner_apply]
    simpa [RCLike.inner_apply, conj_trivial] using h1
  exact hinner ▸ hw_adj

end EuclideanAndRadius

end Papers.arxiv_2208_09725
