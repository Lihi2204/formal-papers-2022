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

public import Papers.arxiv_2208_09725.ModulusSensitivity

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Parametric Minimization Subdifferential and Indicator Decoupling

Parametric minimization subdifferential calculus over compact feasible sets (Rockafellar–Wets
Theorem 10.13) and quadratic-decoupling sum rules with closed set indicators for `arXiv:2208.09725`
(Section 4).

## Main declarations

- `Papers.arxiv_2208_09725.exists_isMinOn_and_pair_zero_mem_innerLimitingSubdiff`:
  Rockafellar–Wets Theorem 10.13 over a compact set $S$.
- `Papers.arxiv_2208_09725.`
  `exists_add_mem_innerLimitingNormalCone_of_mem_innerLimitingSubdiff_add_charIndicator`:
  quadratic-decoupling sum rule for $g + \iota_S$ with locally Lipschitz $g$ and closed $S$.
- `Papers.arxiv_2208_09725.`
  `exists_mem_innerLimitingNormalCone_of_mem_innerLimitingSubdiff_add_charIndicator_prod`:
  product-space indicator decoupling into $\partial \psi + \{0\} \times N_S$.

## Source correspondence

Anchored to `Royset_elastic_rev_arxiv.tex` (`arXiv:2208.09725`,
Section 4, ):

- Application of Rockafellar–Wets Theorem 10.13 to $p(u, \delta) = \min_{x \in \mathbb{R}^n}
  \phi(u, \delta, x)$: `exists_isMinOn_and_pair_zero_mem_innerLimitingSubdiff`.
- Indicator decoupling into $\partial \psi(\bar u, 0, \bar x) + \{0\}^{m+1} \times N_X(\bar x)$:
  `exists_mem_innerLimitingNormalCone_of_mem_innerLimitingSubdiff_add_charIndicator_prod`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal BigOperators InnerProductSpace

namespace Papers.arxiv_2208_09725

private lemma withLp_prod_norm_sq {A B : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] (q : WithLp 2 (A × B)) :
    ‖q‖ ^ 2 = ‖q.ofLp.1‖ ^ 2 + ‖q.ofLp.2‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    WithLp.prod_inner_apply]

private lemma tendsto_of_dist_lt_inv_succ' {α : Type*} [PseudoMetricSpace α]
    {a b : ℕ → α} {c : α}
    (hab : ∀ k : ℕ, dist (a k) (b k) < ((k : ℝ) + 1)⁻¹)
    (hbc : Tendsto b atTop (𝓝 c)) :
    Tendsto a atTop (𝓝 c) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg)
    (fun k ↦ (dist_triangle (a k) (b k) c).trans (add_le_add (hab k).le le_rfl)) ?_)
  have h0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  simpa using h0.add (tendsto_iff_dist_tendsto_zero.1 hbc)

private lemma hasFDerivAt_hyperboloid' {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {x₀ z₀ : H} {β : ℝ} (hβ : 0 < β) :
    HasFDerivAt (fun z : H ↦ Real.sqrt (‖z - x₀‖ ^ 2 + β ^ 2))
      (innerSL ℝ ((Real.sqrt (‖z₀ - x₀‖ ^ 2 + β ^ 2))⁻¹ • (z₀ - x₀))) z₀ := by
  have hden : 0 < ‖z₀ - x₀‖ ^ 2 + β ^ 2 := by positivity
  refine ((Real.hasDerivAt_sqrt hden.ne').comp_hasFDerivAt z₀
    (((hasStrictFDerivAt_norm_sq (z₀ - x₀)).hasFDerivAt.comp z₀
      ((hasFDerivAt_id z₀).sub_const x₀)).add_const (β ^ 2))).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, smul_apply,
    innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
  ring

private lemma norm_hyperboloid_grad_le_one' {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {x₀ z₀ : H} {β : ℝ} (hβ : 0 < β) :
    ‖(Real.sqrt (‖z₀ - x₀‖ ^ 2 + β ^ 2))⁻¹ • (z₀ - x₀)‖ ≤ 1 := by
  have hθ : 0 < Real.sqrt (‖z₀ - x₀‖ ^ 2 + β ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hθ.le), inv_mul_le_iff₀ hθ, mul_one]
  exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt (by linarith [sq_nonneg β]))

/-- Parametric minimization subdifferential rule over a compact set `X` (Rockafellar–Wets
Theorem 10.13): every limiting subgradient `ζ` of `z ↦ sInf ((fun x ↦ ψ (z, x)) '' X)` at `zBar`
lifts to `(ζ, 0)` in the limiting subdifferential of `(z, x) ↦ ψ (z, x) + ι_{univ ×ˢ X}(z, x)` at
some minimizer `xBar ∈ X`. -/
theorem exists_isMinOn_and_pair_zero_mem_innerLimitingSubdiff {Z X : Type*}
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    {S : Set X} (hS_ne : S.Nonempty) (hS_comp : IsCompact S)
    {ψ : Z × X → ℝ} (hψ : ∀ q : Z × X, VariationalAnalysis.IsLocallyLipschitzAt ψ q)
    {zBar ζ : Z}
    (hζ : ζ ∈ VariationalAnalysis.innerLimitingSubdiff
      (fun z : Z ↦ (sInf ((fun x : X ↦ ψ (z, x)) '' S) : EReal)) zBar) :
    ∃ xBar ∈ S,
      ψ (zBar, xBar) = sInf ((fun x : X ↦ ψ (zBar, x)) '' S) ∧
      (∀ x ∈ S, ψ (zBar, xBar) ≤ ψ (zBar, x)) ∧
      WithLp.toLp 2 (ζ, (0 : X)) ∈ VariationalAnalysis.innerLimitingSubdiff
        (fun q : WithLp 2 (Z × X) ↦
          (ψ q.ofLp : EReal) +
            VariationalAnalysis.charIndicator (WithLp.ofLp ⁻¹' (Set.univ ×ˢ S)) q)
        (WithLp.toLp 2 (zBar, xBar)) := by
  obtain ⟨_, _, zSeq, ζSeq, hζ_mem, hz_lim, _, hζ_lim⟩ :=
    VariationalAnalysis.mem_innerLimitingSubdiff_iff_exists_seq.1 hζ
  have hcont_x : ∀ z : Z, Continuous (fun x : X ↦ ψ (z, x)) := fun z ↦
    (continuous_iff_continuousAt.2 fun q ↦ (hψ q).continuousAt).comp
      (continuous_const.prodMk continuous_id)
  have hcont_ψ : Continuous ψ :=
    continuous_iff_continuousAt.2 fun q ↦ (hψ q).continuousAt
  have hp_cont : Continuous (fun z : Z ↦ sInf ((fun x : X ↦ ψ (z, x)) '' S)) :=
    continuous_iff_continuousAt.2 fun z ↦
      (isLocallyLipschitzAt_sInf_compact hS_ne hS_comp hψ z).continuousAt
  have hex_min : ∀ n : ℕ, ∃ x ∈ S,
      ψ (zSeq n, x) = sInf ((fun y : X ↦ ψ (zSeq n, y)) '' S) ∧
      ∀ y ∈ S, ψ (zSeq n, x) ≤ ψ (zSeq n, y) := by
    intro n
    obtain ⟨x, hxS, hx_min⟩ := hS_comp.exists_isMinOn hS_ne (hcont_x (zSeq n)).continuousOn
    have hval : ψ (zSeq n, x) = sInf ((fun y : X ↦ ψ (zSeq n, y)) '' S) :=
      le_antisymm (le_csInf (hS_ne.image _) (by rintro _ ⟨y, hyS, rfl⟩; exact hx_min hyS))
        (csInf_le (hS_comp.image (hcont_x (zSeq n))).bddBelow ⟨x, hxS, rfl⟩)
    exact ⟨x, hxS, hval, fun y hyS ↦ hx_min hyS⟩
  choose xSeq hxSeq_mem hxSeq_val hxSeq_min using hex_min
  obtain ⟨xBar, hxBarS, φ, hφ_mono, hxBar_lim⟩ := hS_comp.tendsto_subseq hxSeq_mem
  have hzφ_lim : Tendsto (zSeq ∘ φ) atTop (𝓝 zBar) := hz_lim.comp hφ_mono.tendsto_atTop
  have hζφ_lim : Tendsto (ζSeq ∘ φ) atTop (𝓝 ζ) := hζ_lim.comp hφ_mono.tendsto_atTop
  have hψ_lim : Tendsto (fun k ↦ ψ (zSeq (φ k), xSeq (φ k))) atTop (𝓝 (ψ (zBar, xBar))) :=
    (hcont_ψ.tendsto (zBar, xBar)).comp (hzφ_lim.prodMk_nhds hxBar_lim)
  have hp_lim : Tendsto (fun k ↦ sInf ((fun y : X ↦ ψ (zSeq (φ k), y)) '' S))
      atTop (𝓝 (sInf ((fun y : X ↦ ψ (zBar, y)) '' S))) :=
    (hp_cont.tendsto zBar).comp hzφ_lim
  have hψ_lim' : Tendsto (fun k ↦ ψ (zSeq (φ k), xSeq (φ k)))
      atTop (𝓝 (sInf ((fun y : X ↦ ψ (zBar, y)) '' S))) :=
    hp_lim.congr fun k ↦ (hxSeq_val (φ k)).symm
  have hval_bar : ψ (zBar, xBar) = sInf ((fun y : X ↦ ψ (zBar, y)) '' S) :=
    tendsto_nhds_unique hψ_lim hψ_lim'
  let Φ : WithLp 2 (Z × X) → EReal := fun q ↦
    (ψ q.ofLp : EReal) + VariationalAnalysis.charIndicator (WithLp.ofLp ⁻¹' (Set.univ ×ˢ S)) q
  have hΦ_eq : ∀ z : Z, ∀ x ∈ S, Φ (WithLp.toLp 2 (z, x)) = (ψ (z, x) : EReal) := by
    intro z x hxS
    have hmem : WithLp.toLp 2 (z, x) ∈ WithLp.ofLp ⁻¹' (Set.univ ×ˢ S) := ⟨trivial, hxS⟩
    simp [Φ, hmem]
  have hfre : ∀ k : ℕ,
      WithLp.toLp 2 (ζSeq (φ k), (0 : X)) ∈
        VariationalAnalysis.innerFrechetSubdiff Φ (WithLp.toLp 2 (zSeq (φ k), xSeq (φ k))) := by
    intro k
    rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos]
    have hΦk := hΦ_eq (zSeq (φ k)) (xSeq (φ k)) (hxSeq_mem (φ k))
    refine ⟨by rw [hΦk]; exact EReal.coe_ne_bot _, by rw [hΦk]; exact EReal.coe_ne_top _,
      fun ε hε ↦ ?_⟩
    obtain ⟨_, _, hfre_z⟩ :=
      VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos.1 (hζ_mem (φ k))
    obtain ⟨δ, hδ, hball⟩ := hfre_z ε hε
    refine ⟨δ, hδ, fun q hq ↦ ?_⟩
    by_cases hqS : q.ofLp.2 ∈ S
    · have hΦq : Φ q = (ψ q.ofLp : EReal) := by
        have hmem : q ∈ WithLp.ofLp ⁻¹' (Set.univ ×ˢ S) := ⟨trivial, hqS⟩
        simp [Φ, hmem]
      have hnorm_le : ‖q.ofLp.1 - zSeq (φ k)‖ ≤ ‖q - WithLp.toLp 2 (zSeq (φ k), xSeq (φ k))‖ := by
        have hsq := withLp_prod_norm_sq (q - WithLp.toLp 2 (zSeq (φ k), xSeq (φ k)))
        simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub] at hsq
        have hsq' : ‖q.ofLp.1 - zSeq (φ k)‖ ^ 2 ≤
            ‖q - WithLp.toLp 2 (zSeq (φ k), xSeq (φ k))‖ ^ 2 := by
          linarith [sq_nonneg ‖q.ofLp.2 - xSeq (φ k)‖]
        exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq'
      have hsub := hball q.ofLp.1 (hnorm_le.trans_lt hq)
      have hsInf_k : sInf ((fun x : X ↦ (ψ (zSeq (φ k), x) : EReal)) '' S) =
          (ψ (zSeq (φ k), xSeq (φ k)) : EReal) :=
        le_antisymm (sInf_le ⟨xSeq (φ k), hxSeq_mem (φ k), rfl⟩)
          (le_sInf fun _ ⟨x, hxS, hxy⟩ ↦ hxy ▸ EReal.coe_le_coe_iff.2 (hxSeq_min (φ k) x hxS))
      have hsInf_q : sInf ((fun x : X ↦ (ψ (q.ofLp.1, x) : EReal)) '' S) ≤ (ψ q.ofLp : EReal) :=
        sInf_le ⟨q.ofLp.2, hqS, rfl⟩
      rw [hsInf_k, EReal.toReal_coe] at hsub
      have hsub' := hsub.trans hsInf_q
      rw [EReal.coe_le_coe_iff] at hsub'
      rw [hΦq, hΦk, EReal.toReal_coe, EReal.coe_le_coe_iff]
      have hinner : ⟪WithLp.toLp 2 (ζSeq (φ k), (0 : X)),
          q - WithLp.toLp 2 (zSeq (φ k), xSeq (φ k))⟫_ℝ =
          ⟪ζSeq (φ k), q.ofLp.1 - zSeq (φ k)⟫_ℝ := by
        rw [WithLp.prod_inner_apply]
        simp
      rw [hinner]
      nlinarith
    · have hΦq : Φ q = ⊤ := by
        have hnot : q ∉ WithLp.ofLp ⁻¹' (Set.univ ×ˢ S) := fun h ↦ hqS h.2
        simp [Φ, hnot]
      rw [hΦq]
      exact le_top
  have hΦ_bar : (ψ (WithLp.toLp 2 (zBar, xBar)).ofLp : EReal) +
      VariationalAnalysis.charIndicator (WithLp.ofLp ⁻¹' (Set.univ ×ˢ S))
        (WithLp.toLp 2 (zBar, xBar)) = (ψ (zBar, xBar) : EReal) :=
    hΦ_eq zBar xBar hxBarS
  have hemb_cont : Continuous (fun p : Z × X ↦ WithLp.toLp 2 p) :=
    ((WithLp.linearEquiv 2 ℝ (Z × X)).symm.toContinuousLinearEquiv).continuous
  have hq_lim : Tendsto (fun k ↦ WithLp.toLp 2 (zSeq (φ k), xSeq (φ k)))
      atTop (𝓝 (WithLp.toLp 2 (zBar, xBar))) :=
    (hemb_cont.tendsto (zBar, xBar)).comp (hzφ_lim.prodMk_nhds hxBar_lim)
  have hw_lim : Tendsto (fun k ↦ WithLp.toLp 2 (ζSeq (φ k), (0 : X)))
      atTop (𝓝 (WithLp.toLp 2 (ζ, (0 : X)))) :=
    (hemb_cont.tendsto (ζ, (0 : X))).comp (hζφ_lim.prodMk_nhds tendsto_const_nhds)
  have hval_lim : Tendsto (fun k ↦ (Φ (WithLp.toLp 2 (zSeq (φ k), xSeq (φ k)))).toReal)
      atTop (𝓝 (Φ (WithLp.toLp 2 (zBar, xBar))).toReal) := by
    change Tendsto (fun k ↦ (Φ (WithLp.toLp 2 (zSeq (φ k), xSeq (φ k)))).toReal)
      atTop (𝓝 ((ψ (WithLp.toLp 2 (zBar, xBar)).ofLp : EReal) +
        VariationalAnalysis.charIndicator (WithLp.ofLp ⁻¹' (Set.univ ×ˢ S))
          (WithLp.toLp 2 (zBar, xBar))).toReal)
    rw [hΦ_bar, EReal.toReal_coe]
    refine hψ_lim.congr fun k ↦ ?_
    rw [hΦ_eq (zSeq (φ k)) (xSeq (φ k)) (hxSeq_mem (φ k)), EReal.toReal_coe]
  refine ⟨xBar, hxBarS, hval_bar, fun x hxS ↦ ?_,
    VariationalAnalysis.mem_innerLimitingSubdiff_iff_exists_seq.2
      ⟨by rw [hΦ_bar]; exact EReal.coe_ne_bot _,
        by rw [hΦ_bar]; exact EReal.coe_ne_top _,
        _, _, hfre, hq_lim, hval_lim, hw_lim⟩⟩
  rw [hval_bar]
  exact csInf_le (hS_comp.image (hcont_x zBar)).bddBelow ⟨x, hxS, rfl⟩

/-- Quadratic-decoupling sum rule for `g + charIndicator S` on a finite-dimensional real inner
product space `H` when `g` is locally Lipschitz at `qBar` and `S` is closed. -/
theorem exists_add_mem_innerLimitingNormalCone_of_mem_innerLimitingSubdiff_add_charIndicator
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {g : H → ℝ} {S : Set H} {qBar w : H}
    (hg : VariationalAnalysis.IsLocallyLipschitzAt g qBar)
    (hS : IsClosed S)
    (hw : w ∈ VariationalAnalysis.innerLimitingSubdiff
      (fun q : H ↦ (g q : EReal) + VariationalAnalysis.charIndicator S q) qBar) :
    ∃ v₁ v₂ : H,
      v₁ ∈ VariationalAnalysis.innerLimitingSubdiff (fun q : H ↦ (g q : EReal)) qBar ∧
      v₂ ∈ VariationalAnalysis.innerLimitingNormalCone S qBar ∧
      v₁ + v₂ = w := by
  obtain ⟨Kg, hKg, Ug, hUg, hLipg⟩ := hg
  have hg' : VariationalAnalysis.IsLocallyLipschitzAt g qBar := ⟨Kg, hKg, Ug, hUg, hLipg⟩
  obtain ⟨r₀, hr₀, hr₀_ball⟩ := Metric.mem_nhds_iff.1 hUg
  have hLipg_cb : ∀ a ∈ Metric.closedBall qBar (r₀ / 2), ∀ b ∈ Metric.closedBall qBar (r₀ / 2),
      |g a - g b| ≤ Kg * ‖a - b‖ := by
    intro a ha b hb
    have haU : a ∈ Ug := hr₀_ball (Metric.mem_ball.2
      ((Metric.mem_closedBall.1 ha).trans_lt (half_lt_self hr₀)))
    have hbU : b ∈ Ug := hr₀_ball (Metric.mem_ball.2
      ((Metric.mem_closedBall.1 hb).trans_lt (half_lt_self hr₀)))
    exact hLipg a haU b hbU
  obtain ⟨_, _, qSeq, wSeq, hw_mem, hq_lim, _, hw_lim⟩ :=
    VariationalAnalysis.mem_innerLimitingSubdiff_iff_exists_seq.1 hw
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
    (hq_lim.eventually (Metric.ball_mem_nhds qBar (half_pos (half_pos hr₀))))
  have hstep : ∀ n : ℕ, ∃ (a b v₁ v₂ : H),
      dist a (qSeq (n + N₀)) < ((n : ℝ) + 1)⁻¹ ∧
      dist b (qSeq (n + N₀)) < ((n : ℝ) + 1)⁻¹ ∧
      v₁ ∈ VariationalAnalysis.innerFrechetSubdiff (fun q : H ↦ (g q : EReal)) a ∧
      v₂ ∈ VariationalAnalysis.innerFrechetNormalCone S b ∧
      ‖v₁‖ ≤ Kg ∧
      dist (v₁ + v₂) (wSeq (n + N₀)) < 2 * ((n : ℝ) + 1)⁻¹ := by
    intro n
    let u := qSeq (n + N₀)
    let d := wSeq (n + N₀)
    let ε : ℝ := ((n : ℝ) + 1)⁻¹
    have hε : 0 < ε := by positivity
    have hu_mem_S : u ∈ S := by
      have htop := (hw_mem (n + N₀)).2.1
      dsimp only at htop
      by_contra huS
      apply htop
      rw [VariationalAnalysis.charIndicator_of_notMem huS]
      simp
    obtain ⟨_, _, hfre⟩ :=
      VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos.1 (hw_mem (n + N₀))
    obtain ⟨δ₂, hδ₂, hball₂⟩ := hfre ε hε
    let δ : ℝ := min (min (r₀ / 4) ε) (δ₂ / 2)
    have hδ : 0 < δ := lt_min (lt_min (by positivity) hε) (half_pos hδ₂)
    have hδ_le_ε : δ ≤ ε := (min_le_left _ _).trans (min_le_right _ _)
    let ε' : ℝ := δ ^ 2 / (8 * ε)
    have hε' : 0 < ε' := by positivity
    have hcb_sub : Metric.closedBall u δ ⊆ Metric.closedBall qBar (r₀ / 2) := by
      intro x hx
      rw [Metric.mem_closedBall] at hx ⊢
      have hu_dist : dist u qBar < r₀ / 4 := by
        have h := hN₀ (n + N₀) (Nat.le_add_left N₀ n)
        dsimp [u]
        linarith
      have hδ_le : δ ≤ r₀ / 4 := (min_le_left _ _).trans (min_le_left _ _)
      linarith [dist_triangle x u qBar]
    have hfre_S : ∀ y ∈ S ∩ Metric.closedBall u δ,
        g u + ⟪d, y - u⟫_ℝ - ε * ‖y - u‖ ≤ g y := by
      intro y ⟨hyS, hy_cb⟩
      have hy_lt : ‖y - u‖ < δ₂ := by
        have h1 : ‖y - u‖ ≤ δ := by simpa [dist_eq_norm] using Metric.mem_closedBall.1 hy_cb
        exact h1.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ₂))
      have hsub := hball₂ y hy_lt
      have hΦu : (g u : EReal) + VariationalAnalysis.charIndicator S u = (g u : EReal) := by
        simp [hu_mem_S]
      have hΦy : (g y : EReal) + VariationalAnalysis.charIndicator S y = (g y : EReal) := by
        simp [hyS]
      rw [hΦu, hΦy, EReal.toReal_coe, EReal.coe_le_coe_iff] at hsub
      exact hsub
    let C : Set (H × H) := Metric.closedBall u δ ×ˢ (S ∩ Metric.closedBall u δ)
    have hC_comp : IsCompact C :=
      (isCompact_closedBall u δ).prod ((isCompact_closedBall u δ).of_isClosed_subset
        (hS.inter (isCompact_closedBall u δ).isClosed) inter_subset_right)
    have hC_ne : C.Nonempty :=
      ⟨(u, u), Metric.mem_closedBall_self hδ.le, hu_mem_S, Metric.mem_closedBall_self hδ.le⟩
    let θ : H → ℝ := fun y ↦ Real.sqrt (‖y - u‖ ^ 2 + ε' ^ 2)
    let Ψ : ℕ → H × H → ℝ := fun k p ↦
      g p.1 - ⟪d, p.2 - u⟫_ℝ + ε * θ p.2 +
        (((k : ℝ) + 1) / 2) * ‖p.1 - p.2‖ ^ 2 + (1 / 2 : ℝ) * ‖p.1 - u‖ ^ 2
    have hg_cont : ContinuousOn g (Metric.closedBall u δ) := by
      intro a ha
      have ha_in_ball : a ∈ Metric.ball qBar r₀ :=
        Metric.mem_ball.2 ((Metric.mem_closedBall.1 (hcb_sub ha)).trans_lt (half_lt_self hr₀))
      have hUg_a : Ug ∈ 𝓝 a :=
        Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds ha_in_ball) hr₀_ball
      have hlip_a : VariationalAnalysis.IsLocallyLipschitzAt g a := ⟨Kg, hKg, Ug, hUg_a, hLipg⟩
      exact hlip_a.continuousAt.continuousWithinAt
    have hΨ_cont : ∀ k : ℕ, ContinuousOn (Ψ k) C := by
      intro k
      have hc1 : ContinuousOn (fun p : H × H ↦ g p.1) C :=
        hg_cont.comp continuousOn_fst fun _ hp ↦ hp.1
      have hc2 : Continuous (fun p : H × H ↦
          -⟪d, p.2 - u⟫_ℝ + ε * θ p.2 +
            (((k : ℝ) + 1) / 2) * ‖p.1 - p.2‖ ^ 2 + (1 / 2 : ℝ) * ‖p.1 - u‖ ^ 2) := by
        dsimp [θ]
        fun_prop
      exact (hc1.add hc2.continuousOn).congr fun p _ ↦ by dsimp [Ψ]; ring
    choose p hpC hp_min using fun k : ℕ ↦ hC_comp.exists_isMinOn hC_ne (hΨ_cont k)
    have hgap_le : ∀ k : ℕ, ‖(p k).1 - (p k).2‖ ≤ 2 * (Kg + δ) / ((k : ℝ) + 1) := by
      intro k
      have hbb : ((p k).2, (p k).2) ∈ C := ⟨(hpC k).2.2, (hpC k).2⟩
      have hmin := isMinOn_iff.1 (hp_min k) ((p k).2, (p k).2) hbb
      dsimp [Ψ] at hmin
      rw [sub_self, norm_zero] at hmin
      have hgb : |g (p k).2 - g (p k).1| ≤ Kg * ‖(p k).2 - (p k).1‖ :=
        hLipg_cb (p k).2 (hcb_sub (hpC k).2.2) (p k).1 (hcb_sub (hpC k).1)
      rw [norm_sub_rev] at hgb
      have ha_le : ‖(p k).1 - u‖ ≤ δ := by
        simpa [dist_eq_norm] using Metric.mem_closedBall.1 (hpC k).1
      have hb_le : ‖(p k).2 - u‖ ≤ δ := by
        simpa [dist_eq_norm] using Metric.mem_closedBall.1 (hpC k).2.2
      have hsq_diff : ‖(p k).2 - u‖ ^ 2 - ‖(p k).1 - u‖ ^ 2 ≤ 2 * δ * ‖(p k).1 - (p k).2‖ := by
        have h1 : ‖(p k).2 - u‖ - ‖(p k).1 - u‖ ≤ ‖(p k).1 - (p k).2‖ := by
          rw [norm_sub_rev (p k).1 (p k).2]
          have htri := norm_sub_norm_le ((p k).2 - u) ((p k).1 - u)
          rwa [show (p k).2 - u - ((p k).1 - u) = (p k).2 - (p k).1 by abel] at htri
        have hsum_le : ‖(p k).2 - u‖ + ‖(p k).1 - u‖ ≤ 2 * δ := by linarith
        calc ‖(p k).2 - u‖ ^ 2 - ‖(p k).1 - u‖ ^ 2
            = (‖(p k).2 - u‖ - ‖(p k).1 - u‖) * (‖(p k).2 - u‖ + ‖(p k).1 - u‖) := by ring
          _ ≤ ‖(p k).1 - (p k).2‖ * (2 * δ) :=
              mul_le_mul h1 hsum_le (by positivity) (norm_nonneg _)
          _ = 2 * δ * ‖(p k).1 - (p k).2‖ := by ring
      rcases eq_or_ne ((p k).1 - (p k).2) 0 with h0 | hne
      · rw [h0, norm_zero]; positivity
      · have hpos : 0 < ‖(p k).1 - (p k).2‖ := norm_pos_iff.2 hne
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
        have hgb2 := (abs_le.1 hgb).2
        have hquad : (((k : ℝ) + 1) / 2) * ‖(p k).1 - (p k).2‖ ^ 2 ≤
            (Kg + δ) * ‖(p k).1 - (p k).2‖ := by linarith
        have hmul : ‖(p k).1 - (p k).2‖ * ((k : ℝ) + 1) * ‖(p k).1 - (p k).2‖ ≤
            (2 * (Kg + δ)) * ‖(p k).1 - (p k).2‖ := by linarith
        exact le_of_mul_le_mul_right hmul hpos
    have hgap_lim : Tendsto (fun k : ℕ ↦ ‖(p k).1 - (p k).2‖) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ norm_nonneg _) hgap_le
        (by simpa [div_eq_mul_inv, mul_zero] using
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 * (Kg + δ)))
    have ha_sq_le : ∀ k : ℕ,
        (1 / 2 : ℝ) * ‖(p k).1 - u‖ ^ 2 ≤ Kg * ‖(p k).1 - (p k).2‖ + ε * ε' := by
      intro k
      have hmin0 := isMinOn_iff.1 (hp_min k) (u, u)
        ⟨Metric.mem_closedBall_self hδ.le, hu_mem_S, Metric.mem_closedBall_self hδ.le⟩
      dsimp [Ψ, θ] at hmin0
      rw [sub_self, inner_zero_right, norm_zero, zero_pow two_ne_zero, zero_add,
        Real.sqrt_sq hε'.le, sub_zero, mul_zero, add_zero] at hmin0
      simp only [mul_zero, add_zero] at hmin0
      have hfre_b := hfre_S (p k).2 (hpC k).2
      have hgb : |g (p k).2 - g (p k).1| ≤ Kg * ‖(p k).1 - (p k).2‖ := by
        simpa [norm_sub_rev] using
          hLipg_cb (p k).2 (hcb_sub (hpC k).2.2) (p k).1 (hcb_sub (hpC k).1)
      have hθ_ge : ‖(p k).2 - u‖ ≤ Real.sqrt (‖(p k).2 - u‖ ^ 2 + ε' ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
          (Real.sqrt_le_sqrt (by linarith [sq_nonneg ε']))
      have hpen : 0 ≤ (((k : ℝ) + 1) / 2) * ‖(p k).1 - (p k).2‖ ^ 2 := by positivity
      have hgb2 := (abs_le.1 hgb).2
      nlinarith [hε.le]
    have hsq_ev : ∀ᶠ k : ℕ in atTop, ‖(p k).1 - u‖ ^ 2 < (3 * δ / 4) ^ 2 := by
      have hbound_lim : Tendsto (fun k : ℕ ↦ 2 * Kg * ‖(p k).1 - (p k).2‖ + 2 * (ε * ε'))
          atTop (𝓝 (2 * (ε * ε'))) := by
        simpa [mul_assoc, mul_zero] using
          (hgap_lim.const_mul (2 * Kg)).add_const (2 * (ε * ε'))
      have hlt_sq : 2 * (ε * ε') < (3 * δ / 4) ^ 2 := by
        have heq : 2 * (ε * ε') = δ ^ 2 / 4 := by
          dsimp [ε']
          field_simp [hε.ne']
          norm_num
        rw [heq]
        nlinarith [sq_pos_of_pos hδ]
      filter_upwards [hbound_lim.eventually (Iio_mem_nhds hlt_sq)] with k hk
      linarith [ha_sq_le k]
    have ha_ev : ∀ᶠ k : ℕ in atTop, ‖(p k).1 - u‖ < 3 * δ / 4 := by
      filter_upwards [hsq_ev] with k hk
      by_contra hge
      push Not at hge
      have hsq : (3 * δ / 4) ^ 2 ≤ ‖(p k).1 - u‖ ^ 2 :=
        (sq_le_sq₀ (by positivity) (norm_nonneg _)).2 hge
      linarith
    have hb_ev : ∀ᶠ k : ℕ in atTop, ‖(p k).2 - u‖ < δ := by
      filter_upwards [ha_ev, hgap_lim.eventually (Iio_mem_nhds (by positivity : 0 < δ / 4))]
        with k hka hgapk
      have htri : ‖(p k).2 - u‖ ≤ ‖(p k).1 - (p k).2‖ + ‖(p k).1 - u‖ := by
        have h := norm_add_le ((p k).2 - (p k).1) ((p k).1 - u)
        rwa [show (p k).2 - (p k).1 + ((p k).1 - u) = (p k).2 - u by abel,
          norm_sub_rev (p k).2 (p k).1] at h
      linarith
    obtain ⟨k, hk_a, hk_b⟩ := (ha_ev.and hb_ev).exists
    let a := (p k).1
    let b := (p k).2
    let v₁ : H := -(((k : ℝ) + 1) • (a - b) + (a - u))
    have ha_lt_δ : ‖a - u‖ < δ := by linarith
    have ha_ball : a ∈ Metric.ball u δ := Metric.mem_ball.2 (by rwa [dist_eq_norm])
    have hb_ball : b ∈ Metric.ball u δ := Metric.mem_ball.2 (by rwa [dist_eq_norm])
    have hv₁_mem : v₁ ∈ VariationalAnalysis.innerFrechetSubdiff (fun q : H ↦ (g q : EReal)) a := by
      let smoothA : H → ℝ := fun z ↦
        (((k : ℝ) + 1) / 2) * ‖z - b‖ ^ 2 + (1 / 2 : ℝ) * ‖z - u‖ ^ 2
      have ha_loc : IsLocalMin (fun z ↦ g z + smoothA z) a :=
        IsMinOn.isLocalMin (s := Metric.closedBall u δ)
          (fun z hz ↦ by
            have h := isMinOn_iff.1 (hp_min k) (z, b) ⟨hz, (hpC k).2⟩
            dsimp [Ψ, smoothA, a, b] at h ⊢
            linarith)
          (Metric.closedBall_mem_nhds_of_mem ha_ball)
      have hd_smooth : HasFDerivAt smoothA (innerSL ℝ (-v₁)) a := by
        have hd1 : HasFDerivAt (fun z ↦ (((k : ℝ) + 1) / 2) * ‖z - b‖ ^ 2)
            (innerSL ℝ (((k : ℝ) + 1) • (a - b))) a :=
          (((hasStrictFDerivAt_norm_sq (a - b)).hasFDerivAt.comp a
            ((hasFDerivAt_id a).sub_const b)).const_mul (((k : ℝ) + 1) / 2)).congr_fderiv
            (ContinuousLinearMap.ext fun w ↦ by simp; ring)
        have hd2 : HasFDerivAt (fun z ↦ (1 / 2 : ℝ) * ‖z - u‖ ^ 2)
            (innerSL ℝ (a - u)) a :=
          (((hasStrictFDerivAt_norm_sq (a - u)).hasFDerivAt.comp a
            ((hasFDerivAt_id a).sub_const u)).const_mul (1 / 2)).congr_fderiv
            (ContinuousLinearMap.ext fun w ↦ by simp)
        refine (hd1.add hd2).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
        simp only [add_apply, innerSL_apply_apply, v₁, neg_neg, inner_add_left]
      have h0_mem := VariationalAnalysis.zero_mem_frechetSubdiff_of_isLocalMin
        (f := fun z : H ↦ ((g z + smoothA z : ℝ) : EReal))
        (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
        (ha_loc.mono fun z hz ↦ EReal.coe_le_coe_iff.2 hz)
      have hsum_eq : (fun z : H ↦ ((g z + smoothA z : ℝ) : EReal)) =
          (fun z : H ↦ (g z : EReal) + (smoothA z : EReal)) :=
        funext fun z ↦ EReal.coe_add (g z) (smoothA z)
      rw [hsum_eq, VariationalAnalysis.mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt hd_smooth]
        at h0_mem
      rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff]
      simpa [map_neg] using h0_mem
    have hv₁_norm : ‖v₁‖ ≤ Kg := by
      have ha_in_ball : a ∈ Metric.ball qBar r₀ :=
        Metric.mem_ball.2 ((Metric.mem_closedBall.1
          (hcb_sub (Metric.ball_subset_closedBall ha_ball))).trans_lt (half_lt_self hr₀))
      have hUg_a : Ug ∈ 𝓝 a :=
        Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds ha_in_ball) hr₀_ball
      have hlip_a : VariationalAnalysis.IsLocallyLipschitzWithAt Kg g a := ⟨hKg, Ug, hUg_a, hLipg⟩
      have hclarke : v₁ ∈ VariationalAnalysis.clarkeGradSubdiff g a :=
        VariationalAnalysis.frechetSubdiff_coe_subset_clarkeSubdiff g a
          (VariationalAnalysis.mem_innerFrechetSubdiff_iff.1 hv₁_mem)
      exact hlip_a.norm_le_of_mem_clarkeGradSubdiff hclarke
    let gθ : H := (θ b)⁻¹ • (b - u)
    let v₂ : H := d - ε • gθ - ((k : ℝ) + 1) • (b - a)
    have hv₂_mem : v₂ ∈ VariationalAnalysis.innerFrechetNormalCone S b := by
      let smoothB : H → ℝ := fun y ↦
        -⟪d, y - u⟫_ℝ + ε * θ y + (((k : ℝ) + 1) / 2) * ‖a - y‖ ^ 2
      have hb_min : ∀ y ∈ S ∩ Metric.ball u δ, smoothB b ≤ smoothB y := by
        intro y ⟨hyS, hy_lt⟩
        have hy_cb : y ∈ Metric.closedBall u δ := Metric.ball_subset_closedBall hy_lt
        have hmin_y := isMinOn_iff.1 (hp_min k) (a, y) ⟨(hpC k).1, hyS, hy_cb⟩
        dsimp [Ψ, smoothB, a, b] at hmin_y ⊢
        linarith
      have hd_smooth : HasFDerivAt smoothB (innerSL ℝ (-v₂)) b := by
        have hd1 : HasFDerivAt (fun y ↦ -⟪d, y - u⟫_ℝ) (innerSL ℝ (-d)) b :=
          (((innerSL ℝ d).hasFDerivAt.comp b ((hasFDerivAt_id b).sub_const u)).neg).congr_fderiv
            (ContinuousLinearMap.ext fun w ↦ by simp)
        have hd2 : HasFDerivAt (fun y ↦ ε * θ y) (innerSL ℝ (ε • gθ)) b :=
          ((hasFDerivAt_hyperboloid' hε').const_mul ε).congr_fderiv
            (ContinuousLinearMap.ext fun w ↦ by simp [gθ, θ])
        have hd3 : HasFDerivAt (fun y ↦ (((k : ℝ) + 1) / 2) * ‖a - y‖ ^ 2)
            (innerSL ℝ (((k : ℝ) + 1) • (b - a))) b :=
          (((hasStrictFDerivAt_norm_sq (a - b)).hasFDerivAt.comp b
            ((hasFDerivAt_const a b).sub (hasFDerivAt_id b))).const_mul
              (((k : ℝ) + 1) / 2)).congr_fderiv
            (ContinuousLinearMap.ext fun w ↦ by simp; ring)
        refine ((hd1.add hd2).add hd3).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
        simp only [add_apply, innerSL_apply_apply, v₂, inner_sub_left, inner_neg_left]
        ring
      rw [VariationalAnalysis.mem_innerFrechetNormalCone_iff_exists_pos]
      refine ⟨(hpC k).2.1, fun η hη ↦ ?_⟩
      obtain ⟨r₁, hr₁, hball_r₁⟩ := Metric.mem_nhds_iff.1
        (Filter.inter_mem (Metric.isOpen_ball.mem_nhds hb_ball) (hd_smooth.isLittleO.bound hη))
      refine ⟨r₁, hr₁, fun y hyS hy_norm ↦ ?_⟩
      obtain ⟨hy_ball, hy_err⟩ := hball_r₁ (Metric.mem_ball.2 (by rwa [dist_eq_norm]))
      have hmin_y := hb_min y ⟨hyS, hy_ball⟩
      dsimp only [Set.mem_ofPred_eq] at hy_err
      rw [Real.norm_eq_abs, innerSL_apply_apply, inner_neg_left] at hy_err
      linarith [(abs_le.1 hy_err).2]
    have hsum_dist : dist (v₁ + v₂) d < 2 * ε := by
      have heq : v₁ + v₂ - d = -(a - u) - ε • gθ := by
        dsimp [v₁, v₂]
        rw [show b - a = -(a - b) by abel, smul_neg]
        abel
      rw [dist_eq_norm, heq]
      have hgθ_norm : ‖gθ‖ ≤ 1 := norm_hyperboloid_grad_le_one' hε'
      calc ‖-(a - u) - ε • gθ‖
          ≤ ‖-(a - u)‖ + ‖ε • gθ‖ := norm_sub_le _ _
        _ = ‖a - u‖ + ε * ‖gθ‖ := by rw [norm_neg, norm_smul, Real.norm_of_nonneg hε.le]
        _ < δ + ε * 1 := add_lt_add_of_lt_of_le ha_lt_δ (mul_le_mul_of_nonneg_left hgθ_norm hε.le)
        _ ≤ ε + ε := by linarith
        _ = 2 * ε := by ring
    refine ⟨a, b, v₁, v₂, ?_, ?_, hv₁_mem, hv₂_mem, hv₁_norm, hsum_dist⟩
    · rw [dist_eq_norm]
      exact ha_lt_δ.trans_le hδ_le_ε
    · rw [dist_eq_norm]
      exact hk_b.trans_le hδ_le_ε
  choose a b v₁ v₂ ha_dist hb_dist hv₁_mem hv₂_mem hv₁_norm hsum_dist using hstep
  obtain ⟨v₁Bar, _, φ, hφ_mono, hv₁_lim⟩ :=
    (isCompact_closedBall (0 : H) Kg).tendsto_subseq
      (fun n ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hv₁_norm n)
  have hq_tail : Tendsto (fun n ↦ qSeq (n + N₀)) atTop (𝓝 qBar) :=
    hq_lim.comp (tendsto_add_atTop_nat N₀)
  have hw_tail : Tendsto (fun n ↦ wSeq (n + N₀)) atTop (𝓝 w) :=
    hw_lim.comp (tendsto_add_atTop_nat N₀)
  have ha_lim : Tendsto (a ∘ φ) atTop (𝓝 qBar) :=
    (tendsto_of_dist_lt_inv_succ' ha_dist hq_tail).comp hφ_mono.tendsto_atTop
  have hb_lim : Tendsto (b ∘ φ) atTop (𝓝 qBar) :=
    (tendsto_of_dist_lt_inv_succ' hb_dist hq_tail).comp hφ_mono.tendsto_atTop
  have hsum_lim : Tendsto (fun k ↦ v₁ (φ k) + v₂ (φ k)) atTop (𝓝 w) := by
    have h1 : Tendsto (fun n ↦ v₁ n + v₂ n) atTop (𝓝 w) := by
      refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg)
        (fun n ↦ (dist_triangle (v₁ n + v₂ n) (wSeq (n + N₀)) w).trans
          (add_le_add (hsum_dist n).le le_rfl)) ?_)
      have h0 : Tendsto (fun n : ℕ ↦ 2 * ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
        simpa [one_div, mul_zero] using
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
      simpa using h0.add (tendsto_iff_dist_tendsto_zero.1 hw_tail)
    exact h1.comp hφ_mono.tendsto_atTop
  let v₂Bar : H := w - v₁Bar
  have hv₂_lim : Tendsto (v₂ ∘ φ) atTop (𝓝 v₂Bar) := by
    have heq : (v₂ ∘ φ) = fun k ↦ (v₁ (φ k) + v₂ (φ k)) - v₁ (φ k) :=
      funext fun k ↦ by dsimp; abel
    rw [heq]
    simpa [v₂Bar] using hsum_lim.sub hv₁_lim
  have hg_val_lim : Tendsto (fun k ↦ ((g (a (φ k)) : EReal)).toReal)
      atTop (𝓝 ((g qBar : EReal)).toReal) := by
    simpa only [EReal.toReal_coe, Function.comp_def] using
      hg'.continuousAt.tendsto.comp ha_lim
  refine ⟨v₁Bar, v₂Bar,
    VariationalAnalysis.mem_innerLimitingSubdiff_iff_exists_seq.2
      ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, a ∘ φ, v₁ ∘ φ, fun k ↦ hv₁_mem (φ k),
        ha_lim, hg_val_lim, hv₁_lim⟩,
    VariationalAnalysis.mem_innerLimitingNormalCone_iff_exists_seq.2
      ⟨b ∘ φ, v₂ ∘ φ, fun k ↦ (hv₂_mem (φ k)).1, hb_lim, hv₂_lim, fun k ↦ hv₂_mem (φ k)⟩,
    by simp [v₂Bar]⟩

/-- Decoupling a limiting subgradient `(ζ, 0)` of `(z, x) ↦ ψ (z, x) + ι_{univ ×ˢ X}(z, x)`
into `(ζ, -η_X) ∈ ∂ψ(zBar, xBar)` with `η_X ∈ N_X(xBar)` when `X` is closed. -/
theorem exists_mem_innerLimitingNormalCone_of_mem_innerLimitingSubdiff_add_charIndicator_prod
    {Z X : Type*}
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    {ψ : Z × X → ℝ} (hψ : ∀ q : Z × X, VariationalAnalysis.IsLocallyLipschitzAt ψ q)
    {S : Set X} (hS : IsClosed S)
    {zBar ζ : Z} {xBar : X}
    (hw : WithLp.toLp 2 (ζ, (0 : X)) ∈ VariationalAnalysis.innerLimitingSubdiff
      (fun q : WithLp 2 (Z × X) ↦
        (ψ q.ofLp : EReal) +
          VariationalAnalysis.charIndicator (WithLp.ofLp ⁻¹' (Set.univ ×ˢ S)) q)
      (WithLp.toLp 2 (zBar, xBar))) :
    ∃ η : X,
      η ∈ VariationalAnalysis.innerLimitingNormalCone S xBar ∧
      WithLp.toLp 2 (ζ, -η) ∈ VariationalAnalysis.innerLimitingSubdiff
        (fun q : WithLp 2 (Z × X) ↦ (ψ q.ofLp : EReal))
        (WithLp.toLp 2 (zBar, xBar)) := by
  have hg_lip : VariationalAnalysis.IsLocallyLipschitzAt
      (fun q : WithLp 2 (Z × X) ↦ ψ q.ofLp) (WithLp.toLp 2 (zBar, xBar)) := by
    obtain ⟨K, hK, U, hU, hLip⟩ := hψ (zBar, xBar)
    have heq_cont : Continuous (fun q : WithLp 2 (Z × X) ↦ q.ofLp) :=
      ((WithLp.linearEquiv 2 ℝ (Z × X)).toContinuousLinearEquiv).continuous
    refine ⟨K, hK, (fun q : WithLp 2 (Z × X) ↦ q.ofLp) ⁻¹' U,
      heq_cont.continuousAt hU, fun p hp q hq ↦ ?_⟩
    have hnorm : ‖p.ofLp - q.ofLp‖ ≤ ‖p - q‖ := by
      rw [Prod.norm_def]
      have hsq := withLp_prod_norm_sq (p - q)
      simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub] at hsq
      have h1 : ‖p.ofLp.1 - q.ofLp.1‖ ≤ ‖p - q‖ :=
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
          (by linarith [sq_nonneg ‖p.ofLp.2 - q.ofLp.2‖])
      have h2 : ‖p.ofLp.2 - q.ofLp.2‖ ≤ ‖p - q‖ :=
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
          (by linarith [sq_nonneg ‖p.ofLp.1 - q.ofLp.1‖])
      exact max_le h1 h2
    exact (hLip p.ofLp hp q.ofLp hq).trans (mul_le_mul_of_nonneg_left hnorm hK)
  have hS_prod : IsClosed (WithLp.ofLp ⁻¹' (Set.univ ×ˢ S) : Set (WithLp 2 (Z × X))) :=
    (isClosed_univ.prod hS).preimage
      ((WithLp.linearEquiv 2 ℝ (Z × X)).toContinuousLinearEquiv).continuous
  obtain ⟨v₁, v₂, hv₁, hv₂, hsum⟩ :=
    exists_add_mem_innerLimitingNormalCone_of_mem_innerLimitingSubdiff_add_charIndicator
      hg_lip hS_prod hw
  rw [VariationalAnalysis.mem_innerLimitingNormalCone_prodLp_iff,
    VariationalAnalysis.innerLimitingNormalCone_univ, mem_singleton_iff] at hv₂
  have hv₁_eq : v₁ = WithLp.toLp 2 (ζ, -v₂.snd) := by
    refine (WithLp.linearEquiv 2 ℝ (Z × X)).injective (Prod.ext ?_ ?_)
    · have h1 := congrArg (fun q : WithLp 2 (Z × X) ↦ q.ofLp.1) hsum
      simp only [WithLp.ofLp_add, Prod.fst_add] at h1
      change v₁.ofLp.1 + v₂.fst = ζ at h1
      rw [hv₂.1, add_zero] at h1
      exact h1
    · have h2 := congrArg (fun q : WithLp 2 (Z × X) ↦ q.ofLp.2) hsum
      simp only [WithLp.ofLp_add, Prod.snd_add] at h2
      change v₁.ofLp.2 + v₂.snd = 0 at h2
      exact eq_neg_of_add_eq_zero_left h2
  exact ⟨v₂.snd, hv₂.2, hv₁_eq ▸ hv₁⟩

end Papers.arxiv_2208_09725
