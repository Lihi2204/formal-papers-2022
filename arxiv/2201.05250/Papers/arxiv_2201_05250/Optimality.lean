module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes O. Royset, "Consistent
   approximations in composite optimization", arXiv:2201.05250,
   https://arxiv.org/abs/2201.05250, DOI: https://doi.org/10.1007/s10107-022-01909-1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_05250.Consistency

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Composite Constraint Qualification and Quadratic-Penalty Multiplier Localization

This module formalizes the composite constraint qualification `(2.2)` and proves the localized
quadratic-penalty approximate multiplier existence theorem underlying Proposition 2.1 of
Johannes O. Royset, *Consistent approximations in composite optimization* (`arXiv:2201.05250`,
Section 2a, lines 140–170):

1. **Composite constraint qualification (`IsCompositeQualifiedAt`)**: horizon-multiplier
   qualification `(2.2)` at `xStar` and automatic satisfaction when `dom h = ℝ^m` or `h` is
   finite-valued above.
2. **Decoupled quadratic-penalty multiplier localization (`exists_approx_composite_multiplier`)**:
   from a local tilted subgradient lower bound on `X`, constructs nearby primal-auxiliary points
   `(x', z')` and multiplier vectors `(y', a, b)` satisfying `y' ∈ ∂h(z')`,
   `a_i ∈ conv ∂f_i(x')`, `b ∈ ∂(charIndicator X)(x')`, and
   `‖∑ i, y'_i • a_i + b - ξ‖ ≤ η + τ`.

## Main declarations

- `Papers.arxiv_2201_05250.IsCompositeQualifiedAt`,
  `Papers.arxiv_2201_05250.isCompositeQualifiedAt_of_dom_eq_univ`,
  `Papers.arxiv_2201_05250.isCompositeQualifiedAt_of_forall_ne_top`.
- `Papers.arxiv_2201_05250.exists_approx_composite_multiplier`.

## Source correspondence

Read against `Royset_consistency_approx_rev.tex`:

- Section 2 (`(2.2)` & proof of Proposition 2.1, lines 140–170): `IsCompositeQualifiedAt`,
  `isCompositeQualifiedAt_of_dom_eq_univ`, `isCompositeQualifiedAt_of_forall_ne_top`,
  `exists_approx_composite_multiplier`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2201_05250

open Filter Set Topology VariationalAnalysis
open scoped NNReal Pointwise InnerProductSpace

/-! ### Composite Constraint Qualification and Quadratic-Penalty Localization -/

section QualificationAndPenalty

variable {n m : ℕ}

/-- Constraint qualification at `xStar` for the composite problem `(X, h, F)`: any horizon
multiplier `y ∈ ∂(charIndicator {z | h z < ⊤})(F xStar)` satisfying
`0 ∈ ∑ i, y_i • conv ∂f_i(xStar) + ∂(charIndicator X)(xStar)` must vanish. -/
def IsCompositeQualifiedAt (X : Set (EuclideanSpace ℝ (Fin n)))
    (h : EuclideanSpace ℝ (Fin m) → EReal)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (xStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ y : EuclideanSpace ℝ (Fin m),
    y ∈ innerLimitingSubdiff (charIndicator {z | h z < ⊤}) (F xStar) →
    0 ∈ {w : EuclideanSpace ℝ (Fin n) |
      ∃ (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin n)),
        (∀ i, a i ∈ convexHull ℝ
          (innerLimitingSubdiff (fun x' ↦ ((F x').ofLp i : EReal)) xStar)) ∧
        b ∈ innerLimitingSubdiff (charIndicator X) xStar ∧
        w = ∑ i, y.ofLp i • a i + b} →
    y = 0

/-- Definitional unfolding of `IsCompositeQualifiedAt`. -/
theorem isCompositeQualifiedAt_def (X : Set (EuclideanSpace ℝ (Fin n)))
    (h : EuclideanSpace ℝ (Fin m) → EReal)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (xStar : EuclideanSpace ℝ (Fin n)) :
    IsCompositeQualifiedAt X h F xStar =
      (∀ y : EuclideanSpace ℝ (Fin m),
        y ∈ innerLimitingSubdiff (charIndicator {z | h z < ⊤}) (F xStar) →
        0 ∈ {w : EuclideanSpace ℝ (Fin n) |
          ∃ (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin n)),
            (∀ i, a i ∈ convexHull ℝ
              (innerLimitingSubdiff (fun x' ↦ ((F x').ofLp i : EReal)) xStar)) ∧
            b ∈ innerLimitingSubdiff (charIndicator X) xStar ∧
            w = ∑ i, y.ofLp i • a i + b} →
        y = 0) := rfl

@[simp, grind =] theorem isCompositeQualifiedAt_iff {X : Set (EuclideanSpace ℝ (Fin n))}
    {h : EuclideanSpace ℝ (Fin m) → EReal}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {xStar : EuclideanSpace ℝ (Fin n)} :
    IsCompositeQualifiedAt X h F xStar ↔
      ∀ y : EuclideanSpace ℝ (Fin m),
        y ∈ innerLimitingSubdiff (charIndicator {z | h z < ⊤}) (F xStar) →
        0 ∈ {w : EuclideanSpace ℝ (Fin n) |
          ∃ (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin n)),
            (∀ i, a i ∈ convexHull ℝ
              (innerLimitingSubdiff (fun x' ↦ ((F x').ofLp i : EReal)) xStar)) ∧
            b ∈ innerLimitingSubdiff (charIndicator X) xStar ∧
            w = ∑ i, y.ofLp i • a i + b} →
        y = 0 := Iff.rfl

/-- When `{z | h z < ⊤} = Set.univ`, `IsCompositeQualifiedAt X h F xStar` holds automatically. -/
theorem isCompositeQualifiedAt_of_dom_eq_univ {X : Set (EuclideanSpace ℝ (Fin n))}
    {h : EuclideanSpace ℝ (Fin m) → EReal}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hdom : {z | h z < ⊤} = Set.univ) (xStar : EuclideanSpace ℝ (Fin n)) :
    IsCompositeQualifiedAt X h F xStar := by
  intro y hy _
  rw [hdom, innerLimitingSubdiff_charIndicator_eq_of_isClosed isClosed_univ,
    innerLimitingNormalCone_univ, mem_singleton_iff] at hy
  exact hy

/-- When `h` is finite-valued above (`∀ z, h z ≠ ⊤`), `IsCompositeQualifiedAt X h F xStar` holds
automatically. -/
theorem isCompositeQualifiedAt_of_forall_ne_top {X : Set (EuclideanSpace ℝ (Fin n))}
    {h : EuclideanSpace ℝ (Fin m) → EReal}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hdom : ∀ z, h z ≠ ⊤) (xStar : EuclideanSpace ℝ (Fin n)) :
    IsCompositeQualifiedAt X h F xStar :=
  isCompositeQualifiedAt_of_dom_eq_univ
    (eq_univ_of_forall fun z ↦ lt_top_iff_ne_top.2 (hdom z)) xStar

private lemma zero_mem_clarkeGradSubdiff_add_innerLimitingNormalCone_of_isLocalMinOn
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {X : Set H} (hX : IsClosed X) {g : H → ℝ} {x' : H} (hx' : x' ∈ X)
    (hg : IsLocallyLipschitzAt g x') (hmin : IsLocalMinOn g X x') :
    (0 : H) ∈ clarkeGradSubdiff g x' + innerLimitingNormalCone X x' := by
  obtain ⟨K, hK0, U, hU, hlip⟩ := hg
  have hmin_nhds : ∀ᶠ y in 𝓝 x', y ∈ X → g x' ≤ g y := eventually_nhdsWithin_iff.1 hmin
  obtain ⟨r₀, hr₀, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hU hmin_nhds)
  let r : ℝ := r₀ / 2; have hr : 0 < r := half_pos hr₀
  let B : Set H := Metric.closedBall x' r
  have hB_sub : B ⊆ Metric.ball x' r₀ := Metric.closedBall_subset_ball (half_lt_self hr₀)
  have hB_cpt : IsCompact B := isCompact_closedBall x' r
  have hXB_cpt : IsCompact (X ∩ B) :=
    hB_cpt.of_isClosed_subset (hX.inter Metric.isClosed_closedBall) inter_subset_right
  have hprod_cpt : IsCompact (B ×ˢ (X ∩ B)) := hB_cpt.prod hXB_cpt
  have hx'_mem : (x', x') ∈ B ×ˢ (X ∩ B) :=
    ⟨Metric.mem_closedBall_self hr.le, hx', Metric.mem_closedBall_self hr.le⟩
  have hg_cont : ContinuousOn g B :=
    (lipschitzOnWith_iff_dist_le_mul.2 fun y hy z hz ↦ by
      simpa [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal K hK0] using
        hlip y (hball (hB_sub hy)).1 z (hball (hB_sub hz)).1 :
          LipschitzOnWith K.toNNReal g B).continuousOn
  have hex_min : ∀ p : ℕ, ∃ q ∈ B ×ˢ (X ∩ B),
      IsMinOn (fun q : H × H ↦ g q.1 + (((p : ℝ) + 1) / 2) * ‖q.1 - q.2‖ ^ 2 +
        (1 / 2) * ‖q.1 - x'‖ ^ 2) (B ×ˢ (X ∩ B)) q := fun p ↦ by
    refine hprod_cpt.exists_isMinOn ⟨(x', x'), hx'_mem⟩ ?_
    refine ((hg_cont.comp continuousOn_fst (fun _ hq ↦ hq.1 :
        MapsTo Prod.fst (B ×ˢ (X ∩ B)) B)).add ?_).add ?_
    · exact continuousOn_const.mul ((continuousOn_fst.sub continuousOn_snd).norm.pow 2)
    · exact continuousOn_const.mul ((continuousOn_fst.sub continuousOn_const).norm.pow 2)
  choose q hqB hq_min using hex_min
  let uSeq : ℕ → H := fun p ↦ (q p).1
  let wSeq : ℕ → H := fun p ↦ (q p).2
  let μSeq : ℕ → ℝ := fun p ↦ (p : ℝ) + 1
  have hineq_p : ∀ p : ℕ, (μSeq p / 2) * ‖uSeq p - wSeq p‖ ^ 2 +
      (1 / 2) * ‖uSeq p - x'‖ ^ 2 ≤ K * ‖uSeq p - wSeq p‖ := fun p ↦ by
    have hm : g (uSeq p) + (μSeq p / 2) * ‖uSeq p - wSeq p‖ ^ 2 + (1 / 2) * ‖uSeq p - x'‖ ^ 2 ≤
        g x' := by simpa [uSeq, wSeq, μSeq] using hq_min p hx'_mem
    have hgw : g x' ≤ g (wSeq p) := (hball (hB_sub (hqB p).2.2)).2 (hqB p).2.1
    have hlip_uw : g (wSeq p) - g (uSeq p) ≤ K * ‖uSeq p - wSeq p‖ := by
      rw [norm_sub_rev]
      exact (le_abs_self _).trans
        (hlip (wSeq p) (hball (hB_sub (hqB p).2.2)).1 (uSeq p) (hball (hB_sub (hqB p).1)).1)
    linarith
  have hmul_bd : ∀ p : ℕ, μSeq p * ‖uSeq p - wSeq p‖ ≤ 2 * K := fun p ↦ by
    rcases eq_or_lt_of_le (norm_nonneg (uSeq p - wSeq p)) with h0 | hpos
    · rw [← h0, mul_zero]; positivity
    · have h1 : (μSeq p / 2 * ‖uSeq p - wSeq p‖) * ‖uSeq p - wSeq p‖ ≤
          K * ‖uSeq p - wSeq p‖ := by
        nlinarith [hineq_p p, sq_nonneg ‖uSeq p - x'‖]
      have h2 := le_of_mul_le_mul_right h1 hpos; linarith
  have hdiff_lim : Tendsto (fun p ↦ ‖uSeq p - wSeq p‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
      (by simpa [zero_mul] using
        (tendsto_const_nhds (x := 2 * K)).mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
    have hμ : 0 < μSeq p := by dsimp [μSeq]; positivity
    have hinv : (1 : ℝ) / μSeq p = ((p : ℝ) + 1)⁻¹ := by dsimp [μSeq]; rw [one_div]
    calc ‖uSeq p - wSeq p‖ = (μSeq p * ‖uSeq p - wSeq p‖) * (1 / μSeq p) := by
          field_simp [hμ.ne']
      _ ≤ 2 * K * ((p : ℝ) + 1)⁻¹ := by
          rw [← hinv]; exact mul_le_mul_of_nonneg_right (hmul_bd p) (by positivity)
  have hu_lim : Tendsto uSeq atTop (𝓝 x') := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq0 : Tendsto (fun p ↦ ‖uSeq p - x'‖ ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun p ↦ ?_)
        (by simpa using hdiff_lim.const_mul (2 * K))
      have hμ_nn : 0 ≤ μSeq p / 2 := by dsimp [μSeq]; positivity
      nlinarith [hineq_p p, mul_nonneg hμ_nn (sq_nonneg ‖uSeq p - wSeq p‖)]
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq0
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun p ↦ Real.sqrt_sq (norm_nonneg _)
  have hw_lim : Tendsto wSeq atTop (𝓝 x') := by
    have hsub : Tendsto (fun p ↦ uSeq p - (uSeq p - wSeq p)) atTop (𝓝 (x' - 0)) :=
      hu_lim.sub (tendsto_zero_iff_norm_tendsto_zero.2 hdiff_lim)
    simpa using hsub
  let nSeq : ℕ → H := fun p ↦ μSeq p • (uSeq p - wSeq p)
  have hn_mem : ∀ p, nSeq p ∈ Metric.closedBall (0 : H) (2 * K) := fun p ↦ by
    have hμ : 0 ≤ μSeq p := by dsimp [μSeq]; positivity
    simp only [Metric.mem_closedBall, dist_zero_right, nSeq, norm_smul, Real.norm_of_nonneg hμ]
    exact hmul_bd p
  obtain ⟨n₀, _, ψ, hψ, hn_lim⟩ := (isCompact_closedBall (0 : H) (2 * K)).tendsto_subseq hn_mem
  obtain ⟨J, hJ⟩ := eventually_atTop.1
    (((hu_lim.comp hψ.tendsto_atTop).eventually (Metric.ball_mem_nhds x' (half_pos hr))).and
      ((hw_lim.comp hψ.tendsto_atTop).eventually (Metric.ball_mem_nhds x' (half_pos hr))))
  have hn_normal : ∀ j, nSeq (ψ (j + J)) ∈ innerFrechetNormalCone X (wSeq (ψ (j + J))) := fun j ↦ by
    let p := ψ (j + J)
    have hwb : wSeq p ∈ Metric.ball x' (r / 2) := (hJ (j + J) (Nat.le_add_left J j)).2
    have hmin_w : ∀ y ∈ X ∩ B, ‖uSeq p - wSeq p‖ ≤ ‖uSeq p - y‖ := fun y hy ↦ by
      have hm := hq_min p (⟨(hqB p).1, hy⟩ : (uSeq p, y) ∈ B ×ˢ (X ∩ B))
      change g (uSeq p) + (((p : ℝ) + 1) / 2) * ‖uSeq p - wSeq p‖ ^ 2 +
          (1 / 2) * ‖uSeq p - x'‖ ^ 2 ≤
        g (uSeq p) + (((p : ℝ) + 1) / 2) * ‖uSeq p - y‖ ^ 2 + (1 / 2) * ‖uSeq p - x'‖ ^ 2 at hm
      have hμ_pos : 0 < ((p : ℝ) + 1) / 2 := by positivity
      have hsq : ‖uSeq p - wSeq p‖ ^ 2 ≤ ‖uSeq p - y‖ ^ 2 := by nlinarith
      nlinarith [norm_nonneg (uSeq p - wSeq p), norm_nonneg (uSeq p - y)]
    have hXB_norm := sub_mem_innerFrechetNormalCone_of_isMinOn_norm (hqB p).2 hmin_w
    have hX_norm : uSeq p - wSeq p ∈ innerFrechetNormalCone X (wSeq p) := by
      rw [mem_innerFrechetNormalCone_iff_exists_pos] at hXB_norm ⊢
      refine ⟨(hqB p).2.1, fun ε hε ↦ ?_⟩
      obtain ⟨δ, hδ, hδ_ball⟩ := hXB_norm.2 ε hε
      refine ⟨min δ (r / 2), lt_min hδ (half_pos hr), fun y hyX hyn ↦ ?_⟩
      have hyB : y ∈ B := Metric.mem_closedBall.2 (by
        have h1 : dist y (wSeq p) < r / 2 := by
          simpa [dist_eq_norm] using hyn.trans_le (min_le_right _ _)
        linarith [dist_triangle y (wSeq p) x', Metric.mem_ball.1 hwb])
      exact hδ_ball y ⟨hyX, hyB⟩ (hyn.trans_le (min_le_left _ _))
    exact smul_mem_innerFrechetNormalCone (by dsimp [μSeq]; positivity) hX_norm
  have hn₀_mem : n₀ ∈ innerLimitingNormalCone X x' := by
    rw [mem_innerLimitingNormalCone_iff_exists_seq]
    exact ⟨fun j ↦ wSeq (ψ (j + J)), fun j ↦ nSeq (ψ (j + J)),
      fun j ↦ (hqB (ψ (j + J))).2.1,
      (hw_lim.comp hψ.tendsto_atTop).comp (tendsto_add_atTop_nat J),
      hn_lim.comp (tendsto_add_atTop_nat J), hn_normal⟩
  have hu_clarke : ∀ j, -(nSeq (ψ (j + J)) + (uSeq (ψ (j + J)) - x')) ∈
      clarkeGradSubdiff g (uSeq (ψ (j + J))) := fun j ↦ by
    let p := ψ (j + J)
    have hub : uSeq p ∈ Metric.ball x' (r / 2) := (hJ (j + J) (Nat.le_add_left J j)).1
    let pen : H → ℝ := fun u ↦ (μSeq p / 2) * ‖u - wSeq p‖ ^ 2 + (1 / 2) * ‖u - x'‖ ^ 2
    have hloc_u : IsLocalMin (g + pen) (uSeq p) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds
        (Metric.ball_subset_ball (half_lt_self hr).le hub)] with u hu_ball
      have hm := hq_min p (⟨Metric.ball_subset_closedBall hu_ball, (hqB p).2⟩ :
        (u, wSeq p) ∈ B ×ˢ (X ∩ B))
      simpa [pen, uSeq, wSeq, add_assoc] using hm
    have hpen_fd : HasStrictFDerivAt pen (innerSL ℝ (nSeq p + (uSeq p - x'))) (uSeq p) := by
      have h1 : HasStrictFDerivAt (fun u : H ↦ (μSeq p / 2) * ‖u - wSeq p‖ ^ 2)
          (innerSL ℝ (nSeq p)) (uSeq p) := by
        have hs := ((hasStrictFDerivAt_norm_sq (uSeq p - wSeq p)).comp (uSeq p)
          ((hasStrictFDerivAt_id (uSeq p)).sub_const (wSeq p))).const_mul (μSeq p / 2)
        refine hs.congr_fderiv ?_
        ext v; simp [nSeq]; ring
      have h2 : HasStrictFDerivAt (fun u : H ↦ (1 / 2 : ℝ) * ‖u - x'‖ ^ 2)
          (innerSL ℝ (uSeq p - x')) (uSeq p) := by
        have hs := ((hasStrictFDerivAt_norm_sq (uSeq p - x')).comp (uSeq p)
          ((hasStrictFDerivAt_id (uSeq p)).sub_const x')).const_mul (1 / 2 : ℝ)
        refine hs.congr_fderiv ?_
        ext v; simp
      convert h1.add h2 using 1
      rw [map_add]
    have h0 := zero_mem_clarkeGradSubdiff_of_isLocalMin hloc_u
    rw [clarkeGradSubdiff_add_eq_of_hasStrictFDerivAt hpen_fd] at h0
    obtain ⟨gu, hgu, _, rfl, hsum⟩ := Set.mem_add.1 h0
    rwa [eq_neg_of_add_eq_zero_left hsum] at hgu
  have hneg_n₀ : -n₀ ∈ clarkeGradSubdiff g x' := by
    have hlim_u := (hu_lim.comp hψ.tendsto_atTop).comp (tendsto_add_atTop_nat J)
    have hlim_g : Tendsto (fun j ↦ -(nSeq (ψ (j + J)) + (uSeq (ψ (j + J)) - x'))) atTop
        (𝓝 (-n₀)) := by
      simpa using ((hn_lim.comp (tendsto_add_atTop_nat J)).add (hlim_u.sub_const x')).neg
    exact mem_clarkeGradSubdiff_of_tendsto ⟨K, hK0, U, hU, hlip⟩
      hlim_u hlim_g (Eventually.of_forall hu_clarke)
  exact Set.mem_add.2 ⟨-n₀, hneg_n₀, n₀, hn₀_mem, neg_add_cancel n₀⟩

private lemma isLocallyLipschitzAt_half_mul_sub_sq {H : Type*} [NormedAddCommGroup H]
    {f : H → ℝ} {x' : H} (hf : IsLocallyLipschitzAt f x') (μ c : ℝ) :
    IsLocallyLipschitzAt (fun x ↦ (μ / 2) * (f x - c) ^ 2) x' := by
  obtain ⟨Ki, hKi0, Ui, hUi, hlip_i⟩ := hf
  obtain ⟨ri, hri, hbi⟩ := Metric.mem_nhds_iff.1 hUi
  let M : ℝ := |μ| * (|f x' - c| + Ki * ri)
  refine ⟨M * Ki, mul_nonneg (by dsimp [M]; positivity) hKi0,
    Metric.ball x' ri, Metric.ball_mem_nhds x' hri, fun y hy z hz ↦ ?_⟩
  have hy_bd : |f y - c| ≤ |f x' - c| + Ki * ri := by
    have h1 := hlip_i y (hbi hy) x' (mem_of_mem_nhds hUi)
    have h2 : ‖y - x'‖ ≤ ri := by simpa [dist_eq_norm] using (Metric.mem_ball.1 hy).le
    have htri := abs_add_le (f y - f x') (f x' - c)
    rw [sub_add_sub_cancel] at htri; nlinarith [mul_le_mul_of_nonneg_left h2 hKi0]
  have hz_bd : |f z - c| ≤ |f x' - c| + Ki * ri := by
    have h1 := hlip_i z (hbi hz) x' (mem_of_mem_nhds hUi)
    have h2 : ‖z - x'‖ ≤ ri := by simpa [dist_eq_norm] using (Metric.mem_ball.1 hz).le
    have htri := abs_add_le (f z - f x') (f x' - c)
    rw [sub_add_sub_cancel] at htri; nlinarith [mul_le_mul_of_nonneg_left h2 hKi0]
  have hid : (μ / 2) * (f y - c) ^ 2 - (μ / 2) * (f z - c) ^ 2 =
      (μ / 2) * ((f y - c) + (f z - c)) * (f y - f z) := by ring
  rw [hid, abs_mul, abs_mul, abs_div, Nat.abs_ofNat]
  have hsum_bd : |(f y - c) + (f z - c)| ≤ 2 * (|f x' - c| + Ki * ri) :=
    (abs_add_le _ _).trans (by linarith)
  have hfyz := hlip_i y (hbi hy) z (hbi hz)
  calc (|μ| / 2) * |(f y - c) + (f z - c)| * |f y - f z|
      ≤ (|μ| / 2) * (2 * (|f x' - c| + Ki * ri)) * (Ki * ‖y - z‖) := by gcongr
    _ = M * Ki * ‖y - z‖ := by dsimp [M]; ring

private lemma clarkeGradSubdiff_half_mul_sub_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} {x' : H}
    (hf : IsLocallyLipschitzAt f x') (μ c : ℝ) :
    clarkeGradSubdiff (fun x ↦ (μ / 2) * (f x - c) ^ 2) x' =
      (μ * (f x' - c)) • clarkeGradSubdiff f x' := by
  obtain ⟨K, hK0, U, hU, hlip⟩ := hf
  have hcont : ContinuousAt f x' := IsLocallyLipschitzAt.continuousAt ⟨K, hK0, U, hU, hlip⟩
  let d : ℝ := μ * (f x' - c)
  let s : H → ℝ := fun x ↦ (μ / 2) * (f x' - c) ^ 2 - d * f x' + (μ / 2) * (f x - f x') ^ 2
  have hs_fd : HasStrictFDerivAt s (innerSL ℝ (0 : H)) x' := by
    rw [map_zero, hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro C hC
    let δ : ℝ := C / ((|μ| + 1) * (K + 1))
    have hδ : 0 < δ := div_pos hC (by positivity)
    have hball_f : {y : H | |f y - f x'| < δ} ∈ 𝓝 x' :=
      hcont.eventually (Metric.ball_mem_nhds (f x') hδ)
    have hV : U ∩ {y : H | |f y - f x'| < δ} ∈ 𝓝 x' := Filter.inter_mem hU hball_f
    rw [nhds_prod_eq]
    filter_upwards [prod_mem_prod hV hV] with ⟨y, z⟩ ⟨⟨hyU, hyδ⟩, ⟨hzU, hzδ⟩⟩
    change |f y - f x'| < δ at hyδ
    change |f z - f x'| < δ at hzδ
    simp only [zero_apply, sub_zero, Real.norm_eq_abs]
    have hdiff : s y - s z = (μ / 2) * ((f y - f x') + (f z - f x')) * (f y - f z) := by
      dsimp [s]; ring
    rw [hdiff, abs_mul, abs_mul, abs_div, Nat.abs_ofNat]
    have hsum_lt : |(f y - f x') + (f z - f x')| ≤ 2 * δ :=
      (abs_add_le _ _).trans (by linarith [hyδ.le, hzδ.le])
    have hlip_yz : |f y - f z| ≤ K * ‖y - z‖ := hlip y hyU z hzU
    calc (|μ| / 2) * |(f y - f x') + (f z - f x')| * |f y - f z|
        ≤ (|μ| / 2) * (2 * δ) * (K * ‖y - z‖) := by gcongr
      _ = (|μ| * K * δ) * ‖y - z‖ := by ring
      _ ≤ C * ‖y - z‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          have h1 : |μ| * K ≤ (|μ| + 1) * (K + 1) := by nlinarith [abs_nonneg μ]
          calc |μ| * K * δ ≤ ((|μ| + 1) * (K + 1)) * δ :=
                mul_le_mul_of_nonneg_right h1 hδ.le
            _ = C := mul_div_cancel₀ C (by positivity)
  have heq : (fun x ↦ (μ / 2) * (f x - c) ^ 2) = d • f + s := by
    ext x; change (μ / 2) * (f x - c) ^ 2 = d * f x + s x; dsimp [d, s]; ring
  rw [heq, clarkeGradSubdiff_add_eq_of_hasStrictFDerivAt hs_fd,
    clarkeGradSubdiff_smul ⟨K, hK0, U, hU, hlip⟩ d]
  simp [d]

private lemma clarkeGradSubdiff_finset_sum_subset {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (s : Finset ι) {g : ι → H → ℝ} {x' : H}
    (hg : ∀ i ∈ s, IsLocallyLipschitzAt (g i) x') :
    clarkeGradSubdiff (fun x ↦ ∑ i ∈ s, g i x) x' ⊆
      {u : H | ∃ a : ι → H, (∀ i ∈ s, a i ∈ clarkeGradSubdiff (g i) x') ∧
        u = ∑ i ∈ s, a i} := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro u hu
    simp only [Finset.sum_empty, clarkeGradSubdiff_const, mem_singleton_iff] at hu
    exact ⟨fun _ ↦ 0, fun _ h ↦ False.elim (Finset.notMem_empty _ h), by simp [hu]⟩
  | insert i₀ t hi₀ ih =>
    have hsum_lip : ∀ r : Finset ι, (∀ i ∈ r, IsLocallyLipschitzAt (g i) x') →
        IsLocallyLipschitzAt (fun x ↦ ∑ i ∈ r, g i x) x' := fun r hr ↦ by
      induction r using Finset.induction_on with
      | empty =>
        simpa using ⟨0, le_rfl, Set.univ, univ_mem, fun _ _ _ _ ↦ by simp⟩
      | insert j r' hj ihr =>
        have h1 := hr j (Finset.mem_insert_self j r')
        have h2 := ihr fun i hi ↦ hr i (Finset.mem_insert_of_mem hi)
        convert h1.add h2 using 1; ext x; simp [Finset.sum_insert hj]
    intro u hu
    have hsplit : (fun x ↦ ∑ i ∈ insert i₀ t, g i x) =
        g i₀ + fun x ↦ ∑ i ∈ t, g i x := by ext x; simp [Finset.sum_insert hi₀]
    rw [hsplit] at hu
    have hmem := clarkeGradSubdiff_add_subset (hg i₀ (Finset.mem_insert_self i₀ t))
      (hsum_lip t fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)) hu
    obtain ⟨v₀, hv₀, vt, hvt, rfl⟩ := Set.mem_add.1 hmem
    obtain ⟨a, ha, rfl⟩ := ih (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)) hvt
    refine ⟨Function.update a i₀ v₀, fun i hi ↦ ?_, ?_⟩
    · rcases Finset.mem_insert.1 hi with rfl | hit
      · simpa using hv₀
      · simpa [ne_of_mem_of_not_mem hit hi₀] using ha i hit
    · rw [Finset.sum_insert hi₀, Function.update_self]
      congr 1; exact Finset.sum_congr rfl fun i hit ↦
        (Function.update_of_ne (ne_of_mem_of_not_mem hit hi₀) v₀ a).symm

/-- Localized quadratic-penalty decoupled multiplier existence: given `IsCompositeProblem X h F`,
a feasible domain point `x₀ ∈ X` with `h (F x₀) ≠ ⊤`, a local approximate tilted lower bound
`(h (F x₀)).toReal + ⟪ξ, x - x₀⟫ - η ‖x - x₀‖ ≤ h (F x)` on `X` near `x₀` (`η ≥ 0`), and any
precision `τ > 0`, minimizing `h(z) + (μ/2)‖F(x) - z‖² - ⟪ξ, x - x₀⟫ + η‖x - x₀‖ + (1/2)‖x - x₀‖²`
on localized compact neighborhoods produces `(x', y', z', a, b)` within `τ` of `(x₀, F x₀)`
satisfying `y' ∈ ∂h(z')`, `a_i ∈ conv ∂f_i(x')`, `b ∈ ∂(charIndicator X)(x')`, and
`‖∑ i, y'_i • a_i + b - ξ‖ ≤ η + τ`. -/
theorem exists_approx_composite_multiplier
    {X : Set (EuclideanSpace ℝ (Fin n))} {h : EuclideanSpace ℝ (Fin m) → EReal}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hp : IsCompositeProblem X h F) {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ X)
    (htop₀ : h (F x₀) ≠ ⊤) {ξ : EuclideanSpace ℝ (Fin n)} {η : ℝ} (hη : 0 ≤ η)
    (hloc : ∀ᶠ x in 𝓝 x₀, x ∈ X →
      (((h (F x₀)).toReal + ⟪ξ, x - x₀⟫_ℝ - η * ‖x - x₀‖ : ℝ) : EReal) ≤ h (F x))
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ (x' : EuclideanSpace ℝ (Fin n)) (y' z' : EuclideanSpace ℝ (Fin m))
      (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin n)),
      x' ∈ X ∧ ‖x' - x₀‖ < τ ∧ ‖z' - F x₀‖ < τ ∧
      |(h z').toReal - (h (F x₀)).toReal| < τ ∧
      y' ∈ innerLimitingSubdiff h z' ∧
      (∀ i, a i ∈ convexHull ℝ
        (innerLimitingSubdiff (fun w ↦ ((F w).ofLp i : EReal)) x')) ∧
      b ∈ innerLimitingSubdiff (charIndicator X) x' ∧
      ‖∑ i, y'.ofLp i • a i + b - ξ‖ ≤ η + τ := by
  set rStar : ℝ := (h (F x₀)).toReal
  have hrStar_eq : h (F x₀) = (rStar : EReal) :=
    (EReal.coe_toReal htop₀ (hp.inGamma0.ne_bot (F x₀))).symm
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.1 hloc
  have hlsc_z₀ := hp.inGamma0.lowerSemicontinuous (F x₀) ((rStar - 1 : ℝ) : EReal)
    (by change ((rStar - 1 : ℝ) : EReal) < h (F x₀); rw [hrStar_eq, EReal.coe_lt_coe_iff]; linarith)
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.mem_nhds_iff.1 hlsc_z₀
  let δz : ℝ := r₂ / 2; have hδz : 0 < δz := half_pos hr₂
  obtain ⟨r₃, hr₃, hF_cont⟩ :=
    Metric.continuousAt_iff.1 (hp.locallyLipschitz.continuous.continuousAt (x := x₀))
      (δz / 2) (half_pos hδz)
  let δx : ℝ := min (r₁ / 2) (r₃ / 2)
  have hδx : 0 < δx := lt_min (half_pos hr₁) (half_pos hr₃)
  let Kx : Set (EuclideanSpace ℝ (Fin n)) := X ∩ Metric.closedBall x₀ δx
  let Kz : Set (EuclideanSpace ℝ (Fin m)) := Metric.closedBall (F x₀) δz
  have hKx_cpt : IsCompact Kx := (isCompact_closedBall x₀ δx).of_isClosed_subset
    (hp.isClosed.inter Metric.isClosed_closedBall) inter_subset_right
  have hKz_cpt : IsCompact Kz := isCompact_closedBall (F x₀) δz
  have hK_cpt : IsCompact (Kx ×ˢ Kz) := hKx_cpt.prod hKz_cpt
  have hx₀K : (x₀, F x₀) ∈ Kx ×ˢ Kz :=
    ⟨⟨hx₀, Metric.mem_closedBall_self hδx.le⟩, Metric.mem_closedBall_self hδz.le⟩
  have hz_lb : ∀ z ∈ Kz, ((rStar - 1 : ℝ) : EReal) ≤ h z := fun z hz ↦ by
    have hb : z ∈ Metric.ball (F x₀) r₂ := Metric.closedBall_subset_ball (half_lt_self hr₂) hz
    exact le_of_lt (hball₂ hb)
  let penReal : ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ :=
    fun j p ↦ (((j : ℝ) + 1) / 2) * ‖F p.1 - p.2‖ ^ 2 - ⟪ξ, p.1 - x₀⟫_ℝ +
      η * ‖p.1 - x₀‖ + (1 / 2) * ‖p.1 - x₀‖ ^ 2
  have hpen_cont : ∀ j, Continuous (penReal j) := fun j ↦
    ((((continuous_const.mul
      (((hp.locallyLipschitz.continuous.comp continuous_fst).sub continuous_snd).norm.pow 2)).sub
      (continuous_const.inner (continuous_fst.sub continuous_const))).add
      (continuous_const.mul (continuous_fst.sub continuous_const).norm)).add
      (continuous_const.mul ((continuous_fst.sub continuous_const).norm.pow 2)))
  have hex_j : ∀ j : ℕ, ∃ p ∈ Kx ×ˢ Kz,
      IsMinOn (fun q ↦ h q.2 + (penReal j q : EReal)) (Kx ×ˢ Kz) p := fun j ↦ by
    have hlsc_j : LowerSemicontinuous
        (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
          h q.2 + (penReal j q : EReal)) :=
      (hp.inGamma0.lowerSemicontinuous.comp continuous_snd).add'
        (continuous_coe_real_ereal.comp (hpen_cont j)).lowerSemicontinuous fun q ↦
          EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inl (hp.inGamma0.ne_bot q.2))
    exact (hlsc_j.lowerSemicontinuousOn (Kx ×ˢ Kz)).exists_isMinOn ⟨_, hx₀K⟩ hK_cpt
  choose pSeq hpK hp_min using hex_j
  let xSeq : ℕ → EuclideanSpace ℝ (Fin n) := fun j ↦ (pSeq j).1
  let zSeq : ℕ → EuclideanSpace ℝ (Fin m) := fun j ↦ (pSeq j).2
  have hval_le : ∀ j, h (zSeq j) ≠ ⊤ ∧
      (h (zSeq j)).toReal + penReal j (xSeq j, zSeq j) ≤ rStar := fun j ↦ by
    have hm : h (zSeq j) + (penReal j (xSeq j, zSeq j) : EReal) ≤
        h (F x₀) + (penReal j (x₀, F x₀) : EReal) := hp_min j hx₀K
    have h0 : penReal j (x₀, F x₀) = 0 := by simp [penReal]
    rw [h0, EReal.coe_zero, add_zero, hrStar_eq] at hm
    have htop : h (zSeq j) ≠ ⊤ := fun ht ↦ EReal.coe_ne_top rStar
      (top_le_iff.1 (by rwa [ht, EReal.top_add_coe] at hm))
    refine ⟨htop, ?_⟩
    rwa [← EReal.coe_toReal htop (hp.inGamma0.ne_bot _), ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hm
  have hdiff_zero : Tendsto (fun j ↦ ‖F (xSeq j) - zSeq j‖) atTop (𝓝 0) := by
    have hsq0 : Tendsto (fun j ↦ ‖F (xSeq j) - zSeq j‖ ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun j ↦ ?_)
        (by simpa [mul_zero] using
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 * (1 + ‖ξ‖ * δx)))
      have hlb_j : rStar - 1 ≤ (h (zSeq j)).toReal := by
        have h1 := hz_lb (zSeq j) (hpK j).2
        rwa [← EReal.coe_toReal (hval_le j).1 (hp.inGamma0.ne_bot _), EReal.coe_le_coe_iff] at h1
      have hcs : ⟪ξ, xSeq j - x₀⟫_ℝ ≤ ‖ξ‖ * δx :=
        (real_inner_le_norm ξ _).trans (mul_le_mul_of_nonneg_left
          (by simpa [dist_eq_norm] using Metric.mem_closedBall.1 (hpK j).1.2) (norm_nonneg ξ))
      have hnn1 : 0 ≤ η * ‖xSeq j - x₀‖ := mul_nonneg hη (norm_nonneg _)
      have hnn2 : 0 ≤ (1 / 2 : ℝ) * ‖xSeq j - x₀‖ ^ 2 := by positivity
      have hineq := (hval_le j).2; dsimp [penReal] at hineq
      have hmul : (((j : ℝ) + 1) / 2) * ‖F (xSeq j) - zSeq j‖ ^ 2 ≤ 1 + ‖ξ‖ * δx := by linarith
      have hj_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      calc ‖F (xSeq j) - zSeq j‖ ^ 2
          = ((((j : ℝ) + 1) / 2) * ‖F (xSeq j) - zSeq j‖ ^ 2) *
              (2 * ((j : ℝ) + 1)⁻¹) := by field_simp [hj_pos.ne']
        _ ≤ (1 + ‖ξ‖ * δx) * (2 * ((j : ℝ) + 1)⁻¹) :=
            mul_le_mul_of_nonneg_right hmul (by positivity)
        _ = 2 * (1 + ‖ξ‖ * δx) * ((j : ℝ) + 1)⁻¹ := by ring
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq0
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun j ↦ Real.sqrt_sq (norm_nonneg _)
  obtain ⟨⟨xBar, zBar⟩, hpBarK, ψ, hψ, hp_lim⟩ := hK_cpt.tendsto_subseq hpK
  have hx_lim : Tendsto (fun k ↦ xSeq (ψ k)) atTop (𝓝 xBar) :=
    (continuous_fst.tendsto (xBar, zBar)).comp hp_lim
  have hz_lim : Tendsto (fun k ↦ zSeq (ψ k)) atTop (𝓝 zBar) :=
    (continuous_snd.tendsto (xBar, zBar)).comp hp_lim
  have hzBar_eq : zBar = F xBar := by
    have hFx : Tendsto (fun k ↦ F (xSeq (ψ k))) atTop (𝓝 (F xBar)) :=
      (hp.locallyLipschitz.continuous.tendsto xBar).comp hx_lim
    have hd : Tendsto (fun k ↦ F (xSeq (ψ k)) - (F (xSeq (ψ k)) - zSeq (ψ k))) atTop
        (𝓝 (F xBar - 0)) :=
      hFx.sub (tendsto_zero_iff_norm_tendsto_zero.2 (hdiff_zero.comp hψ.tendsto_atTop))
    exact tendsto_nhds_unique hz_lim (by simpa using hd)
  have hxBar_eq : xBar = x₀ := by
    have hloc_bar : (((rStar + ⟪ξ, xBar - x₀⟫_ℝ - η * ‖xBar - x₀‖ : ℝ) : EReal)) ≤ h (F xBar) := by
      have hb : xBar ∈ Metric.ball x₀ r₁ :=
        Metric.closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hr₁)) hpBarK.1.2
      exact hball₁ hb hpBarK.1.1
    have htop_bar : h (F xBar) ≠ ⊤ := fun ht ↦ by
      let M : ℝ := rStar + ⟪ξ, xBar - x₀⟫_ℝ + 1
      have hlsc := hp.inGamma0.lowerSemicontinuous (F xBar) (M : EReal)
        (by change (M : EReal) < h (F xBar); rw [ht]; exact EReal.coe_lt_top M)
      have h_ub : Tendsto (fun k ↦ rStar + ⟪ξ, xSeq (ψ k) - x₀⟫_ℝ) atTop
          (𝓝 (rStar + ⟪ξ, xBar - x₀⟫_ℝ)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.inner (hx_lim.sub_const x₀))
      obtain ⟨k, hk1, hk2⟩ := (((hzBar_eq ▸ hz_lim).eventually hlsc).and
        (h_ub.eventually (Iio_mem_nhds (show rStar + ⟪ξ, xBar - x₀⟫_ℝ < M by
          dsimp [M]; linarith)))).exists
      change (M : EReal) < h (zSeq (ψ k)) at hk1
      rw [← EReal.coe_toReal (hval_le (ψ k)).1 (hp.inGamma0.ne_bot _),
        EReal.coe_lt_coe_iff] at hk1
      have hineq := (hval_le (ψ k)).2; dsimp [penReal] at hineq
      have hnn1 : 0 ≤ (((ψ k : ℝ) + 1) / 2) * ‖F (xSeq (ψ k)) - zSeq (ψ k)‖ ^ 2 := by positivity
      have hnn2 : 0 ≤ η * ‖xSeq (ψ k) - x₀‖ := mul_nonneg hη (norm_nonneg _)
      have hnn3 : 0 ≤ (1 / 2 : ℝ) * ‖xSeq (ψ k) - x₀‖ ^ 2 := by positivity
      linarith
    have hreal_lb : rStar + ⟪ξ, xBar - x₀⟫_ℝ - η * ‖xBar - x₀‖ ≤ (h (F xBar)).toReal := by
      rwa [← EReal.coe_toReal htop_bar (hp.inGamma0.ne_bot _), EReal.coe_le_coe_iff] at hloc_bar
    have hreal_ub : (h (F xBar)).toReal ≤
        rStar + ⟪ξ, xBar - x₀⟫_ℝ - η * ‖xBar - x₀‖ - (1 / 2) * ‖xBar - x₀‖ ^ 2 := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hlsc := hp.inGamma0.lowerSemicontinuous (F xBar)
        ((((h (F xBar)).toReal - ε / 2 : ℝ) : EReal)) (by
          change _ < h (F xBar)
          conv_rhs => rw [← EReal.coe_toReal htop_bar (hp.inGamma0.ne_bot _)]
          rw [EReal.coe_lt_coe_iff]; linarith)
      let rhsFun : EuclideanSpace ℝ (Fin n) → ℝ :=
        fun x ↦ rStar + ⟪ξ, x - x₀⟫_ℝ - η * ‖x - x₀‖ - (1 / 2) * ‖x - x₀‖ ^ 2
      have hrhs_cont : Continuous rhsFun :=
        (((continuous_const.add (continuous_const.inner (continuous_id.sub continuous_const))).sub
          (continuous_const.mul (continuous_id.sub continuous_const).norm)).sub
          (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)))
      obtain ⟨k, hk1, hk2⟩ := (((hzBar_eq ▸ hz_lim).eventually hlsc).and
        ((hrhs_cont.tendsto xBar |>.comp hx_lim).eventually
          (Iio_mem_nhds (show rhsFun xBar < rhsFun xBar + ε / 2 by linarith)))).exists
      change _ < h (zSeq (ψ k)) at hk1
      rw [← EReal.coe_toReal (hval_le (ψ k)).1 (hp.inGamma0.ne_bot _),
        EReal.coe_lt_coe_iff] at hk1
      have hineq := (hval_le (ψ k)).2; dsimp [penReal] at hineq
      have hnn : 0 ≤ (((ψ k : ℝ) + 1) / 2) * ‖F (xSeq (ψ k)) - zSeq (ψ k)‖ ^ 2 := by positivity
      dsimp [rhsFun] at hk2 ⊢; linarith
    have hsq0 : ‖xBar - x₀‖ ^ 2 ≤ 0 := by linarith
    exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hsq0 (sq_nonneg _))))
  rw [hxBar_eq] at hx_lim
  rw [hzBar_eq, hxBar_eq] at hz_lim
  have hh_lim : Tendsto (fun k ↦ (h (zSeq (ψ k))).toReal) atTop (𝓝 rStar) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    have hlsc := hp.inGamma0.lowerSemicontinuous (F x₀) (((rStar - ε : ℝ) : EReal))
      (by change _ < h (F x₀); rw [hrStar_eq, EReal.coe_lt_coe_iff]; linarith)
    have hrhs_lim : Tendsto (fun k ↦ rStar + ⟪ξ, xSeq (ψ k) - x₀⟫_ℝ) atTop (𝓝 rStar) := by
      simpa using (tendsto_const_nhds (x := rStar)).add
        (tendsto_const_nhds.inner (hx_lim.sub_const x₀))
    obtain ⟨N, hN⟩ := eventually_atTop.1
      ((hz_lim.eventually hlsc).and
        (hrhs_lim.eventually (Iio_mem_nhds (lt_add_of_pos_right rStar hε))))
    refine ⟨N, fun k hk ↦ ?_⟩
    obtain ⟨hl, hu⟩ := hN k hk
    change _ < h (zSeq (ψ k)) at hl
    rw [← EReal.coe_toReal (hval_le (ψ k)).1 (hp.inGamma0.ne_bot _), EReal.coe_lt_coe_iff] at hl
    have hineq := (hval_le (ψ k)).2; dsimp [penReal] at hineq
    have hnn1 : 0 ≤ (((ψ k : ℝ) + 1) / 2) * ‖F (xSeq (ψ k)) - zSeq (ψ k)‖ ^ 2 := by positivity
    have hnn2 : 0 ≤ η * ‖xSeq (ψ k) - x₀‖ := mul_nonneg hη (norm_nonneg _)
    have hnn3 : 0 ≤ (1 / 2 : ℝ) * ‖xSeq (ψ k) - x₀‖ ^ 2 := by positivity
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
  obtain ⟨k, ⟨⟨hk_x, hk_z⟩, hk_h⟩⟩ :=
    (((hx_lim.eventually (Metric.ball_mem_nhds x₀ (lt_min hτ hδx))).and
      (hz_lim.eventually (Metric.ball_mem_nhds (F x₀) (lt_min hτ hδz)))).and
      (hh_lim.eventually (Metric.ball_mem_nhds rStar hτ))).exists
  let j := ψ k
  let x' := xSeq j; let z' := zSeq j; let μ : ℝ := (j : ℝ) + 1
  let y' : EuclideanSpace ℝ (Fin m) := μ • (F x' - z')
  have hx'_ball : ‖x' - x₀‖ < min τ δx := by
    simpa [dist_eq_norm, x', j] using Metric.mem_ball.1 hk_x
  have hz'_ball : ‖z' - F x₀‖ < min τ δz :=
    by simpa [dist_eq_norm, z', j] using Metric.mem_ball.1 hk_z
  have hy'_mem : y' ∈ innerLimitingSubdiff h z' := by
    let g_pen : EuclideanSpace ℝ (Fin m) → ℝ := fun z ↦ (μ / 2) * ‖F x' - z‖ ^ 2
    have hz_loc : IsLocalMin (fun z ↦ h z + (g_pen z : EReal)) z' := by
      have hz_in : z' ∈ Metric.ball (F x₀) δz :=
        Metric.mem_ball.2 (by simpa [dist_eq_norm] using hz'_ball.trans_le (min_le_right _ _))
      filter_upwards [Metric.isOpen_ball.mem_nhds hz_in] with z hz_b
      let rem : ℝ := -⟪ξ, x' - x₀⟫_ℝ + η * ‖x' - x₀‖ + (1 / 2) * ‖x' - x₀‖ ^ 2
      have hm0 : h z' + (penReal j (x', z') : EReal) ≤ h z + (penReal j (x', z) : EReal) :=
        hp_min j (⟨(hpK j).1, Metric.ball_subset_closedBall hz_b⟩ : (x', z) ∈ Kx ×ˢ Kz)
      have hrem_eq : ∀ w, penReal j (x', w) = g_pen w + rem := fun w ↦ by
        dsimp [penReal, g_pen, μ, rem]; ring
      rcases eq_or_ne (h z) ⊤ with hz_top | hz_top
      · rw [hz_top]; exact le_top
      · rw [hrem_eq z', hrem_eq z, ← EReal.coe_toReal (hval_le j).1 (hp.inGamma0.ne_bot _),
          ← EReal.coe_toReal hz_top (hp.inGamma0.ne_bot _), ← EReal.coe_add, ← EReal.coe_add,
          EReal.coe_le_coe_iff] at hm0
        rw [← EReal.coe_toReal (hval_le j).1 (hp.inGamma0.ne_bot _),
          ← EReal.coe_toReal hz_top (hp.inGamma0.ne_bot _), ← EReal.coe_add, ← EReal.coe_add,
          EReal.coe_le_coe_iff]
        linarith
    have hz_fd : HasFDerivAt g_pen (innerSL ℝ (-y')) z' := by
      have hrev : g_pen = fun z ↦ (μ / 2) * ‖z - F x'‖ ^ 2 :=
        funext fun z ↦ by dsimp [g_pen]; rw [norm_sub_rev]
      rw [hrev]
      have hs := ((hasStrictFDerivAt_norm_sq (z' - F x')).hasFDerivAt.comp z'
        ((hasFDerivAt_id z').sub_const (F x'))).const_mul (μ / 2)
      refine hs.congr_fderiv ?_
      ext v; simp [y']; ring
    let fsum : EuclideanSpace ℝ (Fin m) → EReal := fun z ↦ h z + (g_pen z : EReal)
    have h0 := zero_mem_frechetSubdiff_of_isLocalMin (f := fsum)
      (EReal.add_ne_bot_iff.2 ⟨hp.inGamma0.ne_bot z', EReal.coe_ne_bot _⟩)
      (EReal.add_ne_top (hval_le j).1 (EReal.coe_ne_top _)) hz_loc
    have hfr := (mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt (f := h) hz_fd).1 h0
    rw [zero_sub, map_neg, neg_neg] at hfr
    exact frechetSubdiff_subset_limitingSubdiff h z' hfr
  have hx_loc : IsLocalMinOn (fun x ↦ penReal j (x, z')) X x' := by
    have hx_in : x' ∈ Metric.ball x₀ δx :=
      Metric.mem_ball.2 (by simpa [dist_eq_norm] using hx'_ball.trans_le (min_le_right _ _))
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
    filter_upwards [Metric.isOpen_ball.mem_nhds hx_in] with x hx_b hxX
    have hm := hp_min j (⟨⟨hxX, Metric.ball_subset_closedBall hx_b⟩, (hpK j).2⟩ :
      (x, z') ∈ Kx ×ˢ Kz)
    change h z' + (penReal j (x', z') : EReal) ≤ h z' + (penReal j (x, z') : EReal) at hm
    rw [← EReal.coe_toReal (hval_le j).1 (hp.inGamma0.ne_bot z'), ← EReal.coe_add,
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hm
    linarith
  let P : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (μ / 2) * ‖F x - z'‖ ^ 2
  let E_norm : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ η * ‖x - x₀‖
  let Q : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ -⟪ξ, x - x₀⟫_ℝ + (1 / 2) * ‖x - x₀‖ ^ 2
  have hP_eq : P = fun x ↦ ∑ i : Fin m, (μ / 2) * ((F x).ofLp i - z'.ofLp i) ^ 2 := by
    ext x; dsimp [P]
    rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]
  have hP_lip : IsLocallyLipschitzAt P x' := by
    rw [hP_eq]
    suffices ∀ s : Finset (Fin m),
        IsLocallyLipschitzAt (fun x ↦ ∑ i ∈ s, (μ / 2) * ((F x).ofLp i - z'.ofLp i) ^ 2) x' from
      this Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨0, le_rfl, Set.univ, univ_mem, fun _ _ _ _ ↦ by simp⟩
    | insert i t hi ih =>
      convert (isLocallyLipschitzAt_half_mul_sub_sq
        (hp.isLocallyLipschitzAt_coord i x') μ (z'.ofLp i)).add ih using 1
      ext x; simp [Finset.sum_insert hi]
  have hE_lip : IsLocallyLipschitzWithAt η E_norm x' :=
    ⟨hη, Set.univ, univ_mem, fun y _ z _ ↦ by
      dsimp [E_norm]; rw [← mul_sub, abs_mul, abs_of_nonneg hη]
      exact mul_le_mul_of_nonneg_left
        ((abs_norm_sub_norm_le _ _).trans_eq (by abel_nf)) hη⟩
  have hQ_fd : HasStrictFDerivAt Q (innerSL ℝ ((x' - x₀) - ξ)) x' := by
    have h1 : HasStrictFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ -⟪ξ, x - x₀⟫_ℝ)
        (innerSL ℝ (-ξ)) x' := by
      have hs := (((innerSL ℝ ξ).hasStrictFDerivAt (x := x' - x₀)).comp x'
        ((hasStrictFDerivAt_id x').sub_const x₀)).neg
      refine hs.congr_fderiv ?_
      ext v; simp
    have h2 : HasStrictFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖x - x₀‖ ^ 2)
        (innerSL ℝ (x' - x₀)) x' := by
      have hs := ((hasStrictFDerivAt_norm_sq (x' - x₀)).comp x'
        ((hasStrictFDerivAt_id x').sub_const x₀)).const_mul (1 / 2 : ℝ)
      refine hs.congr_fderiv ?_
      ext v; simp
    refine (h1.add h2).congr_fderiv ?_
    ext v; simp [sub_eq_add_neg]; ring
  have hQ_lip : IsLocallyLipschitzAt Q x' := by
    obtain ⟨rQ, hrQ, hbQ⟩ := Metric.mem_nhds_iff.1 (hQ_fd.isLittleO.bound zero_lt_one)
    refine ⟨‖innerSL ℝ ((x' - x₀) - ξ)‖ + 1, by positivity, Metric.ball x' rQ,
      Metric.ball_mem_nhds x' hrQ, fun y hy z hz ↦ ?_⟩
    have hm : (y, z) ∈ Metric.ball (x', x') rQ :=
      Metric.mem_ball.2 (max_lt (Metric.mem_ball.1 hy) (Metric.mem_ball.1 hz))
    have h1 : |Q y - Q z - (innerSL ℝ ((x' - x₀) - ξ)) (y - z)| ≤ ‖y - z‖ := by
      simpa [one_mul, Real.norm_eq_abs] using hbQ hm
    have h2 := (innerSL ℝ ((x' - x₀) - ξ)).le_opNorm (y - z)
    rw [Real.norm_eq_abs] at h2
    have htri := abs_add_le (Q y - Q z - (innerSL ℝ ((x' - x₀) - ξ)) (y - z))
      ((innerSL ℝ ((x' - x₀) - ξ)) (y - z))
    rw [sub_add_cancel] at htri; linarith
  have hpen_eq : (fun x ↦ penReal j (x, z')) = (P + E_norm) + Q := by
    ext x; dsimp [penReal, P, E_norm, Q, μ]; ring
  rw [hpen_eq] at hx_loc
  have hfermat := zero_mem_clarkeGradSubdiff_add_innerLimitingNormalCone_of_isLocalMinOn
    hp.isClosed (hpK j).1.1 ((hP_lip.add hE_lip.isLocallyLipschitzAt).add hQ_lip) hx_loc
  rw [clarkeGradSubdiff_add_eq_of_hasStrictFDerivAt hQ_fd] at hfermat
  obtain ⟨uPE, huPE, b, hb_cone, hsum1⟩ := Set.mem_add.1 hfermat
  obtain ⟨uP_E, huP_E, _, rfl, rfl⟩ := Set.mem_add.1 huPE
  obtain ⟨uP, huP, vE, hvE, rfl⟩ :=
    Set.mem_add.1 (clarkeGradSubdiff_add_subset hP_lip hE_lip.isLocallyLipschitzAt huP_E)
  have hterm_lip_all : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      IsLocallyLipschitzAt (fun x ↦ (μ / 2) * ((F x).ofLp i - z'.ofLp i) ^ 2) x' :=
    fun i _ ↦ isLocallyLipschitzAt_half_mul_sub_sq (hp.isLocallyLipschitzAt_coord i x') μ
      (z'.ofLp i)
  rw [hP_eq] at huP
  obtain ⟨cVec, hcVec, rfl⟩ := clarkeGradSubdiff_finset_sum_subset Finset.univ hterm_lip_all huP
  have hc_mem : ∀ i : Fin m, ∃ a_i ∈ convexHull ℝ
      (innerLimitingSubdiff (fun w ↦ ((F w).ofLp i : EReal)) x'),
      cVec i = y'.ofLp i • a_i := fun i ↦ by
    have hi := hcVec i (Finset.mem_univ i)
    rw [clarkeGradSubdiff_half_mul_sub_sq (hp.isLocallyLipschitzAt_coord i x') μ (z'.ofLp i),
      clarkeGradSubdiff_eq_convexHull_innerLimitingSubdiff
        (hp.isLocallyLipschitzAt_coord i x')] at hi
    obtain ⟨a_i, ha_i, heq_i⟩ := hi
    refine ⟨a_i, ha_i, ?_⟩
    simpa [y'] using heq_i.symm
  choose a ha_mem hc_eq using hc_mem
  have hvE_norm : ‖vE‖ ≤ η := hE_lip.norm_le_of_mem_clarkeGradSubdiff hvE
  have hb_mem : b ∈ innerLimitingSubdiff (charIndicator X) x' := by
    rwa [innerLimitingSubdiff_charIndicator_eq_of_isClosed hp.isClosed]
  refine ⟨x', y', z', a, b, (hpK j).1.1, hx'_ball.trans_le (min_le_left _ _),
    hz'_ball.trans_le (min_le_left _ _),
    by simpa [Real.dist_eq, z', j] using Metric.mem_ball.1 hk_h,
    hy'_mem, ha_mem, hb_mem, ?_⟩
  have hsum_c : ∑ i : Fin m, cVec i = ∑ i : Fin m, y'.ofLp i • a i :=
    Finset.sum_congr rfl fun i _ ↦ hc_eq i
  have hrel : ∑ i : Fin m, y'.ofLp i • a i + b - ξ = -(vE + (x' - x₀)) := by
    rw [← hsum_c]
    have hsum1' : (∑ i, cVec i + vE) + ((x' - x₀) - ξ) + b = 0 := hsum1
    rw [show ∑ i, cVec i + b - ξ =
      ((∑ i, cVec i + vE) + ((x' - x₀) - ξ) + b) - (vE + (x' - x₀)) by abel, hsum1', zero_sub]
  rw [hrel, norm_neg]
  exact (norm_add_le _ _).trans (add_le_add hvE_norm (hx'_ball.trans_le (min_le_left _ _)).le)

end QualificationAndPenalty

end Papers.arxiv_2201_05250
