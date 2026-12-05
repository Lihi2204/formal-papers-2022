module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh Ascher, Armin Schikorra,
   "Carnot-Caratheodory and Koranyi-Geodesics in the Heisenberg Group", arXiv:2211.04412v1,
   https://arxiv.org/abs/2211.04412v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_04412.HeisenbergDefs
public import Papers.arxiv_2211_04412.Preliminaries

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Horizontal Curves and Existence of Korányi-Shortest Curves in the Heisenberg Group

This module formalizes Sections 3 and 4 (together with Theorem 1.1 from Section 1) of Josh Ascher
and Armin Schikorra, *"Carnot-Carathéodory and Korányi-Geodesics in the Heisenberg Group"*,
`arXiv:2211.04412v1`, under standard Lean axioms.

Starting from metric-length bridges connecting the abstract curve and variation API of
`Preliminaries` with the Korányi metric space `HeisenbergKoranyi` of `HeisenbergDefs`, we study
twice continuously differentiable horizontal curves $\gamma : [0, 1] \to \mathbb{R}^3$. We prove
that the twisted vertical second-order difference quotient of a horizontal curve tends to zero
uniformly on $[0, 1]$, deduce that the Korányi difference quotient $d_K(\gamma(t), \gamma(s)) /
|t - s|$ converges uniformly to the horizontal speed
$\sqrt{|\dot{\gamma}^1(t)|^2 + |\dot{\gamma}^2(t)|^2}$, and conclude that every $C^2$ horizontal
curve has finite Korányi length $\mathcal{L}_K(\gamma) < \infty$. Conversely, we prove that any
$C^1$ curve on $[0, 1]$ failing the horizontal contact ODE at some point of $(0, 1)$ has infinite
Korányi length $\mathcal{L}_K(\gamma) = \infty$. Finally, we establish Euclidean-to-Korányi
compactness and large-scale coercivity bounds and prove the existence of Korányi-shortest
continuous curves (geodesics) between arbitrary points $p, q \in \mathbb{R}^3$.

## Main declarations

* `Papers.arxiv_2211_04412.koranyiELength_eq_curveELengthOn`,
  `Papers.arxiv_2211_04412.isRectifiableOn_toHeisenbergKoranyi_iff`, and
  `Papers.arxiv_2211_04412.mem_continuousConnectingSet_iff_isCurveConnectingOn`: bridges between
  `koranyiELength` / `ContinuousConnectingSet` and `curveELengthOn` / `IsRectifiableOn` /
  `IsCurveConnectingOn` on `HeisenbergKoranyi`.
* `Papers.arxiv_2211_04412.horizontalSecondOrderQuotient`,
  `Papers.arxiv_2211_04412.uniform_horizontalSecondOrderQuotient`,
  `Papers.arxiv_2211_04412.tendsto_horizontalSecondOrderQuotient`, and
  `Papers.arxiv_2211_04412.tendsto_horizontalSecondOrderQuotient_nhdsNE`: the twisted vertical
  second-order difference quotient of a curve and its uniform and pointwise vanishing for $C^2$
  horizontal curves.
* `Papers.arxiv_2211_04412.uniform_koranyiDist_div_abs_sub`,
  `Papers.arxiv_2211_04412.tendsto_koranyiDist_div_abs_sub`,
  `Papers.arxiv_2211_04412.tendsto_koranyiDist_div_abs_sub_Ioo`, and
  `Papers.arxiv_2211_04412.koranyiELength_lt_top_of_contDiffOn_horizontal`: uniform convergence
  of Korányi difference quotients to `ccSpeed` and finiteness of Korányi length for $C^2$
  horizontal curves.
* `Papers.arxiv_2211_04412.koranyiELength_eq_top_of_not_isHorizontalOnIoo` and
  `Papers.arxiv_2211_04412.koranyiELength_lt_top_iff_isHorizontalOnIoo`: blow-up of Korányi
  length for non-horizontal $C^1$ curves and the exact horizontality criterion for $C^2$ curves.
* `Papers.arxiv_2211_04412.isCompact_toHeisenbergKoranyi_image` and
  `Papers.arxiv_2211_04412.exists_koranyiDist_gt_of_dist_gt`: compactness preservation and
  large-scale coercivity comparing the Euclidean and Korányi metrics on $\mathbb{R}^3$.
* `Papers.arxiv_2211_04412.exists_shortest_koranyi_curve` and
  `Papers.arxiv_2211_04412.exists_shortest_koranyiLength_curve`: existence of shortest continuous
  curves with respect to $\mathcal{L}_K$ between arbitrary points $p, q \in \mathbb{R}^3$.

## Source correspondence

* Section 1, Theorem 1.1 (`\label{th:existencegeodesic}`, lines 171–181) and Section 4 proof
  (lines 887–903): `exists_shortest_koranyi_curve`, `exists_shortest_koranyiLength_curve`.
* Section 3, Proposition 3.1 (`\label{th:derivative2}`, lines 658–776):
  `horizontalSecondOrderQuotient`, `horizontalSecondOrderQuotient_eq_div_sq`,
  `uniform_horizontalSecondOrderQuotient`, `tendsto_horizontalSecondOrderQuotient`,
  `tendsto_horizontalSecondOrderQuotient_nhdsNE`.
* Section 3, Corollary 3.2 (`\label{co:diffofgamma}`, lines 779–789):
  `uniform_koranyiDist_div_abs_sub`, `uniform_abs_koranyiDist_sub_ccSpeed_mul`,
  `tendsto_koranyiDist_div_abs_sub`, `tendsto_koranyiDist_div_abs_sub_Ioo`,
  `koranyiELength_lt_top_of_contDiffOn_horizontal`.
* Sharp converse for non-horizontal curves (supporting Section 1, Example 1.3):
  `koranyiELength_eq_top_of_not_isHorizontalOnIoo`, `koranyiELength_lt_top_iff_isHorizontalOnIoo`,
  `koranyiELength_vertical_euclideanLine_eq_top`.
* Section 4, Lemma 4.1 (`\label{la:compactsets}`, lines 798–818):
  `isCompact_toHeisenbergKoranyi_image`, `isCompact_toHeisenbergKoranyi_image_iff`,
  `uniformContinuousOn_toHeisenbergKoranyi_of_isCompact`.
* Section 4, Lemma 4.2 (`\label{la:largeeuclidlargeK}`, lines 821–885):
  `exists_koranyiDist_gt_of_dist_gt`, `exists_koranyiDist_gt_of_norm_sub_gt`.
-/

public section

open Filter Set
open scoped ContDiff ENNReal NNReal Topology

noncomputable section

namespace Papers.arxiv_2211_04412

/-! ### 1. Metric-Length Bridges Between `Preliminaries` and `HeisenbergDefs` -/

/-- Extended Korányi curve length `koranyiELength γ` coincides with the metric variational length
`curveELengthOn (toHeisenbergKoranyi ∘ γ) 0 1` in `HeisenbergKoranyi`. -/
theorem koranyiELength_eq_curveELengthOn (γ : ℝ → EuclideanSpace ℝ (Fin 3)) :
    koranyiELength γ = curveELengthOn (toHeisenbergKoranyi ∘ γ) 0 1 := by
  rw [koranyiELength_def, curveELengthOn_eq_eVariationOn zero_le_one]

/-- Real Korányi curve length `koranyiLength γ` coincides with
`(curveELengthOn (toHeisenbergKoranyi ∘ γ) 0 1).toReal`. -/
theorem koranyiLength_eq_toReal_curveELengthOn (γ : ℝ → EuclideanSpace ℝ (Fin 3)) :
    koranyiLength γ = (curveELengthOn (toHeisenbergKoranyi ∘ γ) 0 1).toReal := by
  rw [koranyiLength_def, koranyiELength_eq_curveELengthOn]

/-- A curve `γ` on `[0, 1]` is rectifiable in `HeisenbergKoranyi` if and only if
`koranyiELength γ < ⊤`. -/
theorem isRectifiableOn_toHeisenbergKoranyi_iff {γ : ℝ → EuclideanSpace ℝ (Fin 3)} :
    IsRectifiableOn (toHeisenbergKoranyi ∘ γ) 0 1 ↔ koranyiELength γ < ⊤ := by
  rw [isRectifiableOn_iff, koranyiELength_eq_curveELengthOn]

/-- Membership of `γ` in `ContinuousConnectingSet p q` is equivalent to `toHeisenbergKoranyi ∘ γ`
being a continuous curve on `[0, 1]` in `HeisenbergKoranyi` connecting `toHeisenbergKoranyi p` to
`toHeisenbergKoranyi q`. -/
theorem mem_continuousConnectingSet_iff_isCurveConnectingOn
    {p q : EuclideanSpace ℝ (Fin 3)} {γ : ℝ → EuclideanSpace ℝ (Fin 3)} :
    γ ∈ ContinuousConnectingSet p q ↔
      IsCurveConnectingOn (toHeisenbergKoranyi ∘ γ) 0 1
        (toHeisenbergKoranyi p) (toHeisenbergKoranyi q) := by
  rw [mem_continuousConnectingSet_iff, isCurveConnectingOn_iff, isCurveOn_iff,
    continuousOn_toHeisenbergKoranyi_comp_iff]
  simp only [zero_le_one, true_and, Function.comp_apply, toHeisenbergKoranyi.injective.eq_iff]

private lemma toHeisenbergKoranyi_comp_ofHeisenbergKoranyi_comp (η : ℝ → HeisenbergKoranyi) :
    toHeisenbergKoranyi ∘ (ofHeisenbergKoranyi ∘ η) = η :=
  funext fun t ↦ toHeisenbergKoranyi_ofHeisenbergKoranyi (η t)

/-- Pulling back a curve `η : ℝ → HeisenbergKoranyi` connecting `toHeisenbergKoranyi p` to
`toHeisenbergKoranyi q` on `[0, 1]` via `ofHeisenbergKoranyi` yields an element of
`ContinuousConnectingSet p q`. -/
theorem ofHeisenbergKoranyi_comp_mem_continuousConnectingSet
    {p q : EuclideanSpace ℝ (Fin 3)} {η : ℝ → HeisenbergKoranyi}
    (hη : IsCurveConnectingOn η 0 1 (toHeisenbergKoranyi p) (toHeisenbergKoranyi q)) :
    ofHeisenbergKoranyi ∘ η ∈ ContinuousConnectingSet p q := by
  rwa [mem_continuousConnectingSet_iff_isCurveConnectingOn,
    toHeisenbergKoranyi_comp_ofHeisenbergKoranyi_comp]

/-- Extended Korányi length of `ofHeisenbergKoranyi ∘ η` equals `curveELengthOn η 0 1`. -/
@[simp]
theorem koranyiELength_ofHeisenbergKoranyi_comp (η : ℝ → HeisenbergKoranyi) :
    koranyiELength (ofHeisenbergKoranyi ∘ η) = curveELengthOn η 0 1 := by
  rw [koranyiELength_eq_curveELengthOn, toHeisenbergKoranyi_comp_ofHeisenbergKoranyi_comp]

/-! ### 2. Twisted Second-Order Difference Quotient of Horizontal Curves -/

/-- The twisted vertical second-order difference quotient
$$\frac{\frac{\gamma^3(t) - \gamma^3(s)}{t - s} +
  2\left(\frac{\gamma^2(t) - \gamma^2(s)}{t - s}\gamma^1(s) -
    \frac{\gamma^1(t) - \gamma^1(s)}{t - s}\gamma^2(s)\right)}{t - s}$$
measuring the second-order contact remainder of a curve $\gamma : \mathbb{R} \to \mathbb{R}^3$. -/
def horizontalSecondOrderQuotient (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (t s : ℝ) : ℝ :=
  ((γ t 2 - γ s 2) / (t - s) +
    2 * (((γ t 1 - γ s 1) / (t - s)) * γ s 0 - ((γ t 0 - γ s 0) / (t - s)) * γ s 1)) /
    (t - s)

/-- Definitional unfolding of `horizontalSecondOrderQuotient`. -/
theorem horizontalSecondOrderQuotient_def (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (t s : ℝ) :
    horizontalSecondOrderQuotient γ t s =
      ((γ t 2 - γ s 2) / (t - s) +
        2 * (((γ t 1 - γ s 1) / (t - s)) * γ s 0 - ((γ t 0 - γ s 0) / (t - s)) * γ s 1)) /
        (t - s) := by
  rfl

/-- For `s ≠ t`, `horizontalSecondOrderQuotient γ t s` simplifies to the twisted vertical increment
divided by `(t - s) ^ 2`. -/
theorem horizontalSecondOrderQuotient_eq_div_sq (γ : ℝ → EuclideanSpace ℝ (Fin 3))
    {t s : ℝ} (hst : s ≠ t) :
    horizontalSecondOrderQuotient γ t s =
      (γ t 2 - γ s 2 + 2 * (γ t 1 * γ s 0 - γ t 0 * γ s 1)) / (t - s) ^ 2 := by
  have hd : t - s ≠ 0 := sub_ne_zero.mpr hst.symm
  rw [horizontalSecondOrderQuotient_def, eq_comm, div_eq_iff (pow_ne_zero 2 hd), sq, ← mul_assoc,
    div_mul_cancel₀ _ hd]
  field_simp [hd]
  ring

private lemma abs_sub_le_of_mem_uIcc {t s u : ℝ} (hu : u ∈ uIcc t s) :
    |u - t| ≤ |t - s| := by
  rw [abs_le]
  rcases mem_uIcc.mp hu with ⟨htu, hus⟩ | ⟨hsu, hut⟩
  · rw [abs_of_nonpos (sub_nonpos.mpr (htu.trans hus))]; constructor <;> linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr (hsu.trans hut))]; constructor <;> linarith

private lemma abs_image_sub_le_of_hasDerivWithinAt_Icc {f f' : ℝ → ℝ} {C t s : ℝ}
    (hf : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' u) (Icc 0 1) u)
    (ht : t ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1)
    (hbound : ∀ u ∈ uIcc t s, |f' u| ≤ C) :
    |f s - f t| ≤ C * |s - t| := by
  have hsub : uIcc t s ⊆ Icc (0 : ℝ) 1 := uIcc_subset_Icc ht hs
  have hf_uIcc : ∀ u ∈ uIcc t s, HasDerivWithinAt f (f' u) (uIcc t s) u :=
    fun u hu ↦ (hf u (hsub hu)).mono hsub
  have hnorm : ∀ u ∈ uIcc t s, ‖f' u‖ ≤ C := fun u hu ↦ Real.norm_eq_abs (f' u) ▸ hbound u hu
  simpa only [Real.norm_eq_abs] using
    (convex_uIcc t s).norm_image_sub_le_of_norm_hasDerivWithin_le
      hf_uIcc hnorm left_mem_uIcc right_mem_uIcc

private lemma uniform_linear_approx_of_contDiffOn {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (Icc 0 1)) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, |t - s| < δ →
      |derivWithin g (Icc 0 1) s - derivWithin g (Icc 0 1) t| ≤ η ∧
      |(g s - g t) - (s - t) * derivWithin g (Icc 0 1) t| ≤ η * |s - t| := by
  have hu : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  let dg : ℝ → ℝ := derivWithin g (Icc 0 1)
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (hg.continuousOn_derivWithin hu le_rfl)) η hη
  have hg_hd : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g (dg u) (Icc 0 1) u :=
    fun u hu_mem ↦ (hg.differentiableOn one_ne_zero u hu_mem).hasDerivWithinAt
  refine ⟨δ, hδ, fun t ht s hs hts ↦ ⟨?_, ?_⟩⟩
  · have hdist : dist s t < δ := by rwa [Real.dist_eq, abs_sub_comm]
    exact (Real.dist_eq (dg s) (dg t) ▸ hmod s hs t ht hdist).le
  · let h : ℝ → ℝ := fun u ↦ g u - u * dg t
    have hh_hd : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivWithinAt h (dg u - dg t) (Icc 0 1) u :=
      fun u hu_mem ↦ ((hg_hd u hu_mem).sub
        ((hasDerivWithinAt_id u (Icc 0 1)).mul_const (dg t))).congr_deriv (by ring)
    have hsub : uIcc t s ⊆ Icc (0 : ℝ) 1 := uIcc_subset_Icc ht hs
    have hbound : ∀ u ∈ uIcc t s, |dg u - dg t| ≤ η := fun u hu_mem ↦ by
      have hut : dist u t < δ :=
        Real.dist_eq u t ▸ (abs_sub_le_of_mem_uIcc hu_mem).trans_lt hts
      exact (Real.dist_eq (dg u) (dg t) ▸ hmod u (hsub hu_mem) t ht hut).le
    have hmvt := abs_image_sub_le_of_hasDerivWithinAt_Icc hh_hd ht hs hbound
    rwa [show h s - h t = (g s - g t) - (s - t) * dg t by dsimp only [h]; ring] at hmvt

private lemma exists_abs_derivWithin_bound_of_contDiffOn {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ContDiffOn ℝ 1 γ (Icc 0 1)) :
    ∃ M : ℝ, 1 ≤ M ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        |derivWithin (fun u ↦ γ u 0) (Icc 0 1) t| ≤ M ∧
        |derivWithin (fun u ↦ γ u 1) (Icc 0 1) t| ≤ M := by
  have hu : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.bddAbove_image (continuous_abs.comp_continuousOn
    (((contDiffOn_iff_coord.mp hγ) 0).continuousOn_derivWithin hu le_rfl))
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.bddAbove_image (continuous_abs.comp_continuousOn
    (((contDiffOn_iff_coord.mp hγ) 1).continuousOn_derivWithin hu le_rfl))
  refine ⟨max 1 (max M₀ M₁), le_max_left _ _, fun t ht ↦
    ⟨(hM₀ (mem_image_of_mem _ ht)).trans ((le_max_left M₀ M₁).trans (le_max_right 1 _)),
     (hM₁ (mem_image_of_mem _ ht)).trans ((le_max_right M₀ M₁).trans (le_max_right 1 _))⟩⟩

private theorem uniform_horizontalSecondOrderQuotient_of_contDiffOn_one
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ContDiffOn ℝ 1 γ (Icc 0 1)) (hhor : IsHorizontalOnIoo γ) :
    ∀ ε > 0, ∃ δ > 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      s ≠ t → |t - s| < δ → |horizontalSecondOrderQuotient γ t s| < ε := by
  intro ε hε
  obtain ⟨M, hM1, hM_bound⟩ := exists_abs_derivWithin_bound_of_contDiffOn hγ
  have hM_pos : 0 < M := zero_lt_one.trans_le hM1
  let η : ℝ := ε / (16 * M)
  have hη_pos : 0 < η := div_pos hε (by positivity)
  have hc (i : Fin 3) : ContDiffOn ℝ 1 (fun u ↦ γ u i) (Icc 0 1) :=
    (contDiffOn_iff_coord.mp hγ) i
  obtain ⟨δ₀, hδ₀, hap0⟩ := uniform_linear_approx_of_contDiffOn (hc 0) hη_pos
  obtain ⟨δ₁, hδ₁, hap1⟩ := uniform_linear_approx_of_contDiffOn (hc 1) hη_pos
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun t ht s hs hst hts ↦ ?_⟩
  let dg : Fin 3 → ℝ → ℝ := fun i ↦ derivWithin (fun u ↦ γ u i) (Icc 0 1)
  have hg_hd (i : Fin 3) :
      ∀ u ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun w ↦ γ w i) (dg i u) (Icc 0 1) u :=
    fun u hu_mem ↦ ((hc i).differentiableOn one_ne_zero u hu_mem).hasDerivWithinAt
  let F : ℝ → ℝ := fun u ↦ γ t 2 - γ u 2 + 2 * (γ t 1 * γ u 0 - γ t 0 * γ u 1)
  let F' : ℝ → ℝ := fun u ↦ 2 * ((γ u 0 - γ t 0) * dg 1 u - (γ u 1 - γ t 1) * dg 0 u)
  have hF_hd : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivWithinAt F (F' u) (Icc 0 1) u := fun u hu_mem ↦ by
    have hd2 := derivWithin_horizontal_of_contDiffOn hγ hhor hu_mem
    exact (((hasDerivWithinAt_const u (Icc 0 1) (γ t 2)).sub (hg_hd 2 u hu_mem)).add
      ((((hg_hd 0 u hu_mem).const_mul (γ t 1)).sub
        ((hg_hd 1 u hu_mem).const_mul (γ t 0))).const_mul 2)).congr_deriv
      (by dsimp only [F', dg]; rw [hd2]; ring)
  have hsub : uIcc t s ⊆ Icc (0 : ℝ) 1 := uIcc_subset_Icc ht hs
  have hF'_bound : ∀ u ∈ uIcc t s, |F' u| ≤ 8 * M * η * |t - s| := fun u hu_mem ↦ by
    have hu_Icc : u ∈ Icc (0 : ℝ) 1 := hsub hu_mem
    have hut_le : |u - t| ≤ |t - s| := abs_sub_le_of_mem_uIcc hu_mem
    have htu_le : |t - u| ≤ |t - s| := abs_sub_comm u t ▸ hut_le
    obtain ⟨hdg0_d, hlin0⟩ := hap0 t ht u hu_Icc (htu_le.trans_lt (hts.trans_le (min_le_left _ _)))
    obtain ⟨hdg1_d, hlin1⟩ := hap1 t ht u hu_Icc (htu_le.trans_lt (hts.trans_le (min_le_right _ _)))
    obtain ⟨hMt0, hMt1⟩ := hM_bound t ht
    obtain ⟨hMu0, hMu1⟩ := hM_bound u hu_Icc
    let e0 : ℝ := (γ u 0 - γ t 0) - (u - t) * dg 0 t
    let e1 : ℝ := (γ u 1 - γ t 1) - (u - t) * dg 1 t
    have hid : F' u = 2 * (e0 * dg 1 u - e1 * dg 0 u +
        (u - t) * dg 0 t * (dg 1 u - dg 1 t) - (u - t) * dg 1 t * (dg 0 u - dg 0 t)) := by
      dsimp only [F', e0, e1]; ring
    have ht1 : |e0 * dg 1 u| ≤ η * |t - s| * M := abs_mul e0 (dg 1 u) ▸
      mul_le_mul (hlin0.trans (mul_le_mul_of_nonneg_left hut_le hη_pos.le))
        hMu1 (abs_nonneg _) (by positivity)
    have ht2 : |e1 * dg 0 u| ≤ η * |t - s| * M := abs_mul e1 (dg 0 u) ▸
      mul_le_mul (hlin1.trans (mul_le_mul_of_nonneg_left hut_le hη_pos.le))
        hMu0 (abs_nonneg _) (by positivity)
    have hmul3 {a b c : ℝ} (ha : |a| ≤ |t - s|) (hb : |b| ≤ M) (hc : |c| ≤ η) :
        |a * b * c| ≤ |t - s| * M * η := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul ha hb (abs_nonneg _) (abs_nonneg _))
        hc (abs_nonneg _) (by positivity)
    have ht3 := hmul3 hut_le hMt0 hdg1_d
    have ht4 := hmul3 hut_le hMt1 hdg0_d
    have htri := (abs_sub (e0 * dg 1 u - e1 * dg 0 u + (u - t) * dg 0 t * (dg 1 u - dg 1 t))
      ((u - t) * dg 1 t * (dg 0 u - dg 0 t))).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)) le_rfl)
    rw [hid, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  have hmvt := abs_image_sub_le_of_hasDerivWithinAt_Icc hF_hd ht hs hF'_bound
  rw [show F t = 0 by dsimp only [F]; ring, sub_zero, abs_sub_comm s t, mul_assoc, ← sq,
    sq_abs] at hmvt
  have hsq_pos : 0 < (t - s) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hst.symm)
  rw [horizontalSecondOrderQuotient_eq_div_sq γ hst, abs_div, abs_of_pos hsq_pos,
    div_lt_iff₀ hsq_pos]
  have h8Mη : 8 * M * η = ε / 2 := by dsimp only [η]; field_simp [hM_pos.ne']; ring
  nlinarith

/-- Uniform vanishing of `horizontalSecondOrderQuotient γ t s` as `s → t` on `[0, 1]` for any
twice continuously differentiable horizontal curve `γ`. -/
theorem uniform_horizontalSecondOrderQuotient {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ContDiffOn ℝ 2 γ (Icc 0 1)) (hhor : IsHorizontalOnIoo γ) :
    ∀ ε > 0, ∃ δ > 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      s ≠ t → |t - s| < δ → |horizontalSecondOrderQuotient γ t s| < ε :=
  uniform_horizontalSecondOrderQuotient_of_contDiffOn_one (hγ.of_le one_le_two) hhor

/-- Pointwise vanishing of `horizontalSecondOrderQuotient γ t s` as `s → t` within
`Icc 0 1 \ {t}` for any twice continuously differentiable horizontal curve `γ` and `t ∈ [0, 1]`. -/
theorem tendsto_horizontalSecondOrderQuotient {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ContDiffOn ℝ 2 γ (Icc 0 1)) (hhor : IsHorizontalOnIoo γ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    Tendsto (horizontalSecondOrderQuotient γ t) (𝓝[Icc 0 1 \ {t}] t) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hunif⟩ := uniform_horizontalSecondOrderQuotient hγ hhor ε hε
  refine ⟨δ, hδ, fun s hs hdist ↦ ?_⟩
  simpa only [Real.dist_eq, sub_zero] using
    hunif t ht s hs.1 hs.2 (by rwa [Real.dist_eq, abs_sub_comm] at hdist)

/-- Two-sided punctured limit `horizontalSecondOrderQuotient γ t s → 0` as `s → t` (`s ≠ t`) at
every interior point `t ∈ (0, 1)` for a twice continuously differentiable horizontal curve `γ`. -/
theorem tendsto_horizontalSecondOrderQuotient_nhdsNE {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ContDiffOn ℝ 2 γ (Icc 0 1)) (hhor : IsHorizontalOnIoo γ) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    Tendsto (horizontalSecondOrderQuotient γ t) (𝓝[≠] t) (𝓝 0) :=
  (tendsto_horizontalSecondOrderQuotient hγ hhor (Ioo_subset_Icc_self ht)).mono_left
    (nhdsWithin_le_iff.mpr
      (inter_mem (mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)) self_mem_nhdsWithin))

/-! ### 3. Korányi Difference Quotients, Rectifiability, and Non-Horizontal Blow-Up -/

private lemma rpow_quarter_pow_four {x : ℝ} (hx : 0 ≤ x) : (x ^ ((1 : ℝ) / 4)) ^ 4 = x := by
  rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hx]; norm_num

private lemma pow_four_rpow_quarter {x : ℝ} (hx : 0 ≤ x) : (x ^ 4) ^ ((1 : ℝ) / 4) = x := by
  rw [← Real.rpow_natCast x 4, ← Real.rpow_mul hx]; norm_num

private lemma rpow_quarter_sub_le_of_le {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) :
    a ^ ((1 : ℝ) / 4) - b ^ ((1 : ℝ) / 4) ≤ (a - b) ^ ((1 : ℝ) / 4) := by
  have ha : 0 ≤ a := hb.trans hba
  have hsub : 0 ≤ a - b := sub_nonneg.mpr hba
  let u : ℝ := b ^ ((1 : ℝ) / 4)
  let v : ℝ := (a - b) ^ ((1 : ℝ) / 4)
  have hu : 0 ≤ u := Real.rpow_nonneg hb _
  have hv : 0 ≤ v := Real.rpow_nonneg hsub _
  have ha_le : a ≤ (u + v) ^ 4 := by
    have hexp : (u + v) ^ 4 =
        u ^ 4 + v ^ 4 + 4 * u ^ 3 * v + 6 * u ^ 2 * v ^ 2 + 4 * u * v ^ 3 := by ring
    linarith [rpow_quarter_pow_four hb, rpow_quarter_pow_four hsub,
      show 0 ≤ 4 * u ^ 3 * v + 6 * u ^ 2 * v ^ 2 + 4 * u * v ^ 3 by positivity]
  have hrpow := (Real.rpow_le_rpow ha ha_le (by positivity)).trans_eq
    (pow_four_rpow_quarter (by positivity : 0 ≤ u + v))
  dsimp only [u, v] at hrpow; linarith

private lemma abs_rpow_quarter_sub_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a ^ ((1 : ℝ) / 4) - b ^ ((1 : ℝ) / 4)| ≤ |a - b| ^ ((1 : ℝ) / 4) := by
  rcases le_total b a with hba | hab
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hb hba (by positivity))),
      abs_of_nonneg (sub_nonneg.mpr hba)]
    exact rpow_quarter_sub_le_of_le hb hba
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow ha hab (by positivity))),
      abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hab)]
    exact rpow_quarter_sub_le_of_le ha hab

private lemma koranyiDist_div_abs_sub_eq_rpow (γ : ℝ → EuclideanSpace ℝ (Fin 3))
    {t s : ℝ} (hst : s ≠ t) :
    koranyiDist (γ t) (γ s) / |t - s| =
      ((((γ t 0 - γ s 0) / (t - s)) ^ 2 + ((γ t 1 - γ s 1) / (t - s)) ^ 2) ^ 2 +
        (horizontalSecondOrderQuotient γ t s) ^ 2) ^ ((1 : ℝ) / 4) := by
  have hd : t - s ≠ 0 := sub_ne_zero.mpr hst.symm
  have habs_pos : 0 < |t - s| := abs_pos.mpr hd
  let R : ℝ := (((γ t 0 - γ s 0) / (t - s)) ^ 2 + ((γ t 1 - γ s 1) / (t - s)) ^ 2) ^ 2 +
    (horizontalSecondOrderQuotient γ t s) ^ 2
  have hR_nonneg : 0 ≤ R := by positivity
  have hpow4 : (koranyiDist (γ t) (γ s) / |t - s|) ^ 4 = (R ^ ((1 : ℝ) / 4)) ^ 4 := by
    have habs4 : |t - s| ^ 4 = (t - s) ^ 4 := by
      rw [show |t - s| ^ 4 = (|t - s| ^ 2) ^ 2 by ring, sq_abs]; ring
    rw [rpow_quarter_pow_four hR_nonneg, div_pow, habs4, koranyiDist_pow_four]
    dsimp only [R]; rw [horizontalSecondOrderQuotient_eq_div_sq γ hst]; field_simp [hd]
  exact (pow_left_inj₀ (div_nonneg (koranyiDist_nonneg _ _) habs_pos.le)
    (Real.rpow_nonneg hR_nonneg _) (by norm_num : 4 ≠ 0)).mp hpow4

private lemma ccSpeed_eq_rpow_quarter (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    ccSpeed γ t =
      (((derivWithin (fun u ↦ γ u 0) (Icc 0 1) t) ^ 2 +
        (derivWithin (fun u ↦ γ u 1) (Icc 0 1) t) ^ 2) ^ 2) ^ ((1 : ℝ) / 4) := by
  let B : ℝ := (derivWithin (fun u ↦ γ u 0) (Icc 0 1) t) ^ 2 +
    (derivWithin (fun u ↦ γ u 1) (Icc 0 1) t) ^ 2
  have hB : 0 ≤ B := by positivity
  have hpow4 : ccSpeed γ t ^ 4 = ((B ^ 2) ^ ((1 : ℝ) / 4)) ^ 4 := by
    rw [ccSpeed_def, show √B ^ 4 = (√B ^ 2) ^ 2 by ring, Real.sq_sqrt hB,
      rpow_quarter_pow_four (sq_nonneg B)]
  exact (pow_left_inj₀ (ccSpeed_nonneg γ t) (Real.rpow_nonneg (sq_nonneg B) _)
    (by norm_num : 4 ≠ 0)).mp hpow4

/-- Uniform convergence of the Korányi difference quotient `koranyiDist (γ t) (γ s) / |t - s|` to
the horizontal speed `ccSpeed γ t` on `[0, 1]` for any twice continuously differentiable horizontal
curve `γ`. -/
theorem uniform_koranyiDist_div_abs_sub {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ContDiffOn ℝ 2 γ (Icc 0 1)) (hhor : IsHorizontalOnIoo γ) :
    ∀ ε > 0, ∃ δ > 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      s ≠ t → |t - s| < δ → |koranyiDist (γ t) (γ s) / |t - s| - ccSpeed γ t| < ε := by
  intro ε hε
  have hc1 : ContDiffOn ℝ 1 γ (Icc 0 1) := hγ.of_le one_le_two
  obtain ⟨M, hM1, hM_bound⟩ := exists_abs_derivWithin_bound_of_contDiffOn hc1
  let K : ℝ := 16 * (M + 1) ^ 3
  have hK_pos : 0 < K := by positivity
  let η : ℝ := min 1 (ε ^ 4 / (4 * K))
  have hη_pos : 0 < η := lt_min one_pos (div_pos (pow_pos hε 4) (by positivity))
  have hη_le_one : η ≤ 1 := min_le_left _ _
  let ηQ : ℝ := (ε ^ 2) / 2
  obtain ⟨δ₀, hδ₀, hap0⟩ :=
    uniform_linear_approx_of_contDiffOn ((contDiffOn_iff_coord.mp hc1) 0) hη_pos
  obtain ⟨δ₁, hδ₁, hap1⟩ :=
    uniform_linear_approx_of_contDiffOn ((contDiffOn_iff_coord.mp hc1) 1) hη_pos
  obtain ⟨δ₂, hδ₂, hQ⟩ := uniform_horizontalSecondOrderQuotient hγ hhor ηQ (by positivity)
  refine ⟨min δ₀ (min δ₁ δ₂), lt_min hδ₀ (lt_min hδ₁ hδ₂), fun t ht s hs hst hts ↦ ?_⟩
  have hd : t - s ≠ 0 := sub_ne_zero.mpr hst.symm
  have habs_pos : 0 < |t - s| := abs_pos.mpr hd
  let q0 : ℝ := (γ t 0 - γ s 0) / (t - s)
  let q1 : ℝ := (γ t 1 - γ s 1) / (t - s)
  let d0 : ℝ := derivWithin (fun u ↦ γ u 0) (Icc 0 1) t
  let d1 : ℝ := derivWithin (fun u ↦ γ u 1) (Icc 0 1) t
  let Q : ℝ := horizontalSecondOrderQuotient γ t s
  obtain ⟨hd0_le, hd1_le⟩ := hM_bound t ht
  have hq_diff {x y d : ℝ} (hlin : |(y - x) - (s - t) * d| ≤ η * |s - t|) :
      |(x - y) / (t - s) - d| ≤ η := by
    have heq : |(y - x) - (s - t) * d| = |(x - y) / (t - s) - d| * |t - s| := by
      rw [← abs_mul, ← abs_neg]
      exact congrArg abs (by field_simp [hd]; ring)
    rw [heq, abs_sub_comm s t] at hlin
    exact le_of_mul_le_mul_right hlin habs_pos
  have hq0_diff : |q0 - d0| ≤ η :=
    hq_diff (hap0 t ht s hs (hts.trans_le (min_le_left _ _))).2
  have hq1_diff : |q1 - d1| ≤ η :=
    hq_diff (hap1 t ht s hs (hts.trans_le ((min_le_right _ _).trans (min_le_left _ _)))).2
  have hq0_le : |q0| ≤ M + 1 := by
    linarith [show |q0| ≤ |q0 - d0| + |d0| by simpa [sub_add_cancel] using abs_add_le (q0 - d0) d0]
  have hq1_le : |q1| ≤ M + 1 := by
    linarith [show |q1| ≤ |q1 - d1| + |d1| by simpa [sub_add_cancel] using abs_add_le (q1 - d1) d1]
  let A : ℝ := q0 ^ 2 + q1 ^ 2
  let B : ℝ := d0 ^ 2 + d1 ^ 2
  have hAB_diff : |A - B| ≤ 4 * (M + 1) * η := by
    have hp0 : |(q0 - d0) * (q0 + d0)| ≤ η * (2 * (M + 1)) := by
      rw [abs_mul]
      exact mul_le_mul hq0_diff (by linarith [abs_add_le q0 d0]) (abs_nonneg _) hη_pos.le
    have hp1 : |(q1 - d1) * (q1 + d1)| ≤ η * (2 * (M + 1)) := by
      rw [abs_mul]
      exact mul_le_mul hq1_diff (by linarith [abs_add_le q1 d1]) (abs_nonneg _) hη_pos.le
    rw [show A - B = (q0 - d0) * (q0 + d0) + (q1 - d1) * (q1 + d1) by dsimp only [A, B]; ring]
    linarith [abs_add_le ((q0 - d0) * (q0 + d0)) ((q1 - d1) * (q1 + d1))]
  have hAB_sum : |A + B| ≤ 4 * (M + 1) ^ 2 := by
    have hsq {x : ℝ} (hx : |x| ≤ M + 1) : x ^ 2 ≤ (M + 1) ^ 2 :=
      sq_abs x ▸ pow_le_pow_left₀ (abs_nonneg x) hx 2
    rw [abs_of_nonneg (by positivity : 0 ≤ A + B)]
    dsimp only [A, B]
    linarith [hsq hq0_le, hsq hq1_le, hsq (by linarith : |d0| ≤ M + 1),
      hsq (by linarith : |d1| ≤ M + 1)]
  have hQ_lt : |Q| < ηQ :=
    hQ t ht s hs hst (hts.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hQ_sq : Q ^ 2 < ε ^ 4 / 4 := by
    have hsq : Q ^ 2 < ηQ ^ 2 := sq_abs Q ▸ pow_lt_pow_left₀ hQ_lt (abs_nonneg Q) (by norm_num)
    exact hsq.trans_eq (by dsimp only [ηQ]; ring)
  have hA2B2 : |A ^ 2 - B ^ 2| ≤ ε ^ 4 / 4 := by
    have hmul : |A ^ 2 - B ^ 2| ≤ K * η := by
      rw [show A ^ 2 - B ^ 2 = (A - B) * (A + B) by ring, abs_mul]
      exact (mul_le_mul hAB_diff hAB_sum (abs_nonneg _) (by positivity)).trans_eq
        (by dsimp only [K]; ring)
    exact hmul.trans ((mul_le_mul_of_nonneg_left (min_le_right _ _) hK_pos.le).trans_eq
      (by field_simp [hK_pos.ne']))
  have htotal : |(A ^ 2 + Q ^ 2) - B ^ 2| < ε ^ 4 := by
    have htri : |(A ^ 2 + Q ^ 2) - B ^ 2| ≤ |A ^ 2 - B ^ 2| + Q ^ 2 := by
      rw [show (A ^ 2 + Q ^ 2) - B ^ 2 = (A ^ 2 - B ^ 2) + Q ^ 2 by ring]
      exact (abs_add_le _ _).trans (by rw [abs_of_nonneg (sq_nonneg Q)])
    linarith [pow_pos hε 4]
  rw [koranyiDist_div_abs_sub_eq_rpow γ hst, ccSpeed_eq_rpow_quarter γ t]
  refine (abs_rpow_quarter_sub_le (by positivity : 0 ≤ A ^ 2 + Q ^ 2) (sq_nonneg B)).trans_lt ?_
  calc |(A ^ 2 + Q ^ 2) - B ^ 2| ^ ((1 : ℝ) / 4) < (ε ^ 4) ^ ((1 : ℝ) / 4) :=
        Real.rpow_lt_rpow (abs_nonneg _) htotal (by positivity)
    _ = ε := by rw [← Real.rpow_natCast ε 4, ← Real.rpow_mul hε.le]; norm_num

/-- Multiplicative uniform approximation
`|koranyiDist (γ t) (γ s) - ccSpeed γ t * (|t - s|)| ≤ ε * |t - s|` valid for all `t, s ∈ [0, 1]`
(including `s = t`) when `|t - s| < δ`. -/
theorem uniform_abs_koranyiDist_sub_ccSpeed_mul {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ContDiffOn ℝ 2 γ (Icc 0 1)) (hhor : IsHorizontalOnIoo γ) :
    ∀ ε > 0, ∃ δ > 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      |t - s| < δ → |koranyiDist (γ t) (γ s) - ccSpeed γ t * (|t - s|)| ≤ ε * |t - s| := by
  intro ε hε
  obtain ⟨δ, hδ, hunif⟩ := uniform_koranyiDist_div_abs_sub hγ hhor ε hε
  refine ⟨δ, hδ, fun t ht s hs hts ↦ ?_⟩
  rcases eq_or_ne s t with rfl | hst
  · simp
  · have habs : 0 < |t - s| := abs_pos.mpr (sub_ne_zero.mpr hst.symm)
    have hlt := mul_lt_mul_of_pos_right (hunif t ht s hs hst hts) habs
    have heq : |koranyiDist (γ t) (γ s) / |t - s| - ccSpeed γ t| * |t - s| =
        |koranyiDist (γ t) (γ s) - ccSpeed γ t * (|t - s|)| := by
      rw [← abs_of_pos habs, ← abs_mul, abs_of_pos habs]
      exact congrArg abs (by field_simp [habs.ne'])
    exact (heq ▸ hlt).le

/-- Pointwise convergence of `koranyiDist (γ t) (γ s) / |t - s|` to `ccSpeed γ t` as `s → t` within
`Icc 0 1 \ {t}` for any twice continuously differentiable horizontal curve `γ` and `t ∈ [0, 1]`. -/
theorem tendsto_koranyiDist_div_abs_sub {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ContDiffOn ℝ 2 γ (Icc 0 1)) (hhor : IsHorizontalOnIoo γ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun s ↦ koranyiDist (γ t) (γ s) / |t - s|)
      (𝓝[Icc 0 1 \ {t}] t) (𝓝 (ccSpeed γ t)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hunif⟩ := uniform_koranyiDist_div_abs_sub hγ hhor ε hε
  refine ⟨δ, hδ, fun s hs hdist ↦ ?_⟩
  have hts : |t - s| < δ := by rwa [Real.dist_eq, abs_sub_comm] at hdist
  simpa only [Real.dist_eq] using hunif t ht s hs.1 hs.2 hts

/-- Two-sided punctured limit `koranyiDist (γ t) (γ s) / |t - s| → √(γ̇₀(t)² + γ̇₁(t)²)` as
`s → t` (`s ≠ t`) at every interior point `t ∈ (0, 1)` for a twice continuously differentiable
horizontal curve `γ`. -/
theorem tendsto_koranyiDist_div_abs_sub_Ioo {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ContDiffOn ℝ 2 γ (Icc 0 1)) (hhor : IsHorizontalOnIoo γ) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun s ↦ koranyiDist (γ t) (γ s) / |t - s|) (𝓝[≠] t)
      (𝓝 √((deriv (fun u ↦ γ u 0) t) ^ 2 + (deriv (fun u ↦ γ u 1) t) ^ 2)) := by
  rw [← ccSpeed_eq_of_mem_Ioo γ ht]
  refine (tendsto_koranyiDist_div_abs_sub hγ hhor (Ioo_subset_Icc_self ht)).mono_left ?_
  rw [nhdsWithin_le_iff]
  exact inter_mem (mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)) self_mem_nhdsWithin

/-- Every twice continuously differentiable horizontal curve on `[0, 1]` has finite Korányi length
`koranyiELength γ < ⊤`. -/
theorem koranyiELength_lt_top_of_contDiffOn_horizontal {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ContDiffOn ℝ 2 γ (Icc 0 1)) (hhor : IsHorizontalOnIoo γ) :
    koranyiELength γ < ⊤ := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.bddAbove_image
    (continuousOn_ccSpeed_of_contDiffOn (hγ.of_le one_le_two))
  let M : ℝ := max 0 M₀
  have hM_nonneg : 0 ≤ M := le_max_left _ _
  have hM_bound : ∀ t ∈ Icc (0 : ℝ) 1, ccSpeed γ t ≤ M := fun t ht ↦
    (hM₀ (mem_image_of_mem _ ht)).trans (le_max_right 0 M₀)
  obtain ⟨δ, hδ, hunif⟩ := uniform_abs_koranyiDist_sub_ccSpeed_mul hγ hhor 1 one_pos
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (1 / δ)
  have hN_pos_real : (0 : ℝ) < (N : ℝ) := (div_pos one_pos hδ).trans hN_gt
  have hmesh : 1 / (N : ℝ) < δ := (one_div_lt hN_pos_real hδ).mpr hN_gt
  let I : ℕ → ℝ := fun k ↦ (k : ℝ) / (N : ℝ)
  have hI_mono : Monotone I := fun j k hjk ↦
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hjk) hN_pos_real.le
  have hI0 : I 0 = 0 := by simp [I]
  have hIN : I N = 1 := div_self hN_pos_real.ne'
  let η : ℝ → HeisenbergKoranyi := toHeisenbergKoranyi ∘ γ
  have hLip_sub : ∀ k < N, LipschitzOnWith (Real.toNNReal (M + 1)) η (Icc (I k) (I (k + 1))) := by
    intro k hk
    refine LipschitzOnWith.of_dist_le_mul fun t ht s hs ↦ ?_
    have hsub_Icc : Icc (I k) (I (k + 1)) ⊆ Icc (0 : ℝ) 1 :=
      Icc_subset_Icc (div_nonneg (Nat.cast_nonneg k) hN_pos_real.le)
        (hIN ▸ hI_mono (Nat.succ_le_of_lt hk))
    have hts_lt : |t - s| < δ := by
      have hle : |t - s| ≤ I (k + 1) - I k := by
        rw [abs_le]; constructor <;> linarith [ht.1, ht.2, hs.1, hs.2]
      exact hle.trans_lt ((show I (k + 1) - I k = 1 / (N : ℝ) by
        dsimp only [I]; push_cast; ring) ▸ hmesh)
    have rapp := hunif t (hsub_Icc ht) s (hsub_Icc hs) hts_lt
    have htri : koranyiDist (γ t) (γ s) ≤
        |koranyiDist (γ t) (γ s) - ccSpeed γ t * (|t - s|)| + ccSpeed γ t * |t - s| :=
      (le_abs_self _).trans (by
        simpa only [sub_add_cancel, abs_of_nonneg (mul_nonneg (ccSpeed_nonneg γ t) (abs_nonneg _))]
          using abs_add_le (koranyiDist (γ t) (γ s) - ccSpeed γ t * (|t - s|))
            (ccSpeed γ t * |t - s|))
    have hspd := mul_le_mul_of_nonneg_right (hM_bound t (hsub_Icc ht)) (abs_nonneg (t - s))
    dsimp only [η, Function.comp_apply]
    rw [dist_toHeisenbergKoranyi, Real.coe_toNNReal (M + 1) (by positivity), Real.dist_eq]
    linarith
  rw [koranyiELength_eq_curveELengthOn, ← hI0, ← hIN]
  have hsum_add : ∀ m ≤ N, curveELengthOn η (I 0) (I m) < ⊤ := fun m hm ↦ by
    induction m with
    | zero => exact (curveELengthOn_self η (I 0)).trans_lt ENNReal.zero_lt_top
    | succ m ih =>
      have hm_lt : m < N := Nat.lt_of_succ_le hm
      rw [← curveELengthOn_add_curveELengthOn η (hI_mono (Nat.zero_le m))
        (hI_mono (Nat.le_succ m))]
      refine ENNReal.add_lt_top.mpr ⟨ih hm_lt.le, ?_⟩
      rw [← isRectifiableOn_iff, isRectifiableOn_iff_boundedVariationOn (hI_mono (Nat.le_succ m))]
      have hbv := (hLip_sub m hm_lt).locallyBoundedVariationOn (I m) (I (m + 1))
        (left_mem_Icc.mpr (hI_mono (Nat.le_succ m)))
        (right_mem_Icc.mpr (hI_mono (Nat.le_succ m)))
      rwa [inter_self] at hbv
  exact hsum_add N le_rfl

/-- Any continuously differentiable curve on `[0, 1]` that fails `IsHorizontalOnIoo` at some point
of `(0, 1)` has infinite Korányi length `koranyiELength γ = ⊤`. -/
theorem koranyiELength_eq_top_of_not_isHorizontalOnIoo {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ContDiffOn ℝ 1 γ (Icc 0 1)) (hnot : ¬ IsHorizontalOnIoo γ) :
    koranyiELength γ = ⊤ := by
  rw [isHorizontalOnIoo_iff] at hnot; push Not at hnot
  obtain ⟨t₀, ht₀, hne⟩ := hnot
  let D₀ : ℝ := deriv (fun s ↦ γ s 2) t₀ +
    2 * (deriv (fun s ↦ γ s 1) t₀ * γ t₀ 0 - deriv (fun s ↦ γ s 0) t₀ * γ t₀ 1)
  let c : ℝ := |D₀| / 2
  have hc_pos : 0 < c := half_pos (abs_pos.mpr fun h0 ↦ hne (by dsimp only [D₀] at h0; linarith))
  have hc_coord (i : Fin 3) : ContDiffOn ℝ 1 (fun u ↦ γ u i) (Icc 0 1) :=
    (contDiffOn_iff_coord.mp hγ) i
  have hdg_cont (i : Fin 3) : ContinuousAt (fun u ↦ deriv (fun w ↦ γ w i) u) t₀ := by
    refine (((hc_coord i).continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one)
      le_rfl).continuousAt (Icc_mem_nhds ht₀.1 ht₀.2)).congr ?_
    filter_upwards [isOpen_Ioo.mem_nhds ht₀] with u hu_mem
    exact derivWithin_Icc_eq_deriv_of_mem_Ioo _ hu_mem
  have hg_cont (i : Fin 3) : ContinuousAt (fun s ↦ γ s i) t₀ :=
    (hc_coord i).continuousOn.continuousAt (Icc_mem_nhds ht₀.1 ht₀.2)
  let Ψ : ℝ × ℝ → ℝ := fun p ↦
    deriv (fun w ↦ γ w 2) p.2 +
      2 * (deriv (fun w ↦ γ w 1) p.2 * γ p.1 0 - deriv (fun w ↦ γ w 0) p.2 * γ p.1 1)
  have hΨ_cont : ContinuousAt Ψ (t₀, t₀) :=
    (Tendsto.comp (hdg_cont 2) (continuous_snd.continuousAt (x := (t₀, t₀)))).add
      ((((Tendsto.comp (hdg_cont 1) (continuous_snd.continuousAt (x := (t₀, t₀)))).mul
        (Tendsto.comp (hg_cont 0) (continuous_fst.continuousAt (x := (t₀, t₀))))).sub
        ((Tendsto.comp (hdg_cont 0) (continuous_snd.continuousAt (x := (t₀, t₀)))).mul
          (Tendsto.comp (hg_cont 1) (continuous_fst.continuousAt (x := (t₀, t₀)))))).const_mul 2)
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.continuousAt_iff.mp hΨ_cont c hc_pos
  let r : ℝ := min (δ₁ / 2) (min (t₀ / 2) ((1 - t₀) / 2))
  have hr_pos : 0 < r :=
    lt_min (half_pos hδ₁) (lt_min (half_pos ht₀.1) (half_pos (sub_pos.mpr ht₀.2)))
  let a : ℝ := t₀ - r
  let b : ℝ := t₀ + r
  have hab : a < b := by dsimp only [a, b]; linarith
  have ha_pos : 0 < a := by
    have hr_lt : r ≤ t₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    dsimp only [a]; linarith [ht₀.1]
  have hb_lt_one : b < 1 := by
    have hr_lt : r ≤ (1 - t₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    dsimp only [b]; linarith [ht₀.2]
  have hsub_Ioo : Icc a b ⊆ Ioo (0 : ℝ) 1 :=
    fun u hu_mem ↦ ⟨ha_pos.trans_le hu_mem.1, hu_mem.2.trans_lt hb_lt_one⟩
  have hdist_lt {x : ℝ} (hx : x ∈ Icc a b) : dist x t₀ < δ₁ := by
    rcases hx with ⟨hx1, hx2⟩
    rw [Real.dist_eq, abs_lt]; dsimp only [a, b] at hx1 hx2
    constructor <;> linarith [min_le_left (δ₁ / 2) (min (t₀ / 2) ((1 - t₀) / 2))]
  have hΨ_close : ∀ s ∈ Icc a b, ∀ u ∈ Icc a b, |Ψ (s, u) - D₀| ≤ c := fun s hs u hu_m ↦ by
    have hp_dist : dist (s, u) (t₀, t₀) < δ₁ := by
      rw [Prod.dist_eq]; exact max_lt (hdist_lt hs) (hdist_lt hu_m)
    exact (Real.dist_eq (Ψ (s, u)) D₀ ▸ hball hp_dist).le
  have hver_lb : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      √(c * (t - s)) ≤ koranyiDist (γ t) (γ s) := fun s hs t ht hst ↦ by
    let ψ : ℝ → ℝ := fun u ↦
      (γ u 2 - γ s 2 + 2 * (γ u 1 * γ s 0 - γ u 0 * γ s 1)) - (u - s) * D₀
    have hψ_hd : ∀ u ∈ Icc a b, HasDerivWithinAt ψ (Ψ (s, u) - D₀) (Icc a b) u := fun u hu_m ↦ by
      have hu_Ioo := hsub_Ioo hu_m
      have hd (i : Fin 3) := (((hc_coord i).differentiableOn one_ne_zero).differentiableAt
        (Icc_mem_nhds hu_Ioo.1 hu_Ioo.2)).hasDerivAt
      exact (((((hd 2).sub_const (γ s 2)).add
        ((((hd 1).mul_const (γ s 0)).sub ((hd 0).mul_const (γ s 1))).const_mul 2)).sub
          (((hasDerivAt_id u).sub_const s).mul_const D₀)).congr_deriv
            (by dsimp only [Ψ]; ring)).hasDerivWithinAt
    have hnorm : ∀ u ∈ Icc a b, ‖Ψ (s, u) - D₀‖ ≤ c :=
      fun u hu_m ↦ Real.norm_eq_abs _ ▸ hΨ_close s hs u hu_m
    have hmvt : |ψ t - ψ s| ≤ c * |t - s| := by
      simpa only [Real.norm_eq_abs] using
        (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hψ_hd hnorm hs ht
    rw [show ψ s = 0 by dsimp only [ψ]; ring, sub_zero, abs_of_nonneg (sub_nonneg.mpr hst)] at hmvt
    let V : ℝ := γ t 2 - γ s 2 + 2 * (γ t 1 * γ s 0 - γ t 0 * γ s 1)
    have hV_lb : c * (t - s) ≤ |V| := by
      have htri : |(t - s) * D₀| ≤ |V - (t - s) * D₀| + |V| := by
        simpa only [sub_zero, abs_sub_comm] using abs_sub_le ((t - s) * D₀) V 0
      have htsD₀ : |(t - s) * D₀| = 2 * c * (t - s) := by
        rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hst)]; dsimp only [c]; ring
      change |V - (t - s) * D₀| ≤ c * (t - s) at hmvt; linarith
    exact (Real.sqrt_le_sqrt (hV_lb.trans (abs_vertical_le_sq_koranyiDist (γ t) (γ s)))).trans_eq
      (Real.sqrt_sq (koranyiDist_nonneg _ _))
  have hN_bound : ∀ N : ℕ, 0 < N →
      ENNReal.ofReal √((N : ℝ) * (c * (b - a))) ≤ koranyiELength γ := fun N hN ↦ by
    have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    let u : ℕ → ℝ := fun k ↦ a + ((min k N : ℕ) : ℝ) / (N : ℝ) * (b - a)
    have hu_mono : Monotone u := fun j k hjk ↦ by
      dsimp only [u]
      have hdiv := div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega : min j N ≤ min k N))
        hN_real.le
      linarith [mul_le_mul_of_nonneg_right hdiv (sub_pos.mpr hab).le]
    have hu_ab : ∀ k : ℕ, u k ∈ Icc a b := fun k ↦ by
      dsimp only [u]
      have h0 := div_nonneg (Nat.cast_nonneg (min k N)) hN_real.le
      have h1 := (div_le_one hN_real).mpr (Nat.cast_le.mpr (Nat.min_le_right k N))
      exact ⟨by nlinarith [sub_pos.mpr hab], by nlinarith [sub_pos.mpr hab]⟩
    have hsum_le := eVariationOn.sum_le (f := toHeisenbergKoranyi ∘ γ) hu_mono
      (fun k ↦ Ioo_subset_Icc_self (hsub_Ioo (hu_ab k))) (n := N)
    rw [← koranyiELength_def] at hsum_le
    have hterm : ∀ k ∈ Finset.range N,
        ENNReal.ofReal √(c * ((b - a) / (N : ℝ))) ≤
          edist (toHeisenbergKoranyi (γ (u (k + 1)))) (toHeisenbergKoranyi (γ (u k))) := by
      intro k hk
      have hk_lt : k < N := Finset.mem_range.mp hk
      have hdiff : u (k + 1) - u k = (b - a) / (N : ℝ) := by
        dsimp only [u]
        rw [Nat.min_eq_left hk_lt.le, Nat.min_eq_left (Nat.succ_le_of_lt hk_lt)]
        push_cast; ring
      rw [edist_toHeisenbergKoranyi, ← hdiff]
      exact ENNReal.ofReal_le_ofReal
        (hver_lb (u k) (hu_ab k) (u (k + 1)) (hu_ab (k + 1)) (hu_mono (Nat.le_succ k)))
    have hconst_sum :
        (∑ _k ∈ Finset.range N, ENNReal.ofReal √(c * ((b - a) / (N : ℝ)))) =
          ENNReal.ofReal √((N : ℝ) * (c * (b - a))) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast N,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
      congr 1
      have hsq : ((N : ℝ) * √(c * ((b - a) / (N : ℝ)))) ^ 2 =
          √((N : ℝ) * (c * (b - a))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        field_simp [hN_real.ne']
      exact (pow_left_inj₀ (by positivity) (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)).mp hsq
    exact hconst_sum ▸ (Finset.sum_le_sum hterm).trans hsum_le
  by_contra hne_top
  have hcba_pos : 0 < c * (b - a) := mul_pos hc_pos (sub_pos.mpr hab)
  let B : ℝ := (koranyiELength γ).toReal + 1
  have hB_pos : 0 < B := by positivity
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (B ^ 2 / (c * (b - a)))
  have hN_pos : 0 < N := Nat.cast_pos.mp ((div_pos (sq_pos_of_pos hB_pos) hcba_pos).trans hN_gt)
  have hB_le : B ≤ √((N : ℝ) * (c * (b - a))) :=
    Real.sqrt_sq hB_pos.le ▸ Real.sqrt_le_sqrt ((div_lt_iff₀ hcba_pos).mp hN_gt).le
  exact (calc koranyiELength γ = ENNReal.ofReal (koranyiELength γ).toReal :=
          (ENNReal.ofReal_toReal hne_top).symm
      _ < ENNReal.ofReal B :=
          (ENNReal.ofReal_lt_ofReal_iff hB_pos).mpr (by dsimp only [B]; linarith)
      _ ≤ ENNReal.ofReal √((N : ℝ) * (c * (b - a))) := ENNReal.ofReal_le_ofReal hB_le
      _ ≤ koranyiELength γ := hN_bound N hN_pos).false

/-- Exact horizontality criterion for twice continuously differentiable curves on `[0, 1]`:
`koranyiELength γ < ⊤` holds if and only if `IsHorizontalOnIoo γ`. -/
theorem koranyiELength_lt_top_iff_isHorizontalOnIoo {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ContDiffOn ℝ 2 γ (Icc 0 1)) :
    koranyiELength γ < ⊤ ↔ IsHorizontalOnIoo γ := by
  refine ⟨fun hlt ↦ ?_, koranyiELength_lt_top_of_contDiffOn_horizontal hγ⟩
  by_contra hnot
  exact hlt.ne (koranyiELength_eq_top_of_not_isHorizontalOnIoo (hγ.of_le one_le_two) hnot)

/-- A nondegenerate vertical Euclidean segment `euclideanLine 0 (mkR3 0 0 z)` (`z ≠ 0`) is not
horizontal on `(0, 1)`. -/
theorem not_isHorizontalOnIoo_vertical_euclideanLine {z : ℝ} (hz : z ≠ 0) :
    ¬ IsHorizontalOnIoo (euclideanLine 0 (mkR3 0 0 z)) := fun hhor ↦ by
  have h12 := (isHorizontalOnIoo_iff.mp hhor) (1 / 2) ⟨by norm_num, by norm_num⟩
  rw [show (fun s : ℝ ↦ euclideanLine 0 (mkR3 0 0 z) s 0) = fun _ ↦ 0 by
        funext s; simp [euclideanLine_def],
      show (fun s : ℝ ↦ euclideanLine 0 (mkR3 0 0 z) s 1) = fun _ ↦ 0 by
        funext s; simp [euclideanLine_def],
      show (fun s : ℝ ↦ euclideanLine 0 (mkR3 0 0 z) s 2) = fun s ↦ s * z by
        funext s; simp [euclideanLine_def]] at h12
  exact hz (by simpa using h12)

/-- Every nondegenerate vertical Euclidean segment `euclideanLine 0 (mkR3 0 0 z)` (`z ≠ 0`) is
smooth yet has infinite Korányi length `koranyiELength = ⊤`. -/
theorem koranyiELength_vertical_euclideanLine_eq_top {z : ℝ} (hz : z ≠ 0) :
    koranyiELength (euclideanLine 0 (mkR3 0 0 z)) = ⊤ :=
  koranyiELength_eq_top_of_not_isHorizontalOnIoo
    (contDiff_euclideanLine 0 (mkR3 0 0 z)).contDiffOn
    (not_isHorizontalOnIoo_vertical_euclideanLine hz)

/-! ### 4. Compactness, Coercivity, and Existence of Korányi-Shortest Curves -/

/-- Any Euclidean-compact subset `K ⊆ ℝ³` has compact image in `HeisenbergKoranyi` under the
Korányi metric. -/
theorem isCompact_toHeisenbergKoranyi_image {K : Set (EuclideanSpace ℝ (Fin 3))}
    (hK : IsCompact K) : IsCompact (toHeisenbergKoranyi '' K) :=
  hK.image continuous_toHeisenbergKoranyi

/-- Equivalence of compactness in Euclidean `ℝ³` and in `HeisenbergKoranyi`. -/
@[simp]
theorem isCompact_toHeisenbergKoranyi_image_iff {K : Set (EuclideanSpace ℝ (Fin 3))} :
    IsCompact (toHeisenbergKoranyi '' K) ↔ IsCompact K :=
  ⟨fun hK ↦ (show ofHeisenbergKoranyi '' (toHeisenbergKoranyi '' K) = K by ext; simp) ▸
    hK.image continuous_ofHeisenbergKoranyi, isCompact_toHeisenbergKoranyi_image⟩

/-- On any Euclidean-compact subset `K ⊆ ℝ³`, `toHeisenbergKoranyi` is uniformly continuous: for
every `ε > 0` there exists `δ > 0` such that `p, q ∈ K` and `dist p q < δ` imply
`koranyiDist p q < ε`. -/
theorem uniformContinuousOn_toHeisenbergKoranyi_of_isCompact
    {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsCompact K) :
    UniformContinuousOn toHeisenbergKoranyi K :=
  hK.uniformContinuousOn_of_continuous continuous_toHeisenbergKoranyi.continuousOn

/-- Large Euclidean distance implies large Korányi distance: for every basepoint `q ∈ ℝ³` and every
`Λ > 0`, there exists `Θ > 0` such that `Θ < dist p q` implies `Λ < koranyiDist p q`. -/
theorem exists_koranyiDist_gt_of_dist_gt (q : EuclideanSpace ℝ (Fin 3)) {Λ : ℝ} (hΛ : 0 < Λ) :
    ∃ Θ > 0, ∀ p : EuclideanSpace ℝ (Fin 3), Θ < dist p q → Λ < koranyiDist p q := by
  let Γ : ℝ := |q 0| + |q 1|
  have hΓ_nonneg : 0 ≤ Γ := by positivity
  let Θ : ℝ := √3 * (Λ + Λ ^ 2 + 2 * Γ * Λ + 1)
  have hsqrt3_pos : 0 < (√3 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨Θ, mul_pos hsqrt3_pos (by positivity), fun p hΘ ↦ ?_⟩
  have hΘ_div : Θ / √3 = Λ + Λ ^ 2 + 2 * Γ * Λ + 1 := by
    dsimp only [Θ]; field_simp [hsqrt3_pos.ne']
  have hmax := div_sqrt_three_lt_max_sub_of_lt_dist hΘ
  rcases lt_or_ge Λ (max (|p 0 - q 0|) (|p 1 - q 1|)) with hhoriz | hhoriz
  · rcases lt_max_iff.mp hhoriz with h0 | h1
    · exact h0.trans_le (abs_sub_coord0_le_koranyiDist p q)
    · exact h1.trans_le (abs_sub_coord1_le_koranyiDist p q)
  · have hp0 : |p 0 - q 0| ≤ Λ := (le_max_left _ _).trans hhoriz
    have hp1 : |p 1 - q 1| ≤ Λ := (le_max_right _ _).trans hhoriz
    have hp2 : Θ / √3 < |p 2 - q 2| := by
      rcases lt_max_iff.mp hmax with h0 | h12
      · nlinarith [hΘ_div]
      · rcases lt_max_iff.mp h12 with h1 | h2
        · nlinarith [hΘ_div]
        · exact h2
    have hpert : |2 * ((p 1 - q 1) * q 0 - (p 0 - q 0) * q 1)| ≤ 2 * Γ * Λ := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hsub_le := abs_sub ((p 1 - q 1) * q 0) ((p 0 - q 0) * q 1)
      rw [abs_mul, abs_mul] at hsub_le
      have hm1 := mul_le_mul_of_nonneg_right hp1 (abs_nonneg (q 0))
      have hm0 := mul_le_mul_of_nonneg_right hp0 (abs_nonneg (q 1))
      dsimp only [Γ]; linarith
    have hrev :
        |p 2 - q 2| ≤ |p 2 - q 2 + 2 * (p 1 * q 0 - p 0 * q 1)| +
          |2 * ((p 1 - q 1) * q 0 - (p 0 - q 0) * q 1)| :=
      (congrArg abs (by ring : p 2 - q 2 =
        (p 2 - q 2 + 2 * (p 1 * q 0 - p 0 * q 1)) -
          2 * ((p 1 - q 1) * q 0 - (p 0 - q 0) * q 1))).trans_le (abs_sub _ _)
    have hv := abs_vertical_le_sq_koranyiDist p q
    nlinarith [hΘ_div, koranyiDist_nonneg p q]

/-- Norm-difference formulation of `exists_koranyiDist_gt_of_dist_gt`: for every `q ∈ ℝ³` and
`Λ > 0`, there exists `Θ > 0` such that `Θ < ‖p - q‖` implies `Λ < koranyiDist p q`. -/
theorem exists_koranyiDist_gt_of_norm_sub_gt (q : EuclideanSpace ℝ (Fin 3)) {Λ : ℝ}
    (hΛ : 0 < Λ) :
    ∃ Θ > 0, ∀ p : EuclideanSpace ℝ (Fin 3), Θ < ‖p - q‖ → Λ < koranyiDist p q := by
  simp_rw [← dist_eq_norm]
  exact exists_koranyiDist_gt_of_dist_gt q hΛ

/-- Existence of a Korányi-shortest continuous curve (minimizing geodesic) between any two points
`p, q ∈ ℝ³`: there exists `γ ∈ ContinuousConnectingSet p q` of finite Korányi length attaining the
infimum of `koranyiELength` over all continuous connecting curves and satisfying
`IsShortestCurveOn` in `HeisenbergKoranyi`. -/
theorem exists_shortest_koranyi_curve (p q : EuclideanSpace ℝ (Fin 3)) :
    ∃ γ ∈ ContinuousConnectingSet p q,
      koranyiELength γ < ⊤ ∧
      koranyiELength γ = (⨅ γ' ∈ ContinuousConnectingSet p q, koranyiELength γ') ∧
      IsShortestCurveOn (toHeisenbergKoranyi ∘ γ) 0 1
        (toHeisenbergKoranyi p) (toHeisenbergKoranyi q) := by
  let γ₀ : ℝ → EuclideanSpace ℝ (Fin 3) := horizontalPolyCurve p q
  have hγ₀_c2 : ContDiffOn ℝ 2 γ₀ (Icc 0 1) := (contDiff_horizontalPolyCurve p q).contDiffOn
  have hfin₀ : koranyiELength γ₀ < ⊤ :=
    koranyiELength_lt_top_of_contDiffOn_horizontal hγ₀_c2
      (isHorizontalOnIoo_horizontalPolyCurve p q)
  have hγ₀_mem : γ₀ ∈ ContinuousConnectingSet p q :=
    mem_continuousConnectingSet_iff.mpr
      ⟨hγ₀_c2.continuousOn, horizontalPolyCurve_zero p q, horizontalPolyCurve_one p q⟩
  let η₀ : ℝ → HeisenbergKoranyi := toHeisenbergKoranyi ∘ γ₀
  have hη₀_conn : IsCurveConnectingOn η₀ 0 1 (toHeisenbergKoranyi p) (toHeisenbergKoranyi q) :=
    mem_continuousConnectingSet_iff_isCurveConnectingOn.mp hγ₀_mem
  have hη₀_fin : curveELengthOn η₀ 0 1 < ⊤ := koranyiELength_eq_curveELengthOn γ₀ ▸ hfin₀
  let L₀ : ℝ := koranyiLength γ₀
  have hL₀_nonneg : 0 ≤ L₀ := koranyiLength_nonneg γ₀
  have hofReal_L₀ : ENNReal.ofReal L₀ = curveELengthOn η₀ 0 1 := by
    dsimp only [η₀, L₀]
    rw [← koranyiELength_eq_curveELengthOn, koranyiLength_def, ENNReal.ofReal_toReal hfin₀.ne]
  let Λ : ℝ := L₀ + 1
  have hΛ_pos : 0 < Λ := by positivity
  obtain ⟨Θ, _, hΘ_coerc⟩ := exists_koranyiDist_gt_of_dist_gt p hΛ_pos
  let B : Set (EuclideanSpace ℝ (Fin 3)) := Metric.closedBall p Θ
  let E : Set HeisenbergKoranyi := toHeisenbergKoranyi '' B
  have hE_compact : IsCompact E := isCompact_toHeisenbergKoranyi_image (isCompact_closedBall p Θ)
  have hexit_lb : ∀ η' : ℝ → HeisenbergKoranyi,
      IsCurveConnectingOn η' 0 1 (toHeisenbergKoranyi p) (toHeisenbergKoranyi q) →
      ¬ MapsTo η' (Icc 0 1) E →
      curveELengthOn η₀ 0 1 < curveELengthOn η' 0 1 := by
    intro η' hconn' hnot_maps
    rw [MapsTo] at hnot_maps; push Not at hnot_maps
    obtain ⟨t, ht, ht_not⟩ := hnot_maps
    let r : EuclideanSpace ℝ (Fin 3) := ofHeisenbergKoranyi (η' t)
    have hr_not : r ∉ B := fun hr_mem ↦
      ht_not ⟨r, hr_mem, toHeisenbergKoranyi_ofHeisenbergKoranyi (η' t)⟩
    have hkor_gt : Λ < koranyiDist r p :=
      hΘ_coerc r (not_le.mp (Metric.mem_closedBall.not.mp hr_not))
    have h0_eq : η' 0 = toHeisenbergKoranyi p := (isCurveConnectingOn_iff.mp hconn').2.1
    have hed : ENNReal.ofReal Λ ≤ curveELengthOn η' 0 1 := by
      have h1 : ENNReal.ofReal Λ ≤ edist (η' 0) (η' t) := by
        rw [h0_eq, ← toHeisenbergKoranyi_ofHeisenbergKoranyi (η' t),
          edist_toHeisenbergKoranyi, koranyiDist_comm]
        exact ENNReal.ofReal_le_ofReal hkor_gt.le
      exact h1.trans ((edist_le_curveELengthOn η' ht.1).trans
        (curveELengthOn_mono_Icc η' le_rfl ht.1 ht.2))
    exact ((hofReal_L₀ ▸ (ENNReal.ofReal_lt_ofReal_iff hΛ_pos).mpr
      (by dsimp only [Λ]; linarith))).trans_le hed
  have hη₀_maps : MapsTo η₀ (Icc 0 1) E := by
    by_contra hnot; exact (hexit_lb η₀ hη₀_conn hnot).false
  obtain ⟨η, hη_conn, _, hη_fin, _, hη_min_E⟩ :=
    exists_shortestCurve_in_compact hE_compact hη₀_conn hη₀_maps hη₀_fin
  let γ : ℝ → EuclideanSpace ℝ (Fin 3) := ofHeisenbergKoranyi ∘ η
  have hcomp : toHeisenbergKoranyi ∘ γ = η := by
    funext t; exact toHeisenbergKoranyi_ofHeisenbergKoranyi (η t)
  have hγ_mem : γ ∈ ContinuousConnectingSet p q :=
    ofHeisenbergKoranyi_comp_mem_continuousConnectingSet hη_conn
  have hγ_fin : koranyiELength γ < ⊤ := by rwa [koranyiELength_ofHeisenbergKoranyi_comp]
  have hη_min_all : ∀ η' : ℝ → HeisenbergKoranyi,
      IsCurveConnectingOn η' 0 1 (toHeisenbergKoranyi p) (toHeisenbergKoranyi q) →
      curveELengthOn η 0 1 ≤ curveELengthOn η' 0 1 := fun η' hconn' ↦ by
    by_cases hmaps' : MapsTo η' (Icc 0 1) E
    · exact hη_min_E η' hconn' hmaps'
    · exact (hη_min_E η₀ hη₀_conn hη₀_maps).trans (hexit_lb η' hconn' hmaps').le
  have hshort : IsShortestCurveOn (toHeisenbergKoranyi ∘ γ) 0 1
      (toHeisenbergKoranyi p) (toHeisenbergKoranyi q) := by
    rw [hcomp, isShortestCurveOn_zero_one_iff]
    exact ⟨hη_conn, fun η' hconn' ↦ hη_min_all η' hconn'⟩
  have hinf : koranyiELength γ = ⨅ γ' ∈ ContinuousConnectingSet p q, koranyiELength γ' :=
    le_antisymm
      (le_iInf₂ fun γ' hγ' ↦ by
        rw [koranyiELength_ofHeisenbergKoranyi_comp, koranyiELength_eq_curveELengthOn]
        exact hη_min_all (toHeisenbergKoranyi ∘ γ')
          (mem_continuousConnectingSet_iff_isCurveConnectingOn.mp hγ'))
      (iInf₂_le γ hγ_mem)
  exact ⟨γ, hγ_mem, hγ_fin, hinf, hshort⟩

/-- Real-valued attainment of minimal Korányi curve length: between any two points `p, q ∈ ℝ³`,
there exists a continuous curve `γ ∈ ContinuousConnectingSet p q` of finite Korányi length
attaining `sInf (koranyiLength '' {γ' ∈ ContinuousConnectingSet p q | koranyiELength γ' < ⊤})`. -/
theorem exists_shortest_koranyiLength_curve (p q : EuclideanSpace ℝ (Fin 3)) :
    ∃ γ ∈ ContinuousConnectingSet p q,
      koranyiELength γ < ⊤ ∧
      koranyiLength γ =
        sInf (koranyiLength '' {γ' ∈ ContinuousConnectingSet p q | koranyiELength γ' < ⊤}) ∧
      ∀ γ' ∈ ContinuousConnectingSet p q, koranyiELength γ' < ⊤ →
        koranyiLength γ ≤ koranyiLength γ' := by
  obtain ⟨γ, hγ_mem, hγ_fin, hγ_inf, _⟩ := exists_shortest_koranyi_curve p q
  have hle : ∀ γ' ∈ ContinuousConnectingSet p q, koranyiELength γ' < ⊤ →
      koranyiLength γ ≤ koranyiLength γ' := fun γ' hγ'_mem hγ'_fin ↦ by
    rw [koranyiLength_def, koranyiLength_def]
    exact ENNReal.toReal_mono hγ'_fin.ne (hγ_inf ▸ iInf₂_le γ' hγ'_mem)
  have hbdd : BddBelow
      (koranyiLength '' {γ' ∈ ContinuousConnectingSet p q | koranyiELength γ' < ⊤}) :=
    ⟨0, by rintro _ ⟨γ', _, rfl⟩; exact koranyiLength_nonneg γ'⟩
  have hsInf : koranyiLength γ =
      sInf (koranyiLength '' {γ' ∈ ContinuousConnectingSet p q | koranyiELength γ' < ⊤}) :=
    le_antisymm
      (le_csInf ⟨koranyiLength γ, γ, ⟨hγ_mem, hγ_fin⟩, rfl⟩
        (by rintro _ ⟨γ', ⟨hγ'_mem, hγ'_fin⟩, rfl⟩; exact hle γ' hγ'_mem hγ'_fin))
      (csInf_le hbdd ⟨γ, ⟨hγ_mem, hγ_fin⟩, rfl⟩)
  exact ⟨γ, hγ_mem, hγ_fin, hsInf, hle⟩

end Papers.arxiv_2211_04412

end
