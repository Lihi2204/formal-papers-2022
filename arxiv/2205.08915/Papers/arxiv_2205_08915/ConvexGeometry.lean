module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henrik Wilming, "Correlations in typicality
   and an affirmative solution to the exact catalytic entropy conjecture", arXiv:2205.08915
   (v1), https://arxiv.org/abs/2205.08915, DOI: https://doi.org/10.22331/q-2022-11-10-858.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Convex Geometry Separation and Ball Distance Lemmas

This module formalizes the convex geometry ingredients from Henrik Wilming,
*"Correlations in typicality and an affirmative solution to the exact catalytic entropy
conjecture"*, `arXiv:2205.08915v2`, showing that if every point in an open ball of radius `\delta`
around `y` has distance at most `\varepsilon < \delta` (in particular `\varepsilon < \delta / 2`)
to a nonempty closed convex set `S`, then `y \in S`, together with the interior-point corollary in
real normed spaces and an affine-subspace variant used for trace-preserving quantum states.

## Main declarations

* `Papers.arxiv_2205_08915.mem_of_ball_infDist_le_normed`: in any real normed space, if a
  nonempty closed convex set `S` is within infimal distance `\varepsilon < \delta` of every point
  in `Metric.ball y \delta`, then `y \in S`.
* `Papers.arxiv_2205_08915.mem_of_ball_infDist_le_inner`: real inner product space specialization
  of `mem_of_ball_infDist_le_normed`.
* `Papers.arxiv_2205_08915.mem_of_ball_infDist_le_inner_half`: real inner product space
  specialization under `\varepsilon < \delta / 2`.
* `Papers.arxiv_2205_08915.mem_of_ball_infDist_le_euclidean`: Euclidean space family formulation
  for `\varepsilon < \delta / 2` with non-strict distance bound.
* `Papers.arxiv_2205_08915.mem_of_ball_infDist_lt_euclidean`: Euclidean space family formulation
  for `\varepsilon < \delta / 2` with strict distance bound.
* `Papers.arxiv_2205_08915.exists_eps_mem_of_interior_normed`: if a family of nonempty closed
  convex sets `C_fam \varepsilon` approximates every point of `C` within `\varepsilon`, then any
  `y \in interior C` lies in `C_fam \varepsilon` for all sufficiently small `\varepsilon > 0`.
* `Papers.arxiv_2205_08915.exists_eps_mem_of_interior_normed_lt`: strict-bound version of
  `exists_eps_mem_of_interior_normed`.
* `Papers.arxiv_2205_08915.mem_of_affine_ball_infDist_le`: affine-subspace ball version for a
  nonempty closed convex set `S \subseteq \{x \mid x - y \in V_0\}`.

## Source correspondence

Read against `exact_solution_cec.tex` (`arXiv:2205.08915v2`):

* Lemma 6 (`\label{lemma:convex}`, lines 280–292) ->
  `Papers.arxiv_2205_08915.mem_of_ball_infDist_le_euclidean`,
  `Papers.arxiv_2205_08915.mem_of_ball_infDist_lt_euclidean`,
  `Papers.arxiv_2205_08915.mem_of_ball_infDist_le_inner`,
  `Papers.arxiv_2205_08915.mem_of_ball_infDist_le_inner_half`,
  `Papers.arxiv_2205_08915.mem_of_ball_infDist_le_normed`.
* Corollary 7 (`\label{cor:convex}`, lines 293–303) ->
  `Papers.arxiv_2205_08915.exists_eps_mem_of_interior_normed`,
  `Papers.arxiv_2205_08915.exists_eps_mem_of_interior_normed_lt`,
  `Papers.arxiv_2205_08915.mem_of_affine_ball_infDist_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_08915

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In a real normed space, if `f` is a continuous linear functional and `0 ≤ M < ‖f‖`, there
exists a nonzero vector `w` such that `M * ‖w‖ < f w`. -/
private lemma exists_pos_norm_and_mul_lt_apply (f : StrongDual ℝ E) {M : ℝ} (hM_nonneg : 0 ≤ M)
    (hM_lt : M < ‖f‖) : ∃ w : E, 0 < ‖w‖ ∧ M * ‖w‖ < f w := by
  have h_ex : ∃ v : E, M * ‖v‖ < ‖f v‖ := by
    by_contra! h_le
    exact hM_lt.not_ge (f.opNorm_le_bound hM_nonneg h_le)
  rcases h_ex with ⟨v, hv⟩
  rw [Real.norm_eq_abs] at hv
  rcases lt_abs.mp hv with hv_pos | hv_neg
  · refine ⟨v, ?_, hv_pos⟩
    by_contra! hv_zero
    have hv0 : v = 0 := norm_le_zero_iff.mp hv_zero
    simp [hv0] at hv_pos
  · refine ⟨-v, ?_, ?_⟩
    · rw [norm_neg]
      by_contra! hv_zero
      have hv0 : v = 0 := norm_le_zero_iff.mp hv_zero
      simp [hv0] at hv_neg
    · rw [norm_neg, map_neg]
      exact hv_neg

/-- In any real normed space `E`, if `S` is a nonempty, closed, and convex set such that every
point `x` in the open ball `Metric.ball y δ` of radius `δ > 0` around `y` has infimal distance
`Metric.infDist x S ≤ ε` with `ε < δ`, then `y ∈ S`. -/
theorem mem_of_ball_infDist_le_normed {S : Set E} (hS_ne : S.Nonempty) (hS_closed : IsClosed S)
    (hS_conv : Convex ℝ S) {y : E} {δ ε : ℝ} (hδ : 0 < δ) (hεδ : ε < δ)
    (hball : ∀ x ∈ Metric.ball y δ, Metric.infDist x S ≤ ε) : y ∈ S := by
  by_contra hy
  obtain ⟨f, u, hfS, hfy⟩ := geometric_hahn_banach_closed_point hS_conv hS_closed hy
  obtain ⟨c₀, hc₀⟩ := hS_ne
  have hS_ne' : S.Nonempty := ⟨c₀, hc₀⟩
  have hf_ne : f ≠ 0 := by
    intro hf0
    have h1 := hfS c₀ hc₀
    simp [hf0] at h1 hfy
    linarith
  have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf_ne
  let ε' : ℝ := max ε 0
  have hε'_nonneg : 0 ≤ ε' := le_max_right ε 0
  have hε_le : ε ≤ ε' := le_max_left ε 0
  have hε'δ : ε' < δ := max_lt hεδ hδ
  let r : ℝ := (ε' + δ) / 2
  have hr_pos : 0 < r := by positivity
  have hε'r : ε' < r := by dsimp [r]; linarith
  have hrδ : r < δ := by dsimp [r]; linarith
  let M : ℝ := (ε' / r) * ‖f‖
  have hM_nonneg : 0 ≤ M := by positivity
  have hM_lt : M < ‖f‖ := by
    dsimp [M]
    have hdiv : ε' / r < 1 := (div_lt_one hr_pos).mpr hε'r
    nlinarith
  obtain ⟨w, hw_pos, hw_lt⟩ := exists_pos_norm_and_mul_lt_apply f hM_nonneg hM_lt
  let z : E := y + (r / ‖w‖) • w
  have hz_ball : z ∈ Metric.ball y δ := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : z - y = (r / ‖w‖) • w := add_sub_cancel_left y ((r / ‖w‖) • w)
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr_pos hw_pos),
      div_mul_cancel₀ r hw_pos.ne']
    exact hrδ
  have h_inf_le : Metric.infDist z S ≤ ε' := (hball z hz_ball).trans hε_le
  have h_le_inf : (r / ‖w‖) * f w / ‖f‖ ≤ Metric.infDist z S := by
    refine (Metric.le_infDist hS_ne').mpr fun c hc ↦ ?_
    have hfc : f c < f y := (hfS c hc).trans hfy
    have h_fzc : (r / ‖w‖) * f w < f (z - c) := by
      have h_eq : f (z - c) = f y - f c + (r / ‖w‖) * f w := by
        dsimp [z]
        rw [map_sub, map_add, map_smul, smul_eq_mul]
        ring
      linarith
    have h_op : f (z - c) ≤ ‖f‖ * dist z c := by
      rw [dist_eq_norm]
      exact (le_abs_self (f (z - c))).trans (by simpa [Real.norm_eq_abs] using f.le_opNorm (z - c))
    rw [div_le_iff₀ hf_pos, mul_comm]
    linarith
  have h_le : (r / ‖w‖) * f w / ‖f‖ ≤ ε' := h_le_inf.trans h_inf_le
  have h_gt : ε' < (r / ‖w‖) * f w / ‖f‖ := by
    rw [lt_div_iff₀ hf_pos, ← div_lt_iff₀' (div_pos hr_pos hw_pos)]
    have h_eq : ε' * ‖f‖ / (r / ‖w‖) = M * ‖w‖ := by
      dsimp [M]
      field_simp
    linarith
  linarith

/-- In any real normed space `E`, given a submodule `V₀`, a point `y : E`, and a nonempty closed
convex subset `S ⊆ {x | x - y ∈ V₀}`, if `0 < δ`, `ε < δ`, and every point `x` in the affine ball
`x - y ∈ V₀` with `dist x y < δ` satisfies `Metric.infDist x S ≤ ε`, then `y ∈ S`. -/
theorem mem_of_affine_ball_infDist_le {V₀ : Submodule ℝ E} {y : E} {S : Set E}
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    (hSV : ∀ s ∈ S, s - y ∈ V₀) {δ ε : ℝ} (hδ : 0 < δ) (hεδ : ε < δ)
    (hball : ∀ x, x - y ∈ V₀ → dist x y < δ → Metric.infDist x S ≤ ε) : y ∈ S := by
  let T : V₀ → E := fun v ↦ (v : E) + y
  let S₀ : Set V₀ := T ⁻¹' S
  have hS₀_ne : S₀.Nonempty := by
    rcases hS_ne with ⟨s, hs⟩
    refine ⟨⟨s - y, hSV s hs⟩, ?_⟩
    change (s - y) + y ∈ S
    simpa using hs
  have hS₀_closed : IsClosed S₀ :=
    hS_closed.preimage (continuous_subtype_val.add continuous_const)
  have hS₀_conv : Convex ℝ S₀ := by
    intro u hu w hw a b ha hb hab
    change ((a • u + b • w : V₀) : E) + y ∈ S
    have h_eq : ((a • u + b • w : V₀) : E) + y =
        a • ((u : E) + y) + b • ((w : E) + y) := by
      calc
        (a • (u : E) + b • (w : E)) + y =
            (a • (u : E) + b • (w : E)) + (a + b) • y := by rw [hab, one_smul]
        _ = a • ((u : E) + y) + b • ((w : E) + y) := by
            rw [add_smul, smul_add, smul_add]
            abel
    rw [h_eq]
    exact hS_conv hu hw ha hb hab
  have h0_mem : (0 : V₀) ∈ S₀ := by
    refine mem_of_ball_infDist_le_normed hS₀_ne hS₀_closed hS₀_conv hδ hεδ fun v hv ↦ ?_
    rw [Metric.mem_ball, dist_zero_right] at hv
    have hTv_sub : T v - y ∈ V₀ := by
      dsimp [T]
      simp
    have hTv_dist : dist (T v) y < δ := by
      dsimp [T]
      rw [dist_eq_norm, add_sub_cancel_right]
      exact hv
    have h_inf_le : Metric.infDist v S₀ ≤ Metric.infDist (T v) S := by
      refine (Metric.le_infDist hS_ne).mpr fun s hs ↦ ?_
      let c : V₀ := ⟨s - y, hSV s hs⟩
      have hc : c ∈ S₀ := by
        change (s - y) + y ∈ S
        simpa using hs
      have h_dist_eq : dist v c = dist (T v) s := by
        dsimp [T, c]
        rw [Subtype.dist_eq, dist_eq_norm, dist_eq_norm, sub_sub_eq_add_sub]
      rw [← h_dist_eq]
      exact Metric.infDist_le_dist_of_mem hc
    exact h_inf_le.trans (hball (T v) hTv_sub hTv_dist)
  have h0_mem' : ((0 : V₀) : E) + y ∈ S := h0_mem
  simpa using h0_mem'

/-- If `C` is a subset of a real normed space `V` and `C_fam : ℝ → Set V` is a family of
nonempty, closed, convex sets such that `Metric.infDist x (C_fam ε) ≤ ε` for every `x ∈ C` and
`ε > 0`, then for any interior point `y ∈ interior C` there exists `ε₀ > 0` such that
`y ∈ C_fam ε` for all `ε ∈ Set.Ioo 0 ε₀`. -/
theorem exists_eps_mem_of_interior_normed {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {C : Set V} {C_fam : ℝ → Set V}
    (hC_fam : ∀ ε > 0, (C_fam ε).Nonempty ∧ IsClosed (C_fam ε) ∧ Convex ℝ (C_fam ε))
    (hdist : ∀ ε > 0, ∀ x ∈ C, Metric.infDist x (C_fam ε) ≤ ε)
    {y : V} (hy : y ∈ interior C) :
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo 0 ε₀, y ∈ C_fam ε := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hy
  obtain ⟨δ, hδ, hball⟩ := hy
  refine ⟨δ, hδ, fun ε hε ↦ ?_⟩
  obtain ⟨h_ne, h_closed, h_conv⟩ := hC_fam ε hε.1
  exact mem_of_ball_infDist_le_normed h_ne h_closed h_conv hδ hε.2
    fun x hx ↦ hdist ε hε.1 x (hball hx)

/-- If `C` is a subset of a real normed space `V` and `C_fam : ℝ → Set V` is a family of
nonempty, closed, convex sets such that `Metric.infDist x (C_fam ε) < ε` for every `x ∈ C` and
`ε > 0`, then for any interior point `y ∈ interior C` there exists `ε₀ > 0` such that
`y ∈ C_fam ε` for all `ε ∈ Set.Ioo 0 ε₀`. -/
theorem exists_eps_mem_of_interior_normed_lt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {C : Set V} {C_fam : ℝ → Set V}
    (hC_fam : ∀ ε > 0, (C_fam ε).Nonempty ∧ IsClosed (C_fam ε) ∧ Convex ℝ (C_fam ε))
    (hdist : ∀ ε > 0, ∀ x ∈ C, Metric.infDist x (C_fam ε) < ε)
    {y : V} (hy : y ∈ interior C) :
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo 0 ε₀, y ∈ C_fam ε :=
  exists_eps_mem_of_interior_normed hC_fam (fun ε hε x hx ↦ (hdist ε hε x hx).le) hy

end NormedSpace

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- In any real inner product space `E`, if `S` is a nonempty, closed, and convex set such that
every point `x ∈ Metric.ball y δ` with `δ > 0` satisfies `Metric.infDist x S ≤ ε` with `ε < δ`,
then `y ∈ S`. -/
theorem mem_of_ball_infDist_le_inner {S : Set E} (hS_ne : S.Nonempty) (hS_closed : IsClosed S)
    (hS_conv : Convex ℝ S) {y : E} {δ ε : ℝ} (hδ : 0 < δ) (hεδ : ε < δ)
    (hball : ∀ x ∈ Metric.ball y δ, Metric.infDist x S ≤ ε) : y ∈ S :=
  mem_of_ball_infDist_le_normed hS_ne hS_closed hS_conv hδ hεδ hball

/-- In any real inner product space `E`, if `S` is a nonempty, closed, and convex set such that
every point `x ∈ Metric.ball y δ` with `δ > 0` satisfies `Metric.infDist x S ≤ ε` with
`ε < δ / 2`, then `y ∈ S`. -/
theorem mem_of_ball_infDist_le_inner_half {S : Set E} (hS_ne : S.Nonempty)
    (hS_closed : IsClosed S) (hS_conv : Convex ℝ S) {y : E} {δ ε : ℝ} (hδ : 0 < δ)
    (hεδ : ε < δ / 2) (hball : ∀ x ∈ Metric.ball y δ, Metric.infDist x S ≤ ε) : y ∈ S :=
  mem_of_ball_infDist_le_inner hS_ne hS_closed hS_conv hδ (by linarith) hball

end InnerProductSpace

section EuclideanSpace

variable {d : ℕ}

/-- In `EuclideanSpace ℝ (Fin d)`, if `C : ℝ → Set (EuclideanSpace ℝ (Fin d))` is a family of
sets such that `C ε` is nonempty, closed, and convex, every `x ∈ Metric.ball y δ` with `δ > 0`
has Euclidean distance `Metric.infDist x (C ε) ≤ ε`, and `ε < δ / 2`, then `y ∈ C ε`. -/
theorem mem_of_ball_infDist_le_euclidean {C : ℝ → Set (EuclideanSpace ℝ (Fin d))}
    {y : EuclideanSpace ℝ (Fin d)} {δ ε : ℝ} (hC_ne : (C ε).Nonempty)
    (hC_closed : IsClosed (C ε)) (hC_conv : Convex ℝ (C ε)) (hδ : 0 < δ) (hεδ : ε < δ / 2)
    (hball : ∀ x ∈ Metric.ball y δ, Metric.infDist x (C ε) ≤ ε) : y ∈ C ε :=
  mem_of_ball_infDist_le_inner_half hC_ne hC_closed hC_conv hδ hεδ hball

/-- In `EuclideanSpace ℝ (Fin d)`, if `C : ℝ → Set (EuclideanSpace ℝ (Fin d))` is a family of
sets such that `C ε` is nonempty, closed, and convex, every `x ∈ Metric.ball y δ` with `δ > 0`
has Euclidean distance `Metric.infDist x (C ε) < ε`, and `ε < δ / 2`, then `y ∈ C ε`. -/
theorem mem_of_ball_infDist_lt_euclidean {C : ℝ → Set (EuclideanSpace ℝ (Fin d))}
    {y : EuclideanSpace ℝ (Fin d)} {δ ε : ℝ} (hC_ne : (C ε).Nonempty)
    (hC_closed : IsClosed (C ε)) (hC_conv : Convex ℝ (C ε)) (hδ : 0 < δ) (hεδ : ε < δ / 2)
    (hball : ∀ x ∈ Metric.ball y δ, Metric.infDist x (C ε) < ε) : y ∈ C ε :=
  mem_of_ball_infDist_le_euclidean hC_ne hC_closed hC_conv hδ hεδ
    fun x hx ↦ (hball x hx).le

end EuclideanSpace

end Papers.arxiv_2205_08915

end
