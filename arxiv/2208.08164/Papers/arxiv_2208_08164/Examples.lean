module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabeau Birindelli, Giulio Galise, Hitoshi
   Ishii, "Propagation of minima for nonlocal operators", arXiv:2208.08164 (v1),
   https://arxiv.org/abs/2208.08164v1, DOI: https://doi.org/10.1017/prm.2023.49. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_08164.SupersolConstructions

import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Segment

/-!
# Counterexamples to the Strong Maximum Principle and Separating Geometric Examples

This module formalizes the counterexamples in Birindelli, Galise, and Ishii (`arXiv:2208.08164v1`):

1. **Failure of the strong maximum principle for `k < N`** (Section 1): on any
   nonempty open domain `\Omega \subseteq \mathbb{R}^N` with `k < N`, intersecting `\Omega` with an
   open half-space yields a positivity set satisfying `\mathcal{G}_{\Omega, U, k}` (and hence
   `G_{\Omega, U, k}`), producing bounded nonnegative lower semicontinuous viscosity supersolutions
   of `\mathcal{I}^-_k u = 0` (`1 \le k < N`, and `k = 0`) and `\mathcal{I}_k u = 0` (`1 \le k < N`)
   that attain their minimum `0` inside `\Omega` without vanishing identically on `\Omega`.
2. **Separating example between `G_{\mathbb{R}^3, U, 2}` and `\mathcal{G}_{\mathbb{R}^3, U, 2}`**
   (Section 3): the union `twoBallsUnion3` of two disjoint open unit balls in `\mathbb{R}^3`
   centered at `(0, 0, 0)` and `(0, 4, 0)` satisfies `G_{\mathbb{R}^3, U, 2}` while failing
   `\mathcal{G}_{\mathbb{R}^3, U, 2}`.
3. **Disjoint unit balls in `\mathbb{R}^N`** (Section 1): for `N \ge 2`, the union
   `disjointBalls N hN` of two disjoint open unit balls has convex connected components yet fails
   `\mathcal{G}_{\mathbb{R}^N, U, N - 1}`, showing that the convexity theorem for
   `\mathcal{G}_{\mathbb{R}^N, U, N - 1}` does not admit a converse.

## Main declarations

* `Papers.arxiv_2208_08164.exists_truncLapl_supersol_reaching_min`: failure of the strong maximum
  principle for `\mathcal{I}^-_k` on arbitrary nonempty open `\Omega \subseteq \mathbb{R}^N` when
  `k < N`.
* `Papers.arxiv_2208_08164.exists_fracEigen_supersol_reaching_min`: failure of the strong maximum
  principle for `\mathcal{I}_k` on arbitrary nonempty open `\Omega \subseteq \mathbb{R}^N` when
  `1 \le k < N`.
* `Papers.arxiv_2208_08164.twoBallsUnion3`,
  `Papers.arxiv_2208_08164.twoBallsUnion3_def`,
  `Papers.arxiv_2208_08164.isOpen_twoBallsUnion3`,
  `Papers.arxiv_2208_08164.isBounded_twoBallsUnion3`,
  `Papers.arxiv_2208_08164.not_satisfiesGeomEigen_twoBallsUnion3`,
  `Papers.arxiv_2208_08164.satisfiesGeomTrunc_twoBallsUnion3`: two-balls example in `\mathbb{R}^3`
  separating `G_{\mathbb{R}^3, U, 2}` from `\mathcal{G}_{\mathbb{R}^3, U, 2}`.
* `Papers.arxiv_2208_08164.disjointBalls`,
  `Papers.arxiv_2208_08164.disjointBalls_def`,
  `Papers.arxiv_2208_08164.isOpen_disjointBalls`,
  `Papers.arxiv_2208_08164.convex_connectedComponentIn_disjointBalls`,
  `Papers.arxiv_2208_08164.not_satisfiesGeomEigen_disjointBalls`: disjoint unit balls in
  `\mathbb{R}^N` (`N \ge 2`) with convex connected components failing
  `\mathcal{G}_{\mathbb{R}^N, U, N - 1}`.

## Source correspondence

* `main.tex` (`arXiv:2208.08164v1`):
  Section 1 (`\label{eq7}`: `exists_truncLapl_supersol_reaching_min`,
  `exists_fracEigen_supersol_reaching_min`; disjoint balls remark: `disjointBalls` and related
  theorems) and Section 3 (`twoBallsUnion3` and related theorems).

## Formalization notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_08164

open MeasureTheory Metric Set
open scoped Convex InnerProductSpace Topology

section StrongMaximumPrincipleFailure

private lemma exists_open_halfspace_satisfiesGeomEigen {N k : ℕ} (hk : k < N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) :
    ∃ U : Set (EuclideanSpace ℝ (Fin N)),
      IsOpen U ∧ (U ∩ Ω).Nonempty ∧ SatisfiesGeomEigen k Ω U := by
  obtain ⟨x₀, hx₀Ω⟩ := hΩ_ne
  let e : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  have he_norm : ‖e‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin N)).norm_eq_one ⟨0, by omega⟩
  have he_ne : e ≠ 0 := norm_ne_zero_iff.mp (by rw [he_norm]; exact one_ne_zero)
  let U : Set (EuclideanSpace ℝ (Fin N)) := {x | 0 < ⟪x - x₀, e⟫_ℝ}
  have hU_open : IsOpen U :=
    isOpen_lt continuous_const ((continuous_id.sub continuous_const).inner continuous_const)
  have hx₀U : x₀ ∉ U := by simp [U]
  have hUΩ_ne : (U ∩ Ω).Nonempty := by
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hΩ_open x₀ hx₀Ω
    let y : EuclideanSpace ℝ (Fin N) := x₀ + (r / 2) • e
    have hy_ball : y ∈ Metric.ball x₀ r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : y - x₀ = (r / 2) • e := add_sub_cancel_left x₀ _
      rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity), he_norm, mul_one]
      linarith
    have hy_U : y ∈ U := by
      change 0 < ⟪y - x₀, e⟫_ℝ
      have hsub : y - x₀ = (r / 2) • e := add_sub_cancel_left x₀ _
      rw [hsub, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, he_norm,
        one_pow, mul_one]
      positivity
    exact ⟨y, hy_U, hr_sub hy_ball⟩
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin N)) := (Submodule.span ℝ {e})ᗮ
  have hW_sum := (Submodule.span ℝ {e}).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton he_ne, finrank_euclideanSpace_fin] at hW_sum
  have hkW : k ≤ Module.finrank ℝ W := by dsimp [W]; omega
  let b := stdOrthonormalBasis ℝ W
  let ξ : Fin k → EuclideanSpace ℝ (Fin N) :=
    fun i ↦ W.subtypeₗᵢ (b (Fin.castLE hkW i))
  have hξ_orth : Orthonormal ℝ ξ :=
    (b.orthonormal.comp (Fin.castLE hkW) fun i j hij ↦
      Fin.ext (by simpa using congrArg Fin.val hij)).comp_linearIsometry W.subtypeₗᵢ
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin N)) := Submodule.span ℝ (Set.range ξ)
  have hV_dim : Module.finrank ℝ V = k := by
    rw [finrank_span_eq_card hξ_orth.linearIndependent, Fintype.card_fin]
  have hVW : V ≤ W := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact (b (Fin.castLE hkW i)).2
  refine ⟨U, hU_open, hUΩ_ne, (satisfiesGeomEigen_iff k Ω U).mpr ⟨⟨x₀, hx₀Ω, hx₀U⟩, ?_⟩⟩
  intro x hx
  refine ⟨V, hV_dim, fun v hv hmem ↦ ?_⟩
  have hx_le : ⟪x - x₀, e⟫_ℝ ≤ 0 := not_lt.mp hx.2
  have hv_orth : ⟪v, e⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal_singleton_iff_inner_left).mp (hVW hv)
  have hsum_le : ⟪(x + v) - x₀, e⟫_ℝ ≤ 0 := by
    have hrew : (x + v) - x₀ = (x - x₀) + v := by abel
    rw [hrew, inner_add_left, hv_orth, add_zero]
    exact hx_le
  exact not_lt_of_ge hsum_le hmem

/-- Failure of the strong maximum principle for the `k`-th fractional truncated Laplacian when
`k < N`: on every nonempty open set `\Omega \subseteq \mathbb{R}^N`, there exists a bounded
nonnegative lower semicontinuous viscosity supersolution of `\mathcal{I}^-_k u \le 0` in `\Omega`
that attains its minimum `0` on `\Omega` while remaining strictly positive at some point of
`\Omega`. -/
theorem exists_truncLapl_supersol_reaching_min {N : ℕ} {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    {k : ℕ} (hk : k < N) {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ_open : IsOpen Ω)
    (hΩ_ne : Ω.Nonempty) :
    ∃ u : EuclideanSpace ℝ (Fin N) → ℝ,
      LowerSemicontinuous u ∧ Bornology.IsBounded (Set.range u) ∧ (∀ x, 0 ≤ u x) ∧
      IsTruncLaplViscositySupersol s k Ω u ∧ IsLeast (u '' Ω) 0 ∧
      ({x | 0 < u x} ∩ Ω).Nonempty := by
  obtain ⟨U, hU_open, hUΩ, hGE⟩ := exists_open_halfspace_satisfiesGeomEigen hk hΩ_open hΩ_ne
  obtain ⟨u, hu_lsc, hu_bdd, hu_nn, hu_sup, hu_min, hu_pos⟩ :=
    exists_lsc_supersol_of_geomTrunc hs (Nat.le_of_lt hk) hU_open hGE.satisfiesGeomTrunc
  exact ⟨u, hu_lsc, hu_bdd, hu_nn, hu_sup, hu_min, hu_pos ▸ hUΩ⟩

/-- Failure of the strong maximum principle for the `k`-th fractional eigenvalue operator when
`1 \le k < N`: on every nonempty open set `\Omega \subseteq \mathbb{R}^N`, there exists a bounded
nonnegative lower semicontinuous viscosity supersolution of `\mathcal{I}_k u \le 0` in `\Omega`
that attains its minimum `0` on `\Omega` while remaining strictly positive at some point of
`\Omega`. -/
theorem exists_fracEigen_supersol_reaching_min {N : ℕ} {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k < N) {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) :
    ∃ u : EuclideanSpace ℝ (Fin N) → ℝ,
      LowerSemicontinuous u ∧ Bornology.IsBounded (Set.range u) ∧ (∀ x, 0 ≤ u x) ∧
      IsFracEigenViscositySupersol s k Ω u ∧ IsLeast (u '' Ω) 0 ∧
      ({x | 0 < u x} ∩ Ω).Nonempty := by
  obtain ⟨U, hU_open, hUΩ, hGE⟩ := exists_open_halfspace_satisfiesGeomEigen hk hΩ_open hΩ_ne
  obtain ⟨u, hu_lsc, hu_bdd, hu_nn, hu_sup, hu_min, hu_pos⟩ :=
    exists_lsc_supersol_of_geomEigen hs hk1 (Nat.le_of_lt hk) hU_open hGE
  exact ⟨u, hu_lsc, hu_bdd, hu_nn, hu_sup, hu_min, hu_pos ▸ hUΩ⟩

end StrongMaximumPrincipleFailure

section TwoBallsHelpers

private lemma exists_unit_mem_orthogonal_of_finrank_eq_sub_one {N : ℕ} (hN : 2 ≤ N)
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin N))} (hV : Module.finrank ℝ V = N - 1) :
    ∃ ν : EuclideanSpace ℝ (Fin N), ‖ν‖ = 1 ∧ V = (Submodule.span ℝ {ν})ᗮ := by
  have hsum := V.finrank_add_finrank_orthogonal
  rw [hV, finrank_euclideanSpace_fin] at hsum
  have hVo : Module.finrank ℝ Vᗮ = 1 := by omega
  have hVne : Vᗮ ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hVo; omega
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hVne
  let ν : EuclideanSpace ℝ (Fin N) := ‖w‖⁻¹ • w
  have hν_norm : ‖ν‖ = 1 := norm_smul_inv_norm hw0
  have hν_ne : ν ≠ 0 := norm_ne_zero_iff.mp (by rw [hν_norm]; exact one_ne_zero)
  have hspan : Submodule.span ℝ {ν} = Vᗮ :=
    Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Vᗮ.smul_mem _ hw)))
      (by rw [finrank_span_singleton hν_ne, hVo])
  exact ⟨ν, hν_norm, by rw [hspan, Submodule.orthogonal_orthogonal]⟩

private lemma not_satisfiesGeomEigen_two_unit_balls {N : ℕ} (hN : 2 ≤ N)
    {p c₂ : EuclideanSpace ℝ (Fin N)} (hp : ‖p‖ = 1) (hc₂ : ‖c₂‖ = 4)
    (hip : ⟪c₂, p⟫_ℝ = 4 / 5) :
    ¬ SatisfiesGeomEigen (N - 1) Set.univ (Metric.ball 0 1 ∪ Metric.ball c₂ 1) := by
  intro hG
  have hdist : 3 ≤ dist p c₂ := by
    rw [dist_eq_norm, norm_sub_rev]
    linarith [norm_sub_norm_le c₂ p]
  have hp_notMem : p ∉ Metric.ball 0 1 ∪ Metric.ball c₂ 1 := by
    simp only [Set.mem_union, Metric.mem_ball, dist_zero_right, not_or, not_lt]
    exact ⟨hp.ge, by linarith⟩
  obtain ⟨V, hV_dim, hV_disj⟩ := (satisfiesGeomEigen_iff _ _ _).mp hG |>.2 p
    ⟨Set.mem_univ p, hp_notMem⟩
  obtain ⟨ν, hν_norm, hV_eq⟩ := exists_unit_mem_orthogonal_of_finrank_eq_sub_one hN hV_dim
  let w : EuclideanSpace ℝ (Fin N) := p - ⟪p, ν⟫_ℝ • ν
  have hw_mem : w ∈ V := by
    rw [hV_eq, Submodule.mem_orthogonal_singleton_iff_inner_left]
    simp [w, inner_sub_left, inner_smul_left, hν_norm]
  have hproj_notMem : ⟪p, ν⟫_ℝ • ν ∉ Metric.ball 0 1 ∪ Metric.ball c₂ 1 := by
    simpa [w] using hV_disj (-w) (V.neg_mem hw_mem)
  have hge1 : 1 ≤ |⟪p, ν⟫_ℝ| := by
    have hnot1 : ⟪p, ν⟫_ℝ • ν ∉ Metric.ball 0 1 := fun h ↦ hproj_notMem (Or.inl h)
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, hν_norm, mul_one, not_lt]
      at hnot1
    exact hnot1
  have habs : |⟪p, ν⟫_ℝ| = 1 :=
    le_antisymm (by simpa [hp, hν_norm] using abs_real_inner_le_norm p ν) hge1
  have hsq_inner : ⟪p, ν⟫_ℝ ^ 2 = 1 := by rw [← sq_abs, habs, one_pow]
  have hw_sq : ‖w‖ ^ 2 = 0 := by
    dsimp [w]
    rw [norm_sub_sq_real, hp, one_pow, inner_smul_right, norm_smul, Real.norm_eq_abs, hν_norm,
      mul_one, sq_abs, ← pow_two, hsq_inner]
    ring
  have hp_eq : p = ⟪p, ν⟫_ℝ • ν := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hw_sq))
  let v : EuclideanSpace ℝ (Fin N) := c₂ - (4 / 5 : ℝ) • p
  have hv_inner_p : ⟪v, p⟫_ℝ = 0 := by
    dsimp [v]
    rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hp,
      one_pow, hip]
    ring
  have hv_mem : v ∈ V := by
    rw [hV_eq, Submodule.mem_orthogonal_singleton_iff_inner_left]
    have hne : ⟪p, ν⟫_ℝ ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow two_ne_zero] at hsq_inner; norm_num at hsq_inner
    have hmul : ⟪p, ν⟫_ℝ * ⟪v, ν⟫_ℝ = 0 := by
      simpa [inner_smul_right] using
        (congrArg (fun z ↦ ⟪v, z⟫_ℝ) hp_eq).symm.trans hv_inner_p
    exact (mul_eq_zero.mp hmul).resolve_left hne
  have hsum_mem : p + v ∈ Metric.ball c₂ 1 := by
    have hsum_eq : p + v = c₂ + (1 / 5 : ℝ) • p := by dsimp [v]; module
    rw [hsum_eq, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by norm_num), hp, mul_one]
    norm_num
  exact hV_disj v hv_mem (Or.inr hsum_mem)

end TwoBallsHelpers

section Section3TwoBallsExample

/-- Union `twoBallsUnion3` of two disjoint open unit balls in `\mathbb{R}^3` centered at
`(0, 0, 0)` and `(0, 4, 0)`. -/
@[expose] def twoBallsUnion3 : Set (EuclideanSpace ℝ (Fin 3)) :=
  Metric.ball 0 1 ∪ Metric.ball (WithLp.toLp 2 ![0, 4, 0]) 1

/-- Definitional unfolding of `twoBallsUnion3`. -/
theorem twoBallsUnion3_def :
    twoBallsUnion3 =
      Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 ∪
        Metric.ball (WithLp.toLp 2 ![0, 4, 0]) 1 :=
  rfl

/-- `twoBallsUnion3` is open in `\mathbb{R}^3`. -/
theorem isOpen_twoBallsUnion3 : IsOpen twoBallsUnion3 :=
  Metric.isOpen_ball.union Metric.isOpen_ball

/-- `twoBallsUnion3` is bounded in `\mathbb{R}^3`. -/
theorem isBounded_twoBallsUnion3 : Bornology.IsBounded twoBallsUnion3 :=
  Metric.isBounded_ball.union Metric.isBounded_ball

/-- `twoBallsUnion3` fails `\mathcal{G}_{\mathbb{R}^3, \mathrm{twoBallsUnion3}, 2}`. -/
theorem not_satisfiesGeomEigen_twoBallsUnion3 :
    ¬ SatisfiesGeomEigen 2 Set.univ twoBallsUnion3 := by
  let p : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1 / 5, Real.sqrt (24 / 25)]
  let c₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 4, 0]
  have hp : ‖p‖ = 1 := by
    have hsq : ‖p‖ ^ 2 = 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      suffices (0 : ℝ) ^ 2 + (1 / 5) ^ 2 + Real.sqrt (24 / 25) ^ 2 = 1 ^ 2 by
        simpa [p] using this
      rw [Real.sq_sqrt (by norm_num)]
      norm_num
    exact (sq_eq_sq₀ (norm_nonneg p) zero_le_one).mp hsq
  have hc₂ : ‖c₂‖ = 4 := by
    have hsq : ‖c₂‖ ^ 2 = 4 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp [c₂]
    exact (sq_eq_sq₀ (norm_nonneg c₂) (by norm_num)).mp hsq
  have hip : ⟪c₂, p⟫_ℝ = 4 / 5 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [c₂, p]
    norm_num
  simpa only [twoBallsUnion3_def] using
    not_satisfiesGeomEigen_two_unit_balls (N := 3) (by omega) hp hc₂ hip

private lemma exists_unit_orth_frame_in_perp {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ≠ 0) (r : EuclideanSpace ℝ (Fin 3))
    (hrV : r ∈ (Submodule.span ℝ {q})ᗮ) :
    ∃ u w : EuclideanSpace ℝ (Fin 3),
      u ∈ (Submodule.span ℝ {q})ᗮ ∧ w ∈ (Submodule.span ℝ {q})ᗮ ∧
      ‖u‖ = 1 ∧ ‖w‖ = 1 ∧ ⟪u, w⟫_ℝ = 0 ∧ ⟪w, r⟫_ℝ = 0 := by
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := (Submodule.span ℝ {q})ᗮ
  have hsum := (Submodule.span ℝ {q}).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hq, finrank_euclideanSpace_fin] at hsum
  have hV_dim : Module.finrank ℝ V = 2 := by dsimp [V]; omega
  by_cases hr0 : r = 0
  · let b := (stdOrthonormalBasis ℝ V).reindex (finCongr hV_dim)
    refine ⟨(b 0 : EuclideanSpace ℝ (Fin 3)), (b 1 : EuclideanSpace ℝ (Fin 3)),
      (b 0).2, (b 1).2, ?_, ?_, ?_, ?_⟩
    · change ‖b 0‖ = 1; exact b.orthonormal.norm_eq_one 0
    · change ‖b 1‖ = 1; exact b.orthonormal.norm_eq_one 1
    · rw [← Submodule.coe_inner]; exact b.orthonormal.inner_eq_zero (i := 0) (j := 1) (by decide)
    · simp [hr0]
  · let u : EuclideanSpace ℝ (Fin 3) := ‖r‖⁻¹ • r
    have huV : u ∈ V := V.smul_mem _ hrV
    have hu1 : ‖u‖ = 1 := norm_smul_inv_norm hr0
    let v₁ : V := ⟨u, huV⟩
    have hv₁_ne : v₁ ≠ 0 := fun h0 ↦ by
      have hu0 : u = 0 := congrArg Subtype.val h0
      rw [hu0, norm_zero] at hu1
      norm_num at hu1
    let K : Submodule ℝ V := Submodule.span ℝ {v₁}
    have hK_sum := K.finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hv₁_ne, hV_dim] at hK_sum
    have hKo_dim : Module.finrank ℝ Kᗮ = 1 := by omega
    have hKo_ne : Kᗮ ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hKo_dim; omega
    obtain ⟨v₂, hv₂K, hv₂_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKo_ne
    let w₀ : V := ‖v₂‖⁻¹ • v₂
    have hw₀1 : ‖w₀‖ = 1 := norm_smul_inv_norm hv₂_ne
    have hw₀_orth : ⟪v₁, w₀⟫_ℝ = 0 := by
      have hv₂_orth := (K.mem_orthogonal _).mp hv₂K v₁ (Submodule.subset_span (Set.mem_singleton _))
      simp [w₀, inner_smul_right, hv₂_orth]
    have huw : ⟪u, (w₀ : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 0 := by
      simpa [v₁, Submodule.coe_inner] using hw₀_orth
    have hr_eq : r = ‖r‖ • u := by
      dsimp [u]
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hr0), one_smul]
    have hwr : ⟪(w₀ : EuclideanSpace ℝ (Fin 3)), r⟫_ℝ = 0 := by
      rw [hr_eq, inner_smul_right, real_inner_comm, huw, mul_zero]
    exact ⟨u, (w₀ : EuclideanSpace ℝ (Fin 3)), huV, w₀.2, hu1, by simpa using hw₀1, huw, hwr⟩

private lemma exists_orthonormal_twoBallsUnion3_of_le {q : EuclideanSpace ℝ (Fin 3)}
    (hq_not : q ∉ twoBallsUnion3) (hq1 : q 1 ≤ 2) :
    ∃ ξ : Fin 2 → EuclideanSpace ℝ (Fin 3),
      Orthonormal ℝ ξ ∧ ∀ i : Fin 2, ∀ τ : ℝ, q + τ • ξ i ∉ twoBallsUnion3 := by
  let c₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 4, 0]
  have hq_norm1 : 1 ≤ ‖q‖ := by
    have hnot1 : q ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      fun h ↦ hq_not (twoBallsUnion3_def ▸ Or.inl h)
    simpa [Metric.mem_ball, dist_zero_right] using hnot1
  have hq_ne : q ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hc₂q_sq : 4 ≤ ‖c₂ - q‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hle := Finset.single_le_sum (f := fun i : Fin 3 ↦ ((c₂ - q) i) ^ 2)
      (fun i _ ↦ sq_nonneg _) (Finset.mem_univ (1 : Fin 3))
    have hc₂1 : (c₂ - q) 1 = 4 - q 1 := by simp [c₂]
    have hge2 : 2 ≤ 4 - q 1 := by linarith
    calc (4 : ℝ) ≤ (4 - q 1) ^ 2 := by nlinarith
      _ = ((c₂ - q) 1) ^ 2 := by rw [hc₂1]
      _ ≤ ∑ i : Fin 3, ((c₂ - q) i) ^ 2 := hle
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := (Submodule.span ℝ {q})ᗮ
  let r : EuclideanSpace ℝ (Fin 3) := V.starProjection (c₂ - q)
  have hr_le : ‖r‖ ≤ ‖c₂ - q‖ := V.norm_starProjection_apply_le (c₂ - q)
  obtain ⟨u, w, huV, hwV, hu1, hw1, huw, hwr⟩ :=
    exists_unit_orth_frame_in_perp hq_ne r (V.starProjection_apply_mem _)
  let ξ₀ : EuclideanSpace ℝ (Fin 3) := (1 / Real.sqrt 2) • (u + w)
  let ξ₁ : EuclideanSpace ℝ (Fin 3) := (1 / Real.sqrt 2) • (u - w)
  let ξ : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![ξ₀, ξ₁]
  have hrt2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hwu : ⟪w, u⟫_ℝ = 0 := by rw [real_inner_comm]; exact huw
  have huu : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu1, one_pow]
  have hww : ⟪w, w⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hw1, one_pow]
  have hpm_norm : ∀ sgn : ℝ, sgn ^ 2 = 1 → ‖(1 / Real.sqrt 2) • (u + sgn • w)‖ = 1 :=
    fun sgn hsgn ↦ by
      have hsq : ‖(1 / Real.sqrt 2) • (u + sgn • w)‖ ^ 2 = 1 ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
          RCLike.conj_to_real, huu, hww, huw, hwu]
        have heq : (1 / Real.sqrt 2) * ((1 / Real.sqrt 2) * (1 + sgn * 0) +
            sgn * ((1 / Real.sqrt 2) * (0 + sgn * 1))) = (1 + sgn ^ 2) / Real.sqrt 2 ^ 2 := by ring
        rw [heq, hsgn, hrt2]
        norm_num
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have hξ₀_norm : ‖ξ₀‖ = 1 := by simpa [ξ₀] using hpm_norm 1 (one_pow 2)
  have hξ₁_norm : ‖ξ₁‖ = 1 := by
    simpa [ξ₁, sub_eq_add_neg, neg_one_smul] using hpm_norm (-1) (by norm_num)
  have hξ₀₁ : ⟪ξ₀, ξ₁⟫_ℝ = 0 := by
    dsimp [ξ₀, ξ₁]
    simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_sub_right,
      RCLike.conj_to_real, huu, hww, huw, hwu]
    ring
  have hξ_orth : Orthonormal ℝ ξ := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;> dsimp [ξ]
    · rw [real_inner_self_eq_norm_sq, hξ₀_norm, one_pow]
    · exact hξ₀₁
    · rw [real_inner_comm]; exact hξ₀₁
    · rw [real_inner_self_eq_norm_sq, hξ₁_norm, one_pow]
  refine ⟨ξ, hξ_orth, fun i τ ↦ ?_⟩
  have hξV : ξ i ∈ V := by
    fin_cases i
    · exact V.smul_mem _ (V.add_mem huV hwV)
    · exact V.smul_mem _ (V.sub_mem huV hwV)
  have hqξ : ⟪q, ξ i⟫_ℝ = 0 := (Submodule.mem_orthogonal_singleton_iff_inner_right).mp hξV
  have hnot_ball0 : q + τ • ξ i ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rw [Metric.mem_ball, dist_zero_right, not_lt]
    have hsq : 1 ^ 2 ≤ ‖q + τ • ξ i‖ ^ 2 := by
      rw [norm_add_sq_real, inner_smul_right, hqξ, mul_zero, mul_zero, add_zero]
      have h1 : 1 ^ 2 ≤ ‖q‖ ^ 2 := by nlinarith
      have h2 : 0 ≤ ‖τ • ξ i‖ ^ 2 := sq_nonneg _
      linarith
    exact (sq_le_sq₀ zero_le_one (norm_nonneg _)).mp hsq
  have hnot_ballc₂ : q + τ • ξ i ∉ Metric.ball c₂ 1 := by
    rw [Metric.mem_ball, dist_eq_norm, not_lt]
    have hinner_r : ⟪ξ i, c₂ - q⟫_ℝ = ⟪ξ i, r⟫_ℝ := by
      have hz := V.starProjection_inner_eq_zero (c₂ - q) (ξ i) hξV
      rw [inner_sub_left, sub_eq_zero] at hz
      exact (real_inner_comm _ _).trans (hz.trans (real_inner_comm _ _))
    have hinner_sq : ⟪ξ i, r⟫_ℝ ^ 2 ≤ (1 / 2 : ℝ) * ‖c₂ - q‖ ^ 2 := by
      have hproj_eq : ⟪ξ i, r⟫_ℝ = (1 / Real.sqrt 2) * ⟪u, r⟫_ℝ := by
        fin_cases i <;> simp [ξ, ξ₀, ξ₁, inner_smul_left, inner_add_left, inner_sub_left, hwr]
      have hcs : |⟪u, r⟫_ℝ| ≤ ‖r‖ := by simpa [hu1] using abs_real_inner_le_norm u r
      have hur_sq : ⟪u, r⟫_ℝ ^ 2 ≤ ‖c₂ - q‖ ^ 2 := by
        calc ⟪u, r⟫_ℝ ^ 2 = |⟪u, r⟫_ℝ| ^ 2 := (sq_abs _).symm
          _ ≤ ‖r‖ ^ 2 := sq_le_sq' (by linarith [abs_nonneg ⟪u, r⟫_ℝ]) hcs
          _ ≤ ‖c₂ - q‖ ^ 2 := sq_le_sq' (by linarith [norm_nonneg r]) hr_le
      rw [hproj_eq, mul_pow, div_pow, one_pow, hrt2]
      linarith
    have hnorm_sq : 1 ^ 2 ≤ ‖q + τ • ξ i - c₂‖ ^ 2 := by
      have hrew : q + τ • ξ i - c₂ = τ • ξ i - (c₂ - q) := by abel
      rw [hrew, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hξ_orth.norm_eq_one i, mul_one,
        sq_abs, inner_smul_left, RCLike.conj_to_real, hinner_r]
      have hcomp : τ ^ 2 - 2 * (τ * ⟪ξ i, r⟫_ℝ) + ‖c₂ - q‖ ^ 2 =
          (τ - ⟪ξ i, r⟫_ℝ) ^ 2 + (‖c₂ - q‖ ^ 2 - ⟪ξ i, r⟫_ℝ ^ 2) := by ring
      rw [hcomp]
      have hsq_nn : 0 ≤ (τ - ⟪ξ i, r⟫_ℝ) ^ 2 := sq_nonneg _
      linarith
    exact (sq_le_sq₀ zero_le_one (norm_nonneg _)).mp hnorm_sq
  rw [twoBallsUnion3_def]
  exact fun h ↦ h.elim hnot_ball0 hnot_ballc₂

/-- `twoBallsUnion3` satisfies `G_{\mathbb{R}^3, \mathrm{twoBallsUnion3}, 2}`. -/
theorem satisfiesGeomTrunc_twoBallsUnion3 :
    SatisfiesGeomTrunc 2 Set.univ twoBallsUnion3 := by
  let c₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 4, 0]
  let pt : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, 0, 0]
  have hc₂_eq : c₂ = WithLp.toLp 2 ![0, 4, 0] := rfl
  have hsymm : ∀ y : EuclideanSpace ℝ (Fin 3), y ∈ twoBallsUnion3 ↔ c₂ - y ∈ twoBallsUnion3 := by
    intro y
    simp only [twoBallsUnion3_def, Set.mem_union, Metric.mem_ball, dist_eq_norm, sub_zero,
      ← hc₂_eq]
    rw [show c₂ - y - c₂ = -y by abel, norm_neg, norm_sub_rev c₂ y]
    exact or_comm
  rw [satisfiesGeomTrunc_iff]
  refine ⟨⟨pt, Set.mem_univ _, fun h ↦ ?_⟩, fun p hp ↦ ?_⟩
  · simp only [twoBallsUnion3_def, Set.mem_union, Metric.mem_ball, dist_eq_norm] at h
    rcases h with h1 | h2
    · have hsq : ‖pt‖ ^ 2 < 1 ^ 2 := by rw [sub_zero] at h1; nlinarith [norm_nonneg pt]
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at hsq
      simp [pt] at hsq
    · have hsq : ‖pt - c₂‖ ^ 2 < 1 ^ 2 := by nlinarith [norm_nonneg (pt - c₂)]
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at hsq
      simp [pt, c₂] at hsq
      norm_num at hsq
  · by_cases hp1 : p 1 ≤ 2
    · exact exists_orthonormal_twoBallsUnion3_of_le hp.2 hp1
    · let q : EuclideanSpace ℝ (Fin 3) := c₂ - p
      have hq_not : q ∉ twoBallsUnion3 := fun hq ↦ hp.2 ((hsymm p).mpr hq)
      have hq1 : q 1 ≤ 2 := by
        have hc₂1 : c₂ 1 = 4 := by simp [c₂]
        change c₂ 1 - p 1 ≤ 2
        linarith
      obtain ⟨ξ, hξ_orth, hξ_disj⟩ := exists_orthonormal_twoBallsUnion3_of_le hq_not hq1
      refine ⟨ξ, hξ_orth, fun i τ hmem ↦ ?_⟩
      have hrew : c₂ - (p + τ • ξ i) = q + (-τ) • ξ i := by dsimp [q]; module
      exact hξ_disj i (-τ) (hrew ▸ (hsymm (p + τ • ξ i)).mp hmem)

end Section3TwoBallsExample

section IntroDisjointBalls

/-- Union of two disjoint open unit balls in `\mathbb{R}^N` (`2 \le N`), centered at `0` and
`4 e_0`. -/
@[expose] def disjointBalls (N : ℕ) (hN : 2 ≤ N) : Set (EuclideanSpace ℝ (Fin N)) :=
  Metric.ball 0 1 ∪ Metric.ball ((4 : ℝ) • EuclideanSpace.single ⟨0, by omega⟩ 1) 1

/-- Definitional unfolding of `disjointBalls`. -/
theorem disjointBalls_def (N : ℕ) (hN : 2 ≤ N) :
    disjointBalls N hN =
      Metric.ball 0 1 ∪ Metric.ball ((4 : ℝ) • EuclideanSpace.single ⟨0, by omega⟩ 1) 1 :=
  rfl

/-- `disjointBalls N hN` is open in `\mathbb{R}^N`. -/
theorem isOpen_disjointBalls {N : ℕ} (hN : 2 ≤ N) : IsOpen (disjointBalls N hN) :=
  Metric.isOpen_ball.union Metric.isOpen_ball

/-- Every connected component of `disjointBalls N hN` is convex (equal to one of the two open
unit balls, or empty). -/
theorem convex_connectedComponentIn_disjointBalls {N : ℕ} (hN : 2 ≤ N)
    (x₀ : EuclideanSpace ℝ (Fin N)) :
    Convex ℝ (connectedComponentIn (disjointBalls N hN) x₀) := by
  let e₀ : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single ⟨0, by omega⟩ 1
  let c : EuclideanSpace ℝ (Fin N) := (4 : ℝ) • e₀
  have he₀ : ‖e₀‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin N)).norm_eq_one ⟨0, by omega⟩
  have hc : ‖c‖ = 4 := by
    rw [show c = (4 : ℝ) • e₀ from rfl, norm_smul, Real.norm_of_nonneg (by norm_num), he₀, mul_one]
  let U₁ : Set (EuclideanSpace ℝ (Fin N)) := {x | ‖x‖ < 2}
  let U₂ : Set (EuclideanSpace ℝ (Fin N)) := {x | 2 < ‖x‖}
  have hU₁ : IsOpen U₁ := isOpen_lt continuous_norm continuous_const
  have hU₂ : IsOpen U₂ := isOpen_lt continuous_const continuous_norm
  have hdisj : Disjoint U₁ U₂ :=
    Set.disjoint_left.mpr fun _ (h1 : ‖_‖ < 2) (h2 : 2 < ‖_‖) ↦ lt_asymm h1 h2
  have hb1_sub : Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1 ⊆ U₁ := fun x hx ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hx; exact hx.trans one_lt_two
  have hb2_sub : Metric.ball c 1 ⊆ U₂ := fun x hx ↦ by
    rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hx
    have htri := norm_sub_norm_le c x
    change (2 : ℝ) < ‖x‖; linarith
  have hsub_union : disjointBalls N hN ⊆ U₁ ∪ U₂ := by
    rw [disjointBalls_def]
    exact Set.union_subset (hb1_sub.trans Set.subset_union_left)
      (hb2_sub.trans Set.subset_union_right)
  have hconv_piece : ∀ {B V₁ V₂ : Set (EuclideanSpace ℝ (Fin N))},
      Convex ℝ B → IsOpen V₁ → IsOpen V₂ → Disjoint V₁ V₂ → B ⊆ V₁ →
      (∀ x ∈ disjointBalls N hN, x ∈ V₁ → x ∈ B) → disjointBalls N hN ⊆ V₁ ∪ V₂ →
      B ⊆ disjointBalls N hN → x₀ ∈ B →
      Convex ℝ (connectedComponentIn (disjointBalls N hN) x₀) := by
    intro B V₁ V₂ hB hV₁ hV₂ hVd hBV₁ hinter hsub hBD hx₀B
    have hcc_eq : connectedComponentIn (disjointBalls N hN) x₀ = B := by
      refine subset_antisymm ?_ (hB.isPreconnected.subset_connectedComponentIn hx₀B hBD)
      have hcc_V₁ : connectedComponentIn (disjointBalls N hN) x₀ ⊆ V₁ :=
        isPreconnected_connectedComponentIn.subset_left_of_subset_union hV₁ hV₂ hVd
          ((connectedComponentIn_subset _ _).trans hsub)
          ⟨x₀, mem_connectedComponentIn (hBD hx₀B), hBV₁ hx₀B⟩
      exact fun x hx ↦ hinter x (connectedComponentIn_subset _ _ hx) (hcc_V₁ hx)
    rw [hcc_eq]; exact hB
  by_cases hx₁ : x₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1
  · refine hconv_piece (convex_ball 0 1) hU₁ hU₂ hdisj hb1_sub (fun x hxD hxU₁ ↦ ?_) hsub_union
      (by rw [disjointBalls_def]; exact Set.subset_union_left) hx₁
    rw [disjointBalls_def] at hxD
    exact hxD.elim id fun h ↦ False.elim (lt_asymm (show ‖x‖ < 2 from hxU₁) (hb2_sub h))
  · by_cases hx₂ : x₀ ∈ Metric.ball c 1
    · refine hconv_piece (convex_ball c 1) hU₂ hU₁ hdisj.symm hb2_sub (fun x hxD hxU₂ ↦ ?_)
        (union_comm U₁ U₂ ▸ hsub_union)
        (by rw [disjointBalls_def]; exact Set.subset_union_right) hx₂
      rw [disjointBalls_def] at hxD
      exact hxD.elim (fun h ↦ False.elim (lt_asymm (hb1_sub h) (show 2 < ‖x‖ from hxU₂))) id
    · have hx_not : x₀ ∉ disjointBalls N hN := by
        rw [disjointBalls_def]; exact fun h ↦ h.elim hx₁ hx₂
      rw [connectedComponentIn_eq_empty hx_not]; exact convex_empty

/-- `disjointBalls N hN` fails `\mathcal{G}_{\mathbb{R}^N, \mathrm{disjointBalls}, N - 1}`. -/
theorem not_satisfiesGeomEigen_disjointBalls {N : ℕ} (hN : 2 ≤ N) :
    ¬ SatisfiesGeomEigen (N - 1) Set.univ (disjointBalls N hN) := by
  let e₀ : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single ⟨0, by omega⟩ 1
  let e₁ : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single ⟨1, by omega⟩ 1
  let p : EuclideanSpace ℝ (Fin N) := (1 / 5 : ℝ) • e₀ + Real.sqrt (24 / 25) • e₁
  let c₂ : EuclideanSpace ℝ (Fin N) := (4 : ℝ) • e₀
  have horth : Orthonormal ℝ (fun i : Fin N ↦ EuclideanSpace.single i (1 : ℝ)) :=
    EuclideanSpace.orthonormal_single
  have he₀ : ‖e₀‖ = 1 := horth.norm_eq_one ⟨0, by omega⟩
  have he₁ : ‖e₁‖ = 1 := horth.norm_eq_one ⟨1, by omega⟩
  have he₀₁ : ⟪e₀, e₁⟫_ℝ = 0 :=
    horth.inner_eq_zero (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩)
      (fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; exact absurd hv (by decide))
  have hp : ‖p‖ = 1 := by
    have hsq : ‖p‖ ^ 2 = 1 ^ 2 := by
      dsimp [p]
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num),
        Real.norm_of_nonneg (Real.sqrt_nonneg _), he₀, he₁, mul_one, mul_one, inner_smul_left,
        inner_smul_right, RCLike.conj_to_real, he₀₁, mul_zero, mul_zero, mul_zero, add_zero,
        Real.sq_sqrt (by norm_num)]
      norm_num
    exact (sq_eq_sq₀ (norm_nonneg p) zero_le_one).mp hsq
  have hc₂ : ‖c₂‖ = 4 := by
    rw [show c₂ = (4 : ℝ) • e₀ from rfl, norm_smul, Real.norm_of_nonneg (by norm_num), he₀, mul_one]
  have hip : ⟪c₂, p⟫_ℝ = 4 / 5 := by
    have he₀₀ : ⟪e₀, e₀⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he₀, one_pow]
    dsimp [c₂, p]
    rw [inner_smul_left, RCLike.conj_to_real, inner_add_right, inner_smul_right, inner_smul_right,
      he₀₀, he₀₁]
    ring
  simpa only [disjointBalls_def] using not_satisfiesGeomEigen_two_unit_balls hN hp hc₂ hip

end IntroDisjointBalls

end Papers.arxiv_2208_08164
