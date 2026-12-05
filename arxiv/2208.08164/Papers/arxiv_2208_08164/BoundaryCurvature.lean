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

public import Papers.arxiv_2208_08164.BoundaryGeometry
public import Papers.arxiv_2208_08164.GeometricConditions

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.InnerProductSpace.KyFan

/-!
# Boundary Principal Curvature Inequalities for Nonlocal Supersolutions

This module proves the sharp principal-curvature inequalities for smooth boundaries of positivity
sets under the geometric propagation conditions `G_{Ω, U, k}` (`SatisfiesGeomTrunc`) and
`\mathcal{G}_{Ω, U, k}` (`SatisfiesGeomEigen`) and for nonlocal viscosity supersolutions
(Theorems `\label{th4}` and `\label{th8}` and their corollaries in Birindelli, Galise, and
Ishii, `arXiv:2208.08164v1`), together with explicit principal-curvature formulas on the Euclidean
unit ball. All proofs use only standard Lean axioms.

## Main declarations

* `Papers.arxiv_2208_08164.tangent_hessian_nonneg_of_line_disjoint`,
  `Papers.arxiv_2208_08164.sum_top_principalCurvatures_nonneg_of_orthonormal`,
  `Papers.arxiv_2208_08164.kth_principalCurvature_nonneg_of_submodule`: variational
  principal-curvature inequalities from exterior tangent lines and subspaces disjoint from `U`.
* `Papers.arxiv_2208_08164.hasSmoothBoundaryAt_unitBall`,
  `Papers.arxiv_2208_08164.isC2EpigraphAt_unitBall`,
  `Papers.arxiv_2208_08164.inwardUnitNormal_unitBall`,
  `Papers.arxiv_2208_08164.weingartenOp_unitBall`,
  `Papers.arxiv_2208_08164.principalCurvature_unitBall`: explicit boundary geometry and
  principal curvatures `κ_i = 1` on `Metric.ball 0 1`.
* `Papers.arxiv_2208_08164.sum_top_principalCurvatures_nonneg_of_geomTrunc`,
  `Papers.arxiv_2208_08164.sum_top_principalCurvatures_nonneg_of_geomTrunc_epigraph`,
  `Papers.arxiv_2208_08164.sum_top_principalCurvatures_nonneg_of_supersol`,
  `Papers.arxiv_2208_08164.sum_top_principalCurvatures_nonneg_of_supersol_epigraph`: Section 2
  Theorem `\label{th4}` and its viscosity-supersolution corollary.
* `Papers.arxiv_2208_08164.kth_principalCurvature_nonneg_of_geomEigen`,
  `Papers.arxiv_2208_08164.kth_principalCurvature_nonneg_of_geomEigen_smooth`,
  `Papers.arxiv_2208_08164.kth_principalCurvature_nonneg_of_geomEigen_epigraph`,
  `Papers.arxiv_2208_08164.kth_principalCurvature_nonneg_of_supersol`,
  `Papers.arxiv_2208_08164.kth_principalCurvature_nonneg_of_supersol_smooth`,
  `Papers.arxiv_2208_08164.kth_principalCurvature_nonneg_of_supersol_epigraph`: Section 3
  Theorem `\label{th8}` and its viscosity-supersolution corollary.

## Source correspondence

* `main.tex` (`arXiv:2208.08164v1`):
  Section 2, Theorem `\label{th4}` and its preceding corollary (`lines 387–458`), and
  Section 3, Theorem `\label{th8}` (`lines 586–593`) and its supersolution corollary.

## Formalization notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_08164

open Filter Metric Set
open scoped ContDiff InnerProductSpace Topology

section VariationalCurvatureInequalities

variable {N : ℕ}

/-- If the full line `x₀ + ℝ • ξ` is disjoint from `U` at a local `C²` epigraph point `(ν, f, r)`,
then `ξ` is orthogonal to `ν` (tangent to `∂U`) and `0 ≤ D²f(0)(ξ, ξ)`. -/
theorem tangent_hessian_nonneg_of_line_disjoint
    {U : Set (EuclideanSpace ℝ (Fin N))} {x₀ ν : EuclideanSpace ℝ (Fin N)}
    {f : (Submodule.span ℝ {ν})ᗮ → ℝ} {r : ℝ}
    (hf : IsC2EpigraphWith U x₀ ν f r) {ξ : EuclideanSpace ℝ (Fin N)}
    (hξ : ∀ τ : ℝ, x₀ + τ • ξ ∉ U) :
    ⟪ξ, ν⟫_ℝ = 0 ∧
      ∀ hξ_mem : ξ ∈ (Submodule.span ℝ {ν})ᗮ,
        0 ≤ fderiv ℝ (fderiv ℝ f) 0 ⟨ξ, hξ_mem⟩ ⟨ξ, hξ_mem⟩ := by
  have hinner : ⟪ξ, ν⟫_ℝ = 0 := by
    by_contra hne
    rcases lt_trichotomy ⟪ξ, ν⟫_ℝ 0 with hneg | heq | hpos
    · have hpos' : 0 < ⟪-ξ, ν⟫_ℝ := by rw [inner_neg_left]; linarith
      obtain ⟨t, htU⟩ := (hf.mem_eventually_nhdsGT_of_inner_pos hpos').exists
      exact hξ (-t) (by simpa [smul_neg, neg_smul] using htU)
    · exact hne heq
    · obtain ⟨t, htU⟩ := (hf.mem_eventually_nhdsGT_of_inner_pos hpos).exists
      exact hξ t htU
  refine ⟨hinner, fun hξ_mem ↦ ?_⟩
  obtain ⟨_, hr, hf_c2, hf0, hdf0, hU⟩ := (isC2EpigraphWith_def _ _ _ _ _).mp hf
  let T := (Submodule.span ℝ {ν})ᗮ
  let v : T := ⟨ξ, hξ_mem⟩
  let γ : ℝ → T := fun τ ↦ τ • v
  let g : ℝ → ℝ := f ∘ γ
  have hf_at0 : ContDiffAt ℝ 2 f (γ 0) := by
    simpa [γ] using hf_c2.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
  have hγ_c2 : ContDiff ℝ 2 γ := contDiff_id.smul contDiff_const
  have hg_c2 : ContDiffAt ℝ 2 g 0 := hf_at0.comp 0 hγ_c2.contDiffAt
  have hg_nonneg_near : ∀ᶠ τ : ℝ in 𝓝 0, 0 ≤ g τ := by
    have hcont_ball : ContinuousAt (fun τ : ℝ ↦ x₀ + τ • ξ) 0 := by fun_prop
    have h0 : x₀ + (0 : ℝ) • ξ = x₀ := by simp
    have hball_ev : ∀ᶠ τ : ℝ in 𝓝 (0 : ℝ), x₀ + τ • ξ ∈ Metric.ball x₀ r :=
      hcont_ball.tendsto.eventually (h0.symm ▸ Metric.ball_mem_nhds x₀ hr)
    filter_upwards [hball_ev] with τ hτ
    have hproj : T.orthogonalProjectionOnto (x₀ + τ • ξ - x₀) = τ • v := by
      apply Subtype.ext
      rw [add_sub_cancel_left, Submodule.coe_orthogonalProjectionOnto_apply,
        Submodule.starProjection_eq_self_iff.mpr (T.smul_mem τ hξ_mem)]
      rfl
    have hinn : ⟪x₀ + τ • ξ - x₀, ν⟫_ℝ = 0 := by
      rw [add_sub_cancel_left, inner_smul_left, hinner, mul_zero]
    by_contra hneg
    rw [not_le] at hneg
    exact hξ τ ((hU (x₀ + τ • ξ) hτ).mpr (by rw [hproj, hinn]; exact hneg))
  have hg_diff_near : ∀ᶠ τ : ℝ in 𝓝 (0 : ℝ), DifferentiableAt ℝ g τ :=
    ((hg_c2.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).eventually (by norm_num)).mono
      fun _ h ↦ h.differentiableAt one_ne_zero
  obtain ⟨ε, hε, hball_ε⟩ := Metric.mem_nhds_iff.mp (hg_nonneg_near.and hg_diff_near)
  have hg0 : g 0 = 0 := by simp [g, γ, hf0]
  have hdg0 : deriv g 0 = 0 := by
    have hγ' : HasDerivAt γ v 0 := by simpa [γ] using (hasDerivAt_id (0 : ℝ)).smul_const v
    have hfd := (hf_at0.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt 0 hγ'
    change HasDerivAt g (fderiv ℝ f (γ 0) v) 0 at hfd
    rw [hfd.deriv]
    simp [γ, hdf0]
  have hd2_nonneg : 0 ≤ deriv (deriv g) 0 := by
    by_contra hneg
    rw [not_le] at hneg
    have hdg_diff : DifferentiableAt ℝ (deriv g) 0 := by
      have hd := ((hg_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt
        one_ne_zero).clm_apply (differentiableAt_const (1 : ℝ))
      simpa [fderiv_apply_one_eq_deriv] using hd
    have htend : Tendsto (fun c : ℝ ↦ deriv g c / c) (𝓝[>] (0 : ℝ)) (𝓝 (deriv (deriv g) 0)) := by
      have hs := (hasDerivAt_iff_tendsto_slope.mp hdg_diff.hasDerivAt).mono_left
        (nhdsWithin_mono 0 fun _ hc ↦ ne_of_gt (Set.mem_Ioi.mp hc))
      exact hs.congr fun c ↦ by simp [slope_def_field, hdg0]
    obtain ⟨δ, hδ, hIoo⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
      (htend.eventually (Iio_mem_nhds hneg))
    let t := min (ε / 2) (δ / 2)
    have ht_pos : 0 < t := lt_min (half_pos hε) (half_pos hδ)
    have ht_lt_ε : t < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    have ht_lt_δ : t ≤ δ := (min_le_right _ _).trans (half_le_self hδ.le)
    have hmvt : ∃ c ∈ Ioo (0 : ℝ) t, deriv g c = (g t - g 0) / (t - 0) := by
      refine exists_hasDerivAt_eq_slope g (deriv g) ht_pos (fun s hs ↦ ?_) (fun s hs ↦ ?_)
      · exact (hball_ε (by rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs,
          abs_of_nonneg hs.1]; exact hs.2.trans_lt ht_lt_ε)).2.continuousAt.continuousWithinAt
      · exact (hball_ε (by rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs,
          abs_of_pos hs.1]; exact hs.2.trans ht_lt_ε)).2.hasDerivAt
    obtain ⟨c, hcIoo, hcs⟩ := hmvt
    have hc_deriv_neg : deriv g c < 0 := by
      have := mul_neg_of_neg_of_pos (hIoo ⟨hcIoo.1, hcIoo.2.trans_le ht_lt_δ⟩) hcIoo.1
      rwa [div_mul_cancel₀ _ hcIoo.1.ne'] at this
    have hgt_nonneg : 0 ≤ g t :=
      (hball_ε (by rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos ht_pos];
                   exact ht_lt_ε)).1
    have hslope_nonneg : 0 ≤ (g t - g 0) / (t - 0) := by
      rw [hg0, sub_zero, sub_zero]; exact div_nonneg hgt_nonneg ht_pos.le
    linarith
  have hcomp2 := TauCeti.iteratedDeriv_two_comp (f := f) (γ := γ) (t := 0) hf_at0 hγ_c2.contDiffAt
  have hγ_d1 : deriv γ 0 = v := by simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const v).deriv
  have hγ_d2 : iteratedDeriv 2 γ 0 = 0 := by
    have hderiv_γ : deriv γ = fun _ : ℝ ↦ v :=
      funext fun τ ↦ by simpa [γ] using ((hasDerivAt_id τ).smul_const v).deriv
    simp [iteratedDeriv_succ, hderiv_γ]
  rw [← show iteratedDeriv 2 g 0 = deriv (deriv g) 0 by simp [iteratedDeriv_succ, g]] at hd2_nonneg
  change 0 ≤ iteratedDeriv 2 (f ∘ γ) 0 at hd2_nonneg
  rw [hcomp2, hγ_d1, hγ_d2, map_zero, add_zero] at hd2_nonneg
  simpa [γ] using hd2_nonneg

/-- Core of Theorem `\label{th4}`: if there is an orthonormal `k`-frame `(ξᵢ)` such that every
line `x₀ + ℝ • ξᵢ` is disjoint from `U`, then the sum of the `k` largest principal curvatures at
`x₀` is nonnegative. -/
theorem sum_top_principalCurvatures_nonneg_of_orthonormal
    {U : Set (EuclideanSpace ℝ (Fin N))} {x₀ : EuclideanSpace ℝ (Fin N)}
    (h : IsC2EpigraphAt U x₀) {k : ℕ} (hkN : k ≤ N - 1)
    {ξ : Fin k → EuclideanSpace ℝ (Fin N)} (hξ_orth : Orthonormal ℝ ξ)
    (hξ_disj : ∀ i : Fin k, ∀ τ : ℝ, x₀ + τ • ξ i ∉ U) :
    0 ≤ ∑ i : Fin k, principalCurvature h ⟨(N - 1) - (i.1 + 1), by omega⟩ := by
  obtain ⟨f₀, r₀, hf₀, _⟩ := exists_canonEpigraph h
  have hmem (i : Fin k) : ξ i ∈ tangentHyperplane h := by
    rw [mem_tangentHyperplane_iff]
    exact (tangent_hessian_nonneg_of_line_disjoint hf₀ (hξ_disj i)).1
  let w : Fin k → tangentHyperplane h := fun i ↦ ⟨ξ i, hmem i⟩
  have hw_orth : Orthonormal ℝ w :=
    ⟨fun i ↦ by simpa [w] using hξ_orth.1 i, fun {i j} hij ↦ by
      simpa [w, Submodule.coe_inner] using hξ_orth.2 hij⟩
  have hsum_nonneg : 0 ≤ ∑ i : Fin k, ⟪weingartenOp h (w i), w i⟫_ℝ := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rw [inner_weingartenOp_eq_of_epigraph hf₀ (w i) (w i)]
    exact (tangent_hessian_nonneg_of_line_disjoint hf₀ (hξ_disj i)).2 (hmem i)
  have hky := (weingartenOp_isSymmetric h).sum_re_inner_apply_self_le_sum_eigenvalues
    (finrank_tangentHyperplane h) hw_orth
  simp only [RCLike.re_to_real, Fintype.card_fin] at hky
  have hky_eq :
      ∑ j ∈ Finset.univ.filter (fun j : Fin (N - 1) ↦ (j : ℕ) < k),
        (weingartenOp_isSymmetric h).eigenvalues (finrank_tangentHyperplane h) j =
      ∑ i : Fin k, principalCurvature h ⟨(N - 1) - (i.1 + 1), by omega⟩ := by
    refine (Finset.sum_bij (fun i (_ : i ∈ (Finset.univ : Finset (Fin k))) ↦
        (⟨i.1, lt_of_lt_of_le i.2 hkN⟩ : Fin (N - 1))) ?_ ?_ ?_ ?_).symm
    · intro i _; simp only [Finset.mem_filter, Finset.mem_univ, true_and, i.2]
    · intro i₁ _ i₂ _ heq; exact Fin.ext (congrArg (Fin.val : Fin (N - 1) → ℕ) heq)
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨⟨j.1, hj⟩, Finset.mem_univ _, rfl⟩
    · intro i _
      have hrev :
          Fin.rev ⟨(N - 1) - (i.1 + 1), by omega⟩ = ⟨i.1, lt_of_lt_of_le i.2 hkN⟩ := by
        ext; simp only [Fin.val_rev]; have hiN : i.1 < N - 1 := lt_of_lt_of_le i.2 hkN; omega
      rw [principalCurvature_def, hrev]
  linarith

/-- Core of Theorem `\label{th8}`: if there is a `k`-dimensional linear subspace `V` (`1 ≤ k ≤ N-1`)
such that `x₀ + V` is disjoint from `U`, then the `(N - k)`-th smallest principal curvature
(zero-indexed `N - 1 - k`) at `x₀` is nonnegative. -/
theorem kth_principalCurvature_nonneg_of_submodule
    {U : Set (EuclideanSpace ℝ (Fin N))} {x₀ : EuclideanSpace ℝ (Fin N)}
    (h : IsC2EpigraphAt U x₀) {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N - 1)
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin N))} (hV_dim : Module.finrank ℝ V = k)
    (hV_disj : ∀ v ∈ V, x₀ + v ∉ U) :
    0 ≤ principalCurvature h ⟨N - 1 - k, by omega⟩ := by
  obtain ⟨f₀, r₀, hf₀, _⟩ := exists_canonEpigraph h
  have hV_le : V ≤ tangentHyperplane h := by
    intro v hv
    rw [mem_tangentHyperplane_iff]
    exact (tangent_hessian_nonneg_of_line_disjoint hf₀
      fun τ ↦ hV_disj (τ • v) (V.smul_mem τ hv)).1
  let W : Submodule ℝ (tangentHyperplane h) := V.comap (tangentHyperplane h).subtype
  have hW_map : W.map (tangentHyperplane h).subtype = V := by
    apply Submodule.map_comap_eq_self
    rw [(tangentHyperplane h).range_subtype]
    exact hV_le
  have hW_dim : Module.finrank ℝ W = k := by
    have heq := (Submodule.equivMapOfInjective (tangentHyperplane h).subtype
      (tangentHyperplane h).injective_subtype W).finrank_eq
    rwa [hW_map, hV_dim] at heq
  let k' : Fin (N - 1) := ⟨k - 1, by omega⟩
  have hW_dim' : Module.finrank ℝ W = (k' : ℕ) + 1 := by simp only [k']; omega
  obtain ⟨w, hwW, _, hw_le⟩ :=
    (weingartenOp_isSymmetric h).exists_unit_vector_re_inner_le_eigenvalue
      (finrank_tangentHyperplane h) k' W hW_dim'
  simp only [RCLike.re_to_real] at hw_le
  have hwV : (w : EuclideanSpace ℝ (Fin N)) ∈ V := by simpa [W] using hwW
  have h0_le : 0 ≤ ⟪weingartenOp h w, w⟫_ℝ := by
    rw [inner_weingartenOp_eq_of_epigraph hf₀ w w]
    exact (tangent_hessian_nonneg_of_line_disjoint hf₀
      fun τ ↦ hV_disj (τ • (w : EuclideanSpace ℝ (Fin N))) (V.smul_mem τ hwV)).2 w.2
  have hrev : Fin.rev (⟨N - 1 - k, by omega⟩ : Fin (N - 1)) = k' := by
    ext; simp only [Fin.val_rev, k']; omega
  rw [principalCurvature_def, hrev]
  exact h0_le.trans hw_le

end VariationalCurvatureInequalities

section UnitBall

variable {N : ℕ}

private lemma unitBall_definingFun_props {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : ‖x₀‖ = 1) :
    let Φ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ 1 - ‖x‖ ^ 2
    ContDiffOn ℝ 2 Φ Set.univ ∧ Φ x₀ = 0 ∧ fderiv ℝ Φ x₀ ≠ 0 ∧
      Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1 ∩ Set.univ = {x ∈ Set.univ | 0 < Φ x} := by
  let Φ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ 1 - ‖x‖ ^ 2
  have hd : fderiv ℝ Φ x₀ = -(2 • innerSL ℝ x₀) :=
    ((hasStrictFDerivAt_norm_sq x₀).hasFDerivAt.const_sub 1).fderiv
  have hd_ne : fderiv ℝ Φ x₀ ≠ 0 := fun hz ↦ by
    have hval := congrArg (fun L : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ ↦ L x₀) hz
    rw [hd] at hval; simp [hx₀] at hval
  refine ⟨(contDiff_const.sub (contDiff_norm_sq ℝ)).contDiffOn, by simp [hx₀], hd_ne, ?_⟩
  ext x; simp only [Set.inter_univ, Metric.mem_ball, dist_zero_right, Set.mem_ofPred_eq,
    Set.mem_univ, true_and, sub_pos]
  exact ⟨fun hx ↦ by nlinarith [norm_nonneg x], fun hx ↦ by nlinarith [norm_nonneg x]⟩

private lemma unitBall_grad {x₀ : EuclideanSpace ℝ (Fin N)} :
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm
      (fderiv ℝ (fun x ↦ 1 - ‖x‖ ^ 2) x₀) = (-2 : ℝ) • x₀ := by
  have hd : fderiv ℝ (fun x : EuclideanSpace ℝ (Fin N) ↦ 1 - ‖x‖ ^ 2) x₀ = -(2 • innerSL ℝ x₀) :=
    ((hasStrictFDerivAt_norm_sq x₀).hasFDerivAt.const_sub 1).fderiv
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).injective
  ext v; rw [LinearIsometryEquiv.apply_symm_apply, hd]; simp [innerSL_apply_apply]

/-- At any unit vector `x₀`, the open unit ball `Metric.ball 0 1` has `C²` boundary. -/
theorem hasSmoothBoundaryAt_unitBall {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : ‖x₀‖ = 1) :
    EuclideanGeometry.HasSmoothBoundaryAt 2 (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) x₀ :=
  EuclideanGeometry.hasSmoothBoundaryAt_ball 2 0 zero_lt_one
    (by rw [frontier_ball 0 one_ne_zero, Metric.mem_sphere, dist_zero_right]; exact hx₀)

/-- At any unit vector `x₀`, the open unit ball `Metric.ball 0 1` admits a local `C²` epigraph
representation. -/
theorem isC2EpigraphAt_unitBall {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : ‖x₀‖ = 1) :
    IsC2EpigraphAt (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) x₀ :=
  isC2EpigraphAt_of_hasSmoothBoundaryAt Metric.isOpen_ball (hasSmoothBoundaryAt_unitBall hx₀)

/-- The canonical inward unit normal of the unit ball at `x₀` (`‖x₀‖ = 1`) is `-x₀`. -/
theorem inwardUnitNormal_unitBall {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : ‖x₀‖ = 1)
    (h : IsC2EpigraphAt (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) x₀) :
    inwardUnitNormal h = -x₀ := by
  obtain ⟨hc2, h0, hd_ne, hUV⟩ := unitBall_definingFun_props hx₀
  rw [inwardUnitNormal_eq_of_definingFun isOpen_univ (Set.mem_univ x₀) hc2 h0 hd_ne hUV h,
    unitBall_grad, norm_smul, Real.norm_eq_abs, hx₀, mul_one]
  norm_num; rw [smul_smul]; norm_num

/-- The Weingarten operator of the unit ball at `x₀` (`‖x₀‖ = 1`) is `LinearMap.id`. -/
theorem weingartenOp_unitBall {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : ‖x₀‖ = 1)
    (h : IsC2EpigraphAt (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) x₀) :
    weingartenOp h = LinearMap.id := by
  let Φ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ 1 - ‖x‖ ^ 2
  obtain ⟨hc2, h0, hd_ne, hUV⟩ := unitBall_definingFun_props hx₀
  have hfderiv_all : fderiv ℝ Φ = ((-2 : ℝ) • innerSL ℝ) := by
    ext x v; rw [((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_sub 1).fderiv]
    simp [innerSL_apply_apply]
  have hd2 : fderiv ℝ (fderiv ℝ Φ) x₀ = ((-2 : ℝ) • innerSL ℝ) := by
    rw [hfderiv_all]; exact ((-2 : ℝ) • (innerSL ℝ : EuclideanSpace ℝ (Fin N) →L[ℝ] _)).fderiv
  refine LinearMap.ext fun v ↦ ext_inner_right ℝ fun w ↦ ?_
  rw [inner_weingartenOp_eq_of_definingFun isOpen_univ (Set.mem_univ x₀) hc2 h0 hd_ne hUV h v w,
    unitBall_grad, hd2, norm_smul, Real.norm_eq_abs, hx₀, mul_one]
  simp only [smul_apply, smul_eq_mul, Submodule.coe_inner, LinearMap.id_coe, id_eq]
  rw [innerSL_apply_apply]; norm_num; ring

/-- Every principal curvature of the unit ball at `x₀` (`‖x₀‖ = 1`) equals `1`. -/
theorem principalCurvature_unitBall {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : ‖x₀‖ = 1)
    (h : IsC2EpigraphAt (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) x₀) (i : Fin (N - 1)) :
    principalCurvature h i = 1 := by
  let b := (stdOrthonormalBasis ℝ (tangentHyperplane h)).reindex
    (finCongr (finrank_tangentHyperplane h))
  have hid : (LinearMap.id : tangentHyperplane h →ₗ[ℝ] tangentHyperplane h).IsSymmetric :=
    fun _ _ ↦ rfl
  have heig : hid.eigenvalues (finrank_tangentHyperplane h) = fun _ ↦ (1 : ℝ) :=
    hid.eigenvalues_eq_of_eigenbasis (finrank_tangentHyperplane h) b (fun _ _ _ ↦ le_rfl)
      fun j ↦ by simp
  rw [principalCurvature_def, LinearMap.IsSymmetric.eigenvalues_congr (weingartenOp_unitBall hx₀ h)
    (weingartenOp_isSymmetric h) hid (finrank_tangentHyperplane h), heig]

end UnitBall

section PaperCurvatureTheorems

variable {N : ℕ}

/-- Section 2, Theorem `\label{th4}` (epigraph form): if `U` is an open set satisfying
`G_{Ω, U, k}` (`k ≤ N - 1`) and `∂U` admits a local `C²` epigraph at `x₀ ∈ Ω`, then the sum of
the `k` largest principal curvatures of `∂U` at `x₀` is nonnegative. -/
theorem sum_top_principalCurvatures_nonneg_of_geomTrunc_epigraph
    {k : ℕ} (hkN : k ≤ N - 1) {Ω U : Set (EuclideanSpace ℝ (Fin N))}
    (hU : IsOpen U) (hG : SatisfiesGeomTrunc k Ω U)
    {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀Ω : x₀ ∈ Ω) (h : IsC2EpigraphAt U x₀) :
    0 ≤ ∑ i : Fin k, principalCurvature h ⟨(N - 1) - (i.1 + 1), by omega⟩ := by
  have hx₀U : x₀ ∉ U := fun hxU ↦ h.mem_frontier.2 (hU.interior_eq.symm ▸ hxU)
  rw [satisfiesGeomTrunc_iff] at hG
  obtain ⟨ξ, hξ_orth, hξ_disj⟩ := hG.2 x₀ ⟨hx₀Ω, hx₀U⟩
  exact sum_top_principalCurvatures_nonneg_of_orthonormal h hkN hξ_orth hξ_disj

/-- Section 2, Theorem `\label{th4}`: if `U` is an open set satisfying `G_{Ω, U, k}` (`k ≤ N - 1`)
and `∂U` has `C²` boundary at `x₀ ∈ Ω`, then the sum of the `k` largest principal curvatures of
`∂U` at `x₀` is nonnegative. -/
theorem sum_top_principalCurvatures_nonneg_of_geomTrunc
    {k : ℕ} (hkN : k ≤ N - 1) {Ω U : Set (EuclideanSpace ℝ (Fin N))}
    (hU : IsOpen U) (hG : SatisfiesGeomTrunc k Ω U)
    {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀Ω : x₀ ∈ Ω)
    (hsm : EuclideanGeometry.HasSmoothBoundaryAt 2 U x₀) :
    0 ≤ ∑ i : Fin k,
      principalCurvature (isC2EpigraphAt_of_hasSmoothBoundaryAt hU hsm)
        ⟨(N - 1) - (i.1 + 1), by omega⟩ :=
  sum_top_principalCurvatures_nonneg_of_geomTrunc_epigraph hkN hU hG hx₀Ω
    (isC2EpigraphAt_of_hasSmoothBoundaryAt hU hsm)

/-- Section 2 unnumbered corollary (epigraph form): for any bounded nonnegative lower
semicontinuous viscosity supersolution `u` of `I^-_k u = 0` in `Ω` (`k ≤ N - 1`), if the boundary
of its positivity set `U = {x | 0 < u x}` admits a local `C²` epigraph at `x₀ ∈ Ω`, then the sum
of the `k` largest principal curvatures at `x₀` is nonnegative. -/
theorem sum_top_principalCurvatures_nonneg_of_supersol_epigraph
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) {k : ℕ} (hkN : k ≤ N - 1)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_lsc : LowerSemicontinuous u) (hu_bdd : Bornology.IsBounded (Set.range u))
    (hu_nn : ∀ x, 0 ≤ u x) (hu_sub : IsTruncLaplViscositySupersol s k Ω u)
    {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀Ω : x₀ ∈ Ω)
    (h : IsC2EpigraphAt {x | 0 < u x} x₀) :
    0 ≤ ∑ i : Fin k, principalCurvature h ⟨(N - 1) - (i.1 + 1), by omega⟩ := by
  have hU : IsOpen {x | 0 < u x} := hu_lsc.isOpen_preimage 0
  have hx₀ : u x₀ = 0 := le_antisymm
    (not_lt.mp fun hxU ↦ h.mem_frontier.2 (hU.interior_eq.symm ▸ hxU)) (hu_nn x₀)
  obtain ⟨ξ, hξ_orth, hξ_disj⟩ := exists_orthonormal_notMem_positivitySet_at
    hs (hkN.trans (Nat.sub_le N 1)) hu_lsc hu_bdd hu_nn hu_sub hx₀Ω hx₀
  exact sum_top_principalCurvatures_nonneg_of_orthonormal h hkN hξ_orth hξ_disj

/-- Section 2 unnumbered corollary (Theorems `\label{th1}` + `\label{th4}`): for any bounded
nonnegative lower semicontinuous viscosity supersolution `u` of `I^-_k u = 0` in `Ω` (`k ≤ N - 1`),
if the boundary of its positivity set `U = {x | 0 < u x}` is `C²` at `x₀ ∈ Ω`, then the sum of
the `k` largest principal curvatures at `x₀` is nonnegative. -/
theorem sum_top_principalCurvatures_nonneg_of_supersol
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) {k : ℕ} (hkN : k ≤ N - 1)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_lsc : LowerSemicontinuous u) (hu_bdd : Bornology.IsBounded (Set.range u))
    (hu_nn : ∀ x, 0 ≤ u x) (hu_sub : IsTruncLaplViscositySupersol s k Ω u)
    {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀Ω : x₀ ∈ Ω)
    (hsm : EuclideanGeometry.HasSmoothBoundaryAt 2 {x | 0 < u x} x₀) :
    0 ≤ ∑ i : Fin k,
      principalCurvature (isC2EpigraphAt_of_hasSmoothBoundaryAt (hu_lsc.isOpen_preimage 0) hsm)
        ⟨(N - 1) - (i.1 + 1), by omega⟩ :=
  sum_top_principalCurvatures_nonneg_of_supersol_epigraph hs hkN hu_lsc hu_bdd hu_nn hu_sub hx₀Ω
    (isC2EpigraphAt_of_hasSmoothBoundaryAt (hu_lsc.isOpen_preimage 0) hsm)

/-- Section 3, Theorem `\label{th8}` (epigraph form): if `U` is an open set satisfying
`\mathcal{G}_{Ω, U, k}` (`1 ≤ k ≤ N - 1`) and `∂U` admits a local `C²` epigraph at `x₀ ∈ Ω`, then
the `(N - k)`-th smallest principal curvature (zero-indexed `N - 1 - k`) at `x₀` is nonnegative. -/
theorem kth_principalCurvature_nonneg_of_geomEigen_epigraph
    {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N - 1) {Ω U : Set (EuclideanSpace ℝ (Fin N))}
    (hU : IsOpen U) (hG : SatisfiesGeomEigen k Ω U)
    {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀Ω : x₀ ∈ Ω) (h : IsC2EpigraphAt U x₀) :
    0 ≤ principalCurvature h ⟨N - 1 - k, by omega⟩ := by
  have hx₀U : x₀ ∉ U := fun hxU ↦ h.mem_frontier.2 (hU.interior_eq.symm ▸ hxU)
  rw [satisfiesGeomEigen_iff] at hG
  obtain ⟨V, hV_dim, hV_disj⟩ := hG.2 x₀ ⟨hx₀Ω, hx₀U⟩
  exact kth_principalCurvature_nonneg_of_submodule h hk1 hkN hV_dim hV_disj

/-- Section 3, Theorem `\label{th8}` (`C²` form): if `U` is an open set satisfying
`\mathcal{G}_{Ω, U, k}` (`1 ≤ k ≤ N - 1`) and `∂U` has `C²` boundary at `x₀ ∈ Ω`, then the
`(N - k)`-th smallest principal curvature (zero-indexed `N - 1 - k`) at `x₀` is nonnegative. -/
theorem kth_principalCurvature_nonneg_of_geomEigen
    {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N - 1) {Ω U : Set (EuclideanSpace ℝ (Fin N))}
    (hU : IsOpen U) (hG : SatisfiesGeomEigen k Ω U)
    {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀Ω : x₀ ∈ Ω)
    (hsm : EuclideanGeometry.HasSmoothBoundaryAt 2 U x₀) :
    0 ≤ principalCurvature (isC2EpigraphAt_of_hasSmoothBoundaryAt hU hsm)
      ⟨N - 1 - k, by omega⟩ :=
  kth_principalCurvature_nonneg_of_geomEigen_epigraph hk1 hkN hU hG hx₀Ω
    (isC2EpigraphAt_of_hasSmoothBoundaryAt hU hsm)

/-- Section 3, Theorem `\label{th8}` (`C^∞` form): if `U` is an open set satisfying
`\mathcal{G}_{Ω, U, k}` (`1 ≤ k ≤ N - 1`) and `∂U` is smooth (`C^∞`) at `x₀ ∈ Ω`, then the
`(N - k)`-th smallest principal curvature (zero-indexed `N - 1 - k`) at `x₀` is nonnegative. -/
theorem kth_principalCurvature_nonneg_of_geomEigen_smooth
    {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N - 1) {Ω U : Set (EuclideanSpace ℝ (Fin N))}
    (hU : IsOpen U) (hG : SatisfiesGeomEigen k Ω U)
    {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀Ω : x₀ ∈ Ω)
    (hsm : EuclideanGeometry.HasSmoothBoundaryAt ⊤ U x₀) :
    0 ≤ principalCurvature (isC2EpigraphAt_of_hasSmoothBoundaryAt hU (hsm.of_le le_top))
      ⟨N - 1 - k, by omega⟩ :=
  kth_principalCurvature_nonneg_of_geomEigen hk1 hkN hU hG hx₀Ω (hsm.of_le le_top)

/-- Section 3 corollary (epigraph form): for any bounded nonnegative lower semicontinuous viscosity
supersolution `u` of `I_k u = 0` in `Ω` (`1 ≤ k ≤ N - 1`), if the boundary of its positivity set
`U = {x | 0 < u x}` admits a local `C²` epigraph at `x₀ ∈ Ω`, then the `(N - k)`-th smallest
principal curvature (zero-indexed `N - 1 - k`) at `x₀` is nonnegative. -/
theorem kth_principalCurvature_nonneg_of_supersol_epigraph
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N - 1)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_lsc : LowerSemicontinuous u) (hu_bdd : Bornology.IsBounded (Set.range u))
    (hu_nn : ∀ x, 0 ≤ u x) (hu_sub : IsFracEigenViscositySupersol s k Ω u)
    {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀Ω : x₀ ∈ Ω)
    (h : IsC2EpigraphAt {x | 0 < u x} x₀) :
    0 ≤ principalCurvature h ⟨N - 1 - k, by omega⟩ := by
  have hU : IsOpen {x | 0 < u x} := hu_lsc.isOpen_preimage 0
  have hx₀ : u x₀ = 0 := le_antisymm
    (not_lt.mp fun hxU ↦ h.mem_frontier.2 (hU.interior_eq.symm ▸ hxU)) (hu_nn x₀)
  obtain ⟨V, hV_dim, hV_disj⟩ := exists_submodule_notMem_positivitySet_at
    hs hk1 (hkN.trans (Nat.sub_le N 1)) hu_lsc hu_bdd hu_nn hu_sub hx₀Ω hx₀
  exact kth_principalCurvature_nonneg_of_submodule h hk1 hkN hV_dim hV_disj

/-- Section 3 corollary (`C²` form): for any bounded nonnegative lower semicontinuous viscosity
supersolution `u` of `I_k u = 0` in `Ω` (`1 ≤ k ≤ N - 1`), if the boundary of its positivity set
`U = {x | 0 < u x}` is `C²` at `x₀ ∈ Ω`, then the `(N - k)`-th smallest principal curvature
(zero-indexed `N - 1 - k`) at `x₀` is nonnegative. -/
theorem kth_principalCurvature_nonneg_of_supersol
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N - 1)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_lsc : LowerSemicontinuous u) (hu_bdd : Bornology.IsBounded (Set.range u))
    (hu_nn : ∀ x, 0 ≤ u x) (hu_sub : IsFracEigenViscositySupersol s k Ω u)
    {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀Ω : x₀ ∈ Ω)
    (hsm : EuclideanGeometry.HasSmoothBoundaryAt 2 {x | 0 < u x} x₀) :
    0 ≤ principalCurvature (isC2EpigraphAt_of_hasSmoothBoundaryAt (hu_lsc.isOpen_preimage 0) hsm)
      ⟨N - 1 - k, by omega⟩ :=
  kth_principalCurvature_nonneg_of_supersol_epigraph hs hk1 hkN hu_lsc hu_bdd hu_nn hu_sub hx₀Ω
    (isC2EpigraphAt_of_hasSmoothBoundaryAt (hu_lsc.isOpen_preimage 0) hsm)

/-- Section 3 corollary (`C^∞` form): for any bounded nonnegative lower semicontinuous viscosity
supersolution `u` of `I_k u = 0` in `Ω` (`1 ≤ k ≤ N - 1`), if the boundary of its positivity set
`U = {x | 0 < u x}` is smooth (`C^∞`) at `x₀ ∈ Ω`, then the `(N - k)`-th smallest principal
curvature (zero-indexed `N - 1 - k`) at `x₀` is nonnegative. -/
theorem kth_principalCurvature_nonneg_of_supersol_smooth
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N - 1)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_lsc : LowerSemicontinuous u) (hu_bdd : Bornology.IsBounded (Set.range u))
    (hu_nn : ∀ x, 0 ≤ u x) (hu_sub : IsFracEigenViscositySupersol s k Ω u)
    {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀Ω : x₀ ∈ Ω)
    (hsm : EuclideanGeometry.HasSmoothBoundaryAt ⊤ {x | 0 < u x} x₀) :
    0 ≤ principalCurvature
      (isC2EpigraphAt_of_hasSmoothBoundaryAt (hu_lsc.isOpen_preimage 0) (hsm.of_le le_top))
      ⟨N - 1 - k, by omega⟩ :=
  kth_principalCurvature_nonneg_of_supersol hs hk1 hkN hu_lsc hu_bdd hu_nn hu_sub hx₀Ω
    (hsm.of_le le_top)

end PaperCurvatureTheorems

end Papers.arxiv_2208_08164

end
