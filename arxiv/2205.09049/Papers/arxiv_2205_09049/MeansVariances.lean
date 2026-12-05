module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason Cantarella, Tetsuo Deguchi, Clayton
   Shonkwiler, Erica Uehara, "Random graph embeddings with general edge potentials",
   arXiv:2205.09049 (v1), https://arxiv.org/abs/2205.09049. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_09049.CovarianceTheory
public import Papers.arxiv_2205_09049.ProbabilityModels

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.SpecialFunctions.Exp.StretchedDecay
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Projection

/-!
# Phantom Network Theory, Cycle-Graph Gyradius, Freely Jointed Rings, and Gaussian Rings

Formalizes the remainder of Section 5 (from `\label{cor:phantom network theory}` through
`\label{cor:Gaussian ring}`) of Cantarella, Deguchi, Shonkwiler, and Uehara, *Random graph
embeddings with general edge potentials* (`arXiv:2205.09049v1`), on canonical `Mathlib`, `TauCeti`,
and `PaperLib` carriers under standard Lean axioms:

- **Phantom network theory**: orthogonal projection matrix
  `P_im G d` onto `LinearMap.range (bdyStar G d)`, identification of `condDistZero G d
  (stdGaussian (ED E d))` with both `(stdGaussian (LinearMap.range (bdyStar G d))).map
  Submodule.subtypeL` and `multivariateGaussian 0 (P_im G d)`, computation of its covariance matrix
  `P_im G d` and coordinate edge block `edCovBlock`, and the phantom network expected radius of
  gyration formula `gyradius νG = (d / |V|) * tr (laplacian G)⁺`.
- **Cycle-graph gyradius**: edge permutation action
  `permActED`, permutation invariance of `condDistZero (cycleGraph e) d μ` for i.i.d. edge
  potentials, uniformity of conditioned expected squared edge lengths `lam`, explicit block
  covariance `(d : ℝ) • edCovBlock μG = (lam * e / (e - 1)) • 1 - (lam / (e - 1)) • onesMatrix`
  for `2 ≤ e`, and `gyradius νG = lam * (e + 1) / 12` for all `e ≥ 1`.
- **Freely jointed ring gyradius**: `lam = 1` and
  `gyradius νG = (e + 1) / 12` for `3 ≤ e`.
- **Gaussian ring gyradius (`\label{cor:Gaussian ring}`, repaired)**: exact formula
  `gyradius νG = d * (e ^ 2 - 1) / (12 * e)` and conditioned edge length `lam = d * (e - 1) / e`
  for all `d : ℕ` and `e ≥ 1`, yielding `(e ^ 2 - 1) / (4 * e)` in dimension `d = 3`.

## Main declarations

- `Papers.arxiv_2205_09049.P_im`, `Papers.arxiv_2205_09049.posSemidef_P_im`,
  `Papers.arxiv_2205_09049.condDistZero_stdGaussian_eq`,
  `Papers.arxiv_2205_09049.covMatrix_condDistZero_stdGaussian`,
  `Papers.arxiv_2205_09049.gyradius_phantom_network`
- `Papers.arxiv_2205_09049.permActED`,
  `Papers.arxiv_2205_09049.condDistZero_cycleGraph_permInvariant`,
  `Papers.arxiv_2205_09049.edCovBlock_cycleGraph_eq`,
  `Papers.arxiv_2205_09049.cycle_graph_gyradius`
- `Papers.arxiv_2205_09049.freely_jointed_ring_gyradius`
- `Papers.arxiv_2205_09049.gaussian_ring_gyradius`,
  `Papers.arxiv_2205_09049.gaussian_ring_gyradius_three`

## Source correspondence

Source file: `general-potentials.tex` (`arXiv:2205.09049v1`)

- `\label{cor:phantom network theory}`: `P_im`, `condDistZero_stdGaussian_eq`,
  `covMatrix_condDistZero_stdGaussian`, `gyradius_phantom_network`.
- `\label{prop:cycle graph gyradius}`: `permActED`, `condDistZero_cycleGraph_permInvariant`,
  `edCovBlock_cycleGraph_eq`, `cycle_graph_gyradius`.
- `\label{cor:freely jointed ring}`: `freely_jointed_ring_gyradius`.
- `\label{cor:Gaussian ring}` (repaired): `gaussian_ring_gyradius`,
  `gaussian_ring_gyradius_three`.

## Formalization Notes

In `general-potentials.tex` (`arXiv:2205.09049v1`),
`\label{cor:Gaussian ring}` and its proof omit the ambient dimension factor `d = 3`: the proof
states `λ = (e - 1) / e` instead of `3 * (e - 1) / e` and concludes
`gyradius = (e ^ 2 - 1) / (12 * e)` instead of `(e ^ 2 - 1) / (4 * e)` (in general dimension `d`,
`λ = d * (e - 1) / e` and `gyradius = d * (e ^ 2 - 1) / (12 * e)`). Both the general-dimension
formulas and the corrected `d = 3` identity are proved in `gaussian_ring_gyradius` and
`gaussian_ring_gyradius_three`.
-/

public section

namespace Papers.arxiv_2205_09049

open Filter Function InnerProductSpace Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal Kronecker RealInnerProductSpace Matrix.Norms.Frobenius

/-! ### Phantom Network Theory -/

section PhantomNetwork

/-- Orthogonal projection matrix onto `LinearMap.range (bdyStar G d)`, given in standard
coordinates by `Matrix.toEuclideanLin.symm (bdyStar G d ∘ₗ (bdyStar G d).moorePenroseInverse)`. -/
noncomputable def P_im {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) (d : ℕ) : Matrix (Fin d × E) (Fin d × E) ℝ :=
  Matrix.toEuclideanLin.symm (bdyStar G d ∘ₗ (bdyStar G d).moorePenroseInverse)

/-- Definitional expansion of `P_im`. -/
theorem P_im_def {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) (d : ℕ) :
    P_im G d = Matrix.toEuclideanLin.symm (bdyStar G d ∘ₗ (bdyStar G d).moorePenroseInverse) := by
  rfl

private lemma P_im_toEuclideanLin {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) (d : ℕ) :
    (P_im G d).toEuclideanLin = (LinearMap.range (bdyStar G d)).starProjection.toLinearMap := by
  rw [P_im_def, Matrix.toEuclideanLin.apply_symm_apply, comp_moorePenroseInverse_eq_starProjection]

/-- `P_im G d` is positive semidefinite for every multigraph `G` and dimension `d`. -/
theorem posSemidef_P_im {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) (d : ℕ) :
    (P_im G d).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  have hS := (bdyStar G d).isMoorePenroseInverse_moorePenroseInverse
  have hP_eq : (P_im G d).toEuclideanLin = bdyStar G d ∘ₗ (bdyStar G d).moorePenroseInverse := by
    rw [P_im_def, Matrix.toEuclideanLin.apply_symm_apply]
  have hP_sym : (P_im G d).toEuclideanLin.IsSymmetric := by
    rw [hP_eq]
    exact hS.isSymmetric_comp
  refine ⟨Matrix.isSymmetric_toEuclideanLin_iff.mp hP_sym, fun x ↦ ?_⟩
  let y : ED E d := WithLp.toLp 2 x
  have hinner : star x ⬝ᵥ (P_im G d *ᵥ x) =
      ⟪y, (bdyStar G d ∘ₗ (bdyStar G d).moorePenroseInverse) y⟫_ℝ := by
    rw [← hP_eq, ← weightedInner_def]
    exact (weightedInner_eq_dotProduct_mulVec (P_im G d) y y).symm
  have hidem : (bdyStar G d ∘ₗ (bdyStar G d).moorePenroseInverse)
      ((bdyStar G d ∘ₗ (bdyStar G d).moorePenroseInverse) y) =
      (bdyStar G d ∘ₗ (bdyStar G d).moorePenroseInverse) y :=
    congrArg (bdyStar G d) (hS.apply_apply_apply' _)
  rw [hinner]
  calc ⟪y, (bdyStar G d ∘ₗ (bdyStar G d).moorePenroseInverse) y⟫_ℝ
    _ = ⟪y, (bdyStar G d ∘ₗ (bdyStar G d).moorePenroseInverse)
          ((bdyStar G d ∘ₗ (bdyStar G d).moorePenroseInverse) y)⟫_ℝ :=
        congrArg (fun z ↦ ⟪y, z⟫_ℝ) hidem.symm
    _ = ⟪(bdyStar G d ∘ₗ (bdyStar G d).moorePenroseInverse) y,
          (bdyStar G d ∘ₗ (bdyStar G d).moorePenroseInverse) y⟫_ℝ :=
        (hS.isSymmetric_comp y _).symm
    _ ≥ 0 := real_inner_self_nonneg

private lemma bdy_adjoint_comp_moorePenroseInverse_self {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) :
    (bdy G).adjoint ∘ₗ (bdy G).adjoint.moorePenroseInverse =
      (bdy G).moorePenroseInverse ∘ₗ bdy G := by
  rw [LinearMap.moorePenroseInverse_adjoint, ← LinearMap.adjoint_comp,
    (bdy G).isMoorePenroseInverse_moorePenroseInverse.isSymmetric_comp'.adjoint_eq]

private lemma P_im_eq_kronecker {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) (d : ℕ) :
    P_im G d =
      (1 : Matrix (Fin d) (Fin d) ℝ) ⊗ₖ
        Matrix.toEuclideanLin.symm ((bdy G).moorePenroseInverse ∘ₗ bdy G) := by
  let M : Matrix E E ℝ := Matrix.toEuclideanLin.symm ((bdy G).moorePenroseInverse ∘ₗ bdy G)
  have hM_herm : M.IsHermitian := by
    apply Matrix.isSymmetric_toEuclideanLin_iff.mp
    rw [Matrix.toEuclideanLin.apply_symm_apply]
    exact (bdy G).isMoorePenroseInverse_moorePenroseInverse.isSymmetric_comp'
  have hMT : Mᵀ = M := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hM_herm.eq
  have hlin : bdyStar G d ∘ₗ (bdyStar G d).moorePenroseInverse =
      ((1 : Matrix (Fin d) (Fin d) ℝ) ⊗ₖ M).toEuclideanLin := by
    rw [moorePenroseInverse_bdyStar_eq, bdyStar_def, ← homPullbackEuclidean_comp,
      show (bdy G).moorePenroseInverse ∘ₗ bdy G = M.toEuclideanLin from
        (Matrix.toEuclideanLin.apply_symm_apply _).symm,
      homPullbackEuclidean_toEuclideanLin, hMT]
  rw [P_im_def, hlin, LinearEquiv.symm_apply_apply]

private lemma toEuclideanLin_symm_comp {ι₁ ι₂ ι₃ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (A : EuclideanSpace ℝ ι₂ →ₗ[ℝ] EuclideanSpace ℝ ι₃)
    (B : EuclideanSpace ℝ ι₁ →ₗ[ℝ] EuclideanSpace ℝ ι₂) :
    Matrix.toEuclideanLin.symm (A ∘ₗ B) =
      Matrix.toEuclideanLin.symm A * Matrix.toEuclideanLin.symm B := by
  classical
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toLpLin_mul_same, Matrix.toEuclideanLin.apply_symm_apply,
    Matrix.toEuclideanLin.apply_symm_apply, Matrix.toEuclideanLin.apply_symm_apply]

/-- For any connected multigraph `G` and ambient dimension `d`, the conditional standard Gaussian
`condDistZero G d (stdGaussian (ED E d))` coincides with the pushforward of `stdGaussian` on
`LinearMap.range (bdyStar G d)` and with `multivariateGaussian 0 (P_im G d)`. -/
theorem condDistZero_stdGaussian_eq {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : DirectedMultigraph V E} (hconn : G.toGraph.Connected) (d : ℕ) :
    condDistZero G d (stdGaussian (ED E d)) =
        (stdGaussian (LinearMap.range (bdyStar G d))).map
          (LinearMap.range (bdyStar G d)).subtypeL ∧
      condDistZero G d (stdGaussian (ED E d)) = multivariateGaussian 0 (P_im G d) := by
  let K := LinearMap.range (bdyStar G d)
  let cEd : ℝ := (2 * Real.pi) ^ (-(Fintype.card (Fin d × E) : ℝ) / 2)
  let p : ED E d → ℝ := fun Z ↦ cEd * Real.exp (-‖Z‖ ^ 2 / 2)
  have hcEd_pos : 0 < cEd := by dsimp [cEd]; positivity
  have hp_cont : Continuous p := by
    dsimp [p]
    fun_prop
  have hp_nonneg : ∀ Z : ED E d, 0 ≤ p Z := fun Z ↦ by
    dsimp [p]
    positivity
  have hp_pos : ∀ Z ∈ (Set.univ : Set (ED E d)), 0 < p Z := fun Z _ ↦ by
    dsimp [p]
    positivity
  have hμ_dens : stdGaussian (ED E d) = volume.withDensity fun Z ↦ ENNReal.ofReal (p Z) :=
    TauCeti.Probability.stdGaussian_eq_withDensity
  have horth : IsOrthInvariantED E d (stdGaussian (ED E d)) :=
    (compatibility_stdGaussian_phantom hconn d).1.isOrthInvariantED
  have himg : projIDSub G d '' Set.univ = (Set.univ : Set (ID G d)) := by
    ext W
    refine ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ ⟨(W : ED E d), Set.mem_univ _, ?_⟩⟩
    rw [projIDSub_def]
    exact (ID G d).orthogonalProjectionOnto_mem_subspace_eq_self W
  have hp_decay_real : ∀ n : ℤ,
      Asymptotics.IsLittleO Filter.atTop (fun r : ℝ ↦ cEd * Real.exp (-r ^ 2 / 2))
        (fun r : ℝ ↦ r ^ n) := fun n ↦ by
    have h0 := TauCeti.isLittleO_exp_neg_mul_rpow_rpow_atTop (c := (2 : ℝ)⁻¹) (α := 2)
      (by norm_num) zero_lt_two (n : ℝ)
    refine (h0.const_mul_left cEd).congr' ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with r _
      rw [Real.rpow_two]
      congr 2
      ring
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r _
      exact Real.rpow_intCast r n
  have hp_decay : ∀ n : ℤ,
      Asymptotics.IsLittleO (Filter.comap norm Filter.atTop) p (fun Z : ED E d ↦ ‖Z‖ ^ n) :=
    fun n ↦ (hp_decay_real n).comp_tendsto Filter.tendsto_comap
  have hdis := disintegration_with_density hconn hp_cont hp_nonneg hμ_dens horth
    isOpen_univ isOpen_univ himg (Set.mem_univ 0) hp_pos hp_decay
  have hm0_pos : 0 < fiberHausdorffDensity G d p 0 := hdis.2.2.1.2 0 (Set.mem_univ 0)
  obtain ⟨hcond_prob, hcond_eq, -⟩ := hdis.2.2.2.2 0 (Set.mem_univ 0)
  have : IsProbabilityMeasure (condDistZero G d (stdGaussian (ED E d))) := by
    rw [condDistZero_def]
    exact isProbabilityMeasure_condDist ⟨_, hcond_prob⟩
  have hprob_map : IsProbabilityMeasure ((stdGaussian K).map K.subtypeL) :=
    (Measure.isProbabilityMeasure_map_iff K.subtypeL.continuous.aemeasurable).mpr inferInstance
  let cK : ℝ := (2 * Real.pi) ^ (-(Module.finrank ℝ K : ℝ) / 2)
  have hcK_pos : 0 < cK := by dsimp [cK]; positivity
  let c₁ : ℝ := (fiberHausdorffDensity G d p 0)⁻¹ * cEd
  have hc₁_pos : 0 < c₁ := mul_pos (inv_pos.mpr hm0_pos) hcEd_pos
  let α : ℝ := c₁ / cK
  have hα_pos : 0 < α := div_pos hc₁_pos hcK_pos
  have hdimK : Module.finrank ℝ K = d * (Fintype.card V - 1) := finrank_range_bdyStar hconn d
  have hhaus : μHE[d * (Fintype.card V - 1)].restrict (projIDSub G d ⁻¹' {(0 : ID G d)}) =
      (volume : Measure K).map K.subtype := by
    rw [preimage_projIDSub_singleton_zero, ← hdimK]
    change μHE[Module.finrank ℝ K].restrict (K : Set (ED E d)) = (volume : Measure K).map K.subtype
    have hrange : Set.range (K.subtype : K → ED E d) = (K : Set (ED E d)) := Subtype.range_coe
    rw [← hrange, ← isometry_subtype_coe.map_euclideanHausdorffMeasure,
      InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
  have hsub_meas : Measurable (K.subtype : K → ED E d) := by
    simpa [Submodule.coe_subtype] using
      (continuous_subtype_val : Continuous (Subtype.val : K → ED E d)).measurable
  have hscale : ∀ s : Set (ED E d), MeasurableSet s →
      condDistZero G d (stdGaussian (ED E d)) s =
        ENNReal.ofReal α * ((stdGaussian K).map K.subtypeL) s := by
    intro s hs
    have h1 : condDistZero G d (stdGaussian (ED E d)) s =
        ∫⁻ a : K, s.indicator (fun Z : ED E d ↦ ENNReal.ofReal (c₁ * Real.exp (-‖Z‖ ^ 2 / 2)))
          (K.subtype a) ∂volume := by
      have hf_meas : Measurable (s.indicator
          fun Z : ED E d ↦ ENNReal.ofReal ((fiberHausdorffDensity G d p 0)⁻¹ * p Z)) :=
        ((continuous_const.mul hp_cont).measurable.ennreal_ofReal).indicator hs
      rw [condDistZero_def, hcond_eq, withDensity_apply _ hs, hhaus,
        ← lintegral_indicator hs, lintegral_map hf_meas hsub_meas]
      · refine lintegral_congr fun a ↦ ?_
        by_cases ha : (a : ED E d) ∈ s
        · simp only [K.subtype_apply, ha, indicator_of_mem]
          congr 1
          dsimp [c₁, p]
          ring
        · simp [ha]
    have h2 : ((stdGaussian K).map K.subtypeL) s =
        ∫⁻ a : K, s.indicator (fun Z : ED E d ↦ ENNReal.ofReal (cK * Real.exp (-‖Z‖ ^ 2 / 2)))
          (K.subtype a) ∂volume := by
      rw [Measure.map_apply K.subtypeL.continuous.measurable hs,
        TauCeti.Probability.stdGaussian_eq_withDensity_norm K,
        withDensity_apply _ (hs.preimage K.subtypeL.continuous.measurable),
        ← lintegral_indicator (hs.preimage K.subtypeL.continuous.measurable)]
      refine lintegral_congr fun a ↦ ?_
      by_cases ha : (a : ED E d) ∈ s
      · have ha' : a ∈ K.subtypeL ⁻¹' s := ha
        simp only [ha', indicator_of_mem, K.subtype_apply, ha, Submodule.norm_coe, cK]
      · simp [ha]
    have h_int_rhs : Measurable (fun a : K ↦ s.indicator
        (fun Z : ED E d ↦ ENNReal.ofReal (cK * Real.exp (-‖Z‖ ^ 2 / 2))) (K.subtype a)) :=
      (((continuous_const.mul (Real.continuous_exp.comp
        (((continuous_norm.pow 2).neg).div_const 2))).measurable.ennreal_ofReal).indicator
        hs).comp hsub_meas
    rw [h1, h2, ← lintegral_const_mul _ h_int_rhs]
    refine lintegral_congr fun a ↦ ?_
    by_cases ha : (a : ED E d) ∈ s
    · simp only [K.subtype_apply, ha, indicator_of_mem]
      rw [← ENNReal.ofReal_mul hα_pos.le]
      congr 1
      dsimp [α]
      field_simp [hcK_pos.ne']
    · simp [ha]
  have hα_one : ENNReal.ofReal α = 1 := by
    have huniv := hscale Set.univ MeasurableSet.univ
    rw [measure_univ, measure_univ, mul_one] at huniv
    exact huniv.symm
  have hpart1 : condDistZero G d (stdGaussian (ED E d)) = (stdGaussian K).map K.subtypeL := by
    ext s hs
    rw [hscale s hs, hα_one, one_mul]
  refine ⟨hpart1, hpart1.trans ?_⟩
  have hproj_eq : (stdGaussian K).map K.subtypeL =
      (stdGaussian (ED E d)).map K.starProjection := by
    rw [← K.map_orthogonalProjectionOnto_stdGaussian, Measure.map_map
      K.subtypeL.continuous.measurable K.orthogonalProjectionOnto.continuous.measurable]
    rfl
  refine IsGaussian.ext ?_ ?_
  · rw [ProbabilityTheory.integral_id_multivariateGaussian',
      integral_map K.subtypeL.continuous.aemeasurable continuous_id.aestronglyMeasurable]
    change ∫ x, K.subtypeL (id x) ∂stdGaussian K = 0
    rw [K.subtypeL.integral_comp_comm IsGaussian.integrable_id]
    change K.subtypeL (∫ x, x ∂stdGaussian K) = 0
    rw [integral_id_stdGaussian, map_zero]
  · ext u v
    rw [hproj_eq,
      covarianceBilin_map IsGaussian.memLp_two_id K.starProjection u v,
      covarianceBilin_stdGaussian, innerSL_apply_apply,
      ContinuousLinearMap.adjoint_inner_left,
      covarianceBilin_multivariateGaussian (posSemidef_P_im G d) u v]
    have hP_sym : (P_im G d).toEuclideanLin.IsSymmetric := by
      rw [P_im_def, Matrix.toEuclideanLin.apply_symm_apply]
      exact (bdyStar G d).isMoorePenroseInverse_moorePenroseInverse.isSymmetric_comp
    have hadj : K.starProjection.adjoint = K.starProjection := by
      apply ContinuousLinearMap.coe_injective
      change K.starProjection.toLinearMap.adjoint = K.starProjection.toLinearMap
      rw [← P_im_toEuclideanLin G d]
      exact hP_sym.adjoint_eq
    have hidem : K.starProjection (K.starProjection v) = K.starProjection v :=
      Submodule.starProjection_mem_subspace_eq_self _
    rw [hadj, hidem]
    change ⟪u, K.starProjection.toLinearMap v⟫_ℝ = star u.ofLp ⬝ᵥ P_im G d *ᵥ v.ofLp
    rw [← P_im_toEuclideanLin G d, ← weightedInner_def, weightedInner_eq_dotProduct_mulVec]

/-- Second moments and covariance structure of `condDistZero G d (stdGaussian (ED E d))`:
`TauCeti.covMatrix μG = P_im G d`, `MemLp id 2 μG`, and for `[NeZero d]`,
`edCovBlock μG = mat(∂ᵀ ∘ₗ ∂ᵀ⁺) = mat(∂⁺ ∘ₗ ∂)`. -/
theorem covMatrix_condDistZero_stdGaussian {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : DirectedMultigraph V E} (hconn : G.toGraph.Connected) (d : ℕ) :
    let μG := condDistZero G d (stdGaussian (ED E d))
    TauCeti.covMatrix μG = P_im G d ∧
      MemLp id 2 μG ∧
      (∀ [NeZero d],
        edCovBlock μG =
            Matrix.toEuclideanLin.symm ((bdy G).adjoint ∘ₗ (bdy G).adjoint.moorePenroseInverse) ∧
          edCovBlock μG = Matrix.toEuclideanLin.symm ((bdy G).moorePenroseInverse ∘ₗ bdy G)) := by
  intro μG
  have hdist := (condDistZero_stdGaussian_eq hconn d).2
  have hcov : TauCeti.covMatrix μG = P_im G d := by
    change TauCeti.covMatrix (condDistZero G d (stdGaussian (ED E d))) = P_im G d
    rw [hdist, TauCeti.Probability.covMatrix_multivariateGaussian 0 (posSemidef_P_im G d)]
  have hmem : MemLp id 2 μG := by
    change MemLp id 2 (condDistZero G d (stdGaussian (ED E d)))
    rw [hdist]
    exact IsGaussian.memLp_two_id
  refine ⟨hcov, hmem, fun [NeZero d] ↦ ?_⟩
  have heq : edCovBlock μG = Matrix.toEuclideanLin.symm ((bdy G).moorePenroseInverse ∘ₗ bdy G) := by
    ext e₁ e₂
    rw [edCovBlock_apply, hcov, P_im_eq_kronecker, Matrix.kroneckerMap_apply, Matrix.one_apply]
    simp
  refine ⟨?_, heq⟩
  rw [heq, bdy_adjoint_comp_moorePenroseInverse_self]

/-- **Phantom network theory expected radius of gyration**:
for any connected multigraph `G` and ambient dimension `d`, `stdGaussian (ED E d)` is admissible
and `G`-compatible, and `νG := (condDistZero G d μ).map (bdyStar G d).moorePenroseInverse` has
`gyradius νG = (d / |V|) * tr (laplacian G)⁺`. -/
theorem gyradius_phantom_network {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : DirectedMultigraph V E} (hconn : G.toGraph.Connected) (d : ℕ) :
    let μ : Measure (ED E d) := stdGaussian (ED E d)
    let μG : Measure (ED E d) := condDistZero G d μ
    let νG : Measure (VP V d) := μG.map (bdyStar G d).moorePenroseInverse
    IsAdmissibleMeasure E d μ ∧ IsGraphCompatible G d μ ∧
      gyradius νG =
        ((d : ℝ) / (Fintype.card V : ℝ)) *
          (Matrix.toEuclideanLin.symm (laplacian G).moorePenroseInverse).trace := by
  intro μ μG νG
  obtain ⟨hadm, hcompat⟩ := compatibility_stdGaussian_phantom hconn d
  refine ⟨hadm, hcompat, ?_⟩
  rcases eq_or_ne d 0 with rfl | hd
  · have hzero : ∀ X : VP V 0, ‖X‖ ^ 2 = 0 := fun X ↦ by
      have hX : X = 0 := Subsingleton.elim X 0
      simp [hX]
    simp [νG, gyradius_def, hzero]
  · have : NeZero d := ⟨hd⟩
    have hdist := (condDistZero_stdGaussian_eq hconn d).2
    have hprob : IsProbabilityMeasure μG := by
      change IsProbabilityMeasure (condDistZero G d (stdGaussian (ED E d)))
      rw [hdist]
      infer_instance
    have horth : IsOrthInvariantED E d μG := (disintegration_orthInvariant hcompat).2.1
    obtain ⟨-, hmem, hed_block⟩ := covMatrix_condDistZero_stdGaussian hconn d
    obtain ⟨hed_adj, -⟩ := hed_block
    rw [show νG = μG.map (bdyStar G d).moorePenroseInverse from rfl,
      gyradius_eq_trace_edCovBlock G horth hmem, hed_adj,
      ← toEuclideanLin_symm_comp, ← toEuclideanLin_symm_comp,
      (bdy G).adjoint.isMoorePenroseInverse_moorePenroseInverse.comp_comp_self',
      ← moorePenroseInverse_laplacian_eq]

end PhantomNetwork

/-! ### Cycle Graph Gyradius -/

section CycleGraphGyradius

private lemma measure_pi_const_map_perm {ι E : Type*} [Fintype ι] [MeasurableSpace E]
    (ρ₀ : Measure E) [SigmaFinite ρ₀] (σ : Equiv.Perm ι) :
    (Measure.pi fun _ : ι ↦ ρ₀).map (fun (f : ι → E) i ↦ f (σ i)) =
      Measure.pi fun _ : ι ↦ ρ₀ := by
  have heq : (fun (f : ι → E) i ↦ f (σ i)) =
      ⇑(MeasurableEquiv.piCongrLeft (fun _ : ι ↦ E) σ).symm := by
    funext f i
    exact (Equiv.piCongrLeft_symm_apply (fun _ : ι ↦ E) σ f i).symm
  rw [heq]
  exact (MeasureTheory.measurePreserving_piCongrLeft (fun _ : ι ↦ ρ₀) σ).symm.map_eq

/-- Isometric linear permutation action `W ↦ ((k, i) ↦ W (k, σ i))` on `ED E d`. -/
noncomputable def permActED {E : Type*} [Fintype E] {d : ℕ} (σ : Equiv.Perm E) :
    ED E d ≃ₗᵢ[ℝ] ED E d where
  toFun W := WithLp.toLp 2 fun ke ↦ W (ke.1, σ ke.2)
  map_add' _ _ := by ext ke; rfl
  map_smul' _ _ := by ext ke; rfl
  invFun W := WithLp.toLp 2 fun ke ↦ W (ke.1, σ.symm ke.2)
  left_inv W := by ext ⟨k, e⟩; simp
  right_inv W := by ext ⟨k, e⟩; simp
  norm_map' W := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
      PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact Equiv.sum_comp σ fun i ↦ ‖W (k, i)‖ ^ 2

/-- Definitional expansion of `permActED`. -/
theorem permActED_def {E : Type*} [Fintype E] {d : ℕ} (σ : Equiv.Perm E) (W : ED E d) :
    permActED σ W = WithLp.toLp 2 fun ke ↦ W (ke.1, σ ke.2) := by rfl

@[simp]
theorem permActED_apply {E : Type*} [Fintype E] {d : ℕ} (σ : Equiv.Perm E) (W : ED E d)
    (ke : Fin d × E) :
    permActED σ W ke = W (ke.1, σ ke.2) := by rfl

@[simp]
private lemma edgeDisp_permActED {E : Type*} [Fintype E] {d : ℕ} (σ : Equiv.Perm E) (W : ED E d)
    (i : E) :
    edgeDisp (permActED σ W) i = edgeDisp W (σ i) := by
  ext k; simp only [edgeDisp_apply, permActED_apply]

private lemma projIDSub_cycleGraph_permActED {e d : ℕ} [NeZero e] (σ : Equiv.Perm (Fin e))
    (Z : ED (Fin e) d) :
    projIDSub (cycleGraph e) d (permActED σ Z) = projIDSub (cycleGraph e) d Z := by
  ext1
  rw [coe_projIDSub_apply, coe_projIDSub_apply, ← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker,
    ker_projID_eq_range_bdyStar, mem_range_bdyStar_iff_failureToClose_eq_zero]
  intro ℓ hℓ
  rw [loopSpace_def, ker_bdy_cycleGraph_eq_span_onesVec, Submodule.mem_span_singleton] at hℓ
  obtain ⟨c, rfl⟩ := hℓ
  ext k
  simp only [failureToClose_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply,
    permActED_apply, PiLp.zero_apply, onesVec_apply, mul_one, sub_mul, Finset.sum_sub_distrib]
  have hsum : ∑ i : Fin e, Z (k, σ i) * c = ∑ i : Fin e, Z (k, i) * c :=
    Equiv.sum_comp σ fun i ↦ Z (k, i) * c
  rw [hsum, sub_self]

/-- For any `cycleGraph e`-compatible joint measure `μ := jointEdgeMeasure (fun _ ↦ ρ₀)`,
`condDistZero (cycleGraph e) d μ` is invariant under every edge permutation `permActED σ`. -/
theorem condDistZero_cycleGraph_permInvariant {e d : ℕ} [NeZero e]
    {ρ₀ : Measure (EuclideanSpace ℝ (Fin d))} [SigmaFinite ρ₀]
    (hcompat : IsGraphCompatible (cycleGraph e) d (jointEdgeMeasure fun _ : Fin e ↦ ρ₀))
    (σ : Equiv.Perm (Fin e)) :
    (condDistZero (cycleGraph e) d (jointEdgeMeasure fun _ : Fin e ↦ ρ₀)).map
        (permActED σ) =
      condDistZero (cycleGraph e) d (jointEdgeMeasure fun _ : Fin e ↦ ρ₀) := by
  let μ := jointEdgeMeasure (fun _ : Fin e ↦ ρ₀)
  obtain ⟨hadm, r, hr, hsupp, hcond⟩ := isGraphCompatible_iff.mp hcompat
  have : IsFiniteMeasure μ := hadm.isFiniteMeasure
  have hid_fin : IsFiniteMeasure (idMeasure (cycleGraph e) d μ) :=
    isFiniteMeasure_idMeasure (cycleGraph e) d
  have hμ_perm : μ.map (permActED σ) = μ := by
    have hcomm : (permActED σ : ED (Fin e) d → ED (Fin e) d) ∘ (edEquivPi (Fin e) d).symm =
        (edEquivPi (Fin e) d).symm ∘ fun (f : Fin e → EuclideanSpace ℝ (Fin d)) i ↦ f (σ i) := by
      ext f ⟨k, i⟩
      simp [permActED_apply, edEquivPi_symm_apply]
    have hperm_meas : Measurable (fun (f : Fin e → EuclideanSpace ℝ (Fin d)) i ↦ f (σ i)) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (σ i)
    dsimp only [μ]
    rw [jointEdgeMeasure_def,
      Measure.map_map (permActED σ).continuous.measurable
        (edEquivPi (Fin e) d).symm.continuous.measurable,
      hcomm, ← Measure.map_map (edEquivPi (Fin e) d).symm.continuous.measurable hperm_meas,
      measure_pi_const_map_perm]
  have hdecomp : IsTjurDecomposition μ (projIDSub (cycleGraph e) d)
      (Metric.ball (0 : ID (cycleGraph e) d) r)
      (condDist (cycleGraph e) d μ) (idMeasure (cycleGraph e) d μ) :=
    isTjurDecomposition_condDist Metric.isOpen_ball hsupp hcond
  have hcomp : projIDSub (cycleGraph e) d ∘ (permActED σ : ED (Fin e) d → ED (Fin e) d) =
      projIDSub (cycleGraph e) d := funext (projIDSub_cycleGraph_permActED σ)
  have hdecomp_map := tjurDecomposition_map (permActED σ).continuous
    (projIDSub (cycleGraph e) d).continuous hcomp Metric.isOpen_ball hdecomp
  rw [hμ_perm, idMeasure_def] at hdecomp_map
  have hdecomp' := hdecomp
  rw [idMeasure_def] at hdecomp'
  have h0_mem : (0 : ID (cycleGraph e) d) ∈ Metric.ball (0 : ID (cycleGraph e) d) r :=
    Metric.mem_ball_self hr
  have h1 := hdecomp_map.isTjurCondProb (projIDSub (cycleGraph e) d).continuous
    Metric.isOpen_ball h0_mem
  have h2 := hdecomp'.isTjurCondProb (projIDSub (cycleGraph e) d).continuous
    Metric.isOpen_ball h0_mem
  have h0_supp : (0 : ID (cycleGraph e) d) ∈
      (Measure.map (projIDSub (cycleGraph e) d) μ).support := by
    rw [← idMeasure_def]
    exact hsupp h0_mem
  simpa only [← condDistZero_def] using h1.unique h2 h0_supp

private lemma integrable_edgeDisp_inner {E : Type*} [Fintype E] {d : ℕ}
    {ρ : Measure (ED E d)} (hρ : MemLp id 2 ρ) (i j : E) :
    Integrable (fun W : ED E d ↦ ⟪edgeDisp W i, edgeDisp W j⟫_ℝ) ρ := by
  have hcoord : ∀ a : Fin d × E, MemLp (fun W : ED E d ↦ W a) 2 ρ := fun a ↦ by
    simpa only [id_eq, EuclideanSpace.coe_proj] using
      hρ.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj a)
  have hsum : (fun W : ED E d ↦ ⟪edgeDisp W i, edgeDisp W j⟫_ℝ) =
      fun W ↦ ∑ k : Fin d, W (k, i) * W (k, j) := by
    ext W
    simp [PiLp.inner_apply, mul_comm]
  rw [hsum]
  exact integrable_finsetSum _ fun k _ ↦ (hcoord (k, i)).integrable_mul (hcoord (k, j))

private lemma edCovBlock_entry_eq_integral_inner {E : Type*} [Fintype E] [DecidableEq E]
    {d : ℕ} [NeZero d] {μG : Measure (ED E d)} [IsProbabilityMeasure μG]
    (hμG_orth : IsOrthInvariantED E d μG) (hmem : MemLp id 2 μG) (i j : E) :
    (d : ℝ) * edCovBlock μG i j = ∫ W : ED E d, ⟪edgeDisp W i, edgeDisp W j⟫_ℝ ∂μG := by
  let _instENorm : ContinuousENorm (Matrix E E ℝ) :=
    @ESeminormedAddMonoid.toContinuousENorm (Matrix E E ℝ)
      Matrix.frobeniusSeminormedAddCommGroup.toUniformSpace.toTopologicalSpace
      (@SeminormedAddGroup.toESeminormedAddMonoid (Matrix E E ℝ)
        Matrix.frobeniusSeminormedAddCommGroup.toSeminormedAddGroup)
  have hint : ∀ u v : E, Integrable (fun W : ED E d ↦
      ((vecEquivMatrix (Fin d) E W)ᵀ * vecEquivMatrix (Fin d) E W) u v) μG := fun u v ↦ by
    have hfun : (fun W : ED E d ↦
        ((vecEquivMatrix (Fin d) E W)ᵀ * vecEquivMatrix (Fin d) E W) u v) =
        fun W ↦ ⟪edgeDisp W u, edgeDisp W v⟫_ℝ := by
      ext W
      simp [Matrix.mul_apply, Matrix.transpose_apply, PiLp.inner_apply, mul_comm]
    rw [hfun]
    exact integrable_edgeDisp_inner hmem u v
  have hmat := congrFun (congrFun
    (integral_transpose_mul_vecEquivMatrix_of_isOrthInvariantED hμG_orth hmem) i) j
  have hentry : (∫ W : ED E d,
      (vecEquivMatrix (Fin d) E W)ᵀ * vecEquivMatrix (Fin d) E W ∂μG) i j =
      ∫ W : ED E d, ⟪edgeDisp W i, edgeDisp W j⟫_ℝ ∂μG := by
    have hdecomp : (fun W : ED E d ↦ (vecEquivMatrix (Fin d) E W)ᵀ * vecEquivMatrix (Fin d) E W) =
        fun W ↦ ∑ a : E, ∑ b : E,
          ((vecEquivMatrix (Fin d) E W)ᵀ * vecEquivMatrix (Fin d) E W) a b •
            Matrix.single a b (1 : ℝ) := by
      ext W a b
      simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
    have hsum_int : ∀ a b : E, Integrable (fun W : ED E d ↦
        ((vecEquivMatrix (Fin d) E W)ᵀ * vecEquivMatrix (Fin d) E W) a b •
          Matrix.single a b (1 : ℝ)) μG := fun a b ↦ (hint a b).smul_const _
    have hsum : ∫ W : ED E d,
        (vecEquivMatrix (Fin d) E W)ᵀ * vecEquivMatrix (Fin d) E W ∂μG =
        ∑ a : E, ∑ b : E,
          (∫ W : ED E d,
            ((vecEquivMatrix (Fin d) E W)ᵀ * vecEquivMatrix (Fin d) E W) a b ∂μG) •
            Matrix.single a b (1 : ℝ) := by
      conv_lhs => rw [hdecomp]
      rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hsum_int a b]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [integral_finsetSum _ fun b _ ↦ hsum_int a b]
      exact Finset.sum_congr rfl fun b _ ↦ integral_smul_const _ _
    rw [hsum]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
    rw [Finset.sum_eq_single i (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by simp [ha])
          (fun hi ↦ absurd (Finset.mem_univ i) hi),
        Finset.sum_eq_single j (fun b _ hb ↦ by simp [hb])
          (fun hj ↦ absurd (Finset.mem_univ j) hj)]
    simp only [and_self, ↓reduceIte, mul_one]
    refine integral_congr_ae (.of_forall fun W ↦ ?_)
    simp [Matrix.mul_apply, Matrix.transpose_apply, PiLp.inner_apply, mul_comm]
  rw [← hentry, hmat, Matrix.smul_apply, smul_eq_mul]

/-- Edge covariance block structure for `cycleGraph e`:
under `IsGraphCompatible (cycleGraph e) d μ` for `μ := jointEdgeMeasure (fun _ ↦ ρ₀)` and
`MemLp id 2 (condDistZero (cycleGraph e) d μ)`, all conditioned expected squared edge lengths
`∫ W, ‖edgeDisp W i‖ ^ 2 ∂μG` are equal, and for `2 ≤ e`,
`(d : ℝ) • edCovBlock μG = (lam * e / (e - 1)) • 1 - (lam / (e - 1)) • onesMatrix (Fin e) (Fin e)`.
-/
theorem edCovBlock_cycleGraph_eq {e d : ℕ} [NeZero e] [NeZero d]
    {ρ₀ : Measure (EuclideanSpace ℝ (Fin d))} [SigmaFinite ρ₀]
    (hcompat : IsGraphCompatible (cycleGraph e) d (jointEdgeMeasure fun _ : Fin e ↦ ρ₀))
    (hmem : MemLp id 2
      (condDistZero (cycleGraph e) d (jointEdgeMeasure fun _ : Fin e ↦ ρ₀))) :
    let μ := jointEdgeMeasure (fun _ : Fin e ↦ ρ₀)
    let μG := condDistZero (cycleGraph e) d μ
    let lam := ∫ W, ‖edgeDisp W 0‖ ^ 2 ∂μG
    (∀ i j : Fin e, ∫ W, ‖edgeDisp W i‖ ^ 2 ∂μG = ∫ W, ‖edgeDisp W j‖ ^ 2 ∂μG) ∧
      (2 ≤ e →
        (d : ℝ) • edCovBlock μG =
          (lam * (e : ℝ) / ((e : ℝ) - 1)) • (1 : Matrix (Fin e) (Fin e) ℝ) -
            (lam / ((e : ℝ) - 1)) • onesMatrix (Fin e) (Fin e)) := by
  intro μ μG lam
  obtain ⟨-, r, hr, hsupp, hcond⟩ := isGraphCompatible_iff.mp hcompat
  have h0_mem : (0 : ID (cycleGraph e) d) ∈ (idMeasure (cycleGraph e) d μ).support :=
    hsupp (Metric.mem_ball_self hr)
  have hcond0 := hcond 0 (Metric.mem_ball_self hr)
  have hprob : IsProbabilityMeasure μG := by
    change IsProbabilityMeasure (condDistZero (cycleGraph e) d μ)
    rw [condDistZero_def]
    exact isProbabilityMeasure_condDist hcond0
  have horth : IsOrthInvariantED (Fin e) d μG := (disintegration_orthInvariant hcompat).2.1
  have hsupp_range : μG (LinearMap.range (bdyStar (cycleGraph e) d) : Set (ED (Fin e) d))ᶜ = 0 :=
    (disintegration_orthInvariant hcompat).1
  have hperm : ∀ σ : Equiv.Perm (Fin e), μG.map (permActED σ) = μG :=
    condDistZero_cycleGraph_permInvariant hcompat
  have hinner_perm : ∀ (σ : Equiv.Perm (Fin e)) (i j : Fin e),
      ∫ W, ⟪edgeDisp W (σ i), edgeDisp W (σ j)⟫_ℝ ∂μG =
        ∫ W, ⟪edgeDisp W i, edgeDisp W j⟫_ℝ ∂μG := fun σ i j ↦ by
    have hcongr : (fun W : ED (Fin e) d ↦ ⟪edgeDisp W (σ i), edgeDisp W (σ j)⟫_ℝ) =
        fun W ↦ ⟪edgeDisp (permActED σ W) i, edgeDisp (permActED σ W) j⟫_ℝ := by
      ext W; simp
    conv_lhs => rw [hcongr]
    have hcont2 : Continuous (fun W : ED (Fin e) d ↦ ⟪edgeDisp W i, edgeDisp W j⟫_ℝ) := by
      have heq : (fun W : ED (Fin e) d ↦ ⟪edgeDisp W i, edgeDisp W j⟫_ℝ) =
          fun W ↦ ∑ k : Fin d, W (k, i) * W (k, j) := by
        ext W; simp [PiLp.inner_apply, edgeDisp_apply, mul_comm]
      rw [heq]
      fun_prop
    rw [← integral_map (permActED σ).continuous.aemeasurable hcont2.aestronglyMeasurable, hperm σ]
  have hdiag : ∀ i j : Fin e,
      ∫ W, ‖edgeDisp W i‖ ^ 2 ∂μG = ∫ W, ‖edgeDisp W j‖ ^ 2 ∂μG := fun i j ↦ by
    simp_rw [← real_inner_self_eq_norm_sq]
    simpa [Equiv.swap_apply_left] using hinner_perm (Equiv.swap i j) j j
  refine ⟨hdiag, fun he2 ↦ ?_⟩
  have h01 : (0 : Fin e) ≠ 1 := by
    intro h
    have hv := congrArg Fin.val h
    simp [Nat.mod_eq_of_lt he2] at hv
  let c : ℝ := ∫ W, ⟪edgeDisp W 0, edgeDisp W 1⟫_ℝ ∂μG
  have hoff : ∀ {i j : Fin e}, i ≠ j → ∫ W, ⟪edgeDisp W i, edgeDisp W j⟫_ℝ ∂μG = c := by
    intro i j hij
    let τ₁ : Equiv.Perm (Fin e) := Equiv.swap 0 i
    let k : Fin e := τ₁.symm j
    have hk0 : k ≠ 0 := by
      intro hk
      apply hij
      have := congrArg τ₁ hk
      simpa [k, τ₁] using this.symm
    let τ₂ : Equiv.Perm (Fin e) := Equiv.swap 1 k
    let σ : Equiv.Perm (Fin e) := τ₁ * τ₂
    have hσ0 : σ 0 = i := by
      simp [σ, Equiv.Perm.mul_apply, τ₂, Equiv.swap_apply_of_ne_of_ne h01 hk0.symm, τ₁]
    have hσ1 : σ 1 = j := by
      simp [σ, Equiv.Perm.mul_apply, τ₂, k, τ₁]
    rw [← hσ0, ← hσ1]
    exact hinner_perm σ 0 1
  have hrow0 : ∑ j : Fin e, ∫ W, ⟪edgeDisp W 0, edgeDisp W j⟫_ℝ ∂μG = 0 := by
    rw [← integral_finsetSum _ fun j _ ↦ integrable_edgeDisp_inner hmem 0 j]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_iff.mpr hsupp_range] with W hW
    rw [SetLike.mem_coe, mem_range_bdyStar_iff_failureToClose_eq_zero] at hW
    have hones : onesVec (Fin e) ∈ loopSpace (cycleGraph e) := by
      rw [loopSpace_def, ker_bdy_cycleGraph_eq_span_onesVec]
      exact Submodule.subset_span (Set.mem_singleton _)
    have hsum0 : ∑ j : Fin e, edgeDisp W j = 0 := by
      ext k
      have hk := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v k) (hW (onesVec (Fin e)) hones)
      simp only [failureToClose_apply, onesVec_apply, mul_one, PiLp.zero_apply] at hk
      have hcoord : (∑ j : Fin e, edgeDisp W j) k = ∑ j : Fin e, W (k, j) := by
        simp [edgeDisp_apply]
      rw [hcoord, hk, PiLp.zero_apply]
    simp_rw [← inner_sum, hsum0, inner_zero_right]
    rfl
  have hsum_val : lam + ((e : ℝ) - 1) * c = 0 := by
    have hsplit : ∑ j : Fin e, ∫ W, ⟪edgeDisp W 0, edgeDisp W j⟫_ℝ ∂μG =
        (∫ W, ⟪edgeDisp W 0, edgeDisp W 0⟫_ℝ ∂μG) +
          ∑ j ∈ Finset.univ.erase (0 : Fin e), ∫ W, ⟪edgeDisp W 0, edgeDisp W j⟫_ℝ ∂μG :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin e))).symm
    have hdiag0 : ∫ W, ⟪edgeDisp W 0, edgeDisp W 0⟫_ℝ ∂μG = lam := by
      simp_rw [real_inner_self_eq_norm_sq]
      rfl
    have hrest : ∑ j ∈ Finset.univ.erase (0 : Fin e), ∫ W, ⟪edgeDisp W 0, edgeDisp W j⟫_ℝ ∂μG =
        ((e : ℝ) - 1) * c := by
      have hcon : ∑ j ∈ Finset.univ.erase (0 : Fin e),
          ∫ W, ⟪edgeDisp W 0, edgeDisp W j⟫_ℝ ∂μG =
          ∑ _ ∈ Finset.univ.erase (0 : Fin e), c :=
        Finset.sum_congr rfl fun j hj ↦ hoff (Finset.ne_of_mem_erase hj).symm
      rw [hcon, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (NeZero.pos e), Nat.cast_one]
    rw [hsplit, hdiag0, hrest] at hrow0
    exact hrow0
  have he1_ne : (e : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (e : ℝ) := Nat.cast_le.mpr he2
    linarith
  have hc_eq : c = -(lam / ((e : ℝ) - 1)) := by
    rw [← neg_div, eq_div_iff he1_ne]
    linarith
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul, edCovBlock_entry_eq_integral_inner horth hmem i j,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
    Matrix.one_apply, onesMatrix_apply, mul_one]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, mul_one, real_inner_self_eq_norm_sq]
    rw [hdiag i 0]
    dsimp [lam]
    field_simp [he1_ne]
  · simp only [hij, ↓reduceIte, mul_zero, zero_sub]
    rw [hoff hij, hc_eq]

/-- **Cycle-graph expected radius of gyration**:
for any `e ≥ 1`, `d ≥ 1`, and `cycleGraph e`-compatible joint edge measure
`μ := jointEdgeMeasure (fun _ ↦ ρ₀)` with `MemLp id 2 (condDistZero (cycleGraph e) d μ)`,
letting `lam := ∫ W, ‖edgeDisp W 0‖ ^ 2 ∂(condDistZero (cycleGraph e) d μ)` and
`νG := (condDistZero (cycleGraph e) d μ).map (bdyStar (cycleGraph e) d).moorePenroseInverse`,
we have `gyradius νG = lam * ((e : ℝ) + 1) / 12`. -/
theorem cycle_graph_gyradius {e d : ℕ} [NeZero e] [NeZero d]
    {ρ₀ : Measure (EuclideanSpace ℝ (Fin d))} [SigmaFinite ρ₀]
    (hcompat : IsGraphCompatible (cycleGraph e) d (jointEdgeMeasure fun _ : Fin e ↦ ρ₀))
    (hmem : MemLp id 2
      (condDistZero (cycleGraph e) d (jointEdgeMeasure fun _ : Fin e ↦ ρ₀))) :
    let μ := jointEdgeMeasure (fun _ : Fin e ↦ ρ₀)
    let μG := condDistZero (cycleGraph e) d μ
    let lam := ∫ W, ‖edgeDisp W 0‖ ^ 2 ∂μG
    let νG := μG.map (bdyStar (cycleGraph e) d).moorePenroseInverse
    gyradius νG = lam * ((e : ℝ) + 1) / 12 := by
  intro μ μG lam νG
  obtain ⟨-, r, hr, hsupp, hcond⟩ := isGraphCompatible_iff.mp hcompat
  have hcond0 := hcond 0 (Metric.mem_ball_self hr)
  have hprob : IsProbabilityMeasure μG := by
    change IsProbabilityMeasure (condDistZero (cycleGraph e) d μ)
    rw [condDistZero_def]
    exact isProbabilityMeasure_condDist hcond0
  have horth : IsOrthInvariantED (Fin e) d μG := (disintegration_orthInvariant hcompat).2.1
  have hsupp_range : μG (LinearMap.range (bdyStar (cycleGraph e) d) : Set (ED (Fin e) d))ᶜ = 0 :=
    (disintegration_orthInvariant hcompat).1
  by_cases he : e = 1
  · subst he
    have hzero_bdy : bdyStar (cycleGraph 1) d = 0 := by
      ext X ⟨k, i⟩
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      simp [bdyStar_apply]
    have hzero_mp : (bdyStar (cycleGraph 1) d).moorePenroseInverse = 0 := by
      rw [hzero_bdy, LinearMap.moorePenroseInverse_zero]
    have hrange_bot : LinearMap.range (bdyStar (cycleGraph 1) d) = ⊥ := by
      rw [hzero_bdy, LinearMap.range_zero]
    have hlam0 : lam = 0 := by
      dsimp [lam]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_iff.mpr hsupp_range] with W hW
      rw [SetLike.mem_coe, hrange_bot, Submodule.mem_bot] at hW
      have hdisp0 : edgeDisp W 0 = 0 := by
        ext k
        simp [hW, edgeDisp_apply]
      simp [hdisp0]
    have hgyr0 : gyradius νG = 0 := by
      dsimp only [νG]
      have hmap0 : μG.map (0 : ED (Fin 1) d →ₗ[ℝ] VP (Fin 1) d) = Measure.dirac 0 := by
        rw [show (⇑(0 : ED (Fin 1) d →ₗ[ℝ] VP (Fin 1) d) : ED (Fin 1) d → VP (Fin 1) d) =
            fun _ ↦ 0 from rfl, Measure.map_const, measure_univ, one_smul]
      rw [gyradius_def, hzero_mp, hmap0, integral_dirac]
      simp
    rw [hgyr0, hlam0]
    ring
  · have he2 : 2 ≤ e := by
      have := NeZero.pos e
      omega
    have he_ne : (e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne e)
    have he1_ne : (e : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (e : ℝ) := Nat.cast_le.mpr he2
      linarith
    have hblock := (edCovBlock_cycleGraph_eq hcompat hmem).2 he2
    have hgyr := gyradius_eq_trace_edCovBlock (cycleGraph e) horth hmem
    change gyradius νG =
      ((d : ℝ) / (Fintype.card (Fin e) : ℝ)) *
        (Matrix.toEuclideanLin.symm (bdy (cycleGraph e)).adjoint.moorePenroseInverse *
          edCovBlock μG *
          Matrix.toEuclideanLin.symm (bdy (cycleGraph e)).moorePenroseInverse).trace at hgyr
    rw [Fintype.card_fin] at hgyr
    let Btp : Matrix (Fin e) (Fin e) ℝ :=
      Matrix.toEuclideanLin.symm (bdy (cycleGraph e)).adjoint.moorePenroseInverse
    let Bp : Matrix (Fin e) (Fin e) ℝ :=
      Matrix.toEuclideanLin.symm (bdy (cycleGraph e)).moorePenroseInverse
    have hones_ker : (bdy (cycleGraph e)).adjoint.moorePenroseInverse (onesVec (Fin e)) = 0 := by
      apply LinearMap.mem_ker.mp
      rw [ker_moorePenroseInverse, LinearMap.adjoint_adjoint, ker_bdy_cycleGraph_eq_span_onesVec]
      exact Submodule.subset_span (Set.mem_singleton _)
    have hBtp_ones : Btp * onesMatrix (Fin e) (Fin e) = 0 := by
      apply Matrix.toEuclideanLin.injective
      ext1 x
      rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply, Matrix.toEuclideanLin.apply_symm_apply,
        toEuclideanLin_onesMatrix_apply, map_smul, hones_ker, smul_zero, map_zero,
        LinearMap.zero_apply]
    have hBtp_Bp : Btp * Bp =
        Matrix.toEuclideanLin.symm (laplacian (cycleGraph e)).moorePenroseInverse := by
      rw [← toEuclideanLin_symm_comp, ← moorePenroseInverse_laplacian_eq]
    have htrace : (Btp * ((d : ℝ) • edCovBlock μG) * Bp).trace =
        (lam * (e : ℝ) / ((e : ℝ) - 1)) * (((e : ℝ) ^ 2 - 1) / 12) := by
      rw [hblock, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hBtp_ones, Matrix.zero_mul,
        smul_zero, sub_zero, hBtp_Bp, Matrix.trace_smul, smul_eq_mul,
        trace_moorePenroseInverse_laplacian_cycleGraph]
    have hgyr' : gyradius νG = (1 / (e : ℝ)) * (Btp * ((d : ℝ) • edCovBlock μG) * Bp).trace := by
      rw [hgyr, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      ring
    rw [hgyr', htrace]
    field_simp [he_ne, he1_ne]
    ring

end CycleGraphGyradius

/-! ### Freely Jointed Ring and Gaussian Ring -/

section ConcreteRings

/-- **Freely jointed ring expected radius of gyration**:
for `3 ≤ e`, `μ := freelyJointedRingMeasure e` is admissible and `cycleGraph e`-compatible,
`condDistZero (cycleGraph e) 3 μ` is square-integrable with `∫ W, ‖edgeDisp W i‖ ^ 2 ∂μG = 1`
for every edge `i`, and `gyradius νG = (e + 1) / 12`. -/
theorem freely_jointed_ring_gyradius {e : ℕ} [NeZero e] (he : 3 ≤ e) :
    let μ : Measure (ED (Fin e) 3) := freelyJointedRingMeasure e
    let μG : Measure (ED (Fin e) 3) := condDistZero (cycleGraph e) 3 μ
    let νG : Measure (VP (Fin e) 3) := μG.map (bdyStar (cycleGraph e) 3).moorePenroseInverse
    IsAdmissibleMeasure (Fin e) 3 μ ∧
      IsGraphCompatible (cycleGraph e) 3 μ ∧
      MemLp id 2 μG ∧
      (∀ i : Fin e, ∫ W, ‖edgeDisp W i‖ ^ 2 ∂μG = 1) ∧
      gyradius νG = ((e : ℝ) + 1) / 12 := by
  intro μ μG νG
  obtain ⟨hadm, hcompat, -, -, -, -, hzero⟩ := freely_jointed_ring_compatible he
  let ρ₀ : Measure (EuclideanSpace ℝ (Fin 3)) :=
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).map Subtype.val
  have hρ₀_prob : IsProbabilityMeasure ρ₀ :=
    (Measure.isProbabilityMeasure_map_iff continuous_subtype_val.aemeasurable).mpr inferInstance
  have hμ_joint : μ = jointEdgeMeasure (fun _ : Fin e ↦ ρ₀) := by
    have hcont : Continuous (Subtype.val :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)) :=
      continuous_subtype_val
    have hpi : (Measure.pi fun _ : Fin e ↦ ρ₀) =
        (freelyJointedArmMeasure e).map
          (fun (x : Fin e → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) i ↦
            (x i : EuclideanSpace ℝ (Fin 3))) := by
      rw [freelyJointedArmMeasure_def, Measure.pi_map_pi fun _ ↦ hcont.measurable.aemeasurable]
    have hcomp_arm : (edEquivPi (Fin e) 3).symm ∘
        (fun (x : Fin e → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) i ↦
          (x i : EuclideanSpace ℝ (Fin 3))) = armToED e :=
      funext fun x ↦ (armToED_def e x).symm
    have hmeas_coe : Measurable
        (fun (x : Fin e → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) i ↦
          (x i : EuclideanSpace ℝ (Fin 3))) :=
      (continuous_pi fun i ↦ continuous_subtype_val.comp (continuous_apply i)).measurable
    change freelyJointedRingMeasure e = jointEdgeMeasure fun _ : Fin e ↦ ρ₀
    rw [jointEdgeMeasure_def, hpi,
      Measure.map_map (edEquivPi (Fin e) 3).symm.continuous.measurable hmeas_coe,
      hcomp_arm, ← freelyJointedRingMeasure_def]
  have hprob_rw : IsProbabilityMeasure (rayleighWalkCondMeasure e 0) :=
    isProbabilityMeasure_rayleighWalkCondMeasure e 0
  have hcont_arm : Continuous (armToED e) := by
    have heq : armToED e = fun x ↦ (edEquivPi (Fin e) 3).symm
        (fun i ↦ (x i : EuclideanSpace ℝ (Fin 3))) :=
      funext (armToED_def e)
    rw [heq]
    exact (edEquivPi (Fin e) 3).symm.continuous.comp
      (continuous_pi fun i ↦ continuous_subtype_val.comp (continuous_apply i))
  have hnorm_arm : ∀ x : Fin e → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ‖armToED e x‖ = Real.sqrt (e : ℝ) := fun x ↦ by
    have hsq : ‖armToED e x‖ ^ 2 = (e : ℝ) := by
      rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, Finset.sum_comm]
      have hterm : ∀ i : Fin e,
          (∑ k : Fin 3, ‖armToED e x (k, i)‖ ^ 2) = 1 := fun i ↦ by
        have h1 : ‖edgeDisp (armToED e x) i‖ ^ 2 = 1 := by
          rw [edgeDisp_armToED, mem_sphere_zero_iff_norm.mp (x i).2, one_pow]
        rw [← h1, PiLp.norm_sq_eq_of_L2]
        simp_rw [edgeDisp_apply]
      simp_rw [hterm]
      simp
    exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
      (by rw [hsq, Real.sq_sqrt (Nat.cast_nonneg e)])
  have hmem : MemLp id 2 μG := by
    change MemLp id 2 (condDistZero (cycleGraph e) 3 (freelyJointedRingMeasure e))
    rw [hzero]
    rw [memLp_map_measure_iff aestronglyMeasurable_id hcont_arm.aemeasurable]
    refine MemLp.of_bound hcont_arm.aestronglyMeasurable (Real.sqrt (e : ℝ)) ?_
    exact Filter.Eventually.of_forall fun x ↦ by
      simp [hnorm_arm x]
  have hnorm_edge : ∀ i : Fin e, ∫ W, ‖edgeDisp W i‖ ^ 2 ∂μG = 1 := fun i ↦ by
    have hcont_disp : Continuous fun W : ED (Fin e) 3 ↦ ‖edgeDisp W i‖ ^ 2 := by
      have heq : (fun W : ED (Fin e) 3 ↦ ‖edgeDisp W i‖ ^ 2) =
          fun W ↦ ∑ k : Fin 3, (W (k, i)) ^ 2 := by
        ext W
        rw [PiLp.norm_sq_eq_of_L2]
        simp [edgeDisp_apply]
      rw [heq]
      fun_prop
    change ∫ W, ‖edgeDisp W i‖ ^ 2 ∂
      (condDistZero (cycleGraph e) 3 (freelyJointedRingMeasure e)) = 1
    rw [hzero, integral_map hcont_arm.aemeasurable hcont_disp.aestronglyMeasurable]
    have hconst : (fun x : Fin e → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        ‖edgeDisp (armToED e x) i‖ ^ 2) = fun _ ↦ (1 : ℝ) := by
      ext x
      rw [edgeDisp_armToED, mem_sphere_zero_iff_norm.mp (x i).2, one_pow]
    rw [hconst, integral_const, probReal_univ, smul_eq_mul, mul_one]
  have hgyr : gyradius νG = ((e : ℝ) + 1) / 12 := by
    have hcompat' : IsGraphCompatible (cycleGraph e) 3 (jointEdgeMeasure fun _ : Fin e ↦ ρ₀) := by
      rwa [← hμ_joint]
    have hmem' : MemLp id 2
        (condDistZero (cycleGraph e) 3 (jointEdgeMeasure fun _ : Fin e ↦ ρ₀)) := by
      rwa [← hμ_joint]
    have hcg := cycle_graph_gyradius hcompat' hmem'
    dsimp only at hcg
    simp_rw [← hμ_joint] at hcg
    change gyradius νG = (∫ W, ‖edgeDisp W 0‖ ^ 2 ∂μG) * ((e : ℝ) + 1) / 12 at hcg
    rw [hnorm_edge 0, one_mul] at hcg
    exact hcg
  exact ⟨hadm, hcompat, hmem, hnorm_edge, hgyr⟩

/-- **Gaussian ring expected radius of gyration** (`\label{cor:Gaussian ring}`, repaired):
for every `e ≥ 1` and ambient dimension `d : ℕ`, with `μ := stdGaussian (ED (Fin e) d)`,
`μG := condDistZero (cycleGraph e) d μ`, and
`νG := μG.map (bdyStar (cycleGraph e) d).moorePenroseInverse`, we have
`gyradius νG = (d : ℝ) * ((e : ℝ) ^ 2 - 1) / (12 * (e : ℝ))` and
`∫ W, ‖edgeDisp W i‖ ^ 2 ∂μG = (d : ℝ) * ((e : ℝ) - 1) / (e : ℝ)` for every edge `i : Fin e`. -/
theorem gaussian_ring_gyradius (e : ℕ) [NeZero e] (d : ℕ) :
    let μ : Measure (ED (Fin e) d) := stdGaussian (ED (Fin e) d)
    let μG : Measure (ED (Fin e) d) := condDistZero (cycleGraph e) d μ
    let νG : Measure (VP (Fin e) d) := μG.map (bdyStar (cycleGraph e) d).moorePenroseInverse
    gyradius νG = (d : ℝ) * ((e : ℝ) ^ 2 - 1) / (12 * (e : ℝ)) ∧
      ∀ i : Fin e, ∫ W, ‖edgeDisp W i‖ ^ 2 ∂μG = (d : ℝ) * ((e : ℝ) - 1) / (e : ℝ) := by
  intro μ μG νG
  have hconn := isConnected_cycleGraph e
  have he_ne : (e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne e)
  have hgyr : gyradius νG = (d : ℝ) * ((e : ℝ) ^ 2 - 1) / (12 * (e : ℝ)) := by
    have hp := (gyradius_phantom_network hconn d).2.2
    rw [hp, Fintype.card_fin, trace_moorePenroseInverse_laplacian_cycleGraph]
    ring
  refine ⟨hgyr, fun i ↦ ?_⟩
  rcases eq_or_ne d 0 with rfl | hd
  · have hzero : ∀ W : ED (Fin e) 0, ‖edgeDisp W i‖ ^ 2 = 0 := fun W ↦ by
      rw [Subsingleton.elim (edgeDisp W i) 0, norm_zero, zero_pow two_ne_zero]
    simp [hzero]
  · have : NeZero d := ⟨hd⟩
    have hcompat := (compatibility_stdGaussian_phantom hconn d).2
    have hdist := (condDistZero_stdGaussian_eq hconn d).2
    have hprob : IsProbabilityMeasure μG := by
      change IsProbabilityMeasure
        (condDistZero (cycleGraph e) d (stdGaussian (ED (Fin e) d)))
      rw [hdist]
      infer_instance
    have horth : IsOrthInvariantED (Fin e) d μG := (disintegration_orthInvariant hcompat).2.1
    obtain ⟨-, hmem, hed_block⟩ := covMatrix_condDistZero_stdGaussian hconn d
    obtain ⟨-, hed_mp⟩ := hed_block
    have hentry := edCovBlock_entry_eq_integral_inner horth hmem i i
    simp only [real_inner_self_eq_norm_sq] at hentry
    rw [← hentry, hed_mp]
    have hproj : (bdy (cycleGraph e)).moorePenroseInverse ∘ₗ bdy (cycleGraph e) =
        LinearMap.id -
          (Submodule.span ℝ {onesVec (Fin e)}).starProjection.toLinearMap := by
      rw [moorePenroseInverse_comp_eq_starProjection]
      have hsub : LinearMap.range (bdy (cycleGraph e)).adjoint =
          (Submodule.span ℝ {onesVec (Fin e)})ᗮ := by
        rw [← orthogonal_ker_eq_range_adjoint, ker_bdy_cycleGraph_eq_span_onesVec]
      ext1 x
      simp only [LinearMap.sub_apply, LinearMap.id_apply, ContinuousLinearMap.coe_coe,
        ← Submodule.starProjection_orthogonal_val]
      refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_
      · rw [hsub]
        exact Submodule.starProjection_apply_mem _ x
      · intro w hw
        rw [hsub] at hw
        exact Submodule.starProjection_inner_eq_zero x w hw
    have hsingle_eval : Matrix.toEuclideanLin.symm
        ((bdy (cycleGraph e)).moorePenroseInverse ∘ₗ bdy (cycleGraph e)) i i =
        ((e : ℝ) - 1) / (e : ℝ) := by
      have hdiag_eval (L : EC (Fin e) →ₗ[ℝ] EC (Fin e)) :
          Matrix.toEuclideanLin.symm L i i =
            ⟪EuclideanSpace.single i 1, L (EuclideanSpace.single i 1)⟫_ℝ := by
        let M := Matrix.toEuclideanLin.symm L
        have hM : L = M.toEuclideanLin := (Matrix.toEuclideanLin.apply_symm_apply L).symm
        change M i i = _
        rw [hM]
        simp [Matrix.toEuclideanLin, EuclideanSpace.single, PiLp.inner_apply]
      rw [hdiag_eval, hproj, LinearMap.sub_apply, LinearMap.id_apply,
        ContinuousLinearMap.coe_coe,
        Submodule.starProjection_singleton ℝ (EuclideanSpace.single i 1), inner_sub_right,
        inner_smul_right, real_inner_self_eq_norm_sq,
        PiLp.norm_single 2 (fun _ : Fin e ↦ ℝ) i (1 : ℝ),
        EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right]
      simp [onesVec_apply, norm_sq_onesVec]
      field_simp [he_ne]
    rw [hsingle_eval]
    ring

/-- Corrected `d = 3` Gaussian ring expected radius of gyration:
`gyradius νG = ((e : ℝ) ^ 2 - 1) / (4 * (e : ℝ))`. -/
theorem gaussian_ring_gyradius_three (e : ℕ) [NeZero e] :
    let μ : Measure (ED (Fin e) 3) := stdGaussian (ED (Fin e) 3)
    let μG : Measure (ED (Fin e) 3) := condDistZero (cycleGraph e) 3 μ
    let νG : Measure (VP (Fin e) 3) := μG.map (bdyStar (cycleGraph e) 3).moorePenroseInverse
    gyradius νG = ((e : ℝ) ^ 2 - 1) / (4 * (e : ℝ)) := by
  have h := (gaussian_ring_gyradius e 3).1
  dsimp only at h ⊢
  rw [h]
  norm_num
  ring

end ConcreteRings

end Papers.arxiv_2205_09049
