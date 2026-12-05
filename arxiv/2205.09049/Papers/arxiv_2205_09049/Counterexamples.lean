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

public import Papers.arxiv_2205_09049.ProbabilityModels

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.Analysis.SpecialFunctions.Exp.StretchedDecay
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Counterexamples to Uncorrected Claims and Non-Compatible Admissible Sphere Measures

Formalizes five genuine-carrier counterexamples and boundary constructions for Cantarella, Deguchi,
Shonkwiler, and Uehara, *Random graph embeddings with general edge potentials*
(`arXiv:2205.09049v1`), under standard Lean axioms:

1. **Erratum in `\label{cor:Gaussian ring}` (`counterexample_gaussian_ring_erratum`)**:
   For `G := cycleGraph 3` in dimension `d = 3` and `μ := stdGaussian (ED (Fin 3) 3)`,
   `condDistZero G 3 μ` is `(stdGaussian (LinearMap.range (bdyStar G 3))).map Subtype.val`, whose
   pushforward vertex distribution `νG` has `gyradius νG = 2 / 3`, contradicting the paper's
   missing-`d` formula `(e^2 - 1) / (12 * e) = 2 / 9` at `e = 3`.
2. **Erratum in the unlabelled Boltzmann potential corollary (`general-potentials.tex:796–798`,
   `counterexample_boltzmann_cauchy`)**:
   On `G := cycleGraph 1` in dimension `d = 3`, the squared Cauchy density
   `cauchyDensity x = (π^2 * (1 + ‖x‖^2)^2)⁻¹ = exp (-cauchyEnergy ‖x‖)` is smooth, strictly
   positive, normalized on `ℝ^3`, and satisfies `cauchyEnergy =O[atTop] (fun r ↦ r ^ α)` for every
   `0 < α`, yet the induced `O(3)`-invariant probability measure lacks a finite first moment, so it
   is neither admissible nor `G`-compatible.
3. **Erratum in `\label{cor:phantom network theory works}` (`counterexample_degenerate_gaussian`,
   `counterexample_anisotropic_gaussian`)**:
   - Independent zero-covariance Gaussians `multivariateGaussian 0 0` yield `Measure.dirac 0`, which
     is admissible and singular to Lebesgue measure, yet fails `G`-compatibility on `cycleGraph 3`.
   - Independent anisotropic mean-zero Gaussians `multivariateGaussian 0 (diag ![1, 2, 1])` yield a
     probability measure that fails `O(3)`-invariance, admissibility, and compatibility.
4. **Non-compatible `(S²)ᵉ ∩ {‖W(ℓ₁)‖ = 1}` measure (`counterexample_sphere_intersection_cycle`)**:
   Complements `admissible_not_isGraphCompatible_cycleGraph` with the explicit sphere-intersection
   measure `sphereIntersectionCycleMeasure e` on `(S²)^e ∩ {W | ‖∑ i, edgeDisp W i‖ = 1}` for
   `3 ≤ e`, proving it is `O(3)`-invariant and admissible with `idMeasure` pushing forward to the
   uniform unit-sphere measure, yet not `cycleGraph e`-compatible.
5. **Erratum in `\label{lem:decompositions push forward}`
   (`counterexample_tjurDecomposition_borel_map`)**:
   On `X = ℝ`, `Y = ℝ`, `Z = ℝ × ℝ` with `μ = gaussianReal 0 1`, `t = id`, `fam = Measure.dirac`,
   `s = Prod.fst`, and the merely Borel measurable map `g x = (x, Set.indicator {0} 1 x)`
   satisfying `Prod.fst ∘ g = id`, the trivial Tjur decomposition of `μ` along `id` does not push
   forward under `g` to a Tjur decomposition of `μ.map g` along `Prod.fst`.

## Main declarations

- `Papers.arxiv_2205_09049.counterexample_gaussian_ring_erratum`
- `Papers.arxiv_2205_09049.cauchyEnergy`, `Papers.arxiv_2205_09049.cauchyDensity`,
  `Papers.arxiv_2205_09049.cauchyEnergy_isBigO`,
  `Papers.arxiv_2205_09049.counterexample_boltzmann_cauchy`
- `Papers.arxiv_2205_09049.counterexample_degenerate_gaussian`,
  `Papers.arxiv_2205_09049.counterexample_anisotropic_gaussian`
- `Papers.arxiv_2205_09049.sphereIntersectionCycleMeasure`,
  `Papers.arxiv_2205_09049.counterexample_sphere_intersection_cycle`
- `Papers.arxiv_2205_09049.counterexample_tjurDecomposition_borel_map`

## Source correspondence

Source file: `general-potentials.tex` (`arXiv:2205.09049v1`)

- `\label{cor:Gaussian ring}` (L1189–1198): `counterexample_gaussian_ring_erratum`.
- Corollary after `\label{cor:phantom network theory works}` (L796–798):
  `cauchyEnergy`, `cauchyDensity`, `cauchyEnergy_isBigO`, `counterexample_boltzmann_cauchy`.
- `\label{cor:phantom network theory works}` (L793–795):
  `counterexample_degenerate_gaussian`, `counterexample_anisotropic_gaussian`.
- Remark after `\label{cor:freely jointed ring admissible}` (L925):
  `sphereIntersectionCycleMeasure`, `counterexample_sphere_intersection_cycle`, alongside
  `admissible_not_isGraphCompatible_cycleGraph`.
- `\label{lem:decompositions push forward}` (L854–858):
  `counterexample_tjurDecomposition_borel_map`.
-/

public section

namespace Papers.arxiv_2205_09049

open Filter Function Matrix InnerProductSpace MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal Kronecker RealInnerProductSpace Topology

/-! ### Common Helpers -/

section Helpers

private lemma eq_dirac_of_singleton_eq_one {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsProbabilityMeasure μ] {a : α}
    (ha : μ {a} = 1) : μ = Measure.dirac a := by
  ext s hs
  have hcompl : μ ({a}ᶜ) = 0 := by
    rw [measure_compl (measurableSet_singleton a) (measure_ne_top μ {a}), measure_univ, ha,
      tsub_self]
  by_cases h : a ∈ s
  · rw [Measure.dirac_apply' _ hs, Set.indicator_of_mem h, Pi.one_apply]
    exact le_antisymm prob_le_one
      (by rw [← ha]; exact measure_mono (Set.singleton_subset_iff.mpr h))
  · rw [Measure.dirac_apply' _ hs, Set.indicator_of_notMem h]
    exact measure_mono_null (Set.subset_compl_singleton_iff.mpr h) hcompl

private lemma map_dirac_zero {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Zero α] [Zero β] {f : α → β} (hf : Measurable f) (hf0 : f 0 = 0) :
    (Measure.dirac (0 : α)).map f = Measure.dirac (0 : β) := by
  ext s hs
  rw [Measure.map_apply hf hs, Measure.dirac_apply' _ (hs.preimage hf), Measure.dirac_apply' _ hs]
  by_cases h0 : (0 : β) ∈ s <;> simp [h0, hf0]

private noncomputable def orthEuclideanLIE3 (Q : Matrix.orthogonalGroup (Fin 3) ℝ) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  let M : Matrix (Fin 3) (Fin 3) ℝ := (Q : Matrix (Fin 3) (Fin 3) ℝ)
  have hQ_QT : M * Mᵀ = 1 := by
    simpa [M, Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp Q.2
  have hQT_Q : Mᵀ * M = 1 := by
    simpa [M, Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp Q.2
  { toLinearEquiv :=
      LinearEquiv.ofLinearMap M.toEuclideanLin Mᵀ.toEuclideanLin
        (by rw [← Matrix.toLpLin_mul_same, hQ_QT, Matrix.toLpLin_one])
        (by rw [← Matrix.toLpLin_mul_same, hQT_Q, Matrix.toLpLin_one])
    norm_map' := fun x ↦ by
      change ‖M.toEuclideanLin x‖ = ‖x‖
      rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]; congr 1
      have hq := Matrix.inner_toEuclideanLin_toEuclideanLin M 1 x
      rw [Matrix.toLpLin_one, LinearMap.id_apply] at hq
      have hQT : Mᴴ * 1 * M = 1 := by
        rw [Matrix.mul_one, Matrix.conjTranspose_eq_transpose_of_trivial]
        exact hQT_Q
      rw [hq, hQT, Matrix.toLpLin_one, LinearMap.id_apply] }

end Helpers

/-! ### 1. Erratum in `\label{cor:Gaussian ring}` (`d = 3`, `e = 3`) -/

section GaussianRingErratum

private lemma finrank_ed_fin3 : Module.finrank ℝ (ED (Fin 3) 3) = 9 := by
  simp

private lemma stdGaussian_ed_fin3_eq_withDensity :
    let p : ED (Fin 3) 3 → ℝ := fun Z ↦ (2 * Real.pi) ^ (-(9 : ℝ) / 2) * Real.exp (-‖Z‖ ^ 2 / 2)
    stdGaussian (ED (Fin 3) 3) = volume.withDensity fun Z ↦ ENNReal.ofReal (p Z) := by
  intro p
  rw [TauCeti.Probability.stdGaussian_eq_withDensity_norm (ED (Fin 3) 3), finrank_ed_fin3]
  rfl

private lemma isLittleO_stdGaussian_density :
    let p : ED (Fin 3) 3 → ℝ := fun Z ↦ (2 * Real.pi) ^ (-(9 : ℝ) / 2) * Real.exp (-‖Z‖ ^ 2 / 2)
    ∀ n : ℤ, Asymptotics.IsLittleO (Filter.comap norm Filter.atTop) p (fun Z ↦ ‖Z‖ ^ n) := by
  intro p n
  have hc : (0 : ℝ) < (2 : ℝ)⁻¹ := by norm_num
  have h0 := TauCeti.isLittleO_exp_neg_mul_rpow_rpow_atTop hc zero_lt_two (n : ℝ)
  have h1 : Asymptotics.IsLittleO Filter.atTop
      (fun r : ℝ ↦ (2 * Real.pi) ^ (-(9 : ℝ) / 2) * Real.exp (-r ^ 2 / 2))
      (fun r : ℝ ↦ r ^ n) := by
    refine (h0.const_mul_left ((2 * Real.pi) ^ (-(9 : ℝ) / 2))).congr' ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
      rw [Real.rpow_two]; congr 2; ring
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
      exact Real.rpow_intCast r n
  exact h1.comp_tendsto tendsto_comap

private lemma withDensity_map_subtypeL {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (K : Submodule ℝ E)
    {g : E → ℝ} (hg_cont : Continuous g) :
    ((volume : Measure K).map K.subtypeL).withDensity (fun Z ↦ ENNReal.ofReal (g Z)) =
      ((volume : Measure K).withDensity fun a ↦ ENNReal.ofReal (g (K.subtypeL a))).map
        K.subtypeL := by
  have hι_meas : Measurable (K.subtypeL : K → E) := K.subtypeL.continuous.measurable
  ext s hs
  rw [withDensity_apply _ hs, Measure.map_apply hι_meas hs,
    withDensity_apply _ (hs.preimage hι_meas), ← lintegral_indicator hs,
    lintegral_map ((hg_cont.measurable.ennreal_ofReal).indicator hs) hι_meas,
    ← lintegral_indicator (hs.preimage hι_meas)]
  refine lintegral_congr fun a ↦ ?_
  by_cases ha : (a : E) ∈ s <;> simp [ha]

private lemma condDistZero_stdGaussian_cycle3 :
    let G := cycleGraph 3
    let K := LinearMap.range (bdyStar G 3)
    condDistZero G 3 (stdGaussian (ED (Fin 3) 3)) =
      (stdGaussian K).map K.subtypeL := by
  intro G K
  let p : ED (Fin 3) 3 → ℝ := fun Z ↦ (2 * Real.pi) ^ (-(9 : ℝ) / 2) * Real.exp (-‖Z‖ ^ 2 / 2)
  have hp_cont : Continuous p := by fun_prop
  have hp_nn : ∀ Z : ED (Fin 3) 3, 0 ≤ p Z := fun Z ↦ by dsimp only [p]; positivity
  have hp_pos : ∀ Z ∈ (Set.univ : Set (ED (Fin 3) 3)), 0 < p Z := fun Z _ ↦ by
    dsimp only [p]; positivity
  have hμ_dens : stdGaussian (ED (Fin 3) 3) = volume.withDensity fun Z ↦ ENNReal.ofReal (p Z) :=
    stdGaussian_ed_fin3_eq_withDensity
  have horth : IsOrthInvariantED (Fin 3) 3 (stdGaussian (ED (Fin 3) 3)) :=
    (compatibility_stdGaussian_phantom (isConnected_cycleGraph 3) 3).1.isOrthInvariantED
  have himg : projIDSub G 3 '' (Set.univ : Set (ED (Fin 3) 3)) = Set.univ := by
    ext W
    refine ⟨fun _ ↦ Set.mem_univ W, fun _ ↦ ⟨(W : ED (Fin 3) 3), Set.mem_univ _, ?_⟩⟩
    rw [projIDSub_def]
    exact (ID G 3).orthogonalProjectionOnto_mem_subspace_eq_self W
  have hdis := disintegration_with_density (isConnected_cycleGraph 3) hp_cont hp_nn hμ_dens horth
    isOpen_univ isOpen_univ himg (Set.mem_univ 0) hp_pos isLittleO_stdGaussian_density
  have hcond := (hdis.2.2.2.2 0 (Set.mem_univ 0)).2.1
  rw [← condDistZero_def] at hcond
  have hdimK : Module.finrank ℝ K = 6 := by
    simpa [K] using finrank_range_bdyStar (isConnected_cycleGraph 3) 3
  have hcard : 3 * (Fintype.card (Fin 3) - 1) = 6 := by norm_num
  have hHaus : μHE[3 * (Fintype.card (Fin 3) - 1)].restrict (projIDSub G 3 ⁻¹' {0}) =
      (volume : Measure K).map K.subtypeL := by
    have hisom : Isometry (Subtype.val : K → ED (Fin 3) 3) := isometry_subtype_coe
    have hsub : (K.subtypeL : K → ED (Fin 3) 3) = Subtype.val := rfl
    rw [preimage_projIDSub_singleton_zero G 3, hcard, ← hdimK,
      show (K : Set (ED (Fin 3) 3)) = Set.range (Subtype.val : K → ED (Fin 3) 3) from
        Subtype.range_coe.symm,
      ← hisom.map_euclideanHausdorffMeasure,
      InnerProductSpace.euclideanHausdorffMeasure_eq_volume, ← hsub]
  let c : ℝ := (fiberHausdorffDensity G 3 p 0)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (hdis.2.2.1.2 0 (Set.mem_univ 0))
  let κ : ℝ := c * (2 * Real.pi) ^ (-(3 : ℝ) / 2)
  have hκ_pos : 0 < κ := mul_pos hc_pos (by positivity)
  have hμG_eq : condDistZero G 3 (stdGaussian (ED (Fin 3) 3)) =
      (volume.withDensity fun a : K ↦
        ENNReal.ofReal (κ * ((2 * Real.pi) ^ (-(6 : ℝ) / 2) * Real.exp (-‖a‖ ^ 2 / 2)))).map
        K.subtypeL := by
    have hcond' : condDistZero G 3 (stdGaussian (ED (Fin 3) 3)) =
        ((volume : Measure K).map K.subtypeL).withDensity fun Z ↦ ENNReal.ofReal (c * p Z) := by
      simpa only [c] using hcond.trans (by rw [hHaus])
    rw [hcond', withDensity_map_subtypeL K (g := fun Z ↦ c * p Z) (continuous_const.mul hp_cont)]
    congr 2
    ext a
    congr 1
    dsimp only [p, κ]
    have hnorm : ‖K.subtypeL a‖ = ‖a‖ := rfl
    rw [hnorm]
    have hpow : (2 * Real.pi) ^ (-(9 : ℝ) / 2) =
        (2 * Real.pi) ^ (-(3 : ℝ) / 2) * (2 * Real.pi) ^ (-(6 : ℝ) / 2) := by
      rw [← Real.rpow_add (by positivity)]
      norm_num
    rw [hpow]
    ring
  have hstdK : stdGaussian K =
      volume.withDensity fun a : K ↦
        ENNReal.ofReal ((2 * Real.pi) ^ (-(6 : ℝ) / 2) * Real.exp (-‖a‖ ^ 2 / 2)) := by
    rw [TauCeti.Probability.stdGaussian_eq_withDensity_norm K, hdimK]
    norm_num
  have hsmul : condDistZero G 3 (stdGaussian (ED (Fin 3) 3)) =
      ENNReal.ofReal κ • (stdGaussian K).map K.subtypeL := by
    rw [hμG_eq]
    have hdens_meas : Measurable fun a : K ↦
        ENNReal.ofReal ((2 * Real.pi) ^ (-(6 : ℝ) / 2) * Real.exp (-‖a‖ ^ 2 / 2)) :=
      (continuous_const.mul
        (Real.continuous_exp.comp
          ((continuous_norm.pow 2).neg.div_const 2))).measurable.ennreal_ofReal
    have hwd : (volume.withDensity fun a : K ↦
        ENNReal.ofReal (κ * ((2 * Real.pi) ^ (-(6 : ℝ) / 2) * Real.exp (-‖a‖ ^ 2 / 2)))) =
        ENNReal.ofReal κ • volume.withDensity fun a : K ↦
          ENNReal.ofReal ((2 * Real.pi) ^ (-(6 : ℝ) / 2) * Real.exp (-‖a‖ ^ 2 / 2)) := by
      ext s hs
      rw [withDensity_apply _ hs, smul_apply, smul_eq_mul, withDensity_apply _ hs,
        ← lintegral_const_mul _ hdens_meas]
      refine setLIntegral_congr_fun hs fun a _ ↦ ?_
      rw [ENNReal.ofReal_mul hκ_pos.le]
    have hmap_smul : (ENNReal.ofReal κ • stdGaussian K).map K.subtypeL =
        ENNReal.ofReal κ • (stdGaussian K).map K.subtypeL := by
      ext s hs
      rw [Measure.map_apply K.subtypeL.continuous.measurable hs, smul_apply, smul_apply,
        Measure.map_apply K.subtypeL.continuous.measurable hs]
    rw [hwd, ← hstdK, hmap_smul]
  have hprobG : IsProbabilityMeasure (condDistZero G 3 (stdGaussian (ED (Fin 3) 3))) := by
    rw [condDistZero_def]
    exact isProbabilityMeasure_condDist ⟨_, (hdis.2.2.2.2 0 (Set.mem_univ 0)).1⟩
  have hprobMap : IsProbabilityMeasure ((stdGaussian K).map K.subtypeL) :=
    (Measure.isProbabilityMeasure_map_iff K.subtypeL.continuous.aemeasurable).mpr inferInstance
  have huniv := congrArg (fun m : Measure (ED (Fin 3) 3) ↦ m Set.univ) hsmul
  simp only [measure_univ, smul_apply, smul_eq_mul, mul_one] at huniv
  rw [← huniv, one_smul] at hsmul
  exact hsmul

private lemma covMatrix_condDistZero_stdGaussian_cycle3 :
    let G := cycleGraph 3
    let μG := condDistZero G 3 (stdGaussian (ED (Fin 3) 3))
    (TauCeti.covMatrix μG).toEuclideanLin = bdyStar G 3 ∘ₗ (bdyStar G 3).moorePenroseInverse := by
  intro G μG
  let K := LinearMap.range (bdyStar G 3)
  have hμG_eq : μG = (stdGaussian K).map K.subtypeL := condDistZero_stdGaussian_cycle3
  have hstd_lp : MemLp id 2 (stdGaussian K) := IsGaussian.memLp_two_id
  have hμG_lp : MemLp id 2 μG := by
    rw [hμG_eq]
    refine (memLp_map_measure_iff aestronglyMeasurable_id
      K.subtypeL.continuous.aemeasurable).mpr ?_
    simpa [Function.comp_def] using K.subtypeL.comp_memLp' hstd_lp
  have hprobK : IsProbabilityMeasure (stdGaussian K) := inferInstance
  have hprobG : IsProbabilityMeasure μG := by
    rw [hμG_eq]
    exact (Measure.isProbabilityMeasure_map_iff K.subtypeL.continuous.aemeasurable).mpr hprobK
  have hstar : bdyStar G 3 ∘ₗ (bdyStar G 3).moorePenroseInverse = K.starProjection.toLinearMap :=
    comp_moorePenroseInverse_eq_starProjection (bdyStar G 3)
  rw [hstar]
  ext1 v
  apply ext_inner_left ℝ
  intro u
  rw [← TauCeti.covarianceBilin_eq_covMatrix μG hμG_lp u v, hμG_eq,
    ProbabilityTheory.covarianceBilin_map hstd_lp K.subtypeL u v,
    ProbabilityTheory.covarianceBilin_stdGaussian, innerSL_apply_apply]
  change ⟪K.subtypeL.adjoint u, K.subtypeL.adjoint v⟫_ℝ =
    ⟪u, K.subtypeL (K.orthogonalProjectionOnto v)⟫_ℝ
  rw [ContinuousLinearMap.adjoint_inner_left K.subtypeL, Submodule.adjoint_subtypeL]

private lemma edCovBlock_condDistZero_stdGaussian_cycle3 :
    let G := cycleGraph 3
    let μG := condDistZero G 3 (stdGaussian (ED (Fin 3) 3))
    edCovBlock μG = Matrix.toEuclideanLin.symm ((bdy G).moorePenroseInverse ∘ₗ bdy G) := by
  intro G μG
  let P₀ : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.toEuclideanLin.symm ((bdy G).moorePenroseInverse ∘ₗ bdy G)
  have hP₀_symm : ((bdy G).moorePenroseInverse ∘ₗ bdy G).IsSymmetric :=
    (bdy G).isMoorePenroseInverse_moorePenroseInverse.isSymmetric_comp'
  have hP₀T : P₀ᵀ = P₀ := by
    apply Matrix.toEuclideanLin.injective
    rw [← transposeViaStar_toEuclideanLin, transposeViaStar_eq_adjoint,
      Matrix.toEuclideanLin.apply_symm_apply, hP₀_symm.adjoint_eq]
  have hcov : TauCeti.covMatrix μG = (1 : Matrix (Fin 3) (Fin 3) ℝ) ⊗ₖ P₀ := by
    apply Matrix.toEuclideanLin.injective
    rw [covMatrix_condDistZero_stdGaussian_cycle3, moorePenroseInverse_bdyStar_eq, bdyStar_def,
      ← homPullbackEuclidean_comp, ← Matrix.toEuclideanLin.apply_symm_apply
        ((bdy G).moorePenroseInverse ∘ₗ bdy G),
      homPullbackEuclidean_toEuclideanLin, hP₀T]
  ext e₁ e₂
  rw [edCovBlock_apply, hcov]
  simp [Matrix.kroneckerMap_apply, P₀]

/-- **Counterexample 1: Erratum in `\label{cor:Gaussian ring}`**.
For the 3-edge cycle graph `G := cycleGraph 3` in dimension `d = 3`,
`μ := stdGaussian (ED (Fin 3) 3)` is admissible and `G`-compatible, and
`νG := (condDistZero G 3 μ).map (bdyStar G 3).moorePenroseInverse` has expected radius of gyration
`2 / 3`, refuting the paper's missing-`d` formula `(e^2 - 1) / (12 * e) = 2 / 9` at `e = 3`. -/
theorem counterexample_gaussian_ring_erratum :
    let G := cycleGraph 3
    let μ : Measure (ED (Fin 3) 3) := stdGaussian (ED (Fin 3) 3)
    let μG := condDistZero G 3 μ
    let νG := μG.map (bdyStar G 3).moorePenroseInverse
    IsAdmissibleMeasure (Fin 3) 3 μ ∧
      IsGraphCompatible G 3 μ ∧
      gyradius νG = 2 / 3 ∧
      gyradius νG ≠ ((3 : ℝ) ^ 2 - 1) / (12 * (3 : ℝ)) := by
  intro G μ μG νG
  have hcomp := compatibility_stdGaussian_phantom (isConnected_cycleGraph 3) 3
  have hdis := disintegration_orthInvariant hcomp.2
  have hμG_eq : μG = (stdGaussian (LinearMap.range (bdyStar G 3))).map _ :=
    condDistZero_stdGaussian_cycle3
  have hμG_prob : IsProbabilityMeasure μG := by
    rw [hμG_eq]
    exact (Measure.isProbabilityMeasure_map_iff
      (LinearMap.range (bdyStar G 3)).subtypeL.continuous.aemeasurable).mpr inferInstance
  have hμG_lp : MemLp id 2 μG := by
    rw [hμG_eq]
    refine (memLp_map_measure_iff aestronglyMeasurable_id
      (LinearMap.range (bdyStar G 3)).subtypeL.continuous.aemeasurable).mpr ?_
    simpa [Function.comp_def] using
      (LinearMap.range (bdyStar G 3)).subtypeL.comp_memLp' (IsGaussian.memLp_two_id)
  have hgyr : gyradius νG = 2 / 3 := by
    rw [show νG = μG.map (bdyStar G 3).moorePenroseInverse from rfl,
      gyradius_eq_trace_edCovBlock G hdis.2.1 hμG_lp,
      edCovBlock_condDistZero_stdGaussian_cycle3]
    have hmul : Matrix.toEuclideanLin.symm (bdy G).adjoint.moorePenroseInverse *
        Matrix.toEuclideanLin.symm ((bdy G).moorePenroseInverse ∘ₗ bdy G) *
        Matrix.toEuclideanLin.symm (bdy G).moorePenroseInverse =
        Matrix.toEuclideanLin.symm (laplacian G).moorePenroseInverse := by
      apply Matrix.toEuclideanLin.injective
      change Matrix.toLpLin 2 2 _ = Matrix.toLpLin 2 2 _
      rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same]
      change (Matrix.toEuclideanLin _) ∘ₗ (Matrix.toEuclideanLin _) ∘ₗ (Matrix.toEuclideanLin _) =
        Matrix.toEuclideanLin _
      rw [Matrix.toEuclideanLin.apply_symm_apply, Matrix.toEuclideanLin.apply_symm_apply,
        Matrix.toEuclideanLin.apply_symm_apply, Matrix.toEuclideanLin.apply_symm_apply,
        LinearMap.comp_assoc, (bdy G).isMoorePenroseInverse_moorePenroseInverse.comp_comp_self',
        ← moorePenroseInverse_laplacian_eq]
    rw [hmul, trace_moorePenroseInverse_laplacian_cycleGraph 3, Fintype.card_fin]
    norm_num
  refine ⟨hcomp.1, hcomp.2, hgyr, ?_⟩
  rw [hgyr]
  norm_num

end GaussianRingErratum

/-! ### 2. Erratum in Boltzmann Potential Corollary (`general-potentials.tex:796–798`) -/

section BoltzmannCauchyErratum

/-- Squared-Cauchy radial energy `f(r) = 2 * log (1 + r^2) + log (π^2)` on `ℝ`. -/
noncomputable def cauchyEnergy (r : ℝ) : ℝ :=
  2 * Real.log (1 + r ^ 2) + Real.log (Real.pi ^ 2)

/-- Definitional expansion of `cauchyEnergy`. -/
theorem cauchyEnergy_def (r : ℝ) :
    cauchyEnergy r = 2 * Real.log (1 + r ^ 2) + Real.log (Real.pi ^ 2) := by rfl

/-- Normalized squared-Cauchy radial density `exp (-cauchyEnergy ‖x‖)` on `ℝ^3`. -/
noncomputable def cauchyDensity (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.exp (-cauchyEnergy ‖x‖)

/-- Definitional expansion of `cauchyDensity`. -/
theorem cauchyDensity_def (x : EuclideanSpace ℝ (Fin 3)) :
    cauchyDensity x = Real.exp (-cauchyEnergy ‖x‖) := by rfl

/-- Closed-form expression `cauchyDensity x = (π^2 * (1 + ‖x‖^2)^2)⁻¹`. -/
theorem cauchyDensity_eq (x : EuclideanSpace ℝ (Fin 3)) :
    cauchyDensity x = (Real.pi ^ 2 * (1 + ‖x‖ ^ 2) ^ 2)⁻¹ := by
  have h1 : 0 < 1 + ‖x‖ ^ 2 := by positivity
  have h2 : 0 < Real.pi ^ 2 := by positivity
  rw [cauchyDensity_def, cauchyEnergy_def, neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg,
    Real.exp_log h2,
    show 2 * Real.log (1 + ‖x‖ ^ 2) = ((2 : ℕ) : ℝ) * Real.log (1 + ‖x‖ ^ 2) by norm_num,
    Real.exp_nat_mul, Real.exp_log h1, ← mul_inv, mul_comm]

private lemma continuous_cauchyDensity : Continuous cauchyDensity := by
  have heq : cauchyDensity = fun x : EuclideanSpace ℝ (Fin 3) ↦
      (Real.pi ^ 2 * (1 + ‖x‖ ^ 2) ^ 2)⁻¹ :=
    funext cauchyDensity_eq
  rw [heq]
  exact (continuous_const.mul ((continuous_const.add (continuous_norm.pow 2)).pow 2)).inv₀
    fun x ↦ ne_of_gt (by positivity : 0 < Real.pi ^ 2 * (1 + ‖x‖ ^ 2) ^ 2)

/-- `cauchyEnergy r` is `O(r ^ α)` as `r → ∞` for every `0 < α`. -/
theorem cauchyEnergy_isBigO {α : ℝ} (hα : 0 < α) :
    cauchyEnergy =O[Filter.atTop] fun r : ℝ ↦ r ^ α := by
  have hlog : (fun u : ℝ ↦ Real.log u) =O[Filter.atTop] fun u : ℝ ↦ u ^ (α / 2) :=
    (isLittleO_log_rpow_atTop (half_pos hα)).isBigO
  have htend : Tendsto (fun r : ℝ ↦ 1 + r ^ 2) Filter.atTop Filter.atTop :=
    tendsto_atTop_add_const_left Filter.atTop 1 (tendsto_pow_atTop (by norm_num))
  have hcomp : (fun r : ℝ ↦ Real.log (1 + r ^ 2)) =O[Filter.atTop]
      fun r : ℝ ↦ (1 + r ^ 2) ^ (α / 2) := hlog.comp_tendsto htend
  have hpow : (fun r : ℝ ↦ (1 + r ^ 2) ^ (α / 2)) =O[Filter.atTop] fun r : ℝ ↦ r ^ α := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨2 ^ (α / 2), ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    have hr0 : 0 ≤ r := zero_le_one.trans hr
    have h1r : 1 + r ^ 2 ≤ 2 * r ^ 2 := by nlinarith
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
      Real.norm_of_nonneg (Real.rpow_nonneg hr0 _)]
    calc (1 + r ^ 2) ^ (α / 2)
      _ ≤ (2 * r ^ 2) ^ (α / 2) := Real.rpow_le_rpow (by positivity) h1r (half_pos hα).le
      _ = 2 ^ (α / 2) * (r ^ (2 : ℝ)) ^ (α / 2) := by
          rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_two]
      _ = 2 ^ (α / 2) * r ^ α := by
          rw [← Real.rpow_mul hr0, show (2 : ℝ) * (α / 2) = α by ring]
  have hterm1 : (fun r : ℝ ↦ 2 * Real.log (1 + r ^ 2)) =O[Filter.atTop] fun r : ℝ ↦ r ^ α :=
    (hcomp.trans hpow).const_mul_left 2
  have hterm2 : (fun _ : ℝ ↦ Real.log (Real.pi ^ 2)) =O[Filter.atTop] fun r : ℝ ↦ r ^ α := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨‖Real.log (Real.pi ^ 2)‖, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    have h1 : 1 ≤ ‖r ^ α‖ := by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hr) _)]
      exact Real.one_le_rpow hr hα.le
    calc ‖Real.log (Real.pi ^ 2)‖ = ‖Real.log (Real.pi ^ 2)‖ * 1 := (mul_one _).symm
      _ ≤ ‖Real.log (Real.pi ^ 2)‖ * ‖r ^ α‖ := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
  exact hterm1.add hterm2

private lemma tendsto_div_one_add_sq_atTop :
    Tendsto (fun r : ℝ ↦ r / (1 + r ^ 2)) Filter.atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ tendsto_inv_atTop_zero
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    positivity
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hr]
    nlinarith

private lemma integral_Ioi_sq_div_sq_one_add_sq :
    ∫ r in Set.Ioi (0 : ℝ), r ^ 2 / (1 + r ^ 2) ^ 2 = Real.pi / 4 := by
  let g : ℝ → ℝ := fun r ↦ (Real.arctan r - r / (1 + r ^ 2)) / 2
  have hg_deriv : ∀ r ∈ Set.Ici (0 : ℝ), HasDerivAt g (r ^ 2 / (1 + r ^ 2) ^ 2) r := by
    intro r _
    have hden : 1 + r ^ 2 ≠ 0 := (by positivity : 0 < 1 + r ^ 2).ne'
    have hrat : HasDerivAt (fun x : ℝ ↦ x / (1 + x ^ 2))
        ((1 * (1 + r ^ 2) - r * (0 + 2 * r ^ (2 - 1))) / (1 + r ^ 2) ^ 2) r :=
      (hasDerivAt_id r).div ((hasDerivAt_const r 1).add (hasDerivAt_pow 2 r)) hden
    have hcomb := ((Real.hasDerivAt_arctan r).sub hrat).div_const 2
    convert hcomb using 1
    field_simp [hden]
    ring
  have hg_lim : Tendsto g Filter.atTop (𝓝 (Real.pi / 4)) := by
    have harctan : Tendsto Real.arctan Filter.atTop (𝓝 (Real.pi / 2)) :=
      Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
    have hlim := (harctan.sub tendsto_div_one_add_sq_atTop).div_const 2
    rw [sub_zero, show Real.pi / 2 / 2 = Real.pi / 4 by ring] at hlim
    exact hlim
  have hval := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hg_deriv
    (fun r _ ↦ by positivity) hg_lim
  simpa [g] using hval

private lemma integrableOn_Ioi_sq_div_sq_one_add_sq :
    IntegrableOn (fun r : ℝ ↦ r ^ 2 / (1 + r ^ 2) ^ 2) (Set.Ioi 0) volume := by
  let g : ℝ → ℝ := fun r ↦ (Real.arctan r - r / (1 + r ^ 2)) / 2
  have hg_deriv : ∀ r, HasDerivAt g (r ^ 2 / (1 + r ^ 2) ^ 2) r := by
    intro r
    have hden : 1 + r ^ 2 ≠ 0 := (by positivity : 0 < 1 + r ^ 2).ne'
    have hrat : HasDerivAt (fun x : ℝ ↦ x / (1 + x ^ 2))
        ((1 * (1 + r ^ 2) - r * (0 + 2 * r ^ (2 - 1))) / (1 + r ^ 2) ^ 2) r :=
      (hasDerivAt_id r).div ((hasDerivAt_const r 1).add (hasDerivAt_pow 2 r)) hden
    convert ((Real.hasDerivAt_arctan r).sub hrat).div_const 2 using 1
    field_simp [hden]
    ring
  have hcont : Continuous fun r : ℝ ↦ r ^ 2 / (1 + r ^ 2) ^ 2 :=
    (continuous_pow 2).div ((continuous_const.add (continuous_pow 2)).pow 2) fun r ↦ by positivity
  have hg_lim : Tendsto (fun b : ℝ ↦ ∫ r in (0 : ℝ)..b, ‖r ^ 2 / (1 + r ^ 2) ^ 2‖)
      Filter.atTop (𝓝 (Real.pi / 4)) := by
    have heq : (fun b : ℝ ↦ ∫ r in (0 : ℝ)..b, ‖r ^ 2 / (1 + r ^ 2) ^ 2‖) = g := by
      ext b
      calc ∫ r in (0 : ℝ)..b, ‖r ^ 2 / (1 + r ^ 2) ^ 2‖
        _ = ∫ r in (0 : ℝ)..b, r ^ 2 / (1 + r ^ 2) ^ 2 := by
            refine intervalIntegral.integral_congr fun r _ ↦ ?_
            rw [Real.norm_of_nonneg (by positivity)]
        _ = g b - g 0 := intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun r _ ↦ hg_deriv r) (hcont.intervalIntegrable 0 b)
        _ = g b := by simp [g]
    rw [heq]
    have harctan : Tendsto Real.arctan Filter.atTop (𝓝 (Real.pi / 2)) :=
      Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
    have hlim := (harctan.sub tendsto_div_one_add_sq_atTop).div_const 2
    rw [sub_zero, show Real.pi / 2 / 2 = Real.pi / 4 by ring] at hlim
    exact hlim
  exact MeasureTheory.integrableOn_Ioi_of_intervalIntegral_norm_tendsto (Real.pi / 4) 0
    (fun b ↦ hcont.integrableOn_Ioc) tendsto_id hg_lim

private lemma isProbabilityMeasure_cauchy :
    IsProbabilityMeasure
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).withDensity
        fun x ↦ ENNReal.ofReal (cauchyDensity x)) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi
    continuous_cauchyDensity.measurable.ennreal_ofReal]
  let Ir : ℝ≥0∞ := ENNReal.ofReal ((4 * Real.pi)⁻¹)
  have hinner : (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      ∫⁻ r in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1)) *
          ENNReal.ofReal (cauchyDensity (r • (u : EuclideanSpace ℝ (Fin 3))))) = fun _ ↦ Ir := by
    ext u
    have hu : ‖(u : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1 = 2 := by
      rw [finrank_euclideanSpace_fin]
    have hcongr : ∫⁻ r in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1)) *
          ENNReal.ofReal (cauchyDensity (r • (u : EuclideanSpace ℝ (Fin 3)))) =
        ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal ((Real.pi ^ 2)⁻¹ * (r ^ 2 / (1 + r ^ 2) ^ 2)) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
      have hr0 : 0 < r := hr
      rw [hfinrank, cauchyDensity_eq, norm_smul, Real.norm_of_nonneg hr0.le, hu, mul_one,
        ← ENNReal.ofReal_mul (pow_nonneg hr0.le 2)]
      congr 1
      field_simp
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal
        (integrableOn_Ioi_sq_div_sq_one_add_sq.const_mul (Real.pi ^ 2)⁻¹)
        (Filter.Eventually.of_forall fun r ↦ by positivity),
      integral_const_mul, integral_Ioi_sq_div_sq_one_add_sq]
    dsimp only [Ir]
    congr 1
    field_simp [Real.pi_pos.ne']
  rw [hinner, lintegral_const, TauCeti.toSphere_volume_apply_univ]
  have hfin3 : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) = 3 := by
    rw [finrank_euclideanSpace_fin]; norm_num
  have hgamma : Real.Gamma (3 / 2 : ℝ) = Real.sqrt Real.pi / 2 := by
    rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  have hsphere : 2 * Real.pi ^ ((3 : ℝ) / 2) / Real.Gamma (3 / 2 : ℝ) = 4 * Real.pi := by
    rw [hgamma, show (3 : ℝ) / 2 = 1 + (1 / 2 : ℝ) by norm_num,
      Real.rpow_add Real.pi_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
    field_simp [Real.sqrt_pos.mpr Real.pi_pos |>.ne']
    ring
  rw [hfin3, hsphere, ← ENNReal.ofReal_mul (by positivity),
    inv_mul_cancel₀ (mul_pos (by norm_num) Real.pi_pos).ne', ENNReal.ofReal_one]

/-- **Counterexample 2: Erratum in the unlabelled Boltzmann potential corollary**
(`general-potentials.tex:796–798`).
On `G := cycleGraph 1` in dimension `d = 3`, the normalized squared-Cauchy radial Boltzmann
measure `μ` has smooth strictly positive probability density `exp (-cauchyEnergy ‖x‖)` where
`cauchyEnergy r =O[atTop] (fun r ↦ r ^ α)` for every `α > 0` (`cauchyEnergy_isBigO`), and `μ` is
an `O(3)`-invariant probability measure, yet `∫ ‖W‖ dμ = ∞`, so `μ` is neither admissible nor
`G`-compatible. -/
theorem counterexample_boltzmann_cauchy :
    let G := cycleGraph 1
    let ρ : Measure (EuclideanSpace ℝ (Fin 3)) :=
      volume.withDensity fun x ↦ ENNReal.ofReal (cauchyDensity x)
    let μ : Measure (ED (Fin 1) 3) := jointEdgeMeasure (fun _ : Fin 1 ↦ ρ)
    (Continuous cauchyDensity ∧ ∀ x, 0 < cauchyDensity x) ∧
      IsProbabilityMeasure ρ ∧
      IsProbabilityMeasure μ ∧
      IsOrthInvariantED (Fin 1) 3 μ ∧
      ¬ Integrable (fun W : ED (Fin 1) 3 ↦ ‖W‖) μ ∧
      ¬ IsAdmissibleMeasure (Fin 1) 3 μ ∧
      ¬ IsGraphCompatible G 3 μ := by
  intro G ρ μ
  have hcont : Continuous cauchyDensity := continuous_cauchyDensity
  have hpos : ∀ x, 0 < cauchyDensity x := fun x ↦ by
    rw [cauchyDensity_def]; exact Real.exp_pos _
  have hρ_prob : IsProbabilityMeasure ρ := isProbabilityMeasure_cauchy
  have hμ_prob : IsProbabilityMeasure μ := isProbabilityMeasure_jointEdgeMeasure _
  have horth : IsOrthInvariantED (Fin 1) 3 μ := by
    refine isOrthInvariantED_jointEdgeMeasure fun _ Q ↦ ?_
    let eQ := orthEuclideanLIE3 Q
    have hcoe : (Matrix.toEuclideanCLM (𝕜 := ℝ) (Q : Matrix (Fin 3) (Fin 3) ℝ) :
        EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) = eQ := by
      ext x k; simp [eQ, orthEuclideanLIE3, Matrix.toEuclideanCLM_apply]
    dsimp only [ρ]
    rw [hcoe, ← LinearIsometryEquiv.coe_toMeasurableEquiv,
      eQ.toMeasurableEquiv.map_withDensity volume _, LinearIsometryEquiv.coe_toMeasurableEquiv,
      eQ.measurePreserving.map_eq]
    congr 1; ext x; simp [cauchyDensity_def]
  have hnot_int : ¬ Integrable (fun W : ED (Fin 1) 3 ↦ ‖W‖) μ := by
    intro hint
    have hdisp_cont : Continuous fun W : ED (Fin 1) 3 ↦ edgeDisp W 0 := by
      have heq : (fun W : ED (Fin 1) 3 ↦ edgeDisp W 0) = fun W ↦ edEquivPi (Fin 1) 3 W 0 :=
        funext fun W ↦ (edEquivPi_apply (Fin 1) 3 W 0).symm
      rw [heq]
      exact (continuous_apply 0).comp (edEquivPi (Fin 1) 3).continuous
    have hμ_dens : μ = volume.withDensity fun W : ED (Fin 1) 3 ↦
        ENNReal.ofReal (cauchyDensity (edgeDisp W 0)) := by
      have h := jointEdgeMeasure_eq_withDensity (ρ := fun _ : Fin 1 ↦ ρ)
        (p := fun _ r ↦ Real.exp (-cauchyEnergy r))
        (fun _ ↦ (hcont.measurable : Measurable fun x ↦ Real.exp (-cauchyEnergy ‖x‖)))
        (fun _ x ↦ (Real.exp_pos _).le) (fun _ ↦ rfl)
      simpa [cauchyDensity_def] using h
    have hfin : ∫⁻ W : ED (Fin 1) 3, ENNReal.ofReal ‖W‖ ∂μ < ⊤ := by
      have hfi := hint.hasFiniteIntegral
      rw [hasFiniteIntegral_iff_norm] at hfi
      simpa using hfi
    have hdens_meas : Measurable fun W : ED (Fin 1) 3 ↦
        ENNReal.ofReal (cauchyDensity (edgeDisp W 0)) :=
      (hcont.comp hdisp_cont).measurable.ennreal_ofReal
    rw [hμ_dens, lintegral_withDensity_eq_lintegral_mul _ hdens_meas
        continuous_norm.measurable.ennreal_ofReal] at hfin
    simp only [Pi.mul_apply] at hfin
    have hprod_meas : Measurable fun W : ED (Fin 1) 3 ↦
        ENNReal.ofReal (cauchyDensity (edgeDisp W 0)) * ENNReal.ofReal ‖W‖ :=
      hdens_meas.mul continuous_norm.measurable.ennreal_ofReal
    rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hprod_meas] at hfin
    have hnorm_edge : ∀ W : ED (Fin 1) 3, ‖edgeDisp W 0‖ = ‖W‖ := fun W ↦ by
      have hsq : ‖edgeDisp W 0‖ ^ 2 = ‖W‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
        simp [edgeDisp_apply]
      nlinarith [norm_nonneg (edgeDisp W 0), norm_nonneg W]
    have hfin_ed : Module.finrank ℝ (ED (Fin 1) 3) = 3 := by
      rw [finrank_euclideanSpace]; simp
    let Ir : ℝ≥0∞ :=
      ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ 3 / (Real.pi ^ 2 * (1 + r ^ 2) ^ 2))
    have hinner : (fun u : Metric.sphere (0 : ED (Fin 1) 3) 1 ↦
        ∫⁻ r in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (r ^ (Module.finrank ℝ (ED (Fin 1) 3) - 1)) *
            (ENNReal.ofReal (cauchyDensity (edgeDisp (r • (u : ED (Fin 1) 3)) 0)) *
              ENNReal.ofReal ‖r • (u : ED (Fin 1) 3)‖)) = fun _ ↦ Ir := by
      ext u
      have hu : ‖(u : ED (Fin 1) 3)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
      refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
      have hr0 : 0 < r := hr
      have hru : ‖r • (u : ED (Fin 1) 3)‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg hr0.le, hu, mul_one]
      rw [hfin_ed, cauchyDensity_eq, hnorm_edge, hru,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr (by positivity)),
        ← ENNReal.ofReal_mul (pow_nonneg hr0.le 2)]
      congr 1
      ring
    rw [hinner, lintegral_const, TauCeti.toSphere_volume_apply_univ] at hfin
    have hvol_pos : (0 : ℝ≥0∞) <
        ENNReal.ofReal (2 * Real.pi ^ ((Module.finrank ℝ (ED (Fin 1) 3) : ℝ) / 2) /
          Real.Gamma ((Module.finrank ℝ (ED (Fin 1) 3) : ℝ) / 2)) := by
      rw [ENNReal.ofReal_pos, hfin_ed]
      exact div_pos (mul_pos zero_lt_two (Real.rpow_pos_of_pos Real.pi_pos _))
        (Real.Gamma_pos_of_pos (by norm_num))
    have hIr_lt : Ir < ⊤ := by
      by_contra hIr
      rw [not_lt, top_le_iff] at hIr
      rw [hIr, ENNReal.top_mul hvol_pos.ne'] at hfin
      exact lt_irrefl ⊤ hfin
    have hIoi1_lt : ∫⁻ r in Set.Ioi (1 : ℝ), ENNReal.ofReal ‖r ^ (-1 : ℝ)‖ < ⊤ := by
      have hf_meas : Measurable fun r : ℝ ↦
          ENNReal.ofReal (r ^ 3 / (Real.pi ^ 2 * (1 + r ^ 2) ^ 2)) :=
        ((continuous_pow 3).div
          (continuous_const.mul ((continuous_const.add (continuous_pow 2)).pow 2))
          fun r ↦ ne_of_gt
            (by positivity : 0 < Real.pi ^ 2 * (1 + r ^ 2) ^ 2)).measurable.ennreal_ofReal
      have hle' : ∫⁻ r in Set.Ioi (1 : ℝ), ENNReal.ofReal ‖r ^ (-1 : ℝ)‖ ≤
          ∫⁻ r in Set.Ioi (1 : ℝ), ENNReal.ofReal (4 * Real.pi ^ 2) *
            ENNReal.ofReal (r ^ 3 / (Real.pi ^ 2 * (1 + r ^ 2) ^ 2)) := by
        refine setLIntegral_mono' measurableSet_Ioi fun r hr ↦ ?_
        have hr1 : 1 < r := hr
        have hr0 : 0 < r := zero_lt_one.trans hr1
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.norm_of_nonneg (Real.rpow_nonneg hr0.le _), Real.rpow_neg_one]
        have hsq : (1 + r ^ 2) ^ 2 ≤ 4 * r ^ 4 := by
          have h2 : 1 + r ^ 2 ≤ 2 * r ^ 2 := by nlinarith
          calc (1 + r ^ 2) ^ 2 ≤ (2 * r ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
            _ = 4 * r ^ 4 := by ring
        have hinv : (4 * r ^ 4)⁻¹ ≤ ((1 + r ^ 2) ^ 2)⁻¹ := inv_anti₀ (by positivity) hsq
        calc r⁻¹ = (4 * Real.pi ^ 2) * (r ^ 3 * (Real.pi ^ 2)⁻¹ * (4 * r ^ 4)⁻¹) := by
              field_simp [hr0.ne', Real.pi_pos.ne']
          _ ≤ (4 * Real.pi ^ 2) * (r ^ 3 * (Real.pi ^ 2)⁻¹ * ((1 + r ^ 2) ^ 2)⁻¹) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hinv (by positivity)) (by positivity)
          _ = 4 * Real.pi ^ 2 * (r ^ 3 / (Real.pi ^ 2 * (1 + r ^ 2) ^ 2)) := by
              field_simp [Real.pi_pos.ne']
      rw [lintegral_const_mul _ hf_meas] at hle'
      have hmono : ∫⁻ r in Set.Ioi (1 : ℝ),
            ENNReal.ofReal (r ^ 3 / (Real.pi ^ 2 * (1 + r ^ 2) ^ 2)) ≤ Ir :=
        lintegral_mono_set (Set.Ioi_subset_Ioi zero_le_one)
      exact (hle'.trans (mul_le_mul_of_nonneg_left hmono zero_le)).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hIr_lt)
    have hint_neg1 : IntegrableOn (fun r : ℝ ↦ r ^ (-1 : ℝ)) (Set.Ioi 1) volume := by
      refine ⟨((show (fun r : ℝ ↦ r ^ (-1 : ℝ)) = Inv.inv from funext Real.rpow_neg_one) ▸
        measurable_inv).aestronglyMeasurable, ?_⟩
      simpa [hasFiniteIntegral_iff_norm] using hIoi1_lt
    exact not_integrableOn_Ioi_rpow_of_neg_one_le (a := 1) (s := -1) le_rfl hint_neg1
  refine ⟨⟨hcont, hpos⟩, hρ_prob, hμ_prob, horth, hnot_int,
    fun hadm ↦ hnot_int hadm.integrable_norm,
    fun hcompat ↦ hnot_int hcompat.isAdmissibleMeasure.integrable_norm⟩

end BoltzmannCauchyErratum

/-! ### 3. Errata in `\label{cor:phantom network theory works}` -/

section PhantomGaussianErrata

/-- **Counterexample 3a: Degenerate Gaussian phantom network**.
On `G := cycleGraph 3` in dimension `d = 3`, independent zero-covariance mean-zero Gaussians
`multivariateGaussian 0 0` produce `μ₀ = Measure.dirac 0`, which is admissible yet mutually singular
with respect to Lebesgue measure (`μ₀ ⟂ₘ volume`) and not `G`-compatible. -/
theorem counterexample_degenerate_gaussian :
    let G := cycleGraph 3
    let μ₀ : Measure (ED (Fin 3) 3) :=
      jointEdgeMeasure (fun _ : Fin 3 ↦ multivariateGaussian (0 : EuclideanSpace ℝ (Fin 3)) 0)
    IsAdmissibleMeasure (Fin 3) 3 μ₀ ∧
      μ₀ ⟂ₘ volume ∧
      ¬ IsGraphCompatible G 3 μ₀ := by
  intro G μ₀
  have hpi : Measure.pi (fun _ : Fin 3 ↦
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin 3)) 0) = Measure.dirac 0 := by
    have hdir : (fun _ : Fin 3 ↦
        multivariateGaussian (0 : EuclideanSpace ℝ (Fin 3)) 0) = fun _ ↦ Measure.dirac 0 :=
      funext fun _ ↦ TauCeti.Probability.multivariateGaussian_zero_right 0
    rw [hdir]
    refine eq_dirac_of_singleton_eq_one _ ?_
    have hset : ({0} : Set (Fin 3 → EuclideanSpace ℝ (Fin 3))) =
        Set.univ.pi fun _ : Fin 3 ↦ {(0 : EuclideanSpace ℝ (Fin 3))} := by
      ext f; simp [funext_iff]
    rw [hset, Measure.pi_pi]
    simp [Measure.dirac_apply']
  have hμ₀ : μ₀ = Measure.dirac 0 := by
    rw [show μ₀ = jointEdgeMeasure (fun _ : Fin 3 ↦ multivariateGaussian 0 0) from rfl,
      jointEdgeMeasure_def, hpi]
    exact map_dirac_zero (edEquivPi (Fin 3) 3).symm.continuous.measurable (map_zero _)
  have hadm : IsAdmissibleMeasure (Fin 3) 3 μ₀ := by
    rw [isAdmissibleMeasure_iff, hμ₀]
    refine ⟨inferInstance, by simp, integrable_dirac (by simp), ?_⟩
    rw [isOrthInvariantED_iff]
    intro Q
    exact map_dirac_zero (orthAct (Fin 3) Q).continuous.measurable (map_zero _)
  have hsing : μ₀ ⟂ₘ volume := by
    rw [hμ₀]
    refine ⟨{0}ᶜ, (measurableSet_singleton 0).compl, ?_, ?_⟩
    · simp [Measure.dirac_apply']
    · simp [measure_singleton]
  have hnot_compat : ¬ IsGraphCompatible G 3 μ₀ := by
    intro hcompat
    rw [isGraphCompatible_iff] at hcompat
    obtain ⟨-, r, hr_pos, hsupp, -⟩ := hcompat
    let y : EuclideanSpace ℝ (Fin 3) := (r / 2) • EuclideanSpace.single 0 1
    let W : ID (cycleGraph 3) 3 := (idCycleEquiv 3).symm y
    have hy_norm : ‖y‖ = r / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), EuclideanSpace.single, PiLp.norm_single,
        norm_one, mul_one]
    have hW_norm : ‖W‖ ≤ r / 2 := by
      have hscale := norm_idCycleEquiv 3 W
      rw [(idCycleEquiv 3).apply_symm_apply, hy_norm] at hscale
      have hsq : (1 : ℝ) ≤ Real.sqrt 3 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by norm_num)
      nlinarith [norm_nonneg W]
    have hW_ball : W ∈ Metric.ball (0 : ID G 3) r := by
      rw [Metric.mem_ball, dist_zero_right]
      exact hW_norm.trans_lt (half_lt_self hr_pos)
    have hW_ne : W ≠ 0 := by
      intro h0
      have hy0 : y = 0 := by
        rw [← (idCycleEquiv 3).apply_symm_apply y]
        change idCycleEquiv 3 W = 0
        rw [h0, map_zero]
      have := congrArg norm hy0
      rw [hy_norm, norm_zero] at this
      linarith
    have hid : idMeasure G 3 μ₀ = Measure.dirac 0 := by
      rw [idMeasure_def, hμ₀]
      exact map_dirac_zero (projIDSub G 3).continuous.measurable (map_zero _)
    have hpos := (Measure.mem_support_iff_forall W).mp (hsupp hW_ball) {0}ᶜ
      (isOpen_ne.mem_nhds hW_ne)
    rw [hid, Measure.dirac_apply' _ (measurableSet_singleton (0 : ID G 3)).compl] at hpos
    simp at hpos
  exact ⟨hadm, hsing, hnot_compat⟩

/-- **Counterexample 3b: Anisotropic Gaussian phantom network**.
On `G := cycleGraph 3` in dimension `d = 3`, independent nondegenerate anisotropic mean-zero
Gaussians `multivariateGaussian 0 (Matrix.diagonal ![1, 2, 1])` form a probability measure on
`ED (Fin 3) 3` that is not `O(3)`-invariant, hence neither admissible nor `G`-compatible. -/
theorem counterexample_anisotropic_gaussian :
    let G := cycleGraph 3
    let S : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 2, 1]
    let μ₁ : Measure (ED (Fin 3) 3) :=
      jointEdgeMeasure (fun _ : Fin 3 ↦ multivariateGaussian 0 S)
    IsProbabilityMeasure μ₁ ∧
      ¬ IsOrthInvariantED (Fin 3) 3 μ₁ ∧
      ¬ IsAdmissibleMeasure (Fin 3) 3 μ₁ ∧
      ¬ IsGraphCompatible G 3 μ₁ := by
  intro G S μ₁
  have hprob : IsProbabilityMeasure μ₁ := isProbabilityMeasure_jointEdgeMeasure _
  have hS_psd : S.PosSemidef := by
    refine Matrix.PosSemidef.diagonal fun i ↦ ?_
    fin_cases i <;> norm_num
  have hnot_orth : ¬ IsOrthInvariantED (Fin 3) 3 μ₁ := by
    intro horth
    let ρ : Measure (EuclideanSpace ℝ (Fin 3)) := multivariateGaussian 0 S
    have heval_cont : Continuous (fun W : ED (Fin 3) 3 ↦ edgeDisp W 0) := by
      have heq : (fun W : ED (Fin 3) 3 ↦ edgeDisp W 0) = fun W ↦ edEquivPi (Fin 3) 3 W 0 :=
        funext fun W ↦ (edEquivPi_apply (Fin 3) 3 W 0).symm
      rw [heq]
      exact (continuous_apply 0).comp (edEquivPi (Fin 3) 3).continuous
    have hm_eval : μ₁.map (fun W : ED (Fin 3) 3 ↦ edgeDisp W 0) = ρ := by
      have hcomp : (fun W : ED (Fin 3) 3 ↦ edgeDisp W 0) ∘ (edEquivPi (Fin 3) 3).symm =
          Function.eval 0 := by
        ext f k; simp [edgeDisp_apply]
      rw [show μ₁ = jointEdgeMeasure (fun _ : Fin 3 ↦ ρ) from rfl, jointEdgeMeasure_def,
        Measure.map_map heval_cont.measurable (edEquivPi (Fin 3) 3).symm.continuous.measurable,
        hcomp]
      exact (measurePreserving_eval (fun _ : Fin 3 ↦ ρ) (0 : Fin 3)).map_eq
    let Qmat : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j : Fin 3 ↦ if i = Equiv.swap (0 : Fin 3) 1 j then 1 else 0
    let Q : Matrix.orthogonalGroup (Fin 3) ℝ := ⟨Qmat, by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
      ext i j
      simp only [Qmat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial,
        Matrix.one_apply]
      rw [Finset.sum_eq_single (Equiv.swap (0 : Fin 3) 1 i)]
      · have h0 : Equiv.swap (0 : Fin 3) 1 (Equiv.swap (0 : Fin 3) 1 i) = i :=
          Equiv.swap_apply_self 0 1 i
        simp only [h0, ite_true, one_mul]
        by_cases hij : i = j <;> simp [hij, eq_comm]
      · intro m _ hne
        have hni : i ≠ Equiv.swap (0 : Fin 3) 1 m := fun h ↦
          hne (by rw [h, Equiv.swap_apply_self 0 1 m])
        simp [hni]
      · intro hm; exact absurd (Finset.mem_univ _) hm⟩
    have hQ_meas : Measurable (Q : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin :=
      ((Q : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin).continuous_of_finiteDimensional.measurable
    have hQ_map : ρ.map (Q : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin = ρ := by
      have hcomm : (fun W : ED (Fin 3) 3 ↦ edgeDisp W 0) ∘ orthAct (Fin 3) Q =
          (Q : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin ∘
            (fun W : ED (Fin 3) 3 ↦ edgeDisp W 0) := by
        ext W k; simp [edgeDisp_orthAct]
      calc ρ.map (Q : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin
        _ = (μ₁.map (fun W : ED (Fin 3) 3 ↦ edgeDisp W 0)).map
              (Q : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin := by rw [hm_eval]
        _ = μ₁.map ((Q : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin ∘
              (fun W : ED (Fin 3) 3 ↦ edgeDisp W 0)) :=
            Measure.map_map hQ_meas heval_cont.measurable
        _ = μ₁.map ((fun W : ED (Fin 3) 3 ↦ edgeDisp W 0) ∘ orthAct (Fin 3) Q) := by
            rw [hcomm]
        _ = (μ₁.map (orthAct (Fin 3) Q)).map (fun W : ED (Fin 3) 3 ↦ edgeDisp W 0) :=
            (Measure.map_map heval_cont.measurable (orthAct (Fin 3) Q).continuous.measurable).symm
        _ = ρ := by rw [isOrthInvariantED_iff.mp horth Q, hm_eval]
    have hvar0 : Var[fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0; ρ] = 1 := by
      rw [ProbabilityTheory.variance_eval_multivariateGaussian (μ := 0) hS_psd 0]
      simp [S]
    have hvar1 : Var[fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1; ρ] = 2 := by
      rw [ProbabilityTheory.variance_eval_multivariateGaussian (μ := 0) hS_psd 1]
      simp [S]
    have hQ0 : (fun x : EuclideanSpace ℝ (Fin 3) ↦
        ((Q : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin x) 0) =
        fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1 := by
      ext x
      change (∑ j : Fin 3, Qmat 0 j * x j) = x 1
      rw [Fin.sum_univ_three]
      have hs0 : Equiv.swap (0 : Fin 3) 1 0 = 1 := by decide
      have hs1 : Equiv.swap (0 : Fin 3) 1 1 = 0 := by decide
      have hs2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
      simp [Qmat, hs0, hs1, hs2]
    have hvar_eq : Var[fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0; ρ] =
        Var[fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1; ρ] := by
      conv_lhs => rw [← hQ_map]
      rw [ProbabilityTheory.variance_map
        (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).measurable.aemeasurable
        hQ_meas.aemeasurable]
      have hcomp : (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) ∘
          (Q : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin = fun x ↦ x 1 := hQ0
      rw [hcomp]
    linarith [hvar0, hvar1, hvar_eq]
  exact ⟨hprob, hnot_orth, fun hadm ↦ hnot_orth hadm.isOrthInvariantED,
    fun hcompat ↦ hnot_orth hcompat.isAdmissibleMeasure.isOrthInvariantED⟩

end PhantomGaussianErrata

/-! ### 4. Non-Compatible `(S²)ᵉ ∩ {‖W(ℓ₁)‖ = 1}` Circle Measure -/

section SphereIntersectionCycle

/-- Admissible `O(3)`-invariant probability measure supported on
`(S²)ᵉ ∩ {W : ED (Fin e) 3 | ‖∑ i, edgeDisp W i‖ = 1}`, constructed by integrating the Rayleigh
conditioned arm distribution `rayleighWalkCondMeasure e u` against `uniformSphereMeasure ℝ^3` and
embedding via `armToED e`. -/
noncomputable def sphereIntersectionCycleMeasure (e : ℕ) : Measure (ED (Fin e) 3) :=
  (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).bind fun u ↦
    (rayleighWalkCondMeasure e (u : EuclideanSpace ℝ (Fin 3))).map (armToED e)

/-- Definitional expansion of `sphereIntersectionCycleMeasure`. -/
theorem sphereIntersectionCycleMeasure_def (e : ℕ) :
    sphereIntersectionCycleMeasure e =
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).bind fun u ↦
        (rayleighWalkCondMeasure e (u : EuclideanSpace ℝ (Fin 3))).map (armToED e) := by rfl

private lemma measurable_rayleighWalkCondMeasure {e : ℕ} (he : 3 ≤ e) :
    Measurable (rayleighWalkCondMeasure e) := by
  let X := Fin e → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  have : ∀ y, IsProbabilityMeasure (rayleighWalkCondMeasure e y) :=
    isProbabilityMeasure_rayleighWalkCondMeasure e
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (S := {s : Set X | IsOpen s}) BorelSpace.measurable_eq isPiSystem_isOpen ?_
  intro s hs
  rw [Set.mem_ofPred_eq] at hs
  by_cases hne : sᶜ.Nonempty
  · let g : ℕ → X → ℝ := fun n x ↦ min ((n : ℝ) * Metric.infDist x sᶜ) 1
    have hg_cont : ∀ n : ℕ, Continuous (g n) := fun n ↦
      (continuous_const.mul (Metric.continuous_infDist_pt sᶜ)).min continuous_const
    have hI_cont : ∀ n : ℕ, Continuous fun y : EuclideanSpace ℝ (Fin 3) ↦
        ∫ x, g n x ∂rayleighWalkCondMeasure e y := fun n ↦
      continuous_integral_rayleighWalkCondMeasure he (hg_cont n)
    have hlim : ∀ y : EuclideanSpace ℝ (Fin 3),
        Tendsto (fun n ↦ ∫ x, g n x ∂rayleighWalkCondMeasure e y) Filter.atTop
          (𝓝 (rayleighWalkCondMeasure e y s).toReal) := by
      intro y
      have hreal : (rayleighWalkCondMeasure e y s).toReal =
          ∫ x, s.indicator (1 : X → ℝ) x ∂rayleighWalkCondMeasure e y := by
        rw [integral_indicator hs.measurableSet]
        simp [Measure.real]
      rw [hreal]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun n ↦ (hg_cont n).aestronglyMeasurable) (integrable_const _)
        (fun n ↦ Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
      · have hnn : 0 ≤ g n x := le_min
          (mul_nonneg (Nat.cast_nonneg n) Metric.infDist_nonneg) zero_le_one
        rw [Real.norm_of_nonneg hnn]
        exact min_le_right _ _
      · by_cases hx : x ∈ s
        · rw [Set.indicator_of_mem hx, Pi.one_apply]
          have hpos : 0 < Metric.infDist x sᶜ :=
            (hs.isClosed_compl.notMem_iff_infDist_pos hne).mp (Set.notMem_compl_iff.mpr hx)
          obtain ⟨N, hN⟩ := exists_nat_one_div_lt hpos
          refine tendsto_atTop_of_eventually_const (i₀ := N + 1) fun n hn ↦ ?_
          have hle : 1 ≤ (n : ℝ) * Metric.infDist x sᶜ := by
            have h1 : (1 : ℝ) / (N + 1 : ℝ) < Metric.infDist x sᶜ := hN
            have h2 : (N + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            rw [one_div] at h1
            nlinarith [mul_inv_cancel₀ (by positivity : (N + 1 : ℝ) ≠ 0)]
          exact min_eq_right hle
        · rw [Set.indicator_of_notMem hx]
          have hx0 : Metric.infDist x sᶜ = 0 :=
            (Metric.mem_closure_iff_infDist_zero hne).mp
              (subset_closure (Set.mem_compl hx))
          simp [g, hx0]
    have hmeas_real : Measurable fun y : EuclideanSpace ℝ (Fin 3) ↦
        (rayleighWalkCondMeasure e y s).toReal :=
      measurable_of_tendsto_metrizable (fun n ↦ (hI_cont n).measurable) (tendsto_pi_nhds.mpr hlim)
    have heq : (fun y : EuclideanSpace ℝ (Fin 3) ↦ rayleighWalkCondMeasure e y s) =
        fun y ↦ ENNReal.ofReal (rayleighWalkCondMeasure e y s).toReal := by
      ext y
      exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    rw [heq]
    exact hmeas_real.ennreal_ofReal
  · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hne
    subst hne
    simp

private lemma continuous_armToED' (e : ℕ) : Continuous (armToED e) := by
  have hfn : armToED e =
      fun x ↦ (edEquivPi (Fin e) 3).symm (fun i ↦ (x i : EuclideanSpace ℝ (Fin 3))) :=
    funext (armToED_def e)
  rw [hfn]
  exact (edEquivPi (Fin e) 3).symm.continuous.comp
    (continuous_pi fun i ↦ continuous_subtype_val.comp (continuous_apply i))

private lemma measurable_sphereCondKernel {e : ℕ} (he : 3 ≤ e) :
    Measurable fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      (rayleighWalkCondMeasure e (u : EuclideanSpace ℝ (Fin 3))).map (armToED e) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have hpre : MeasurableSet (armToED e ⁻¹' s) := (continuous_armToED' e).measurable hs
  have heq : (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      ((rayleighWalkCondMeasure e (u : EuclideanSpace ℝ (Fin 3))).map (armToED e)) s) =
      fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        rayleighWalkCondMeasure e (u : EuclideanSpace ℝ (Fin 3)) (armToED e ⁻¹' s) := by
    ext u; exact Measure.map_apply (continuous_armToED' e).measurable hs
  rw [heq]
  exact ((Measure.measurable_coe hpre).comp (measurable_rayleighWalkCondMeasure he)).comp
    continuous_subtype_val.measurable

/-- **Counterexample 4: Non-compatible `(S²)ᵉ ∩ {‖W(ℓ₁)‖ = 1}` measure**
(Remark after `\label{cor:freely jointed ring admissible}`, `general-potentials.tex` L925).
For every `e ≥ 3`, `sphereIntersectionCycleMeasure e` is an `O(3)`-invariant probability measure
with finite first moment (`IsAdmissibleMeasure (Fin e) 3`), concentrated on
`{W : ED (Fin e) 3 | ‖∑ i, edgeDisp W i‖ = 1} ∩ Set.range (armToED e)`, whose pushforward
`idMeasure (cycleGraph e) 3` pulls forward under `idCycleEquiv e` to the uniform sphere measure
on `S² ⊂ ℝ³`, yet it is not `cycleGraph e`-compatible. -/
theorem counterexample_sphere_intersection_cycle {e : ℕ} [NeZero e] (he : 3 ≤ e) :
    let μ := sphereIntersectionCycleMeasure e
    IsProbabilityMeasure μ ∧
      IsAdmissibleMeasure (Fin e) 3 μ ∧
      μ ({W : ED (Fin e) 3 | ‖∑ i : Fin e, edgeDisp W i‖ = 1} ∩
        Set.range (armToED e))ᶜ = 0 ∧
      (idMeasure (cycleGraph e) 3 μ).map (idCycleEquiv e) =
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).map Subtype.val ∧
      ¬ IsGraphCompatible (cycleGraph e) 3 μ := by
  intro μ
  have hk_meas := measurable_sphereCondKernel he
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin 3)) := inferInstance
  have hprob_inner : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      IsProbabilityMeasure ((rayleighWalkCondMeasure e (u : EuclideanSpace ℝ (Fin 3))).map
        (armToED e)) := fun u ↦
    (Measure.isProbabilityMeasure_map_iff (continuous_armToED' e).aemeasurable).mpr
      (isProbabilityMeasure_rayleighWalkCondMeasure e _)
  have hprob : IsProbabilityMeasure μ := by
    rw [show μ = sphereIntersectionCycleMeasure e from rfl, sphereIntersectionCycleMeasure_def]
    exact MeasureTheory.isProbabilityMeasure_bind hk_meas.aemeasurable
      (Eventually.of_forall hprob_inner)
  let A : Set (ED (Fin e) 3) :=
    {W : ED (Fin e) 3 | ‖∑ i : Fin e, edgeDisp W i‖ = 1} ∩ Set.range (armToED e)
  have hsum_cont : Continuous fun W : ED (Fin e) 3 ↦ ∑ i : Fin e, edgeDisp W i := by
    have heq : (fun W : ED (Fin e) 3 ↦ ∑ i : Fin e, edgeDisp W i) =
        fun W ↦ ∑ i : Fin e, edEquivPi (Fin e) 3 W i := by
      ext W k; simp [edEquivPi_apply]
    rw [heq]
    fun_prop
  have hA_closed : IsClosed A := by
    have h1 : IsClosed {W : ED (Fin e) 3 | ‖∑ i : Fin e, edgeDisp W i‖ = 1} :=
      isClosed_singleton.preimage (continuous_norm.comp hsum_cont)
    have h2 : IsClosed (Set.range (armToED e)) :=
      (isCompact_range (continuous_armToED' e)).isClosed
    exact h1.inter h2
  have hA_compl : μ Aᶜ = 0 := by
    rw [show μ = sphereIntersectionCycleMeasure e from rfl, sphereIntersectionCycleMeasure_def,
      Measure.bind_apply hA_closed.measurableSet.compl hk_meas.aemeasurable]
    refine (lintegral_eq_zero_iff (Measure.measurable_coe hA_closed.measurableSet.compl |>.comp
      hk_meas)).mpr (Eventually.of_forall fun u ↦ ?_)
    change ((rayleighWalkCondMeasure e (u : EuclideanSpace ℝ (Fin 3))).map (armToED e)) Aᶜ = 0
    rw [Measure.map_apply (continuous_armToED' e).measurable hA_closed.measurableSet.compl]
    have hu_ball : (u : EuclideanSpace ℝ (Fin 3)) ∈
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (e : ℝ) := by
      rw [mem_closedBall_zero_iff, mem_sphere_zero_iff_norm.mp u.2]
      exact_mod_cast (by omega : 1 ≤ e)
    refine measure_mono_null (fun x hx ↦ ?_)
      (rayleighWalkCondMeasure_compl_fiber_eq_zero_of_mem_closedBall he hu_ball)
    intro hsum
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hsum
    apply hx
    refine ⟨?_, ⟨x, rfl⟩⟩
    change ‖∑ i : Fin e, edgeDisp (armToED e x) i‖ = 1
    simp_rw [edgeDisp_armToED]
    rw [hsum, mem_sphere_zero_iff_norm.mp u.2]
  have hmoment : Integrable (fun W : ED (Fin e) 3 ↦ ‖W‖) μ := by
    refine (integrable_const (Real.sqrt (e : ℝ))).mono' continuous_norm.aestronglyMeasurable ?_
    filter_upwards [ae_iff.mpr hA_compl] with W hW
    obtain ⟨x, rfl⟩ := hW.2
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have hsq : ‖armToED e x‖ ^ 2 = (e : ℝ) := by
      rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, Finset.sum_comm]
      have hterm : ∀ i : Fin e, ∑ k : Fin 3, (armToED e x).ofLp (k, i) ^ 2 = 1 := fun i ↦ by
        have h1 : ∑ k : Fin 3, (armToED e x).ofLp (k, i) ^ 2 = ‖edgeDisp (armToED e x) i‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [edgeDisp_apply, Real.norm_eq_abs, sq_abs]
        rw [h1, edgeDisp_armToED, mem_sphere_zero_iff_norm.mp (x i).2, one_pow]
      simp [hterm]
    exact le_of_eq ((Real.sqrt_eq_iff_mul_self_eq (Nat.cast_nonneg e) (norm_nonneg _)).mpr
      (by simpa [sq] using hsq.symm)).symm
  have horth : IsOrthInvariantED (Fin e) 3 μ := by
    rw [isOrthInvariantED_iff]
    intro Q
    let Q_lie := orthEuclideanLIE3 Q
    let actS : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := Subtype.map Q_lie fun x hx ↦ by
      rw [mem_sphere_zero_iff_norm, Q_lie.norm_map]; exact mem_sphere_zero_iff_norm.mp hx
    let actN : (Fin e → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
        (Fin e → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      fun x i ↦ actS (x i)
    have hactS_cont : Continuous actS :=
      Continuous.subtype_mk (Q_lie.continuous.comp continuous_subtype_val) _
    have hactN_cont : Continuous actN := continuous_pi fun i ↦ hactS_cont.comp (continuous_apply i)
    have hcomm : (orthAct (Fin e) Q : ED (Fin e) 3 → ED (Fin e) 3) ∘ armToED e =
        armToED e ∘ actN := by
      ext x ⟨k, i⟩
      change (orthAct (Fin e) Q (armToED e x)) (k, i) = (armToED e (actN x)) (k, i)
      rw [← edgeDisp_apply (orthAct (Fin e) Q (armToED e x)) i k, edgeDisp_orthAct,
        ← edgeDisp_apply (armToED e (actN x)) i k, edgeDisp_armToED, edgeDisp_armToED]
      rfl
    dsimp only [μ]
    rw [sphereIntersectionCycleMeasure_def,
      Measure.map_bind hk_meas.aemeasurable (orthAct (Fin e) Q).continuous.aemeasurable]
    have hinner : (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        ((rayleighWalkCondMeasure e (u : EuclideanSpace ℝ (Fin 3))).map (armToED e)).map
          (orthAct (Fin e) Q)) =
        fun u ↦ (rayleighWalkCondMeasure e
          ((actS u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
            EuclideanSpace ℝ (Fin 3))).map (armToED e) := by
      funext u
      have hactN_eq : actN = fun x i ↦ ⟨Q_lie (x i), by
          rw [mem_sphere_zero_iff_norm, Q_lie.norm_map]
          exact mem_sphere_zero_iff_norm.mp (x i).2⟩ := rfl
      rw [Measure.map_map (orthAct (Fin e) Q).continuous.measurable
          (continuous_armToED' e).measurable,
        hcomm, ← Measure.map_map (continuous_armToED' e).measurable hactN_cont.measurable,
        hactN_eq, rayleighWalkCondMeasure_orthEquiv e Q_lie (u : EuclideanSpace ℝ (Fin 3))]
      rfl
    change (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).bind
        ((fun u ↦ ((rayleighWalkCondMeasure e (u : EuclideanSpace ℝ (Fin 3))).map (armToED e)).map
          (orthAct (Fin e) Q))) = _
    rw [hinner]
    ext s hs
    have hcomp_meas : Measurable fun u ↦ (rayleighWalkCondMeasure e
        ((actS u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
          EuclideanSpace ℝ (Fin 3))).map (armToED e) :=
      hk_meas.comp hactS_cont.measurable
    rw [Measure.bind_apply hs hcomp_meas.aemeasurable,
      Measure.bind_apply hs hk_meas.aemeasurable]
    calc ∫⁻ u, ((rayleighWalkCondMeasure e (actS u : EuclideanSpace ℝ (Fin 3))).map
            (armToED e)) s ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))
      _ = ∫⁻ v, ((rayleighWalkCondMeasure e (v : EuclideanSpace ℝ (Fin 3))).map (armToED e)) s
            ∂((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).map actS) :=
          (lintegral_map ((Measure.measurable_coe hs).comp hk_meas) hactS_cont.measurable).symm
      _ = ∫⁻ v, ((rayleighWalkCondMeasure e (v : EuclideanSpace ℝ (Fin 3))).map (armToED e)) s
            ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) := by
          rw [Q_lie.map_uniformSphereMeasure]
  have hadm : IsAdmissibleMeasure (Fin e) 3 μ :=
    isAdmissibleMeasure_iff.mpr ⟨inferInstance, by simp, hmoment, horth⟩
  have hid_eq : (idMeasure (cycleGraph e) 3 μ).map (idCycleEquiv e) =
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).map Subtype.val := by
    have hs_cont : Continuous (idCycleEquiv e ∘ projIDSub (cycleGraph e) 3) :=
      (idCycleEquiv e).continuous.comp (projIDSub (cycleGraph e) 3).continuous
    rw [idMeasure_def, Measure.map_map (idCycleEquiv e).continuous.measurable
        (projIDSub (cycleGraph e) 3).continuous.measurable]
    dsimp only [μ]
    rw [sphereIntersectionCycleMeasure_def,
      Measure.map_bind hk_meas.aemeasurable hs_cont.aemeasurable]
    have hinner : (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        ((rayleighWalkCondMeasure e (u : EuclideanSpace ℝ (Fin 3))).map (armToED e)).map
          (idCycleEquiv e ∘ projIDSub (cycleGraph e) 3)) =
        fun (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ↦
          Measure.dirac (u : EuclideanSpace ℝ (Fin 3)) := by
      funext u
      have hu_ball : (u : EuclideanSpace ℝ (Fin 3)) ∈
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (e : ℝ) := by
        rw [mem_closedBall_zero_iff, mem_sphere_zero_iff_norm.mp u.2]
        exact_mod_cast (by omega : 1 ≤ e)
      rw [Measure.map_map hs_cont.measurable (continuous_armToED' e).measurable]
      have hcomp : (idCycleEquiv e ∘ projIDSub (cycleGraph e) 3) ∘ armToED e =
          fun x : Fin e → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
            ∑ i : Fin e, (x i : EuclideanSpace ℝ (Fin 3)) := by
        funext x
        dsimp only [Function.comp_apply]
        rw [idCycleEquiv_projIDSub]
        simp [edgeDisp_armToED]
      rw [hcomp]
      have hsum_arm : Continuous fun x : Fin e →
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
          ∑ i : Fin e, (x i : EuclideanSpace ℝ (Fin 3)) := by fun_prop
      have hprob_u : IsProbabilityMeasure
          (rayleighWalkCondMeasure e (u : EuclideanSpace ℝ (Fin 3))) :=
        isProbabilityMeasure_rayleighWalkCondMeasure e _
      have hprob_map : IsProbabilityMeasure
          ((rayleighWalkCondMeasure e (u : EuclideanSpace ℝ (Fin 3))).map
            fun x ↦ ∑ i : Fin e, (x i : EuclideanSpace ℝ (Fin 3))) :=
        (Measure.isProbabilityMeasure_map_iff hsum_arm.aemeasurable).mpr hprob_u
      refine eq_dirac_of_singleton_eq_one _ ?_
      rw [Measure.map_apply hsum_arm.measurable (measurableSet_singleton _)]
      have hcompl0 := rayleighWalkCondMeasure_compl_fiber_eq_zero_of_mem_closedBall he hu_ball
      have hset : (fun x : Fin e → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
          ∑ i, (x i : EuclideanSpace ℝ (Fin 3))) ⁻¹' {(u : EuclideanSpace ℝ (Fin 3))} =
          ((fun x : Fin e → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
            ∑ i, (x i : EuclideanSpace ℝ (Fin 3))) ⁻¹' {(u : EuclideanSpace ℝ (Fin 3))})ᶜᶜ := by
        simp
      have hmeas_fib : MeasurableSet ((fun x : Fin e →
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
          ∑ i, (x i : EuclideanSpace ℝ (Fin 3))) ⁻¹' {(u : EuclideanSpace ℝ (Fin 3))})ᶜ :=
        (measurableSet_singleton _).preimage hsum_arm.measurable |>.compl
      rw [hset, measure_compl hmeas_fib (measure_ne_top _ _), hcompl0, measure_univ, tsub_zero]
    change (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).bind
        (fun u ↦ ((rayleighWalkCondMeasure e (u : EuclideanSpace ℝ (Fin 3))).map (armToED e)).map
          (idCycleEquiv e ∘ projIDSub (cycleGraph e) 3)) = _
    rw [hinner]
    ext s hs
    have hdir_meas : Measurable fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        Measure.dirac (u : EuclideanSpace ℝ (Fin 3)) :=
      Measure.measurable_dirac.comp continuous_subtype_val.measurable
    rw [Measure.bind_apply hs hdir_meas.aemeasurable,
      Measure.map_apply continuous_subtype_val.measurable hs]
    simp_rw [Measure.dirac_apply' _ hs]
    rw [← lintegral_indicator_one (hs.preimage continuous_subtype_val.measurable)]
    refine lintegral_congr fun u ↦ ?_
    by_cases hu : (u : EuclideanSpace ℝ (Fin 3)) ∈ s <;> simp [hu]
  have hnot_compat : ¬ IsGraphCompatible (cycleGraph e) 3 μ := by
    intro hcompat
    rw [isGraphCompatible_iff] at hcompat
    obtain ⟨-, r, hr_pos, hsupp, -⟩ := hcompat
    let r₀ : ℝ := min r (Real.sqrt (e : ℝ))⁻¹
    have hr₀_pos : 0 < r₀ :=
      lt_min hr_pos (inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos e))))
    have h0_mem : (0 : ID (cycleGraph e) 3) ∈ (idMeasure (cycleGraph e) 3 μ).support :=
      hsupp (Metric.mem_ball_self hr_pos)
    have hball_pos : 0 < idMeasure (cycleGraph e) 3 μ (Metric.ball (0 : ID (cycleGraph e) 3) r₀) :=
      (Measure.mem_support_iff_forall 0).mp h0_mem _
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀_pos))
    have hsub : projIDSub (cycleGraph e) 3 ⁻¹' Metric.ball (0 : ID (cycleGraph e) 3) r₀ ⊆ Aᶜ := by
      intro W hW hWA
      rw [Set.mem_preimage, Metric.mem_ball, dist_zero_right] at hW
      have hnorm : Real.sqrt (e : ℝ) * ‖projIDSub (cycleGraph e) 3 W‖ = 1 := by
        rw [← norm_idCycleEquiv, idCycleEquiv_projIDSub]
        exact hWA.1
      have hge : (Real.sqrt (e : ℝ))⁻¹ ≤ ‖projIDSub (cycleGraph e) 3 W‖ := by
        rw [eq_inv_of_mul_eq_one_right hnorm]
      have : (Real.sqrt (e : ℝ))⁻¹ < r₀ := hge.trans_lt hW
      linarith [min_le_right r (Real.sqrt (e : ℝ))⁻¹]
    rw [idMeasure_def, Measure.map_apply (projIDSub (cycleGraph e) 3).continuous.measurable
      Metric.isOpen_ball.measurableSet] at hball_pos
    exact hball_pos.ne' (measure_mono_null hsub hA_compl)
  exact ⟨hprob, hadm, hA_compl, hid_eq, hnot_compat⟩

end SphereIntersectionCycle

/-! ### 5. Erratum in `\label{lem:decompositions push forward}` (Merely Borel `g`) -/

section TjurPushforwardErratum

open scoped CompactlySupported

/-- **Counterexample 5: Erratum in `\label{lem:decompositions push forward}`**
(`general-potentials.tex:854–858`).
For `μ := gaussianReal 0 1` on `ℝ`, the trivial Tjur decomposition along `id : ℝ → ℝ` with fiber
measures `Measure.dirac` fails to push forward to a Tjur decomposition along `Prod.fst : ℝ × ℝ → ℝ`
under the merely Borel measurable (discontinuous) map `g x = (x, Set.indicator {0} 1 x)` (equal to
`(0, 1)` at `x = 0` and `(x, 0)` for `x ≠ 0`), even though `Prod.fst ∘ g = id` and both `id` and
`Prod.fst` are continuous. -/
theorem counterexample_tjurDecomposition_borel_map :
    let μ : Measure ℝ := gaussianReal 0 1
    let g : ℝ → ℝ × ℝ := fun x ↦ (x, Set.indicator ({0} : Set ℝ) (1 : ℝ → ℝ) x)
    Continuous (id : ℝ → ℝ) ∧
      Measurable g ∧
      Continuous (Prod.fst : ℝ × ℝ → ℝ) ∧
      Prod.fst ∘ g = id ∧
      IsProbabilityMeasure μ ∧
      IsTjurDecomposition μ id Set.univ Measure.dirac μ ∧
      ¬ IsTjurDecomposition (μ.map g) Prod.fst Set.univ
        (fun y ↦ (Measure.dirac y).map g) μ := by
  intro μ g
  have hg_meas : Measurable g :=
    measurable_id.prodMk (measurable_const.indicator (measurableSet_singleton (0 : ℝ)))
  have htjur : IsTjurDecomposition μ id Set.univ Measure.dirac μ := by
    rw [isTjurDecomposition_iff]
    refine ⟨fun _ _ ↦ inferInstance, fun f ↦ ?_, fun y _ ↦ ?_, fun f ↦ ?_⟩
    · have heq : (fun y : ℝ ↦ ∫ x, f x ∂Measure.dirac y) = fun y ↦ f y :=
        funext fun y ↦ integral_dirac (f : ℝ → ℝ) y
      rw [heq]
      exact f.continuous.continuousOn
    · simp [Measure.dirac_apply']
    · simp_rw [Set.preimage_id, Measure.restrict_univ, integral_dirac]
  have hnot_tjur :
      ¬ IsTjurDecomposition (μ.map g) Prod.fst Set.univ
        (fun y ↦ (Measure.dirac y).map g) μ := by
    intro h
    let φ : ℝ × ℝ → ℝ := fun p ↦ max (1 - |p.1|) 0 * max (1 - 2 * |p.2 - 1|) 0
    have hφ_cont : Continuous φ := by fun_prop
    have hφ_supp : HasCompactSupport φ := by
      refine HasCompactSupport.of_support_subset_isCompact
        (K := Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (1 / 2 : ℝ) (3 / 2))
        (isCompact_Icc.prod isCompact_Icc) ?_
      intro p hp
      rw [Function.mem_support] at hp
      have h1_pos : 0 < 1 - |p.1| := by
        by_contra hle
        rw [not_lt] at hle
        have : max (1 - |p.1|) 0 = 0 := max_eq_right hle
        exact hp (by simp [φ, this])
      have h2_pos : 0 < 1 - 2 * |p.2 - 1| := by
        by_contra hle
        rw [not_lt] at hle
        have : max (1 - 2 * |p.2 - 1|) 0 = 0 := max_eq_right hle
        exact hp (by simp [φ, this])
      have hp1 : |p.1| < 1 := by linarith
      have hp2 : |p.2 - 1| < 1 / 2 := by linarith
      rw [abs_lt] at hp1 hp2
      exact ⟨⟨hp1.1.le, hp1.2.le⟩, ⟨by linarith, by linarith⟩⟩
    let f : C_c(ℝ × ℝ, ℝ) := ⟨⟨φ, hφ_cont⟩, hφ_supp⟩
    have hcont : Continuous fun y : ℝ ↦ ∫ z, f z ∂((Measure.dirac y).map g) :=
      continuousOn_univ.mp (h.continuousOn_integral f)
    have hval : (fun y : ℝ ↦ ∫ z, f z ∂((Measure.dirac y).map g)) = fun y ↦ f (g y) := by
      ext y
      rw [Measure.map_dirac' hg_meas y, integral_dirac]
    rw [hval] at hcont
    have hf0 : f (g 0) = 1 := by
      change φ (g 0) = 1
      simp [φ, g]
    have hf_ne : ∀ y : ℝ, y ≠ 0 → f (g y) = 0 := fun y hy ↦ by
      change φ (g y) = 0
      simp [φ, g, hy]
    have hnhds : (fun y : ℝ ↦ f (g y)) ⁻¹' Set.Ioi (1 / 2 : ℝ) ∈ 𝓝 (0 : ℝ) := by
      refine hcont.continuousAt.preimage_mem_nhds ?_
      rw [hf0]
      exact isOpen_Ioi.mem_nhds (by norm_num)
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hnhds
    have hmem : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ_pos)]
      linarith
    have hgt : (1 / 2 : ℝ) < f (g (δ / 2)) := hδ_sub hmem
    rw [hf_ne (δ / 2) (half_pos hδ_pos).ne'] at hgt
    linarith
  exact ⟨continuous_id, hg_meas, continuous_fst, rfl, inferInstance, htjur, hnot_tjur⟩

end TjurPushforwardErratum

end Papers.arxiv_2205_09049
