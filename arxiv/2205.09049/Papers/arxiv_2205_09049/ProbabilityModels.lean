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

public import Papers.arxiv_2205_09049.Probability
public import Papers.arxiv_2205_09049.CovarianceTheory
public import PaperLib.Probability.Distributions.RayleighWalk
public import PaperLib.Probability.Distributions.RayleighWalkConditioning
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import PaperLib.Probability.Distributions.RayleighWalkFourier
import PaperLib.Probability.Distributions.RayleighWalkSubmersion
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.SpecialFunctions.Exp.StretchedDecay
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Concrete Probability Models: Independent Potentials, Gaussian, Boltzmann, and Freely Jointed Rings

Formalizes the concrete edge-displacement probability models of Section 3 (from
`\label{cor:compatibility for joint distributions}` through
`\label{cor:freely jointed ring admissible}`, plus the non-compatible admissible example) of
Cantarella, Deguchi, Shonkwiler, and Uehara, *Random graph embeddings with general edge potentials*
(`arXiv:2205.09049v1`), on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers under
standard Lean axioms:

- **Canonical product identification & independent edge laws**: continuous linear equivalence
  `edEquivPi : ED E d ≃L[ℝ] (E → EuclideanSpace ℝ (Fin d))`, Lebesgue measure preservation, and
  `jointEdgeMeasure ρ` with `O(d)`-invariance and product Lebesgue density formula.
- **Joint-distribution compatibility**:
  `compatibility_for_joint_distributions` deriving admissibility, `G`-compatibility, fiber density
  continuity/positivity, and explicit Hausdorff-restricted `condDist` formulas on an open ball
  around `0 ∈ ID G d` from edgewise radial density hypotheses.
- **Gaussian phantom networks**:
  `compatibility_gaussian_phantom` for independent nondegenerate isotropic Gaussians
  `multivariateGaussian 0 (σ e • 1)` (`0 < σ e`), and `compatibility_stdGaussian_phantom` for
  `stdGaussian (ED E d)` (repairing the paper's unguarded "any mean-zero Gaussians", since
  rank-deficient covariances fail Lebesgue density).
- **Boltzmann potentials** (unlabelled corollary, `general-potentials.tex:796–798`):
  `compatibility_boltzmann` for continuous radial energies `f e` with coercive lower growth
  `c * r ^ α - C ≤ f e r` (`0 < α`, `0 < c`, repairing the paper's `O(‖x‖^α)` typo for
  `Ω(‖x‖^α)`).
- **Freely jointed arms & rings**: `freelyJointedArmMeasure`,
  `freelyJointedArmVecMeasure`, `conditional_probability_for_arms`, `armToED`,
  `freelyJointedRingMeasure`, the cycle failure-to-close isomorphism `idCycleEquiv`,
  `freely_jointed_ring_compatible`, and an explicit admissible measure on `cycleGraph e` that is
  not `cycleGraph e`-compatible.

## Main declarations

- `Papers.arxiv_2205_09049.edEquivPi`,
  `Papers.arxiv_2205_09049.measurePreserving_edEquivPi_symm`,
  `Papers.arxiv_2205_09049.jointEdgeMeasure`,
  `Papers.arxiv_2205_09049.isOrthInvariantED_jointEdgeMeasure`,
  `Papers.arxiv_2205_09049.jointEdgeMeasure_eq_withDensity`
- `Papers.arxiv_2205_09049.compatibility_for_joint_distributions`
- `Papers.arxiv_2205_09049.gaussianRadialPDF`,
  `Papers.arxiv_2205_09049.compatibility_gaussian_phantom`,
  `Papers.arxiv_2205_09049.stdGaussian_ed_eq_jointEdgeMeasure`,
  `Papers.arxiv_2205_09049.compatibility_stdGaussian_phantom`
- `Papers.arxiv_2205_09049.boltzmannPartition`, `Papers.arxiv_2205_09049.boltzmannDensity`,
  `Papers.arxiv_2205_09049.boltzmannEdgeMeasure`,
  `Papers.arxiv_2205_09049.compatibility_boltzmann`
- `Papers.arxiv_2205_09049.freelyJointedArmMeasure`,
  `Papers.arxiv_2205_09049.freelyJointedArmVecMeasure`,
  `Papers.arxiv_2205_09049.conditional_probability_for_arms`,
  `Papers.arxiv_2205_09049.armToED`,
  `Papers.arxiv_2205_09049.freelyJointedRingMeasure`,
  `Papers.arxiv_2205_09049.idCycleEquiv`,
  `Papers.arxiv_2205_09049.freely_jointed_ring_compatible`,
  `Papers.arxiv_2205_09049.admissible_not_isGraphCompatible_cycleGraph`

## Source correspondence

Source file: `general-potentials.tex` (`arXiv:2205.09049v1`)

- `\label{cor:compatibility for joint distributions}`: `compatibility_for_joint_distributions`.
- `\label{cor:phantom network theory works}` (repaired): `compatibility_gaussian_phantom`,
  `compatibility_stdGaussian_phantom`.
- Unlabelled Boltzmann potential corollary (`general-potentials.tex:796–798`, repaired):
  `compatibility_boltzmann`.
- `\label{prop:conditional probability for arms}`: `conditional_probability_for_arms`,
  `conditional_probability_for_arms_vec`.
- `\label{cor:freely jointed ring admissible}`: `freely_jointed_ring_compatible`,
  `admissible_not_isGraphCompatible_cycleGraph`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2205_09049

open Filter Function Matrix InnerProductSpace MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators CompactlySupported ENNReal Kronecker RealInnerProductSpace Topology

/-! ### Canonical Euclidean Product Identification and Independent Edge Laws -/

section JointEdgeLaws

private noncomputable def edEquivPiLinear (E : Type*) (d : ℕ) :
    ED E d ≃ₗ[ℝ] (E → EuclideanSpace ℝ (Fin d)) where
  toFun Z e := edgeDisp Z e
  map_add' _ _ := by ext e k; simp
  map_smul' _ _ := by ext e k; simp
  invFun f := WithLp.toLp 2 fun ke : Fin d × E ↦ f ke.2 ke.1
  left_inv _ := by ext ⟨k, e⟩; simp
  right_inv _ := by ext e k; simp

/-- Canonical continuous linear equivalence `ED E d ≃L[ℝ] (E → EuclideanSpace ℝ (Fin d))`
extracting the individual edge displacement vectors `edgeDisp Z e`. (Note that
`E → EuclideanSpace ℝ (Fin d)` carries the sup-norm rather than the `L²` norm, so this is a
`ContinuousLinearEquiv` rather than a `LinearIsometryEquiv`.) -/
noncomputable def edEquivPi (E : Type*) [Fintype E] (d : ℕ) :
    ED E d ≃L[ℝ] (E → EuclideanSpace ℝ (Fin d)) :=
  { edEquivPiLinear E d with
    continuous_toFun := (edEquivPiLinear E d).toLinearMap.continuous_of_finiteDimensional
    continuous_invFun := (edEquivPiLinear E d).symm.toLinearMap.continuous_of_finiteDimensional }

/-- Definitional expansion of `edEquivPi`. -/
theorem edEquivPi_def (E : Type*) [Fintype E] (d : ℕ) (Z : ED E d) :
    edEquivPi E d Z = fun e ↦ edgeDisp Z e := by rfl

@[simp]
theorem edEquivPi_apply (E : Type*) [Fintype E] (d : ℕ) (Z : ED E d) (e : E) :
    edEquivPi E d Z e = edgeDisp Z e := by rfl

@[simp]
theorem edEquivPi_symm_apply (E : Type*) [Fintype E] (d : ℕ)
    (f : E → EuclideanSpace ℝ (Fin d)) (ke : Fin d × E) :
    (edEquivPi E d).symm f ke = f ke.2 ke.1 := by rfl

@[simp]
private lemma edgeDisp_edEquivPi_symm (E : Type*) [Fintype E] (d : ℕ)
    (f : E → EuclideanSpace ℝ (Fin d)) (e : E) :
    edgeDisp ((edEquivPi E d).symm f) e = f e := by
  ext k; simp

/-- `edEquivPi E d` preserves Lebesgue measure `volume` on `ED E d` to the product Lebesgue
measure `Measure.pi (fun _ : E ↦ volume)` on `E → EuclideanSpace ℝ (Fin d)`. -/
theorem measurePreserving_edEquivPi (E : Type*) [Fintype E] (d : ℕ) :
    MeasurePreserving (edEquivPi E d) volume (Measure.pi fun _ : E ↦ volume) := by
  let eIdx : (e : E) × Fin d ≃ Fin d × E :=
    (Equiv.sigmaEquivProd E (Fin d)).trans (Equiv.prodComm E (Fin d))
  have h1 : MeasurePreserving (@WithLp.ofLp 2 (Fin d × E → ℝ)) volume volume :=
    PiLp.volume_preserving_ofLp (Fin d × E)
  have h2 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) eIdx.symm)
      (Measure.pi fun _ : Fin d × E ↦ (volume : Measure ℝ))
      (Measure.pi fun _ : (e : E) × Fin d ↦ (volume : Measure ℝ)) :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ ↦ (volume : Measure ℝ)) eIdx.symm
  have h3 : MeasurePreserving (MeasurableEquiv.piCurry fun (_ : E) (_ : Fin d) ↦ ℝ)
      (Measure.pi fun _ : (e : E) × Fin d ↦ (volume : Measure ℝ))
      (Measure.pi fun _ : E ↦ Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) :=
    TauCeti.measurePreserving_piCurry fun (_ : E) (_ : Fin d) ↦ (volume : Measure ℝ)
  have h4 : MeasurePreserving (fun (g : E → Fin d → ℝ) e ↦ WithLp.toLp 2 (g e))
      (Measure.pi fun _ : E ↦ (volume : Measure (Fin d → ℝ)))
      (Measure.pi fun _ : E ↦ (volume : Measure (EuclideanSpace ℝ (Fin d)))) :=
    MeasureTheory.measurePreserving_pi _ _ fun _ ↦ PiLp.volume_preserving_toLp (Fin d)
  have hcomp := (h4.comp (h3.comp h2)).comp h1
  convert hcomp using 1
  ext Z e k
  simp [edEquivPi_apply, eIdx]
  rfl

/-- Inverse `(edEquivPi E d).symm` preserves the product Lebesgue measure `Measure.pi` to Lebesgue
measure `volume` on `ED E d`. -/
theorem measurePreserving_edEquivPi_symm (E : Type*) [Fintype E] (d : ℕ) :
    MeasurePreserving (edEquivPi E d).symm (Measure.pi fun _ : E ↦ volume) volume := by
  let eME : ED E d ≃ᵐ (E → EuclideanSpace ℝ (Fin d)) :=
    (edEquivPi E d).toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving eME volume (Measure.pi fun _ : E ↦ volume) :=
    measurePreserving_edEquivPi E d
  exact hmp.symm

/-- Joint measure on `ED E d` of independent edge displacement laws `ρ : E → Measure ℝ^d`, defined
as the pushforward of the product measure `Measure.pi ρ` along `(edEquivPi E d).symm`. -/
noncomputable def jointEdgeMeasure {E : Type*} [Fintype E] {d : ℕ}
    (ρ : E → Measure (EuclideanSpace ℝ (Fin d))) : Measure (ED E d) :=
  (Measure.pi ρ).map (edEquivPi E d).symm

/-- Definitional expansion of `jointEdgeMeasure`. -/
theorem jointEdgeMeasure_def {E : Type*} [Fintype E] {d : ℕ}
    (ρ : E → Measure (EuclideanSpace ℝ (Fin d))) :
    jointEdgeMeasure ρ = (Measure.pi ρ).map (edEquivPi E d).symm := by rfl

/-- When each edge marginal `ρ e` is a probability measure, `jointEdgeMeasure ρ` is a probability
measure on `ED E d`. -/
instance isProbabilityMeasure_jointEdgeMeasure {E : Type*} [Fintype E] {d : ℕ}
    (ρ : E → Measure (EuclideanSpace ℝ (Fin d))) [∀ e, IsProbabilityMeasure (ρ e)] :
    IsProbabilityMeasure (jointEdgeMeasure ρ) :=
  (Measure.isProbabilityMeasure_map_iff (edEquivPi E d).symm.continuous.aemeasurable).mpr
    inferInstance

/-- When each edge marginal `ρ e` is a finite measure, `jointEdgeMeasure ρ` is a finite measure on
`ED E d`. -/
instance isFiniteMeasure_jointEdgeMeasure {E : Type*} [Fintype E] {d : ℕ}
    (ρ : E → Measure (EuclideanSpace ℝ (Fin d))) [∀ e, IsFiniteMeasure (ρ e)] :
    IsFiniteMeasure (jointEdgeMeasure ρ) :=
  Measure.isFiniteMeasure_map (Measure.pi ρ) (edEquivPi E d).symm

private noncomputable def orthEuclideanLIE {d : ℕ} (Q : Matrix.orthogonalGroup (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
  let M : Matrix (Fin d) (Fin d) ℝ := (Q : Matrix (Fin d) (Fin d) ℝ)
  have hQT_Q : Mᵀ * M = 1 := by
    simpa [M, Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp Q.2
  have hQ_QT : M * Mᵀ = 1 := by
    simpa [M, Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp Q.2
  { toLinearEquiv :=
      LinearEquiv.ofLinearMap M.toEuclideanLin Mᵀ.toEuclideanLin
        (by rw [← Matrix.toLpLin_mul_same, hQ_QT, Matrix.toLpLin_one])
        (by rw [← Matrix.toLpLin_mul_same, hQT_Q, Matrix.toLpLin_one])
    norm_map' := fun x ↦ by
      change ‖M.toEuclideanLin x‖ = ‖x‖
      rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]; congr 1
      have hquad := Matrix.inner_toEuclideanLin_toEuclideanLin M 1 x
      rw [Matrix.toLpLin_one, LinearMap.id_apply] at hquad
      have hunit : Mᴴ * 1 * M = 1 := by
        rw [Matrix.mul_one, Matrix.conjTranspose_eq_transpose_of_trivial, hQT_Q]
      rw [hquad, hunit, Matrix.toLpLin_one, LinearMap.id_apply] }

private lemma orthEuclideanLIE_apply {d : ℕ} (Q : Matrix.orthogonalGroup (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    orthEuclideanLIE Q x = Matrix.toEuclideanCLM (𝕜 := ℝ) (Q : Matrix (Fin d) (Fin d) ℝ) x := by
  change (Q : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin x = _
  rw [Matrix.toEuclideanCLM_apply]

private lemma map_toEuclideanCLM_withDensity_norm {d : ℕ} (g : ℝ → ℝ)
    (Q : Matrix.orthogonalGroup (Fin d) ℝ) :
    (volume.withDensity fun x : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal (g ‖x‖)).map
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (Q : Matrix (Fin d) (Fin d) ℝ)) =
      volume.withDensity fun x : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal (g ‖x‖) := by
  let eQ := orthEuclideanLIE Q
  have heq : (Matrix.toEuclideanCLM (𝕜 := ℝ) (Q : Matrix (Fin d) (Fin d) ℝ) :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) = eQ :=
    funext fun x ↦ (orthEuclideanLIE_apply Q x).symm
  rw [heq, ← LinearIsometryEquiv.coe_toMeasurableEquiv,
    eQ.toMeasurableEquiv.map_withDensity volume _, LinearIsometryEquiv.coe_toMeasurableEquiv,
    eQ.measurePreserving.map_eq]
  congr 1
  ext x
  simp

/-- If every edge marginal `ρ e` is `O(d)`-invariant and `σ`-finite, then `jointEdgeMeasure ρ` is
`O(d)`-invariant on `ED E d`. -/
theorem isOrthInvariantED_jointEdgeMeasure {E : Type*} [Fintype E] [DecidableEq E] {d : ℕ}
    {ρ : E → Measure (EuclideanSpace ℝ (Fin d))} [∀ e, SigmaFinite (ρ e)]
    (horth : ∀ e (Q : Matrix.orthogonalGroup (Fin d) ℝ),
      (ρ e).map (Matrix.toEuclideanCLM (𝕜 := ℝ) (Q : Matrix (Fin d) (Fin d) ℝ)) = ρ e) :
    IsOrthInvariantED E d (jointEdgeMeasure ρ) := by
  rw [isOrthInvariantED_iff]
  intro Q
  let qMap : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) (Q : Matrix (Fin d) (Fin d) ℝ)
  have hq_meas : Measurable qMap :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (Q : Matrix (Fin d) (Fin d) ℝ)).continuous.measurable
  have hcomm : (orthAct E Q : ED E d → ED E d) ∘ (edEquivPi E d).symm =
      (edEquivPi E d).symm ∘ (fun f e ↦ qMap (f e)) := by
    ext f ⟨k, e⟩
    change (orthAct E Q ((edEquivPi E d).symm f)) (k, e) = qMap (f e) k
    rw [← edgeDisp_apply (orthAct E Q ((edEquivPi E d).symm f)) e k, edgeDisp_orthAct]
    simp [qMap, Matrix.toEuclideanCLM_apply]
  have hpi_meas : Measurable (fun f : E → EuclideanSpace ℝ (Fin d) ↦ fun e ↦ qMap (f e)) :=
    measurable_pi_iff.mpr fun e ↦ hq_meas.comp (measurable_pi_apply e)
  have hsf : ∀ e, SigmaFinite ((ρ e).map qMap) := fun e ↦ (horth e Q).symm ▸ inferInstance
  rw [jointEdgeMeasure_def,
    Measure.map_map (orthAct E Q).continuous.measurable (edEquivPi E d).symm.continuous.measurable,
    hcomm, ← Measure.map_map (edEquivPi E d).symm.continuous.measurable hpi_meas,
    Measure.pi_map_pi fun e ↦ hq_meas.aemeasurable]
  congr 2
  funext e
  exact horth e Q

/-- If each `σ`-finite edge marginal `ρ e` has Lebesgue density `x ↦ p e ‖x‖`, then
`jointEdgeMeasure ρ` has Lebesgue density `Z ↦ ∏ e, p e ‖edgeDisp Z e‖` on `ED E d`. -/
theorem jointEdgeMeasure_eq_withDensity {E : Type*} [Fintype E] {d : ℕ}
    {ρ : E → Measure (EuclideanSpace ℝ (Fin d))} [∀ e, SigmaFinite (ρ e)]
    {p : E → ℝ → ℝ}
    (hp_meas : ∀ e, Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ p e ‖x‖)
    (hp_nonneg : ∀ e (x : EuclideanSpace ℝ (Fin d)), 0 ≤ p e ‖x‖)
    (hρ : ∀ e, ρ e = volume.withDensity fun x ↦ ENNReal.ofReal (p e ‖x‖)) :
    jointEdgeMeasure ρ =
      volume.withDensity fun Z : ED E d ↦ ENNReal.ofReal (∏ e : E, p e ‖edgeDisp Z e‖) := by
  have hsf : ∀ e, SigmaFinite
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).withDensity
        fun x ↦ ENNReal.ofReal (p e ‖x‖)) := fun e ↦ (hρ e) ▸ inferInstance
  let eME : ED E d ≃ᵐ (E → EuclideanSpace ℝ (Fin d)) :=
    (edEquivPi E d).toHomeomorph.toMeasurableEquiv
  have heME_symm : (eME.symm : (E → EuclideanSpace ℝ (Fin d)) → ED E d) = (edEquivPi E d).symm :=
    rfl
  rw [jointEdgeMeasure_def, funext hρ,
    TauCeti.pi_withDensity (fun _ : E ↦ (volume : Measure (EuclideanSpace ℝ (Fin d))))
      fun e ↦ (hp_meas e).ennreal_ofReal,
    ← heME_symm, eME.symm.map_withDensity (Measure.pi fun _ : E ↦ volume) _,
    heME_symm, (measurePreserving_edEquivPi_symm E d).map_eq]
  congr 1
  ext Z
  have hZ : ∀ e : E, eME.symm.symm Z e = edgeDisp Z e := fun _ ↦ rfl
  simp_rw [hZ]
  rw [← ENNReal.ofReal_prod_of_nonneg fun e _ ↦ hp_nonneg e (edgeDisp Z e)]

end JointEdgeLaws

/-! ### Compatibility for Independent Radial Edge Distributions -/

section CompatibilityJoint

private lemma norm_edgeDisp_le {E : Type*} [Fintype E] {d : ℕ} (Z : ED E d) (e : E) :
    ‖edgeDisp Z e‖ ≤ ‖Z‖ := by
  have hsq : ‖edgeDisp Z e‖ ^ 2 ≤ ‖Z‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
    simp_rw [edgeDisp_apply]
    exact Finset.sum_le_sum fun k _ ↦
      Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖Z (k, j)‖) (Finset.mem_univ e)
  nlinarith [norm_nonneg (edgeDisp Z e), norm_nonneg Z]

private lemma norm_sq_eq_sum_norm_edgeDisp_sq {E : Type*} [Fintype E] {d : ℕ} (Z : ED E d) :
    ‖Z‖ ^ 2 = ∑ e : E, ‖edgeDisp Z e‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [PiLp.norm_sq_eq_of_L2]
  simp_rw [edgeDisp_apply]

private lemma exists_max_edgeDisp_bound {E : Type*} [Fintype E] [Nonempty E] {d : ℕ}
    (Z : ED E d) :
    ∃ e₀ : E, ‖Z‖ / Real.sqrt (Fintype.card E : ℝ) ≤ ‖edgeDisp Z e₀‖ ∧
      ∀ e : E, ‖edgeDisp Z e‖ ≤ ‖edgeDisp Z e₀‖ := by
  obtain ⟨e₀, -, he₀⟩ :=
    Finset.exists_max_image Finset.univ (fun e : E ↦ ‖edgeDisp Z e‖) Finset.univ_nonempty
  refine ⟨e₀, ?_, fun e ↦ he₀ e (Finset.mem_univ e)⟩
  have hE_pos : (0 : ℝ) < (Fintype.card E : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsq : ‖Z‖ ^ 2 ≤ (Fintype.card E : ℝ) * ‖edgeDisp Z e₀‖ ^ 2 := by
    calc ‖Z‖ ^ 2
      _ = ∑ e : E, ‖edgeDisp Z e‖ ^ 2 := norm_sq_eq_sum_norm_edgeDisp_sq Z
      _ ≤ ∑ _ : E, ‖edgeDisp Z e₀‖ ^ 2 := Finset.sum_le_sum fun e _ ↦
          pow_le_pow_left₀ (norm_nonneg _) (he₀ e (Finset.mem_univ e)) 2
      _ = (Fintype.card E : ℝ) * ‖edgeDisp Z e₀‖ ^ 2 := by simp
  have hdiv : (‖Z‖ / Real.sqrt (Fintype.card E : ℝ)) ^ 2 ≤ ‖edgeDisp Z e₀‖ ^ 2 := by
    rw [div_pow, Real.sq_sqrt hE_pos.le, div_le_iff₀ hE_pos]
    simpa [mul_comm] using hsq
  exact (sq_le_sq₀ (div_nonneg (norm_nonneg Z) (Real.sqrt_nonneg (Fintype.card E : ℝ)))
    (norm_nonneg (edgeDisp Z e₀))).mp hdiv

private lemma projIDSub_image_ball_eq {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) (d : ℕ) {δ : ℝ} :
    projIDSub G d '' Metric.ball (0 : ED E d) δ = Metric.ball (0 : ID G d) δ := by
  ext W
  simp only [Set.mem_image, Metric.mem_ball, dist_zero_right]
  constructor
  · rintro ⟨Z, hZ, rfl⟩
    have hnorm : ‖projIDSub G d Z‖ ≤ ‖Z‖ := by
      change ‖(projIDSub G d Z : ED E d)‖ ≤ ‖Z‖
      rw [coe_projIDSub_apply, projID_def]
      exact Submodule.norm_starProjection_apply_le (ID G d) Z
    exact hnorm.trans_lt hZ
  · intro hW
    refine ⟨(W : ED E d), by simpa using hW, ?_⟩
    rw [projIDSub_def]
    exact (ID G d).orthogonalProjectionOnto_mem_subspace_eq_self W

private lemma isLittleO_prod_edgeDisp_of_decay {E : Type*} [Fintype E] {d : ℕ}
    {p : E → ℝ → ℝ}
    (hp_nonneg : ∀ e r, 0 ≤ r → 0 ≤ p e r)
    (hp_bdd : ∀ e, ∃ B, ∀ r, 0 ≤ r → p e r ≤ B)
    (hp_decay : ∀ e (n : ℤ), Asymptotics.IsLittleO Filter.atTop (p e) (fun r : ℝ ↦ r ^ n)) :
    ∀ n : ℤ, Asymptotics.IsLittleO (Filter.comap norm Filter.atTop)
      (fun Z : ED E d ↦ ∏ e : E, p e ‖edgeDisp Z e‖) (fun Z ↦ ‖Z‖ ^ n) := by
  classical
  intro n
  by_cases hEd : IsEmpty (Fin d × E)
  · rw [Asymptotics.isLittleO_iff]
    intro c _
    rw [Filter.eventually_comap, Filter.eventually_atTop]
    refine ⟨1, fun r hr Z hZ ↦ ?_⟩
    have h0 : Z = 0 := Subsingleton.elim Z 0
    subst h0
    simp at hZ
    linarith
  · have hne : Nonempty (Fin d × E) := not_isEmpty_iff.mp hEd
    have hneE : Nonempty E := ⟨hne.some.2⟩
    choose Bf hBf using hp_bdd
    let B : ℝ := max 1 (Finset.univ.sup' Finset.univ_nonempty Bf)
    have hB_ge1 : 1 ≤ B := le_max_left _ _
    have hB_pos : 0 < B := zero_lt_one.trans_le hB_ge1
    have hB_bound : ∀ e r, 0 ≤ r → p e r ≤ B := fun e r hr ↦
      (hBf e r hr).trans ((Finset.le_sup' Bf (Finset.mem_univ e)).trans (le_max_right _ _))
    let sE : ℝ := Real.sqrt (Fintype.card E : ℝ)
    have hsE_pos : 0 < sE := Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
    let K : ℝ := B ^ (Fintype.card E - 1) * max 1 (sE ^ (-n))
    have hK_pos : 0 < K := by positivity
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hcK_pos : 0 < c / K := div_pos hc hK_pos
    have hRe : ∀ e : E, ∃ R : ℝ, ∀ r ≥ R, ‖p e r‖ ≤ (c / K) * ‖r ^ n‖ := fun e ↦ by
      have h := (hp_decay e n).bound hcK_pos
      rwa [Filter.eventually_atTop] at h
    choose Rf hRf using hRe
    let R₀ : ℝ := max 1 (Finset.univ.sup' Finset.univ_nonempty Rf)
    have hR₀_ge1 : 1 ≤ R₀ := le_max_left _ _
    rw [Filter.eventually_comap, Filter.eventually_atTop]
    refine ⟨R₀ * sE, fun r hr Z hZ ↦ ?_⟩
    subst hZ
    have hZ_pos : 0 < ‖Z‖ := lt_of_lt_of_le (mul_pos (zero_lt_one.trans_le hR₀_ge1) hsE_pos) hr
    obtain ⟨e₀, he₀_low, _⟩ := exists_max_edgeDisp_bound Z
    have he₀_ge_R₀ : R₀ ≤ ‖edgeDisp Z e₀‖ := by
      have h1 : R₀ ≤ ‖Z‖ / sE := (le_div_iff₀ hsE_pos).mpr hr
      exact h1.trans he₀_low
    have he₀_ge_Re : Rf e₀ ≤ ‖edgeDisp Z e₀‖ :=
      ((Finset.le_sup' Rf (Finset.mem_univ e₀)).trans (le_max_right _ _)).trans he₀_ge_R₀
    have hp_e₀ : p e₀ ‖edgeDisp Z e₀‖ ≤ (c / K) * ‖edgeDisp Z e₀‖ ^ n := by
      have hbd := hRf e₀ ‖edgeDisp Z e₀‖ he₀_ge_Re
      rwa [Real.norm_of_nonneg (hp_nonneg e₀ _ (norm_nonneg _)),
        Real.norm_of_nonneg (zpow_nonneg (norm_nonneg _) n)] at hbd
    have hprod_rest : ∏ e ∈ Finset.univ.erase e₀, p e ‖edgeDisp Z e‖ ≤
        B ^ (Fintype.card E - 1) := by
      calc ∏ e ∈ Finset.univ.erase e₀, p e ‖edgeDisp Z e‖
        _ ≤ ∏ _ ∈ Finset.univ.erase e₀, B :=
            Finset.prod_le_prod₀ (fun e _ ↦ hp_nonneg e _ (norm_nonneg _))
              fun e _ ↦ hB_bound e _ (norm_nonneg _)
        _ = B ^ (Finset.univ.erase e₀).card := Finset.prod_const _
        _ = B ^ (Fintype.card E - 1) := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ e₀), Finset.card_univ]
    have hpow_bound : ‖edgeDisp Z e₀‖ ^ n ≤ max 1 (sE ^ (-n)) * ‖Z‖ ^ n := by
      by_cases hn : 0 ≤ n
      · lift n to ℕ using hn
        simp only [zpow_natCast]
        have h1 : ‖edgeDisp Z e₀‖ ^ n ≤ ‖Z‖ ^ n :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_edgeDisp_le Z e₀) n
        calc ‖edgeDisp Z e₀‖ ^ n
          _ = 1 * ‖edgeDisp Z e₀‖ ^ n := (one_mul _).symm
          _ ≤ max 1 (sE ^ (-(n : ℤ))) * ‖Z‖ ^ n :=
              mul_le_mul (le_max_left _ _) h1 (by positivity) (by positivity)
      · have hn_lt : n < 0 := not_le.mp hn
        have hn_pos : 0 ≤ -n := by omega
        lift (-n) to ℕ using hn_pos with m hm
        have hm_eq : n = -(m : ℤ) := by omega
        have hpow_neg : ‖edgeDisp Z e₀‖ ^ n = (‖edgeDisp Z e₀‖ ^ m)⁻¹ := by
          rw [hm_eq, _root_.zpow_neg, zpow_natCast]
        have hpow_Z : ‖Z‖ ^ n = (‖Z‖ ^ m)⁻¹ := by
          rw [hm_eq, _root_.zpow_neg, zpow_natCast]
        rw [hpow_neg, hpow_Z]
        have hle : (‖edgeDisp Z e₀‖ ^ m)⁻¹ ≤ ((‖Z‖ / sE) ^ m)⁻¹ :=
          inv_anti₀ (pow_pos (div_pos hZ_pos hsE_pos) m)
            (pow_le_pow_left₀ (div_nonneg hZ_pos.le hsE_pos.le) he₀_low m)
        have hinv_eq : ((‖Z‖ / sE) ^ m)⁻¹ = sE ^ m * (‖Z‖ ^ m)⁻¹ := by
          rw [div_pow, inv_div, div_eq_mul_inv]
        calc (‖edgeDisp Z e₀‖ ^ m)⁻¹
          _ ≤ sE ^ m * (‖Z‖ ^ m)⁻¹ := hinv_eq ▸ hle
          _ ≤ max 1 (sE ^ m) * (‖Z‖ ^ m)⁻¹ :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    have hp_joint_nn : 0 ≤ ∏ e : E, p e ‖edgeDisp Z e‖ :=
      Finset.prod_nonneg fun e _ ↦ hp_nonneg e _ (norm_nonneg _)
    rw [Real.norm_of_nonneg hp_joint_nn, Real.norm_of_nonneg (zpow_nonneg (norm_nonneg _) n)]
    calc ∏ e : E, p e ‖edgeDisp Z e‖
      _ = p e₀ ‖edgeDisp Z e₀‖ * ∏ e ∈ Finset.univ.erase e₀, p e ‖edgeDisp Z e‖ :=
          (Finset.mul_prod_erase Finset.univ (fun e ↦ p e ‖edgeDisp Z e‖)
            (Finset.mem_univ e₀)).symm
      _ ≤ ((c / K) * ‖edgeDisp Z e₀‖ ^ n) * B ^ (Fintype.card E - 1) :=
          mul_le_mul hp_e₀ hprod_rest (Finset.prod_nonneg fun e _ ↦ hp_nonneg e _ (norm_nonneg _))
            (by positivity)
      _ ≤ ((c / K) * (max 1 (sE ^ (-n)) * ‖Z‖ ^ n)) * B ^ (Fintype.card E - 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_bound hcK_pos.le)
            (by positivity)
      _ = c * ‖Z‖ ^ n := by
          dsimp only [K]
          field_simp [hB_pos.ne', (show 0 < max 1 (sE ^ (-n)) by positivity).ne']

/-- **Compatibility for independent radial edge distributions**.
Given a connected multigraph `G`, ambient dimension `d`, and independent probability distributions
`ρ e` on `EuclideanSpace ℝ (Fin d)` with radial Lebesgue densities `p e ‖x‖` that are continuous
on `[0, ∞)`, nonnegative on `[0, ∞)`, bounded on `[0, ∞)`, strictly positive on `[0, δ_e)` for
some `δ_e > 0`, and `o(r^n)` at `+∞` for every `n : ℤ`:
- `μ := jointEdgeMeasure ρ` has Lebesgue density `pJoint Z := ∏ e, p e ‖edgeDisp Z e‖` on `ED E d`;
- `μ` is admissible and `G`-compatible;
- `fiberHausdorffDensity G d pJoint` is continuous and positive on an open ball `Metric.ball 0 δ`;
- `idMeasure G d μ` has Lebesgue density `fiberHausdorffDensity G d pJoint` on `Metric.ball 0 δ`;
- for every `W ∈ Metric.ball 0 δ`, `condDist G d μ W` is the Hausdorff-restricted density measure
  `(fiberHausdorffDensity G d pJoint W)⁻¹ * pJoint(Z)` on `projIDSub G d ⁻¹' {W}`. -/
theorem compatibility_for_joint_distributions {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : DirectedMultigraph V E} (hconn : G.toGraph.Connected) {d : ℕ}
    {p : E → ℝ → ℝ} {ρ : E → Measure (EuclideanSpace ℝ (Fin d))}
    [∀ e, IsProbabilityMeasure (ρ e)]
    (hρ : ∀ e, ρ e = volume.withDensity fun x ↦ ENNReal.ofReal (p e ‖x‖))
    (hp_cont : ∀ e, ContinuousOn (p e) (Set.Ici 0))
    (hp_nonneg : ∀ e r, 0 ≤ r → 0 ≤ p e r)
    (hp_bdd : ∀ e, ∃ B, ∀ r, 0 ≤ r → p e r ≤ B)
    (hp_pos : ∀ e, ∃ δ > 0, ∀ r, 0 ≤ r → r < δ → 0 < p e r)
    (hp_decay : ∀ e (n : ℤ), Asymptotics.IsLittleO Filter.atTop (p e) (fun r : ℝ ↦ r ^ n)) :
    let μ : Measure (ED E d) := jointEdgeMeasure ρ
    let pJoint : ED E d → ℝ := fun Z ↦ ∏ e : E, p e ‖edgeDisp Z e‖
    μ = volume.withDensity (fun Z ↦ ENNReal.ofReal (pJoint Z)) ∧
      IsAdmissibleMeasure E d μ ∧
      IsGraphCompatible G d μ ∧
      ∃ δ : ℝ, 0 < δ ∧
        (ContinuousOn (fiberHausdorffDensity G d pJoint) (Metric.ball (0 : ID G d) δ) ∧
          ∀ W ∈ Metric.ball (0 : ID G d) δ, 0 < fiberHausdorffDensity G d pJoint W) ∧
        (idMeasure G d μ).restrict (Metric.ball (0 : ID G d) δ) =
          (volume.withDensity fun W ↦ ENNReal.ofReal (fiberHausdorffDensity G d pJoint W)).restrict
            (Metric.ball (0 : ID G d) δ) ∧
        ∀ W ∈ Metric.ball (0 : ID G d) δ,
          IsTjurCondProb μ (projIDSub G d) W
            ((μHE[d * (Fintype.card V - 1)].restrict (projIDSub G d ⁻¹' {W})).withDensity
              (fun Z ↦ ENNReal.ofReal ((fiberHausdorffDensity G d pJoint W)⁻¹ * pJoint Z))) ∧
          condDist G d μ W =
            (μHE[d * (Fintype.card V - 1)].restrict (projIDSub G d ⁻¹' {W})).withDensity
              (fun Z ↦ ENNReal.ofReal ((fiberHausdorffDensity G d pJoint W)⁻¹ * pJoint Z)) ∧
          ∀ f : C_c(ED E d, ℝ),
            ∫ Z, f Z ∂condDist G d μ W =
              (fiberHausdorffDensity G d pJoint W)⁻¹ *
                ∫ Z in projIDSub G d ⁻¹' {W}, f Z * pJoint Z ∂μHE[d * (Fintype.card V - 1)] := by
  intro μ pJoint
  have hp_cont_norm : ∀ e, Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ p e ‖x‖ := fun e ↦
    (hp_cont e).comp_continuous continuous_norm fun x ↦ norm_nonneg x
  have hμ_dens : μ = volume.withDensity (fun Z ↦ ENNReal.ofReal (pJoint Z)) :=
    jointEdgeMeasure_eq_withDensity (fun e ↦ (hp_cont_norm e).measurable)
      (fun e x ↦ hp_nonneg e ‖x‖ (norm_nonneg x)) hρ
  have horth : IsOrthInvariantED E d μ := by
    refine isOrthInvariantED_jointEdgeMeasure fun e Q ↦ ?_
    rw [hρ e]
    exact map_toEuclideanCLM_withDensity_norm (p e) Q
  have hpJoint_cont : Continuous pJoint := by
    have hterm : ∀ e : E, Continuous fun Z : ED E d ↦ p e ‖edgeDisp Z e‖ := fun e ↦
      (hp_cont e).comp_continuous
        (continuous_norm.comp ((continuous_apply e).comp (edEquivPi E d).continuous))
        fun Z ↦ norm_nonneg (edgeDisp Z e)
    have hprod : ∀ s : Finset E, Continuous fun Z : ED E d ↦ ∏ e ∈ s, p e ‖edgeDisp Z e‖ := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simpa using continuous_const
      | cons a s ha ih =>
        simpa only [Finset.prod_cons] using (hterm a).fun_mul ih
    exact hprod Finset.univ
  have hpJoint_nn : ∀ Z : ED E d, 0 ≤ pJoint Z := fun Z ↦
    Finset.prod_nonneg fun e _ ↦ hp_nonneg e _ (norm_nonneg _)
  have hpJoint_decay : ∀ n : ℤ, Asymptotics.IsLittleO (Filter.comap norm Filter.atTop) pJoint
      (fun Z ↦ ‖Z‖ ^ n) :=
    isLittleO_prod_edgeDisp_of_decay hp_nonneg hp_bdd hp_decay
  obtain ⟨δ, hδ_pos, hpJoint_pos⟩ : ∃ δ : ℝ, 0 < δ ∧
      ∀ Z ∈ Metric.ball (0 : ED E d) δ, 0 < pJoint Z := by
    by_cases hE : IsEmpty E
    · exact ⟨1, zero_lt_one, fun Z _ ↦ by simp [pJoint]⟩
    · have hne : Nonempty E := not_isEmpty_iff.mp hE
      choose δf hδf_pos hδf_lt using hp_pos
      let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty δf
      have hδ_pos : 0 < δ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun e _ ↦ hδf_pos e
      refine ⟨δ, hδ_pos, fun Z hZ ↦ Finset.prod_pos fun e _ ↦ ?_⟩
      have hlt : ‖edgeDisp Z e‖ < δf e :=
        (norm_edgeDisp_le Z e).trans_lt ((mem_ball_zero_iff.mp hZ).trans_le
          (Finset.inf'_le δf (Finset.mem_univ e)))
      exact hδf_lt e _ (norm_nonneg _) hlt
  have hdis := disintegration_with_density hconn hpJoint_cont hpJoint_nn hμ_dens horth
    Metric.isOpen_ball Metric.isOpen_ball (projIDSub_image_ball_eq G d)
    (Metric.mem_ball_self hδ_pos) hpJoint_pos hpJoint_decay
  exact ⟨hμ_dens, hdis.1, hdis.2.1, δ, hδ_pos, hdis.2.2.1, hdis.2.2.2.1, hdis.2.2.2.2⟩

end CompatibilityJoint

/-! ### Gaussian Phantom Network Compatibility -/

section GaussianPhantom

/-- Radial Gaussian Lebesgue density on `ℝ^d` with covariance `σ • 1` (`0 < σ`), evaluated at
radius `r`. -/
noncomputable def gaussianRadialPDF (d : ℕ) (σ r : ℝ) : ℝ :=
  (2 * Real.pi * σ) ^ (-(d : ℝ) / 2) * Real.exp (-r ^ 2 / (2 * σ))

/-- Definitional expansion of `gaussianRadialPDF`. -/
theorem gaussianRadialPDF_def (d : ℕ) (σ r : ℝ) :
    gaussianRadialPDF d σ r = (2 * Real.pi * σ) ^ (-(d : ℝ) / 2) * Real.exp (-r ^ 2 / (2 * σ)) :=
  by rfl

private lemma posDef_smul_one {d : ℕ} {σ : ℝ} (hσ : 0 < σ) :
    (σ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
  Matrix.PosDef.one.smul hσ

private lemma multivariateGaussianPDFReal_zero_smul_one {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (x : EuclideanSpace ℝ (Fin d)) :
    TauCeti.Probability.multivariateGaussianPDFReal 0 (σ • (1 : Matrix (Fin d) (Fin d) ℝ)) x =
      gaussianRadialPDF d σ ‖x‖ := by
  let S : Matrix (Fin d) (Fin d) ℝ := σ • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hS_det : S.det = σ ^ d := by
    simp [S, Fintype.card_fin]
  have hmul : S * (σ⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) = 1 := by
    simp [S, hσ.ne']
  have hS_inv : S⁻¹ = σ⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := Matrix.inv_eq_right_inv hmul
  have hS_inner : ⟪x, S⁻¹.toEuclideanLin x⟫_ℝ = σ⁻¹ * ‖x‖ ^ 2 := by
    rw [hS_inv, map_smul, Matrix.toLpLin_one, LinearMap.smul_apply, LinearMap.id_apply,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  rw [gaussianRadialPDF_def, sub_zero, Fintype.card_fin]
  change (2 * Real.pi) ^ (-(d : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
      Real.exp (-⟪x, S⁻¹.toEuclideanLin x⟫_ℝ / 2) =
    (2 * Real.pi * σ) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (2 * σ))
  rw [hS_det, hS_inner]
  have hpow : (2 * Real.pi) ^ (-(d : ℝ) / 2) * (σ ^ d) ^ (-(1 : ℝ) / 2) =
      (2 * Real.pi * σ) ^ (-(d : ℝ) / 2) := by
    rw [← Real.rpow_natCast σ d, ← Real.rpow_mul hσ.le,
      show (d : ℝ) * (-(1 : ℝ) / 2) = -(d : ℝ) / 2 by ring,
      ← Real.mul_rpow (by positivity) hσ.le]
  rw [hpow]
  congr 2
  ring

/-- **Gaussian phantom network compatibility** (`\label{cor:phantom network theory works}`,
repaired). For independent nondegenerate isotropic mean-zero Gaussians
`ρ e := multivariateGaussian 0 (σ e • 1)` with `0 < σ e` on every edge, `μ := jointEdgeMeasure ρ`
is admissible and `G`-compatible on every connected multigraph `G` and ambient dimension `d`. -/
theorem compatibility_gaussian_phantom {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : DirectedMultigraph V E} (hconn : G.toGraph.Connected) (d : ℕ)
    {σ : E → ℝ} (hσ : ∀ e, 0 < σ e) :
    let ρ : E → Measure (EuclideanSpace ℝ (Fin d)) :=
      fun e ↦ multivariateGaussian 0 (σ e • (1 : Matrix (Fin d) (Fin d) ℝ))
    let μ : Measure (ED E d) := jointEdgeMeasure ρ
    IsAdmissibleMeasure E d μ ∧ IsGraphCompatible G d μ := by
  intro ρ μ
  have hρ_prob : ∀ e, IsProbabilityMeasure (ρ e) := fun e ↦ inferInstance
  have hρ_dens : ∀ e, ρ e =
      volume.withDensity fun x ↦ ENNReal.ofReal (gaussianRadialPDF d (σ e) ‖x‖) := fun e ↦ by
    rw [show ρ e = multivariateGaussian 0 (σ e • (1 : Matrix (Fin d) (Fin d) ℝ)) from rfl,
      TauCeti.Probability.multivariateGaussian_eq_withDensity (posDef_smul_one (hσ e)) 0]
    congr 1
    ext x
    rw [TauCeti.Probability.multivariateGaussianPDF_def]
    dsimp only
    rw [multivariateGaussianPDFReal_zero_smul_one (hσ e) x]
  have hp_cont : ∀ e, ContinuousOn (gaussianRadialPDF d (σ e)) (Set.Ici 0) := fun e ↦
    (continuous_const.mul
      (Real.continuous_exp.comp (((continuous_pow 2).neg).div_const (2 * σ e)))).continuousOn
  have hp_nonneg : ∀ e r, 0 ≤ r → 0 ≤ gaussianRadialPDF d (σ e) r := fun e r _ ↦ by
    have hσe := hσ e
    dsimp only [gaussianRadialPDF]
    positivity
  have hp_bdd : ∀ e, ∃ B, ∀ r, 0 ≤ r → gaussianRadialPDF d (σ e) r ≤ B := fun e ↦ by
    refine ⟨(2 * Real.pi * σ e) ^ (-(d : ℝ) / 2), fun r _ ↦ ?_⟩
    dsimp only [gaussianRadialPDF]
    have hσe := hσ e
    have hexp : Real.exp (-r ^ 2 / (2 * σ e)) ≤ 1 := Real.exp_le_one_iff.mpr <|
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg r)) (by positivity)
    exact mul_le_of_le_one_right (Real.rpow_nonneg (by positivity) _) hexp
  have hp_pos : ∀ e, ∃ δ > 0, ∀ r, 0 ≤ r → r < δ → 0 < gaussianRadialPDF d (σ e) r :=
    fun e ↦ ⟨1, zero_lt_one, fun r _ _ ↦ by
      have hσe := hσ e
      dsimp only [gaussianRadialPDF]; positivity⟩
  have hp_decay : ∀ e (n : ℤ),
      Asymptotics.IsLittleO Filter.atTop (gaussianRadialPDF d (σ e)) (fun r : ℝ ↦ r ^ n) := by
    intro e n
    have hc : 0 < (2 * σ e)⁻¹ := inv_pos.mpr (mul_pos zero_lt_two (hσ e))
    have h0 := TauCeti.isLittleO_exp_neg_mul_rpow_rpow_atTop hc zero_lt_two (n : ℝ)
    have h1 := h0.const_mul_left ((2 * Real.pi * σ e) ^ (-(d : ℝ) / 2))
    refine h1.congr' ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
      dsimp only [gaussianRadialPDF]
      rw [Real.rpow_two]
      congr 2
      ring
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
      exact Real.rpow_intCast r n
  have hcomp := compatibility_for_joint_distributions hconn hρ_dens hp_cont hp_nonneg hp_bdd
    hp_pos hp_decay
  exact ⟨hcomp.2.1, hcomp.2.2.1⟩

/-- The standard Gaussian measure `stdGaussian (ED E d)` equals the joint edge measure of
independent standard Gaussians `stdGaussian (EuclideanSpace ℝ (Fin d))`. -/
theorem stdGaussian_ed_eq_jointEdgeMeasure (E : Type*) [Fintype E] (d : ℕ) :
    stdGaussian (ED E d) =
      jointEdgeMeasure (fun _ : E ↦ stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have hprob : ∀ _ : E, IsProbabilityMeasure (stdGaussian (EuclideanSpace ℝ (Fin d))) := fun _ ↦
    inferInstance
  have hstd_e : ∀ _ : E, stdGaussian (EuclideanSpace ℝ (Fin d)) =
      volume.withDensity fun x ↦ ENNReal.ofReal (gaussianRadialPDF d 1 ‖x‖) := fun _ ↦ by
    rw [TauCeti.Probability.stdGaussian_eq_withDensity]
    congr 1
    ext x
    simp [gaussianRadialPDF_def, Fintype.card_fin]
  have hjoint := jointEdgeMeasure_eq_withDensity
    (ρ := fun _ : E ↦ stdGaussian (EuclideanSpace ℝ (Fin d)))
    (p := fun _ r ↦ gaussianRadialPDF d 1 r)
    (fun _ ↦ ((continuous_const.mul
      (Real.continuous_exp.comp (((continuous_pow 2).neg).div_const (2 * 1)))).comp
      continuous_norm).measurable)
    (fun _ x ↦ by dsimp only [gaussianRadialPDF]; positivity)
    hstd_e
  rw [hjoint, TauCeti.Probability.stdGaussian_eq_withDensity]
  congr 1
  ext Z
  congr 1
  simp only [gaussianRadialPDF_def, mul_one, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum]
  have hpow : ((2 * Real.pi) ^ (-(d : ℝ) / 2)) ^ Fintype.card E =
      (2 * Real.pi) ^ (-((d : ℝ) * (Fintype.card E : ℝ)) / 2) := by
    rw [← Real.rpow_natCast _ (Fintype.card E), ← Real.rpow_mul (by positivity)]
    congr 1
    ring
  have hsum : (∑ e : E, -‖edgeDisp Z e‖ ^ 2 / 2) = -‖Z‖ ^ 2 / 2 := by
    simp_rw [neg_div, Finset.sum_neg_distrib, ← Finset.sum_div,
      ← norm_sq_eq_sum_norm_edgeDisp_sq Z]
  rw [hpow, hsum]

/-- `stdGaussian (ED E d)` is admissible and `G`-compatible for every connected multigraph `G`
and ambient dimension `d`. -/
theorem compatibility_stdGaussian_phantom {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : DirectedMultigraph V E} (hconn : G.toGraph.Connected) (d : ℕ) :
    IsAdmissibleMeasure E d (stdGaussian (ED E d)) ∧
      IsGraphCompatible G d (stdGaussian (ED E d)) := by
  have hcomp :=
    compatibility_gaussian_phantom hconn d (σ := fun _ : E ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)
  simp_rw [one_smul, multivariateGaussian_zero_one] at hcomp
  rwa [stdGaussian_ed_eq_jointEdgeMeasure]

end GaussianPhantom

/-! ### Boltzmann Potential Compatibility -/

section BoltzmannPotentials

/-- Partition function `Z_e = ∫ exp(-f_e(‖x‖)) dx` on `EuclideanSpace ℝ (Fin d)` for a radial
energy function `f : ℝ → ℝ`. -/
noncomputable def boltzmannPartition (d : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin d), Real.exp (-f ‖x‖) ∂volume

/-- Definitional expansion of `boltzmannPartition`. -/
theorem boltzmannPartition_def (d : ℕ) (f : ℝ → ℝ) :
    boltzmannPartition d f = ∫ x : EuclideanSpace ℝ (Fin d), Real.exp (-f ‖x‖) ∂volume := by rfl

/-- Normalized Boltzmann radial density `(boltzmannPartition d f)⁻¹ * exp (-f r)`. -/
noncomputable def boltzmannDensity (d : ℕ) (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  (boltzmannPartition d f)⁻¹ * Real.exp (-f r)

/-- Definitional expansion of `boltzmannDensity`. -/
theorem boltzmannDensity_def (d : ℕ) (f : ℝ → ℝ) (r : ℝ) :
    boltzmannDensity d f r = (boltzmannPartition d f)⁻¹ * Real.exp (-f r) := by rfl

/-- Joint edge-displacement Boltzmann measure on `ED E d` induced by edge energies
`f : E → ℝ → ℝ`. -/
noncomputable def boltzmannEdgeMeasure {E : Type*} [Fintype E] (d : ℕ) (f : E → ℝ → ℝ) :
    Measure (ED E d) :=
  jointEdgeMeasure fun e ↦ volume.withDensity fun x : EuclideanSpace ℝ (Fin d) ↦
    ENNReal.ofReal (boltzmannDensity d (f e) ‖x‖)

/-- Definitional expansion of `boltzmannEdgeMeasure`. -/
theorem boltzmannEdgeMeasure_def {E : Type*} [Fintype E] (d : ℕ) (f : E → ℝ → ℝ) :
    boltzmannEdgeMeasure d f =
      jointEdgeMeasure fun e ↦ volume.withDensity fun x : EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (boltzmannDensity d (f e) ‖x‖) := by rfl

private lemma integrable_exp_neg_mul_norm_rpow (d : ℕ) {c α : ℝ} (hc : 0 < c) (hα : 0 < α) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-c * ‖x‖ ^ α)) volume := by
  cases d with
  | zero =>
    rw [volume_euclideanSpace_eq_dirac]
    exact integrable_dirac (by simp)
  | succ d' =>
    have hnt : Nontrivial (EuclideanSpace ℝ (Fin (d' + 1))) := inferInstance
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin (d' + 1)) ↦
        Real.exp (-c * ‖x‖ ^ α)) :=
      Real.continuous_exp.comp
        (continuous_const.mul (continuous_norm.rpow_const fun _ ↦ Or.inr hα.le))
    refine ⟨hcont.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have hnorm_eq : (fun x : EuclideanSpace ℝ (Fin (d' + 1)) ↦
        ENNReal.ofReal ‖Real.exp (-c * ‖x‖ ^ α)‖) =
        fun x ↦ ENNReal.ofReal (Real.exp (-c * ‖x‖ ^ α)) := by
      ext x
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [hnorm_eq, TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi
      (hcont.measurable.ennreal_ofReal)]
    have hd' : (-1 : ℝ) < (d' : ℝ) := lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg d')
    have hrad : IntegrableOn (fun r : ℝ ↦ r ^ (d' : ℝ) * Real.exp (-c * r ^ α)) (Set.Ioi 0) :=
      integrableOn_rpow_mul_exp_neg_mul_rpow hd' hα hc
    let Ir : ℝ≥0∞ :=
      ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d' : ℝ) * Real.exp (-c * r ^ α))
    have hIr_lt : Ir < ⊤ := by
      have hfin := hrad.hasFiniteIntegral
      rw [hasFiniteIntegral_iff_norm] at hfin
      have hEq : ∫⁻ r in Set.Ioi (0 : ℝ),
            ENNReal.ofReal ‖r ^ (d' : ℝ) * Real.exp (-c * r ^ α)‖ = Ir := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hr.le _) (Real.exp_pos _).le)]
      rwa [hEq] at hfin
    have hcongr : (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d' + 1))) 1 ↦
        ∫⁻ r in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (r ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d' + 1))) - 1)) *
            ENNReal.ofReal (Real.exp (-c * ‖r • (u : EuclideanSpace ℝ (Fin (d' + 1)))‖ ^ α))) =
        fun _ ↦ Ir := by
      ext u
      refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
      have hr0 : 0 < r := hr
      have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin (d' + 1))) - 1 = d' := by simp
      have hu_norm : ‖(u : EuclideanSpace ℝ (Fin (d' + 1)))‖ = 1 :=
        mem_sphere_zero_iff_norm.mp u.2
      rw [hfinrank, norm_smul, Real.norm_of_nonneg hr0.le, hu_norm, mul_one,
        ← ENNReal.ofReal_mul (pow_nonneg hr0.le _), Real.rpow_natCast]
    rw [hcongr, lintegral_const, TauCeti.toSphere_volume_apply_univ]
    exact ENNReal.mul_lt_top hIr_lt ENNReal.ofReal_lt_top

private lemma integrable_boltzmann_exp (d : ℕ) {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_coercive : ∃ α c C : ℝ, 0 < α ∧ 0 < c ∧ ∀ r ≥ 0, c * r ^ α - C ≤ f r) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-f ‖x‖)) volume := by
  obtain ⟨α, c, C, hα, hc, hbd⟩ := hf_coercive
  refine ((integrable_exp_neg_mul_norm_rpow d hc hα).const_mul (Real.exp C)).mono'
    (Real.continuous_exp.comp (hf_cont.comp continuous_norm).neg).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  have hle : -f ‖x‖ ≤ C + (-c * ‖x‖ ^ α) := by linarith [hbd ‖x‖ (norm_nonneg x)]
  calc Real.exp (-f ‖x‖)
    _ ≤ Real.exp (C + -c * ‖x‖ ^ α) := Real.exp_le_exp.mpr hle
    _ = Real.exp C * Real.exp (-c * ‖x‖ ^ α) := Real.exp_add _ _

/-- Positivity of `boltzmannPartition d f` for continuous coercive energies `f`. -/
theorem boltzmannPartition_pos (d : ℕ) {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_coercive : ∃ α c C : ℝ, 0 < α ∧ 0 < c ∧ ∀ r ≥ 0, c * r ^ α - C ≤ f r) :
    0 < boltzmannPartition d f := by
  have hg_cont : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-f ‖x‖) :=
    Real.continuous_exp.comp (hf_cont.comp continuous_norm).neg
  have hg_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-f ‖x‖)) volume :=
    integrable_boltzmann_exp d hf_cont hf_coercive
  have hg0 : 0 < Real.exp (-f ‖(0 : EuclideanSpace ℝ (Fin d))‖) := Real.exp_pos _
  have hnhds : {x : EuclideanSpace ℝ (Fin d) | Real.exp (-f ‖(0 : EuclideanSpace ℝ (Fin d))‖) / 2 <
      Real.exp (-f ‖x‖)} ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin d)) :=
    hg_cont.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (half_lt_self hg0))
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  have hball_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 δ) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 hδ_pos).ne' measure_ball_lt_top.ne
  have hlower :
      (Real.exp (-f ‖(0 : EuclideanSpace ℝ (Fin d))‖) / 2) *
          (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 δ) ≤
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ, Real.exp (-f ‖x‖) ∂volume := by
    rw [← mul_comm ((volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 δ)),
      ← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_mono_on integrableOn_const hg_int.integrableOn measurableSet_ball
      fun x hx ↦ (hball hx).le
  have hmono :
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ, Real.exp (-f ‖x‖) ∂volume ≤
        boltzmannPartition d f :=
    setIntegral_le_integral hg_int (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
  exact (mul_pos (half_pos hg0) hball_pos).trans_le (hlower.trans hmono)

/-- **Boltzmann potential compatibility** (unlabelled corollary, `general-potentials.tex:796–798`,
repaired). Given a connected multigraph `G`, ambient dimension `d`, and continuous edge energies
`f : E → ℝ → ℝ` with coercive lower growth `c * r ^ α - C ≤ f e r` (`0 < α`, `0 < c`, `r ≥ 0`),
the normalized joint Boltzmann edge-displacement measure `boltzmannEdgeMeasure d f` is
admissible and `G`-compatible. -/
theorem compatibility_boltzmann {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : DirectedMultigraph V E} (hconn : G.toGraph.Connected) (d : ℕ)
    {f : E → ℝ → ℝ} (hf_cont : ∀ e, Continuous (f e))
    (hf_coercive : ∀ e, ∃ α c C : ℝ, 0 < α ∧ 0 < c ∧ ∀ r ≥ 0, c * r ^ α - C ≤ f e r) :
    IsAdmissibleMeasure E d (boltzmannEdgeMeasure d f) ∧
      IsGraphCompatible G d (boltzmannEdgeMeasure d f) := by
  let ρ : E → Measure (EuclideanSpace ℝ (Fin d)) := fun e ↦
    volume.withDensity fun x ↦ ENNReal.ofReal (boltzmannDensity d (f e) ‖x‖)
  have hZ_pos : ∀ e, 0 < boltzmannPartition d (f e) := fun e ↦
    boltzmannPartition_pos d (hf_cont e) (hf_coercive e)
  have hρ_prob : ∀ e, IsProbabilityMeasure (ρ e) := fun e ↦ by
    refine ⟨?_⟩
    have hg_int := integrable_boltzmann_exp d (hf_cont e) (hf_coercive e)
    dsimp only [ρ]
    simp_rw [boltzmannDensity_def]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hg_int.const_mul _)
        (Filter.Eventually.of_forall fun _ ↦
          mul_nonneg (inv_nonneg.mpr (hZ_pos e).le) (Real.exp_pos _).le),
      integral_const_mul, ← boltzmannPartition_def, inv_mul_cancel₀ (hZ_pos e).ne',
      ENNReal.ofReal_one]
  have hp_cont : ∀ e, ContinuousOn (boltzmannDensity d (f e)) (Set.Ici 0) := fun e ↦
    (continuous_const.mul (Real.continuous_exp.comp (hf_cont e).neg)).continuousOn
  have hp_nonneg : ∀ e r, 0 ≤ r → 0 ≤ boltzmannDensity d (f e) r := fun e r _ ↦ by
    dsimp only [boltzmannDensity]
    exact mul_nonneg (inv_nonneg.mpr (hZ_pos e).le) (Real.exp_pos _).le
  have hp_bdd : ∀ e, ∃ B, ∀ r, 0 ≤ r → boltzmannDensity d (f e) r ≤ B := fun e ↦ by
    obtain ⟨α, c, C, _, hc, hbd⟩ := hf_coercive e
    refine ⟨(boltzmannPartition d (f e))⁻¹ * Real.exp C, fun r hr ↦ ?_⟩
    dsimp only [boltzmannDensity]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (hZ_pos e).le)
    have hle : -f e r ≤ C := by
      have hcr : 0 ≤ c * r ^ α := mul_nonneg hc.le (Real.rpow_nonneg hr α)
      linarith [hbd r hr]
    exact Real.exp_le_exp.mpr hle
  have hp_pos : ∀ e, ∃ δ > 0, ∀ r, 0 ≤ r → r < δ → 0 < boltzmannDensity d (f e) r :=
    fun e ↦ ⟨1, zero_lt_one, fun r _ _ ↦ by
      dsimp only [boltzmannDensity]
      exact mul_pos (inv_pos.mpr (hZ_pos e)) (Real.exp_pos _)⟩
  have hp_decay : ∀ e (n : ℤ),
      Asymptotics.IsLittleO Filter.atTop (boltzmannDensity d (f e)) (fun r : ℝ ↦ r ^ n) := by
    intro e n
    obtain ⟨α, c, C, hα, hc, hbd⟩ := hf_coercive e
    have h0 := TauCeti.isLittleO_exp_neg_mul_rpow_rpow_atTop hc hα (n : ℝ)
    have hbig : Asymptotics.IsBigO Filter.atTop (boltzmannDensity d (f e))
        (fun r : ℝ ↦ Real.exp (-c * r ^ α)) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨(boltzmannPartition d (f e))⁻¹ * Real.exp C, ?_⟩
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
      dsimp only [boltzmannDensity]
      rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (hZ_pos e).le) (Real.exp_pos _).le),
        Real.norm_of_nonneg (Real.exp_pos _).le]
      have hle : -f e r ≤ C + (-c * r ^ α) := by linarith [hbd r hr]
      calc (boltzmannPartition d (f e))⁻¹ * Real.exp (-f e r)
        _ ≤ (boltzmannPartition d (f e))⁻¹ * Real.exp (C + -c * r ^ α) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) (inv_nonneg.mpr (hZ_pos e).le)
        _ = (boltzmannPartition d (f e))⁻¹ * Real.exp C * Real.exp (-c * r ^ α) := by
            rw [Real.exp_add]; ring
    exact (hbig.trans_isLittleO h0).congr' EventuallyEq.rfl <| by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
      exact Real.rpow_intCast r n
  have hcomp := compatibility_for_joint_distributions hconn (ρ := ρ) (fun _ ↦ rfl) hp_cont
    hp_nonneg hp_bdd hp_pos hp_decay
  rw [← boltzmannEdgeMeasure_def] at hcomp
  exact ⟨hcomp.2.1, hcomp.2.2.1⟩

end BoltzmannPotentials

/-! ### Freely Jointed Arms and Freely Jointed Rings -/

section FreelyJointedModels

/-- Product of `n` independent uniform probability measures on `S² ⊂ EuclideanSpace ℝ (Fin 3)`
(`(uniformSphereMeasure ℝ³)⊗ⁿ`). -/
noncomputable def freelyJointedArmMeasure (n : ℕ) :
    Measure (Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))

/-- Definitional expansion of `freelyJointedArmMeasure`. -/
theorem freelyJointedArmMeasure_def (n : ℕ) :
    freelyJointedArmMeasure n =
      Measure.pi fun _ : Fin n ↦
        TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) := by rfl

/-- `freelyJointedArmMeasure n` is a probability measure for every `n : ℕ`. -/
instance isProbabilityMeasure_freelyJointedArmMeasure (n : ℕ) :
    IsProbabilityMeasure (freelyJointedArmMeasure n) := by
  dsimp only [freelyJointedArmMeasure]
  infer_instance

/-- Embedded ambient `ℝ^{3n}` law of `freelyJointedArmMeasure n` on
`Fin n → EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def freelyJointedArmVecMeasure (n : ℕ) :
    Measure (Fin n → EuclideanSpace ℝ (Fin 3)) :=
  (freelyJointedArmMeasure n).map (fun x i ↦ (x i : EuclideanSpace ℝ (Fin 3)))

/-- Definitional expansion of `freelyJointedArmVecMeasure`. -/
theorem freelyJointedArmVecMeasure_def (n : ℕ) :
    freelyJointedArmVecMeasure n =
      (freelyJointedArmMeasure n).map (fun x i ↦ (x i : EuclideanSpace ℝ (Fin 3))) := by rfl

/-- `freelyJointedArmVecMeasure n` is a probability measure for every `n : ℕ`. -/
instance isProbabilityMeasure_freelyJointedArmVecMeasure (n : ℕ) :
    IsProbabilityMeasure (freelyJointedArmVecMeasure n) :=
  (Measure.isProbabilityMeasure_map_iff
    (by fun_prop : Continuous fun x : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      fun i ↦ (x i : EuclideanSpace ℝ (Fin 3))).aemeasurable).mpr inferInstance

/-- **Conditional probability for freely jointed arms**
(`\label{prop:conditional probability for arms}`, sphere-product form). For `3 ≤ e`, the
pushforward of `freelyJointedArmMeasure e` under `ftc x = ∑ i, (x i : EuclideanSpace ℝ (Fin 3))`
equals `uniformSphereSumMeasure e` and admits both Rayleigh's `sinc`-integral density
`rayleighWalkIntegralDensity e ‖y‖` and the closed-form alternating factorial density
`rayleighWalkDensity e ‖y‖`, while `rayleighWalkCondMeasure e` forms a continuous Tjur measure
decomposition on `Metric.ball 0 (e : ℝ)` and yields pointwise Tjur conditional probabilities at
every `y` with `‖y‖ < e`. -/
theorem conditional_probability_for_arms {e : ℕ} (he : 3 ≤ e) :
    let ftc : (Fin e → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
        EuclideanSpace ℝ (Fin 3) :=
      fun x ↦ ∑ i, (x i : EuclideanSpace ℝ (Fin 3))
    (freelyJointedArmMeasure e).map ftc = uniformSphereSumMeasure e ∧
      (freelyJointedArmMeasure e).map ftc =
        volume.withDensity (fun y ↦ ENNReal.ofReal (rayleighWalkIntegralDensity e ‖y‖)) ∧
      (freelyJointedArmMeasure e).map ftc =
        volume.withDensity (fun y ↦ ENNReal.ofReal (rayleighWalkDensity e ‖y‖)) ∧
      IsTjurDecomposition (freelyJointedArmMeasure e) ftc
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (e : ℝ))
        (rayleighWalkCondMeasure e) (uniformSphereSumMeasure e) ∧
      ∀ y : EuclideanSpace ℝ (Fin 3), ‖y‖ < (e : ℝ) →
        IsTjurCondProb (freelyJointedArmMeasure e) ftc y (rayleighWalkCondMeasure e y) := by
  intro ftc
  have hpush : (freelyJointedArmMeasure e).map ftc = uniformSphereSumMeasure e := by
    rw [freelyJointedArmMeasure_def, uniformSphereSumMeasure_def]
  have hdec : IsTjurDecomposition (freelyJointedArmMeasure e) ftc
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (e : ℝ))
      (rayleighWalkCondMeasure e) (uniformSphereSumMeasure e) :=
    isTjurDecomposition_rayleighWalkCondMeasure he
  have hftc_cont : Continuous ftc := by fun_prop
  refine ⟨hpush,
    hpush.trans (uniformSphereSumMeasure_eq_withDensity_rayleighWalkIntegralDensity he),
    hpush.trans (uniformSphereSumMeasure_eq_withDensity he), hdec, fun y hy ↦ ?_⟩
  rw [← hpush] at hdec
  exact hdec.isTjurCondProb hftc_cont Metric.isOpen_ball (mem_ball_zero_iff.mpr hy)

/-- **Conditional probability for freely jointed arms** (ambient `Fin e → ℝ³` pushforward form).
Transporting `conditional_probability_for_arms` along the embedding `(S²)ᵉ ↪ (ℝ³)ᵉ` yields the
same `sinc`-integral and alternating factorial pushforward densities, continuous Tjur decomposition,
and pointwise Tjur conditional probabilities for `freelyJointedArmVecMeasure e`. -/
theorem conditional_probability_for_arms_vec {e : ℕ} (he : 3 ≤ e) :
    let emb : (Fin e → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
        (Fin e → EuclideanSpace ℝ (Fin 3)) :=
      fun x i ↦ (x i : EuclideanSpace ℝ (Fin 3))
    let ftcVec : (Fin e → EuclideanSpace ℝ (Fin 3)) → EuclideanSpace ℝ (Fin 3) :=
      fun v ↦ ∑ i, v i
    (freelyJointedArmVecMeasure e).map ftcVec = uniformSphereSumMeasure e ∧
      (freelyJointedArmVecMeasure e).map ftcVec =
        volume.withDensity (fun y ↦ ENNReal.ofReal (rayleighWalkIntegralDensity e ‖y‖)) ∧
      (freelyJointedArmVecMeasure e).map ftcVec =
        volume.withDensity (fun y ↦ ENNReal.ofReal (rayleighWalkDensity e ‖y‖)) ∧
      IsTjurDecomposition (freelyJointedArmVecMeasure e) ftcVec
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (e : ℝ))
        (fun y ↦ (rayleighWalkCondMeasure e y).map emb) (uniformSphereSumMeasure e) ∧
      ∀ y : EuclideanSpace ℝ (Fin 3), ‖y‖ < (e : ℝ) →
        IsTjurCondProb (freelyJointedArmVecMeasure e) ftcVec y
          ((rayleighWalkCondMeasure e y).map emb) := by
  intro emb ftcVec
  have hemb_cont : Continuous emb := by fun_prop
  have hftcVec_cont : Continuous ftcVec := by fun_prop
  have hcomp : ftcVec ∘ emb =
      fun x : Fin e → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        ∑ i, (x i : EuclideanSpace ℝ (Fin 3)) := rfl
  have hpush : (freelyJointedArmVecMeasure e).map ftcVec = uniformSphereSumMeasure e := by
    rw [freelyJointedArmVecMeasure_def,
      Measure.map_map hftcVec_cont.measurable hemb_cont.measurable]
    exact (conditional_probability_for_arms he).1
  have hdec := tjurDecomposition_map hemb_cont hftcVec_cont hcomp Metric.isOpen_ball
    (isTjurDecomposition_rayleighWalkCondMeasure he)
  rw [← freelyJointedArmMeasure_def, ← freelyJointedArmVecMeasure_def] at hdec
  refine ⟨hpush,
    hpush.trans (uniformSphereSumMeasure_eq_withDensity_rayleighWalkIntegralDensity he),
    hpush.trans (uniformSphereSumMeasure_eq_withDensity he), hdec, fun y hy ↦ ?_⟩
  rw [← hpush] at hdec
  exact hdec.isTjurCondProb hftcVec_cont Metric.isOpen_ball (mem_ball_zero_iff.mpr hy)

/-- Continuous embedding of `e` unit-sphere vectors `(S²)ᵉ` into edge-displacement space
`ED (Fin e) 3`. -/
noncomputable def armToED (e : ℕ)
    (x : Fin e → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : ED (Fin e) 3 :=
  (edEquivPi (Fin e) 3).symm (fun i ↦ (x i : EuclideanSpace ℝ (Fin 3)))

/-- Definitional expansion of `armToED`. -/
theorem armToED_def (e : ℕ)
    (x : Fin e → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    armToED e x = (edEquivPi (Fin e) 3).symm (fun i ↦ (x i : EuclideanSpace ℝ (Fin 3))) := by rfl

@[simp]
theorem edgeDisp_armToED (e : ℕ)
    (x : Fin e → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (i : Fin e) :
    edgeDisp (armToED e x) i = (x i : EuclideanSpace ℝ (Fin 3)) := by
  rw [armToED_def, edgeDisp_edEquivPi_symm]

private lemma continuous_armToED (e : ℕ) : Continuous (armToED e) :=
  (edEquivPi (Fin e) 3).symm.continuous.comp (by fun_prop)

/-- Product of `e` uniform area measures on unit spheres `S² ⊂ ℝ³`, realized on `ED (Fin e) 3`. -/
noncomputable def freelyJointedRingMeasure (e : ℕ) : Measure (ED (Fin e) 3) :=
  (freelyJointedArmMeasure e).map (armToED e)

/-- Definitional expansion of `freelyJointedRingMeasure`. -/
theorem freelyJointedRingMeasure_def (e : ℕ) :
    freelyJointedRingMeasure e = (freelyJointedArmMeasure e).map (armToED e) := by rfl

/-- `freelyJointedRingMeasure e` is a probability measure on `ED (Fin e) 3`. -/
instance isProbabilityMeasure_freelyJointedRingMeasure (e : ℕ) :
    IsProbabilityMeasure (freelyJointedRingMeasure e) :=
  (Measure.isProbabilityMeasure_map_iff (continuous_armToED e).aemeasurable).mpr inferInstance

private lemma mem_ID_cycleGraph_inv (e : ℕ) [NeZero e] (y : EuclideanSpace ℝ (Fin 3)) :
    (WithLp.toLp 2 fun ki : Fin 3 × Fin e ↦ (e : ℝ)⁻¹ * y ki.1) ∈ ID (cycleGraph e) 3 := by
  rw [ID_def, Submodule.mem_orthogonal]
  intro Z hZ
  obtain ⟨X, rfl⟩ := LinearMap.mem_range.mp hZ
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  simp only [bdyStar_apply, RCLike.inner_apply, conj_trivial, cycleGraph_tgt, cycleGraph_src,
    mul_sub]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hcyc : ∑ i : Fin e, ((e : ℝ)⁻¹ * y k) * X (k, i + 1) =
      ∑ i : Fin e, ((e : ℝ)⁻¹ * y k) * X (k, i) :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin e))
      (fun i ↦ ((e : ℝ)⁻¹ * y k) * X (k, i))
  rw [Finset.sum_sub_distrib, hcyc, sub_self]

private lemma edgeDisp_cycleGraph_const {e : ℕ} [NeZero e] (W : ID (cycleGraph e) 3)
    (k : Fin 3) (i : Fin e) :
    W.1 (k, i) = (e : ℝ)⁻¹ * ∑ j : Fin e, edgeDisp W.1 j k := by
  have hW_ker : W.1 ∈ LinearMap.ker (bdyStar (cycleGraph e) 3).adjoint :=
    (ID_eq_ker_bdyStar_adjoint (cycleGraph e) 3) ▸ W.2
  have hu_ker : (WithLp.toLp 2 fun j : Fin e ↦ W.1 (k, j)) ∈
      LinearMap.ker (bdy (cycleGraph e)) := by
    rw [LinearMap.mem_ker]
    ext v
    have hb : (bdyStar (cycleGraph e) 3).adjoint W.1 (k, v) = 0 := by
      rw [LinearMap.mem_ker.mp hW_ker]; rfl
    have hadj : (bdyStar (cycleGraph e) 3).adjoint =
        ((1 : Matrix (Fin 3) (Fin 3) ℝ) ⊗ₖ bdyMatrix (cycleGraph e)).toEuclideanLin := by
      rw [bdyStar_eq_kronecker, ← transposeViaStar_eq_adjoint, transposeViaStar_toEuclideanLin,
        ← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_kronecker,
        Matrix.conjTranspose_one, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_transpose]
    rw [hadj] at hb
    rw [bdy_def]
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply] using hb
  rw [ker_bdy_cycleGraph_eq_span_onesVec e, Submodule.mem_span_singleton] at hu_ker
  obtain ⟨c, hc⟩ := hu_ker
  have hentry : ∀ j : Fin e, W.1 (k, j) = c := fun j ↦ by
    have h := congrArg (fun u : EC (Fin e) ↦ u j) hc
    simpa using h.symm
  have hsum : ∑ j : Fin e, edgeDisp W.1 j k = (e : ℝ) * c := by
    simp_rw [edgeDisp_apply, hentry]
    simp [nsmul_eq_mul]
  have he_ne : (e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne e)
  rw [hentry i, hsum, inv_mul_cancel_left₀ he_ne]

private lemma sum_euclideanSpace_apply {ι : Type*} [Fintype ι] {d : ℕ}
    (f : ι → EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    (∑ i : ι, f i) k = ∑ i : ι, f i k := by
  induction (Finset.univ : Finset ι) using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [ih]

private noncomputable def idCycleLinearEquiv (e : ℕ) [NeZero e] :
    ID (cycleGraph e) 3 ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun W := ∑ i : Fin e, edgeDisp W.1 i
  map_add' W₁ W₂ := by ext k; simp [Finset.sum_add_distrib]
  map_smul' c W := by ext k; simp [Finset.smul_sum]
  invFun y := ⟨WithLp.toLp 2 fun ki : Fin 3 × Fin e ↦ (e : ℝ)⁻¹ * y ki.1,
    mem_ID_cycleGraph_inv e y⟩
  left_inv W := by
    ext1
    ext ⟨k, i⟩
    change (e : ℝ)⁻¹ * (∑ j : Fin e, edgeDisp W.1 j) k = W.1 (k, i)
    rw [sum_euclideanSpace_apply]
    exact (edgeDisp_cycleGraph_const W k i).symm
  right_inv y := by
    ext k
    rw [sum_euclideanSpace_apply]
    simp only [edgeDisp_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have he_ne : (e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne e)
    change (e : ℝ) * ((e : ℝ)⁻¹ * y k) = y k
    field_simp [he_ne]

/-- Canonical continuous linear equivalence `ID (cycleGraph e) 3 ≃L[ℝ] EuclideanSpace ℝ (Fin 3)`
sending `W` to its total failure to close `∑ i : Fin e, edgeDisp W.1 i` around the cycle. -/
noncomputable def idCycleEquiv (e : ℕ) [NeZero e] :
    ID (cycleGraph e) 3 ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  { idCycleLinearEquiv e with
    continuous_toFun := (idCycleLinearEquiv e).toLinearMap.continuous_of_finiteDimensional
    continuous_invFun := (idCycleLinearEquiv e).symm.toLinearMap.continuous_of_finiteDimensional }

@[simp]
theorem idCycleEquiv_apply (e : ℕ) [NeZero e] (W : ID (cycleGraph e) 3) :
    idCycleEquiv e W = ∑ i : Fin e, edgeDisp W.1 i := by rfl

@[simp]
theorem idCycleEquiv_symm_apply (e : ℕ) [NeZero e] (y : EuclideanSpace ℝ (Fin 3))
    (ki : Fin 3 × Fin e) :
    ((idCycleEquiv e).symm y : ED (Fin e) 3) ki = (e : ℝ)⁻¹ * y ki.1 := by rfl

@[simp]
private lemma edgeDisp_idCycleEquiv_symm (e : ℕ) [NeZero e] (y : EuclideanSpace ℝ (Fin 3))
    (i : Fin e) :
    edgeDisp ((idCycleEquiv e).symm y : ED (Fin e) 3) i = (e : ℝ)⁻¹ • y := by
  ext k; simp [edgeDisp_apply]

/-- Exact scaling relation `‖idCycleEquiv e W‖ = √e * ‖W‖` on `ID (cycleGraph e) 3`. -/
theorem norm_idCycleEquiv (e : ℕ) [NeZero e] (W : ID (cycleGraph e) 3) :
    ‖idCycleEquiv e W‖ = Real.sqrt (e : ℝ) * ‖W‖ := by
  have hsq : ‖W‖ ^ 2 = (e : ℝ)⁻¹ * ‖idCycleEquiv e W‖ ^ 2 := by
    have he_ne : (e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne e)
    calc ‖W‖ ^ 2
      _ = ‖W.1‖ ^ 2 := rfl
      _ = ∑ k : Fin 3, ∑ i : Fin e, ‖W.1 (k, i)‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
      _ = ∑ k : Fin 3, ∑ _ : Fin e, ‖(e : ℝ)⁻¹ * idCycleEquiv e W k‖ ^ 2 := by
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          rw [edgeDisp_cycleGraph_const W k i, idCycleEquiv_apply, sum_euclideanSpace_apply]
      _ = ∑ k : Fin 3, (e : ℝ) * ((e : ℝ)⁻¹ ^ 2 * ‖idCycleEquiv e W k‖ ^ 2) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp [mul_pow, nsmul_eq_mul]
      _ = (e : ℝ) * (e : ℝ)⁻¹ ^ 2 * ∑ k : Fin 3, ‖idCycleEquiv e W k‖ ^ 2 := by
          simp_rw [← mul_assoc]
          rw [← Finset.mul_sum]
      _ = (e : ℝ)⁻¹ * ‖idCycleEquiv e W‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]
          congr 1
          field_simp [he_ne]
  have he_pos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr (NeZero.pos e)
  have hsq2 : ‖idCycleEquiv e W‖ ^ 2 = (Real.sqrt (e : ℝ) * ‖W‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt he_pos.le, hsq]
    field_simp [he_pos.ne']
  exact (sq_eq_sq₀ (norm_nonneg (idCycleEquiv e W))
    (mul_nonneg (Real.sqrt_nonneg (e : ℝ)) (norm_nonneg W))).mp hsq2

/-- `idCycleEquiv e ∘ projIDSub (cycleGraph e) 3` equals the sum of edge displacements
`∑ i, edgeDisp Z i`. -/
theorem idCycleEquiv_projIDSub (e : ℕ) [NeZero e] (Z : ED (Fin e) 3) :
    idCycleEquiv e (projIDSub (cycleGraph e) 3 Z) = ∑ i : Fin e, edgeDisp Z i := by
  have hones_mem : onesVec (Fin e) ∈ loopSpace (cycleGraph e) := by
    rw [loopSpace_def, ker_bdy_cycleGraph_eq_span_onesVec]
    exact Submodule.subset_span (Set.mem_singleton _)
  have hftc := failureToClose_projID_eq (cycleGraph e) Z hones_mem
  ext k
  have hk := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v k) hftc
  rw [idCycleEquiv_apply, sum_euclideanSpace_apply, sum_euclideanSpace_apply]
  simpa [coe_projIDSub_apply, failureToClose_apply, onesVec_apply, mul_one] using hk

private lemma idCycleEquiv_preimage_ball (e : ℕ) [NeZero e] :
    (idCycleEquiv e) ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (e : ℝ) =
      Metric.ball (0 : ID (cycleGraph e) 3) (Real.sqrt (e : ℝ)) := by
  have he_pos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr (NeZero.pos e)
  have hsq_pos : 0 < Real.sqrt (e : ℝ) := Real.sqrt_pos.mpr he_pos
  ext W
  simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, norm_idCycleEquiv]
  calc Real.sqrt (e : ℝ) * ‖W‖ < (e : ℝ)
    _ ↔ Real.sqrt (e : ℝ) * ‖W‖ < Real.sqrt (e : ℝ) * Real.sqrt (e : ℝ) := by
        rw [Real.mul_self_sqrt he_pos.le]
    _ ↔ ‖W‖ < Real.sqrt (e : ℝ) := mul_lt_mul_iff_right₀ hsq_pos

private lemma idMeasure_freelyJointedRing_map (e : ℕ) [NeZero e] :
    (idMeasure (cycleGraph e) 3 (freelyJointedRingMeasure e)).map (idCycleEquiv e) =
      uniformSphereSumMeasure e := by
  rw [idMeasure_def, Measure.map_map (idCycleEquiv e).continuous.measurable
      (projIDSub (cycleGraph e) 3).continuous.measurable,
    freelyJointedRingMeasure_def,
    Measure.map_map ((idCycleEquiv e).continuous.comp
      (projIDSub (cycleGraph e) 3).continuous).measurable (continuous_armToED e).measurable,
    uniformSphereSumMeasure_def]
  congr 1
  funext x
  dsimp only [Function.comp_apply]; rw [idCycleEquiv_projIDSub]; simp

private lemma isTjurDecomposition_freelyJointedRing {e : ℕ} [NeZero e] (he : 3 ≤ e) :
    IsTjurDecomposition (freelyJointedRingMeasure e) (projIDSub (cycleGraph e) 3)
      (Metric.ball (0 : ID (cycleGraph e) 3) (Real.sqrt (e : ℝ)))
      (fun W ↦ (rayleighWalkCondMeasure e (idCycleEquiv e W)).map (armToED e))
      (idMeasure (cycleGraph e) 3 (freelyJointedRingMeasure e)) := by
  have hcomp : ((idCycleEquiv e) ∘ projIDSub (cycleGraph e) 3) ∘ armToED e =
      fun x : Fin e → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        ∑ i, (x i : EuclideanSpace ℝ (Fin 3)) := by
    funext x
    dsimp only [Function.comp_apply]; rw [idCycleEquiv_projIDSub]; simp
  have hs_cont : Continuous ((idCycleEquiv e) ∘ projIDSub (cycleGraph e) 3) :=
    (idCycleEquiv e).continuous.comp (projIDSub (cycleGraph e) 3).continuous
  have hdec_y := tjurDecomposition_map (continuous_armToED e) hs_cont hcomp Metric.isOpen_ball
    (isTjurDecomposition_rayleighWalkCondMeasure he)
  rw [← freelyJointedArmMeasure_def, ← freelyJointedRingMeasure_def] at hdec_y
  have hid_map := idMeasure_freelyJointedRing_map e
  have hres : ((idMeasure (cycleGraph e) 3 (freelyJointedRingMeasure e)).restrict
        (Metric.ball (0 : ID (cycleGraph e) 3) (Real.sqrt (e : ℝ)))).map (idCycleEquiv e) =
      (uniformSphereSumMeasure e).restrict
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (e : ℝ)) := by
    rw [← idCycleEquiv_preimage_ball e,
      ← Measure.restrict_map (idCycleEquiv e).continuous.measurable
        Metric.isOpen_ball.measurableSet,
      hid_map]
  rw [isTjurDecomposition_iff]
  refine ⟨fun W _ ↦ (Measure.isProbabilityMeasure_map_iff
      (continuous_armToED e).aemeasurable).mpr (isProbabilityMeasure_rayleighWalkCondMeasure e _),
    fun f ↦ (hdec_y.continuousOn_integral f).comp (idCycleEquiv e).continuous.continuousOn
      (fun W hW ↦ by rwa [← idCycleEquiv_preimage_ball e] at hW),
    fun W hW ↦ ?_, fun f ↦ ?_⟩
  · have hfib : projIDSub (cycleGraph e) 3 ⁻¹' {W} =
        ((idCycleEquiv e) ∘ projIDSub (cycleGraph e) 3) ⁻¹' {idCycleEquiv e W} := by
      ext Z
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Function.comp_apply,
        (idCycleEquiv e).injective.eq_iff]
    rw [hfib]
    exact hdec_y.measure_compl_fiber_eq_zero (by rwa [← idCycleEquiv_preimage_ball e] at hW)
  · have hpre : projIDSub (cycleGraph e) 3 ⁻¹'
        Metric.ball (0 : ID (cycleGraph e) 3) (Real.sqrt (e : ℝ)) =
        ((idCycleEquiv e) ∘ projIDSub (cycleGraph e) 3) ⁻¹'
          Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (e : ℝ) := by
      rw [← idCycleEquiv_preimage_ball e]; rfl
    rw [hpre, hdec_y.setIntegral_preimage_open_eq f, ← hres]
    exact integral_map (idCycleEquiv e).continuous.aemeasurable
      (hres ▸ (hdec_y.continuousOn_integral f).aestronglyMeasurable
        Metric.isOpen_ball.measurableSet)

/-- **Freely jointed ring compatibility**.
For `3 ≤ e`, `freelyJointedRingMeasure e` (the product of uniform area measures on `(S²)ᵉ ⊂ ED`)
is admissible and compatible with `cycleGraph e`; `idMeasure (cycleGraph e) 3` pulls back
`uniformSphereSumMeasure e` along `idCycleEquiv e`, and for every `W ∈ Metric.ball 0 (√e)`,
`condDist (cycleGraph e) 3 ... W` equals `(rayleighWalkCondMeasure e (idCycleEquiv e W)).map`,
with `condDistZero` matching `(rayleighWalkCondMeasure e 0).map`. -/
theorem freely_jointed_ring_compatible {e : ℕ} [NeZero e] (he : 3 ≤ e) :
    let μ := freelyJointedRingMeasure e
    IsAdmissibleMeasure (Fin e) 3 μ ∧
      IsGraphCompatible (cycleGraph e) 3 μ ∧
      (idMeasure (cycleGraph e) 3 μ).map (idCycleEquiv e) = uniformSphereSumMeasure e ∧
      idMeasure (cycleGraph e) 3 μ = (uniformSphereSumMeasure e).map (idCycleEquiv e).symm ∧
      IsTjurDecomposition μ (projIDSub (cycleGraph e) 3)
        (Metric.ball (0 : ID (cycleGraph e) 3) (Real.sqrt (e : ℝ)))
        (fun W ↦ (rayleighWalkCondMeasure e (idCycleEquiv e W)).map (armToED e))
        (idMeasure (cycleGraph e) 3 μ) ∧
      (∀ W ∈ Metric.ball (0 : ID (cycleGraph e) 3) (Real.sqrt (e : ℝ)),
        condDist (cycleGraph e) 3 μ W =
          (rayleighWalkCondMeasure e (idCycleEquiv e W)).map (armToED e)) ∧
      condDistZero (cycleGraph e) 3 μ = (rayleighWalkCondMeasure e 0).map (armToED e) := by
  intro μ
  have hμ_prob : IsProbabilityMeasure μ := inferInstance
  have hμ_fin : IsFiniteMeasure μ := inferInstance
  have hμ_pos : 0 < μ Set.univ := by simp
  have hμ_moment : Integrable (fun Z : ED (Fin e) 3 ↦ ‖Z‖) μ := by
    change Integrable (fun Z : ED (Fin e) 3 ↦ ‖Z‖) (freelyJointedRingMeasure e)
    rw [freelyJointedRingMeasure_def, integrable_map_measure
      continuous_norm.aestronglyMeasurable (continuous_armToED e).aemeasurable]
    exact Continuous.integrable_of_hasCompactSupport (continuous_norm.comp (continuous_armToED e))
      (HasCompactSupport.of_compactSpace _)
  have hμ_orth : IsOrthInvariantED (Fin e) 3 μ := by
    rw [isOrthInvariantED_iff]
    intro Q
    let Q_lie : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) := orthEuclideanLIE Q
    let actSphere : (Fin e → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
        (Fin e → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      fun x i ↦ ⟨Q_lie (x i), by
        rw [mem_sphere_zero_iff_norm, Q_lie.norm_map]; exact mem_sphere_zero_iff_norm.mp (x i).2⟩
    have hcomm : (orthAct (Fin e) Q : ED (Fin e) 3 → ED (Fin e) 3) ∘ armToED e =
        armToED e ∘ actSphere := by
      ext x ⟨k, i⟩
      change (orthAct (Fin e) Q (armToED e x)) (k, i) = (armToED e (actSphere x)) (k, i)
      rw [← edgeDisp_apply (orthAct (Fin e) Q (armToED e x)) i k, edgeDisp_orthAct]
      simp [actSphere, Q_lie]
      rfl
    have hact_cont : Continuous actSphere := continuous_pi fun i ↦
      Continuous.subtype_mk (Q_lie.continuous.comp (continuous_subtype_val.comp
        (continuous_apply i))) _
    change (freelyJointedRingMeasure e).map (orthAct (Fin e) Q) = freelyJointedRingMeasure e
    rw [freelyJointedRingMeasure_def,
      Measure.map_map (orthAct (Fin e) Q).continuous.measurable (continuous_armToED e).measurable,
      hcomm, ← Measure.map_map (continuous_armToED e).measurable hact_cont.measurable,
      freelyJointedArmMeasure_def, map_pi_uniformSphereMeasure_orthEquiv e Q_lie]
  have hadm : IsAdmissibleMeasure (Fin e) 3 μ :=
    isAdmissibleMeasure_iff.mpr ⟨hμ_fin, hμ_pos, hμ_moment, hμ_orth⟩
  have hdec : IsTjurDecomposition μ (projIDSub (cycleGraph e) 3)
      (Metric.ball (0 : ID (cycleGraph e) 3) (Real.sqrt (e : ℝ)))
      (fun W ↦ (rayleighWalkCondMeasure e (idCycleEquiv e W)).map (armToED e))
      (idMeasure (cycleGraph e) 3 μ) :=
    isTjurDecomposition_freelyJointedRing he
  have hid_map : (idMeasure (cycleGraph e) 3 μ).map (idCycleEquiv e) =
      uniformSphereSumMeasure e :=
    idMeasure_freelyJointedRing_map e
  have hid_symm : idMeasure (cycleGraph e) 3 μ =
      (uniformSphereSumMeasure e).map (idCycleEquiv e).symm := by
    rw [← hid_map, Measure.map_map (idCycleEquiv e).symm.continuous.measurable
      (idCycleEquiv e).continuous.measurable]
    simp
  have hsupp : Metric.ball (0 : ID (cycleGraph e) 3) (Real.sqrt (e : ℝ)) ⊆
      (idMeasure (cycleGraph e) 3 μ).support := by
    intro W hW
    rw [Measure.mem_support_iff_forall]
    intro V hV_nhds
    obtain ⟨ε, hε_pos, hball⟩ := Metric.mem_nhds_iff.mp hV_nhds
    have hV_img : (idCycleEquiv e) '' Metric.ball W ε ∈ 𝓝 (idCycleEquiv e W) :=
      (idCycleEquiv e).toHomeomorph.isOpenMap.image_mem_nhds
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε_pos))
    have hW_ball : idCycleEquiv e W ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (e : ℝ) := by
      rwa [← idCycleEquiv_preimage_ball e] at hW
    have hmem_ball : idCycleEquiv e W ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (e : ℝ) :=
      Metric.ball_subset_closedBall hW_ball
    rw [← support_uniformSphereSumMeasure he] at hmem_ball
    have hpos : 0 < uniformSphereSumMeasure e ((idCycleEquiv e) '' Metric.ball W ε) :=
      (Measure.mem_support_iff_forall (idCycleEquiv e W)).mp hmem_ball _ hV_img
    have hopen_img : IsOpen ((idCycleEquiv e) '' Metric.ball W ε) :=
      (idCycleEquiv e).toHomeomorph.isOpenMap _ Metric.isOpen_ball
    rw [← hid_map, Measure.map_apply (idCycleEquiv e).continuous.measurable
        hopen_img.measurableSet,
      Set.preimage_image_eq _ (idCycleEquiv e).injective] at hpos
    exact lt_of_lt_of_le hpos (measure_mono hball)
  have he_pos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr (NeZero.pos e)
  have hsq_pos : 0 < Real.sqrt (e : ℝ) := Real.sqrt_pos.mpr he_pos
  have hcond_all : ∀ W ∈ Metric.ball (0 : ID (cycleGraph e) 3) (Real.sqrt (e : ℝ)),
      IsTjurCondProb μ (projIDSub (cycleGraph e) 3) W
        ((rayleighWalkCondMeasure e (idCycleEquiv e W)).map (armToED e)) := fun W hW ↦ by
    have hdec' := hdec
    rw [idMeasure_def] at hdec'
    exact hdec'.isTjurCondProb (projIDSub (cycleGraph e) 3).continuous Metric.isOpen_ball hW
  have hcompat : IsGraphCompatible (cycleGraph e) 3 μ :=
    isGraphCompatible_iff.mpr
      ⟨hadm, Real.sqrt (e : ℝ), hsq_pos, hsupp, fun W hW ↦ ⟨_, hcond_all W hW⟩⟩
  have hcond_eq : ∀ W ∈ Metric.ball (0 : ID (cycleGraph e) 3) (Real.sqrt (e : ℝ)),
      condDist (cycleGraph e) 3 μ W =
        (rayleighWalkCondMeasure e (idCycleEquiv e W)).map (armToED e) := fun W hW ↦
    condDist_eq_of_isTjurCondProb (hsupp hW) (hcond_all W hW)
  have hzero_eq : condDistZero (cycleGraph e) 3 μ =
      (rayleighWalkCondMeasure e 0).map (armToED e) := by
    rw [condDistZero_def, hcond_eq 0 (Metric.mem_ball_self hsq_pos), map_zero]
  exact ⟨hadm, hcompat, hid_map, hid_symm, hdec, hcond_eq, hzero_eq⟩

/-- **Admissible non-compatible cycle measure** (remark after
`\label{cor:freely jointed ring admissible}`). For any `e ≥ 1`, the pushforward of
`uniformSphereMeasure ℝ³` onto `{Z ∈ ID (cycleGraph e) 3 | ‖∑ i, edgeDisp Z i‖ = 1}` is
`O(3)`-invariant, finite, and has finite first moment (hence `IsAdmissibleMeasure`), yet its
pushforward `idMeasure` vanishes on `Metric.ball 0 (1 / √e)` and so is not
`cycleGraph e`-compatible. -/
theorem admissible_not_isGraphCompatible_cycleGraph (e : ℕ) [NeZero e] :
    ∃ μ : Measure (ED (Fin e) 3),
      IsAdmissibleMeasure (Fin e) 3 μ ∧ ¬ IsGraphCompatible (cycleGraph e) 3 μ := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  let ι : S → ED (Fin e) 3 := fun u ↦
    ((idCycleEquiv e).symm (u : EuclideanSpace ℝ (Fin 3)) : ED (Fin e) 3)
  have hι_cont : Continuous ι :=
    continuous_subtype_val.comp ((idCycleEquiv e).symm.continuous.comp continuous_subtype_val)
  let μ : Measure (ED (Fin e) 3) :=
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).map ι
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin 3)) := inferInstance
  have hμ_prob : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hι_cont.aemeasurable).mpr inferInstance
  have hμ_moment : Integrable (fun Z : ED (Fin e) 3 ↦ ‖Z‖) μ := by
    rw [integrable_map_measure continuous_norm.aestronglyMeasurable hι_cont.aemeasurable]
    exact Continuous.integrable_of_hasCompactSupport (continuous_norm.comp hι_cont)
      (HasCompactSupport.of_compactSpace _)
  have hμ_orth : IsOrthInvariantED (Fin e) 3 μ := by
    rw [isOrthInvariantED_iff]
    intro Q
    let Q_lie : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) := orthEuclideanLIE Q
    let actS : S → S := Subtype.map Q_lie fun x hx ↦ by
      rw [mem_sphere_zero_iff_norm, Q_lie.norm_map]; exact mem_sphere_zero_iff_norm.mp hx
    have hcomm : (orthAct (Fin e) Q : ED (Fin e) 3 → ED (Fin e) 3) ∘ ι = ι ∘ actS := by
      ext u ⟨k, i⟩
      change (orthAct (Fin e) Q (ι u)) (k, i) = (ι (actS u)) (k, i)
      rw [← edgeDisp_apply (orthAct (Fin e) Q (ι u)) i k, edgeDisp_orthAct,
        ← edgeDisp_apply (ι (actS u)) i k, edgeDisp_idCycleEquiv_symm,
        edgeDisp_idCycleEquiv_symm, map_smul]
      rfl
    have hact_cont : Continuous actS :=
      Continuous.subtype_mk (Q_lie.continuous.comp continuous_subtype_val) _
    rw [Measure.map_map (orthAct (Fin e) Q).continuous.measurable hι_cont.measurable, hcomm,
      ← Measure.map_map hι_cont.measurable hact_cont.measurable, Q_lie.map_uniformSphereMeasure]
  have hadm : IsAdmissibleMeasure (Fin e) 3 μ :=
    isAdmissibleMeasure_iff.mpr ⟨inferInstance, by simp, hμ_moment, hμ_orth⟩
  refine ⟨μ, hadm, fun hcompat ↦ ?_⟩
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
  have hpre_empty : (projIDSub (cycleGraph e) 3 ∘ ι) ⁻¹'
      Metric.ball (0 : ID (cycleGraph e) 3) r₀ = ∅ := by
    ext u
    simp only [Set.mem_preimage, Function.comp_apply, Metric.mem_ball, dist_zero_right,
      Set.mem_empty_iff_false, iff_false, not_lt]
    have hproj : projIDSub (cycleGraph e) 3 (ι u) =
        (idCycleEquiv e).symm (u : EuclideanSpace ℝ (Fin 3)) := by
      dsimp only [ι]; rw [projIDSub_def]
      exact (ID (cycleGraph e) 3).orthogonalProjectionOnto_mem_subspace_eq_self _
    have hnorm : ‖(idCycleEquiv e).symm (u : EuclideanSpace ℝ (Fin 3))‖ =
        (Real.sqrt (e : ℝ))⁻¹ := by
      have hscale := norm_idCycleEquiv e ((idCycleEquiv e).symm (u : EuclideanSpace ℝ (Fin 3)))
      rw [(idCycleEquiv e).apply_symm_apply, mem_sphere_zero_iff_norm.mp u.2] at hscale
      exact eq_inv_of_mul_eq_one_right hscale.symm
    rw [hproj, hnorm]
    exact min_le_right _ _
  have hmeas_proj : Measurable (projIDSub (cycleGraph e) 3) :=
    (projIDSub (cycleGraph e) 3).continuous.measurable
  rw [idMeasure_def, Measure.map_apply hmeas_proj Metric.isOpen_ball.measurableSet,
    Measure.map_apply hι_cont.measurable (Metric.isOpen_ball.measurableSet.preimage hmeas_proj),
    ← Set.preimage_comp, hpre_empty, measure_empty] at hball_pos
  exact lt_irrefl 0 hball_pos

end FreelyJointedModels

end Papers.arxiv_2205_09049
