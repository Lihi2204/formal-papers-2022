module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Akerson, "Optimal Structures for
   Failure Resistance Under Impact", arXiv:2207.09678 (arXiv:2207.09678v1),
   https://arxiv.org/abs/2207.09678, DOI: https://doi.org/10.1016/j.jmps.2022.105172. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2207_09678.Constitutive
public import Papers.arxiv_2207_09678.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Second Constitutive Derivatives and Plastic Flow-Normal Projector

Second-order stored elastic, damage, hardening, and viscoplastic rate derivatives together with
the symmetric positive-semidefinite deviatoric flow-normal projector for Andrew Akerson,
*Optimal Structures for Failure Resistance Under Impact* (`arXiv:2207.09678v1`), formalized
under standard Lean axioms.

## Main declarations

- **Elastic tangent & damage cross-derivatives**: `elasticTangentOperator`, `elasticTangentCLM`,
  `isSymm_elasticTangentCLM`, `inner_elasticTangentCLM_eq`, `hasFDerivAt_cauchyStress_strain`,
  `hasFDerivAt_cauchyStress_plasticStrain`, `cauchyStressDerivDamage`,
  `elasticEnergyDeriv2Damage`, `hasDerivAt_cauchyStress_damage`,
  `hasFDerivAt_elasticEnergyDerivDamage_strain`,
  `hasFDerivAt_elasticEnergyDerivDamage_plasticStrain`,
  `hasDerivAt_elasticEnergyDerivDamage_damage`.
- **Flow direction & normal projector**: `plasticFlowDir_eq_of_shearModulus_pos`,
  `hasDerivAt_plasticFlowDir_design`, `hasFDerivAt_normalizedMisesStress_plasticStrain`,
  `flowNormalProjector`, `plasticFlowDerivStrain`, `plasticFlowDerivStrainCLM`,
  `inner_flowNormalProjector_eq`, `flowNormalProjector_plasticFlowDir_self`,
  `inner_flowNormalProjector_plasticFlowDir_eq_zero`, `flowNormalProjector_idempotent`,
  `inner_flowNormalProjector_self_nonneg`, `inner_plasticFlowDerivStrainCLM_self_nonneg`,
  `hasFDerivAt_plasticFlowDir_strain`, `hasFDerivAt_plasticFlowDir_plasticStrain`.
- **Hardening & rate second derivatives**: `hardeningStressDeriv`, `hasDerivAt_hardeningStress`,
  `plasticRateDeriv2`, `hasDerivAt_plasticRateDeriv`.

## Source correspondence

- `main.tex` (`arXiv:2207.09678v1`), Section 2.2 (Eqs. (13)–(15)),
  Section 3.2.2 (Eqs. (38)–(47)), and Appendix A (Eq. (69)).
-/

public section

namespace Papers.arxiv_2207_09678

open Filter Set Topology
open scoped Matrix.Norms.Frobenius InnerProductSpace

section SecondConstitutiveDerivatives

private lemma hasFDerivAt_neg_sub_gen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : E) : HasFDerivAt (fun x : E ↦ a - x) (-ContinuousLinearMap.id ℝ E) b :=
  ((hasFDerivAt_const a b).sub (hasFDerivAt_id b)).congr_fderiv (by simp)

variable {ι : Type*} [Fintype ι]

private lemma inner_smul_l' (c : ℝ) (A B : Matrix ι ι ℝ) :
    ⟪c • A, B⟫_ℝ = c * ⟪A, B⟫_ℝ := by
  rw [Matrix.frobenius_inner_smul_left, RCLike.conj_to_real]

private lemma inner_smul_r' (c : ℝ) (A B : Matrix ι ι ℝ) : ⟪A, c • B⟫_ℝ = c * ⟪A, B⟫_ℝ := by
  rw [real_inner_comm, inner_smul_l', real_inner_comm]

variable [DecidableEq ι]

private lemma inner_dev_l (A B : Matrix ι ι ℝ) :
    ⟪Elasticity.deviatoric A, B⟫_ℝ = ⟪Elasticity.deviatoric A, Elasticity.deviatoric B⟫_ℝ := by
  by_cases hι : Nonempty ι
  · exact Elasticity.frobenius_inner_deviatoric_left A B
  · have hB : B = 0 := by ext i j; exact False.elim (hι ⟨i⟩)
    simp [hB]

private lemma deviatoric_neg_eq (A : Matrix ι ι ℝ) :
    Elasticity.deviatoric (-A) = -Elasticity.deviatoric A := by
  rw [show -A = (-1 : ℝ) • A by simp, Elasticity.deviatoric_smul, neg_one_smul]

private lemma inner_one_l (A : Matrix ι ι ℝ) : ⟪(1 : Matrix ι ι ℝ), A⟫_ℝ = A.trace := by
  simp [Matrix.trace, Matrix.one_apply]

private lemma inner_one_r (A : Matrix ι ι ℝ) : ⟪A, (1 : Matrix ι ι ℝ)⟫_ℝ = A.trace := by
  rw [real_inner_comm, inner_one_l]

/-- Elastic tangent stiffness action `∂²W^e / ∂ε²[Δ]` on strain increments away from zero trace. -/
noncomputable def elasticTangentOperator (p : ElastoplasticMaterial) (ε εp : Matrix ι ι ℝ)
    (a : ℝ) (Δ : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  ((if 0 < (ε - εp).trace then degradation p.residualStiffness a * p.bulkModulus
      else p.bulkModulus) * Δ.trace) • (1 : Matrix ι ι ℝ) +
    (2 * degradation p.residualStiffness a * p.shearModulus) • Elasticity.deviatoric Δ

theorem elasticTangentOperator_def (p : ElastoplasticMaterial) (ε εp : Matrix ι ι ℝ) (a : ℝ)
    (Δ : Matrix ι ι ℝ) : elasticTangentOperator p ε εp a Δ =
      ((if 0 < (ε - εp).trace then degradation p.residualStiffness a * p.bulkModulus
          else p.bulkModulus) * Δ.trace) • (1 : Matrix ι ι ℝ) +
        (2 * degradation p.residualStiffness a * p.shearModulus) • Elasticity.deviatoric Δ := by rfl

/-- Tensile branch `(0 < tr(ε - ε^p))` of `elasticTangentOperator`. -/
theorem elasticTangentOperator_of_trace_pos (p : ElastoplasticMaterial) {ε εp : Matrix ι ι ℝ}
    (htr : 0 < (ε - εp).trace) (a : ℝ) (Δ : Matrix ι ι ℝ) : elasticTangentOperator p ε εp a Δ =
      (degradation p.residualStiffness a * p.bulkModulus * Δ.trace) • (1 : Matrix ι ι ℝ) +
        (2 * degradation p.residualStiffness a * p.shearModulus) • Elasticity.deviatoric Δ := by
  rw [elasticTangentOperator_def, ite_eq_left_iff.mpr fun h ↦ absurd htr h]

/-- Compressive branch `(tr(ε - ε^p) < 0)` of `elasticTangentOperator`. -/
theorem elasticTangentOperator_of_trace_neg (p : ElastoplasticMaterial) {ε εp : Matrix ι ι ℝ}
    (htr : (ε - εp).trace < 0) (a : ℝ) (Δ : Matrix ι ι ℝ) : elasticTangentOperator p ε εp a Δ =
      (p.bulkModulus * Δ.trace) • (1 : Matrix ι ι ℝ) +
        (2 * degradation p.residualStiffness a * p.shearModulus) • Elasticity.deviatoric Δ := by
  rw [elasticTangentOperator_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_gt htr)]

/-- Continuous linear elastic tangent stiffness `∂²W^e / ∂ε² : Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ`. -/
noncomputable def elasticTangentCLM (p : ElastoplasticMaterial) (ε εp : Matrix ι ι ℝ) (a : ℝ) :
    Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := elasticTangentOperator p ε εp a
      map_add' := fun A B ↦ by
        simp only [elasticTangentOperator_def, Matrix.trace_add, Elasticity.deviatoric_add,
          mul_add, add_smul, smul_add]; abel
      map_smul' := fun c A ↦ by
        simp only [elasticTangentOperator_def, Matrix.trace_smul, Elasticity.deviatoric_smul,
          RingHom.id_apply, smul_eq_mul, smul_add, smul_smul]; congr 1 <;> congr 1 <;> ring }

@[simp, grind =] theorem elasticTangentCLM_apply (p : ElastoplasticMaterial) (ε εp : Matrix ι ι ℝ)
    (a : ℝ) (Δ : Matrix ι ι ℝ) : elasticTangentCLM p ε εp a Δ = elasticTangentOperator p ε εp a Δ :=
  by rfl

/-- Minor symmetry preservation of `elasticTangentCLM` on symmetric strain increments. -/
theorem isSymm_elasticTangentCLM (p : ElastoplasticMaterial) (ε εp : Matrix ι ι ℝ) (a : ℝ)
    {Δ : Matrix ι ι ℝ} (hΔ : Δ.IsSymm) : (elasticTangentCLM p ε εp a Δ).IsSymm := by
  rw [elasticTangentCLM_apply, elasticTangentOperator_def]
  exact (Matrix.isSymm_one.smul _).add ((Elasticity.isSymm_deviatoric hΔ).smul _)

/-- Major symmetry of `elasticTangentCLM` with respect to the Frobenius inner product. -/
theorem inner_elasticTangentCLM_eq (p : ElastoplasticMaterial) (ε εp : Matrix ι ι ℝ) (a : ℝ)
    (A B : Matrix ι ι ℝ) :
    ⟪elasticTangentCLM p ε εp a A, B⟫_ℝ = ⟪A, elasticTangentCLM p ε εp a B⟫_ℝ := by
  simp only [elasticTangentCLM_apply, elasticTangentOperator_def, inner_add_left, inner_add_right,
    inner_smul_l', inner_smul_r', inner_one_l, inner_one_r]
  rw [inner_dev_l A B, real_inner_comm (Elasticity.deviatoric B) A, inner_dev_l B A,
    real_inner_comm (Elasticity.deviatoric B) (Elasticity.deviatoric A)]; ring

/-- Fréchet derivative of `ε' ↦ cauchyStress p ε' εp a` when `tr(ε - ε^p) ≠ 0`. -/
theorem hasFDerivAt_cauchyStress_strain (p : ElastoplasticMaterial) {ε εp : Matrix ι ι ℝ}
    (htr : (ε - εp).trace ≠ 0) (a : ℝ) :
    HasFDerivAt (fun ε' ↦ cauchyStress p ε' εp a) (elasticTangentCLM p ε εp a) ε := by
  have htr_c : Continuous (fun ε' : Matrix ι ι ℝ ↦ (ε' - εp).trace) := by
    simp only [← inner_one_l]; exact continuous_const.inner (continuous_id.sub continuous_const)
  have hdev : ∀ ε', Elasticity.deviatoric (ε' - εp) - Elasticity.deviatoric (ε - εp) =
      Elasticity.deviatoric (ε' - ε) := fun _ ↦ by
    rw [← Elasticity.deviatoric_sub, sub_sub_sub_cancel_right]
  refine (@hasFDerivAt_iff_isLittleO ℝ _ (Matrix ι ι ℝ) Matrix.frobeniusSeminormedAddCommGroup
    Matrix.frobeniusNormedSpace (Matrix ι ι ℝ) Matrix.frobeniusSeminormedAddCommGroup
    Matrix.frobeniusNormedSpace _ _ _).mpr ?_
  rcases lt_or_gt_of_ne htr with hneg | hpos <;>
    refine (Asymptotics.isLittleO_zero _ _).congr' ?_ EventuallyEq.rfl
  · filter_upwards [(htr_c.isOpen_preimage _ isOpen_Iio).mem_nhds hneg] with ε' hε'
    change 0 = cauchyStress p ε' εp a - cauchyStress p ε εp a -
      elasticTangentOperator p ε εp a (ε' - ε)
    simp only [elasticTangentOperator_of_trace_neg p hneg, ← hdev ε', cauchyStress_def,
      tracePos_of_nonpos hε'.le, tracePos_of_nonpos hneg.le, traceNeg_of_nonpos hε'.le,
      traceNeg_of_nonpos hneg.le]
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul, mul_zero, Matrix.trace_sub]; ring
  · filter_upwards [(htr_c.isOpen_preimage _ isOpen_Ioi).mem_nhds hpos] with ε' hε'
    change 0 = cauchyStress p ε' εp a - cauchyStress p ε εp a -
      elasticTangentOperator p ε εp a (ε' - ε)
    simp only [elasticTangentOperator_of_trace_pos p hpos, ← hdev ε', cauchyStress_def,
      traceNeg_of_nonneg hε'.le, traceNeg_of_nonneg hpos.le, tracePos_of_nonneg hε'.le,
      tracePos_of_nonneg hpos.le]
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul, mul_zero, Matrix.trace_sub]; ring

/-- Fréchet derivative of `ε^p' ↦ cauchyStress p ε ε^p' a` equals `-elasticTangentCLM p ε ε^p a`. -/
theorem hasFDerivAt_cauchyStress_plasticStrain (p : ElastoplasticMaterial) {ε εp : Matrix ι ι ℝ}
    (htr : (ε - εp).trace ≠ 0) (a : ℝ) :
    HasFDerivAt (fun εp' ↦ cauchyStress p ε εp' a) (-elasticTangentCLM p ε εp a) εp := by
  have htr0 : ((ε - εp) - (0 : Matrix ι ι ℝ)).trace ≠ 0 := by simpa only [sub_zero] using htr
  have hcomp := (hasFDerivAt_cauchyStress_strain p htr0 a).comp εp (hasFDerivAt_neg_sub_gen ε εp)
  refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
    simp only [Function.comp_apply, cauchyStress_def, sub_zero])).congr_fderiv ?_
  ext Δ i j
  change (elasticTangentCLM p (ε - εp) 0 a (-Δ)) i j = -(elasticTangentCLM p ε εp a Δ) i j
  simp only [elasticTangentCLM_apply, elasticTangentOperator_def, sub_zero, Matrix.trace_neg,
    deviatoric_neg_eq, Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- Mixed strain–damage derivative `∂²W^e / (∂a ∂ε) = ∂σ / ∂a`. -/
noncomputable def cauchyStressDerivDamage (p : ElastoplasticMaterial) (ε εp : Matrix ι ι ℝ)
    (a : ℝ) : Matrix ι ι ℝ :=
  degradationDeriv p.residualStiffness a • ((p.bulkModulus * tracePos (ε - εp)) •
    (1 : Matrix ι ι ℝ) + (2 * p.shearModulus) • Elasticity.deviatoric (ε - εp))

theorem cauchyStressDerivDamage_def (p : ElastoplasticMaterial) (ε εp : Matrix ι ι ℝ) (a : ℝ) :
    cauchyStressDerivDamage p ε εp a = degradationDeriv p.residualStiffness a •
      ((p.bulkModulus * tracePos (ε - εp)) • (1 : Matrix ι ι ℝ) +
        (2 * p.shearModulus) • Elasticity.deviatoric (ε - εp)) := by rfl

@[simp, grind =] theorem cauchyStressDerivDamage_apply (p : ElastoplasticMaterial)
    (ε εp : Matrix ι ι ℝ) (a : ℝ) (i j : ι) :
    cauchyStressDerivDamage p ε εp a i j = degradationDeriv p.residualStiffness a *
      ((p.bulkModulus * tracePos (ε - εp)) * (1 : Matrix ι ι ℝ) i j +
        (2 * p.shearModulus) * Elasticity.deviatoric (ε - εp) i j) := by
  simp only [cauchyStressDerivDamage_def, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]

/-- Symmetry of `cauchyStressDerivDamage` for symmetric total and plastic strains. -/
theorem isSymm_cauchyStressDerivDamage (p : ElastoplasticMaterial) {ε εp : Matrix ι ι ℝ}
    (hε : ε.IsSymm) (hεp : εp.IsSymm) (a : ℝ) : (cauchyStressDerivDamage p ε εp a).IsSymm := by
  rw [cauchyStressDerivDamage_def]
  exact ((Matrix.isSymm_one.smul _).add ((Elasticity.isSymm_deviatoric (hε.sub hεp)).smul _)).smul _

/-- Second damage derivative `∂²W^e / ∂a²` of the stored elastic energy density. -/
noncomputable def elasticEnergyDeriv2Damage (p : ElastoplasticMaterial) (ε εp : Matrix ι ι ℝ)
    (_a : ℝ) : ℝ :=
  degradationDeriv2 p.residualStiffness * ((p.bulkModulus / 2) * tracePos (ε - εp) ^ 2 +
    p.shearModulus * ‖Elasticity.deviatoric (ε - εp)‖ ^ 2)

theorem elasticEnergyDeriv2Damage_def (p : ElastoplasticMaterial) (ε εp : Matrix ι ι ℝ) (a : ℝ) :
    elasticEnergyDeriv2Damage p ε εp a = degradationDeriv2 p.residualStiffness *
      ((p.bulkModulus / 2) * tracePos (ε - εp) ^ 2 +
        p.shearModulus * ‖Elasticity.deviatoric (ε - εp)‖ ^ 2) := by rfl

/-- Nonnegativity of `elasticEnergyDeriv2Damage` under physical moduli and `0 ≤ 1 + d₁`. -/
theorem elasticEnergyDeriv2Damage_nonneg {p : ElastoplasticMaterial} (hK : 0 ≤ p.bulkModulus)
    (hμ : 0 ≤ p.shearModulus) (hd1 : 0 ≤ p.residualStiffness) (ε εp : Matrix ι ι ℝ) (a : ℝ) :
    0 ≤ elasticEnergyDeriv2Damage p ε εp a := by
  rw [elasticEnergyDeriv2Damage_def, degradationDeriv2_def]; positivity

/-- Derivative of `cauchyStress p ε ε^p` with respect to damage `a`. -/
theorem hasDerivAt_cauchyStress_damage (p : ElastoplasticMaterial) (ε εp : Matrix ι ι ℝ) (a : ℝ) :
    HasDerivAt (cauchyStress p ε εp) (cauchyStressDerivDamage p ε εp a) a := by
  rw [show cauchyStress p ε εp = fun x ↦ (p.bulkModulus * traceNeg (ε - εp)) • (1 : Matrix ι ι ℝ) +
      degradation p.residualStiffness x • ((p.bulkModulus * tracePos (ε - εp)) •
        (1 : Matrix ι ι ℝ) + (2 * p.shearModulus) • Elasticity.deviatoric (ε - εp)) from
    funext (cauchyStress_def p ε εp), cauchyStressDerivDamage_def]
  exact ((hasDerivAt_degradation p.residualStiffness a).smul_const _).const_add _

/-- Fréchet derivative of `ε' ↦ elasticEnergyDerivDamage p ε' ε^p a` for all strains `ε`. -/
theorem hasFDerivAt_elasticEnergyDerivDamage_strain (p : ElastoplasticMaterial)
    (ε εp : Matrix ι ι ℝ) (a : ℝ) : HasFDerivAt (fun ε' ↦ elasticEnergyDerivDamage p ε' εp a)
      (matrixInnerCLM (cauchyStressDerivDamage p ε εp a)) ε := by
  let p0 : ElastoplasticMaterial := { p with residualStiffness := 0 }
  have hsub := ((hasFDerivAt_elasticEnergy_strain p0 ε εp 0).fun_sub
    (hasFDerivAt_elasticEnergy_strain p0 ε εp 1)).const_mul (degradationDeriv p.residualStiffness a)
  refine (hsub.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
    simp only [p0, elasticEnergyDerivDamage_def, elasticEnergy_def, degradation_zero,
      degradation_one]; ring)).congr_fderiv ?_
  ext Δ
  change degradationDeriv p.residualStiffness a *
      (matrixInnerCLM (cauchyStress p0 ε εp 0) Δ - matrixInnerCLM (cauchyStress p0 ε εp 1) Δ) =
    matrixInnerCLM (cauchyStressDerivDamage p ε εp a) Δ
  simp only [matrixInnerCLM_apply, p0, cauchyStressDerivDamage_def, cauchyStress_def,
    degradation_zero, degradation_one, one_smul, zero_smul, add_zero, inner_smul_l',
    inner_add_left]; ring

/-- Fréchet derivative of `ε^p' ↦ elasticEnergyDerivDamage p ε ε^p' a` for all `ε, ε^p`. -/
theorem hasFDerivAt_elasticEnergyDerivDamage_plasticStrain (p : ElastoplasticMaterial)
    (ε εp : Matrix ι ι ℝ) (a : ℝ) : HasFDerivAt (fun εp' ↦ elasticEnergyDerivDamage p ε εp' a)
      (matrixInnerCLM (-cauchyStressDerivDamage p ε εp a)) εp := by
  have hcomp := (hasFDerivAt_elasticEnergyDerivDamage_strain p (ε - εp) 0 a).comp εp
    (hasFDerivAt_neg_sub_gen ε εp)
  refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
    simp only [Function.comp_apply, elasticEnergyDerivDamage_def, sub_zero])).congr_fderiv ?_
  ext Δ
  change matrixInnerCLM (cauchyStressDerivDamage p (ε - εp) 0 a) (-Δ) =
    matrixInnerCLM (-cauchyStressDerivDamage p ε εp a) Δ
  simp only [matrixInnerCLM_apply, cauchyStressDerivDamage_def, sub_zero, inner_neg_left,
    inner_neg_right]

/-- Second derivative of stored elastic energy with respect to damage `a`. -/
theorem hasDerivAt_elasticEnergyDerivDamage_damage (p : ElastoplasticMaterial)
    (ε εp : Matrix ι ι ℝ) (a : ℝ) :
    HasDerivAt (elasticEnergyDerivDamage p ε εp) (elasticEnergyDeriv2Damage p ε εp a) a := by
  rw [show elasticEnergyDerivDamage p ε εp = fun x ↦ degradationDeriv p.residualStiffness x *
      ((p.bulkModulus / 2) * tracePos (ε - εp) ^ 2 +
        p.shearModulus * ‖Elasticity.deviatoric (ε - εp)‖ ^ 2) from
    funext (elasticEnergyDerivDamage_def p ε εp), elasticEnergyDeriv2Damage_def]
  exact (hasDerivAt_degradationDeriv p.residualStiffness a).mul_const _

/-- Material-parameter independence of `plasticFlowDir` when `0 < μ`. -/
theorem plasticFlowDir_eq_of_shearModulus_pos {p : ElastoplasticMaterial} (hμ : 0 < p.shearModulus)
    (ε εp : Matrix ι ι ℝ) : plasticFlowDir p ε εp =
      (Real.sqrt (3 / 2) / ‖Elasticity.deviatoric (ε - εp)‖) •
        Elasticity.deviatoric (ε - εp) := by
  by_cases hdev : Elasticity.deviatoric (ε - εp) = 0
  · simp [plasticFlowDir_def, normalizedDevStress_def, hdev]
  · have hnorm : 0 < ‖Elasticity.deviatoric (ε - εp)‖ := norm_pos_iff.mpr hdev
    have h2μ : 0 < 2 * p.shearModulus := by linarith
    have hmises : normalizedMisesStress p ε εp =
        Real.sqrt (3 / 2) * (2 * p.shearModulus * ‖Elasticity.deviatoric (ε - εp)‖) := by
      rw [normalizedMisesStress_def, normalizedDevStress_def, norm_smul, Real.norm_eq_abs,
        abs_of_pos h2μ, show (3 / 2 : ℝ) * (2 * p.shearModulus *
          ‖Elasticity.deviatoric (ε - εp)‖) ^ 2 = (2 * p.shearModulus *
            ‖Elasticity.deviatoric (ε - εp)‖) ^ 2 * (3 / 2) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_pos h2μ hnorm).le, mul_comm]
    have hsqrt : Real.sqrt (3 / 2) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    rw [plasticFlowDir_def, normalizedDevStress_def, hmises, smul_smul]; congr 1
    field_simp [hsqrt, h2μ.ne', hnorm.ne']; rw [Real.sq_sqrt (by norm_num)]; ring

/-- Vanishing design derivative `∂M / ∂η = 0` for any material family with positive shear. -/
theorem hasDerivAt_plasticFlowDir_design {mat : ℝ → ElastoplasticMaterial} {η : ℝ}
    (hμ : ∀ᶠ η' in 𝓝 η, 0 < (mat η').shearModulus) (ε εp : Matrix ι ι ℝ) :
    HasDerivAt (fun η' ↦ plasticFlowDir (mat η') ε εp) 0 η := by
  refine (hasDerivAt_const η ((Real.sqrt (3 / 2) / ‖Elasticity.deviatoric (ε - εp)‖) •
      Elasticity.deviatoric (ε - εp))).congr_of_eventuallyEq ?_
  filter_upwards [hμ] with η' hη'; exact plasticFlowDir_eq_of_shearModulus_pos hη' ε εp

/-- Fréchet derivative of `ε^p' ↦ σ̄_M(ε, ε^p')` equals `matrixInnerCLM (-(2μ) • M)`. -/
theorem hasFDerivAt_normalizedMisesStress_plasticStrain (p : ElastoplasticMaterial)
    {ε εp : Matrix ι ι ℝ} (hμ : 0 < p.shearModulus)
    (hdev : Elasticity.deviatoric (ε - εp) ≠ 0) :
    HasFDerivAt (fun εp' ↦ normalizedMisesStress p ε εp')
      (matrixInnerCLM (-(2 * p.shearModulus) • plasticFlowDir p ε εp)) εp := by
  have hdev0 : Elasticity.deviatoric ((ε - εp) - (0 : Matrix ι ι ℝ)) ≠ 0 := by
    simpa only [sub_zero] using hdev
  have hcomp := (hasFDerivAt_normalizedMisesStress p 0 hμ hdev0).comp εp
    (hasFDerivAt_neg_sub_gen ε εp)
  refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
    simp only [Function.comp_apply, normalizedMisesStress_def, normalizedDevStress_def,
      sub_zero])).congr_fderiv ?_
  ext Δ
  change matrixInnerCLM ((2 * p.shearModulus) • plasticFlowDir p (ε - εp) 0) (-Δ) =
    matrixInnerCLM (-(2 * p.shearModulus) • plasticFlowDir p ε εp) Δ
  simp only [matrixInnerCLM_apply, plasticFlowDir_def, normalizedMisesStress_def,
    normalizedDevStress_def, sub_zero, neg_smul, inner_neg_left, inner_neg_right]

/-- Deviatoric flow-normal projector `dev(Δ) - (2 / 3) * ⟪M, Δ⟫_ℝ • M`. -/
noncomputable def flowNormalProjector (M Δ : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Elasticity.deviatoric Δ - ((2 / 3 : ℝ) * ⟪M, Δ⟫_ℝ) • M

theorem flowNormalProjector_def (M Δ : Matrix ι ι ℝ) :
    flowNormalProjector M Δ = Elasticity.deviatoric Δ - ((2 / 3 : ℝ) * ⟪M, Δ⟫_ℝ) • M := by rfl

/-- Directional strain derivative `(3μ / σ̄_M) • flowNormalProjector M Δ` of `plasticFlowDir`. -/
noncomputable def plasticFlowDerivStrain (p : ElastoplasticMaterial) (ε εp Δ : Matrix ι ι ℝ) :
    Matrix ι ι ℝ :=
  (3 * p.shearModulus / normalizedMisesStress p ε εp) •
    flowNormalProjector (plasticFlowDir p ε εp) Δ

theorem plasticFlowDerivStrain_def (p : ElastoplasticMaterial) (ε εp Δ : Matrix ι ι ℝ) :
    plasticFlowDerivStrain p ε εp Δ = (3 * p.shearModulus / normalizedMisesStress p ε εp) •
      flowNormalProjector (plasticFlowDir p ε εp) Δ := by rfl

/-- Continuous linear strain derivative `∂M / ∂ε : Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ`. -/
noncomputable def plasticFlowDerivStrainCLM (p : ElastoplasticMaterial) (ε εp : Matrix ι ι ℝ) :
    Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := plasticFlowDerivStrain p ε εp
      map_add' := fun A B ↦ by
        simp only [plasticFlowDerivStrain_def, flowNormalProjector_def, Elasticity.deviatoric_add,
          inner_add_right, mul_add, add_smul, smul_sub, smul_add]; abel
      map_smul' := fun r A ↦ by
        simp only [plasticFlowDerivStrain_def, flowNormalProjector_def, Elasticity.deviatoric_smul,
          inner_smul_r', RingHom.id_apply, smul_sub, smul_smul]; congr 1 <;> congr 1 <;> ring }

@[simp, grind =] theorem plasticFlowDerivStrainCLM_apply (p : ElastoplasticMaterial)
    (ε εp Δ : Matrix ι ι ℝ) :
    plasticFlowDerivStrainCLM p ε εp Δ = plasticFlowDerivStrain p ε εp Δ := by rfl

/-- Minor symmetry preservation of `plasticFlowDerivStrainCLM` on symmetric strain increments. -/
theorem isSymm_plasticFlowDerivStrainCLM (p : ElastoplasticMaterial) {ε εp Δ : Matrix ι ι ℝ}
    (hε : ε.IsSymm) (hεp : εp.IsSymm) (hΔ : Δ.IsSymm) :
    (plasticFlowDerivStrainCLM p ε εp Δ).IsSymm := by
  rw [plasticFlowDerivStrainCLM_apply, plasticFlowDerivStrain_def, flowNormalProjector_def]
  exact ((Elasticity.isSymm_deviatoric hΔ).sub ((isSymm_plasticFlowDir p hε hεp).smul _)).smul _

/-- Self-adjointness of `flowNormalProjector M` under the Frobenius inner product. -/
theorem inner_flowNormalProjector_eq (M A B : Matrix ι ι ℝ) :
    ⟪flowNormalProjector M A, B⟫_ℝ = ⟪A, flowNormalProjector M B⟫_ℝ := by
  simp only [flowNormalProjector_def, inner_sub_left, inner_sub_right, inner_smul_l', inner_smul_r']
  rw [inner_dev_l A B, real_inner_comm (Elasticity.deviatoric B) A, inner_dev_l B A,
    real_inner_comm (Elasticity.deviatoric A) (Elasticity.deviatoric B),
    real_inner_comm M A]; ring

/-- Self-adjointness of `plasticFlowDerivStrainCLM` under the Frobenius inner product. -/
theorem inner_plasticFlowDerivStrainCLM_eq (p : ElastoplasticMaterial) (ε εp A B : Matrix ι ι ℝ) :
    ⟪plasticFlowDerivStrainCLM p ε εp A, B⟫_ℝ = ⟪A, plasticFlowDerivStrainCLM p ε εp B⟫_ℝ := by
  simp only [plasticFlowDerivStrainCLM_apply, plasticFlowDerivStrain_def, inner_smul_l',
    inner_smul_r', inner_flowNormalProjector_eq]

/-- Annihilation `flowNormalProjector M M = 0` along the plastic flow direction `M`. -/
theorem flowNormalProjector_plasticFlowDir_self {p : ElastoplasticMaterial}
    (hμ : 0 < p.shearModulus) {ε εp : Matrix ι ι ℝ}
    (hdev : Elasticity.deviatoric (ε - εp) ≠ 0) :
    flowNormalProjector (plasticFlowDir p ε εp) (plasticFlowDir p ε εp) = 0 := by
  have : Nonempty ι := by by_contra h; apply hdev; ext i; exact False.elim (h ⟨i⟩)
  rw [flowNormalProjector_def, Elasticity.deviatoric_eq_self_iff.mpr (trace_plasticFlowDir p ε εp),
    real_inner_self_eq_norm_sq, frobenius_norm_sq_plasticFlowDir hμ hdev]; norm_num

/-- Orthogonality `⟪flowNormalProjector M Δ, M⟫_ℝ = 0` for `M = plasticFlowDir p ε ε^p`. -/
theorem inner_flowNormalProjector_plasticFlowDir_eq_zero {p : ElastoplasticMaterial}
    (hμ : 0 < p.shearModulus) {ε εp : Matrix ι ι ℝ}
    (hdev : Elasticity.deviatoric (ε - εp) ≠ 0) (Δ : Matrix ι ι ℝ) :
    ⟪flowNormalProjector (plasticFlowDir p ε εp) Δ, plasticFlowDir p ε εp⟫_ℝ = 0 := by
  rw [inner_flowNormalProjector_eq, flowNormalProjector_plasticFlowDir_self hμ hdev,
    inner_zero_right]

/-- Idempotence `P_M (P_M Δ) = P_M Δ` of the deviatoric flow-normal projector when `0 < μ`
and `dev(ε - ε^p) ≠ 0`. -/
theorem flowNormalProjector_idempotent {p : ElastoplasticMaterial} (hμ : 0 < p.shearModulus)
    {ε εp : Matrix ι ι ℝ} (hdev : Elasticity.deviatoric (ε - εp) ≠ 0) (Δ : Matrix ι ι ℝ) :
    flowNormalProjector (plasticFlowDir p ε εp)
        (flowNormalProjector (plasticFlowDir p ε εp) Δ) =
      flowNormalProjector (plasticFlowDir p ε εp) Δ := by
  have : Nonempty ι := by by_contra h; apply hdev; ext i; exact False.elim (h ⟨i⟩)
  set M := plasticFlowDir p ε εp
  have htr : (flowNormalProjector M Δ).trace = 0 := by
    rw [flowNormalProjector_def, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
      Elasticity.trace_deviatoric, trace_plasticFlowDir, mul_zero, sub_zero]
  rw [flowNormalProjector_def, Elasticity.deviatoric_eq_self_iff.mpr htr, real_inner_comm,
    inner_flowNormalProjector_plasticFlowDir_eq_zero hμ hdev Δ, mul_zero, zero_smul, sub_zero]

/-- Positive semidefiniteness `0 ≤ ⟪flowNormalProjector M Δ, Δ⟫_ℝ` when `0 < μ` and
`dev(ε - ε^p) ≠ 0`. -/
theorem inner_flowNormalProjector_self_nonneg {p : ElastoplasticMaterial}
    (hμ : 0 < p.shearModulus) {ε εp : Matrix ι ι ℝ}
    (hdev : Elasticity.deviatoric (ε - εp) ≠ 0) (Δ : Matrix ι ι ℝ) :
    0 ≤ ⟪flowNormalProjector (plasticFlowDir p ε εp) Δ, Δ⟫_ℝ := by
  set P := flowNormalProjector (plasticFlowDir p ε εp) Δ
  calc 0 ≤ ‖P‖ ^ 2 := sq_nonneg _
    _ = ⟪P, P⟫_ℝ := (real_inner_self_eq_norm_sq P).symm
    _ = ⟪flowNormalProjector (plasticFlowDir p ε εp) P, Δ⟫_ℝ :=
        (inner_flowNormalProjector_eq (plasticFlowDir p ε εp) P Δ).symm
    _ = ⟪P, Δ⟫_ℝ := by rw [flowNormalProjector_idempotent hμ hdev Δ]

/-- Positive semidefiniteness `0 ≤ ⟪plasticFlowDerivStrainCLM p ε ε^p Δ, Δ⟫_ℝ`. -/
theorem inner_plasticFlowDerivStrainCLM_self_nonneg {p : ElastoplasticMaterial}
    (hμ : 0 < p.shearModulus) {ε εp : Matrix ι ι ℝ}
    (hdev : Elasticity.deviatoric (ε - εp) ≠ 0) (Δ : Matrix ι ι ℝ) :
    0 ≤ ⟪plasticFlowDerivStrainCLM p ε εp Δ, Δ⟫_ℝ := by
  rw [plasticFlowDerivStrainCLM_apply, plasticFlowDerivStrain_def, inner_smul_l']
  have hm := normalizedMisesStress_nonneg p ε εp
  exact mul_nonneg (div_nonneg (by linarith) hm) (inner_flowNormalProjector_self_nonneg hμ hdev Δ)

private noncomputable def normalizedDevStressCLM (p : ElastoplasticMaterial) :
    Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ := elasticTangentCLM { p with bulkModulus := 0 } 0 0 0

private lemma hasFDerivAt_normalizedDevStress (p : ElastoplasticMaterial) (ε εp : Matrix ι ι ℝ) :
    HasFDerivAt (fun ε' ↦ normalizedDevStress p ε' εp) (normalizedDevStressCLM p) ε := by
  refine (@hasFDerivAt_iff_isLittleO ℝ _ (Matrix ι ι ℝ) Matrix.frobeniusSeminormedAddCommGroup
    Matrix.frobeniusNormedSpace (Matrix ι ι ℝ) Matrix.frobeniusSeminormedAddCommGroup
    Matrix.frobeniusNormedSpace _ _ _).mpr <|
    (Asymptotics.isLittleO_zero _ _).congr' (Eventually.of_forall fun ε' ↦ ?_) EventuallyEq.rfl
  change 0 = normalizedDevStress p ε' εp - normalizedDevStress p ε εp -
    elasticTangentOperator { p with bulkModulus := 0 } 0 0 0 (ε' - ε)
  have hd : Elasticity.deviatoric (ε' - εp) - Elasticity.deviatoric (ε - εp) =
      Elasticity.deviatoric (ε' - ε) := by
    rw [← Elasticity.deviatoric_sub, sub_sub_sub_cancel_right]
  ext i j; simp [elasticTangentOperator_def, normalizedDevStress_def, ← smul_sub, hd]

/-- Fréchet derivative of `ε' ↦ plasticFlowDir p ε' ε^p` equals `plasticFlowDerivStrainCLM`. -/
theorem hasFDerivAt_plasticFlowDir_strain (p : ElastoplasticMaterial) {ε εp : Matrix ι ι ℝ}
    (hμ : 0 < p.shearModulus) (hdev : Elasticity.deviatoric (ε - εp) ≠ 0) :
    HasFDerivAt (fun ε' ↦ plasticFlowDir p ε' εp) (plasticFlowDerivStrainCLM p ε εp) ε := by
  have hm : 0 < normalizedMisesStress p ε εp := normalizedMisesStress_pos hμ hdev
  have hprod := (((hasDerivAt_inv hm.ne').comp_hasFDerivAt ε
    (hasFDerivAt_normalizedMisesStress p εp hμ hdev)).const_mul (3 / 2 : ℝ)).fun_smul
      (hasFDerivAt_normalizedDevStress p ε εp)
  refine (hprod.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
    simp only [Function.comp_apply, plasticFlowDir_def, div_eq_mul_inv])).congr_fderiv ?_
  ext Δ i j
  change ((3 / 2 * (normalizedMisesStress p ε εp)⁻¹) • normalizedDevStressCLM p Δ +
    ((3 / 2 * (-(normalizedMisesStress p ε εp ^ 2)⁻¹ *
      matrixInnerCLM ((2 * p.shearModulus) • plasticFlowDir p ε εp) Δ)) •
        normalizedDevStress p ε εp)) i j = plasticFlowDerivStrainCLM p ε εp Δ i j
  simp only [normalizedDevStressCLM, elasticTangentCLM_apply, elasticTangentOperator_def,
    degradation_zero, matrixInnerCLM_apply, inner_smul_l', plasticFlowDerivStrainCLM_apply,
    plasticFlowDerivStrain_def, flowNormalProjector_def, plasticFlowDir_def, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, mul_zero, ite_self, zero_mul, zero_smul,
    zero_add]; field_simp [hm.ne']; ring

/-- Fréchet derivative of `ε^p' ↦ plasticFlowDir p ε ε^p'` equals `-plasticFlowDerivStrainCLM`. -/
theorem hasFDerivAt_plasticFlowDir_plasticStrain (p : ElastoplasticMaterial)
    {ε εp : Matrix ι ι ℝ} (hμ : 0 < p.shearModulus)
    (hdev : Elasticity.deviatoric (ε - εp) ≠ 0) :
    HasFDerivAt (fun εp' ↦ plasticFlowDir p ε εp') (-plasticFlowDerivStrainCLM p ε εp) εp := by
  have hdev0 : Elasticity.deviatoric ((ε - εp) - (0 : Matrix ι ι ℝ)) ≠ 0 := by
    simpa only [sub_zero] using hdev
  have hcomp := (hasFDerivAt_plasticFlowDir_strain p hμ hdev0).comp εp
    (hasFDerivAt_neg_sub_gen ε εp)
  refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
    simp only [Function.comp_apply, plasticFlowDir_def, normalizedMisesStress_def,
      normalizedDevStress_def, sub_zero])).congr_fderiv ?_
  ext Δ i j
  change (plasticFlowDerivStrainCLM p (ε - εp) 0 (-Δ)) i j =
    -(plasticFlowDerivStrainCLM p ε εp Δ) i j
  simp only [plasticFlowDerivStrainCLM_apply, plasticFlowDerivStrain_def, flowNormalProjector_def,
    plasticFlowDir_def, normalizedMisesStress_def, normalizedDevStress_def, sub_zero,
    deviatoric_neg_eq, inner_neg_right, Matrix.sub_apply, Matrix.neg_apply,
    Matrix.smul_apply, smul_eq_mul]; ring

/-- Isotropic hardening modulus `σ₀'(q) = (σ_y / (n * ε^p₀)) * (q / ε^p₀) ^ (1 / n - 1)`. -/
noncomputable def hardeningStressDeriv (p : ElastoplasticMaterial) (q : ℝ) : ℝ :=
  (p.yieldStress / (p.hardeningPower * p.refPlasticStrain)) *
    (q / p.refPlasticStrain) ^ (1 / p.hardeningPower - 1)

theorem hardeningStressDeriv_def (p : ElastoplasticMaterial) (q : ℝ) :
    hardeningStressDeriv p q = (p.yieldStress / (p.hardeningPower * p.refPlasticStrain)) *
      (q / p.refPlasticStrain) ^ (1 / p.hardeningPower - 1) := by rfl

/-- Nonnegativity of `hardeningStressDeriv p q` for `q ≥ 0` and nonnegative yield stress. -/
theorem hardeningStressDeriv_nonneg {p : ElastoplasticMaterial} (hy : 0 ≤ p.yieldStress)
    (hep0 : 0 < p.refPlasticStrain) (hn : 0 < p.hardeningPower) {q : ℝ} (hq : 0 ≤ q) :
    0 ≤ hardeningStressDeriv p q :=
  mul_nonneg (div_nonneg hy (mul_pos hn hep0).le) (Real.rpow_nonneg (div_nonneg hq hep0.le) _)

/-- Derivative of `hardeningStress p` at `q > 0` equals `hardeningStressDeriv p q`. -/
theorem hasDerivAt_hardeningStress (p : ElastoplasticMaterial) (hep0 : 0 < p.refPlasticStrain)
    (hn : 0 < p.hardeningPower) {q : ℝ} (hq : 0 < q) :
    HasDerivAt (hardeningStress p) (hardeningStressDeriv p q) q := by
  have hrpow := (Real.hasDerivAt_rpow_const (p := 1 / p.hardeningPower)
    (Or.inl (div_pos hq hep0).ne')).comp q ((hasDerivAt_id' q).div_const p.refPlasticStrain)
  rw [show hardeningStress p = fun x ↦ p.yieldStress * (1 + (x / p.refPlasticStrain) ^
      (1 / p.hardeningPower)) from funext (hardeningStress_def p), hardeningStressDeriv_def]
  exact ((hrpow.const_add 1).const_mul p.yieldStress).congr_deriv (by field_simp [hep0.ne', hn.ne'])

/-- Second rate derivative `ḡ*''(q̇) = (σ_y / (m * ε̇^p₀)) * (q̇ / ε̇^p₀) ^ (1 / m - 1)`. -/
noncomputable def plasticRateDeriv2 (p : ElastoplasticMaterial) (qDot : ℝ) : ℝ :=
  (p.yieldStress / (p.ratePower * p.refPlasticRate)) *
    (qDot / p.refPlasticRate) ^ (1 / p.ratePower - 1)

theorem plasticRateDeriv2_def (p : ElastoplasticMaterial) (qDot : ℝ) :
    plasticRateDeriv2 p qDot = (p.yieldStress / (p.ratePower * p.refPlasticRate)) *
      (qDot / p.refPlasticRate) ^ (1 / p.ratePower - 1) := by rfl

/-- Strict positivity of `plasticRateDeriv2 p q̇` for `q̇ > 0` and positive material scales. -/
theorem plasticRateDeriv2_pos {p : ElastoplasticMaterial} (hy : 0 < p.yieldStress)
    (hr : 0 < p.refPlasticRate) (hm : 0 < p.ratePower) {qDot : ℝ} (hq : 0 < qDot) :
    0 < plasticRateDeriv2 p qDot :=
  mul_pos (div_pos hy (mul_pos hm hr)) (Real.rpow_pos_of_pos (div_pos hq hr) _)

/-- Derivative of `plasticRateDeriv p` at `q̇ > 0` equals `plasticRateDeriv2 p q̇`. -/
theorem hasDerivAt_plasticRateDeriv (p : ElastoplasticMaterial) (hr : 0 < p.refPlasticRate)
    (hm : 0 < p.ratePower) {qDot : ℝ} (hq : 0 < qDot) :
    HasDerivAt (plasticRateDeriv p) (plasticRateDeriv2 p qDot) qDot := by
  have hrpow := (Real.hasDerivAt_rpow_const (p := 1 / p.ratePower)
    (Or.inl (div_pos hq hr).ne')).comp qDot ((hasDerivAt_id' qDot).div_const p.refPlasticRate)
  rw [show plasticRateDeriv p = fun x ↦ p.yieldStress * (x / p.refPlasticRate) ^ (1 / p.ratePower)
      from funext (plasticRateDeriv_def p), plasticRateDeriv2_def]
  exact (hrpow.const_mul p.yieldStress).congr_deriv (by field_simp [hr.ne', hm.ne'])

end SecondConstitutiveDerivatives

end Papers.arxiv_2207_09678
