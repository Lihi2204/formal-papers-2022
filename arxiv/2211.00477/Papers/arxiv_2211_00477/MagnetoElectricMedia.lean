module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Bittencourt, Elliton O. S. Brandão,
   Érico Goulart, "Light propagation in (2+1)-dimensional electrodynamics: the case of nonlinear
   constitutive laws", arXiv:2211.00477 (v1), https://arxiv.org/abs/2211.00477, DOI:
   https://doi.org/10.1088/1751-8121/acd48a. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2211_00477.DispersionAndPolarization
public import Papers.arxiv_2211_00477.ThermodynamicPotentials
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Second-Order Magneto-Electric Media in $(2+1)$D Nonlinear Electrodynamics

Formalizes Section V.C (`mag-elec_media_sec`, "Second order magneto-electric media") and
supporting errata for Bittencourt, Brandão, and Goulart (`arXiv:2211.00477v1`).

## Main declarations

- Constitutive tetrad & local chain rule: `secVCD`, `secVCA`, `secVCBvec`, `secVCTildeA`,
  `secVC_constitutiveH_eq_thermo`, `secVC_constitutiveD_eq_thermo`,
  `secVC_constitutiveTetrad_fderiv`, `secVC_constitutive_chain_rule`, `secVC_isSpatialTetrad`.
- Dimensionless dispersion & phase speeds: `secVCEps`, `secVCMu`, `secVCTildeE`, `secVCTildeB`,
  `secVCCoordTildeA`, `secVCCoordTildeB`, `secVCCoordTildeC`, `secVCCoordTildeD`, `secVCDelta`,
  `secVCPhaseSpeedPlus`, `secVCPhaseSpeedMinus`, `secVC_dispAlpha`, `secVC_dispBeta`,
  `secVC_dispGamma`, `secVC_discriminant`, `secVC_phaseSpeed_plus`, `secVC_phaseSpeed_minus`,
  `secVC_phaseSpeed_shift_pi`.
- One-way propagation & angular window: `secVC_oneWayCondition_iff`, `secVC_delta_tan_quadratic`,
  `secVC_delta_pos_iff_tan_quadratic_neg`, `secVCTanCritPlus`, `secVCTanCritMinus`,
  `secVC_angular_window_iff`, `erratum_secVC_angular_window_sign`, `secVCDelta_pos_of_lt`,
  `secVC_fig4_oneWay_witness`, `secVC_fig5_allDir_witness`.
- Polarization ratio & Ampère–Maxwell sign errata: `secVC_polar_coef_relat_repaired`,
  `secVCPolarRatio`, `secVC_polar_ratio_dimensionless`, `secVC_polar_ratio_shift_pi`,
  `erratum_secVC_polar_ratio_missing_invD`, `erratum_eq2_ampere_sign_of_maxwell`.

## Source correspondence & errata

- `main.tex` (`arXiv:2211.00477v1`), Section V.C
  (`mag-elec_media_sec`, lines 359–418) and Section II.A Eq. (`eq:2`, line 155).
- Errata: (1) line 394 $\tan\phi^-_c < \tan\phi < \tan\phi^+_c$ requires
  $r^2 \tilde{B}^2 > (1 + \tilde{E})^3$ and $1 + \tilde{E} > 0$
  (`erratum_secVC_angular_window_sign`); (2) line 398 omits
  $\tilde{\mathfrak{D}}^{-1} = \mu(1 + \tilde{E})$ (`secVC_polar_coef_relat_repaired`,
  `erratum_secVC_polar_ratio_missing_invD`); (3) line 155 (`eq:2`) flips the $(h \cdot J)$ sign
  (`erratum_eq2_ampere_sign_of_maxwell`).
-/

public section

namespace Papers.arxiv_2211_00477

open Matrix

/-! ### Section V.C Constitutive Tensors, Local Derivatives, and Spatial Tetrad -/

/-- Inverse magnetic permeability scalar
$\mathfrak{D} = [\mu_0(1 + \tilde{\chi}^{(1)}) + \chi^{(2)}_a E^a]^{-1}$. -/
noncomputable def secVCD (mu0 chiBar : ℝ) (chi2Vec E : Fin 3 → ℝ) : ℝ :=
  (mu0 * (1 + chiBar) + ∑ a : Fin 3, chi2Vec a * E a)⁻¹

theorem secVCD_def (mu0 chiBar : ℝ) (chi2Vec E : Fin 3 → ℝ) :
    secVCD mu0 chiBar chi2Vec E = (mu0 * (1 + chiBar) + ∑ a : Fin 3, chi2Vec a * E a)⁻¹ := by
  unfold secVCD; rfl

@[simp] theorem secVCD_apply (mu0 chiBar : ℝ) (chi2Vec E : Fin 3 → ℝ) :
    secVCD mu0 chiBar chi2Vec E =
      (mu0 * (1 + chiBar) + (chi2Vec 0 * E 0 + chi2Vec 1 * E 1 + chi2Vec 2 * E 2))⁻¹ := by
  simp [secVCD_def, Fin.sum_univ_three]

/-- Electric permittivity tensor $\mathfrak{A}_{ab} = \varepsilon_0(h_{ab} + \chi^{(1)}_{ab})$. -/
def secVCA (eps0 : ℝ) (chi1 : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  eps0 • (spatialProj stdObserver + chi1)

theorem secVCA_def (eps0 : ℝ) (chi1 : Matrix (Fin 3) (Fin 3) ℝ) :
    secVCA eps0 chi1 = eps0 • (spatialProj stdObserver + chi1) := by unfold secVCA; rfl

@[simp] theorem secVCA_apply (eps0 : ℝ) (chi1 : Matrix (Fin 3) (Fin 3) ℝ) (a b : Fin 3) :
    secVCA eps0 chi1 a b = eps0 * (spatialProj stdObserver a b + chi1 a b) := by
  unfold secVCA; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]

/-- Magnetic permittivity vector $\mathfrak{B}_a = \frac{1}{2} B \mathfrak{D}^2 \chi^{(2)}_a$. -/
noncomputable def secVCBvec (mu0 chiBar : ℝ) (chi2Vec E : Fin 3 → ℝ) (B : ℝ) : Fin 3 → ℝ :=
  ((1 / 2 : ℝ) * B * (secVCD mu0 chiBar chi2Vec E) ^ 2) • chi2Vec

theorem secVCBvec_def (mu0 chiBar : ℝ) (chi2Vec E : Fin 3 → ℝ) (B : ℝ) :
    secVCBvec mu0 chiBar chi2Vec E B =
      ((1 / 2 : ℝ) * B * (secVCD mu0 chiBar chi2Vec E) ^ 2) • chi2Vec := by
  unfold secVCBvec; rfl

@[simp] theorem secVCBvec_apply (mu0 chiBar : ℝ) (chi2Vec E : Fin 3 → ℝ) (B : ℝ) (a : Fin 3) :
    secVCBvec mu0 chiBar chi2Vec E B a =
      (1 / 2 : ℝ) * B * (secVCD mu0 chiBar chi2Vec E) ^ 2 * chi2Vec a := by
  unfold secVCBvec; simp only [Pi.smul_apply, smul_eq_mul]

/-- Effective permittivity tensor
$\tilde{\mathfrak{A}}_{ab} = \mathfrak{A}_{ab} - B^2 \mathfrak{D}^3 \chi^{(2)}_a \chi^{(2)}_b$. -/
noncomputable def secVCTildeA (eps0 mu0 chiBar : ℝ) (chi1 : Matrix (Fin 3) (Fin 3) ℝ)
    (chi2Vec E : Fin 3 → ℝ) (B : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  secVCA eps0 chi1 -
    (B ^ 2 * (secVCD mu0 chiBar chi2Vec E) ^ 3) • Matrix.vecMulVec chi2Vec chi2Vec

theorem secVCTildeA_def (eps0 mu0 chiBar : ℝ) (chi1 : Matrix (Fin 3) (Fin 3) ℝ)
    (chi2Vec E : Fin 3 → ℝ) (B : ℝ) :
    secVCTildeA eps0 mu0 chiBar chi1 chi2Vec E B = secVCA eps0 chi1 -
      (B ^ 2 * (secVCD mu0 chiBar chi2Vec E) ^ 3) • Matrix.vecMulVec chi2Vec chi2Vec := by
  unfold secVCTildeA; rfl

@[simp] theorem secVCTildeA_apply (eps0 mu0 chiBar : ℝ) (chi1 : Matrix (Fin 3) (Fin 3) ℝ)
    (chi2Vec E : Fin 3 → ℝ) (B : ℝ) (a b : Fin 3) :
    secVCTildeA eps0 mu0 chiBar chi1 chi2Vec E B a b = secVCA eps0 chi1 a b -
      B ^ 2 * (secVCD mu0 chiBar chi2Vec E) ^ 3 * (chi2Vec a * chi2Vec b) := by
  unfold secVCTildeA
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply]

/-- Reconciliation of `secVCD` with the thermodynamic relation $H = \mathfrak{D} B$
derived from the Helmholtz free energy at $\bar{\chi}^{(2)} = 0$. -/
theorem secVC_constitutiveH_eq_thermo {mu0 : ℝ} (hmu0 : mu0 ≠ 0) (chiBar : ℝ)
    (chi2Vec E : Fin 3 → ℝ) {H B : ℝ}
    (hdenom : mu0 * (1 + chiBar) + ∑ a : Fin 3, chi2Vec a * E a ≠ 0)
    (hB : B = thermoMagneticInduction mu0 0 chi2Vec 0 chiBar 0 0 E H) :
    H = constitutiveH 0 E (secVCD mu0 chiBar chi2Vec E) B := by
  rw [secVCD_def]; exact secVC_solve_constitutiveH hmu0 chiBar chi2Vec E hdenom hB

/-- Reconciliation of `secVCA` and `secVCBvec` with the thermodynamic electric displacement
relation $D^a = \mathfrak{A}^a{}_b E^b + \mathfrak{B}^a B$ at $\bar{\chi}^{(2)} = 0$. -/
theorem secVC_constitutiveD_eq_thermo (eps0 : ℝ) {mu0 : ℝ} (hmu0 : mu0 ≠ 0) (chiBar : ℝ)
    (chi1 : Matrix (Fin 3) (Fin 3) ℝ) (chi2Vec : Fin 3 → ℝ)
    {E : Fin 3 → ℝ} (hE : IsSpatialVec stdObserver E) {H B : ℝ}
    (hdenom : mu0 * (1 + chiBar) + ∑ a : Fin 3, chi2Vec a * E a ≠ 0)
    (hB : B = thermoMagneticInduction mu0 0 chi2Vec 0 chiBar 0 0 E H) :
    thermoElectricDisplacement eps0 0 0 chi2Vec chi1 0 0 E H =
      constitutiveD (secVCA eps0 chi1) (secVCBvec mu0 chiBar chi2Vec E B) E B := by
  rw [secVCA_def, secVCBvec_def, secVCD_def]
  exact secVC_constitutiveD eps0 hmu0 chiBar chi1 chi2Vec hE hdenom hB

private lemma hasFDerivAt_secVCD (mu0 chiBar : ℝ) (chi2Vec E : Fin 3 → ℝ)
    (hdenom : mu0 * (1 + chiBar) + ∑ a : Fin 3, chi2Vec a * E a ≠ 0) :
    HasFDerivAt (fun E' ↦ secVCD mu0 chiBar chi2Vec E')
      ((-(secVCD mu0 chiBar chi2Vec E) ^ 2) •
        ∑ c : Fin 3, chi2Vec c • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) c)
      E := by
  have hsum : HasFDerivAt (fun E' : Fin 3 → ℝ ↦ ∑ c : Fin 3, chi2Vec c * E' c)
      (∑ c : Fin 3, chi2Vec c • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) c)
      E := HasFDerivAt.fun_sum fun c _ ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) c).hasFDerivAt.const_mul
      (chi2Vec c)
  have hinv : HasFDerivAt (fun E' ↦ secVCD mu0 chiBar chi2Vec E') _ E :=
    ((hasFDerivAt_inv hdenom).comp E (hsum.const_add (mu0 * (1 + chiBar)))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun E' ↦ secVCD_def mu0 chiBar chi2Vec E')
  refine hinv.congr_fderiv ?_; ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    smul_apply, smul_eq_mul, secVCD_def, inv_pow, mul_comm]

private lemma hasFDerivAt_secVCBvec_E (mu0 chiBar : ℝ) (chi2Vec E : Fin 3 → ℝ) (B : ℝ)
    (a : Fin 3) (hdenom : mu0 * (1 + chiBar) + ∑ c : Fin 3, chi2Vec c * E c ≠ 0) :
    HasFDerivAt (fun E' ↦ secVCBvec mu0 chiBar chi2Vec E' B a)
      ((-B * (secVCD mu0 chiBar chi2Vec E) ^ 3 * chi2Vec a) •
        ∑ c : Fin 3, chi2Vec c • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) c)
      E := by
  have hd := hasFDerivAt_secVCD mu0 chiBar chi2Vec E hdenom
  have hB : HasFDerivAt (fun E' ↦ secVCBvec mu0 chiBar chi2Vec E' B a) _ E :=
    ((hd.fun_mul hd).const_mul ((1 / 2 : ℝ) * B * chi2Vec a)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun E' ↦ by simp only [secVCBvec_apply]; ring)
  refine hB.congr_fderiv ?_; ext v
  simp only [add_apply, smul_apply, smul_eq_mul]; ring

private lemma fderiv_secVC_linear_basis (chi2Vec : Fin 3 → ℝ) (b : Fin 3) :
    (∑ c : Fin 3, chi2Vec c • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) c)
        (Pi.single b 1) = chi2Vec b := by
  fin_cases b <;> simp [Fin.sum_univ_three]

/-- Exact local Fréchet-derivative formulas (`main.tex` lines 167–170 and 371–374) for the
Section V.C constitutive functions `(secVCA, secVCBvec, 0, secVCD)` on the open locus where
$\mu_0(1 + \tilde{\chi}^{(1)}) + \chi^{(2)}_a E^a \neq 0$. -/
theorem secVC_constitutiveTetrad_fderiv (eps0 mu0 chiBar : ℝ) (chi1 : Matrix (Fin 3) (Fin 3) ℝ)
    (chi2Vec E : Fin 3 → ℝ) (B : ℝ)
    (hdenom : mu0 * (1 + chiBar) + ∑ a : Fin 3, chi2Vec a * E a ≠ 0) :
    (∀ a b : Fin 3, secVCA eps0 chi1 a b +
        (∑ c : Fin 3, fderiv ℝ (fun _ : Fin 3 → ℝ ↦ secVCA eps0 chi1 a c) E (Pi.single b 1) *
          E c) +
        fderiv ℝ (fun E' ↦ secVCBvec mu0 chiBar chi2Vec E' B a) E (Pi.single b 1) * B =
      secVCTildeA eps0 mu0 chiBar chi1 chi2Vec E B a b) ∧
    (∀ a : Fin 3, secVCBvec mu0 chiBar chi2Vec E B a +
        (∑ b : Fin 3, fderiv ℝ (fun _ : ℝ ↦ secVCA eps0 chi1 a b) B 1 * E b) +
        fderiv ℝ (fun B' ↦ secVCBvec mu0 chiBar chi2Vec E B' a) B 1 * B =
      ((2 : ℝ) • secVCBvec mu0 chiBar chi2Vec E B) a) ∧
    (∀ a : Fin 3, (0 : ℝ) +
        (∑ b : Fin 3, fderiv ℝ (fun _ : Fin 3 → ℝ ↦ (0 : ℝ)) E (Pi.single a 1) * E b) +
        fderiv ℝ (fun E' ↦ secVCD mu0 chiBar chi2Vec E') E (Pi.single a 1) * B =
      ((-2 : ℝ) • secVCBvec mu0 chiBar chi2Vec E B) a) ∧
    (secVCD mu0 chiBar chi2Vec E +
      (∑ _a : Fin 3, fderiv ℝ (fun _ : ℝ ↦ (0 : ℝ)) B 1 * E _a) +
      fderiv ℝ (fun _ : ℝ ↦ secVCD mu0 chiBar chi2Vec E) B 1 * B =
      secVCD mu0 chiBar chi2Vec E) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b
    have hBE := (hasFDerivAt_secVCBvec_E mu0 chiBar chi2Vec E B a hdenom).fderiv
    have hAc : ∀ c : Fin 3, fderiv ℝ (fun _ : Fin 3 → ℝ ↦ secVCA eps0 chi1 a c) E = 0 :=
      fun _ ↦ fderiv_const_apply _
    rw [hBE, secVCTildeA_apply]
    simp only [hAc, zero_apply, zero_mul, Finset.sum_const_zero, add_zero, smul_apply,
      smul_eq_mul, fderiv_secVC_linear_basis]; ring
  · intro a
    have hBB : HasFDerivAt (fun B' ↦ secVCBvec mu0 chiBar chi2Vec E B' a)
        (((1 / 2 : ℝ) * (secVCD mu0 chiBar chi2Vec E) ^ 2 * chi2Vec a) •
          ContinuousLinearMap.id ℝ ℝ) B :=
      ((ContinuousLinearMap.id ℝ ℝ).hasFDerivAt.const_mul
        ((1 / 2 : ℝ) * (secVCD mu0 chiBar chi2Vec E) ^ 2 * chi2Vec a)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun B' ↦ by
          simp only [secVCBvec_apply, ContinuousLinearMap.id_apply]; ring)
    have hAb : ∀ b : Fin 3, fderiv ℝ (fun _ : ℝ ↦ secVCA eps0 chi1 a b) B = 0 :=
      fun _ ↦ fderiv_const_apply _
    rw [hBB.fderiv]
    simp only [hAb, zero_apply, zero_mul, Finset.sum_const_zero, add_zero, smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, Pi.smul_apply, secVCBvec_apply]; ring
  · intro a
    have hDE := (hasFDerivAt_secVCD mu0 chiBar chi2Vec E hdenom).fderiv
    have h0E : fderiv ℝ (fun _ : Fin 3 → ℝ ↦ (0 : ℝ)) E = 0 := fderiv_const_apply 0
    rw [hDE, h0E]
    simp only [zero_add, zero_apply, zero_mul, Finset.sum_const_zero, smul_apply, smul_eq_mul,
      fderiv_secVC_linear_basis, Pi.smul_apply, secVCBvec_apply]; ring
  · have h0B : fderiv ℝ (fun _ : ℝ ↦ (0 : ℝ)) B = 0 := fderiv_const_apply 0
    have hDB : fderiv ℝ (fun _ : ℝ ↦ secVCD mu0 chiBar chi2Vec E) B = 0 := fderiv_const_apply _
    simp only [h0B, hDB, zero_apply, zero_mul, Finset.sum_const_zero, add_zero]

/-- Local chain-rule differentiation (`def_D;mu`, `def_H;mu`) for the Section V.C constitutive
functions `(secVCA, secVCBvec, 0, secVCD)` at any spacetime point `x` where `E` and `B` are
differentiable and $\mu_0(1 + \tilde{\chi}^{(1)}) + \chi^{(2)}_a E^a(x) \neq 0$. -/
theorem secVC_constitutive_chain_rule (eps0 mu0 chiBar : ℝ) (chi1 : Matrix (Fin 3) (Fin 3) ℝ)
    (chi2Vec : Fin 3 → ℝ) {E : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {B : (Fin 3 → ℝ) → ℝ}
    {x : Fin 3 → ℝ} (hE : DifferentiableAt ℝ E x) (hB : DifferentiableAt ℝ B x)
    (hdenom : mu0 * (1 + chiBar) + ∑ a : Fin 3, chi2Vec a * E x a ≠ 0) (m : Fin 3) :
    (∀ a : Fin 3, fderiv ℝ (fun y ↦ constitutiveD (secVCA eps0 chi1)
          (secVCBvec mu0 chiBar chi2Vec (E y) (B y)) (E y) (B y) a) x (Pi.single m 1) =
        (∑ c : Fin 3, secVCTildeA eps0 mu0 chiBar chi1 chi2Vec (E x) (B x) a c *
          fderiv ℝ (fun y ↦ E y c) x (Pi.single m 1)) +
          ((2 : ℝ) • secVCBvec mu0 chiBar chi2Vec (E x) (B x)) a *
            fderiv ℝ B x (Pi.single m 1)) ∧
    (fderiv ℝ (fun y ↦ constitutiveH 0 (E y) (secVCD mu0 chiBar chi2Vec (E y)) (B y)) x
        (Pi.single m 1) =
      (∑ c : Fin 3, ((-2 : ℝ) • secVCBvec mu0 chiBar chi2Vec (E x) (B x)) c *
        fderiv ℝ (fun y ↦ E y c) x (Pi.single m 1)) +
        secVCD mu0 chiBar chi2Vec (E x) * fderiv ℝ B x (Pi.single m 1)) := by
  have hE_comp : ∀ c : Fin 3, DifferentiableAt ℝ (fun y ↦ E y c) x :=
    fun c ↦ (differentiableAt_pi.mp hE) c
  have hD_at := (hasFDerivAt_secVCD mu0 chiBar chi2Vec (E x) hdenom).comp x hE.hasFDerivAt
  have hE_coord : ∀ c : Fin 3,
      (fderiv ℝ E x (Pi.single m 1)) c = fderiv ℝ (fun y ↦ E y c) x (Pi.single m 1) :=
    fun c ↦ by rw [fderiv_pi (fun j ↦ hE_comp j)]; rfl
  refine ⟨?_, ?_⟩
  · intro a
    have hBa_at : HasFDerivAt (fun y ↦ secVCBvec mu0 chiBar chi2Vec (E y) (B y) a) _ x :=
      (((hB.hasFDerivAt.const_mul (1 / 2 : ℝ)).fun_mul
        (hD_at.fun_mul hD_at)).mul_const (chi2Vec a)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ by
          simp only [secVCBvec_apply, Function.comp_apply]; ring)
    have hsum_at : HasFDerivAt (fun y ↦ ∑ c : Fin 3, secVCA eps0 chi1 a c * E y c)
        (∑ c : Fin 3, secVCA eps0 chi1 a c • fderiv ℝ (fun y ↦ E y c) x) x :=
      HasFDerivAt.fun_sum fun c _ ↦ (hE_comp c).hasFDerivAt.const_mul _
    have hD_tot : HasFDerivAt (fun y ↦ constitutiveD (secVCA eps0 chi1)
        (secVCBvec mu0 chiBar chi2Vec (E y) (B y)) (E y) (B y) a) _ x :=
      (hsum_at.fun_add (hB.hasFDerivAt.fun_mul hBa_at)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ by simp [constitutiveD_apply])
    rw [hD_tot.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, Function.comp_apply, smul_eq_mul, hE_coord,
      secVCTildeA_apply, Pi.smul_apply, secVCBvec_apply, Fin.sum_univ_three]; ring
  · have hH_tot : HasFDerivAt
        (fun y ↦ constitutiveH 0 (E y) (secVCD mu0 chiBar chi2Vec (E y)) (B y)) _ x :=
      (hD_at.fun_mul hB.hasFDerivAt).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ by simp [constitutiveH_apply])
    rw [hH_tot.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, Function.comp_apply, smul_eq_mul, hE_coord, Pi.smul_apply,
      secVCBvec_apply, Fin.sum_univ_three]; ring

/-- When $\chi^{(1)}_{ab}$ is spatial and $\chi^{(2)}_0 = 0$, the effective constitutive
tetrad $\{\tilde{\mathfrak{A}}^a{}_b, \tilde{\mathfrak{B}}^a, \tilde{\mathfrak{C}}_a,
\tilde{\mathfrak{D}}\}$ is purely spatial with respect to the rest-frame observer `stdObserver`. -/
theorem secVC_isSpatialTetrad (eps0 mu0 chiBar : ℝ)
    {chi1 : Matrix (Fin 3) (Fin 3) ℝ} (hchi1 : IsSpatialTensor stdObserver chi1)
    {chi2Vec : Fin 3 → ℝ} (hchi2 : chi2Vec 0 = 0) (E : Fin 3 → ℝ) (B : ℝ) :
    IsSpatialTetrad stdObserver (secVCTildeA eps0 mu0 chiBar chi1 chi2Vec E B)
      ((2 : ℝ) • secVCBvec mu0 chiBar chi2Vec E B)
      ((-2 : ℝ) • secVCBvec mu0 chiBar chi2Vec E B) := by
  have hchi1' := (isSpatialTensor_iff stdObserver chi1).mp hchi1
  have hchi1_row : ∀ b : Fin 3, chi1 0 b = 0 := fun b ↦ by
    simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_three] using congrFun hchi1'.1 b
  have hchi1_col : ∀ a : Fin 3, chi1 a 0 = 0 := fun a ↦ by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hchi1'.2 a
  rw [isSpatialTetrad_iff, isSpatialTensor_iff, isSpatialVec_iff, isSpatialCovec_iff]
  refine ⟨⟨?_, ?_⟩, by simp [hchi2], by simp [Fin.sum_univ_three, hchi2]⟩
  · ext b; fin_cases b <;>
      simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three, hchi1_row, hchi2]
  · ext a; fin_cases a <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hchi1_col, hchi2]

/-! ### Dimensionless Reduction and Phase Speed Formula -/

/-- Effective scalar permittivity $\varepsilon = \varepsilon_0(1 + \chi^{(1)})$ (`main.tex` 380). -/
def secVCEps (eps0 chi1Scalar : ℝ) : ℝ := eps0 * (1 + chi1Scalar)

theorem secVCEps_def (eps0 chi1Scalar : ℝ) :
    secVCEps eps0 chi1Scalar = eps0 * (1 + chi1Scalar) := by unfold secVCEps; rfl

@[simp] theorem secVCEps_apply (eps0 chi1Scalar : ℝ) :
    secVCEps eps0 chi1Scalar = eps0 * (1 + chi1Scalar) := by unfold secVCEps; rfl

/-- Effective scalar permeability $\mu = \mu_0(1 + \tilde{\chi}^{(1)})$ (`main.tex` line 380). -/
def secVCMu (mu0 chiBar : ℝ) : ℝ := mu0 * (1 + chiBar)

theorem secVCMu_def (mu0 chiBar : ℝ) :
    secVCMu mu0 chiBar = mu0 * (1 + chiBar) := by unfold secVCMu; rfl

@[simp] theorem secVCMu_apply (mu0 chiBar : ℝ) :
    secVCMu mu0 chiBar = mu0 * (1 + chiBar) := by unfold secVCMu; rfl

/-- Dimensionless electric field parameter $\tilde{E} = \chi_1 E / \mu$ (`main.tex` line 380). -/
noncomputable def secVCTildeE (mu0 chiBar chi1_ Ex : ℝ) : ℝ :=
  chi1_ * Ex / secVCMu mu0 chiBar

theorem secVCTildeE_def (mu0 chiBar chi1_ Ex : ℝ) :
    secVCTildeE mu0 chiBar chi1_ Ex = chi1_ * Ex / secVCMu mu0 chiBar := by
  unfold secVCTildeE; rfl

@[simp] theorem secVCTildeE_apply (mu0 chiBar chi1_ Ex : ℝ) :
    secVCTildeE mu0 chiBar chi1_ Ex = chi1_ * Ex / secVCMu mu0 chiBar := by
  unfold secVCTildeE; rfl

/-- Dimensionless magnetic field parameter $\tilde{B} = B \chi_1 / \sqrt{\varepsilon \mu^3}$
(`main.tex` line 380). -/
noncomputable def secVCTildeB (eps0 chi1Scalar mu0 chiBar chi1_ B : ℝ) : ℝ :=
  B * chi1_ / Real.sqrt (secVCEps eps0 chi1Scalar * secVCMu mu0 chiBar ^ 3)

theorem secVCTildeB_def (eps0 chi1Scalar mu0 chiBar chi1_ B : ℝ) :
    secVCTildeB eps0 chi1Scalar mu0 chiBar chi1_ B = B * chi1_ /
      Real.sqrt (secVCEps eps0 chi1Scalar * secVCMu mu0 chiBar ^ 3) := by unfold secVCTildeB; rfl

@[simp] theorem secVCTildeB_apply (eps0 chi1Scalar mu0 chiBar chi1_ B : ℝ) :
    secVCTildeB eps0 chi1Scalar mu0 chiBar chi1_ B = B * chi1_ /
      Real.sqrt (secVCEps eps0 chi1Scalar * secVCMu mu0 chiBar ^ 3) := by unfold secVCTildeB; rfl

/-- Coordinate-specialized effective permittivity $\tilde{\mathfrak{A}}$ for an $x$-aligned
electric field $E^a = (0, E_x, 0)$ and $\chi^{(2)}_a = (0, \chi_1, \chi_2)$. -/
noncomputable def secVCCoordTildeA (eps0 chi1Scalar mu0 chiBar chi1_ chi2_ Ex B : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  secVCTildeA eps0 mu0 chiBar (chi1Scalar • spatialProj stdObserver)
    ![0, chi1_, chi2_] ![0, Ex, 0] B

theorem secVCCoordTildeA_def (eps0 chi1Scalar mu0 chiBar chi1_ chi2_ Ex B : ℝ) :
    secVCCoordTildeA eps0 chi1Scalar mu0 chiBar chi1_ chi2_ Ex B = secVCTildeA eps0 mu0 chiBar
      (chi1Scalar • spatialProj stdObserver) ![0, chi1_, chi2_] ![0, Ex, 0] B := by
  unfold secVCCoordTildeA; rfl

@[simp] theorem secVCCoordTildeA_apply (eps0 chi1Scalar mu0 chiBar chi1_ chi2_ Ex B : ℝ)
    (a b : Fin 3) : secVCCoordTildeA eps0 chi1Scalar mu0 chiBar chi1_ chi2_ Ex B a b =
      secVCTildeA eps0 mu0 chiBar (chi1Scalar • spatialProj stdObserver)
        ![0, chi1_, chi2_] ![0, Ex, 0] B a b := by unfold secVCCoordTildeA; rfl

/-- Coordinate-specialized effective magnetic permittivity $\tilde{\mathfrak{B}} = 2\mathfrak{B}$
for $E^a = (0, E_x, 0)$ and $\chi^{(2)}_a = (0, \chi_1, \chi_2)$. -/
noncomputable def secVCCoordTildeB (mu0 chiBar chi1_ chi2_ Ex B : ℝ) : Fin 3 → ℝ :=
  (2 : ℝ) • secVCBvec mu0 chiBar ![0, chi1_, chi2_] ![0, Ex, 0] B

theorem secVCCoordTildeB_def (mu0 chiBar chi1_ chi2_ Ex B : ℝ) :
    secVCCoordTildeB mu0 chiBar chi1_ chi2_ Ex B =
      (2 : ℝ) • secVCBvec mu0 chiBar ![0, chi1_, chi2_] ![0, Ex, 0] B := by
  unfold secVCCoordTildeB; rfl

@[simp] theorem secVCCoordTildeB_apply (mu0 chiBar chi1_ chi2_ Ex B : ℝ) (a : Fin 3) :
    secVCCoordTildeB mu0 chiBar chi1_ chi2_ Ex B a =
      2 * secVCBvec mu0 chiBar ![0, chi1_, chi2_] ![0, Ex, 0] B a := by
  simp [secVCCoordTildeB_def]

/-- Coordinate-specialized effective electric permeability $\tilde{\mathfrak{C}} = -2\mathfrak{B}$
for $E^a = (0, E_x, 0)$ and $\chi^{(2)}_a = (0, \chi_1, \chi_2)$. -/
noncomputable def secVCCoordTildeC (mu0 chiBar chi1_ chi2_ Ex B : ℝ) : Fin 3 → ℝ :=
  (-2 : ℝ) • secVCBvec mu0 chiBar ![0, chi1_, chi2_] ![0, Ex, 0] B

theorem secVCCoordTildeC_def (mu0 chiBar chi1_ chi2_ Ex B : ℝ) :
    secVCCoordTildeC mu0 chiBar chi1_ chi2_ Ex B =
      (-2 : ℝ) • secVCBvec mu0 chiBar ![0, chi1_, chi2_] ![0, Ex, 0] B := by
  unfold secVCCoordTildeC; rfl

@[simp] theorem secVCCoordTildeC_apply (mu0 chiBar chi1_ chi2_ Ex B : ℝ) (a : Fin 3) :
    secVCCoordTildeC mu0 chiBar chi1_ chi2_ Ex B a =
      -2 * secVCBvec mu0 chiBar ![0, chi1_, chi2_] ![0, Ex, 0] B a := by
  simp [secVCCoordTildeC_def]

/-- Coordinate-specialized inverse magnetic permeability $\tilde{\mathfrak{D}}$ for
$E^a = (0, E_x, 0)$ and $\chi^{(2)}_a = (0, \chi_1, \chi_2)$. -/
noncomputable def secVCCoordTildeD (mu0 chiBar chi1_ chi2_ Ex : ℝ) : ℝ :=
  secVCD mu0 chiBar ![0, chi1_, chi2_] ![0, Ex, 0]

theorem secVCCoordTildeD_def (mu0 chiBar chi1_ chi2_ Ex : ℝ) :
    secVCCoordTildeD mu0 chiBar chi1_ chi2_ Ex =
      secVCD mu0 chiBar ![0, chi1_, chi2_] ![0, Ex, 0] := by unfold secVCCoordTildeD; rfl

@[simp] theorem secVCCoordTildeD_apply (mu0 chiBar chi1_ chi2_ Ex : ℝ) :
    secVCCoordTildeD mu0 chiBar chi1_ chi2_ Ex =
      secVCD mu0 chiBar ![0, chi1_, chi2_] ![0, Ex, 0] := by unfold secVCCoordTildeD; rfl

/-- Dimensionless discriminant factor
$\Delta = (\tilde{E} + 1)^3 - \tilde{B}^2 (\cos\phi + r \sin\phi)^2$. -/
noncomputable def secVCDelta (tildeE tildeB r phi : ℝ) : ℝ :=
  (tildeE + 1) ^ 3 - tildeB ^ 2 * (Real.cos phi + r * Real.sin phi) ^ 2

theorem secVCDelta_def (tildeE tildeB r phi : ℝ) : secVCDelta tildeE tildeB r phi =
    (tildeE + 1) ^ 3 - tildeB ^ 2 * (Real.cos phi + r * Real.sin phi) ^ 2 := by
  unfold secVCDelta; rfl

@[simp] theorem secVCDelta_apply (tildeE tildeB r phi : ℝ) : secVCDelta tildeE tildeB r phi =
    (tildeE + 1) ^ 3 - tildeB ^ 2 * (Real.cos phi + r * Real.sin phi) ^ 2 := by
  unfold secVCDelta; rfl

theorem secVCDelta_shift_pi (tildeE tildeB r phi : ℝ) :
    secVCDelta tildeE tildeB r (phi + Real.pi) = secVCDelta tildeE tildeB r phi := by
  simp only [secVCDelta_apply, Real.cos_add_pi, Real.sin_add_pi]; ring

/-- Upper dimensionless normalized phase speed $\sqrt{\mu\varepsilon}\,v_\varphi^+$. -/
noncomputable def secVCPhaseSpeedPlus (tildeE tildeB r phi : ℝ) : ℝ :=
  (tildeE + 1) * (tildeB * (r * Real.cos phi - Real.sin phi) +
    Real.sqrt (secVCDelta tildeE tildeB r phi)) /
    ((tildeE + 1) ^ 3 - (1 + r ^ 2) * tildeB ^ 2)

theorem secVCPhaseSpeedPlus_def (tildeE tildeB r phi : ℝ) :
    secVCPhaseSpeedPlus tildeE tildeB r phi = (tildeE + 1) *
      (tildeB * (r * Real.cos phi - Real.sin phi) + Real.sqrt (secVCDelta tildeE tildeB r phi)) /
      ((tildeE + 1) ^ 3 - (1 + r ^ 2) * tildeB ^ 2) := by unfold secVCPhaseSpeedPlus; rfl

@[simp] theorem secVCPhaseSpeedPlus_apply (tildeE tildeB r phi : ℝ) :
    secVCPhaseSpeedPlus tildeE tildeB r phi = (tildeE + 1) *
      (tildeB * (r * Real.cos phi - Real.sin phi) + Real.sqrt (secVCDelta tildeE tildeB r phi)) /
      ((tildeE + 1) ^ 3 - (1 + r ^ 2) * tildeB ^ 2) := by unfold secVCPhaseSpeedPlus; rfl

/-- Lower dimensionless normalized phase speed $\sqrt{\mu\varepsilon}\,v_\varphi^-$. -/
noncomputable def secVCPhaseSpeedMinus (tildeE tildeB r phi : ℝ) : ℝ :=
  (tildeE + 1) * (tildeB * (r * Real.cos phi - Real.sin phi) -
    Real.sqrt (secVCDelta tildeE tildeB r phi)) /
    ((tildeE + 1) ^ 3 - (1 + r ^ 2) * tildeB ^ 2)

theorem secVCPhaseSpeedMinus_def (tildeE tildeB r phi : ℝ) :
    secVCPhaseSpeedMinus tildeE tildeB r phi = (tildeE + 1) *
      (tildeB * (r * Real.cos phi - Real.sin phi) - Real.sqrt (secVCDelta tildeE tildeB r phi)) /
      ((tildeE + 1) ^ 3 - (1 + r ^ 2) * tildeB ^ 2) := by unfold secVCPhaseSpeedMinus; rfl

@[simp] theorem secVCPhaseSpeedMinus_apply (tildeE tildeB r phi : ℝ) :
    secVCPhaseSpeedMinus tildeE tildeB r phi = (tildeE + 1) *
      (tildeB * (r * Real.cos phi - Real.sin phi) - Real.sqrt (secVCDelta tildeE tildeB r phi)) /
      ((tildeE + 1) ^ 3 - (1 + r ^ 2) * tildeB ^ 2) := by unfold secVCPhaseSpeedMinus; rfl

private lemma secVCD_dimless {mu0 chiBar chi1_ chi2_ Ex : ℝ} (hmu : secVCMu mu0 chiBar ≠ 0) :
    secVCCoordTildeD mu0 chiBar chi1_ chi2_ Ex =
      (secVCMu mu0 chiBar * (secVCTildeE mu0 chiBar chi1_ Ex + 1))⁻¹ := by
  rw [secVCCoordTildeD_apply, secVCD_apply, secVCTildeE_apply]
  simp only [Matrix.cons_val_zero, mul_zero, Matrix.cons_val_one, Matrix.cons_val, zero_add,
    add_zero, ← secVCMu_apply]
  congr 1; field_simp [hmu]; ring

private lemma secVC_sqrt_eps_mu_cubed {eps mu : ℝ} (hmu : 0 < mu) :
    Real.sqrt (eps * mu ^ 3) = Real.sqrt (eps / mu) * mu ^ 2 := by
  rw [show eps * mu ^ 3 = (eps / mu) * (mu ^ 2) ^ 2 by field_simp [hmu.ne'],
    Real.sqrt_mul' (eps / mu) (sq_nonneg (mu ^ 2)), Real.sqrt_sq (sq_nonneg mu)]

private lemma secVC_B_mul_chi1 {eps0 chi1Scalar mu0 chiBar chi1_ B : ℝ}
    (heps : 0 < secVCEps eps0 chi1Scalar) (hmu : 0 < secVCMu mu0 chiBar) :
    B * chi1_ = secVCTildeB eps0 chi1Scalar mu0 chiBar chi1_ B *
      Real.sqrt (secVCEps eps0 chi1Scalar * secVCMu mu0 chiBar ^ 3) := by
  have hs : 0 < Real.sqrt (secVCEps eps0 chi1Scalar * secVCMu mu0 chiBar ^ 3) :=
    Real.sqrt_pos.mpr (by positivity)
  rw [secVCTildeB_apply, div_mul_cancel₀ _ hs.ne']

private lemma secVC_Bvec_coords {eps0 chi1Scalar mu0 chiBar chi1_ chi2_ Ex B : ℝ}
    (heps : 0 < secVCEps eps0 chi1Scalar) (hmu : 0 < secVCMu mu0 chiBar) (hchi1 : chi1_ ≠ 0) :
    let lam := Real.sqrt (secVCEps eps0 chi1Scalar / secVCMu mu0 chiBar) *
      secVCTildeB eps0 chi1Scalar mu0 chiBar chi1_ B / (secVCTildeE mu0 chiBar chi1_ Ex + 1) ^ 2
    secVCCoordTildeB mu0 chiBar chi1_ chi2_ Ex B = ![0, lam, (chi2_ / chi1_) * lam] := by
  dsimp only
  set eps := secVCEps eps0 chi1Scalar; set mu := secVCMu mu0 chiBar
  set tildeE := secVCTildeE mu0 chiBar chi1_ Ex
  set tildeB := secVCTildeB eps0 chi1Scalar mu0 chiBar chi1_ B
  set lam := Real.sqrt (eps / mu) * tildeB / (tildeE + 1) ^ 2
  have hD : secVCCoordTildeD mu0 chiBar chi1_ chi2_ Ex = (mu * (tildeE + 1))⁻¹ :=
    secVCD_dimless hmu.ne'
  have hlam : B * (mu * (tildeE + 1))⁻¹ ^ 2 * chi1_ = lam := by
    by_cases hE1 : tildeE + 1 = 0
    · simp [lam, hE1]
    · have h1 := secVC_B_mul_chi1 (chi1_ := chi1_) (B := B) heps hmu
      rw [show B * (mu * (tildeE + 1))⁻¹ ^ 2 * chi1_ =
          (B * chi1_) * (mu * (tildeE + 1))⁻¹ ^ 2 by ring, h1, secVC_sqrt_eps_mu_cubed hmu]
      dsimp [tildeB, lam]; field_simp [hmu.ne', hE1]; ring
  have hrlam : B * (mu * (tildeE + 1))⁻¹ ^ 2 * chi2_ = (chi2_ / chi1_) * lam := by
    rw [← hlam]; field_simp [hchi1]
  ext a; fin_cases a
  · simp [secVCCoordTildeB_apply]
  · rw [secVCCoordTildeB_apply, secVCBvec_apply, ← secVCCoordTildeD_apply, hD]; dsimp; linarith
  · rw [secVCCoordTildeB_apply, secVCBvec_apply, ← secVCCoordTildeD_apply, hD]; dsimp; linarith

private lemma secVC_tildeA_coords {eps0 chi1Scalar mu0 chiBar chi1_ chi2_ Ex B : ℝ}
    (heps : 0 < secVCEps eps0 chi1Scalar) (hmu : 0 < secVCMu mu0 chiBar) (hchi1 : chi1_ ≠ 0) :
    let eps := secVCEps eps0 chi1Scalar
    let r := chi2_ / chi1_
    let kap := eps * secVCTildeB eps0 chi1Scalar mu0 chiBar chi1_ B ^ 2 /
      (secVCTildeE mu0 chiBar chi1_ Ex + 1) ^ 3
    secVCCoordTildeA eps0 chi1Scalar mu0 chiBar chi1_ chi2_ Ex B =
      Matrix.of ![
        ![0, 0, 0],
        ![0, eps - kap, -(r * kap)],
        ![0, -(r * kap), eps - r ^ 2 * kap]] := by
  dsimp only
  set eps := secVCEps eps0 chi1Scalar; set mu := secVCMu mu0 chiBar
  set tildeE := secVCTildeE mu0 chiBar chi1_ Ex
  set tildeB := secVCTildeB eps0 chi1Scalar mu0 chiBar chi1_ B
  set r := chi2_ / chi1_; set kap := eps * tildeB ^ 2 / (tildeE + 1) ^ 3
  have hD : secVCCoordTildeD mu0 chiBar chi1_ chi2_ Ex = (mu * (tildeE + 1))⁻¹ :=
    secVCD_dimless hmu.ne'
  have hk11 : B ^ 2 * (mu * (tildeE + 1))⁻¹ ^ 3 * (chi1_ * chi1_) = kap := by
    by_cases hE1 : tildeE + 1 = 0
    · simp [kap, hE1]
    · have h1 := secVC_B_mul_chi1 (chi1_ := chi1_) (B := B) heps hmu
      have hsq : Real.sqrt (eps * mu ^ 3) ^ 2 = eps * mu ^ 3 := Real.sq_sqrt (by positivity)
      rw [show B ^ 2 * (mu * (tildeE + 1))⁻¹ ^ 3 * (chi1_ * chi1_) =
          (B * chi1_) ^ 2 / (mu * (tildeE + 1)) ^ 3 by rw [inv_pow]; ring, h1, mul_pow, hsq]
      dsimp [tildeB, kap]; field_simp [hmu.ne', hE1]
  have hk12 : B ^ 2 * (mu * (tildeE + 1))⁻¹ ^ 3 * (chi1_ * chi2_) = r * kap := by
    rw [← hk11]; dsimp [r]; field_simp [hchi1]
  have hk22 : B ^ 2 * (mu * (tildeE + 1))⁻¹ ^ 3 * (chi2_ * chi2_) = r ^ 2 * kap := by
    rw [← hk11]; dsimp [r]; field_simp [hchi1]
  have hA_diag : ∀ a b : Fin 3,
      secVCA eps0 (chi1Scalar • spatialProj stdObserver) a b =
        if a = b ∧ a ≠ 0 then eps else 0 := fun a b ↦ by
    fin_cases a <;> fin_cases b <;> simp [eps]
  ext a b
  rw [secVCCoordTildeA_apply, secVCTildeA_apply, hA_diag, ← secVCCoordTildeD_apply, hD]
  fin_cases a <;> fin_cases b <;> try (simp; done)
  · change eps - B ^ 2 * (mu * (tildeE + 1))⁻¹ ^ 3 * (chi1_ * chi1_) = eps - kap
    linear_combination -hk11
  · change 0 - B ^ 2 * (mu * (tildeE + 1))⁻¹ ^ 3 * (chi1_ * chi2_) = -(r * kap)
    linear_combination -hk12
  · change 0 - B ^ 2 * (mu * (tildeE + 1))⁻¹ ^ 3 * (chi2_ * chi1_) = -(r * kap)
    linear_combination -hk12
  · change eps - B ^ 2 * (mu * (tildeE + 1))⁻¹ ^ 3 * (chi2_ * chi2_) = eps - r ^ 2 * kap
    linear_combination -hk22

private lemma dispAlpha_of_coords (eps tildeE tildeB r : ℝ) (hE1 : tildeE + 1 ≠ 0) :
    let kap := eps * tildeB ^ 2 / (tildeE + 1) ^ 3
    dispAlpha (Matrix.of ![![0, 0, 0], ![0, eps - kap, -(r * kap)],
      ![0, -(r * kap), eps - r ^ 2 * kap]]) =
      eps ^ 2 * ((tildeE + 1) ^ 3 - (1 + r ^ 2) * tildeB ^ 2) / (tildeE + 1) ^ 3 := by
  intro kap; rw [dispAlpha_def, fresnelSecondInvariant_apply]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  dsimp [kap]; field_simp [hE1]; ring

private lemma dispBeta_of_coords (eps mu tildeE tildeB r phi : ℝ) (hE1 : tildeE + 1 ≠ 0) :
    let kap := eps * tildeB ^ 2 / (tildeE + 1) ^ 3
    let lam := Real.sqrt (eps / mu) * tildeB / (tildeE + 1) ^ 2
    dispBeta (Matrix.of ![![0, 0, 0], ![0, eps - kap, -(r * kap)],
        ![0, -(r * kap), eps - r ^ 2 * kap]])
      ![0, lam, r * lam] (-![0, lam, r * lam]) ![0, Real.sin phi, -Real.cos phi] =
      2 * eps * Real.sqrt (eps / mu) * tildeB * (r * Real.cos phi - Real.sin phi) /
        (tildeE + 1) ^ 2 := by
  intro kap lam; rw [dispBeta_def]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, magnetoElectricMixed_apply,
    Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, lowerIndex_apply, Pi.neg_apply]
  dsimp [kap, lam]; field_simp [hE1]; ring

private lemma Aqq_of_coords (eps tildeE tildeB r phi : ℝ) (hE1 : tildeE + 1 ≠ 0) :
    let kap := eps * tildeB ^ 2 / (tildeE + 1) ^ 3
    let qhat : Fin 3 → ℝ := ![0, Real.cos phi, Real.sin phi]
    (∑ a : Fin 3, ∑ b : Fin 3, lowerIndex qhat a *
      (Matrix.of ![![0, 0, 0], ![0, eps - kap, -(r * kap)],
        ![0, -(r * kap), eps - r ^ 2 * kap]]) a b * qhat b) =
      eps * secVCDelta tildeE tildeB r phi / (tildeE + 1) ^ 3 := by
  intro kap qhat; have htrig := Real.cos_sq_add_sin_sq phi; rw [secVCDelta_apply]
  simp only [Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, lowerIndex_apply, qhat]
  dsimp [kap]; field_simp [hE1]; linear_combination eps * (tildeE + 1) ^ 3 * htrig

private lemma dispGamma_of_coords {eps mu : ℝ} (heps : 0 ≤ eps) (hmu : 0 < mu)
    (tildeE tildeB r phi : ℝ) (hE1 : tildeE + 1 ≠ 0) :
    let kap := eps * tildeB ^ 2 / (tildeE + 1) ^ 3
    let lam := Real.sqrt (eps / mu) * tildeB / (tildeE + 1) ^ 2
    dispGamma (Matrix.of ![![0, 0, 0], ![0, eps - kap, -(r * kap)],
        ![0, -(r * kap), eps - r ^ 2 * kap]])
      ![0, lam, r * lam] (-![0, lam, r * lam]) (mu * (tildeE + 1))⁻¹
      ![0, Real.cos phi, Real.sin phi] ![0, Real.sin phi, -Real.cos phi] =
      eps / (mu * (tildeE + 1)) := by
  intro kap lam
  have hsq : Real.sqrt (eps / mu) ^ 2 = eps / mu := Real.sq_sqrt (div_nonneg heps hmu.le)
  have hfres : fresnelSecondInvariant (magnetoElectricMixed ![0, lam, r * lam]
      (-![0, lam, r * lam]) ![0, Real.sin phi, -Real.cos phi]) =
      -(eps / mu) * tildeB ^ 2 * (Real.cos phi + r * Real.sin phi) ^ 2 / (tildeE + 1) ^ 4 := by
    have hfac : fresnelSecondInvariant (magnetoElectricMixed ![0, lam, r * lam]
        (-![0, lam, r * lam]) ![0, Real.sin phi, -Real.cos phi]) =
        -(lam ^ 2 * (Real.cos phi + r * Real.sin phi) ^ 2) := by
      simp only [fresnelSecondInvariant_apply, magnetoElectricMixed_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, lowerIndex_apply, Pi.neg_apply]; ring
    rw [hfac]; dsimp [lam]; rw [div_pow, mul_pow, hsq]; ring
  rw [dispGamma_def, Aqq_of_coords eps tildeE tildeB r phi hE1, hfres, secVCDelta_apply]
  field_simp [hmu.ne', hE1]; ring

/-- Dimensionless reduction of `dispAlpha` for the Section V.C magneto-electric medium. -/
theorem secVC_dispAlpha {eps0 chi1Scalar mu0 chiBar chi1_ chi2_ Ex B : ℝ}
    (heps : 0 < secVCEps eps0 chi1Scalar) (hmu : 0 < secVCMu mu0 chiBar)
    (hchi1 : chi1_ ≠ 0) (hE1 : secVCTildeE mu0 chiBar chi1_ Ex + 1 ≠ 0) :
    dispAlpha (secVCCoordTildeA eps0 chi1Scalar mu0 chiBar chi1_ chi2_ Ex B) =
      secVCEps eps0 chi1Scalar ^ 2 * ((secVCTildeE mu0 chiBar chi1_ Ex + 1) ^ 3 -
          (1 + (chi2_ / chi1_) ^ 2) * secVCTildeB eps0 chi1Scalar mu0 chiBar chi1_ B ^ 2) /
        (secVCTildeE mu0 chiBar chi1_ Ex + 1) ^ 3 := by
  rw [secVC_tildeA_coords heps hmu hchi1]; exact dispAlpha_of_coords _ _ _ _ hE1

/-- Dimensionless reduction of `dispBeta` for the Section V.C magneto-electric medium. -/
theorem secVC_dispBeta {eps0 chi1Scalar mu0 chiBar chi1_ chi2_ Ex B : ℝ}
    (heps : 0 < secVCEps eps0 chi1Scalar) (hmu : 0 < secVCMu mu0 chiBar)
    (hchi1 : chi1_ ≠ 0) (hE1 : secVCTildeE mu0 chiBar chi1_ Ex + 1 ≠ 0) (phi : ℝ) :
    dispBeta (secVCCoordTildeA eps0 chi1Scalar mu0 chiBar chi1_ chi2_ Ex B)
        (secVCCoordTildeB mu0 chiBar chi1_ chi2_ Ex B)
        (secVCCoordTildeC mu0 chiBar chi1_ chi2_ Ex B)
        (orthWaveDir stdObserver ![0, Real.cos phi, Real.sin phi]) =
      2 * secVCEps eps0 chi1Scalar * Real.sqrt (secVCEps eps0 chi1Scalar / secVCMu mu0 chiBar) *
        secVCTildeB eps0 chi1Scalar mu0 chiBar chi1_ B *
        ((chi2_ / chi1_) * Real.cos phi - Real.sin phi) /
        (secVCTildeE mu0 chiBar chi1_ Ex + 1) ^ 2 := by
  have hC : secVCCoordTildeC mu0 chiBar chi1_ chi2_ Ex B =
      -secVCCoordTildeB mu0 chiBar chi1_ chi2_ Ex B := by ext a; simp
  rw [secVC_tildeA_coords heps hmu hchi1, hC,
    secVC_Bvec_coords (eps0 := eps0) (chi1Scalar := chi1Scalar) heps hmu hchi1,
    orthWaveDir_restFrame phi]
  exact dispBeta_of_coords _ _ _ _ _ phi hE1

/-- Dimensionless reduction of `dispGamma` for the Section V.C magneto-electric medium. -/
theorem secVC_dispGamma {eps0 chi1Scalar mu0 chiBar chi1_ chi2_ Ex B : ℝ}
    (heps : 0 < secVCEps eps0 chi1Scalar) (hmu : 0 < secVCMu mu0 chiBar)
    (hchi1 : chi1_ ≠ 0) (hE1 : secVCTildeE mu0 chiBar chi1_ Ex + 1 ≠ 0) (phi : ℝ) :
    let qhat : Fin 3 → ℝ := ![0, Real.cos phi, Real.sin phi]
    dispGamma (secVCCoordTildeA eps0 chi1Scalar mu0 chiBar chi1_ chi2_ Ex B)
        (secVCCoordTildeB mu0 chiBar chi1_ chi2_ Ex B)
        (secVCCoordTildeC mu0 chiBar chi1_ chi2_ Ex B)
        (secVCCoordTildeD mu0 chiBar chi1_ chi2_ Ex) qhat (orthWaveDir stdObserver qhat) =
      secVCEps eps0 chi1Scalar / (secVCMu mu0 chiBar * (secVCTildeE mu0 chiBar chi1_ Ex + 1)) := by
  dsimp only
  have hC : secVCCoordTildeC mu0 chiBar chi1_ chi2_ Ex B =
      -secVCCoordTildeB mu0 chiBar chi1_ chi2_ Ex B := by ext a; simp
  rw [secVC_tildeA_coords heps hmu hchi1, hC,
    secVC_Bvec_coords (eps0 := eps0) (chi1Scalar := chi1Scalar) heps hmu hchi1,
    secVCD_dimless hmu.ne', orthWaveDir_restFrame phi]
  exact dispGamma_of_coords heps.le hmu _ _ _ phi hE1

private lemma discriminant_of_dimless {eps mu : ℝ} (heps : 0 ≤ eps) (hmu : 0 < mu)
    (tildeE tildeB r phi : ℝ) (hE1 : tildeE + 1 ≠ 0) :
    (2 * eps * Real.sqrt (eps / mu) * tildeB * (r * Real.cos phi - Real.sin phi) /
        (tildeE + 1) ^ 2) ^ 2 + 4 * (eps ^ 2 * ((tildeE + 1) ^ 3 -
          (1 + r ^ 2) * tildeB ^ 2) / (tildeE + 1) ^ 3) * (eps / (mu * (tildeE + 1))) =
      4 * eps ^ 3 / (mu * (tildeE + 1) ^ 4) * secVCDelta tildeE tildeB r phi := by
  have hsq : Real.sqrt (eps / mu) ^ 2 = eps / mu := Real.sq_sqrt (div_nonneg heps hmu.le)
  have htrig := Real.cos_sq_add_sin_sq phi
  rw [secVCDelta_apply]; field_simp [hmu.ne', hE1]; rw [hsq]; field_simp [hmu.ne']
  linear_combination 4 * eps ^ 3 * tildeB ^ 2 * (1 + r ^ 2) * htrig

/-- Dimensionless factorization of the quadratic dispersion discriminant
$\beta^2 + 4\alpha\gamma = \frac{4\varepsilon^3}{\mu(\tilde{E}+1)^4} \Delta$. -/
theorem secVC_discriminant {eps0 chi1Scalar mu0 chiBar chi1_ chi2_ Ex B : ℝ}
    (heps : 0 < secVCEps eps0 chi1Scalar) (hmu : 0 < secVCMu mu0 chiBar)
    (hchi1 : chi1_ ≠ 0) (hE1 : secVCTildeE mu0 chiBar chi1_ Ex + 1 ≠ 0) (phi : ℝ) :
    let qhat : Fin 3 → ℝ := ![0, Real.cos phi, Real.sin phi]
    let phat := orthWaveDir stdObserver qhat
    dispBeta (secVCCoordTildeA eps0 chi1Scalar mu0 chiBar chi1_ chi2_ Ex B)
        (secVCCoordTildeB mu0 chiBar chi1_ chi2_ Ex B)
        (secVCCoordTildeC mu0 chiBar chi1_ chi2_ Ex B) phat ^ 2 +
      4 * dispAlpha (secVCCoordTildeA eps0 chi1Scalar mu0 chiBar chi1_ chi2_ Ex B) *
        dispGamma (secVCCoordTildeA eps0 chi1Scalar mu0 chiBar chi1_ chi2_ Ex B)
          (secVCCoordTildeB mu0 chiBar chi1_ chi2_ Ex B)
          (secVCCoordTildeC mu0 chiBar chi1_ chi2_ Ex B)
          (secVCCoordTildeD mu0 chiBar chi1_ chi2_ Ex) qhat phat =
      4 * secVCEps eps0 chi1Scalar ^ 3 /
          (secVCMu mu0 chiBar * (secVCTildeE mu0 chiBar chi1_ Ex + 1) ^ 4) *
        secVCDelta (secVCTildeE mu0 chiBar chi1_ Ex)
          (secVCTildeB eps0 chi1Scalar mu0 chiBar chi1_ B) (chi2_ / chi1_) phi := by
  dsimp only
  rw [secVC_dispAlpha heps hmu hchi1 hE1, secVC_dispBeta heps hmu hchi1 hE1 phi,
    secVC_dispGamma heps hmu hchi1 hE1 phi]
  exact discriminant_of_dimless heps.le hmu _ _ _ phi hE1

private lemma secVC_phaseSpeed_aux {eps mu : ℝ} (heps : 0 < eps) (hmu : 0 < mu)
    {tildeE tildeB r phi s : ℝ} (hE1 : tildeE + 1 ≠ 0)
    (hden : (tildeE + 1) ^ 3 - (1 + r ^ 2) * tildeB ^ 2 ≠ 0) :
    let alpha := eps ^ 2 * ((tildeE + 1) ^ 3 - (1 + r ^ 2) * tildeB ^ 2) / (tildeE + 1) ^ 3
    let beta := 2 * eps * Real.sqrt (eps / mu) * tildeB * (r * Real.cos phi - Real.sin phi) /
      (tildeE + 1) ^ 2
    let disc := 4 * eps ^ 3 / (mu * (tildeE + 1) ^ 4) * secVCDelta tildeE tildeB r phi
    Real.sqrt (mu * eps) * ((beta + s * Real.sqrt disc) / (2 * alpha)) =
      (tildeE + 1) * (tildeB * (r * Real.cos phi - Real.sin phi) +
        s * Real.sqrt (secVCDelta tildeE tildeB r phi)) /
        ((tildeE + 1) ^ 3 - (1 + r ^ 2) * tildeB ^ 2) := by
  intro alpha beta disc
  have hpref : Real.sqrt (4 * eps ^ 3 / (mu * (tildeE + 1) ^ 4)) =
      2 * eps * Real.sqrt (eps / mu) / (tildeE + 1) ^ 2 := by
    rw [show 4 * eps ^ 3 / (mu * (tildeE + 1) ^ 4) =
          (eps / mu) * (2 * eps / (tildeE + 1) ^ 2) ^ 2 by field_simp [hmu.ne', hE1]; ring,
      Real.sqrt_mul' (eps / mu) (sq_nonneg _), Real.sqrt_sq (by positivity)]; ring
  have hsp : Real.sqrt disc = 2 * eps * Real.sqrt (eps / mu) / (tildeE + 1) ^ 2 *
      Real.sqrt (secVCDelta tildeE tildeB r phi) := by
    dsimp [disc]; rw [Real.sqrt_mul (by positivity), hpref]
  have hsq_me : Real.sqrt (mu * eps) * Real.sqrt (eps / mu) = eps := by
    rw [← Real.sqrt_mul (by positivity),
      show mu * eps * (eps / mu) = eps ^ 2 by field_simp [hmu.ne'], Real.sqrt_sq heps.le]
  set X := tildeB * (r * Real.cos phi - Real.sin phi) +
    s * Real.sqrt (secVCDelta tildeE tildeB r phi)
  have hnum : beta + s * Real.sqrt disc =
      (2 * eps * Real.sqrt (eps / mu) / (tildeE + 1) ^ 2) * X := by
    rw [hsp]; dsimp [beta, X]; ring
  rw [hnum]
  calc Real.sqrt (mu * eps) * (((2 * eps * Real.sqrt (eps / mu) / (tildeE + 1) ^ 2) * X) /
          (2 * alpha))
      = (Real.sqrt (mu * eps) * Real.sqrt (eps / mu)) *
          ((2 * eps / (tildeE + 1) ^ 2 * X) / (2 * alpha)) := by ring
    _ = eps * ((2 * eps / (tildeE + 1) ^ 2 * X) / (2 * alpha)) := by rw [hsq_me]
    _ = (tildeE + 1) * X / ((tildeE + 1) ^ 3 - (1 + r ^ 2) * tildeB ^ 2) := by
          dsimp [alpha]; field_simp [heps.ne', hE1, hden]

/-- Upper phase speed formula (`main.tex` line 378) for the Section V.C magneto-electric medium. -/
theorem secVC_phaseSpeed_plus {eps0 chi1Scalar mu0 chiBar chi1_ chi2_ Ex B : ℝ}
    (heps : 0 < secVCEps eps0 chi1Scalar) (hmu : 0 < secVCMu mu0 chiBar)
    (hchi1 : chi1_ ≠ 0) (hE1 : secVCTildeE mu0 chiBar chi1_ Ex + 1 ≠ 0) (phi : ℝ)
    (hden : (secVCTildeE mu0 chiBar chi1_ Ex + 1) ^ 3 - (1 + (chi2_ / chi1_) ^ 2) *
        secVCTildeB eps0 chi1Scalar mu0 chiBar chi1_ B ^ 2 ≠ 0) :
    Real.sqrt (secVCMu mu0 chiBar * secVCEps eps0 chi1Scalar) *
        phaseSpeedPlus (dispAlpha (secVCCoordTildeA eps0 chi1Scalar mu0 chiBar chi1_ chi2_ Ex B))
          (dispBeta (secVCCoordTildeA eps0 chi1Scalar mu0 chiBar chi1_ chi2_ Ex B)
            (secVCCoordTildeB mu0 chiBar chi1_ chi2_ Ex B)
            (secVCCoordTildeC mu0 chiBar chi1_ chi2_ Ex B)
            (orthWaveDir stdObserver ![0, Real.cos phi, Real.sin phi]))
          (dispGamma (secVCCoordTildeA eps0 chi1Scalar mu0 chiBar chi1_ chi2_ Ex B)
            (secVCCoordTildeB mu0 chiBar chi1_ chi2_ Ex B)
            (secVCCoordTildeC mu0 chiBar chi1_ chi2_ Ex B)
            (secVCCoordTildeD mu0 chiBar chi1_ chi2_ Ex) ![0, Real.cos phi, Real.sin phi]
            (orthWaveDir stdObserver ![0, Real.cos phi, Real.sin phi])) =
      secVCPhaseSpeedPlus (secVCTildeE mu0 chiBar chi1_ Ex)
        (secVCTildeB eps0 chi1Scalar mu0 chiBar chi1_ B) (chi2_ / chi1_) phi := by
  rw [phaseSpeedPlus_def, secVC_discriminant heps hmu hchi1 hE1 phi,
    secVC_dispAlpha heps hmu hchi1 hE1, secVC_dispBeta heps hmu hchi1 hE1 phi,
    secVCPhaseSpeedPlus_apply]
  simpa using secVC_phaseSpeed_aux heps hmu (s := 1) hE1 hden

/-- Lower phase speed formula (`main.tex` line 378) for the Section V.C magneto-electric medium. -/
theorem secVC_phaseSpeed_minus {eps0 chi1Scalar mu0 chiBar chi1_ chi2_ Ex B : ℝ}
    (heps : 0 < secVCEps eps0 chi1Scalar) (hmu : 0 < secVCMu mu0 chiBar)
    (hchi1 : chi1_ ≠ 0) (hE1 : secVCTildeE mu0 chiBar chi1_ Ex + 1 ≠ 0)
    (hden : (secVCTildeE mu0 chiBar chi1_ Ex + 1) ^ 3 - (1 + (chi2_ / chi1_) ^ 2) *
        secVCTildeB eps0 chi1Scalar mu0 chiBar chi1_ B ^ 2 ≠ 0) (phi : ℝ) :
    let q : Fin 3 → ℝ := ![0, Real.cos phi, Real.sin phi]
    Real.sqrt (secVCMu mu0 chiBar * secVCEps eps0 chi1Scalar) *
        phaseSpeedMinus (dispAlpha (secVCCoordTildeA eps0 chi1Scalar mu0 chiBar chi1_ chi2_ Ex B))
          (dispBeta (secVCCoordTildeA eps0 chi1Scalar mu0 chiBar chi1_ chi2_ Ex B)
            (secVCCoordTildeB mu0 chiBar chi1_ chi2_ Ex B)
            (secVCCoordTildeC mu0 chiBar chi1_ chi2_ Ex B) (orthWaveDir stdObserver q))
          (dispGamma (secVCCoordTildeA eps0 chi1Scalar mu0 chiBar chi1_ chi2_ Ex B)
            (secVCCoordTildeB mu0 chiBar chi1_ chi2_ Ex B)
            (secVCCoordTildeC mu0 chiBar chi1_ chi2_ Ex B)
            (secVCCoordTildeD mu0 chiBar chi1_ chi2_ Ex) q (orthWaveDir stdObserver q)) =
      secVCPhaseSpeedMinus (secVCTildeE mu0 chiBar chi1_ Ex)
        (secVCTildeB eps0 chi1Scalar mu0 chiBar chi1_ B) (chi2_ / chi1_) phi := by
  dsimp only
  rw [phaseSpeedMinus_def, secVC_discriminant heps hmu hchi1 hE1 phi,
    secVC_dispAlpha heps hmu hchi1 hE1, secVC_dispBeta heps hmu hchi1 hE1 phi,
    secVCPhaseSpeedMinus_apply]
  simpa [sub_eq_add_neg] using secVC_phaseSpeed_aux heps hmu (s := -1) hE1 hden

/-- Spatial inversion $\phi \mapsto \phi + \pi$ maps $v_\varphi^\pm(\phi + \pi) =
-v_\varphi^\mp(\phi)$ (`main.tex` lines 394, 400). -/
theorem secVC_phaseSpeed_shift_pi (tildeE tildeB r phi : ℝ) :
    secVCPhaseSpeedPlus tildeE tildeB r (phi + Real.pi) =
        -secVCPhaseSpeedMinus tildeE tildeB r phi ∧
      secVCPhaseSpeedMinus tildeE tildeB r (phi + Real.pi) =
        -secVCPhaseSpeedPlus tildeE tildeB r phi := by
  simp only [secVCPhaseSpeedPlus_apply, secVCPhaseSpeedMinus_apply, secVCDelta_shift_pi,
    Real.cos_add_pi, Real.sin_add_pi]
  constructor <;> ring

/-! ### One-Way Propagation and Angular Window -/

/-- Exact equivalence between the dispersion one-way condition $-\beta^2 < 4\alpha\gamma < 0$
and the dimensionless inequalities $\Delta > 0$ and $(1 + \tilde{E})^3 < \tilde{B}^2 (1 + r^2)$
(`main.tex` line 384). -/
theorem secVC_oneWayCondition_iff {eps0 chi1Scalar mu0 chiBar chi1_ chi2_ Ex B : ℝ}
    (heps : 0 < secVCEps eps0 chi1Scalar) (hmu : 0 < secVCMu mu0 chiBar)
    (hchi1 : chi1_ ≠ 0) (hE1 : secVCTildeE mu0 chiBar chi1_ Ex + 1 ≠ 0) (phi : ℝ) :
    let q : Fin 3 → ℝ := ![0, Real.cos phi, Real.sin phi]
    oneWayCondition
        (dispAlpha (secVCCoordTildeA eps0 chi1Scalar mu0 chiBar chi1_ chi2_ Ex B))
        (dispBeta (secVCCoordTildeA eps0 chi1Scalar mu0 chiBar chi1_ chi2_ Ex B)
          (secVCCoordTildeB mu0 chiBar chi1_ chi2_ Ex B)
          (secVCCoordTildeC mu0 chiBar chi1_ chi2_ Ex B) (orthWaveDir stdObserver q))
        (dispGamma (secVCCoordTildeA eps0 chi1Scalar mu0 chiBar chi1_ chi2_ Ex B)
          (secVCCoordTildeB mu0 chiBar chi1_ chi2_ Ex B)
          (secVCCoordTildeC mu0 chiBar chi1_ chi2_ Ex B)
          (secVCCoordTildeD mu0 chiBar chi1_ chi2_ Ex) q (orthWaveDir stdObserver q)) ↔
      0 < secVCDelta (secVCTildeE mu0 chiBar chi1_ Ex)
          (secVCTildeB eps0 chi1Scalar mu0 chiBar chi1_ B) (chi2_ / chi1_) phi ∧
        (1 + secVCTildeE mu0 chiBar chi1_ Ex) ^ 3 <
          secVCTildeB eps0 chi1Scalar mu0 chiBar chi1_ B ^ 2 * (1 + (chi2_ / chi1_) ^ 2) := by
  dsimp only
  have hdisc := secVC_discriminant (chi2_ := chi2_) (B := B) heps hmu hchi1 hE1 phi
  have h4ag : 4 * dispAlpha (secVCCoordTildeA eps0 chi1Scalar mu0 chiBar chi1_ chi2_ Ex B) *
        dispGamma (secVCCoordTildeA eps0 chi1Scalar mu0 chiBar chi1_ chi2_ Ex B)
          (secVCCoordTildeB mu0 chiBar chi1_ chi2_ Ex B)
          (secVCCoordTildeC mu0 chiBar chi1_ chi2_ Ex B)
          (secVCCoordTildeD mu0 chiBar chi1_ chi2_ Ex) ![0, Real.cos phi, Real.sin phi]
          (orthWaveDir stdObserver ![0, Real.cos phi, Real.sin phi]) =
      (4 * secVCEps eps0 chi1Scalar ^ 3 /
          (secVCMu mu0 chiBar * (secVCTildeE mu0 chiBar chi1_ Ex + 1) ^ 4)) *
        ((secVCTildeE mu0 chiBar chi1_ Ex + 1) ^ 3 - (1 + (chi2_ / chi1_) ^ 2) *
          secVCTildeB eps0 chi1Scalar mu0 chiBar chi1_ B ^ 2) := by
    rw [secVC_dispAlpha heps hmu hchi1 hE1, secVC_dispGamma heps hmu hchi1 hE1 phi]
    field_simp [hmu.ne', hE1]
  set eps := secVCEps eps0 chi1Scalar; set mu := secVCMu mu0 chiBar
  set tildeE := secVCTildeE mu0 chiBar chi1_ Ex
  set tildeB := secVCTildeB eps0 chi1Scalar mu0 chiBar chi1_ B; set r := chi2_ / chi1_
  have hc_pos : 0 < 4 * eps ^ 3 / (mu * (tildeE + 1) ^ 4) := by
    have hE4 : 0 < (tildeE + 1) ^ 4 := by nlinarith [sq_pos_of_ne_zero hE1]
    positivity
  rw [oneWayCondition_iff]; constructor
  · rintro ⟨h1, h2⟩
    have hd : 0 < (4 * eps ^ 3 / (mu * (tildeE + 1) ^ 4)) * secVCDelta tildeE tildeB r phi := by
      rw [← hdisc]; linarith
    have hdiff : (4 * eps ^ 3 / (mu * (tildeE + 1) ^ 4)) *
        ((tildeE + 1) ^ 3 - (1 + r ^ 2) * tildeB ^ 2) < 0 := by rwa [← h4ag]
    exact ⟨pos_of_mul_pos_right hd hc_pos.le, by linarith [neg_of_mul_neg_right hdiff hc_pos.le]⟩
  · rintro ⟨hdelta, hfield⟩
    have hd : 0 < (4 * eps ^ 3 / (mu * (tildeE + 1) ^ 4)) * secVCDelta tildeE tildeB r phi :=
      mul_pos hc_pos hdelta
    rw [← hdisc] at hd
    have h2 : (4 * eps ^ 3 / (mu * (tildeE + 1) ^ 4)) *
        ((tildeE + 1) ^ 3 - (1 + r ^ 2) * tildeB ^ 2) < 0 :=
      mul_neg_of_pos_of_neg hc_pos (by linarith)
    rw [← h4ag] at h2; exact ⟨by linarith, h2⟩

/-- Tangent-quadratic factorization of $\Delta$ when $\cos\phi \neq 0$ (`main.tex` line 388). -/
theorem secVC_delta_tan_quadratic (tildeE tildeB r : ℝ) {phi : ℝ} (hcos : Real.cos phi ≠ 0) :
    secVCDelta tildeE tildeB r phi = -(Real.cos phi ^ 2) *
      ((r ^ 2 * tildeB ^ 2 - (1 + tildeE) ^ 3) * Real.tan phi ^ 2 +
        2 * r * tildeB ^ 2 * Real.tan phi + (tildeB ^ 2 - (1 + tildeE) ^ 3)) := by
  rw [secVCDelta_apply, Real.tan_eq_sin_div_cos]
  have htrig := Real.cos_sq_add_sin_sq phi; field_simp [hcos]
  linear_combination -(1 + tildeE) ^ 3 * htrig

/-- Equivalence between $\Delta > 0$ and negativity of the tangent quadratic when
$\cos\phi \neq 0$. -/
theorem secVC_delta_pos_iff_tan_quadratic_neg (tildeE tildeB r : ℝ) {phi : ℝ}
    (hcos : Real.cos phi ≠ 0) :
    0 < secVCDelta tildeE tildeB r phi ↔
      (r ^ 2 * tildeB ^ 2 - (1 + tildeE) ^ 3) * Real.tan phi ^ 2 +
        2 * r * tildeB ^ 2 * Real.tan phi + (tildeB ^ 2 - (1 + tildeE) ^ 3) < 0 := by
  rw [secVC_delta_tan_quadratic tildeE tildeB r hcos]
  have hc2 : 0 < Real.cos phi ^ 2 := sq_pos_of_ne_zero hcos
  constructor <;> intro h <;> nlinarith

/-- Upper critical tangent slope $\tan\phi^+_c$ defining the one-way propagation angular window
(`main.tex` line 392). -/
noncomputable def secVCTanCritPlus (tildeE tildeB r : ℝ) : ℝ :=
  (-r * tildeB ^ 2 +
    Real.sqrt ((tildeB ^ 2 * (r ^ 2 + 1) - (1 + tildeE) ^ 3) * (1 + tildeE) ^ 3)) /
    (r ^ 2 * tildeB ^ 2 - (1 + tildeE) ^ 3)

theorem secVCTanCritPlus_def (tildeE tildeB r : ℝ) : secVCTanCritPlus tildeE tildeB r =
    (-r * tildeB ^ 2 + Real.sqrt ((tildeB ^ 2 * (r ^ 2 + 1) - (1 + tildeE) ^ 3) *
      (1 + tildeE) ^ 3)) / (r ^ 2 * tildeB ^ 2 - (1 + tildeE) ^ 3) := by
  unfold secVCTanCritPlus; rfl

@[simp] theorem secVCTanCritPlus_apply (tildeE tildeB r : ℝ) : secVCTanCritPlus tildeE tildeB r =
    (-r * tildeB ^ 2 + Real.sqrt ((tildeB ^ 2 * (r ^ 2 + 1) - (1 + tildeE) ^ 3) *
      (1 + tildeE) ^ 3)) / (r ^ 2 * tildeB ^ 2 - (1 + tildeE) ^ 3) := by
  unfold secVCTanCritPlus; rfl

/-- Lower critical tangent slope $\tan\phi^-_c$ defining the one-way propagation angular window
(`main.tex` line 392). -/
noncomputable def secVCTanCritMinus (tildeE tildeB r : ℝ) : ℝ :=
  (-r * tildeB ^ 2 -
    Real.sqrt ((tildeB ^ 2 * (r ^ 2 + 1) - (1 + tildeE) ^ 3) * (1 + tildeE) ^ 3)) /
    (r ^ 2 * tildeB ^ 2 - (1 + tildeE) ^ 3)

theorem secVCTanCritMinus_def (tildeE tildeB r : ℝ) : secVCTanCritMinus tildeE tildeB r =
    (-r * tildeB ^ 2 - Real.sqrt ((tildeB ^ 2 * (r ^ 2 + 1) - (1 + tildeE) ^ 3) *
      (1 + tildeE) ^ 3)) / (r ^ 2 * tildeB ^ 2 - (1 + tildeE) ^ 3) := by
  unfold secVCTanCritMinus; rfl

@[simp] theorem secVCTanCritMinus_apply (tildeE tildeB r : ℝ) :
    secVCTanCritMinus tildeE tildeB r = (-r * tildeB ^ 2 -
      Real.sqrt ((tildeB ^ 2 * (r ^ 2 + 1) - (1 + tildeE) ^ 3) * (1 + tildeE) ^ 3)) /
      (r ^ 2 * tildeB ^ 2 - (1 + tildeE) ^ 3) := by unfold secVCTanCritMinus; rfl

private lemma secVC_quad_fac (tildeE tildeB r S t : ℝ)
    (hA : r ^ 2 * tildeB ^ 2 - (1 + tildeE) ^ 3 ≠ 0)
    (hS : S ^ 2 = (tildeB ^ 2 * (r ^ 2 + 1) - (1 + tildeE) ^ 3) * (1 + tildeE) ^ 3) :
    (r ^ 2 * tildeB ^ 2 - (1 + tildeE) ^ 3) * t ^ 2 + 2 * r * tildeB ^ 2 * t +
        (tildeB ^ 2 - (1 + tildeE) ^ 3) =
      (r ^ 2 * tildeB ^ 2 - (1 + tildeE) ^ 3) *
        (t - (-r * tildeB ^ 2 - S) / (r ^ 2 * tildeB ^ 2 - (1 + tildeE) ^ 3)) *
        (t - (-r * tildeB ^ 2 + S) / (r ^ 2 * tildeB ^ 2 - (1 + tildeE) ^ 3)) := by
  field_simp [hA]; linear_combination hS

/-- Angular window characterization (`main.tex` line 394): under the sign hypothesis
$r^2 \tilde{B}^2 > (1 + \tilde{E})^3$, the one-way field condition
$(1 + \tilde{E})^3 < \tilde{B}^2(1 + r^2)$, and $1 + \tilde{E} > 0$, we have
$\Delta > 0 \iff \cos\phi \neq 0 \wedge \tan\phi^-_c < \tan\phi < \tan\phi^+_c$. -/
theorem secVC_angular_window_iff {tildeE tildeB r : ℝ}
    (hA : 0 < r ^ 2 * tildeB ^ 2 - (1 + tildeE) ^ 3)
    (hB : (1 + tildeE) ^ 3 < tildeB ^ 2 * (1 + r ^ 2)) (hE : 0 < 1 + tildeE) (phi : ℝ) :
    0 < secVCDelta tildeE tildeB r phi ↔ Real.cos phi ≠ 0 ∧
      secVCTanCritMinus tildeE tildeB r < Real.tan phi ∧
      Real.tan phi < secVCTanCritPlus tildeE tildeB r := by
  set R : ℝ := (tildeB ^ 2 * (r ^ 2 + 1) - (1 + tildeE) ^ 3) * (1 + tildeE) ^ 3
  have hR_pos : 0 < R := mul_pos (by linarith) (pow_pos hE 3)
  have hquad_fac : ∀ t : ℝ, (r ^ 2 * tildeB ^ 2 - (1 + tildeE) ^ 3) * t ^ 2 +
        2 * r * tildeB ^ 2 * t + (tildeB ^ 2 - (1 + tildeE) ^ 3) =
      (r ^ 2 * tildeB ^ 2 - (1 + tildeE) ^ 3) * (t - secVCTanCritMinus tildeE tildeB r) *
        (t - secVCTanCritPlus tildeE tildeB r) := fun t ↦ by
    simp only [secVCTanCritMinus_apply, secVCTanCritPlus_apply]
    exact secVC_quad_fac tildeE tildeB r _ t hA.ne' (Real.sq_sqrt hR_pos.le)
  constructor
  · intro hdelta
    have hcos : Real.cos phi ≠ 0 := fun h0 ↦ by
      have hsin : Real.sin phi ^ 2 = 1 := by
        have ht := Real.cos_sq_add_sin_sq phi; rw [h0] at ht; linarith
      rw [secVCDelta_apply, h0, zero_add, mul_pow, hsin, mul_one] at hdelta; linarith
    have hq := (secVC_delta_pos_iff_tan_quadratic_neg tildeE tildeB r hcos).mp hdelta
    rw [hquad_fac] at hq
    have hprod : (Real.tan phi - secVCTanCritMinus tildeE tildeB r) *
        (Real.tan phi - secVCTanCritPlus tildeE tildeB r) < 0 := by nlinarith
    have hord : secVCTanCritMinus tildeE tildeB r < secVCTanCritPlus tildeE tildeB r := by
      simp only [secVCTanCritMinus_apply, secVCTanCritPlus_apply]
      have hS_pos : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR_pos
      exact div_lt_div_of_pos_right (by linarith) hA
    rcases mul_neg_iff.mp hprod with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨hcos, by linarith, by linarith⟩
    · linarith
  · rintro ⟨hcos, ht1, ht2⟩
    rw [secVC_delta_pos_iff_tan_quadratic_neg tildeE tildeB r hcos, hquad_fac]
    have hneg : (Real.tan phi - secVCTanCritMinus tildeE tildeB r) *
        (Real.tan phi - secVCTanCritPlus tildeE tildeB r) < 0 :=
      mul_neg_of_pos_of_neg (by linarith) (by linarith)
    nlinarith

/-- Erratum counterexample to the literal angular window statement (`main.tex` line 394):
for $r = 0$, $\tilde{E} = -1/2$, $\tilde{B} = 1$, both $1 + \tilde{E} > 0$ and
$(1 + \tilde{E})^3 < \tilde{B}^2(1 + r^2)$ hold, and $\Delta(\phi) > 0$ holds both at
$\phi = \pi/2$ ($\Delta(\pi/2) = 1/8$) and at non-vertical angles such as $\phi = 5\pi/12$, yet
$r^2 \tilde{B}^2 - (1 + \tilde{E})^3 = -1/8 < 0$ reverses the roots so
$\tan\phi^+_c < \tan\phi^-_c$ and the open interval $(\tan\phi^-_c, \tan\phi^+_c)$ is empty. -/
theorem erratum_secVC_angular_window_sign :
    let tildeE : ℝ := -1 / 2; let tildeB : ℝ := 1; let r : ℝ := 0
    0 < 1 + tildeE ∧ (1 + tildeE) ^ 3 < tildeB ^ 2 * (1 + r ^ 2) ∧
      secVCDelta tildeE tildeB r (Real.pi / 2) = 1 / 8 ∧
      0 < secVCDelta tildeE tildeB r (Real.pi / 2) ∧
      (∃ phi0 : ℝ, Real.cos phi0 ≠ 0 ∧ 0 < secVCDelta tildeE tildeB r phi0) ∧
      secVCTanCritPlus tildeE tildeB r < secVCTanCritMinus tildeE tildeB r ∧
      ∀ phi : ℝ, ¬(secVCTanCritMinus tildeE tildeB r < Real.tan phi ∧
        Real.tan phi < secVCTanCritPlus tildeE tildeB r) := by
  dsimp only
  have hS_pos : 0 < Real.sqrt (((1 : ℝ) ^ 2 * ((0 : ℝ) ^ 2 + 1) - (1 + (-1 / 2 : ℝ)) ^ 3) *
      (1 + (-1 / 2 : ℝ)) ^ 3) := Real.sqrt_pos.mpr (by norm_num)
  have hord : secVCTanCritPlus (-1 / 2) 1 0 < secVCTanCritMinus (-1 / 2) 1 0 := by
    simp only [secVCTanCritPlus_apply, secVCTanCritMinus_apply]
    rw [show (0 : ℝ) ^ 2 * (1 : ℝ) ^ 2 - (1 + (-1 / 2 : ℝ)) ^ 3 = -1 / 8 by norm_num]; linarith
  have hd_half : secVCDelta (-1 / 2) 1 0 (Real.pi / 2) = 1 / 8 := by
    simp [secVCDelta_apply, Real.cos_pi_div_two]; norm_num
  have hphi0 : ∃ phi0 : ℝ, Real.cos phi0 ≠ 0 ∧ 0 < secVCDelta (-1 / 2) 1 0 phi0 := by
    have hcos : Real.cos (5 * Real.pi / 12) =
        Real.sqrt 2 / 2 * (Real.sqrt 3 / 2) - Real.sqrt 2 / 2 * (1 / 2) := by
      rw [show (5 * Real.pi / 12 : ℝ) = Real.pi / 4 + Real.pi / 6 by ring, Real.cos_add,
        Real.cos_pi_div_four, Real.cos_pi_div_six, Real.sin_pi_div_four, Real.sin_pi_div_six]
    have h2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have h3_gt1 : (1 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have h3_gt32 : (3 / 2 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have h2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    refine ⟨5 * Real.pi / 12, ?_, ?_⟩
    · rw [hcos, show Real.sqrt 2 / 2 * (Real.sqrt 3 / 2) - Real.sqrt 2 / 2 * (1 / 2) =
          Real.sqrt 2 / 4 * (Real.sqrt 3 - 1) by ring]
      exact (mul_pos (by positivity) (by linarith)).ne'
    · rw [secVCDelta_apply, hcos]
      have hsq_cos : (Real.sqrt 2 / 2 * (Real.sqrt 3 / 2) - Real.sqrt 2 / 2 * (1 / 2)) ^ 2 =
          (2 - Real.sqrt 3) / 4 := by nlinarith [mul_pow (Real.sqrt 2) (Real.sqrt 3) 2]
      nlinarith
  exact ⟨by norm_num, by norm_num, hd_half, by linarith, hphi0, hord, fun _ ⟨h1, h2⟩ ↦ by linarith⟩

/-- Whenever $\tilde{B}^2 (1 + r^2) < (1 + \tilde{E})^3$, $\Delta > 0$ holds for every
propagation angle $\phi \in \mathbb{R}$. -/
theorem secVCDelta_pos_of_lt {tildeE tildeB r : ℝ}
    (hlt : tildeB ^ 2 * (1 + r ^ 2) < (1 + tildeE) ^ 3) (phi : ℝ) :
    0 < secVCDelta tildeE tildeB r phi := by
  have hcs : (Real.cos phi + r * Real.sin phi) ^ 2 ≤ 1 + r ^ 2 := by
    nlinarith [Real.cos_sq_add_sin_sq phi, sq_nonneg (r * Real.cos phi - Real.sin phi)]
  have hmul : tildeB ^ 2 * (Real.cos phi + r * Real.sin phi) ^ 2 ≤ tildeB ^ 2 * (1 + r ^ 2) :=
    mul_le_mul_of_nonneg_left hcs (sq_nonneg tildeB)
  rw [secVCDelta_apply]; linarith

/-- Concrete witness matching Fig. 4 (`vel_bir_yes`, `main.tex` line 404): for
$\tilde{B} = 1$, $\tilde{E} = -1/2$, $r = 1/2$, the medium is one-way at $\phi = 2\pi/3$
and opaque at $\phi = 0$. -/
theorem secVC_fig4_oneWay_witness :
    let tildeE := secVCTildeE 1 0 1 (-1 / 2)
    let tildeB := secVCTildeB 1 0 1 0 1 1; let r : ℝ := (1 / 2 : ℝ) / 1
    let A := secVCCoordTildeA 1 0 1 0 1 (1 / 2) (-1 / 2) 1
    let Bv := secVCCoordTildeB 1 0 1 (1 / 2) (-1 / 2) 1
    let Cv := secVCCoordTildeC 1 0 1 (1 / 2) (-1 / 2) 1
    let Dv := secVCCoordTildeD 1 0 1 (1 / 2) (-1 / 2)
    let q23 : Fin 3 → ℝ := ![0, Real.cos (2 * Real.pi / 3), Real.sin (2 * Real.pi / 3)]
    let q0 : Fin 3 → ℝ := ![0, Real.cos 0, Real.sin 0]
    0 < 1 + tildeE ∧ 0 < r ^ 2 * tildeB ^ 2 - (1 + tildeE) ^ 3 ∧
      (1 + tildeE) ^ 3 < tildeB ^ 2 * (1 + r ^ 2) ∧
      0 < secVCDelta tildeE tildeB r (2 * Real.pi / 3) ∧
      oneWayCondition (dispAlpha A) (dispBeta A Bv Cv (orthWaveDir stdObserver q23))
        (dispGamma A Bv Cv Dv q23 (orthWaveDir stdObserver q23)) ∧
      secVCDelta tildeE tildeB r 0 < 0 ∧
      ¬oneWayCondition (dispAlpha A) (dispBeta A Bv Cv (orthWaveDir stdObserver q0))
        (dispGamma A Bv Cv Dv q0 (orthWaveDir stdObserver q0)) := by
  dsimp only
  have hcos23 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]; ring
  have hsin23 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  have hsqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt3_gt : 5 < 4 * Real.sqrt 3 := by nlinarith [Real.sqrt_nonneg 3]
  have hdelta23 : 0 < secVCDelta (secVCTildeE 1 0 1 (-1 / 2)) (secVCTildeB 1 0 1 0 1 1)
      ((1 / 2 : ℝ) / 1) (2 * Real.pi / 3) := by
    simp [secVCDelta_apply, hcos23, hsin23]; nlinarith
  have hdelta0 : secVCDelta (secVCTildeE 1 0 1 (-1 / 2)) (secVCTildeB 1 0 1 0 1 1)
      ((1 / 2 : ℝ) / 1) 0 < 0 := by simp [secVCDelta_apply]; norm_num
  have how := secVC_oneWayCondition_iff (eps0 := 1) (chi1Scalar := 0) (mu0 := 1) (chiBar := 0)
    (chi1_ := 1) (chi2_ := 1 / 2) (Ex := -1 / 2) (B := 1)
    (by simp) (by simp) (by norm_num) (by simp; norm_num)
  dsimp only at how
  refine ⟨by simp; norm_num, by simp; norm_num, by simp; norm_num, hdelta23, ?_, hdelta0, ?_⟩
  · rw [how (2 * Real.pi / 3)]; exact ⟨hdelta23, by simp; norm_num⟩
  · rw [how 0]; rintro ⟨h1, _⟩; linarith

/-- Concrete witness matching Fig. 5 (`vel_bir_no`, `main.tex` line 410): for
$\tilde{B} = 1$, $\tilde{E} = 1/2$, $r = 1/2$, propagation occurs in all directions
($\Delta(\phi) > 0$ for every $\phi \in \mathbb{R}$) without one-way propagation. -/
theorem secVC_fig5_allDir_witness :
    let tildeE := secVCTildeE 1 0 1 (1 / 2)
    let tildeB := secVCTildeB 1 0 1 0 1 1; let r : ℝ := (1 / 2 : ℝ) / 1
    let A := secVCCoordTildeA 1 0 1 0 1 (1 / 2) (1 / 2) 1
    let Bv := secVCCoordTildeB 1 0 1 (1 / 2) (1 / 2) 1
    let Cv := secVCCoordTildeC 1 0 1 (1 / 2) (1 / 2) 1
    let Dv := secVCCoordTildeD 1 0 1 (1 / 2) (1 / 2)
    tildeB ^ 2 * (1 + r ^ 2) < (1 + tildeE) ^ 3 ∧ ∀ phi : ℝ,
      let qhat : Fin 3 → ℝ := ![0, Real.cos phi, Real.sin phi]
      let phat := orthWaveDir stdObserver qhat
      let alpha := dispAlpha A; let beta := dispBeta A Bv Cv phat
      let gamma := dispGamma A Bv Cv Dv qhat phat
      0 < secVCDelta tildeE tildeB r phi ∧ ¬oneWayCondition alpha beta gamma ∧
        phaseSpeedMinus alpha beta gamma < 0 ∧ 0 < phaseSpeedPlus alpha beta gamma := by
  dsimp only
  have hfield : secVCTildeB 1 0 1 0 1 1 ^ 2 * (1 + ((1 / 2 : ℝ) / 1) ^ 2) <
      (1 + secVCTildeE 1 0 1 (1 / 2)) ^ 3 := by simp; norm_num
  refine ⟨hfield, fun phi ↦ ?_⟩
  have hdelta := secVCDelta_pos_of_lt hfield phi
  have ha := secVC_dispAlpha (eps0 := 1) (chi1Scalar := 0) (mu0 := 1) (chiBar := 0)
    (chi1_ := 1) (chi2_ := 1 / 2) (Ex := 1 / 2) (B := 1)
    (by simp) (by simp) (by norm_num) (by simp; norm_num)
  have hg := secVC_dispGamma (eps0 := 1) (chi1Scalar := 0) (mu0 := 1) (chiBar := 0)
    (chi1_ := 1) (chi2_ := 1 / 2) (Ex := 1 / 2) (B := 1)
    (by simp) (by simp) (by norm_num) (by simp; norm_num) phi
  have how_iff := secVC_oneWayCondition_iff (eps0 := 1) (chi1Scalar := 0) (mu0 := 1) (chiBar := 0)
    (chi1_ := 1) (chi2_ := 1 / 2) (Ex := 1 / 2) (B := 1)
    (by simp) (by simp) (by norm_num) (by simp; norm_num) phi
  dsimp only at ha hg how_iff
  set alpha := dispAlpha _; set beta := dispBeta _ _ _ _; set gamma := dispGamma _ _ _ _ _ _
  have ha_pos : 0 < alpha := by rw [ha]; simp; norm_num
  have hg_pos : 0 < gamma := by rw [hg]; simp; norm_num
  have how : ¬oneWayCondition alpha beta gamma := by rw [how_iff]; simp; norm_num
  have hsqrt_gt : |beta| < Real.sqrt (beta ^ 2 + 4 * alpha * gamma) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg beta) (by nlinarith)
  have hm : phaseSpeedMinus alpha beta gamma < 0 := by
    rw [phaseSpeedMinus_def]
    exact div_neg_of_neg_of_pos (by linarith [neg_abs_le beta, le_abs_self beta]) (by linarith)
  have hp : 0 < phaseSpeedPlus alpha beta gamma := by
    rw [phaseSpeedPlus_def]
    exact div_pos (by linarith [neg_abs_le beta, le_abs_self beta]) (by linarith)
  exact ⟨hdelta, how, hm, hp⟩

/-! ### Wave-Polarization Amplitude Ratio Repair and Counterexamples -/

private lemma Aqp_of_coords {eps mu : ℝ} (heps : 0 ≤ eps) (hmu : 0 < mu)
    (tildeE tildeB r phi : ℝ) (hE1 : tildeE + 1 ≠ 0) :
    let kap := eps * tildeB ^ 2 / (tildeE + 1) ^ 3
    let lam := Real.sqrt (eps / mu) * tildeB / (tildeE + 1) ^ 2
    let qhat : Fin 3 → ℝ := ![0, Real.cos phi, Real.sin phi]
    let phat : Fin 3 → ℝ := ![0, Real.sin phi, -Real.cos phi]
    (∑ a : Fin 3, ∑ b : Fin 3, lowerIndex qhat a *
      (Matrix.of ![![0, 0, 0], ![0, eps - kap, -(r * kap)],
        ![0, -(r * kap), eps - r ^ 2 * kap]]) a b * phat b) =
      -(mu * (1 + tildeE)) * minkowskiBilin ![0, lam, r * lam] qhat *
        minkowskiBilin ![0, lam, r * lam] phat := by
  intro kap lam qhat phat
  set s := Real.sqrt (eps / mu)
  have hsq : s ^ 2 = eps / mu := Real.sq_sqrt (div_nonneg heps hmu.le)
  have hrhs : -(mu * (1 + tildeE)) * minkowskiBilin ![0, lam, r * lam] qhat *
      minkowskiBilin ![0, lam, r * lam] phat =
      -(eps * (1 + tildeE) * tildeB ^ 2 * (Real.cos phi + r * Real.sin phi) *
        (Real.sin phi - r * Real.cos phi) / (tildeE + 1) ^ 4) := by
    simp only [minkowskiBilin_apply, Matrix.cons_val_zero, mul_zero, neg_zero, zero_add,
      Matrix.cons_val_one, Matrix.cons_val, qhat, phat]
    change -(mu * (1 + tildeE)) * (s * tildeB / (tildeE + 1) ^ 2 * Real.cos phi +
        r * (s * tildeB / (tildeE + 1) ^ 2) * Real.sin phi) *
      (s * tildeB / (tildeE + 1) ^ 2 * Real.sin phi +
        r * (s * tildeB / (tildeE + 1) ^ 2) * -Real.cos phi) = _
    calc _ = -(mu * s ^ 2 * (1 + tildeE) * tildeB ^ 2 * (Real.cos phi + r * Real.sin phi) *
            (Real.sin phi - r * Real.cos phi) / (tildeE + 1) ^ 4) := by
          field_simp [hE1]; ring
      _ = _ := by rw [hsq]; field_simp [hmu.ne']
  rw [hrhs]
  simp only [Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, lowerIndex_apply, qhat, phat]
  dsimp [kap]; field_simp [hE1]; ring

private lemma secVC_Aqq_eq {eps0 chi1Scalar mu0 chiBar chi1_ chi2_ Ex B : ℝ}
    (heps : 0 < secVCEps eps0 chi1Scalar) (hmu : 0 < secVCMu mu0 chiBar)
    (hchi1 : chi1_ ≠ 0) (hE1 : secVCTildeE mu0 chiBar chi1_ Ex + 1 ≠ 0) (phi : ℝ) :
    let qhat : Fin 3 → ℝ := ![0, Real.cos phi, Real.sin phi]
    (∑ a : Fin 3, ∑ b : Fin 3,
      lowerIndex qhat a * secVCCoordTildeA eps0 chi1Scalar mu0 chiBar chi1_ chi2_ Ex B a b *
        qhat b) = secVCEps eps0 chi1Scalar * secVCDelta (secVCTildeE mu0 chiBar chi1_ Ex)
      (secVCTildeB eps0 chi1Scalar mu0 chiBar chi1_ B) (chi2_ / chi1_) phi /
      (1 + secVCTildeE mu0 chiBar chi1_ Ex) ^ 3 := by
  dsimp only
  rw [secVC_tildeA_coords heps hmu hchi1, Aqq_of_coords _ _ _ _ phi hE1,
    add_comm 1 (secVCTildeE mu0 chiBar chi1_ Ex)]

private lemma secVC_Aqp_eq {eps0 chi1Scalar mu0 chiBar chi1_ chi2_ Ex B : ℝ}
    (heps : 0 < secVCEps eps0 chi1Scalar) (hmu : 0 < secVCMu mu0 chiBar)
    (hchi1 : chi1_ ≠ 0) (hE1 : secVCTildeE mu0 chiBar chi1_ Ex + 1 ≠ 0) (phi : ℝ) :
    let qhat : Fin 3 → ℝ := ![0, Real.cos phi, Real.sin phi]
    let phat := orthWaveDir stdObserver qhat
    (∑ a : Fin 3, ∑ b : Fin 3,
      lowerIndex qhat a * secVCCoordTildeA eps0 chi1Scalar mu0 chiBar chi1_ chi2_ Ex B a b *
        phat b) = -(secVCMu mu0 chiBar * (1 + secVCTildeE mu0 chiBar chi1_ Ex)) *
      minkowskiBilin (secVCCoordTildeB mu0 chiBar chi1_ chi2_ Ex B) qhat *
      minkowskiBilin (secVCCoordTildeB mu0 chiBar chi1_ chi2_ Ex B) phat := by
  dsimp only
  rw [secVC_tildeA_coords heps hmu hchi1,
    secVC_Bvec_coords (eps0 := eps0) (chi1Scalar := chi1Scalar) heps hmu hchi1,
    orthWaveDir_restFrame phi]
  exact Aqp_of_coords heps.le hmu _ _ _ phi hE1

/-- Repaired wave-polarization amplitude ratio for the Section V.C magneto-electric medium
(`main.tex` line 398, restoring $\tilde{\mathfrak{D}}^{-1} = \mu(1 + \tilde{E})$): assuming
$v_\varphi \neq 0$ and $\Delta \neq 0$, Gauss's law holds if and only if
$a_1 = -\frac{(1+\tilde{E})^3}{\varepsilon \Delta}\!\left(\frac{\tilde{\mathfrak{B}}_a \hat{q}^a}
{v_\varphi} - \mu(1+\tilde{E})\,\tilde{\mathfrak{B}}_a\hat{q}^a\,
\tilde{\mathfrak{B}}_b\hat{p}^b\right) a_2$. -/
theorem secVC_polar_coef_relat_repaired {eps0 chi1Scalar mu0 chiBar chi1_ chi2_ Ex B : ℝ}
    (heps : 0 < secVCEps eps0 chi1Scalar) (hmu : 0 < secVCMu mu0 chiBar)
    (hchi1 : chi1_ ≠ 0) (hE1 : secVCTildeE mu0 chiBar chi1_ Ex + 1 ≠ 0) (phi : ℝ)
    {v_ph a1 a2 : ℝ} (hv : v_ph ≠ 0)
    (hDelta : secVCDelta (secVCTildeE mu0 chiBar chi1_ Ex)
      (secVCTildeB eps0 chi1Scalar mu0 chiBar chi1_ B) (chi2_ / chi1_) phi ≠ 0) :
    let qhat : Fin 3 → ℝ := ![0, Real.cos phi, Real.sin phi]
    let phat := orthWaveDir stdObserver qhat
    let tildeA := secVCCoordTildeA eps0 chi1Scalar mu0 chiBar chi1_ chi2_ Ex B
    let tildeBvec := secVCCoordTildeB mu0 chiBar chi1_ chi2_ Ex B
    let tildeCcov := secVCCoordTildeC mu0 chiBar chi1_ chi2_ Ex B
    (∑ a : Fin 3, ∑ b : Fin 3,
      (v_ph * tildeA a b + magnetoElectricMixed tildeBvec tildeCcov phat a b) *
        lowerIndex qhat a * polarizationVec a1 a2 qhat phat b) = 0 ↔
      a1 = -((1 + secVCTildeE mu0 chiBar chi1_ Ex) ^ 3 / (secVCEps eps0 chi1Scalar *
          secVCDelta (secVCTildeE mu0 chiBar chi1_ Ex)
            (secVCTildeB eps0 chi1Scalar mu0 chiBar chi1_ B) (chi2_ / chi1_) phi)) *
        (minkowskiBilin tildeBvec qhat / v_ph -
          (secVCMu mu0 chiBar * (1 + secVCTildeE mu0 chiBar chi1_ Ex)) *
            minkowskiBilin tildeBvec qhat * minkowskiBilin tildeBvec phat) * a2 := by
  dsimp only
  have hE1' : 1 + secVCTildeE mu0 chiBar chi1_ Ex ≠ 0 := fun h ↦ hE1 (by linarith)
  have hAqq := secVC_Aqq_eq heps hmu hchi1 hE1 phi (chi2_ := chi2_) (B := B)
  have hAqp := secVC_Aqp_eq heps hmu hchi1 hE1 phi (chi2_ := chi2_) (B := B)
  dsimp only at hAqq hAqp
  have hAqq_ne : (∑ a : Fin 3, ∑ b : Fin 3, lowerIndex ![0, Real.cos phi, Real.sin phi] a *
      secVCCoordTildeA eps0 chi1Scalar mu0 chiBar chi1_ chi2_ Ex B a b *
      ![0, Real.cos phi, Real.sin phi] b) ≠ 0 := by
    rw [hAqq]; exact div_ne_zero (mul_ne_zero heps.ne' hDelta) (pow_ne_zero 3 hE1')
  have hp := polar_coef_relat (t := stdObserver) (qhat := ![0, Real.cos phi, Real.sin phi])
    (Atilde := secVCCoordTildeA eps0 chi1Scalar mu0 chiBar chi1_ chi2_ Ex B)
    (Btilde := secVCCoordTildeB mu0 chiBar chi1_ chi2_ Ex B)
    (Ctilde := secVCCoordTildeC mu0 chiBar chi1_ chi2_ Ex B)
    (v_ph := v_ph) (a1 := a1) (a2 := a2)
    isTimelikeObserver_stdObserver (isWaveDir_restFrame phi) hv hAqq_ne
  dsimp only at hp; rw [hp, hAqq, hAqp]
  set Bq := minkowskiBilin _ _; set Bp := minkowskiBilin _ _; set D := secVCDelta _ _ _ _
  suffices -((v_ph * (-(secVCMu mu0 chiBar * (1 + secVCTildeE mu0 chiBar chi1_ Ex)) * Bq * Bp) +
      Bq) / (v_ph * (secVCEps eps0 chi1Scalar * D /
      (1 + secVCTildeE mu0 chiBar chi1_ Ex) ^ 3))) =
      -((1 + secVCTildeE mu0 chiBar chi1_ Ex) ^ 3 / (secVCEps eps0 chi1Scalar * D)) *
        (Bq / v_ph - secVCMu mu0 chiBar * (1 + secVCTildeE mu0 chiBar chi1_ Ex) * Bq * Bp) by
    rw [this]
  field_simp [hv, heps.ne', hDelta, hE1']; ring

/-- Dimensionless polarization amplitude ratio $a_1 / a_2$ as a function of the normalized
phase speed $\bar{v}_\varphi = \sqrt{\mu\varepsilon}\,v_\varphi$. -/
noncomputable def secVCPolarRatio (tildeE tildeB r phi v_bar : ℝ) : ℝ :=
  -(tildeB * (Real.cos phi + r * Real.sin phi) *
    ((1 + tildeE) / v_bar + tildeB * (r * Real.cos phi - Real.sin phi)) /
    secVCDelta tildeE tildeB r phi)

theorem secVCPolarRatio_def (tildeE tildeB r phi v_bar : ℝ) :
    secVCPolarRatio tildeE tildeB r phi v_bar = -(tildeB * (Real.cos phi + r * Real.sin phi) *
      ((1 + tildeE) / v_bar + tildeB * (r * Real.cos phi - Real.sin phi)) /
      secVCDelta tildeE tildeB r phi) := by unfold secVCPolarRatio; rfl

@[simp] theorem secVCPolarRatio_apply (tildeE tildeB r phi v_bar : ℝ) :
    secVCPolarRatio tildeE tildeB r phi v_bar = -(tildeB * (Real.cos phi + r * Real.sin phi) *
      ((1 + tildeE) / v_bar + tildeB * (r * Real.cos phi - Real.sin phi)) /
      secVCDelta tildeE tildeB r phi) := by unfold secVCPolarRatio; rfl

private lemma polarRatio_of_coords {eps mu : ℝ} (heps : 0 < eps) (hmu : 0 < mu)
    {tildeE tildeB r phi v_bar : ℝ} (hE1 : 1 + tildeE ≠ 0) (hv : v_bar ≠ 0)
    (hDelta : secVCDelta tildeE tildeB r phi ≠ 0) :
    let lam := Real.sqrt (eps / mu) * tildeB / (tildeE + 1) ^ 2
    let bvec : Fin 3 → ℝ := ![0, lam, r * lam]
    let qhat : Fin 3 → ℝ := ![0, Real.cos phi, Real.sin phi]
    let phat : Fin 3 → ℝ := ![0, Real.sin phi, -Real.cos phi]
    (-((1 + tildeE) ^ 3 / (eps * secVCDelta tildeE tildeB r phi))) *
        (minkowskiBilin bvec qhat / (v_bar / Real.sqrt (mu * eps)) -
          (mu * (1 + tildeE)) * minkowskiBilin bvec qhat * minkowskiBilin bvec phat) =
      secVCPolarRatio tildeE tildeB r phi v_bar := by
  intro lam bvec qhat phat
  have hE1' : tildeE + 1 ≠ 0 := fun h ↦ hE1 (by linarith)
  have hsq_em : Real.sqrt (eps / mu) * Real.sqrt (mu * eps) = eps := by
    rw [← Real.sqrt_mul (by positivity),
      show (eps / mu) * (mu * eps) = eps ^ 2 by field_simp [hmu.ne'], Real.sqrt_sq heps.le]
  have hsq_div : Real.sqrt (eps / mu) ^ 2 = eps / mu := Real.sq_sqrt (by positivity)
  have hme_ne : Real.sqrt (mu * eps) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hlam1 : lam * Real.sqrt (mu * eps) = eps * tildeB / (tildeE + 1) ^ 2 := by
    dsimp [lam]; rw [div_mul_eq_mul_div, mul_assoc, mul_comm tildeB, ← mul_assoc, hsq_em]
  have hlam2 : mu * lam ^ 2 = eps * tildeB ^ 2 / (tildeE + 1) ^ 4 := by
    dsimp [lam]; rw [div_pow, mul_pow, hsq_div]; field_simp [hmu.ne']
  have hBq : minkowskiBilin bvec qhat = lam * (Real.cos phi + r * Real.sin phi) := by
    simp only [minkowskiBilin_apply, Matrix.cons_val_zero, mul_zero, neg_zero, zero_add,
      Matrix.cons_val_one, Matrix.cons_val, bvec, qhat]; ring
  have hBp : minkowskiBilin bvec phat = -(lam * (r * Real.cos phi - Real.sin phi)) := by
    simp only [minkowskiBilin_apply, Matrix.cons_val_zero, mul_zero, neg_zero, zero_add,
      Matrix.cons_val_one, Matrix.cons_val, bvec, phat]; ring
  rw [hBq, hBp, secVCPolarRatio_apply]
  have hinner : lam * (Real.cos phi + r * Real.sin phi) / (v_bar / Real.sqrt (mu * eps)) -
      mu * (1 + tildeE) * (lam * (Real.cos phi + r * Real.sin phi)) *
        -(lam * (r * Real.cos phi - Real.sin phi)) =
      (lam * Real.sqrt (mu * eps)) * (Real.cos phi + r * Real.sin phi) / v_bar +
        (mu * lam ^ 2) * (1 + tildeE) * (Real.cos phi + r * Real.sin phi) *
          (r * Real.cos phi - Real.sin phi) := by field_simp [hv, hme_ne]; ring
  rw [hinner, hlam1, hlam2]; field_simp [heps.ne', hE1, hE1', hv, hDelta]; ring

/-- Substituting $v_\varphi = \bar{v}_\varphi / \sqrt{\mu\varepsilon}$ cancels $\varepsilon$
and $\mu$ from the repaired polarization ratio. -/
theorem secVC_polar_ratio_dimensionless {eps0 chi1Scalar mu0 chiBar chi1_ chi2_ Ex B : ℝ}
    (heps : 0 < secVCEps eps0 chi1Scalar) (hmu : 0 < secVCMu mu0 chiBar)
    (hchi1 : chi1_ ≠ 0) (hE1 : 1 + secVCTildeE mu0 chiBar chi1_ Ex ≠ 0) (phi : ℝ)
    {v_bar : ℝ} (hv : v_bar ≠ 0)
    (hDelta : secVCDelta (secVCTildeE mu0 chiBar chi1_ Ex)
      (secVCTildeB eps0 chi1Scalar mu0 chiBar chi1_ B) (chi2_ / chi1_) phi ≠ 0) :
    let qhat : Fin 3 → ℝ := ![0, Real.cos phi, Real.sin phi]
    let phat := orthWaveDir stdObserver qhat
    let tildeBvec := secVCCoordTildeB mu0 chiBar chi1_ chi2_ Ex B
    (-((1 + secVCTildeE mu0 chiBar chi1_ Ex) ^ 3 / (secVCEps eps0 chi1Scalar *
        secVCDelta (secVCTildeE mu0 chiBar chi1_ Ex)
          (secVCTildeB eps0 chi1Scalar mu0 chiBar chi1_ B) (chi2_ / chi1_) phi))) *
        (minkowskiBilin tildeBvec qhat /
            (v_bar / Real.sqrt (secVCMu mu0 chiBar * secVCEps eps0 chi1Scalar)) -
          (secVCMu mu0 chiBar * (1 + secVCTildeE mu0 chiBar chi1_ Ex)) *
            minkowskiBilin tildeBvec qhat * minkowskiBilin tildeBvec phat) =
      secVCPolarRatio (secVCTildeE mu0 chiBar chi1_ Ex)
        (secVCTildeB eps0 chi1Scalar mu0 chiBar chi1_ B) (chi2_ / chi1_) phi v_bar := by
  dsimp only
  rw [secVC_Bvec_coords (eps0 := eps0) (chi1Scalar := chi1Scalar) heps hmu hchi1,
    orthWaveDir_restFrame phi]
  exact polarRatio_of_coords heps hmu hE1 hv hDelta

/-- Spatial inversion $\phi \mapsto \phi + \pi$ swaps the wave-polarization ratios of
$v_\varphi^+$ and $v_\varphi^-$ (`main.tex` line 400). -/
theorem secVC_polar_ratio_shift_pi (tildeE tildeB r phi : ℝ) :
    secVCPolarRatio tildeE tildeB r (phi + Real.pi)
        (secVCPhaseSpeedPlus tildeE tildeB r (phi + Real.pi)) =
        secVCPolarRatio tildeE tildeB r phi (secVCPhaseSpeedMinus tildeE tildeB r phi) ∧
      secVCPolarRatio tildeE tildeB r (phi + Real.pi)
        (secVCPhaseSpeedMinus tildeE tildeB r (phi + Real.pi)) =
        secVCPolarRatio tildeE tildeB r phi (secVCPhaseSpeedPlus tildeE tildeB r phi) := by
  have hshift := secVC_phaseSpeed_shift_pi tildeE tildeB r phi
  rw [hshift.1, hshift.2]
  simp only [secVCPolarRatio_apply, secVCDelta_shift_pi, Real.cos_add_pi, Real.sin_add_pi]
  constructor <;> ring

/-- Erratum counterexample to the literal polarization ratio formula (`main.tex` line 398,
omitting the inverse permeability factor $\tilde{\mathfrak{D}}^{-1} = \mu(1 + \tilde{E})$):
at $\varepsilon_0 = 1$, $\chi^{(1)} = 0$, $\mu_0 = 1$, $\tilde{\chi}^{(1)} = 0$, $\chi_1 = 1$,
$\chi_2 = 0$, $E_x = 1$, $B = 1$, $\phi = \pi/4$, all standing conditions hold
($\varepsilon = 1 > 0$, $\mu = 1 > 0$, $1 + \tilde{E} = 2 \neq 0$, $\Delta = 15/2 > 0$,
$\alpha = 7/8 \neq 0$, $v_\varphi^+ > 0$, $\tilde{\mathfrak{A}}_{ab}\hat{q}^a\hat{q}^b = 15/16$),
the repaired value $a_1^{\mathrm{rep}}$ solves Gauss's law ($a_2 = 1$), while the literal
`main.tex` line 398 value $a_1^{\mathrm{lit}}$ differs from $a_1^{\mathrm{rep}}$ and fails
Gauss's law. -/
theorem erratum_secVC_polar_ratio_missing_invD :
    let eps := secVCEps 1 0
    let mu := secVCMu 1 0
    let tildeE := secVCTildeE 1 0 1 1
    let tildeB := secVCTildeB 1 0 1 0 1 1
    let r : ℝ := 0 / 1
    let phi : ℝ := Real.pi / 4
    let tildeA := secVCCoordTildeA 1 0 1 0 1 0 1 1
    let tildeBvec := secVCCoordTildeB 1 0 1 0 1 1
    let tildeCcov := secVCCoordTildeC 1 0 1 0 1 1
    let tildeD := secVCCoordTildeD 1 0 1 0 1
    let qhat : Fin 3 → ℝ := ![0, Real.cos phi, Real.sin phi]
    let phat := orthWaveDir stdObserver qhat
    let alpha := dispAlpha tildeA
    let beta := dispBeta tildeA tildeBvec tildeCcov phat
    let gamma := dispGamma tildeA tildeBvec tildeCcov tildeD qhat phat
    let v_ph := phaseSpeedPlus alpha beta gamma
    let a1_rep := (-((1 + tildeE) ^ 3 / (eps * secVCDelta tildeE tildeB r phi))) *
      (minkowskiBilin tildeBvec qhat / v_ph -
        (mu * (1 + tildeE)) * minkowskiBilin tildeBvec qhat * minkowskiBilin tildeBvec phat)
    let a1_lit := (-((1 + tildeE) ^ 3 / (eps * secVCDelta tildeE tildeB r phi))) *
      (minkowskiBilin tildeBvec qhat / v_ph -
        minkowskiBilin tildeBvec qhat * minkowskiBilin tildeBvec phat)
    0 < eps ∧ 0 < mu ∧ tildeE + 1 = 2 ∧ 0 < secVCDelta tildeE tildeB r phi ∧
      alpha ≠ 0 ∧ 0 < v_ph ∧
      (∑ a : Fin 3, ∑ b : Fin 3, lowerIndex qhat a * tildeA a b * qhat b) ≠ 0 ∧
      (∑ a : Fin 3, ∑ b : Fin 3,
        (v_ph * tildeA a b + magnetoElectricMixed tildeBvec tildeCcov phat a b) *
          lowerIndex qhat a * polarizationVec a1_rep 1 qhat phat b) = 0 ∧
      a1_lit ≠ a1_rep ∧
      (∑ a : Fin 3, ∑ b : Fin 3,
        (v_ph * tildeA a b + magnetoElectricMixed tildeBvec tildeCcov phat a b) *
          lowerIndex qhat a * polarizationVec a1_lit 1 qhat phat b) ≠ 0 := by
  dsimp only
  have hcos : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
  have hsin : Real.sin (Real.pi / 4) = Real.sqrt 2 / 2 := Real.sin_pi_div_four
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have heps1 : secVCEps 1 0 = 1 := by simp
  have hmu1 : secVCMu 1 0 = 1 := by simp
  have htE1 : secVCTildeE 1 0 1 1 = 1 := by simp
  have htB1 : secVCTildeB 1 0 1 0 1 1 = 1 := by simp
  have ha_val : dispAlpha (secVCCoordTildeA 1 0 1 0 1 0 1 1) = 7 / 8 := by
    have h := secVC_dispAlpha (eps0 := 1) (chi1Scalar := 0) (mu0 := 1) (chiBar := 0)
      (chi1_ := 1) (chi2_ := 0) (Ex := 1) (B := 1) (by simp) (by simp) (by norm_num) (by simp)
    rw [heps1, htE1, htB1] at h; rw [h]; norm_num
  have hb_val : dispBeta (secVCCoordTildeA 1 0 1 0 1 0 1 1) (secVCCoordTildeB 1 0 1 0 1 1)
      (secVCCoordTildeC 1 0 1 0 1 1)
      (orthWaveDir stdObserver ![0, Real.cos (Real.pi / 4), Real.sin (Real.pi / 4)]) =
      -Real.sqrt 2 / 4 := by
    have h := secVC_dispBeta (eps0 := 1) (chi1Scalar := 0) (mu0 := 1) (chiBar := 0)
      (chi1_ := 1) (chi2_ := 0) (Ex := 1) (B := 1) (by simp) (by simp) (by norm_num) (by simp)
      (Real.pi / 4)
    rw [heps1, hmu1, htE1, htB1] at h; rw [h, hsin]; norm_num; ring
  have hg_val : dispGamma (secVCCoordTildeA 1 0 1 0 1 0 1 1) (secVCCoordTildeB 1 0 1 0 1 1)
      (secVCCoordTildeC 1 0 1 0 1 1) (secVCCoordTildeD 1 0 1 0 1)
      ![0, Real.cos (Real.pi / 4), Real.sin (Real.pi / 4)]
      (orthWaveDir stdObserver ![0, Real.cos (Real.pi / 4), Real.sin (Real.pi / 4)]) =
      1 / 2 := by
    have h := secVC_dispGamma (eps0 := 1) (chi1Scalar := 0) (mu0 := 1) (chiBar := 0)
      (chi1_ := 1) (chi2_ := 0) (Ex := 1) (B := 1) (by simp) (by simp) (by norm_num) (by simp)
      (Real.pi / 4)
    dsimp only at h; rw [heps1, hmu1, htE1] at h; rw [h]; norm_num
  have hAqq := secVC_Aqq_eq (eps0 := 1) (chi1Scalar := 0) (mu0 := 1) (chiBar := 0)
    (chi1_ := 1) (chi2_ := 0) (Ex := 1) (B := 1) (by simp) (by simp) (by norm_num) (by simp)
    (Real.pi / 4)
  have hBvec := secVC_Bvec_coords (eps0 := 1) (chi1Scalar := 0) (mu0 := 1) (chiBar := 0)
    (chi1_ := 1) (chi2_ := 0) (Ex := 1) (B := 1) (by simp) (by simp) (by norm_num)
  dsimp only at hAqq hBvec; rw [heps1, hmu1, htE1, htB1] at hBvec; norm_num at hBvec
  have hdelta_val : secVCDelta (secVCTildeE 1 0 1 1) (secVCTildeB 1 0 1 0 1 1)
      (0 / 1) (Real.pi / 4) = 15 / 2 := by
    rw [secVCDelta_apply, htE1, htB1, hcos, hsin]; linarith
  have hdelta_pos : 0 < secVCDelta (secVCTildeE 1 0 1 1) (secVCTildeB 1 0 1 0 1 1)
      (0 / 1) (Real.pi / 4) := by rw [hdelta_val]; norm_num
  have halpha_ne : dispAlpha (secVCCoordTildeA 1 0 1 0 1 0 1 1) ≠ 0 := by
    rw [ha_val]; norm_num
  have hv_pos : 0 < phaseSpeedPlus (dispAlpha (secVCCoordTildeA 1 0 1 0 1 0 1 1))
      (dispBeta (secVCCoordTildeA 1 0 1 0 1 0 1 1) (secVCCoordTildeB 1 0 1 0 1 1)
        (secVCCoordTildeC 1 0 1 0 1 1)
        (orthWaveDir stdObserver ![0, Real.cos (Real.pi / 4), Real.sin (Real.pi / 4)]))
      (dispGamma (secVCCoordTildeA 1 0 1 0 1 0 1 1) (secVCCoordTildeB 1 0 1 0 1 1)
        (secVCCoordTildeC 1 0 1 0 1 1) (secVCCoordTildeD 1 0 1 0 1)
        ![0, Real.cos (Real.pi / 4), Real.sin (Real.pi / 4)]
        (orthWaveDir stdObserver ![0, Real.cos (Real.pi / 4), Real.sin (Real.pi / 4)])) := by
    rw [phaseSpeedPlus_def, ha_val, hb_val, hg_val]
    have hdisc : (-Real.sqrt 2 / 4) ^ 2 + 4 * (7 / 8 : ℝ) * (1 / 2) = 15 / 8 := by nlinarith [hsq2]
    have hlt : Real.sqrt 2 / 4 < Real.sqrt (15 / 8) := by
      rw [show Real.sqrt 2 / 4 = Real.sqrt (2 / 16) by
        rw [show (2 / 16 : ℝ) = 2 / 4 ^ 2 by norm_num, Real.sqrt_div (by norm_num),
          Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [hdisc]; exact div_pos (by linarith) (by norm_num)
  have hAqq_ne : (∑ a : Fin 3, ∑ b : Fin 3,
      lowerIndex ![0, Real.cos (Real.pi / 4), Real.sin (Real.pi / 4)] a *
        secVCCoordTildeA 1 0 1 0 1 0 1 1 a b *
        ![0, Real.cos (Real.pi / 4), Real.sin (Real.pi / 4)] b) ≠ 0 := by
    rw [hAqq, hdelta_val, heps1, htE1]; norm_num
  have hBq : minkowskiBilin (secVCCoordTildeB 1 0 1 0 1 1)
      ![0, Real.cos (Real.pi / 4), Real.sin (Real.pi / 4)] = Real.sqrt 2 / 8 := by
    rw [hBvec]; simp [minkowskiBilin_apply, hcos]; ring
  have hBp : minkowskiBilin (secVCCoordTildeB 1 0 1 0 1 1)
      (orthWaveDir stdObserver ![0, Real.cos (Real.pi / 4), Real.sin (Real.pi / 4)]) =
      Real.sqrt 2 / 8 := by
    rw [hBvec, orthWaveDir_restFrame]; simp [minkowskiBilin_apply, hsin]; ring
  have hne : ∀ v : ℝ, -((1 + 1 : ℝ) ^ 3 / (1 * (15 / 2))) *
        (Real.sqrt 2 / 8 / v - Real.sqrt 2 / 8 * (Real.sqrt 2 / 8)) ≠
      -((1 + 1 : ℝ) ^ 3 / (1 * (15 / 2))) *
        (Real.sqrt 2 / 8 / v - 1 * (1 + 1) * (Real.sqrt 2 / 8) * (Real.sqrt 2 / 8)) := by
    intro v heq
    have hdiff : ((1 + 1 : ℝ) ^ 3 / (1 * (15 / 2))) *
        (Real.sqrt 2 / 8 * (Real.sqrt 2 / 8)) = 0 := by linarith
    have hval : ((1 + 1 : ℝ) ^ 3 / (1 * (15 / 2))) *
        (Real.sqrt 2 / 8 * (Real.sqrt 2 / 8)) = 1 / 30 := by nlinarith [hsq2]
    linarith
  have hrep_iff (a1 : ℝ) := @secVC_polar_coef_relat_repaired 1 0 1 0 1 0 1 1
    (by simp) (by simp) (by norm_num) (by simp) (Real.pi / 4) _ a1 1 hv_pos.ne' hdelta_pos.ne'
  dsimp only at hrep_iff
  refine ⟨by simp, by simp, by norm_num [htE1], hdelta_pos, halpha_ne, hv_pos, hAqq_ne,
    (hrep_iff _).mpr (by simp only [mul_one]), ?_, ?_⟩
  · rw [hdelta_val, heps1, hmu1, htE1, hBq, hBp]; exact hne _
  · intro hzero; have hsol := (hrep_iff _).mp hzero; simp only [mul_one] at hsol
    rw [hdelta_val, heps1, hmu1, htE1, hBq, hBp] at hsol; exact hne _ hsol

/-- Consistency check on the Ampère–Maxwell sign (`main.tex` line 155, `eq:2`): for $t = (1,0,0)$,
$D(y) = (0, y^0, 0)$, $H(y) = 0$, and $J(x) = P^{ab}{}_{,b}(x)$, the $(2+1)$ projection theorem
`maxwell_2plus1_decomposition` yields $(h \cdot J)^1 = -(h \cdot \dot{D})^1$, while direct
differentiation gives $\partial_{t} D^1 = 1 \neq 0$, opposite in sign to literal `eq:2`. -/
theorem erratum_eq2_ampere_sign_of_maxwell (x : Fin 3 → ℝ) :
    let t := stdObserver
    let D : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun y ↦ ![0, y 0, 0]
    let H : (Fin 3 → ℝ) → ℝ := fun _ ↦ 0
    let J : (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
      fun z ↦ tensorDiv (fun y ↦ polarizationTensorUp t (D y) (H y)) z
    (∀ y, IsSpatialVec t (D y)) ∧ Differentiable ℝ D ∧ Differentiable ℝ H ∧
      (spatialProj t *ᵥ J x) 1 = -(spatialProj t *ᵥ observerDotVec t D x) 1 ∧
      fderiv ℝ (fun y ↦ D y 1) x t = 1 := by
  dsimp only
  have hD_spat : ∀ y : Fin 3 → ℝ, IsSpatialVec stdObserver ![0, y 0, 0] := fun y ↦ by
    simp [isSpatialVec_iff]
  have hD_diff : Differentiable ℝ (fun y : Fin 3 → ℝ ↦ ![0, y 0, 0]) := by
    rw [differentiable_pi]; intro i; fin_cases i
    · exact differentiable_const 0
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).differentiable
    · exact differentiable_const 0
  have hH_diff : Differentiable ℝ (fun _ : Fin 3 → ℝ ↦ (0 : ℝ)) := differentiable_const 0
  have hmax := maxwell_2plus1_decomposition isTimelikeObserver_stdObserver hD_diff hD_diff hH_diff
    hH_diff hD_spat x
  have hamp := hmax.2.1 1
  have hH0 : fderiv ℝ (fun _ : Fin 3 → ℝ ↦ (0 : ℝ)) x = 0 := fderiv_const_apply 0
  rw [hH0] at hamp
  simp only [zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at hamp
  have hprojJ : (spatialProj stdObserver *ᵥ
      tensorDiv (fun y ↦ polarizationTensorUp stdObserver ![0, y 0, 0] 0) x) 1 =
      -(spatialProj stdObserver *ᵥ observerDotVec stdObserver (fun y ↦ ![0, y 0, 0]) x) 1 := by
    simpa [Matrix.mulVec, dotProduct] using hamp
  have hdot1 : fderiv ℝ (fun y : Fin 3 → ℝ ↦ (![0, y 0, 0] : Fin 3 → ℝ) 1) x stdObserver = 1 := by
    have hfun : (fun y : Fin 3 → ℝ ↦ (![0, y 0, 0] : Fin 3 → ℝ) 1) =
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0) := by ext y; simp
    rw [hfun, ContinuousLinearMap.fderiv]; simp
  exact ⟨hD_spat, hD_diff, hH_diff, hprojJ, hdot1⟩

end Papers.arxiv_2211_00477
