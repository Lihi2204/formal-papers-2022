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

public import Papers.arxiv_2211_00477.MinkowskiFields
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Thermodynamic Potentials and Excitation Relations in $(2+1)$D Nonlinear Electrodynamics

Formalizes Appendix A (`excit_from_helm`, "Polarization and magnetization vectors of a nonlinear
medium at thermodynamic equilibrium") and its reduction to Section V.C (`mag-elec_media_sec`,
"Second order magneto-electric media") of Bittencourt, Brandão, and Goulart
(`arXiv:2211.00477v1`).

## Main declarations

- `helmholtzFreeEnergy`: third-order Taylor expansion of the frame-dependent Helmholtz free-energy
  density $\mathcal{F}(E^\mu, H; T)$ in the electric field $E^a$ and magnetic excitation $H$.
- `thermoPolarization`, `thermoMagnetization`, `neg_fderiv_helmholtzFreeEnergy_E`,
  `neg_fderiv_helmholtzFreeEnergy_H`: thermodynamic polarization covector
  $P_a = -\partial \mathcal{F} / \partial E^a$ and magnetization scalar
  $M = -\mu_0^{-1} \partial \mathcal{F} / \partial H$ derived via exact Fréchet differentiation.
- `thermoElectricDisplacement`, `thermoMagneticInduction`,
  `thermoElectricDisplacement_eq_D_fnc_E`, `thermoMagneticInduction_eq_B_fnc_H_repaired`:
  constitutive excitation relations $D_a = \varepsilon_0 E_a + P_a$ and $B = \mu_0 (H + M)$.
- `erratum_B_fnc_H_missing_plus`, `erratum_D_fnc_E_spontaneous`, `erratum_B_fnc_H_spontaneous`:
  explicit counterexamples documenting the omitted `+` operator in `B_fnc_H` and omitted
  spontaneous terms $P^{(s)}_a, M^{(s)}$ in `D_fnc_E` and `B_fnc_H`.
- `secVC_thermoPolarization`, `secVC_thermoMagnetization`, `secVC_solve_constitutiveH`,
  `secVC_constitutiveD`: reduction when $\bar{\chi}^{(2)} = 0$ to the linear $B$–$H$ relation
  and nonlinear constitutive tensors $\mathfrak{A}_{ab}, \mathfrak{B}_a, \mathfrak{C}^a,
  \mathfrak{D}$ of Section V.C (`constitutiveH` and `constitutiveD`).

## Source correspondence

- `main.tex` (`arXiv:2211.00477v1`), Appendix A (`excit_from_helm`,
  lines 439–491): free-energy expansion (lines 452–454), polarization (lines 462–463),
  magnetization (lines 469–471), `D_fnc_E` (lines 477–482), and `B_fnc_H` (lines 485–489).
- `main.tex`, Section V.C (`mag-elec_media_sec`, lines 360–369):
  specialization $\bar{\chi}^{(2)} = 0$ recovering $P_a$, $M$, $\mathfrak{A}_{ab}$,
  $\mathfrak{B}_a$, $\mathfrak{C}^a = 0$, and $\mathfrak{D}$.
-/

public section

namespace Papers.arxiv_2211_00477

open Matrix ContinuousLinearMap

/-! ### Third-order Helmholtz free-energy expansion -/

/-- Third-order Taylor expansion of the Helmholtz free-energy density $\mathcal{F}(E^a, H; T)$
in $(2+1)$ dimensions (`main.tex` Appendix A, lines 452–454). -/
noncomputable def helmholtzFreeEnergy (F0 eps0 mu0 : ℝ) (Ps alpha1 beta2 : Fin 3 → ℝ)
    (Ms chiBar1 chiBar2 : ℝ) (chi1 alpha2 : Matrix (Fin 3) (Fin 3) ℝ)
    (chi2 : Fin 3 → Fin 3 → Fin 3 → ℝ) (E : Fin 3 → ℝ) (H : ℝ) : ℝ :=
  F0 - (∑ a : Fin 3, Ps a * E a) - Ms * H -
    (1 / 2 : ℝ) * eps0 * (∑ a : Fin 3, ∑ b : Fin 3, chi1 a b * E a * E b) -
    (1 / 2 : ℝ) * mu0 * chiBar1 * H ^ 2 -
    (∑ a : Fin 3, alpha1 a * E a) * H -
    (1 / 3 : ℝ) * eps0 *
      (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, chi2 a b c * E a * E b * E c) -
    (1 / 3 : ℝ) * mu0 * chiBar2 * H ^ 3 -
    (1 / 2 : ℝ) * (∑ a : Fin 3, ∑ b : Fin 3, alpha2 a b * E a * E b) * H -
    (1 / 2 : ℝ) * (∑ a : Fin 3, beta2 a * E a) * H ^ 2

theorem helmholtzFreeEnergy_def (F0 eps0 mu0 : ℝ) (Ps alpha1 beta2 : Fin 3 → ℝ)
    (Ms chiBar1 chiBar2 : ℝ) (chi1 alpha2 : Matrix (Fin 3) (Fin 3) ℝ)
    (chi2 : Fin 3 → Fin 3 → Fin 3 → ℝ) (E : Fin 3 → ℝ) (H : ℝ) :
    helmholtzFreeEnergy F0 eps0 mu0 Ps alpha1 beta2 Ms chiBar1 chiBar2 chi1 alpha2 chi2 E H =
      F0 - (∑ a : Fin 3, Ps a * E a) - Ms * H -
        (1 / 2 : ℝ) * eps0 * (∑ a : Fin 3, ∑ b : Fin 3, chi1 a b * E a * E b) -
        (1 / 2 : ℝ) * mu0 * chiBar1 * H ^ 2 -
        (∑ a : Fin 3, alpha1 a * E a) * H -
        (1 / 3 : ℝ) * eps0 *
          (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, chi2 a b c * E a * E b * E c) -
        (1 / 3 : ℝ) * mu0 * chiBar2 * H ^ 3 -
        (1 / 2 : ℝ) * (∑ a : Fin 3, ∑ b : Fin 3, alpha2 a b * E a * E b) * H -
        (1 / 2 : ℝ) * (∑ a : Fin 3, beta2 a * E a) * H ^ 2 := by
  unfold helmholtzFreeEnergy
  rfl

@[simp]
theorem helmholtzFreeEnergy_apply (F0 eps0 mu0 : ℝ) (Ps alpha1 beta2 : Fin 3 → ℝ)
    (Ms chiBar1 chiBar2 : ℝ) (chi1 alpha2 : Matrix (Fin 3) (Fin 3) ℝ)
    (chi2 : Fin 3 → Fin 3 → Fin 3 → ℝ) (E : Fin 3 → ℝ) (H : ℝ) :
    helmholtzFreeEnergy F0 eps0 mu0 Ps alpha1 beta2 Ms chiBar1 chiBar2 chi1 alpha2 chi2 E H =
      F0 - (∑ a : Fin 3, Ps a * E a) - Ms * H -
        (1 / 2 : ℝ) * eps0 * (∑ a : Fin 3, ∑ b : Fin 3, chi1 a b * E a * E b) -
        (1 / 2 : ℝ) * mu0 * chiBar1 * H ^ 2 -
        (∑ a : Fin 3, alpha1 a * E a) * H -
        (1 / 3 : ℝ) * eps0 *
          (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, chi2 a b c * E a * E b * E c) -
        (1 / 3 : ℝ) * mu0 * chiBar2 * H ^ 3 -
        (1 / 2 : ℝ) * (∑ a : Fin 3, ∑ b : Fin 3, alpha2 a b * E a * E b) * H -
        (1 / 2 : ℝ) * (∑ a : Fin 3, beta2 a * E a) * H ^ 2 := by
  unfold helmholtzFreeEnergy
  rfl

theorem helmholtzFreeEnergy_zero_fields (F0 eps0 mu0 : ℝ) (Ps alpha1 beta2 : Fin 3 → ℝ)
    (Ms chiBar1 chiBar2 : ℝ) (chi1 alpha2 : Matrix (Fin 3) (Fin 3) ℝ)
    (chi2 : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    helmholtzFreeEnergy F0 eps0 mu0 Ps alpha1 beta2 Ms chiBar1 chiBar2 chi1 alpha2 chi2 0 0 =
      F0 := by
  simp

/-! ### Thermodynamic polarization and magnetization via partial derivatives -/

/-- Thermodynamic polarization covector $P_a = -\partial \mathcal{F} / \partial E^a$
(`main.tex` Appendix A, lines 462–463). -/
noncomputable def thermoPolarization (eps0 : ℝ) (Ps alpha1 beta2 : Fin 3 → ℝ)
    (chi1 alpha2 : Matrix (Fin 3) (Fin 3) ℝ) (chi2 : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (E : Fin 3 → ℝ) (H : ℝ) (a : Fin 3) : ℝ :=
  Ps a + eps0 * (∑ b : Fin 3, chi1 a b * E b) + alpha1 a * H +
    eps0 * (∑ b : Fin 3, ∑ c : Fin 3, chi2 a b c * E b * E c) +
    (∑ b : Fin 3, alpha2 a b * E b) * H + (1 / 2 : ℝ) * beta2 a * H ^ 2

theorem thermoPolarization_def (eps0 : ℝ) (Ps alpha1 beta2 : Fin 3 → ℝ)
    (chi1 alpha2 : Matrix (Fin 3) (Fin 3) ℝ) (chi2 : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (E : Fin 3 → ℝ) (H : ℝ) :
    thermoPolarization eps0 Ps alpha1 beta2 chi1 alpha2 chi2 E H =
      fun a ↦
        Ps a + eps0 * (∑ b : Fin 3, chi1 a b * E b) + alpha1 a * H +
          eps0 * (∑ b : Fin 3, ∑ c : Fin 3, chi2 a b c * E b * E c) +
          (∑ b : Fin 3, alpha2 a b * E b) * H + (1 / 2 : ℝ) * beta2 a * H ^ 2 := by
  unfold thermoPolarization
  rfl

@[simp]
theorem thermoPolarization_apply (eps0 : ℝ) (Ps alpha1 beta2 : Fin 3 → ℝ)
    (chi1 alpha2 : Matrix (Fin 3) (Fin 3) ℝ) (chi2 : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (E : Fin 3 → ℝ) (H : ℝ) (a : Fin 3) :
    thermoPolarization eps0 Ps alpha1 beta2 chi1 alpha2 chi2 E H a =
      Ps a + eps0 * (∑ b : Fin 3, chi1 a b * E b) + alpha1 a * H +
        eps0 * (∑ b : Fin 3, ∑ c : Fin 3, chi2 a b c * E b * E c) +
        (∑ b : Fin 3, alpha2 a b * E b) * H + (1 / 2 : ℝ) * beta2 a * H ^ 2 := by
  unfold thermoPolarization
  rfl

/-- For purely spatial material tensors (vanishing $0$-index components), `thermoPolarization` is
spatial with respect to `stdObserver` and invariant under `raiseIndex`, reconciling $P^a$ and
$P_a$ in `main.tex` line 462. -/
theorem raiseIndex_thermoPolarization_eq_self {eps0 : ℝ} {Ps alpha1 beta2 : Fin 3 → ℝ}
    {chi1 alpha2 : Matrix (Fin 3) (Fin 3) ℝ} {chi2 : Fin 3 → Fin 3 → Fin 3 → ℝ}
    (hPs : Ps 0 = 0) (halpha1 : alpha1 0 = 0) (hbeta2 : beta2 0 = 0)
    (hchi1 : ∀ b : Fin 3, chi1 0 b = 0) (halpha2 : ∀ b : Fin 3, alpha2 0 b = 0)
    (hchi2 : ∀ b c : Fin 3, chi2 0 b c = 0) (E : Fin 3 → ℝ) (H : ℝ) :
    raiseIndex (thermoPolarization eps0 Ps alpha1 beta2 chi1 alpha2 chi2 E H) =
      thermoPolarization eps0 Ps alpha1 beta2 chi1 alpha2 chi2 E H := by
  ext a
  fin_cases a <;> simp [hPs, halpha1, hbeta2, hchi1, halpha2, hchi2]

/-- Thermodynamic magnetization scalar $M = -\mu_0^{-1} \partial \mathcal{F} / \partial H$
(`main.tex` Appendix A, lines 469–471). -/
noncomputable def thermoMagnetization (mu0 : ℝ) (alpha1 beta2 : Fin 3 → ℝ)
    (Ms chiBar1 chiBar2 : ℝ) (alpha2 : Matrix (Fin 3) (Fin 3) ℝ)
    (E : Fin 3 → ℝ) (H : ℝ) : ℝ :=
  (1 / mu0) * Ms + chiBar1 * H + (1 / mu0) * (∑ a : Fin 3, alpha1 a * E a) +
    chiBar2 * H ^ 2 + (1 / (2 * mu0)) * (∑ a : Fin 3, ∑ b : Fin 3, alpha2 a b * E a * E b) +
    (1 / mu0) * (∑ a : Fin 3, beta2 a * E a) * H

theorem thermoMagnetization_def (mu0 : ℝ) (alpha1 beta2 : Fin 3 → ℝ)
    (Ms chiBar1 chiBar2 : ℝ) (alpha2 : Matrix (Fin 3) (Fin 3) ℝ)
    (E : Fin 3 → ℝ) (H : ℝ) :
    thermoMagnetization mu0 alpha1 beta2 Ms chiBar1 chiBar2 alpha2 E H =
      (1 / mu0) * Ms + chiBar1 * H + (1 / mu0) * (∑ a : Fin 3, alpha1 a * E a) +
        chiBar2 * H ^ 2 + (1 / (2 * mu0)) * (∑ a : Fin 3, ∑ b : Fin 3, alpha2 a b * E a * E b) +
        (1 / mu0) * (∑ a : Fin 3, beta2 a * E a) * H := by
  unfold thermoMagnetization
  rfl

@[simp]
theorem thermoMagnetization_apply (mu0 : ℝ) (alpha1 beta2 : Fin 3 → ℝ)
    (Ms chiBar1 chiBar2 : ℝ) (alpha2 : Matrix (Fin 3) (Fin 3) ℝ)
    (E : Fin 3 → ℝ) (H : ℝ) :
    thermoMagnetization mu0 alpha1 beta2 Ms chiBar1 chiBar2 alpha2 E H =
      (1 / mu0) * Ms + chiBar1 * H + (1 / mu0) * (∑ a : Fin 3, alpha1 a * E a) +
        chiBar2 * H ^ 2 + (1 / (2 * mu0)) * (∑ a : Fin 3, ∑ b : Fin 3, alpha2 a b * E a * E b) +
        (1 / mu0) * (∑ a : Fin 3, beta2 a * E a) * H := by
  unfold thermoMagnetization
  rfl

private lemma hasFDerivAt_coord (E : Fin 3 → ℝ) (i : Fin 3) :
    HasFDerivAt (fun E' : Fin 3 → ℝ ↦ E' i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i) E :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt

private lemma hasFDerivAt_linear_E (w : Fin 3 → ℝ) (E : Fin 3 → ℝ) :
    HasFDerivAt (fun E' : Fin 3 → ℝ ↦ ∑ i : Fin 3, w i * E' i)
      (∑ i : Fin 3, w i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i) E :=
  HasFDerivAt.fun_sum fun i _ ↦ (hasFDerivAt_coord E i).const_mul (w i)

private lemma hasFDerivAt_quadratic_E (M : Matrix (Fin 3) (Fin 3) ℝ) (E : Fin 3 → ℝ) :
    HasFDerivAt (fun E' : Fin 3 → ℝ ↦ ∑ i : Fin 3, ∑ j : Fin 3, M i j * E' i * E' j)
      (∑ i : Fin 3, ∑ j : Fin 3,
        (((M i j * E i : ℝ) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j) +
         ((E j : ℝ) • ((M i j : ℝ) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i)))) E := by
  refine HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦ ?_
  exact ((hasFDerivAt_coord E i).const_mul (M i j)).mul (hasFDerivAt_coord E j)

private lemma hasFDerivAt_cubic_E (T : Fin 3 → Fin 3 → Fin 3 → ℝ) (E : Fin 3 → ℝ) :
    HasFDerivAt (fun E' : Fin 3 → ℝ ↦
        ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, T i j k * E' i * E' j * E' k)
      (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
        (((T i j k * E i * E j : ℝ) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k) +
         ((E k : ℝ) •
           (((T i j k * E i : ℝ) •
               ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j) +
            ((E j : ℝ) • ((T i j k : ℝ) •
               ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i))))))
      E := by
  refine HasFDerivAt.fun_sum fun i _ ↦
    HasFDerivAt.fun_sum fun j _ ↦ HasFDerivAt.fun_sum fun k _ ↦ ?_
  exact (((hasFDerivAt_coord E i).const_mul (T i j k)).mul (hasFDerivAt_coord E j)).mul
    (hasFDerivAt_coord E k)

/-- Exact partial derivative $-\partial \mathcal{F} / \partial E^a = P_a$ of the third-order
Helmholtz free energy under index symmetries of $\chi^{(1)}_{ab}$, $\alpha^{(2)}_{ab}$, and
$\chi^{(2)}_{abc}$ (`main.tex` Appendix A, lines 462–463). -/
theorem neg_fderiv_helmholtzFreeEnergy_E (F0 eps0 mu0 : ℝ) (Ps alpha1 beta2 : Fin 3 → ℝ)
    (Ms chiBar1 chiBar2 : ℝ) (chi1 alpha2 : Matrix (Fin 3) (Fin 3) ℝ)
    (chi2 : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (hchi1 : chi1.IsSymm) (halpha2 : alpha2.IsSymm)
    (hchi2_ab : ∀ a b c : Fin 3, chi2 a b c = chi2 b a c)
    (hchi2_bc : ∀ a b c : Fin 3, chi2 a b c = chi2 a c b)
    (E : Fin 3 → ℝ) (H : ℝ) (a : Fin 3) :
    -fderiv ℝ (fun E' ↦
        helmholtzFreeEnergy F0 eps0 mu0 Ps alpha1 beta2 Ms chiBar1 chiBar2 chi1 alpha2 chi2 E' H)
      E (Pi.single a 1) =
      thermoPolarization eps0 Ps alpha1 beta2 chi1 alpha2 chi2 E H a := by
  have h0 : HasFDerivAt (fun _ : Fin 3 → ℝ ↦ F0) (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) E :=
    hasFDerivAt_const F0 E
  have h1 := hasFDerivAt_linear_E Ps E
  have h2 : HasFDerivAt (fun _ : Fin 3 → ℝ ↦ Ms * H) (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) E :=
    hasFDerivAt_const (Ms * H) E
  have h3 := (hasFDerivAt_quadratic_E chi1 E).const_mul ((1 / 2 : ℝ) * eps0)
  have h4 : HasFDerivAt (fun _ : Fin 3 → ℝ ↦ (1 / 2 : ℝ) * mu0 * chiBar1 * H ^ 2)
      (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) E :=
    hasFDerivAt_const _ E
  have h5 := (hasFDerivAt_linear_E alpha1 E).mul_const H
  have h6 := (hasFDerivAt_cubic_E chi2 E).const_mul ((1 / 3 : ℝ) * eps0)
  have h7 : HasFDerivAt (fun _ : Fin 3 → ℝ ↦ (1 / 3 : ℝ) * mu0 * chiBar2 * H ^ 3)
      (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) E :=
    hasFDerivAt_const _ E
  have h8 := ((hasFDerivAt_quadratic_E alpha2 E).const_mul (1 / 2 : ℝ)).mul_const H
  have h9 := ((hasFDerivAt_linear_E beta2 E).const_mul (1 / 2 : ℝ)).mul_const (H ^ 2)
  have htot := ((((((((h0.sub h1).sub h2).sub h3).sub h4).sub h5).sub h6).sub h7).sub h8).sub h9
  have hfd : fderiv ℝ (fun E' ↦
      helmholtzFreeEnergy F0 eps0 mu0 Ps alpha1 beta2 Ms chiBar1 chiBar2 chi1 alpha2 chi2 E' H)
      E = _ := htot.fderiv
  rw [hfd]
  fin_cases a <;>
    simp [Fin.sum_univ_three, smul_eq_mul] <;>
    simp only [hchi1.apply 0 1, hchi1.apply 0 2, hchi1.apply 1 2,
      halpha2.apply 0 1, halpha2.apply 0 2, halpha2.apply 1 2,
      hchi2_bc 0 1 0, hchi2_bc 0 2 0, hchi2_bc 1 1 0,
      hchi2_bc 1 2 0, hchi2_bc 2 1 0, hchi2_bc 2 2 0,
      hchi2_bc 0 2 1, hchi2_bc 2 2 1, hchi2_bc 1 2 1,
      hchi2_ab 1 0 0, hchi2_ab 1 0 1, hchi2_ab 1 0 2,
      hchi2_ab 2 0 0, hchi2_ab 2 0 1, hchi2_ab 2 0 2,
      hchi2_ab 2 1 1, hchi2_ab 2 1 2] <;>
    ring

/-- Exact partial derivative $-\partial \mathcal{F} / \partial H = \mu_0 M$ of the third-order
Helmholtz free energy (`main.tex` Appendix A, lines 469–471). -/
theorem neg_fderiv_helmholtzFreeEnergy_H (F0 eps0 mu0 : ℝ) (Ps alpha1 beta2 : Fin 3 → ℝ)
    (Ms chiBar1 chiBar2 : ℝ) (chi1 alpha2 : Matrix (Fin 3) (Fin 3) ℝ)
    (chi2 : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (hmu0 : mu0 ≠ 0) (E : Fin 3 → ℝ) (H : ℝ) :
    -fderiv ℝ (fun H' ↦
        helmholtzFreeEnergy F0 eps0 mu0 Ps alpha1 beta2 Ms chiBar1 chiBar2 chi1 alpha2 chi2 E H')
      H 1 =
      mu0 * thermoMagnetization mu0 alpha1 beta2 Ms chiBar1 chiBar2 alpha2 E H := by
  let c0 : ℝ := F0 - (∑ a : Fin 3, Ps a * E a)
  let c2 : ℝ := (1 / 2 : ℝ) * eps0 * (∑ a : Fin 3, ∑ b : Fin 3, chi1 a b * E a * E b)
  let c3 : ℝ := (1 / 3 : ℝ) * eps0 *
    (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, chi2 a b c * E a * E b * E c)
  have hid : HasFDerivAt (fun H' : ℝ ↦ H') (ContinuousLinearMap.id ℝ ℝ) H := hasFDerivAt_id H
  have hH2 : HasFDerivAt (fun H' : ℝ ↦ H' * H')
      (H • ContinuousLinearMap.id ℝ ℝ + H • ContinuousLinearMap.id ℝ ℝ) H := hid.mul hid
  have hH3 : HasFDerivAt (fun H' : ℝ ↦ H' * H' * H')
      ((H * H) • ContinuousLinearMap.id ℝ ℝ +
        H • (H • ContinuousLinearMap.id ℝ ℝ + H • ContinuousLinearMap.id ℝ ℝ)) H :=
    hH2.mul hid
  have htot : HasFDerivAt (fun H' : ℝ ↦
      c0 - Ms * H' - c2 - (1 / 2 : ℝ) * mu0 * chiBar1 * (H' * H') -
      (∑ a : Fin 3, alpha1 a * E a) * H' - c3 -
      (1 / 3 : ℝ) * mu0 * chiBar2 * (H' * H' * H') -
      (1 / 2 : ℝ) * (∑ a : Fin 3, ∑ b : Fin 3, alpha2 a b * E a * E b) * H' -
      (1 / 2 : ℝ) * (∑ a : Fin 3, beta2 a * E a) * (H' * H')) _ H :=
    ((((((((hasFDerivAt_const c0 H).sub (hid.const_mul Ms)).sub (hasFDerivAt_const c2 H)).sub
      (hH2.const_mul ((1 / 2 : ℝ) * mu0 * chiBar1))).sub
      (hid.const_mul (∑ a : Fin 3, alpha1 a * E a))).sub (hasFDerivAt_const c3 H)).sub
      (hH3.const_mul ((1 / 3 : ℝ) * mu0 * chiBar2))).sub
      (hid.const_mul ((1 / 2 : ℝ) * (∑ a : Fin 3, ∑ b : Fin 3, alpha2 a b * E a * E b)))).sub
      (hH2.const_mul ((1 / 2 : ℝ) * (∑ a : Fin 3, beta2 a * E a)))
  have hfn : (fun H' : ℝ ↦
      helmholtzFreeEnergy F0 eps0 mu0 Ps alpha1 beta2 Ms chiBar1 chiBar2 chi1 alpha2 chi2 E H') =
      fun H' : ℝ ↦
        c0 - Ms * H' - c2 - (1 / 2 : ℝ) * mu0 * chiBar1 * (H' * H') -
        (∑ a : Fin 3, alpha1 a * E a) * H' - c3 -
        (1 / 3 : ℝ) * mu0 * chiBar2 * (H' * H' * H') -
        (1 / 2 : ℝ) * (∑ a : Fin 3, ∑ b : Fin 3, alpha2 a b * E a * E b) * H' -
        (1 / 2 : ℝ) * (∑ a : Fin 3, beta2 a * E a) * (H' * H') := by
    ext H'
    simp only [helmholtzFreeEnergy_apply, c0, c2, c3, sq, pow_three]
    ring
  rw [hfn, htot.fderiv]
  simp only [sub_apply, add_apply, smul_apply, zero_apply, id_apply, smul_eq_mul,
    thermoMagnetization_apply]
  field_simp [hmu0]
  ring

/-! ### Excitation relations `D_fnc_E`, `B_fnc_H` and source discrepancies -/

/-- Thermodynamic electric displacement covector $D_a = \varepsilon_0 E_a + P_a$
(`main.tex` Appendix A, line 475). -/
noncomputable def thermoElectricDisplacement (eps0 : ℝ) (Ps alpha1 beta2 : Fin 3 → ℝ)
    (chi1 alpha2 : Matrix (Fin 3) (Fin 3) ℝ) (chi2 : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (E : Fin 3 → ℝ) (H : ℝ) (a : Fin 3) : ℝ :=
  eps0 * lowerIndex E a + thermoPolarization eps0 Ps alpha1 beta2 chi1 alpha2 chi2 E H a

theorem thermoElectricDisplacement_def (eps0 : ℝ) (Ps alpha1 beta2 : Fin 3 → ℝ)
    (chi1 alpha2 : Matrix (Fin 3) (Fin 3) ℝ) (chi2 : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (E : Fin 3 → ℝ) (H : ℝ) :
    thermoElectricDisplacement eps0 Ps alpha1 beta2 chi1 alpha2 chi2 E H =
      fun a ↦
        eps0 * lowerIndex E a + thermoPolarization eps0 Ps alpha1 beta2 chi1 alpha2 chi2 E H a := by
  unfold thermoElectricDisplacement
  rfl

@[simp]
theorem thermoElectricDisplacement_apply (eps0 : ℝ) (Ps alpha1 beta2 : Fin 3 → ℝ)
    (chi1 alpha2 : Matrix (Fin 3) (Fin 3) ℝ) (chi2 : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (E : Fin 3 → ℝ) (H : ℝ) (a : Fin 3) :
    thermoElectricDisplacement eps0 Ps alpha1 beta2 chi1 alpha2 chi2 E H a =
      eps0 * lowerIndex E a + thermoPolarization eps0 Ps alpha1 beta2 chi1 alpha2 chi2 E H a := by
  unfold thermoElectricDisplacement
  rfl

/-- Thermodynamic magnetic induction scalar $B = \mu_0 (H + M)$
(`main.tex` Appendix A, line 483). -/
noncomputable def thermoMagneticInduction (mu0 : ℝ) (alpha1 beta2 : Fin 3 → ℝ)
    (Ms chiBar1 chiBar2 : ℝ) (alpha2 : Matrix (Fin 3) (Fin 3) ℝ)
    (E : Fin 3 → ℝ) (H : ℝ) : ℝ :=
  mu0 * (H + thermoMagnetization mu0 alpha1 beta2 Ms chiBar1 chiBar2 alpha2 E H)

theorem thermoMagneticInduction_def (mu0 : ℝ) (alpha1 beta2 : Fin 3 → ℝ)
    (Ms chiBar1 chiBar2 : ℝ) (alpha2 : Matrix (Fin 3) (Fin 3) ℝ)
    (E : Fin 3 → ℝ) (H : ℝ) :
    thermoMagneticInduction mu0 alpha1 beta2 Ms chiBar1 chiBar2 alpha2 E H =
      mu0 * (H + thermoMagnetization mu0 alpha1 beta2 Ms chiBar1 chiBar2 alpha2 E H) := by
  unfold thermoMagneticInduction
  rfl

@[simp]
theorem thermoMagneticInduction_apply (mu0 : ℝ) (alpha1 beta2 : Fin 3 → ℝ)
    (Ms chiBar1 chiBar2 : ℝ) (alpha2 : Matrix (Fin 3) (Fin 3) ℝ)
    (E : Fin 3 → ℝ) (H : ℝ) :
    thermoMagneticInduction mu0 alpha1 beta2 Ms chiBar1 chiBar2 alpha2 E H =
      mu0 * (H + thermoMagnetization mu0 alpha1 beta2 Ms chiBar1 chiBar2 alpha2 E H) := by
  unfold thermoMagneticInduction
  rfl

/-- Agreement of `thermoElectricDisplacement` with Eq. `D_fnc_E` (`main.tex` lines 479–480) when
spontaneous polarization vanishes ($P^{(s)}_a = 0$), $E^a$ is spatial in the rest frame
($E^0 = 0$), and $\varepsilon_0 \neq 0$. -/
theorem thermoElectricDisplacement_eq_D_fnc_E {eps0 : ℝ} (heps0 : eps0 ≠ 0)
    (alpha1 beta2 : Fin 3 → ℝ) (chi1 alpha2 : Matrix (Fin 3) (Fin 3) ℝ)
    (chi2 : Fin 3 → Fin 3 → Fin 3 → ℝ) {E : Fin 3 → ℝ} (hE : IsSpatialVec stdObserver E)
    (H : ℝ) (a : Fin 3) :
    thermoElectricDisplacement eps0 0 alpha1 beta2 chi1 alpha2 chi2 E H a =
      eps0 * ((∑ b : Fin 3, (if a = b then (1 : ℝ) else 0) * E b) +
        (∑ b : Fin 3, chi1 a b * E b) +
        (∑ b : Fin 3, ∑ c : Fin 3, chi2 a b c * E b * E c) +
        (1 / eps0) * (∑ b : Fin 3, alpha2 a b * H * E b)) +
      (alpha1 a + (1 / 2 : ℝ) * beta2 a * H) * H := by
  have hE0 : E 0 = 0 := by
    have hsp := hE
    rw [isSpatialVec_iff] at hsp
    simp only [minkowskiBilin_apply, stdObserver_apply] at hsp
    norm_num at hsp
    exact hsp
  fin_cases a <;>
    simp [Fin.sum_univ_three, hE0] <;>
    field_simp [heps0] <;>
    ring

/-- Agreement of `thermoMagneticInduction` with the corrected sum form of Eq. `B_fnc_H`
(`main.tex` line 487 with the omitted `+` sign restored) when spontaneous magnetization vanishes
($M^{(s)} = 0$) and $\mu_0 \neq 0$. -/
theorem thermoMagneticInduction_eq_B_fnc_H_repaired {mu0 : ℝ} (hmu0 : mu0 ≠ 0)
    (alpha1 beta2 : Fin 3 → ℝ) (chiBar1 chiBar2 : ℝ) (alpha2 : Matrix (Fin 3) (Fin 3) ℝ)
    (E : Fin 3 → ℝ) (H : ℝ) :
    thermoMagneticInduction mu0 alpha1 beta2 0 chiBar1 chiBar2 alpha2 E H =
      mu0 * (1 + chiBar1 + chiBar2 * H + (1 / mu0) * (∑ a : Fin 3, beta2 a * E a)) * H +
        ∑ a : Fin 3, (alpha1 a + (1 / 2 : ℝ) * ∑ b : Fin 3, alpha2 a b * E b) * E a := by
  simp only [thermoMagneticInduction_apply, thermoMagnetization_apply, Fin.sum_univ_three]
  field_simp [hmu0]
  ring

/-- Counterexample to the literal product reading of Eq. `B_fnc_H` (`main.tex` line 487, where
the `+` between the two lines was omitted): even with $M^{(s)} = 0$ and $\mu_0 = 1 \neq 0$,
taking $E = (0, 1, 0)$, $\alpha^{(1)} = (0, 1, 0)$, $H = 0$, and all other susceptibilities zero
gives $B = \mu_0 (H + M) = 1$, whereas the literal product evaluates to $0$. -/
theorem erratum_B_fnc_H_missing_plus :
    let mu0 : ℝ := 1
    let alpha1 : Fin 3 → ℝ := ![0, 1, 0]
    let beta2 : Fin 3 → ℝ := 0
    let alpha2 : Matrix (Fin 3) (Fin 3) ℝ := 0
    let E : Fin 3 → ℝ := ![0, 1, 0]
    let H : ℝ := 0
    thermoMagneticInduction mu0 alpha1 beta2 0 0 0 alpha2 E H = 1 ∧
      (mu0 * (1 + 0 + 0 * H + (1 / mu0) * (∑ a : Fin 3, beta2 a * E a)) * H) *
        (∑ a : Fin 3, (alpha1 a + (1 / 2 : ℝ) * ∑ b : Fin 3, alpha2 a b * E b) * E a) = 0 := by
  simp [Fin.sum_univ_three]

/-- Counterexample showing that Eq. `D_fnc_E` (`main.tex` lines 479–480) omits the spontaneous
polarization term $P^{(s)}_a$: for $P^{(s)} = (0, 1, 0)$, $\varepsilon_0 = 1$, $E = 0$, $H = 0$,
and zero susceptibilities, $D_1 = \varepsilon_0 E_1 + P_1 = 1$, whereas `D_fnc_E` gives $0$. -/
theorem erratum_D_fnc_E_spontaneous :
    let eps0 : ℝ := 1
    let Ps : Fin 3 → ℝ := ![0, 1, 0]
    let alpha1 : Fin 3 → ℝ := 0
    let beta2 : Fin 3 → ℝ := 0
    let chi1 : Matrix (Fin 3) (Fin 3) ℝ := 0
    let alpha2 : Matrix (Fin 3) (Fin 3) ℝ := 0
    let chi2 : Fin 3 → Fin 3 → Fin 3 → ℝ := 0
    let E : Fin 3 → ℝ := 0
    let H : ℝ := 0
    thermoElectricDisplacement eps0 Ps alpha1 beta2 chi1 alpha2 chi2 E H 1 = 1 ∧
      eps0 * ((∑ b : Fin 3, (if (1 : Fin 3) = b then (1 : ℝ) else 0) * E b) +
        (∑ b : Fin 3, chi1 1 b * E b) +
        (∑ b : Fin 3, ∑ c : Fin 3, chi2 1 b c * E b * E c) +
        (1 / eps0) * (∑ b : Fin 3, alpha2 1 b * H * E b)) +
      (alpha1 1 + (1 / 2 : ℝ) * beta2 1 * H) * H = 0 := by
  simp

/-- Counterexample showing that Eq. `B_fnc_H` (`main.tex` line 487) omits the spontaneous
magnetization term $M^{(s)}$: for $M^{(s)} = 1$, $\mu_0 = 1$, $E = 0$, $H = 0$, and zero
susceptibilities, $B = \mu_0(H + M) = 1$, whereas `B_fnc_H` gives $0$. -/
theorem erratum_B_fnc_H_spontaneous :
    let mu0 : ℝ := 1
    let Ms : ℝ := 1
    let alpha1 : Fin 3 → ℝ := 0
    let beta2 : Fin 3 → ℝ := 0
    let alpha2 : Matrix (Fin 3) (Fin 3) ℝ := 0
    let E : Fin 3 → ℝ := 0
    let H : ℝ := 0
    thermoMagneticInduction mu0 alpha1 beta2 Ms 0 0 alpha2 E H = 1 ∧
      mu0 * (1 + 0 + 0 * H + (1 / mu0) * (∑ a : Fin 3, beta2 a * E a)) * H +
        ∑ a : Fin 3, (alpha1 a + (1 / 2 : ℝ) * ∑ b : Fin 3, alpha2 a b * E b) * E a = 0 := by
  simp

/-! ### Reduction to Section V.C (`bar{\chi}^{(2)} = 0`) -/

/-- Specialization of `thermoPolarization` to Section V.C (`main.tex` line 362):
$P_a = \varepsilon_0 \chi^{(1)}_{ab} E^b + \frac{1}{2} \chi^{(2)}_a H^2$. -/
theorem secVC_thermoPolarization (eps0 : ℝ) (chi1 : Matrix (Fin 3) (Fin 3) ℝ)
    (chi2Vec E : Fin 3 → ℝ) (H : ℝ) (a : Fin 3) :
    thermoPolarization eps0 0 0 chi2Vec chi1 0 0 E H a =
      eps0 * (∑ b : Fin 3, chi1 a b * E b) + (1 / 2 : ℝ) * chi2Vec a * H ^ 2 := by
  simp [Fin.sum_univ_three]

/-- Specialization of `thermoMagnetization` to Section V.C (`main.tex` line 363):
$M = \tilde{\chi}^{(1)} H + \mu_0^{-1} \chi^{(2)}_a E^a H$. -/
theorem secVC_thermoMagnetization (mu0 chiBar : ℝ) (chi2Vec E : Fin 3 → ℝ) (H : ℝ) :
    thermoMagnetization mu0 0 chi2Vec 0 chiBar 0 0 E H =
      chiBar * H + (1 / mu0) * (∑ a : Fin 3, chi2Vec a * E a) * H := by
  simp [Fin.sum_univ_three]

/-- Solving the linear magnetic relation $B = \mu_0(H + M)$ at $\bar{\chi}^{(2)} = 0$ recovers
$H = \mathfrak{D} B = \mathrm{constitutiveH}(0, E, \mathfrak{D}, B)$ with
$\mathfrak{D} = [\mu_0(1 + \tilde{\chi}^{(1)}) + \chi^{(2)}_a E^a]^{-1}$
(`main.tex` lines 369 and 490). -/
theorem secVC_solve_constitutiveH {mu0 : ℝ} (hmu0 : mu0 ≠ 0) (chiBar : ℝ)
    (chi2Vec E : Fin 3 → ℝ) {H B : ℝ}
    (hdenom : mu0 * (1 + chiBar) + ∑ a : Fin 3, chi2Vec a * E a ≠ 0)
    (hB : B = thermoMagneticInduction mu0 0 chi2Vec 0 chiBar 0 0 E H) :
    H = constitutiveH 0 E ((mu0 * (1 + chiBar) + ∑ a : Fin 3, chi2Vec a * E a)⁻¹) B := by
  rw [hB]
  simp only [thermoMagneticInduction_apply, thermoMagnetization_apply, constitutiveH_apply,
    Pi.zero_apply, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add,
    Fin.sum_univ_three] at hdenom ⊢
  field_simp [hmu0, hdenom]
  ring

/-- Substituting $H = \mathfrak{D} B$ into $D_a = \varepsilon_0 E_a + P_a$ in the rest frame
recovers $D = \mathrm{constitutiveD}(\mathfrak{A}, \mathfrak{B}, E, B)$ with
$\mathfrak{A}_{ab} = \varepsilon_0 (h_{ab} + \chi^{(1)}_{ab})$ and
$\mathfrak{B}_a = \frac{1}{2} B \mathfrak{D}^2 \chi^{(2)}_a$
(`main.tex` lines 368–369 and 490). -/
theorem secVC_constitutiveD (eps0 : ℝ) {mu0 : ℝ} (hmu0 : mu0 ≠ 0) (chiBar : ℝ)
    (chi1 : Matrix (Fin 3) (Fin 3) ℝ) (chi2Vec : Fin 3 → ℝ)
    {E : Fin 3 → ℝ} (hE : IsSpatialVec stdObserver E) {H B : ℝ}
    (hdenom : mu0 * (1 + chiBar) + ∑ a : Fin 3, chi2Vec a * E a ≠ 0)
    (hB : B = thermoMagneticInduction mu0 0 chi2Vec 0 chiBar 0 0 E H) :
    thermoElectricDisplacement eps0 0 0 chi2Vec chi1 0 0 E H =
      constitutiveD (eps0 • (spatialProj stdObserver + chi1))
        (((1 / 2 : ℝ) * B *
          ((mu0 * (1 + chiBar) + ∑ a : Fin 3, chi2Vec a * E a)⁻¹) ^ 2) • chi2Vec) E B := by
  have hH : H = ((mu0 * (1 + chiBar) + ∑ a : Fin 3, chi2Vec a * E a)⁻¹) * B := by
    have hs := secVC_solve_constitutiveH hmu0 chiBar chi2Vec E hdenom hB
    simpa [constitutiveH_apply] using hs
  have hE0 : E 0 = 0 := by
    have hsp := hE
    rw [isSpatialVec_iff] at hsp
    simp only [minkowskiBilin_apply, stdObserver_apply] at hsp
    norm_num at hsp
    exact hsp
  ext a
  rw [hH]
  fin_cases a <;>
    simp [Fin.sum_univ_three, hE0, -inv_pow] <;>
    ring

end Papers.arxiv_2211_00477
