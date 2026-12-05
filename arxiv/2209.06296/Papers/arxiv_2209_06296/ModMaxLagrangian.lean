module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Antonio García, R. Abraham
   Sánchez-Isidro, "$\sqrt{T\bar{T}}$-deformed oscillator inspired by ModMax", arXiv:2209.06296
   (v1), https://arxiv.org/abs/2209.06296. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Four-Dimensional Covariant Lagrangian Deduction of ModMax Electrodynamics

This module formalizes Appendix D of `arXiv:2209.06296v1` under standard Lean axioms: the
Minkowski metric, Hodge dual, constitutive excitation tensor, mixed energy-momentum tensor and
Bessel-Hagen conformal trace criterion, Bianchi identity for $C^2$ 1-form potentials, the
repaired Gaillard-Zumino duality PDE and conformal factorization, coordinate Jacobian, hyperbolic
parametrization, unboundedness of the negative branch, and verification of conformal and duality
invariance of the 4D ModMax Lagrangian.

## Main declarations

* `Papers.arxiv_2209_06296.minkowskiEta`, `raiseIdx`, `hodgeDual4D`, `faradayS`, `faradayP`:
  Minkowski metric, Hodge dual, and Lorentz scalar/pseudoscalar invariants.
* `Papers.arxiv_2209_06296.excitationTensor`, `lagrangianStressTensor`,
  `bessel_hagen_trace_eq_zero_iff`, `faradayFromPotential`, `bianchi_identity_4D`: excitation
  and energy-momentum tensors, Bessel-Hagen conformal criterion, and Bianchi identity.
* `Papers.arxiv_2209_06296.gaillard_zumino_duality_iff`,
  `conformal_gaillard_zumino_factorized_iff`, `lagrangianCoordJacobian`, `lagrangianAnsatz`,
  `hyperbolic_param_iff`, `negative_branch_unbounded_below`, `modMaxLagrangian4D`,
  `modMaxLagrangian4D_conformal_and_duality`, `modMaxLagrangian4D_stressTensor`: repaired
  Gaillard-Zumino PDEs, hyperbolic ansatz, and 4D ModMax symmetries.

## Source correspondence

* Appendix D (`2209.06296v1.tex:1051-1125`): Lagrangian deduction
  of ModMax via Bessel-Hagen and Gaillard-Zumino criteria.

## Formalization notes

* In `\label{ecuacion-partial diferential-lagrangiana}` (`2209.06296v1.tex:1094`) and
  `\label{ecuacion diferencial partial lagrangian 2}` (`2209.06296v1.tex:1099`), the left-hand
  sides carry an extraneous factor of $4$; the exact repaired PDEs without the factor of $4$ are
  proved here (see `Papers/arxiv_2209_06296/README.md` and `Papers/arxiv_2209_06296/Errata.lean`).
-/

public section

namespace Papers.arxiv_2209_06296

/-- Minkowski metric $\eta_{\mu\nu} = \mathrm{diag}(-1, 1, 1, 1)$ on `Fin 4`. -/
def minkowskiEta : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![-1, 1, 1, 1]

theorem minkowskiEta_def : minkowskiEta = Matrix.diagonal ![-1, 1, 1, 1] := (rfl)

/-- Raising both indices of a covariant $4 \times 4$ tensor via
$F^{\mu\nu} = (\eta F \eta)^{\mu\nu}$. -/
def raiseIdx (F : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  minkowskiEta * F * minkowskiEta

theorem raiseIdx_def : raiseIdx = fun F ↦ minkowskiEta * F * minkowskiEta := (rfl)

@[simp] theorem raiseIdx_apply (F : Matrix (Fin 4) (Fin 4) ℝ) (μ ν : Fin 4) :
    raiseIdx F μ ν = ![-1, 1, 1, 1] μ * F μ ν * ![-1, 1, 1, 1] ν := by
  simp [raiseIdx, minkowskiEta, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_assoc]

/-- Covariant four-dimensional Hodge dual $\tilde{F}_{\mu\nu}$ in signature $(-,+,+,+)$. -/
noncomputable def hodgeDual4D (F : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of
    ![![0, -(1 / 2 : ℝ) * (F 2 3 - F 3 2), (1 / 2 : ℝ) * (F 1 3 - F 3 1),
          -(1 / 2 : ℝ) * (F 1 2 - F 2 1)],
      ![(1 / 2 : ℝ) * (F 2 3 - F 3 2), 0, (1 / 2 : ℝ) * (F 0 3 - F 3 0),
          -(1 / 2 : ℝ) * (F 0 2 - F 2 0)],
      ![-(1 / 2 : ℝ) * (F 1 3 - F 3 1), -(1 / 2 : ℝ) * (F 0 3 - F 3 0), 0,
          (1 / 2 : ℝ) * (F 0 1 - F 1 0)],
      ![(1 / 2 : ℝ) * (F 1 2 - F 2 1), (1 / 2 : ℝ) * (F 0 2 - F 2 0),
          -(1 / 2 : ℝ) * (F 0 1 - F 1 0), 0]]

theorem hodgeDual4D_def : hodgeDual4D = fun F ↦
    Matrix.of
      ![![0, -(1 / 2 : ℝ) * (F 2 3 - F 3 2), (1 / 2 : ℝ) * (F 1 3 - F 3 1),
            -(1 / 2 : ℝ) * (F 1 2 - F 2 1)],
        ![(1 / 2 : ℝ) * (F 2 3 - F 3 2), 0, (1 / 2 : ℝ) * (F 0 3 - F 3 0),
            -(1 / 2 : ℝ) * (F 0 2 - F 2 0)],
        ![-(1 / 2 : ℝ) * (F 1 3 - F 3 1), -(1 / 2 : ℝ) * (F 0 3 - F 3 0), 0,
            (1 / 2 : ℝ) * (F 0 1 - F 1 0)],
        ![(1 / 2 : ℝ) * (F 1 2 - F 2 1), (1 / 2 : ℝ) * (F 0 2 - F 2 0),
            -(1 / 2 : ℝ) * (F 0 1 - F 1 0), 0]] := (rfl)

/-- Lorentz scalar invariant $S = -\frac{1}{4} F_{\mu\nu} F^{\mu\nu}$. -/
noncomputable def faradayS (F : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  -(1 / 4 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4, F μ ν * raiseIdx F μ ν

theorem faradayS_def :
    faradayS = fun F ↦ -(1 / 4 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4, F μ ν * raiseIdx F μ ν := (rfl)

@[simp] theorem faradayS_apply (F : Matrix (Fin 4) (Fin 4) ℝ) :
    faradayS F = -(1 / 4 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4, F μ ν * raiseIdx F μ ν := (rfl)

/-- Lorentz pseudoscalar invariant $P = -\frac{1}{4} F_{\mu\nu} \tilde{F}^{\mu\nu}$. -/
noncomputable def faradayP (F : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  -(1 / 4 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4, F μ ν * raiseIdx (hodgeDual4D F) μ ν

theorem faradayP_def : faradayP = fun F ↦
    -(1 / 4 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4, F μ ν * raiseIdx (hodgeDual4D F) μ ν := (rfl)

@[simp] theorem faradayP_apply (F : Matrix (Fin 4) (Fin 4) ℝ) :
    faradayP F = -(1 / 4 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4, F μ ν * raiseIdx (hodgeDual4D F) μ ν :=
  (rfl)

private theorem skew4_entries {F : Matrix (Fin 4) (Fin 4) ℝ} (hF : F.transpose = -F) :
    F 0 0 = 0 ∧ F 1 1 = 0 ∧ F 2 2 = 0 ∧ F 3 3 = 0 ∧
      F 1 0 = -F 0 1 ∧ F 2 0 = -F 0 2 ∧ F 3 0 = -F 0 3 ∧
      F 2 1 = -F 1 2 ∧ F 3 1 = -F 1 3 ∧ F 3 2 = -F 2 3 := by
  have h : ∀ i j, F j i = -F i j := fun i j ↦ by
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun hF i) j
  exact ⟨by linarith [h 0 0], by linarith [h 1 1], by linarith [h 2 2], by linarith [h 3 3],
    h 0 1, h 0 2, h 0 3, h 1 2, h 1 3, h 2 3⟩

theorem hodgeDual4D_transpose (F : Matrix (Fin 4) (Fin 4) ℝ) :
    (hodgeDual4D F).transpose = -hodgeDual4D F := by
  ext μ ν; fin_cases μ <;> fin_cases ν <;> simp [hodgeDual4D]

theorem hodgeDual4D_hodgeDual4D {F : Matrix (Fin 4) (Fin 4) ℝ} (hF : F.transpose = -F) :
    hodgeDual4D (hodgeDual4D F) = -F := by
  obtain ⟨h00, h11, h22, h33, h10, h20, h30, h21, h31, h32⟩ := skew4_entries hF
  ext μ ν; fin_cases μ <;> fin_cases ν <;>
    simp [hodgeDual4D, h00, h11, h22, h33, h10, h20, h30, h21, h31, h32] <;> ring

/-- Covariant contraction identity
$\tilde{F}_{\mu\nu} \tilde{F}^{\mu\nu} = -F_{\mu\nu} F^{\mu\nu}$. -/
theorem hodgeDual4D_contraction_self {F : Matrix (Fin 4) (Fin 4) ℝ} (hF : F.transpose = -F) :
    ∑ μ : Fin 4, ∑ ν : Fin 4, hodgeDual4D F μ ν * raiseIdx (hodgeDual4D F) μ ν =
      -∑ μ : Fin 4, ∑ ν : Fin 4, F μ ν * raiseIdx F μ ν := by
  obtain ⟨h00, h11, h22, h33, h10, h20, h30, h21, h31, h32⟩ := skew4_entries hF
  simp only [Fin.sum_univ_four, raiseIdx_apply, hodgeDual4D, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h00, h11, h22, h33, h10, h20, h30,
    h21, h31, h32]
  ring

/-- Symmetric Hodge pairing $\tilde{F}_{\mu\nu} G^{\mu\nu} = F_{\mu\nu} \tilde{G}^{\mu\nu}$ for
skew-symmetric 2-forms. -/
theorem hodgeDual4D_pairing_comm {F G : Matrix (Fin 4) (Fin 4) ℝ}
    (hF : F.transpose = -F) (hG : G.transpose = -G) :
    ∑ μ : Fin 4, ∑ ν : Fin 4, hodgeDual4D F μ ν * raiseIdx G μ ν =
      ∑ μ : Fin 4, ∑ ν : Fin 4, F μ ν * raiseIdx (hodgeDual4D G) μ ν := by
  obtain ⟨f00, f11, f22, f33, f10, f20, f30, f21, f31, f32⟩ := skew4_entries hF
  obtain ⟨g00, g11, g22, g33, g10, g20, g30, g21, g31, g32⟩ := skew4_entries hG
  simp only [Fin.sum_univ_four, raiseIdx_apply, hodgeDual4D, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, f00, f11, f22, f33, f10, f20, f30,
    f21, f31, f32, g00, g11, g22, g33, g10, g20, g30, g21, g31, g32]
  ring

/-- Constitutive excitation tensor
$E_{\mu\nu} = -(\mathcal{L}_S F_{\mu\nu} + \mathcal{L}_P \tilde{F}_{\mu\nu})$. -/
noncomputable def excitationTensor
    (L_S L_P : ℝ) (F : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  -(L_S • F + L_P • hodgeDual4D F)

theorem excitationTensor_def :
    excitationTensor = fun L_S L_P F ↦ -(L_S • F + L_P • hodgeDual4D F) := (rfl)

@[simp] theorem excitationTensor_apply (L_S L_P : ℝ) (F : Matrix (Fin 4) (Fin 4) ℝ) :
    excitationTensor L_S L_P F = -(L_S • F + L_P • hodgeDual4D F) := (rfl)

/-- Directional derivative of `faradayS` at `F` along `H`:
$\left.\frac{d}{dt}\right|_{t=0} S(F + t H) = -\frac{1}{2} F_{\mu\nu} H^{\mu\nu}$. -/
theorem hasDerivAt_faradayS (F H : Matrix (Fin 4) (Fin 4) ℝ) :
    HasDerivAt (fun t : ℝ ↦ faradayS (F + t • H))
      (-(1 / 2 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4, F μ ν * raiseIdx H μ ν) 0 := by
  have hpoly : (fun t : ℝ ↦ faradayS (F + t • H)) = fun t : ℝ ↦ faradayS F +
      (-(1 / 2 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4, F μ ν * raiseIdx H μ ν) * t +
      (-(1 / 4 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4, H μ ν * raiseIdx H μ ν) * t ^ 2 := by
    ext t
    simp only [faradayS_apply, Fin.sum_univ_four, raiseIdx_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hpoly]
  have hd : HasDerivAt (fun t : ℝ ↦ faradayS F +
      (-(1 / 2 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4, F μ ν * raiseIdx H μ ν) * t +
      (-(1 / 4 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4, H μ ν * raiseIdx H μ ν) * t ^ 2)
      (0 + (-(1 / 2 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4, F μ ν * raiseIdx H μ ν) * 1 +
        (-(1 / 4 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4, H μ ν * raiseIdx H μ ν) * (2 * (0 : ℝ) ^ 1))
      0 :=
    ((hasDerivAt_const 0 (faradayS F)).add ((hasDerivAt_id (0 : ℝ)).const_mul _)).add
      ((hasDerivAt_pow 2 (0 : ℝ)).const_mul _)
  simpa using hd

/-- Directional derivative of `faradayP` at `F` along `H` for skew-symmetric 2-forms:
$\left.\frac{d}{dt}\right|_{t=0} P(F + t H) = -\frac{1}{2} \tilde{F}_{\mu\nu} H^{\mu\nu}$. -/
theorem hasDerivAt_faradayP {F H : Matrix (Fin 4) (Fin 4) ℝ}
    (hF : F.transpose = -F) (hH : H.transpose = -H) :
    HasDerivAt (fun t : ℝ ↦ faradayP (F + t • H))
      (-(1 / 2 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4, hodgeDual4D F μ ν * raiseIdx H μ ν) 0 := by
  obtain ⟨f00, f11, f22, f33, f10, f20, f30, f21, f31, f32⟩ := skew4_entries hF
  obtain ⟨g00, g11, g22, g33, g10, g20, g30, g21, g31, g32⟩ := skew4_entries hH
  have hpoly : (fun t : ℝ ↦ faradayP (F + t • H)) = fun t : ℝ ↦ faradayP F +
      (-(1 / 2 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4, hodgeDual4D F μ ν * raiseIdx H μ ν) * t +
      (-(1 / 4 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4, H μ ν * raiseIdx (hodgeDual4D H) μ ν) *
        t ^ 2 := by
    ext t
    simp only [faradayP_apply, Fin.sum_univ_four, raiseIdx_apply, hodgeDual4D, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, f00, f11, f22, f33, f10, f20, f30, f21, f31, f32, g00, g11, g22, g33,
      g10, g20, g30, g21, g31, g32]
    ring
  rw [hpoly]
  have hd : HasDerivAt (fun t : ℝ ↦ faradayP F +
      (-(1 / 2 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4, hodgeDual4D F μ ν * raiseIdx H μ ν) * t +
      (-(1 / 4 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4, H μ ν * raiseIdx (hodgeDual4D H) μ ν) *
        t ^ 2)
      (0 + (-(1 / 2 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4, hodgeDual4D F μ ν * raiseIdx H μ ν) * 1 +
        (-(1 / 4 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4, H μ ν * raiseIdx (hodgeDual4D H) μ ν) *
          (2 * (0 : ℝ) ^ 1)) 0 :=
    ((hasDerivAt_const 0 (faradayP F)).add ((hasDerivAt_id (0 : ℝ)).const_mul _)).add
      ((hasDerivAt_pow 2 (0 : ℝ)).const_mul _)
  simpa using hd

private theorem fderiv_uncurry_two_4d {ℒ : ℝ → ℝ → ℝ} {S P : ℝ}
    (hℒ : DifferentiableAt ℝ (Function.uncurry ℒ) (S, P)) (a b : ℝ) :
    fderiv ℝ (Function.uncurry ℒ) (S, P) (a, b) =
      a * deriv (fun s' ↦ ℒ s' P) S + b * deriv (fun p' ↦ ℒ S p') P := by
  have hp1 : HasDerivAt (fun x' : ℝ ↦ (x', P)) (1, 0) S := by
    convert HasDerivAt.prodMk (hasDerivAt_id S) (hasDerivAt_const S P) using 1
    simp
  have hp2 : HasDerivAt (fun y' : ℝ ↦ (S, y')) (0, 1) P := by
    convert HasDerivAt.prodMk (hasDerivAt_const P S) (hasDerivAt_id P) using 1
    simp
  have h1 := hℒ.hasFDerivAt.comp_hasDerivAt S hp1
  have h2 := hℒ.hasFDerivAt.comp_hasDerivAt P hp2
  have hab : (a, b) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) := by simp
  rw [hab, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← h1.deriv, ← h2.deriv]
  rfl

/-- Directional field-strength variation justifying `excitationTensor`
(`2209.06296v1.tex:1076`):
$\left.\frac{d}{dt}\right|_{t=0} \mathcal{L}(S(F + t H), P(F + t H)) =
\frac{1}{2} E_{\mu\nu} H^{\mu\nu}$. -/
theorem hasDerivAt_lagrangian4D_excitationTensor {ℒ : ℝ → ℝ → ℝ}
    {F H : Matrix (Fin 4) (Fin 4) ℝ} (hF : F.transpose = -F) (hH : H.transpose = -H)
    (hℒ : DifferentiableAt ℝ (Function.uncurry ℒ) (faradayS F, faradayP F)) :
    let L_S := deriv (fun s ↦ ℒ s (faradayP F)) (faradayS F)
    let L_P := deriv (fun p ↦ ℒ (faradayS F) p) (faradayP F)
    HasDerivAt (fun t : ℝ ↦ ℒ (faradayS (F + t • H)) (faradayP (F + t • H)))
      ((1 / 2 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4, excitationTensor L_S L_P F μ ν * raiseIdx H μ ν)
      0 := by
  intro L_S L_P
  have hℒ0 : HasFDerivAt (Function.uncurry ℒ)
      (fderiv ℝ (Function.uncurry ℒ) (faradayS F, faradayP F))
      (faradayS (F + (0 : ℝ) • H), faradayP (F + (0 : ℝ) • H)) := by
    simpa only [zero_smul, add_zero] using hℒ.hasFDerivAt
  have hc := hℒ0.comp_hasDerivAt (0 : ℝ)
    ((hasDerivAt_faradayS F H).prodMk (hasDerivAt_faradayP hF hH))
  refine hc.congr_deriv ?_
  rw [fderiv_uncurry_two_4d hℒ]
  simp only [excitationTensor_apply, Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Fin.sum_univ_four]
  dsimp only [L_S, L_P]
  ring

/-- Four-dimensional mixed energy-momentum tensor
$\Theta^\mu_{\ \nu} = -E^{\mu\sigma} F_{\nu\sigma} + \delta^\mu_{\ \nu} \mathcal{L}$. -/
noncomputable def lagrangianStressTensor
    (L L_S L_P : ℝ) (F : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun μ ν ↦ -(∑ σ : Fin 4, raiseIdx (excitationTensor L_S L_P F) μ σ * F ν σ) +
    (if μ = ν then L else 0)

theorem lagrangianStressTensor_def : lagrangianStressTensor = fun L L_S L_P F μ ν ↦
    -(∑ σ : Fin 4, raiseIdx (excitationTensor L_S L_P F) μ σ * F ν σ) +
      (if μ = ν then L else 0) := (rfl)

@[simp] theorem lagrangianStressTensor_apply
    (L L_S L_P : ℝ) (F : Matrix (Fin 4) (Fin 4) ℝ) (μ ν : Fin 4) :
    lagrangianStressTensor L L_S L_P F μ ν =
      -(∑ σ : Fin 4, raiseIdx (excitationTensor L_S L_P F) μ σ * F ν σ) +
        (if μ = ν then L else 0) := (rfl)

/-- Standard decomposition $\Theta^\mu_{\ \nu} = \mathcal{L}_S F^{\mu\sigma} F_{\nu\sigma} +
\delta^\mu_{\ \nu}(\mathcal{L} - \mathcal{L}_P P)$ and symmetry of $\Theta_{\alpha\nu}$. -/
theorem lagrangianStressTensor_decomp_and_symm
    (L L_S L_P : ℝ) {F : Matrix (Fin 4) (Fin 4) ℝ} (hF : F.transpose = -F) :
    (∀ μ ν, lagrangianStressTensor L L_S L_P F μ ν =
        L_S * (∑ σ : Fin 4, raiseIdx F μ σ * F ν σ) +
          (if μ = ν then L - L_P * faradayP F else 0)) ∧
      (minkowskiEta * lagrangianStressTensor L L_S L_P F).IsSymm := by
  obtain ⟨h00, h11, h22, h33, h10, h20, h30, h21, h31, h32⟩ := skew4_entries hF
  refine ⟨fun μ ν ↦ ?_, Matrix.IsSymm.ext fun μ ν ↦ ?_⟩
  · fin_cases μ <;> fin_cases ν <;>
      simp [lagrangianStressTensor, excitationTensor, faradayP, Fin.sum_univ_four, raiseIdx_apply,
        hodgeDual4D, h00, h11, h22, h33, h10, h20, h30, h21, h31, h32] <;> ring
  · fin_cases μ <;> fin_cases ν <;>
      simp [minkowskiEta, Matrix.diagonal_mul, lagrangianStressTensor, excitationTensor,
        Fin.sum_univ_four, raiseIdx_apply, hodgeDual4D, h00, h11, h22, h33, h10, h20, h30, h21,
        h31, h32] <;> ring

/-- Bessel-Hagen conformal trace criterion $\Theta^\mu_{\ \mu} = 0 \iff
\mathcal{L}_S S + \mathcal{L}_P P = \mathcal{L}$. -/
theorem bessel_hagen_trace_eq_zero_iff
    (L L_S L_P : ℝ) {F : Matrix (Fin 4) (Fin 4) ℝ} (hF : F.transpose = -F) :
    Matrix.trace (lagrangianStressTensor L L_S L_P F) =
        4 * (L - L_S * faradayS F - L_P * faradayP F) ∧
      (Matrix.trace (lagrangianStressTensor L L_S L_P F) = 0 ↔
        L_S * faradayS F + L_P * faradayP F = L) := by
  obtain ⟨h00, h11, h22, h33, h10, h20, h30, h21, h31, h32⟩ := skew4_entries hF
  have htr : Matrix.trace (lagrangianStressTensor L L_S L_P F) =
      4 * (L - L_S * faradayS F - L_P * faradayP F) := by
    simp only [Matrix.trace, Matrix.diag, faradayS, faradayP, lagrangianStressTensor,
      excitationTensor, Fin.sum_univ_four, ↓reduceIte, raiseIdx_apply, hodgeDual4D,
      Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h00, h11, h22, h33, h10, h20,
      h30, h21, h31, h32]
    ring
  refine ⟨htr, ?_⟩
  rw [htr]; constructor <;> intro h <;> linarith

/-- Field-strength tensor $F_{\mu\nu} = \partial_\mu A_\nu - \partial_\nu A_\mu$ of a 1-form
potential $A_\mu$. -/
noncomputable def faradayFromPotential
    (A : EuclideanSpace ℝ (Fin 4) → Fin 4 → ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  fun μ ν ↦ fderiv ℝ (fun y ↦ A y ν) x (EuclideanSpace.single μ 1) -
    fderiv ℝ (fun y ↦ A y μ) x (EuclideanSpace.single ν 1)

theorem faradayFromPotential_def : faradayFromPotential = fun A x μ ν ↦
    fderiv ℝ (fun y ↦ A y ν) x (EuclideanSpace.single μ 1) -
      fderiv ℝ (fun y ↦ A y μ) x (EuclideanSpace.single ν 1) := (rfl)

@[simp] theorem faradayFromPotential_apply
    (A : EuclideanSpace ℝ (Fin 4) → Fin 4 → ℝ) (x : EuclideanSpace ℝ (Fin 4)) (μ ν : Fin 4) :
    faradayFromPotential A x μ ν =
      fderiv ℝ (fun y ↦ A y ν) x (EuclideanSpace.single μ 1) -
        fderiv ℝ (fun y ↦ A y μ) x (EuclideanSpace.single ν 1) := (rfl)

/-- Four-dimensional Bianchi identity $\partial_\mu \tilde{F}^{\mu\nu} = 0$ for any $C^2$ gauge
potential $A_\mu$. -/
theorem bianchi_identity_4D {A : EuclideanSpace ℝ (Fin 4) → Fin 4 → ℝ}
    (hA : ∀ α : Fin 4, ContDiff ℝ 2 (fun y ↦ A y α))
    (x : EuclideanSpace ℝ (Fin 4)) (ν : Fin 4) :
    ∑ μ : Fin 4,
      fderiv ℝ (fun y ↦ raiseIdx (hodgeDual4D (faradayFromPotential A y)) μ ν) x
        (EuclideanSpace.single μ 1) = 0 := by
  let dA (α β : Fin 4) (y : EuclideanSpace ℝ (Fin 4)) : ℝ :=
    fderiv ℝ (fun z ↦ A z α) y (EuclideanSpace.single β (1 : ℝ))
  let Snd (α μ β : Fin 4) : ℝ :=
    fderiv ℝ (fderiv ℝ (fun z ↦ A z α)) x
      (EuclideanSpace.single μ (1 : ℝ)) (EuclideanSpace.single β (1 : ℝ))
  have hdA : ∀ α β μ, DifferentiableAt ℝ (dA α β) x ∧
      fderiv ℝ (dA α β) x (EuclideanSpace.single μ 1) = Snd α μ β := by
    intro α β μ
    let ev := ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single β (1 : ℝ))
    have hdf : DifferentiableAt ℝ (fderiv ℝ (fun z ↦ A z α)) x :=
      ((hA α).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero |>.differentiableAt
    have hc := ev.hasFDerivAt.comp x hdf.hasFDerivAt
    exact ⟨hc.differentiableAt, DFunLike.congr_fun hc.fderiv (EuclideanSpace.single μ 1)⟩
  have hsymm : ∀ α μ β, Snd α μ β = Snd α β μ := fun α μ β ↦
    ((hA α).contDiffAt.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])).eq _ _
  have hdF : ∀ α β μ,
      fderiv ℝ (fun y ↦ faradayFromPotential A y α β) x (EuclideanSpace.single μ 1) =
        Snd β μ α - Snd α μ β := by
    intro α β μ
    change fderiv ℝ (dA β α - dA α β) x (EuclideanSpace.single μ 1) = _
    rw [fderiv_sub (hdA β α μ).1 (hdA α β μ).1, sub_apply, (hdA β α μ).2, (hdA α β μ).2]
  have hdF_neg : ∀ α β μ,
      fderiv ℝ (fun y ↦ -faradayFromPotential A y α β) x (EuclideanSpace.single μ 1) =
        -(Snd β μ α - Snd α μ β) := by
    intro α β μ
    change fderiv ℝ (-(fun y ↦ faradayFromPotential A y α β)) x (EuclideanSpace.single μ 1) = _
    rw [fderiv_neg, neg_apply, hdF]
  have hd_zero : ∀ μ : Fin 4,
      fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 4) ↦ (0 : ℝ)) x (EuclideanSpace.single μ 1) = 0 := by
    intro μ; simp
  have hent : ∀ y,
      raiseIdx (hodgeDual4D (faradayFromPotential A y)) 0 0 = 0 ∧
      raiseIdx (hodgeDual4D (faradayFromPotential A y)) 1 0 = -faradayFromPotential A y 2 3 ∧
      raiseIdx (hodgeDual4D (faradayFromPotential A y)) 2 0 = faradayFromPotential A y 1 3 ∧
      raiseIdx (hodgeDual4D (faradayFromPotential A y)) 3 0 = -faradayFromPotential A y 1 2 ∧
      raiseIdx (hodgeDual4D (faradayFromPotential A y)) 0 1 = faradayFromPotential A y 2 3 ∧
      raiseIdx (hodgeDual4D (faradayFromPotential A y)) 1 1 = 0 ∧
      raiseIdx (hodgeDual4D (faradayFromPotential A y)) 2 1 = -faradayFromPotential A y 0 3 ∧
      raiseIdx (hodgeDual4D (faradayFromPotential A y)) 3 1 = faradayFromPotential A y 0 2 ∧
      raiseIdx (hodgeDual4D (faradayFromPotential A y)) 0 2 = -faradayFromPotential A y 1 3 ∧
      raiseIdx (hodgeDual4D (faradayFromPotential A y)) 1 2 = faradayFromPotential A y 0 3 ∧
      raiseIdx (hodgeDual4D (faradayFromPotential A y)) 2 2 = 0 ∧
      raiseIdx (hodgeDual4D (faradayFromPotential A y)) 3 2 = -faradayFromPotential A y 0 1 ∧
      raiseIdx (hodgeDual4D (faradayFromPotential A y)) 0 3 = faradayFromPotential A y 1 2 ∧
      raiseIdx (hodgeDual4D (faradayFromPotential A y)) 1 3 = -faradayFromPotential A y 0 2 ∧
      raiseIdx (hodgeDual4D (faradayFromPotential A y)) 2 3 = faradayFromPotential A y 0 1 ∧
      raiseIdx (hodgeDual4D (faradayFromPotential A y)) 3 3 = 0 := by
    intro y
    refine ⟨by simp [raiseIdx_apply, hodgeDual4D],
      by simp [raiseIdx_apply, hodgeDual4D]; ring,
      by simp [raiseIdx_apply, hodgeDual4D]; ring,
      by simp [raiseIdx_apply, hodgeDual4D]; ring,
      by simp [raiseIdx_apply, hodgeDual4D]; ring,
      by simp [raiseIdx_apply, hodgeDual4D],
      by simp [raiseIdx_apply, hodgeDual4D]; ring,
      by simp [raiseIdx_apply, hodgeDual4D]; ring,
      by simp [raiseIdx_apply, hodgeDual4D]; ring,
      by simp [raiseIdx_apply, hodgeDual4D]; ring,
      by simp [raiseIdx_apply, hodgeDual4D],
      by simp [raiseIdx_apply, hodgeDual4D]; ring,
      by simp [raiseIdx_apply, hodgeDual4D]; ring,
      by simp [raiseIdx_apply, hodgeDual4D]; ring,
      by simp [raiseIdx_apply, hodgeDual4D]; ring,
      by simp [raiseIdx_apply, hodgeDual4D]⟩
  rw [Fin.sum_univ_four]
  fin_cases ν
  · simp only [Fin.zero_eta, (hent _).1, (hent _).2.1, (hent _).2.2.1, (hent _).2.2.2.1,
      hd_zero, hdF, hdF_neg]
    rw [hsymm 3 1 2, hsymm 2 1 3, hsymm 1 2 3]; ring
  · simp only [Fin.mk_one, (hent _).2.2.2.2.1, (hent _).2.2.2.2.2.1, (hent _).2.2.2.2.2.2.1,
      (hent _).2.2.2.2.2.2.2.1, hd_zero, hdF, hdF_neg]
    rw [hsymm 3 0 2, hsymm 2 0 3, hsymm 0 2 3]; ring
  · simp only [Fin.reduceFinMk, (hent _).2.2.2.2.2.2.2.2.1, (hent _).2.2.2.2.2.2.2.2.2.1,
      (hent _).2.2.2.2.2.2.2.2.2.2.1, (hent _).2.2.2.2.2.2.2.2.2.2.2.1, hd_zero, hdF, hdF_neg]
    rw [hsymm 3 0 1, hsymm 1 0 3, hsymm 0 1 3]; ring
  · simp only [Fin.reduceFinMk, (hent _).2.2.2.2.2.2.2.2.2.2.2.2.1,
      (hent _).2.2.2.2.2.2.2.2.2.2.2.2.2.1, (hent _).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (hent _).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hd_zero, hdF, hdF_neg]
    rw [hsymm 2 0 1, hsymm 1 0 2, hsymm 0 1 2]; ring

/-- Repaired Gaillard-Zumino duality PDE:
$\tilde{E}_{\mu\nu} E^{\mu\nu} = \tilde{F}_{\mu\nu} F^{\mu\nu}$ iff
$(\mathcal{L}_S^2 - \mathcal{L}_P^2) P - 2 \mathcal{L}_S \mathcal{L}_P S = P$. -/
theorem gaillard_zumino_duality_iff
    (L_S L_P : ℝ) {F : Matrix (Fin 4) (Fin 4) ℝ} (hF : F.transpose = -F) :
    let E := excitationTensor L_S L_P F
    ∑ μ : Fin 4, ∑ ν : Fin 4, hodgeDual4D E μ ν * raiseIdx E μ ν =
        ∑ μ : Fin 4, ∑ ν : Fin 4, hodgeDual4D F μ ν * raiseIdx F μ ν ↔
      (L_S ^ 2 - L_P ^ 2) * faradayP F - 2 * L_S * L_P * faradayS F = faradayP F := by
  intro E
  obtain ⟨h00, h11, h22, h33, h10, h20, h30, h21, h31, h32⟩ := skew4_entries hF
  have hlhs : ∑ μ : Fin 4, ∑ ν : Fin 4, hodgeDual4D E μ ν * raiseIdx E μ ν -
      ∑ μ : Fin 4, ∑ ν : Fin 4, hodgeDual4D F μ ν * raiseIdx F μ ν =
      -4 * ((L_S ^ 2 - L_P ^ 2) * faradayP F - 2 * L_S * L_P * faradayS F - faradayP F) := by
    simp only [E, excitationTensor, faradayS, faradayP, Fin.sum_univ_four, raiseIdx_apply,
      hodgeDual4D, Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h00, h11, h22,
      h33, h10, h20, h30, h21, h31, h32]
    ring
  constructor <;> intro h <;> linarith

/-- Repaired conformal Gaillard-Zumino factorized PDE:
$(\sqrt{S^2 + P^2}\,\mathcal{L}_S - \mathcal{L})(\sqrt{S^2 + P^2}\,\mathcal{L}_S + \mathcal{L})
= P^2$. -/
theorem conformal_gaillard_zumino_factorized_iff
    {L L_S L_P S P : ℝ} (hconf : L_S * S + L_P * P = L) :
    ((L_S ^ 2 - L_P ^ 2) * P - 2 * L_S * L_P * S = P →
        (Real.sqrt (S ^ 2 + P ^ 2) * L_S - L) * (Real.sqrt (S ^ 2 + P ^ 2) * L_S + L) = P ^ 2) ∧
      (P ≠ 0 →
        ((L_S ^ 2 - L_P ^ 2) * P - 2 * L_S * L_P * S = P ↔
          (Real.sqrt (S ^ 2 + P ^ 2) * L_S - L) * (Real.sqrt (S ^ 2 + P ^ 2) * L_S + L) =
            P ^ 2)) := by
  have hsq : Real.sqrt (S ^ 2 + P ^ 2) ^ 2 = S ^ 2 + P ^ 2 := Real.sq_sqrt (by positivity)
  have hid : (Real.sqrt (S ^ 2 + P ^ 2) * L_S - L) * (Real.sqrt (S ^ 2 + P ^ 2) * L_S + L) - P ^ 2 =
      P * ((L_S ^ 2 - L_P ^ 2) * P - 2 * L_S * L_P * S - P) := by
    rw [← hconf]; linear_combination L_S ^ 2 * hsq
  refine ⟨fun h ↦ by linear_combination hid + P * h,
    fun hP ↦ ⟨fun h ↦ by linear_combination hid + P * h, fun h ↦ ?_⟩⟩
  have hmul : P * ((L_S ^ 2 - L_P ^ 2) * P - 2 * L_S * L_P * S - P) = 0 := by linarith
  rcases mul_eq_zero.mp hmul with h0 | h0
  · exact absurd h0 hP
  · linarith

/-- Coordinate map $(S, P) \mapsto (x, y) = (\sqrt{S^2 + P^2}, S)$. -/
noncomputable def lagrangianCoordXY (S P : ℝ) : ℝ × ℝ := (Real.sqrt (S ^ 2 + P ^ 2), S)

theorem lagrangianCoordXY_def : lagrangianCoordXY = fun S P ↦ (Real.sqrt (S ^ 2 + P ^ 2), S) :=
  (rfl)

@[simp] theorem lagrangianCoordXY_apply (S P : ℝ) :
    lagrangianCoordXY S P = (Real.sqrt (S ^ 2 + P ^ 2), S) := (rfl)

/-- $2 \times 2$ Jacobian matrix of `lagrangianCoordXY` with respect to $(S, P)$. -/
noncomputable def lagrangianCoordJacobian (S P : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of
    ![![deriv (fun s ↦ (lagrangianCoordXY s P).1) S, deriv (fun p ↦ (lagrangianCoordXY S p).1) P],
      ![deriv (fun s ↦ (lagrangianCoordXY s P).2) S, deriv (fun p ↦ (lagrangianCoordXY S p).2) P]]

theorem lagrangianCoordJacobian_def : lagrangianCoordJacobian = fun S P ↦
    Matrix.of
      ![![deriv (fun s ↦ (lagrangianCoordXY s P).1) S,
            deriv (fun p ↦ (lagrangianCoordXY S p).1) P],
        ![deriv (fun s ↦ (lagrangianCoordXY s P).2) S,
            deriv (fun p ↦ (lagrangianCoordXY S p).2) P]] := (rfl)

private theorem hasDerivAt_sqrt_add_sq_left {a b : ℝ} (hpos : 0 < a ^ 2 + b ^ 2) :
    HasDerivAt (fun s ↦ Real.sqrt (s ^ 2 + b ^ 2)) (a / Real.sqrt (a ^ 2 + b ^ 2)) a := by
  have h : HasDerivAt (fun s ↦ s ^ 2 + b ^ 2) (2 * a) a := by
    simpa using (hasDerivAt_pow 2 a).add_const (b ^ 2)
  refine ((Real.hasDerivAt_sqrt (ne_of_gt hpos)).comp a h).congr_deriv ?_
  have hrt : Real.sqrt (a ^ 2 + b ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  field_simp

private theorem hasDerivAt_sqrt_add_sq_right {a b : ℝ} (hpos : 0 < a ^ 2 + b ^ 2) :
    HasDerivAt (fun p ↦ Real.sqrt (a ^ 2 + p ^ 2)) (b / Real.sqrt (a ^ 2 + b ^ 2)) b := by
  have h : HasDerivAt (fun p ↦ a ^ 2 + p ^ 2) (2 * b) b := by
    simpa using (hasDerivAt_pow 2 b).const_add (a ^ 2)
  refine ((Real.hasDerivAt_sqrt (ne_of_gt hpos)).comp b h).congr_deriv ?_
  have hrt : Real.sqrt (a ^ 2 + b ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  field_simp

/-- The Jacobian determinant of $(x, y) = (\sqrt{S^2 + P^2}, S)$ equals $-P / \sqrt{S^2 + P^2}$,
which is nonzero iff $P \neq 0$. -/
theorem det_lagrangianCoordJacobian {S P : ℝ} (hpos : 0 < S ^ 2 + P ^ 2) :
    Matrix.det (lagrangianCoordJacobian S P) = -P / Real.sqrt (S ^ 2 + P ^ 2) ∧
      (Matrix.det (lagrangianCoordJacobian S P) ≠ 0 ↔ P ≠ 0) := by
  have hrt_ne : Real.sqrt (S ^ 2 + P ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hdS := hasDerivAt_sqrt_add_sq_left hpos
  have hdP := hasDerivAt_sqrt_add_sq_right hpos
  have hdet : Matrix.det (lagrangianCoordJacobian S P) = -P / Real.sqrt (S ^ 2 + P ^ 2) := by
    simp only [lagrangianCoordJacobian, lagrangianCoordXY_apply, Matrix.det_fin_two_of, hdS.deriv,
      hdP.deriv, deriv_id'', deriv_const]
    ring
  refine ⟨hdet, ?_⟩
  rw [hdet, div_ne_zero_iff, neg_ne_zero]
  exact ⟨fun h ↦ h.1, fun hP ↦ ⟨hP, hrt_ne⟩⟩

/-- Degree-1 homogeneous linear ansatz $\mathcal{L}(S, P) = \alpha \sqrt{S^2 + P^2} + \beta S$. -/
noncomputable def lagrangianAnsatz (α β S P : ℝ) : ℝ := α * Real.sqrt (S ^ 2 + P ^ 2) + β * S

theorem lagrangianAnsatz_def :
    lagrangianAnsatz = fun α β S P ↦ α * Real.sqrt (S ^ 2 + P ^ 2) + β * S := (rfl)

@[simp] theorem lagrangianAnsatz_apply (α β S P : ℝ) :
    lagrangianAnsatz α β S P = α * Real.sqrt (S ^ 2 + P ^ 2) + β * S := (rfl)

/-- For $P \neq 0$, `lagrangianAnsatz` solves the repaired conformal Gaillard-Zumino PDE iff
$\beta^2 - \alpha^2 = 1$. -/
theorem lagrangianAnsatz_pde_iff {α β S P : ℝ} (hP : P ≠ 0) :
    (Real.sqrt (S ^ 2 + P ^ 2) * deriv (fun s ↦ lagrangianAnsatz α β s P) S -
        lagrangianAnsatz α β S P) *
      (Real.sqrt (S ^ 2 + P ^ 2) * deriv (fun s ↦ lagrangianAnsatz α β s P) S +
        lagrangianAnsatz α β S P) = P ^ 2 ↔ β ^ 2 - α ^ 2 = 1 := by
  have hpos : 0 < S ^ 2 + P ^ 2 := by positivity
  set R := Real.sqrt (S ^ 2 + P ^ 2)
  have hR_ne : R ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hR_sq : R ^ 2 = S ^ 2 + P ^ 2 := Real.sq_sqrt (le_of_lt hpos)
  have hd : HasDerivAt (fun s ↦ lagrangianAnsatz α β s P) (α * (S / R) + β) S :=
    (((hasDerivAt_sqrt_add_sq_left hpos).const_mul α).add
      ((hasDerivAt_id S).const_mul β)).congr_deriv (by ring)
  rw [hd.deriv, lagrangianAnsatz_apply]
  have hprod : (R * (α * (S / R) + β) - (α * R + β * S)) *
      (R * (α * (S / R) + β) + (α * R + β * S)) = (β ^ 2 - α ^ 2) * P ^ 2 := by
    have h1 : R * (α * (S / R) + β) = α * S + β * R := by field_simp [hR_ne]
    rw [h1]; linear_combination (β ^ 2 - α ^ 2) * hR_sq
  rw [hprod]
  have hP2 : P ^ 2 ≠ 0 := pow_ne_zero 2 hP
  constructor <;> intro h
  · exact mul_right_cancel₀ hP2 (by linarith)
  · rw [h, one_mul]

/-- Hyperbolic parametrization $\beta^2 - \alpha^2 = 1$ with $\beta > 0$ iff
$\alpha = \pm\sinh\gamma$ and $\beta = \cosh\gamma$ for some $\gamma \geq 0$. -/
theorem hyperbolic_param_iff (α β : ℝ) :
    β ^ 2 - α ^ 2 = 1 ∧ 0 < β ↔
      ∃ γ ≥ 0, (α = Real.sinh γ ∨ α = -Real.sinh γ) ∧ β = Real.cosh γ := by
  constructor
  · rintro ⟨hsq, hβ⟩
    refine ⟨|Real.arsinh α|, abs_nonneg _, ?_, ?_⟩
    · rcases le_or_gt 0 (Real.arsinh α) with ha | ha
      · left; rw [abs_of_nonneg ha, Real.sinh_arsinh]
      · right; rw [abs_of_neg ha, Real.sinh_neg, Real.sinh_arsinh, neg_neg]
    · rw [Real.cosh_abs, Real.cosh_arsinh]
      have hβ2 : β ^ 2 = 1 + α ^ 2 := by linarith
      rw [← hβ2, Real.sqrt_sq (le_of_lt hβ)]
  · rintro ⟨γ, _, hα | hα, rfl⟩
    · subst hα; exact ⟨Real.cosh_sq_sub_sinh_sq γ, Real.cosh_pos γ⟩
    · subst hα; exact ⟨by linear_combination Real.cosh_sq_sub_sinh_sq γ, Real.cosh_pos γ⟩

/-- For $\gamma > 0$, the negative branch $\alpha = -\sinh\gamma, \beta = \cosh\gamma$ is unbounded
from below even on $S \geq 0$, whereas the positive branch is nonnegative for all $S \geq 0$. -/
theorem negative_branch_unbounded_below {γ : ℝ} (hγ : 0 < γ) :
    (∀ B : ℝ, ∃ S P : ℝ, 0 ≤ S ∧ lagrangianAnsatz (-Real.sinh γ) (Real.cosh γ) S P < B) ∧
      ∀ S P : ℝ, 0 ≤ S → 0 ≤ lagrangianAnsatz (Real.sinh γ) (Real.cosh γ) S P := by
  have hsh : 0 < Real.sinh γ := Real.sinh_pos_iff.mpr hγ
  refine ⟨fun B ↦ ⟨0, (|B| + 1) / Real.sinh γ, le_rfl, ?_⟩, fun S P hS ↦ ?_⟩
  · have hp_pos : 0 < (|B| + 1) / Real.sinh γ := by positivity
    simp only [lagrangianAnsatz_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_add, mul_zero, add_zero, Real.sqrt_sq (le_of_lt hp_pos)]
    have hmul : -Real.sinh γ * ((|B| + 1) / Real.sinh γ) = -(|B| + 1) := by
      field_simp [ne_of_gt hsh]
    rw [hmul]
    linarith [neg_abs_le B, abs_nonneg B]
  · simp only [lagrangianAnsatz_apply]; positivity

/-- Four-dimensional ModMax Lagrangian density
$\mathcal{L}(S, P; \gamma) = (\cosh\gamma)\, S + (\sinh\gamma)\sqrt{S^2 + P^2}$. -/
noncomputable def modMaxLagrangian4D (γ S P : ℝ) : ℝ :=
  Real.cosh γ * S + Real.sinh γ * Real.sqrt (S ^ 2 + P ^ 2)

theorem modMaxLagrangian4D_def :
    modMaxLagrangian4D = fun γ S P ↦ Real.cosh γ * S + Real.sinh γ * Real.sqrt (S ^ 2 + P ^ 2) :=
  (rfl)

@[simp] theorem modMaxLagrangian4D_apply (γ S P : ℝ) :
    modMaxLagrangian4D γ S P = Real.cosh γ * S + Real.sinh γ * Real.sqrt (S ^ 2 + P ^ 2) := (rfl)

/-- For every skew-symmetric field-strength tensor $F$ with $S^2 + P^2 > 0$, `modMaxLagrangian4D`
satisfies both the Bessel-Hagen conformal criterion and the Gaillard-Zumino duality criterion. -/
theorem modMaxLagrangian4D_conformal_and_duality
    (γ : ℝ) {F : Matrix (Fin 4) (Fin 4) ℝ} (hF : F.transpose = -F)
    (hreg : 0 < faradayS F ^ 2 + faradayP F ^ 2) :
    let S := faradayS F
    let P := faradayP F
    let L := modMaxLagrangian4D γ S P
    let L_S := deriv (fun s ↦ modMaxLagrangian4D γ s P) S
    let L_P := deriv (fun p ↦ modMaxLagrangian4D γ S p) P
    let E := excitationTensor L_S L_P F
    L_S * S + L_P * P = L ∧
      Matrix.trace (lagrangianStressTensor L L_S L_P F) = 0 ∧
      ∑ μ : Fin 4, ∑ ν : Fin 4, hodgeDual4D E μ ν * raiseIdx E μ ν =
        ∑ μ : Fin 4, ∑ ν : Fin 4, hodgeDual4D F μ ν * raiseIdx F μ ν := by
  intro S P L L_S L_P E
  set R := Real.sqrt (S ^ 2 + P ^ 2)
  have hR_ne : R ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hreg)
  have hR_sq : R ^ 2 = S ^ 2 + P ^ 2 := Real.sq_sqrt (le_of_lt hreg)
  have hdS : HasDerivAt (fun s ↦ modMaxLagrangian4D γ s P)
      (Real.cosh γ + Real.sinh γ * (S / R)) S :=
    (((hasDerivAt_id S).const_mul (Real.cosh γ)).add
      ((hasDerivAt_sqrt_add_sq_left hreg).const_mul (Real.sinh γ))).congr_deriv (by ring)
  have hdP : HasDerivAt (fun p ↦ modMaxLagrangian4D γ S p) (Real.sinh γ * (P / R)) P :=
    (((hasDerivAt_sqrt_add_sq_right hreg).const_mul (Real.sinh γ)).const_add
      (Real.cosh γ * S)).congr_deriv (by ring)
  have hLS : L_S = Real.cosh γ + Real.sinh γ * (S / R) := hdS.deriv
  have hLP : L_P = Real.sinh γ * (P / R) := hdP.deriv
  have hconf : L_S * S + L_P * P = L := by
    rw [hLS, hLP]; dsimp [L, modMaxLagrangian4D]; field_simp [hR_ne]
    linear_combination -Real.sinh γ * hR_sq
  have hgz : (L_S ^ 2 - L_P ^ 2) * P - 2 * L_S * L_P * S = P := by
    rw [hLS, hLP]; field_simp [hR_ne]
    linear_combination
      P * R ^ 2 * Real.cosh_sq_sub_sinh_sq γ + P * Real.sinh γ ^ 2 * hR_sq
  exact ⟨hconf, (bessel_hagen_trace_eq_zero_iff L L_S L_P hF).2.mpr hconf,
    (gaillard_zumino_duality_iff L_S L_P hF).mpr hgz⟩

/-- Footnote 1 (`2209.06296v1.tex:168`): contravariant 4D ModMax energy-momentum tensor
$T^{\mu\nu} = (F^{\mu\sigma} F^\nu{}_\sigma + S \eta^{\mu\nu})
\left(\cosh\gamma + \sinh\gamma \frac{S}{\sqrt{S^2 + P^2}}\right)$. -/
theorem modMaxLagrangian4D_stressTensor
    (γ : ℝ) {F : Matrix (Fin 4) (Fin 4) ℝ} (hF : F.transpose = -F)
    (hreg : 0 < faradayS F ^ 2 + faradayP F ^ 2) (μ ν : Fin 4) :
    let S := faradayS F
    let P := faradayP F
    let L := modMaxLagrangian4D γ S P
    let L_S := deriv (fun s ↦ modMaxLagrangian4D γ s P) S
    let L_P := deriv (fun p ↦ modMaxLagrangian4D γ S p) P
    (lagrangianStressTensor L L_S L_P F * minkowskiEta) μ ν =
      ((∑ σ : Fin 4, raiseIdx F μ σ * (minkowskiEta * F) ν σ) + S * minkowskiEta μ ν) *
        (Real.cosh γ + Real.sinh γ * (S / Real.sqrt (S ^ 2 + P ^ 2))) := by
  intro S P L L_S L_P
  set R := Real.sqrt (S ^ 2 + P ^ 2)
  have hR_ne : R ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hreg)
  have hR_sq : R ^ 2 = S ^ 2 + P ^ 2 := Real.sq_sqrt (le_of_lt hreg)
  have hdS : HasDerivAt (fun s ↦ modMaxLagrangian4D γ s P)
      (Real.cosh γ + Real.sinh γ * (S / R)) S :=
    (((hasDerivAt_id S).const_mul (Real.cosh γ)).add
      ((hasDerivAt_sqrt_add_sq_left hreg).const_mul (Real.sinh γ))).congr_deriv (by ring)
  have hdP : HasDerivAt (fun p ↦ modMaxLagrangian4D γ S p) (Real.sinh γ * (P / R)) P :=
    (((hasDerivAt_sqrt_add_sq_right hreg).const_mul (Real.sinh γ)).const_add
      (Real.cosh γ * S)).congr_deriv (by ring)
  have hLS : L_S = Real.cosh γ + Real.sinh γ * (S / R) := hdS.deriv
  have hLP : L_P = Real.sinh γ * (P / R) := hdP.deriv
  have hconf : L_S * S + L_P * P = L := by
    rw [hLS, hLP]; dsimp [L, modMaxLagrangian4D]; field_simp [hR_ne]
    linear_combination -Real.sinh γ * hR_sq
  obtain ⟨hdecomp, _⟩ := lagrangianStressTensor_decomp_and_symm L L_S L_P hF
  have hmul : (lagrangianStressTensor L L_S L_P F * minkowskiEta) μ ν =
      lagrangianStressTensor L L_S L_P F μ ν * minkowskiEta ν ν := by
    rw [Matrix.mul_apply, Finset.sum_eq_single ν]
    · intro α _ hαν
      simp [minkowskiEta_def, hαν]
    · intro hν; exact absurd (Finset.mem_univ ν) hν
  have hrow : ∀ σ, (minkowskiEta * F) ν σ = minkowskiEta ν ν * F ν σ := fun σ ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single ν]
    · intro α _ hνα
      simp [minkowskiEta_def, hνα.symm]
    · intro hν; exact absurd (Finset.mem_univ ν) hν
  rw [hmul, hdecomp μ ν]
  simp only [hrow, Finset.mul_sum]
  rw [← hLS]
  by_cases hμν : μ = ν
  · subst hμν
    have hLsub : L - L_P * faradayP F = L_S * S := by linarith [hconf]
    simp only [↓reduceIte, hLsub, add_mul, Finset.sum_mul]
    congr 1
    · exact Finset.sum_congr rfl fun σ _ ↦ by ring
    · ring
  · simp only [hμν, ↓reduceIte, add_zero, show minkowskiEta μ ν = 0 by
      simp [minkowskiEta_def, hμν], mul_zero, Finset.sum_mul]
    exact Finset.sum_congr rfl fun σ _ ↦ by ring

end Papers.arxiv_2209_06296

end
