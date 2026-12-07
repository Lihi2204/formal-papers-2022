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


public import Papers.arxiv_2209_06296.HamiltonianSymmetries
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Matrix.Block
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Hamiltonian Involution, Matrix Exponential Factorization, and Exact Integration

This module formalizes the full nonlinear and constant-$(A, B)$ Hamiltonian vector fields,
Poisson-bracket involution of $(s, j, A, B, H)$, commuting $4 \times 4$ generator decomposition
$C = C_A + C_B$, trigonometric matrix-exponential propagator factorization, and exact closed-form
integration of Hamilton's equations for the $\sqrt{T\overline{T}}$-deformed two-dimensional
oscillator (`arXiv:2209.06296v2`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2209_06296.quadHamiltonian`,
  `hamiltonianVectorField_deformedHamiltonian_eq_quadHamiltonian`: constant-$(A, B)$ quadratic
  Hamiltonian, agreement with the nonlinear Hamiltonian vector field, and Poisson-bracket
  involution of `dualityCharge`, `rotCharge`, `freqA`, `freqB`, and `deformedHamiltonian`.
* `Papers.arxiv_2209_06296.phaseVec`, `symplecticJ2`, `hamMatrixCA`, `hamMatrixCB`,
  `hamMatrixC`, `hamPropDA`, `hamPropDB`, `hamPropD`: $4 \times 4$ generator matrices,
  commutativity, and trigonometric matrix-exponential propagators.
* `Papers.arxiv_2209_06296.hamiltonianSolP`, `hamiltonianSolQ`,
  `hasDerivAt_toCotangent_hamiltonianSol`: closed-form nonlinear trajectories, conservation of
  invariants, and integration of Hamilton's equations on the cotangent bundle.

## Source correspondence

* Section 3 (`2209.06296v2.tex:335-445`): Hamilton equations, involution of $(s, j, A, B, H)$,
  commuting $4 \times 4$ decomposition $C = C_A + C_B$, propagator factorization
  $D = D_A D_B = D_B D_A$, and closed-form coupled-oscillator solutions.
* Section 4 & Appendix B (`2209.06296v2.tex:453-465, 947-953`): equivalence with the
  constant-$(A, B)$ quadratic Hamiltonian
  system.

## Formalization notes

* In `2209.06296v2.tex:397`, $\dot{z}^a = D^{ab} z_0^b$ with $D = e^{Ct}$ has an extraneous
  time-derivative dot on the left-hand side; $z(t) = D(t) z_0$ satisfies $\dot{z}(t) = C z(t) =
  (C D(t)) z_0$ (`hasDerivAt_hamPropD_mulVec`; see `Papers/arxiv_2209_06296/README.md`).
-/

public section

namespace Papers.arxiv_2209_06296

open scoped RealInnerProductSpace Matrix

local notation "Vec2" => EuclideanSpace ℝ (Fin 2)
local notation "Cotangent2" => EuclideanSpace ℝ (Fin 2) × StrongDual ℝ (EuclideanSpace ℝ (Fin 2))

theorem phaseGrad_deformedHamiltonian (γ : ℝ) {q p : Vec2}
    (hpos : 0 < dualityCharge q p ^ 2 - rotCharge q p ^ 2) :
    HasFDerivAt (fun x : Vec2 × Vec2 ↦ deformedHamiltonian γ x.1 x.2)
      (phaseGradCLM (freqA γ q p • q - freqB γ q p • rot90 p)
        (freqA γ q p • p + freqB γ q p • rot90 q)) (q, p) := by
  have hΨ : HasFDerivAt (fun z : ℝ × ℝ ↦ homogHamiltonian γ z.1 z.2)
      (sjCLM (freqA γ q p) (freqB γ q p)) (dualityCharge q p, rotCharge q p) := by
    simp only [homogHamiltonian_def]
    exact (((hasFDerivAt_fst (𝕜 := ℝ)).mul_const (Real.cosh γ)).sub
      ((hasFDerivAt_sj_sqrt hpos).mul_const (Real.sinh γ))).congr_fderiv
      (ContinuousLinearMap.ext fun z ↦ by
        simp [freqA_apply, freqB_apply, div_eq_mul_inv]; ring)
  simpa only [deformedHamiltonian_eq_homogHamiltonian] using phaseGrad_of_sj hΨ

theorem hasFDerivAt_deformedHamiltonian_q (γ : ℝ) {q p : Vec2}
    (hpos : 0 < dualityCharge q p ^ 2 - rotCharge q p ^ 2) :
    HasFDerivAt (fun y ↦ deformedHamiltonian γ y p)
      (InnerProductSpace.toDual ℝ Vec2 (freqA γ q p • q - freqB γ q p • rot90 p)) q :=
  hasFDerivAt_slice_q_of_phaseGrad (phaseGrad_deformedHamiltonian γ hpos)

theorem hasFDerivAt_deformedHamiltonian_p (γ : ℝ) {q p : Vec2}
    (hpos : 0 < dualityCharge q p ^ 2 - rotCharge q p ^ 2) :
    HasFDerivAt (fun u ↦ deformedHamiltonian γ q u)
      (InnerProductSpace.toDual ℝ Vec2 (freqA γ q p • p + freqB γ q p • rot90 q)) p :=
  hasFDerivAt_slice_p_of_phaseGrad (phaseGrad_deformedHamiltonian γ hpos)

/-- Differentiability of `cotangentObs (deformedHamiltonian γ)` on $s^2 - j^2 > 0$. -/
theorem differentiableAt_cotangentObs_deformedHamiltonian (γ : ℝ) {q p : Vec2}
    (hpos : 0 < dualityCharge q p ^ 2 - rotCharge q p ^ 2) :
    DifferentiableAt ℝ (cotangentObs (deformedHamiltonian γ)) (toCotangent q p) :=
  (hasFDerivAt_cotangentObs_of_phaseGrad (phaseGrad_deformedHamiltonian γ hpos)).differentiableAt

/-- Full nonlinear Hamiltonian vector field of `deformedHamiltonian` on $s^2 - j^2 > 0$. -/
theorem hamiltonianVectorField_deformedHamiltonian (γ : ℝ) {q p : Vec2}
    (hpos : 0 < dualityCharge q p ^ 2 - rotCharge q p ^ 2) :
    TauCeti.strongDualCotangentSymplecticForm.hamiltonianVectorField
      (cotangentObs (deformedHamiltonian γ)) (toCotangent q p) =
      toCotangent (freqA γ q p • p + freqB γ q p • rot90 q)
        (-(freqA γ q p • q) + freqB γ q p • rot90 p) := by
  rw [hamiltonianVectorField_cotangentObs_of_phaseGrad (phaseGrad_deformedHamiltonian γ hpos)]
  congr 1
  abel

/-- Constant-$(A, B)$ quadratic Hamiltonian $H_{A, B}(q, p) = A s(q, p) + B j(q, p)$. -/
noncomputable def quadHamiltonian (A B : ℝ) (q p : Vec2) : ℝ :=
  A * dualityCharge q p + B * rotCharge q p

theorem quadHamiltonian_def :
    quadHamiltonian = fun A B q p ↦ A * dualityCharge q p + B * rotCharge q p := (rfl)

@[simp]
theorem quadHamiltonian_apply (A B : ℝ) (q p : Vec2) :
    quadHamiltonian A B q p = A * dualityCharge q p + B * rotCharge q p := (rfl)

/-- Hamiltonian vector field of the quadratic Hamiltonian `quadHamiltonian A B`. -/
theorem hamiltonianVectorField_quadHamiltonian (A B : ℝ) (q p : Vec2) :
    TauCeti.strongDualCotangentSymplecticForm.hamiltonianVectorField
      (cotangentObs (quadHamiltonian A B)) (toCotangent q p) =
      toCotangent (A • p + B • rot90 q) (-(A • q) + B • rot90 p) := by
  have hΨ : HasFDerivAt (fun z : ℝ × ℝ ↦ A * z.1 + B * z.2)
      (sjCLM A B) (dualityCharge q p, rotCharge q p) :=
    (((hasFDerivAt_fst (𝕜 := ℝ)).const_mul A).add
      ((hasFDerivAt_snd (𝕜 := ℝ)).const_mul B)).congr_fderiv
      (ContinuousLinearMap.ext fun z ↦ by simp)
  rw [quadHamiltonian_def, hamiltonianVectorField_cotangentObs_of_phaseGrad (phaseGrad_of_sj hΨ)]
  congr 1
  abel

/-- Agreement of the nonlinear Hamiltonian vector field with that of `quadHamiltonian` at frozen
$(A, B) = (\mathrm{freqA}, \mathrm{freqB})$. -/
theorem hamiltonianVectorField_deformedHamiltonian_eq_quadHamiltonian (γ : ℝ) {q p : Vec2}
    (hpos : 0 < dualityCharge q p ^ 2 - rotCharge q p ^ 2) :
    TauCeti.strongDualCotangentSymplecticForm.hamiltonianVectorField
      (cotangentObs (deformedHamiltonian γ)) (toCotangent q p) =
      TauCeti.strongDualCotangentSymplecticForm.hamiltonianVectorField
        (cotangentObs (quadHamiltonian (freqA γ q p) (freqB γ q p))) (toCotangent q p) := by
  rw [hamiltonianVectorField_deformedHamiltonian γ hpos, hamiltonianVectorField_quadHamiltonian]

/-- Involution $\{s, j\} = 0$ across all of phase space. -/
theorem poissonBracket_dualityCharge_rotCharge (q p : Vec2) :
    TauCeti.strongDualCotangentSymplecticForm.poissonBracket
      (cotangentObs dualityCharge) (cotangentObs rotCharge) (toCotangent q p) = 0 := by
  rw [poissonBracket_cotangentObs_of_phaseGrad
    (phaseGrad_dualityCharge q p) (phaseGrad_rotCharge q p)]
  simp

/-- Conservation / involution $\{s, H\} = 0$ on $s^2 - j^2 > 0$. -/
theorem poissonBracket_dualityCharge_deformedHamiltonian (γ : ℝ) {q p : Vec2}
    (hpos : 0 < dualityCharge q p ^ 2 - rotCharge q p ^ 2) :
    TauCeti.strongDualCotangentSymplecticForm.poissonBracket
      (cotangentObs dualityCharge) (cotangentObs (deformedHamiltonian γ))
      (toCotangent q p) = 0 := by
  rw [poissonBracket_cotangentObs_of_phaseGrad
    (phaseGrad_dualityCharge q p) (phaseGrad_deformedHamiltonian γ hpos)]
  simpa using inner_span_duality_rot_eq_zero q p 1 0 (freqA γ q p) (freqB γ q p)

/-- Conservation / involution $\{j, H\} = 0$ on $s^2 - j^2 > 0$. -/
theorem poissonBracket_rotCharge_deformedHamiltonian (γ : ℝ) {q p : Vec2}
    (hpos : 0 < dualityCharge q p ^ 2 - rotCharge q p ^ 2) :
    TauCeti.strongDualCotangentSymplecticForm.poissonBracket
      (cotangentObs rotCharge) (cotangentObs (deformedHamiltonian γ)) (toCotangent q p) = 0 := by
  rw [poissonBracket_cotangentObs_of_phaseGrad
    (phaseGrad_rotCharge q p) (phaseGrad_deformedHamiltonian γ hpos)]
  simpa using inner_span_duality_rot_eq_zero q p 0 1 (freqA γ q p) (freqB γ q p)

/-- Involution $\{A, B\} = 0$ on $s^2 - j^2 > 0$. -/
theorem poissonBracket_freqA_freqB (γ : ℝ) {q p : Vec2}
    (hpos : 0 < dualityCharge q p ^ 2 - rotCharge q p ^ 2) :
    TauCeti.strongDualCotangentSymplecticForm.poissonBracket
      (cotangentObs (freqA γ)) (cotangentObs (freqB γ)) (toCotangent q p) = 0 := by
  rw [poissonBracket_cotangentObs_of_phaseGrad (phaseGrad_freqA γ hpos) (phaseGrad_freqB γ hpos)]
  set cA := rotCharge q p * Real.sinh γ / Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2) ^ 3
  set cB := -(dualityCharge q p * Real.sinh γ /
    Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2) ^ 3)
  convert inner_span_duality_rot_eq_zero q p
    (cA * rotCharge q p) (-cA * dualityCharge q p) (cB * rotCharge q p) (-cB * dualityCharge q p)
    using 2 <;> simp [gradQFreqA_apply, gradPFreqA_apply, gradQFreqB_apply, gradPFreqB_apply,
      cA, cB, smul_add, smul_smul, sub_eq_add_neg]

/-- Conservation / involution $\{A, H\} = 0$ on $s^2 - j^2 > 0$. -/
theorem poissonBracket_freqA_deformedHamiltonian (γ : ℝ) {q p : Vec2}
    (hpos : 0 < dualityCharge q p ^ 2 - rotCharge q p ^ 2) :
    TauCeti.strongDualCotangentSymplecticForm.poissonBracket
      (cotangentObs (freqA γ)) (cotangentObs (deformedHamiltonian γ)) (toCotangent q p) = 0 := by
  rw [poissonBracket_cotangentObs_of_phaseGrad
    (phaseGrad_freqA γ hpos) (phaseGrad_deformedHamiltonian γ hpos)]
  set cA := rotCharge q p * Real.sinh γ / Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2) ^ 3
  convert inner_span_duality_rot_eq_zero q p
    (cA * rotCharge q p) (-cA * dualityCharge q p) (freqA γ q p) (freqB γ q p) using 2 <;>
    simp [gradQFreqA_apply, gradPFreqA_apply, cA, smul_add, smul_smul, sub_eq_add_neg]

/-- Conservation / involution $\{B, H\} = 0$ on $s^2 - j^2 > 0$. -/
theorem poissonBracket_freqB_deformedHamiltonian (γ : ℝ) {q p : Vec2}
    (hpos : 0 < dualityCharge q p ^ 2 - rotCharge q p ^ 2) :
    TauCeti.strongDualCotangentSymplecticForm.poissonBracket
      (cotangentObs (freqB γ)) (cotangentObs (deformedHamiltonian γ)) (toCotangent q p) = 0 := by
  rw [poissonBracket_cotangentObs_of_phaseGrad
    (phaseGrad_freqB γ hpos) (phaseGrad_deformedHamiltonian γ hpos)]
  set cB := -(dualityCharge q p * Real.sinh γ /
    Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2) ^ 3)
  convert inner_span_duality_rot_eq_zero q p
    (cB * rotCharge q p) (-cB * dualityCharge q p) (freqA γ q p) (freqB γ q p) using 2 <;>
    simp [gradQFreqB_apply, gradPFreqB_apply, cB, smul_add, smul_smul, sub_eq_add_neg]

/-- Any two differentiable functions of `(dualityCharge, rotCharge)` Poisson-commute. -/
theorem poissonBracket_of_sj_differentiable {F G : Vec2 → Vec2 → ℝ} {Ψ Φ : ℝ × ℝ → ℝ}
    {q p : Vec2}
    (hF : ∀ x : Vec2 × Vec2, F x.1 x.2 = Ψ (dualityCharge x.1 x.2, rotCharge x.1 x.2))
    (hG : ∀ x : Vec2 × Vec2, G x.1 x.2 = Φ (dualityCharge x.1 x.2, rotCharge x.1 x.2))
    (hΨ : DifferentiableAt ℝ Ψ (dualityCharge q p, rotCharge q p))
    (hΦ : DifferentiableAt ℝ Φ (dualityCharge q p, rotCharge q p)) :
    TauCeti.strongDualCotangentSymplecticForm.poissonBracket
      (cotangentObs F) (cotangentObs G) (toCotangent q p) = 0 := by
  have to_sjCLM (L : ℝ × ℝ →L[ℝ] ℝ) : L = sjCLM (L (1, 0)) (L (0, 1)) :=
    ContinuousLinearMap.ext fun z ↦ by
      have hz : z = z.1 • ((1 : ℝ), (0 : ℝ)) + z.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      calc
        L z = L (z.1 • (1, 0) + z.2 • (0, 1)) := congrArg L hz
        _ = z.1 * L (1, 0) + z.2 * L (0, 1) := by
          rw [L.map_add, L.map_smul, L.map_smul, smul_eq_mul, smul_eq_mul]
        _ = sjCLM (L (1, 0)) (L (0, 1)) z := by simp [sjCLM_apply]; ring
  let a := fderiv ℝ Ψ (dualityCharge q p, rotCharge q p) (1, 0)
  let b := fderiv ℝ Ψ (dualityCharge q p, rotCharge q p) (0, 1)
  let c := fderiv ℝ Φ (dualityCharge q p, rotCharge q p) (1, 0)
  let d := fderiv ℝ Φ (dualityCharge q p, rotCharge q p) (0, 1)
  have hΨ' : HasFDerivAt Ψ (sjCLM a b) (dualityCharge q p, rotCharge q p) :=
    hΨ.hasFDerivAt.congr_fderiv (to_sjCLM _)
  have hΦ' : HasFDerivAt Φ (sjCLM c d) (dualityCharge q p, rotCharge q p) :=
    hΦ.hasFDerivAt.congr_fderiv (to_sjCLM _)
  have hF' : HasFDerivAt (fun x : Vec2 × Vec2 ↦ F x.1 x.2)
      (phaseGradCLM (a • q - b • rot90 p) (a • p + b • rot90 q)) (q, p) := by
    simpa only [funext hF] using phaseGrad_of_sj hΨ'
  have hG' : HasFDerivAt (fun x : Vec2 × Vec2 ↦ G x.1 x.2)
      (phaseGradCLM (c • q - d • rot90 p) (c • p + d • rot90 q)) (q, p) := by
    simpa only [funext hG] using phaseGrad_of_sj hΦ'
  rw [poissonBracket_cotangentObs_of_phaseGrad hF' hG']
  exact inner_span_duality_rot_eq_zero q p a b c d

private theorem differentiableAt_sj_sqrt {s j : ℝ} (hpos : 0 < s ^ 2 - j ^ 2) :
    DifferentiableAt ℝ (fun z : ℝ × ℝ ↦ Real.sqrt (z.1 ^ 2 - z.2 ^ 2)) (s, j) :=
  (((differentiableAt_fst (𝕜 := ℝ)).pow 2).sub
    ((differentiableAt_snd (𝕜 := ℝ)).pow 2)).sqrt (ne_of_gt hpos)

private theorem differentiableAt_sj_scale (c₁ c₂ : ℝ) {s j : ℝ} (hpos : 0 < s ^ 2 - j ^ 2) :
    DifferentiableAt ℝ
      (fun z : ℝ × ℝ ↦ c₁ - c₂ * z.1 / Real.sqrt (z.1 ^ 2 - z.2 ^ 2)) (s, j) := by
  have heq : (fun z : ℝ × ℝ ↦ c₁ - c₂ * z.1 / Real.sqrt (z.1 ^ 2 - z.2 ^ 2)) =
      fun z : ℝ × ℝ ↦ c₁ - (c₂ * z.1) * (Real.sqrt (z.1 ^ 2 - z.2 ^ 2))⁻¹ :=
    funext fun z ↦ by rw [div_eq_mul_inv]
  rw [heq]
  have h1 : HasFDerivAt (fun z : ℝ × ℝ ↦ c₂ * z.1) (sjCLM c₂ 0) (s, j) :=
    ((hasFDerivAt_fst (𝕜 := ℝ)).const_mul c₂).congr_fderiv
      (ContinuousLinearMap.ext fun z ↦ by simp)
  have h2 : HasFDerivAt (fun z : ℝ × ℝ ↦ (Real.sqrt (z.1 ^ 2 - z.2 ^ 2))⁻¹) _ (s, j) :=
    (hasDerivAt_inv (ne_of_gt (Real.sqrt_pos.mpr hpos))).comp_hasFDerivAt (s, j)
      (hasFDerivAt_sj_sqrt hpos)
  exact ((hasFDerivAt_const (E := ℝ × ℝ) c₁ (s, j)).sub (h1.mul h2)).differentiableAt

private theorem differentiableAt_sj_lin (c₁ c₂ : ℝ) {s j : ℝ} (hpos : 0 < s ^ 2 - j ^ 2) :
    DifferentiableAt ℝ
      (fun z : ℝ × ℝ ↦ z.1 * c₁ - Real.sqrt (z.1 ^ 2 - z.2 ^ 2) * c₂) (s, j) :=
  ((differentiableAt_fst (𝕜 := ℝ)).mul_const c₁).sub
    ((differentiableAt_sj_sqrt hpos).mul_const c₂)

/-- Finite-order involution $\{s_k, j_l\} = 0$ (in particular $\{s_k, j_k\} = 0$) on
$s_0^2 - j_0^2 > 0$. -/
theorem poissonBracket_dualityOrder_rotOrder (k l : ℕ) (γ₁ γ₂ : ℝ) {q p : Vec2}
    (hpos : 0 < dualityCharge q p ^ 2 - rotCharge q p ^ 2) :
    TauCeti.strongDualCotangentSymplecticForm.poissonBracket
      (cotangentObs (dualityOrder k γ₁)) (cotangentObs (rotOrder l γ₂)) (toCotangent q p) = 0 :=
  poissonBracket_of_sj_differentiable
    (Ψ := fun z : ℝ × ℝ ↦ z.1 * (evenHyperbolicTrunc k γ₁ -
      oddHyperbolicTrunc k γ₁ * z.1 / Real.sqrt (z.1 ^ 2 - z.2 ^ 2)))
    (Φ := fun z : ℝ × ℝ ↦ z.2 * (evenHyperbolicTrunc l γ₂ -
      oddHyperbolicTrunc l γ₂ * z.1 / Real.sqrt (z.1 ^ 2 - z.2 ^ 2)))
    (fun x ↦ dualityOrder_apply k γ₁ x.1 x.2) (fun x ↦ rotOrder_apply l γ₂ x.1 x.2)
    ((differentiableAt_fst (𝕜 := ℝ)).mul
      (differentiableAt_sj_scale (evenHyperbolicTrunc k γ₁) (oddHyperbolicTrunc k γ₁) hpos))
    ((differentiableAt_snd (𝕜 := ℝ)).mul
      (differentiableAt_sj_scale (evenHyperbolicTrunc l γ₂) (oddHyperbolicTrunc l γ₂) hpos))

/-- Finite-order conservation / involution $\{s_k, H_m\} = 0$ on $s_0^2 - j_0^2 > 0$. -/
theorem poissonBracket_dualityOrder_hamiltonianOrder (k m : ℕ) (γ₁ γ₂ : ℝ) {q p : Vec2}
    (hpos : 0 < dualityCharge q p ^ 2 - rotCharge q p ^ 2) :
    TauCeti.strongDualCotangentSymplecticForm.poissonBracket
      (cotangentObs (dualityOrder k γ₁)) (cotangentObs (hamiltonianOrder m γ₂))
      (toCotangent q p) = 0 :=
  poissonBracket_of_sj_differentiable
    (Ψ := fun z : ℝ × ℝ ↦ z.1 * (evenHyperbolicTrunc k γ₁ -
      oddHyperbolicTrunc k γ₁ * z.1 / Real.sqrt (z.1 ^ 2 - z.2 ^ 2)))
    (Φ := fun z : ℝ × ℝ ↦ evenHyperbolicTrunc m γ₂ * z.1 -
      oddHyperbolicTrunc m γ₂ * Real.sqrt (z.1 ^ 2 - z.2 ^ 2))
    (fun x ↦ dualityOrder_apply k γ₁ x.1 x.2) (fun x ↦ hamiltonianOrder_apply m γ₂ x.1 x.2)
    ((differentiableAt_fst (𝕜 := ℝ)).mul
      (differentiableAt_sj_scale (evenHyperbolicTrunc k γ₁) (oddHyperbolicTrunc k γ₁) hpos))
    (((differentiableAt_fst (𝕜 := ℝ)).const_mul (evenHyperbolicTrunc m γ₂)).sub
      ((differentiableAt_sj_sqrt hpos).const_mul (oddHyperbolicTrunc m γ₂)))

/-- Finite-order conservation / involution $\{j_k, H_m\} = 0$ on $s_0^2 - j_0^2 > 0$. -/
theorem poissonBracket_rotOrder_hamiltonianOrder (k m : ℕ) (γ₁ γ₂ : ℝ) {q p : Vec2}
    (hpos : 0 < dualityCharge q p ^ 2 - rotCharge q p ^ 2) :
    TauCeti.strongDualCotangentSymplecticForm.poissonBracket
      (cotangentObs (rotOrder k γ₁)) (cotangentObs (hamiltonianOrder m γ₂))
      (toCotangent q p) = 0 :=
  poissonBracket_of_sj_differentiable
    (Ψ := fun z : ℝ × ℝ ↦ z.2 * (evenHyperbolicTrunc k γ₁ -
      oddHyperbolicTrunc k γ₁ * z.1 / Real.sqrt (z.1 ^ 2 - z.2 ^ 2)))
    (Φ := fun z : ℝ × ℝ ↦ evenHyperbolicTrunc m γ₂ * z.1 -
      oddHyperbolicTrunc m γ₂ * Real.sqrt (z.1 ^ 2 - z.2 ^ 2))
    (fun x ↦ rotOrder_apply k γ₁ x.1 x.2) (fun x ↦ hamiltonianOrder_apply m γ₂ x.1 x.2)
    ((differentiableAt_snd (𝕜 := ℝ)).mul
      (differentiableAt_sj_scale (evenHyperbolicTrunc k γ₁) (oddHyperbolicTrunc k γ₁) hpos))
    (((differentiableAt_fst (𝕜 := ℝ)).const_mul (evenHyperbolicTrunc m γ₂)).sub
      ((differentiableAt_sj_sqrt hpos).const_mul (oddHyperbolicTrunc m γ₂)))

/-- Conservation / involution $\{s_k, H\} = 0$ on $s_0^2 - j_0^2 > 0$. -/
theorem poissonBracket_dualityOrder_deformedHamiltonian (k : ℕ) (γ₁ γ₂ : ℝ) {q p : Vec2}
    (hpos : 0 < dualityCharge q p ^ 2 - rotCharge q p ^ 2) :
    TauCeti.strongDualCotangentSymplecticForm.poissonBracket
      (cotangentObs (dualityOrder k γ₁)) (cotangentObs (deformedHamiltonian γ₂))
      (toCotangent q p) = 0 :=
  poissonBracket_of_sj_differentiable
    (Ψ := fun z : ℝ × ℝ ↦ z.1 * (evenHyperbolicTrunc k γ₁ -
      oddHyperbolicTrunc k γ₁ * z.1 / Real.sqrt (z.1 ^ 2 - z.2 ^ 2)))
    (Φ := fun z : ℝ × ℝ ↦ z.1 * Real.cosh γ₂ - Real.sqrt (z.1 ^ 2 - z.2 ^ 2) * Real.sinh γ₂)
    (fun x ↦ dualityOrder_apply k γ₁ x.1 x.2) (fun x ↦ deformedHamiltonian_apply γ₂ x.1 x.2)
    ((differentiableAt_fst (𝕜 := ℝ)).mul
      (differentiableAt_sj_scale (evenHyperbolicTrunc k γ₁) (oddHyperbolicTrunc k γ₁) hpos))
    (differentiableAt_sj_lin (Real.cosh γ₂) (Real.sinh γ₂) hpos)

/-- Conservation / involution $\{j_k, H\} = 0$ on $s_0^2 - j_0^2 > 0$. -/
theorem poissonBracket_rotOrder_deformedHamiltonian (k : ℕ) (γ₁ γ₂ : ℝ) {q p : Vec2}
    (hpos : 0 < dualityCharge q p ^ 2 - rotCharge q p ^ 2) :
    TauCeti.strongDualCotangentSymplecticForm.poissonBracket
      (cotangentObs (rotOrder k γ₁)) (cotangentObs (deformedHamiltonian γ₂))
      (toCotangent q p) = 0 :=
  poissonBracket_of_sj_differentiable
    (Ψ := fun z : ℝ × ℝ ↦ z.2 * (evenHyperbolicTrunc k γ₁ -
      oddHyperbolicTrunc k γ₁ * z.1 / Real.sqrt (z.1 ^ 2 - z.2 ^ 2)))
    (Φ := fun z : ℝ × ℝ ↦ z.1 * Real.cosh γ₂ - Real.sqrt (z.1 ^ 2 - z.2 ^ 2) * Real.sinh γ₂)
    (fun x ↦ rotOrder_apply k γ₁ x.1 x.2) (fun x ↦ deformedHamiltonian_apply γ₂ x.1 x.2)
    ((differentiableAt_snd (𝕜 := ℝ)).mul
      (differentiableAt_sj_scale (evenHyperbolicTrunc k γ₁) (oddHyperbolicTrunc k γ₁) hpos))
    (differentiableAt_sj_lin (Real.cosh γ₂) (Real.sinh γ₂) hpos)

/-- All-orders involution $\{s_\gamma, j_\gamma\} = 0$ on $s_0^2 - j_0^2 > 0$. -/
theorem poissonBracket_deformedDualityCharge_deformedRotCharge (γ₁ γ₂ : ℝ) {q p : Vec2}
    (hpos : 0 < dualityCharge q p ^ 2 - rotCharge q p ^ 2) :
    TauCeti.strongDualCotangentSymplecticForm.poissonBracket
      (cotangentObs (deformedDualityCharge γ₁)) (cotangentObs (deformedRotCharge γ₂))
      (toCotangent q p) = 0 :=
  poissonBracket_of_sj_differentiable
    (Ψ := fun z : ℝ × ℝ ↦ z.1 * (Real.cosh γ₁ - Real.sinh γ₁ * z.1 / Real.sqrt (z.1 ^ 2 - z.2 ^ 2)))
    (Φ := fun z : ℝ × ℝ ↦ z.2 * (Real.cosh γ₂ - Real.sinh γ₂ * z.1 / Real.sqrt (z.1 ^ 2 - z.2 ^ 2)))
    (fun x ↦ by rw [deformedDualityCharge_apply, mul_comm (dualityCharge x.1 x.2) (Real.sinh γ₁)])
    (fun x ↦ by rw [deformedRotCharge_apply, mul_comm (dualityCharge x.1 x.2) (Real.sinh γ₂)])
    ((differentiableAt_fst (𝕜 := ℝ)).mul
      (differentiableAt_sj_scale (Real.cosh γ₁) (Real.sinh γ₁) hpos))
    ((differentiableAt_snd (𝕜 := ℝ)).mul
      (differentiableAt_sj_scale (Real.cosh γ₂) (Real.sinh γ₂) hpos))

/-- All-orders conservation / involution $\{s_\gamma, H\} = 0$ on $s_0^2 - j_0^2 > 0$. -/
theorem poissonBracket_deformedDualityCharge_deformedHamiltonian (γ₁ γ₂ : ℝ) {q p : Vec2}
    (hpos : 0 < dualityCharge q p ^ 2 - rotCharge q p ^ 2) :
    TauCeti.strongDualCotangentSymplecticForm.poissonBracket
      (cotangentObs (deformedDualityCharge γ₁)) (cotangentObs (deformedHamiltonian γ₂))
      (toCotangent q p) = 0 :=
  poissonBracket_of_sj_differentiable
    (Ψ := fun z : ℝ × ℝ ↦ z.1 * (Real.cosh γ₁ - Real.sinh γ₁ * z.1 / Real.sqrt (z.1 ^ 2 - z.2 ^ 2)))
    (Φ := fun z : ℝ × ℝ ↦ z.1 * Real.cosh γ₂ - Real.sqrt (z.1 ^ 2 - z.2 ^ 2) * Real.sinh γ₂)
    (fun x ↦ by rw [deformedDualityCharge_apply, mul_comm (dualityCharge x.1 x.2) (Real.sinh γ₁)])
    (fun x ↦ deformedHamiltonian_apply γ₂ x.1 x.2)
    ((differentiableAt_fst (𝕜 := ℝ)).mul
      (differentiableAt_sj_scale (Real.cosh γ₁) (Real.sinh γ₁) hpos))
    (differentiableAt_sj_lin (Real.cosh γ₂) (Real.sinh γ₂) hpos)

/-- All-orders conservation / involution $\{j_\gamma, H\} = 0$ on $s_0^2 - j_0^2 > 0$. -/
theorem poissonBracket_deformedRotCharge_deformedHamiltonian (γ₁ γ₂ : ℝ) {q p : Vec2}
    (hpos : 0 < dualityCharge q p ^ 2 - rotCharge q p ^ 2) :
    TauCeti.strongDualCotangentSymplecticForm.poissonBracket
      (cotangentObs (deformedRotCharge γ₁)) (cotangentObs (deformedHamiltonian γ₂))
      (toCotangent q p) = 0 :=
  poissonBracket_of_sj_differentiable
    (Ψ := fun z : ℝ × ℝ ↦ z.2 * (Real.cosh γ₁ - Real.sinh γ₁ * z.1 / Real.sqrt (z.1 ^ 2 - z.2 ^ 2)))
    (Φ := fun z : ℝ × ℝ ↦ z.1 * Real.cosh γ₂ - Real.sqrt (z.1 ^ 2 - z.2 ^ 2) * Real.sinh γ₂)
    (fun x ↦ by rw [deformedRotCharge_apply, mul_comm (dualityCharge x.1 x.2) (Real.sinh γ₁)])
    (fun x ↦ deformedHamiltonian_apply γ₂ x.1 x.2)
    ((differentiableAt_snd (𝕜 := ℝ)).mul
      (differentiableAt_sj_scale (Real.cosh γ₁) (Real.sinh γ₁) hpos))
    (differentiableAt_sj_lin (Real.cosh γ₂) (Real.sinh γ₂) hpos)

/-! ### Four-by-four matrix exponential factorization and general nonlinear solution -/

/-- Four-component column vector $(p, q)$ indexed by `Fin 2 ⊕ Fin 2`. -/
def phaseVec (p q : Vec2) : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim (fun i ↦ p i) (fun i ↦ q i)

theorem phaseVec_def : phaseVec = fun p q ↦ Sum.elim (fun i ↦ p i) (fun i ↦ q i) := (rfl)

@[simp]
theorem phaseVec_inl (p q : Vec2) (i : Fin 2) : phaseVec p q (Sum.inl i) = p i := (rfl)

@[simp]
theorem phaseVec_inr (p q : Vec2) (i : Fin 2) : phaseVec p q (Sum.inr i) = q i := (rfl)

/-- Two-by-two antisymmetric Levi-Civita matrix $\begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$. -/
def symplecticJ2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![-1, 0]]

theorem symplecticJ2_def : symplecticJ2 = Matrix.of ![![0, 1], ![-1, 0]] := (rfl)

theorem symplecticJ2_mul_self : symplecticJ2 * symplecticJ2 = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [symplecticJ2, Matrix.mul_apply, Fin.sum_univ_two]

theorem symplecticJ2_mulVec (u : Vec2) :
    symplecticJ2 *ᵥ (fun i ↦ u i) = fun i ↦ rot90 u i := by
  ext i; fin_cases i <;> simp [symplecticJ2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Off-diagonal $4 \times 4$ generator matrix $C_A$ of frequency $A$. -/
def hamMatrixCA (A : ℝ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  Matrix.fromBlocks 0 (-(A • 1)) (A • 1) 0

@[simp]
theorem hamMatrixCA_apply (A : ℝ) :
    hamMatrixCA A = Matrix.fromBlocks 0 (-(A • (1 : Matrix (Fin 2) (Fin 2) ℝ))) (A • 1) 0 := (rfl)

/-- Block-diagonal $4 \times 4$ generator matrix $C_B$ of frequency $B$. -/
def hamMatrixCB (B : ℝ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  Matrix.fromBlocks (B • symplecticJ2) 0 0 (B • symplecticJ2)

@[simp]
theorem hamMatrixCB_apply (B : ℝ) :
    hamMatrixCB B = Matrix.fromBlocks (B • symplecticJ2) 0 0 (B • symplecticJ2) := (rfl)

/-- Full $4 \times 4$ linear Hamiltonian generator matrix $C(A, B)$. -/
def hamMatrixC (A B : ℝ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  Matrix.fromBlocks (B • symplecticJ2) (-(A • 1)) (A • 1) (B • symplecticJ2)

@[simp]
theorem hamMatrixC_apply (A B : ℝ) :
    hamMatrixC A B = Matrix.fromBlocks (B • symplecticJ2) (-(A • 1)) (A • 1) (B • symplecticJ2) :=
  (rfl)

/-- Additive decomposition $C = C_A + C_B$. -/
theorem hamMatrixC_eq_add (A B : ℝ) : hamMatrixC A B = hamMatrixCA A + hamMatrixCB B := by
  simp [Matrix.fromBlocks_add]

/-- Matrix-vector action of `hamMatrixC A B` on `phaseVec p q`. -/
theorem hamMatrixC_mulVec_phaseVec (A B : ℝ) (p q : Vec2) :
    hamMatrixC A B *ᵥ phaseVec p q = phaseVec (-(A • q) + B • rot90 p) (A • p + B • rot90 q) := by
  have hjP := congr_fun (symplecticJ2_mulVec p)
  have hjQ := congr_fun (symplecticJ2_mulVec q)
  rw [hamMatrixC_apply, phaseVec_def, Matrix.fromBlocks_mulVec]
  ext x
  cases x with
  | inl i => simp [Matrix.smul_mulVec, Matrix.neg_mulVec, hjP i, add_comm]
  | inr i => simp [Matrix.smul_mulVec, hjQ i, add_comm]

/-- Commutativity of the generator matrices `hamMatrixCA A` and `hamMatrixCB B`. -/
theorem commute_hamMatrixCA_hamMatrixCB (A B : ℝ) : Commute (hamMatrixCA A) (hamMatrixCB B) := by
  rw [commute_iff_eq]; simp [Matrix.fromBlocks_multiply, smul_comm A B]

/-- Full $4 \times 4$ propagator $D(A, B, t) = \exp(t C(A, B))$. -/
noncomputable def hamPropD (A B t : ℝ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  NormedSpace.exp (t • hamMatrixC A B)

theorem hamPropD_def : hamPropD = fun A B t ↦ NormedSpace.exp (t • hamMatrixC A B) := (rfl)

@[simp]
theorem hamPropD_apply (A B t : ℝ) : hamPropD A B t = NormedSpace.exp (t • hamMatrixC A B) := (rfl)

/-- Partial propagator $D_A(A, t) = \exp(t C_A(A))$. -/
noncomputable def hamPropDA (A t : ℝ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  NormedSpace.exp (t • hamMatrixCA A)

@[simp]
theorem hamPropDA_apply (A t : ℝ) : hamPropDA A t = NormedSpace.exp (t • hamMatrixCA A) := (rfl)

/-- Partial propagator $D_B(B, t) = \exp(t C_B(B))$. -/
noncomputable def hamPropDB (B t : ℝ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  NormedSpace.exp (t • hamMatrixCB B)

@[simp]
theorem hamPropDB_apply (B t : ℝ) : hamPropDB B t = NormedSpace.exp (t • hamMatrixCB B) := (rfl)

/-- Factorization $D(A, B, t) = D_A(A, t) D_B(B, t)$. -/
theorem hamPropD_eq_mul (A B t : ℝ) : hamPropD A B t = hamPropDA A t * hamPropDB B t := by
  have hc := ((commute_hamMatrixCA_hamMatrixCB A B).smul_left t).smul_right t
  rw [hamPropD_apply, hamPropDA_apply, hamPropDB_apply, hamMatrixC_eq_add, smul_add]
  exact Matrix.exp_add_of_commute _ _ hc

/-- Commuted factorization $D(A, B, t) = D_B(B, t) D_A(A, t)$. -/
theorem hamPropD_eq_mul_comm (A B t : ℝ) : hamPropD A B t = hamPropDB B t * hamPropDA A t := by
  have hc := ((commute_hamMatrixCA_hamMatrixCB A B).symm.smul_left t).smul_right t
  rw [hamPropD_apply, hamPropDA_apply, hamPropDB_apply, hamMatrixC_eq_add, add_comm, smul_add]
  exact Matrix.exp_add_of_commute _ _ hc

private theorem exp_smul_of_mul_self_eq_neg_one {n : Type*} [Fintype n] [DecidableEq n]
    {J : Matrix n n ℝ} (hJ : J * J = -1) (s : ℝ) :
    NormedSpace.exp (s • J) = Real.cos s • 1 + Real.sin s • J := by
  open scoped Matrix.Norms.Operator in
  let G : ℝ → Matrix n n ℝ := fun u ↦ Real.cos u • 1 + Real.sin u • J
  let F : ℝ → Matrix n n ℝ := fun u ↦ NormedSpace.exp (u • (-J)) * G u
  have hderiv : ∀ u, HasDerivAt F 0 u := fun u ↦ by
    have h1 := hasDerivAt_exp_smul_const (-J) u
    have h2 : HasDerivAt G ((-Real.sin u) • 1 + Real.cos u • J) u :=
      ((Real.hasDerivAt_cos u).smul_const (1 : Matrix n n ℝ)).add
        ((Real.hasDerivAt_sin u).smul_const J)
    refine (h1.mul h2).congr_deriv ?_
    dsimp only [G]
    rw [Matrix.mul_assoc, ← Matrix.mul_add]
    have hzero : (-J) * (Real.cos u • (1 : Matrix n n ℝ) + Real.sin u • J) +
        ((-Real.sin u) • 1 + Real.cos u • J) = 0 := by
      rw [Matrix.mul_add, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_smul, Matrix.mul_one,
        Matrix.mul_smul, hJ, smul_neg, neg_neg, neg_smul]
      abel
    rw [hzero, Matrix.mul_zero]
  have hconst : F s = F 0 := is_const_of_deriv_eq_zero
    (fun u ↦ (hderiv u).differentiableAt) (fun u ↦ (hderiv u).deriv) s 0
  have hFs : NormedSpace.exp (-(s • J)) * G s = 1 := by simpa [F, G, smul_neg] using hconst
  calc
    NormedSpace.exp (s • J) = NormedSpace.exp (s • J) * (NormedSpace.exp (-(s • J)) * G s) := by
      rw [hFs, Matrix.mul_one]
    _ = Real.cos s • 1 + Real.sin s • J := Matrix.exp_mul_exp_neg_mul _ _

/-- Closed-form action of $D_A(A, t)$ on initial phase-space data $(p_0, q_0)$. -/
theorem hamPropDA_mulVec_phaseVec (A t : ℝ) (p₀ q₀ : Vec2) :
    hamPropDA A t *ᵥ phaseVec p₀ q₀ =
      phaseVec (Real.cos (A * t) • p₀ - Real.sin (A * t) • q₀)
        (Real.cos (A * t) • q₀ + Real.sin (A * t) • p₀) := by
  have hJ : hamMatrixCA 1 * hamMatrixCA 1 = -1 := by
    simp [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, Matrix.fromBlocks_neg]
  have hsmul : t • hamMatrixCA A = (A * t) • hamMatrixCA 1 := by
    simp [Matrix.fromBlocks_smul, smul_smul, mul_comm t A]
  have hact : hamMatrixCA 1 *ᵥ phaseVec p₀ q₀ = phaseVec (-q₀) p₀ := by
    simpa [hamMatrixC_apply, hamMatrixCA_apply] using hamMatrixC_mulVec_phaseVec 1 0 p₀ q₀
  rw [hamPropDA_apply, hsmul, exp_smul_of_mul_self_eq_neg_one hJ (A * t), Matrix.add_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hact]
  ext x; cases x <;> simp [sub_eq_add_neg]

/-- Closed-form action of $D_B(B, t)$ on initial phase-space data $(p_0, q_0)$. -/
theorem hamPropDB_mulVec_phaseVec (B t : ℝ) (p₀ q₀ : Vec2) :
    hamPropDB B t *ᵥ phaseVec p₀ q₀ =
      phaseVec (Real.cos (B * t) • p₀ + Real.sin (B * t) • rot90 p₀)
        (Real.cos (B * t) • q₀ + Real.sin (B * t) • rot90 q₀) := by
  have hJ : hamMatrixCB 1 * hamMatrixCB 1 = -1 := by
    simp [Matrix.fromBlocks_multiply, symplecticJ2_mul_self, ← Matrix.fromBlocks_one,
      Matrix.fromBlocks_neg]
  have hsmul : t • hamMatrixCB B = (B * t) • hamMatrixCB 1 := by
    simp [Matrix.fromBlocks_smul, smul_smul, mul_comm t B]
  have hact : hamMatrixCB 1 *ᵥ phaseVec p₀ q₀ = phaseVec (rot90 p₀) (rot90 q₀) := by
    simpa [hamMatrixC_apply, hamMatrixCB_apply] using hamMatrixC_mulVec_phaseVec 0 1 p₀ q₀
  rw [hamPropDB_apply, hsmul, exp_smul_of_mul_self_eq_neg_one hJ (B * t), Matrix.add_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hact]
  ext x; cases x <;> simp

theorem hamPropD_zero (A B : ℝ) : hamPropD A B 0 = 1 := by simp

/-- Linear propagator ODE for $z(t) = D(A, B, t) z_0$: $\dot{z}(t) = C(A, B) z(t) =
(C(A, B) D(A, B, t)) z_0$ with $z(0) = z_0$. -/
theorem hasDerivAt_hamPropD_mulVec (A B : ℝ) (z₀ : Fin 2 ⊕ Fin 2 → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ hamPropD A B s *ᵥ z₀)
      (hamMatrixC A B *ᵥ (hamPropD A B t *ᵥ z₀)) t := by
  open scoped Matrix.Norms.Operator in
  let L : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ →ₗ[ℝ] (Fin 2 ⊕ Fin 2 → ℝ) :=
    { toFun M := M *ᵥ z₀
      map_add' M N := Matrix.add_mulVec M N z₀
      map_smul' c M := Matrix.smul_mulVec c M z₀ }
  have hM : HasDerivAt (hamPropD A B) (hamMatrixC A B * hamPropD A B t) t := by
    rw [hamPropD_def]; exact hasDerivAt_exp_smul_const' (hamMatrixC A B) t
  rw [Matrix.mulVec_mulVec]
  exact L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hM

/-- Closed-form momentum trajectory $p(t)$ of the $\sqrt{T\overline{T}}$-deformed oscillator. -/
noncomputable def hamiltonianSolP (γ : ℝ) (q₀ p₀ : Vec2) (t : ℝ) : Vec2 :=
  Real.cos (freqA γ q₀ p₀ * t) •
      (Real.cos (freqB γ q₀ p₀ * t) • p₀ + Real.sin (freqB γ q₀ p₀ * t) • rot90 p₀) -
    Real.sin (freqA γ q₀ p₀ * t) •
      (Real.cos (freqB γ q₀ p₀ * t) • q₀ + Real.sin (freqB γ q₀ p₀ * t) • rot90 q₀)

theorem hamiltonianSolP_def :
    hamiltonianSolP = fun γ q₀ p₀ t ↦
      Real.cos (freqA γ q₀ p₀ * t) •
          (Real.cos (freqB γ q₀ p₀ * t) • p₀ + Real.sin (freqB γ q₀ p₀ * t) • rot90 p₀) -
        Real.sin (freqA γ q₀ p₀ * t) •
          (Real.cos (freqB γ q₀ p₀ * t) • q₀ + Real.sin (freqB γ q₀ p₀ * t) • rot90 q₀) := (rfl)

@[simp]
theorem hamiltonianSolP_apply (γ : ℝ) (q₀ p₀ : Vec2) (t : ℝ) :
    hamiltonianSolP γ q₀ p₀ t =
      Real.cos (freqA γ q₀ p₀ * t) •
          (Real.cos (freqB γ q₀ p₀ * t) • p₀ + Real.sin (freqB γ q₀ p₀ * t) • rot90 p₀) -
        Real.sin (freqA γ q₀ p₀ * t) •
          (Real.cos (freqB γ q₀ p₀ * t) • q₀ + Real.sin (freqB γ q₀ p₀ * t) • rot90 q₀) := (rfl)

theorem hamiltonianSolP_zero (γ : ℝ) (q₀ p₀ : Vec2) : hamiltonianSolP γ q₀ p₀ 0 = p₀ := by simp

/-- Closed-form position trajectory $q(t)$ of the $\sqrt{T\overline{T}}$-deformed oscillator. -/
noncomputable def hamiltonianSolQ (γ : ℝ) (q₀ p₀ : Vec2) (t : ℝ) : Vec2 :=
  Real.sin (freqA γ q₀ p₀ * t) •
      (Real.cos (freqB γ q₀ p₀ * t) • p₀ + Real.sin (freqB γ q₀ p₀ * t) • rot90 p₀) +
    Real.cos (freqA γ q₀ p₀ * t) •
      (Real.cos (freqB γ q₀ p₀ * t) • q₀ + Real.sin (freqB γ q₀ p₀ * t) • rot90 q₀)

theorem hamiltonianSolQ_def :
    hamiltonianSolQ = fun γ q₀ p₀ t ↦
      Real.sin (freqA γ q₀ p₀ * t) •
          (Real.cos (freqB γ q₀ p₀ * t) • p₀ + Real.sin (freqB γ q₀ p₀ * t) • rot90 p₀) +
        Real.cos (freqA γ q₀ p₀ * t) •
          (Real.cos (freqB γ q₀ p₀ * t) • q₀ + Real.sin (freqB γ q₀ p₀ * t) • rot90 q₀) := (rfl)

@[simp]
theorem hamiltonianSolQ_apply (γ : ℝ) (q₀ p₀ : Vec2) (t : ℝ) :
    hamiltonianSolQ γ q₀ p₀ t =
      Real.sin (freqA γ q₀ p₀ * t) •
          (Real.cos (freqB γ q₀ p₀ * t) • p₀ + Real.sin (freqB γ q₀ p₀ * t) • rot90 p₀) +
        Real.cos (freqA γ q₀ p₀ * t) •
          (Real.cos (freqB γ q₀ p₀ * t) • q₀ + Real.sin (freqB γ q₀ p₀ * t) • rot90 q₀) := (rfl)

theorem hamiltonianSolQ_zero (γ : ℝ) (q₀ p₀ : Vec2) : hamiltonianSolQ γ q₀ p₀ 0 = q₀ := by simp

/-- Equivalence between `(hamiltonianSolP, hamiltonianSolQ)` and `hamPropD`. -/
theorem phaseVec_hamiltonianSol_eq_hamPropD (γ : ℝ) (q₀ p₀ : Vec2) (t : ℝ) :
    phaseVec (hamiltonianSolP γ q₀ p₀ t) (hamiltonianSolQ γ q₀ p₀ t) =
      hamPropD (freqA γ q₀ p₀) (freqB γ q₀ p₀) t *ᵥ phaseVec p₀ q₀ := by
  rw [hamPropD_eq_mul, ← Matrix.mulVec_mulVec, hamPropDB_mulVec_phaseVec,
    hamPropDA_mulVec_phaseVec, hamiltonianSolP_apply, hamiltonianSolQ_apply]
  congr 1
  abel

/-- Conservation of `dualityCharge` along `(hamiltonianSolQ, hamiltonianSolP)` for all $t$. -/
theorem dualityCharge_hamiltonianSol (γ : ℝ) (q₀ p₀ : Vec2) (t : ℝ) :
    dualityCharge (hamiltonianSolQ γ q₀ p₀ t) (hamiltonianSolP γ q₀ p₀ t) =
      dualityCharge q₀ p₀ := by
  have hrot : ∀ (θ : ℝ) (u : Vec2),
      ‖Real.cos θ • u + Real.sin θ • rot90 u‖ ^ 2 = ‖u‖ ^ 2 := fun θ u ↦ by
    rw [norm_add_sq_real, norm_smul, norm_smul, norm_rot90, inner_smul_left, inner_smul_right,
      inner_rot90_self]
    simp only [Real.norm_eq_abs, mul_pow, sq_abs, RCLike.conj_to_real, mul_zero]
    linear_combination ‖u‖ ^ 2 * Real.cos_sq_add_sin_sq θ
  set φ := freqA γ q₀ p₀ * t; set θ := freqB γ q₀ p₀ * t
  set pB := Real.cos θ • p₀ + Real.sin θ • rot90 p₀
  set qB := Real.cos θ • q₀ + Real.sin θ • rot90 q₀
  rw [dualityCharge_apply, dualityCharge_apply, hamiltonianSolQ_apply, hamiltonianSolP_apply]
  change (1 / 2 : ℝ) * (‖Real.cos φ • pB - Real.sin φ • qB‖ ^ 2 +
      ‖Real.sin φ • pB + Real.cos φ • qB‖ ^ 2) = (1 / 2 : ℝ) * (‖p₀‖ ^ 2 + ‖q₀‖ ^ 2)
  rw [norm_sub_sq_real, norm_add_sq_real, norm_smul, norm_smul, norm_smul, norm_smul,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
  simp only [Real.norm_eq_abs, mul_pow, sq_abs, RCLike.conj_to_real]
  rw [real_inner_comm qB pB, ← hrot θ p₀, ← hrot θ q₀]
  linear_combination (1 / 2 : ℝ) * (‖pB‖ ^ 2 + ‖qB‖ ^ 2) * Real.cos_sq_add_sin_sq φ

/-- Conservation of `rotCharge` along `(hamiltonianSolQ, hamiltonianSolP)` for all $t$. -/
theorem rotCharge_hamiltonianSol (γ : ℝ) (q₀ p₀ : Vec2) (t : ℝ) :
    rotCharge (hamiltonianSolQ γ q₀ p₀ t) (hamiltonianSolP γ q₀ p₀ t) = rotCharge q₀ p₀ := by
  set φ := freqA γ q₀ p₀ * t; set θ := freqB γ q₀ p₀ * t
  rw [rotCharge_apply, rotCharge_apply, inner_rot90_eq_two, inner_rot90_eq_two,
    hamiltonianSolQ_apply, hamiltonianSolP_apply]
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, rot90_apply_zero,
    rot90_apply_one]
  change (Real.cos φ * (Real.cos θ * p₀ 0 + Real.sin θ * p₀ 1) -
        Real.sin φ * (Real.cos θ * q₀ 0 + Real.sin θ * q₀ 1)) *
      (Real.sin φ * (Real.cos θ * p₀ 1 + Real.sin θ * -p₀ 0) +
        Real.cos φ * (Real.cos θ * q₀ 1 + Real.sin θ * -q₀ 0)) -
      (Real.cos φ * (Real.cos θ * p₀ 1 + Real.sin θ * -p₀ 0) -
        Real.sin φ * (Real.cos θ * q₀ 1 + Real.sin θ * -q₀ 0)) *
      (Real.sin φ * (Real.cos θ * p₀ 0 + Real.sin θ * p₀ 1) +
        Real.cos φ * (Real.cos θ * q₀ 0 + Real.sin θ * q₀ 1)) =
    p₀ 0 * q₀ 1 - p₀ 1 * q₀ 0
  linear_combination (p₀ 0 * q₀ 1 - p₀ 1 * q₀ 0) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) *
      Real.cos_sq_add_sin_sq φ +
    (p₀ 0 * q₀ 1 - p₀ 1 * q₀ 0) * Real.cos_sq_add_sin_sq θ

/-- Conservation of `freqA` along `(hamiltonianSolQ, hamiltonianSolP)` for all $t$. -/
theorem freqA_hamiltonianSol (γ : ℝ) (q₀ p₀ : Vec2) (t : ℝ) :
    freqA γ (hamiltonianSolQ γ q₀ p₀ t) (hamiltonianSolP γ q₀ p₀ t) = freqA γ q₀ p₀ := by
  rw [freqA_apply, freqA_apply, dualityCharge_hamiltonianSol, rotCharge_hamiltonianSol]

/-- Conservation of `freqB` along `(hamiltonianSolQ, hamiltonianSolP)` for all $t$. -/
theorem freqB_hamiltonianSol (γ : ℝ) (q₀ p₀ : Vec2) (t : ℝ) :
    freqB γ (hamiltonianSolQ γ q₀ p₀ t) (hamiltonianSolP γ q₀ p₀ t) = freqB γ q₀ p₀ := by
  rw [freqB_apply, freqB_apply, dualityCharge_hamiltonianSol, rotCharge_hamiltonianSol]

/-- Conservation of `deformedHamiltonian` along `(hamiltonianSolQ, hamiltonianSolP)` for all $t$. -/
theorem deformedHamiltonian_hamiltonianSol (γ : ℝ) (q₀ p₀ : Vec2) (t : ℝ) :
    deformedHamiltonian γ (hamiltonianSolQ γ q₀ p₀ t) (hamiltonianSolP γ q₀ p₀ t) =
      deformedHamiltonian γ q₀ p₀ := by
  rw [deformedHamiltonian_apply, deformedHamiltonian_apply, dualityCharge_hamiltonianSol,
    rotCharge_hamiltonianSol]

/-- Conservation of `deformedDualityCharge` along `(hamiltonianSolQ, hamiltonianSolP)`. -/
theorem deformedDualityCharge_hamiltonianSol (γ₀ γ : ℝ) (q₀ p₀ : Vec2) (t : ℝ) :
    deformedDualityCharge γ₀ (hamiltonianSolQ γ q₀ p₀ t) (hamiltonianSolP γ q₀ p₀ t) =
      deformedDualityCharge γ₀ q₀ p₀ := by
  rw [deformedDualityCharge_apply, deformedDualityCharge_apply, dualityCharge_hamiltonianSol,
    rotCharge_hamiltonianSol]

/-- Conservation of `deformedRotCharge` along `(hamiltonianSolQ, hamiltonianSolP)`. -/
theorem deformedRotCharge_hamiltonianSol (γ₀ γ : ℝ) (q₀ p₀ : Vec2) (t : ℝ) :
    deformedRotCharge γ₀ (hamiltonianSolQ γ q₀ p₀ t) (hamiltonianSolP γ q₀ p₀ t) =
      deformedRotCharge γ₀ q₀ p₀ := by
  rw [deformedRotCharge_apply, deformedRotCharge_apply, dualityCharge_hamiltonianSol,
    rotCharge_hamiltonianSol]

/-- Conservation of finite-order `dualityOrder k` along `(hamiltonianSolQ, hamiltonianSolP)`. -/
theorem dualityOrder_hamiltonianSol (k : ℕ) (γ₀ γ : ℝ) (q₀ p₀ : Vec2) (t : ℝ) :
    dualityOrder k γ₀ (hamiltonianSolQ γ q₀ p₀ t) (hamiltonianSolP γ q₀ p₀ t) =
      dualityOrder k γ₀ q₀ p₀ := by
  rw [dualityOrder_apply, dualityOrder_apply, dualityCharge_hamiltonianSol,
    rotCharge_hamiltonianSol]

/-- Conservation of finite-order `rotOrder k` along `(hamiltonianSolQ, hamiltonianSolP)`. -/
theorem rotOrder_hamiltonianSol (k : ℕ) (γ₀ γ : ℝ) (q₀ p₀ : Vec2) (t : ℝ) :
    rotOrder k γ₀ (hamiltonianSolQ γ q₀ p₀ t) (hamiltonianSolP γ q₀ p₀ t) =
      rotOrder k γ₀ q₀ p₀ := by
  rw [rotOrder_apply, rotOrder_apply, dualityCharge_hamiltonianSol, rotCharge_hamiltonianSol]

/-- Conservation of finite-order `hamiltonianOrder k` along `(hamiltonianSolQ, hamiltonianSolP)`. -/
theorem hamiltonianOrder_hamiltonianSol (k : ℕ) (γ₀ γ : ℝ) (q₀ p₀ : Vec2) (t : ℝ) :
    hamiltonianOrder k γ₀ (hamiltonianSolQ γ q₀ p₀ t) (hamiltonianSolP γ q₀ p₀ t) =
      hamiltonianOrder k γ₀ q₀ p₀ := by
  rw [hamiltonianOrder_apply, hamiltonianOrder_apply, dualityCharge_hamiltonianSol,
    rotCharge_hamiltonianSol]

/-- Time derivative of the closed-form position trajectory `hamiltonianSolQ`. -/
theorem hasDerivAt_hamiltonianSolQ (γ : ℝ) (q₀ p₀ : Vec2) (t : ℝ) :
    HasDerivAt (hamiltonianSolQ γ q₀ p₀)
      (freqA γ q₀ p₀ • hamiltonianSolP γ q₀ p₀ t +
        freqB γ q₀ p₀ • rot90 (hamiltonianSolQ γ q₀ p₀ t)) t := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 ↦ ℝ).symm
  have hz := hasDerivAt_hamPropD_mulVec (freqA γ q₀ p₀) (freqB γ q₀ p₀) (phaseVec p₀ q₀) t
  have hzeq : (fun s ↦ hamPropD (freqA γ q₀ p₀) (freqB γ q₀ p₀) s *ᵥ phaseVec p₀ q₀) =
      fun s ↦ phaseVec (hamiltonianSolP γ q₀ p₀ s) (hamiltonianSolQ γ q₀ p₀ s) := by
    ext s x; exact (congr_fun (phaseVec_hamiltonianSol_eq_hamPropD γ q₀ p₀ s) x).symm
  rw [← phaseVec_hamiltonianSol_eq_hamPropD, hzeq, hamMatrixC_mulVec_phaseVec] at hz
  exact e.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_pi.mpr fun i : Fin 2 ↦ (hasDerivAt_pi.mp hz) (Sum.inr i))

/-- Time derivative of the closed-form momentum trajectory `hamiltonianSolP`. -/
theorem hasDerivAt_hamiltonianSolP (γ : ℝ) (q₀ p₀ : Vec2) (t : ℝ) :
    HasDerivAt (hamiltonianSolP γ q₀ p₀)
      (-(freqA γ q₀ p₀ • hamiltonianSolQ γ q₀ p₀ t) +
        freqB γ q₀ p₀ • rot90 (hamiltonianSolP γ q₀ p₀ t)) t := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 ↦ ℝ).symm
  have hz := hasDerivAt_hamPropD_mulVec (freqA γ q₀ p₀) (freqB γ q₀ p₀) (phaseVec p₀ q₀) t
  have hzeq : (fun s ↦ hamPropD (freqA γ q₀ p₀) (freqB γ q₀ p₀) s *ᵥ phaseVec p₀ q₀) =
      fun s ↦ phaseVec (hamiltonianSolP γ q₀ p₀ s) (hamiltonianSolQ γ q₀ p₀ s) := by
    ext s x; exact (congr_fun (phaseVec_hamiltonianSol_eq_hamPropD γ q₀ p₀ s) x).symm
  rw [← phaseVec_hamiltonianSol_eq_hamPropD, hzeq, hamMatrixC_mulVec_phaseVec] at hz
  exact e.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_pi.mpr fun i : Fin 2 ↦ (hasDerivAt_pi.mp hz) (Sum.inl i))

/-- Full nonlinear Hamilton ODE integration theorem on the canonical cotangent bundle: for initial
data with $s(q_0, p_0)^2 - j(q_0, p_0)^2 > 0$, `(hamiltonianSolQ, hamiltonianSolP)` solves
$\dot{z}(t) = X_H(z(t))$ for all $t \in \mathbb{R}$. -/
theorem hasDerivAt_toCotangent_hamiltonianSol (γ : ℝ) {q₀ p₀ : Vec2}
    (hpos : 0 < dualityCharge q₀ p₀ ^ 2 - rotCharge q₀ p₀ ^ 2) (t : ℝ) :
    HasDerivAt (fun s ↦ toCotangent (hamiltonianSolQ γ q₀ p₀ s) (hamiltonianSolP γ q₀ p₀ s))
      (TauCeti.strongDualCotangentSymplecticForm.hamiltonianVectorField
        (cotangentObs (deformedHamiltonian γ))
        (toCotangent (hamiltonianSolQ γ q₀ p₀ t) (hamiltonianSolP γ q₀ p₀ t))) t := by
  have hpost : 0 < dualityCharge (hamiltonianSolQ γ q₀ p₀ t) (hamiltonianSolP γ q₀ p₀ t) ^ 2 -
      rotCharge (hamiltonianSolQ γ q₀ p₀ t) (hamiltonianSolP γ q₀ p₀ t) ^ 2 := by
    rwa [dualityCharge_hamiltonianSol, rotCharge_hamiltonianSol]
  rw [hamiltonianVectorField_deformedHamiltonian γ hpost, freqA_hamiltonianSol,
    freqB_hamiltonianSol]
  exact hasDerivAt_toCotangent (hasDerivAt_hamiltonianSolQ γ q₀ p₀ t)
    (hasDerivAt_hamiltonianSolP γ q₀ p₀ t)

end Papers.arxiv_2209_06296
