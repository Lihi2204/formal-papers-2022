module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arpit Babbar, Sudarshan Kumar Kenettinkara,
   Praveen Chandrashekar, "Lax-Wendroff flux reconstruction method for hyperbolic conservation
   laws", arXiv:2207.02954, https://arxiv.org/abs/2207.02954, DOI:
   https://doi.org/10.1016/j.jcp.2022.111423. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import Papers.arxiv_2207_02954.ApproximateLaxWendroff

/-!
# Numerical Fluxes (`D1`/`D2`) and AE/EA Face-Flux Evaluation

D1 and D2 Lax–Friedrichs / Rusanov numerical fluxes, local Rusanov and scalar Roe wave speeds,
Osher numerical flux for Burgers' equation, variable-coefficient advection upwind flux, AE and
EA face-flux evaluation procedures for `N = 1, 2, 3, 4`, equivalence of AE and EA on `N = 1`
Gauss–Lobatto–Legendre nodes and for linear fluxes, nonlinear separation on Gauss–Legendre nodes
and on `N = 2` Gauss–Lobatto–Legendre nodes, and the `N = 4` literal `u_α^{±2}` counterexample
and repaired equivalence witness.

## Main declarations

* `Papers.«arxiv-2207.02954».numFluxD1`,
  `Papers.«arxiv-2207.02954».numFluxD2`,
  `Papers.«arxiv-2207.02954».rusanovSpeed`,
  `Papers.«arxiv-2207.02954».roeScalarSpeed`,
  `Papers.«arxiv-2207.02954».globalLaxFriedrichsSpeed`,
  `Papers.«arxiv-2207.02954».osherBurgersFlux`,
  `Papers.«arxiv-2207.02954».varAdvUpwindFlux`,
  `Papers.«arxiv-2207.02954».numFluxD2_linear_eq_upwind`,
  `Papers.«arxiv-2207.02954».exists_numFluxD1_ne_upwind`,
  `Papers.«arxiv-2207.02954».numFluxD1_gll1_alw_ne_upwind`.
* `Papers.«arxiv-2207.02954».aeFaceFlux`,
  `Papers.«arxiv-2207.02954».eaN1FaceFlux`–
  `Papers.«arxiv-2207.02954».eaN4FaceFlux`,
  `Papers.«arxiv-2207.02954».eaN4FaceFluxLiteral`.
* `Papers.«arxiv-2207.02954».eaN1FaceFlux_gll_eq_aeFaceFlux`,
  `Papers.«arxiv-2207.02954».eaN2FaceFlux_gll2_burgers_ne_aeFaceFlux`,
  `Papers.«arxiv-2207.02954».eaN1FaceFlux_linear_eq_aeFaceFlux`–
  `Papers.«arxiv-2207.02954».eaN4FaceFlux_linear_eq_aeFaceFlux`.
* `Papers.«arxiv-2207.02954».eaN1FaceFlux_gl1_burgers_ne_aeFaceFlux`,
  `Papers.«arxiv-2207.02954».eaN4FaceFluxLiteral_ne_aeFaceFlux_gll_linear`,
  `Papers.«arxiv-2207.02954».eaN4FaceFlux_eq_aeFaceFlux_gll_linear_witness`.

## Source correspondence

* `paper.tex`:
  * `\label{sec:numflux}`, `\label{eq:nfdiss1}`, `\label{eq:nfdiss2}`, `\label{eq:nflin2}`,
    Remarks 1–2: `numFluxD1`, `numFluxD2`, `rusanovSpeed`, `roeScalarSpeed`,
    `globalLaxFriedrichsSpeed`, `osherBurgersFlux`, `varAdvUpwindFlux`,
    `numFluxD2_linear_eq_upwind`, `exists_numFluxD1_ne_upwind`.
  * Subsections 5.1–5.2 and Remark 3: `aeFaceFlux`, `eaN1FaceFlux`–`eaN4FaceFlux`,
    `eaN1FaceFlux_gll_eq_aeFaceFlux`,
    `eaN1FaceFlux_linear_eq_aeFaceFlux`–`eaN4FaceFlux_linear_eq_aeFaceFlux`.
-/

@[expose] public section

open scoped Matrix Nat Polynomial

namespace Papers.arxiv_2207_02954

/-! ### 1. Numerical Fluxes (`D1`, `D2`, Rusanov, Roe, Osher, Upwind) -/

section NumericalFluxes

/-- `D1` Lax–Friedrichs / Rusanov numerical flux using time-averaged central fluxes and `t_n`
solution trace dissipation:
$\frac{1}{2}(F_L + F_R) - \frac{1}{2}\lambda(u_R - u_L)$. -/
noncomputable def numFluxD1 (FL FR uL uR lam : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (FL + FR) - (1 / 2 : ℝ) * lam * (uR - uL)

theorem numFluxD1_def (FL FR uL uR lam : ℝ) :
    numFluxD1 FL FR uL uR lam = (1 / 2 : ℝ) * (FL + FR) - (1 / 2 : ℝ) * lam * (uR - uL) := rfl

@[grind =]
theorem numFluxD1_apply (FL FR uL uR lam : ℝ) :
    numFluxD1 FL FR uL uR lam = (1 / 2 : ℝ) * (FL + FR) - (1 / 2 : ℝ) * lam * (uR - uL) := rfl

/-- `D2` Lax–Friedrichs / Rusanov numerical flux using time-averaged central fluxes and
time-averaged solution trace dissipation:
$\frac{1}{2}(F_L + F_R) - \frac{1}{2}\lambda(U_R - U_L)$. -/
noncomputable def numFluxD2 (FL FR UL UR lam : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (FL + FR) - (1 / 2 : ℝ) * lam * (UR - UL)

theorem numFluxD2_def (FL FR UL UR lam : ℝ) :
    numFluxD2 FL FR UL UR lam = (1 / 2 : ℝ) * (FL + FR) - (1 / 2 : ℝ) * lam * (UR - UL) := rfl

@[grind =]
theorem numFluxD2_apply (FL FR UL UR lam : ℝ) :
    numFluxD2 FL FR UL UR lam = (1 / 2 : ℝ) * (FL + FR) - (1 / 2 : ℝ) * lam * (UR - UL) := rfl

/-- Local Rusanov (local Lax–Friedrichs) wave speed
$\lambda_{e+1/2} = \max\{|f'(\bar u_e)|, |f'(\bar u_{e+1})|\}$. -/
noncomputable def rusanovSpeed (f : ℝ → ℝ) (uAvgL uAvgR : ℝ) : ℝ :=
  max |deriv f uAvgL| |deriv f uAvgR|

theorem rusanovSpeed_def (f : ℝ → ℝ) (uAvgL uAvgR : ℝ) :
    rusanovSpeed f uAvgL uAvgR = max |deriv f uAvgL| |deriv f uAvgR| := rfl

@[grind =]
theorem rusanovSpeed_apply (f : ℝ → ℝ) (uAvgL uAvgR : ℝ) :
    rusanovSpeed f uAvgL uAvgR = max |deriv f uAvgL| |deriv f uAvgR| := rfl

/-- For linear flux `f(u) = a * u`, `rusanovSpeed` evaluates to `|a|`. -/
theorem rusanovSpeed_linear (a uAvgL uAvgR : ℝ) :
    rusanovSpeed (fun v ↦ a * v) uAvgL uAvgR = |a| := by
  have hd : deriv (fun v : ℝ ↦ a * v) = fun _ ↦ a := by
    ext v; simp
  rw [rusanovSpeed_apply, hd, max_self]

/-- Scalar Roe-type wave speed $\lambda_{e+1/2} = |f'((\bar u_e + \bar u_{e+1})/2)|$. -/
noncomputable def roeScalarSpeed (f : ℝ → ℝ) (uAvgL uAvgR : ℝ) : ℝ :=
  |deriv f ((uAvgL + uAvgR) / 2)|

theorem roeScalarSpeed_def (f : ℝ → ℝ) (uAvgL uAvgR : ℝ) :
    roeScalarSpeed f uAvgL uAvgR = |deriv f ((uAvgL + uAvgR) / 2)| := rfl

@[grind =]
theorem roeScalarSpeed_apply (f : ℝ → ℝ) (uAvgL uAvgR : ℝ) :
    roeScalarSpeed f uAvgL uAvgR = |deriv f ((uAvgL + uAvgR) / 2)| := rfl

/-- For linear flux `f(u) = a * u`, `roeScalarSpeed` evaluates to `|a|`. -/
theorem roeScalarSpeed_linear (a uAvgL uAvgR : ℝ) :
    roeScalarSpeed (fun v ↦ a * v) uAvgL uAvgR = |a| := by
  have hd : deriv (fun v : ℝ ↦ a * v) = fun _ ↦ a := by
    ext v; simp
  rw [roeScalarSpeed_apply, hd]

/-- Global Lax–Friedrichs wave speed $\lambda = \max_e |f'(\bar u_e)|$ across a `(K + 1)`-cell
grid of cell averages `uAvg`. -/
noncomputable def globalLaxFriedrichsSpeed {K : ℕ} (f : ℝ → ℝ) (uAvg : Fin (K + 1) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun e ↦ |deriv f (uAvg e)|

theorem globalLaxFriedrichsSpeed_def {K : ℕ} (f : ℝ → ℝ) (uAvg : Fin (K + 1) → ℝ) :
    globalLaxFriedrichsSpeed f uAvg =
      Finset.univ.sup' Finset.univ_nonempty fun e ↦ |deriv f (uAvg e)| := rfl

@[grind =]
theorem globalLaxFriedrichsSpeed_apply {K : ℕ} (f : ℝ → ℝ) (uAvg : Fin (K + 1) → ℝ) :
    globalLaxFriedrichsSpeed f uAvg =
      Finset.univ.sup' Finset.univ_nonempty fun e ↦ |deriv f (uAvg e)| := rfl

/-- Local Rusanov speed at any cell pair `(eL, eR)` is bounded by the global Lax–Friedrichs
speed across the mesh. -/
theorem rusanovSpeed_le_globalLaxFriedrichsSpeed {K : ℕ} (f : ℝ → ℝ) (uAvg : Fin (K + 1) → ℝ)
    (eL eR : Fin (K + 1)) :
    rusanovSpeed f (uAvg eL) (uAvg eR) ≤ globalLaxFriedrichsSpeed f uAvg :=
  max_le
    (Finset.le_sup' (fun e ↦ |deriv f (uAvg e)|) (Finset.mem_univ eL))
    (Finset.le_sup' (fun e ↦ |deriv f (uAvg e)|) (Finset.mem_univ eR))

/-- For linear flux `f(u) = a * u`, `globalLaxFriedrichsSpeed` evaluates to `|a|`. -/
theorem globalLaxFriedrichsSpeed_linear {K : ℕ} (a : ℝ) (uAvg : Fin (K + 1) → ℝ) :
    globalLaxFriedrichsSpeed (fun v ↦ a * v) uAvg = |a| := by
  have hd : deriv (fun v : ℝ ↦ a * v) = fun _ ↦ a := by ext v; simp
  rw [globalLaxFriedrichsSpeed_apply, hd]
  exact le_antisymm
    (Finset.sup'_le _ _ fun _ _ ↦ le_rfl)
    (Finset.le_sup' (fun (_ : Fin (K + 1)) ↦ |a|) (Finset.mem_univ 0))

/-- Osher-type numerical flux for Burgers' equation based on cell averages `uAvgL, uAvgR`. -/
noncomputable def osherBurgersFlux (FL FR uAvgL uAvgR : ℝ) : ℝ :=
  if 0 < uAvgL ∧ 0 < uAvgR then FL
  else if uAvgL < 0 ∧ uAvgR < 0 then FR
  else if 0 ≤ uAvgL ∧ uAvgR ≤ 0 then FL + FR
  else 0

theorem osherBurgersFlux_def (FL FR uAvgL uAvgR : ℝ) :
    osherBurgersFlux FL FR uAvgL uAvgR =
      if 0 < uAvgL ∧ 0 < uAvgR then FL
      else if uAvgL < 0 ∧ uAvgR < 0 then FR
      else if 0 ≤ uAvgL ∧ uAvgR ≤ 0 then FL + FR
      else 0 := rfl

@[grind =]
theorem osherBurgersFlux_apply (FL FR uAvgL uAvgR : ℝ) :
    osherBurgersFlux FL FR uAvgL uAvgR =
      if 0 < uAvgL ∧ 0 < uAvgR then FL
      else if uAvgL < 0 ∧ uAvgR < 0 then FR
      else if 0 ≤ uAvgL ∧ uAvgR ≤ 0 then FL + FR
      else 0 := rfl

/-- Upwind numerical flux for variable-coefficient advection using the face speed `aFace`. -/
noncomputable def varAdvUpwindFlux (FL FR aFace : ℝ) : ℝ :=
  if 0 ≤ aFace then FL else FR

theorem varAdvUpwindFlux_def (FL FR aFace : ℝ) :
    varAdvUpwindFlux FL FR aFace = if 0 ≤ aFace then FL else FR := rfl

@[grind =]
theorem varAdvUpwindFlux_apply (FL FR aFace : ℝ) :
    varAdvUpwindFlux FL FR aFace = if 0 ≤ aFace then FL else FR := rfl

/-- For linear advection (`FL = a * UL`, `FR = a * UR`, `lam = |a|`), the `D2` numerical flux
reduces identically to the upwind flux `if 0 ≤ a then FL else FR`. -/
theorem numFluxD2_linear_eq_upwind (a UL UR : ℝ) :
    numFluxD2 (a * UL) (a * UR) UL UR |a| =
      if 0 ≤ a then a * UL else a * UR := by
  rw [numFluxD2_apply]
  by_cases ha : 0 ≤ a
  · simp [ha, abs_of_nonneg ha]; ring
  · simp [ha, abs_of_neg (lt_of_not_ge ha)]; ring

/-- Concrete witness showing that `numFluxD1` does not satisfy the upwind property for linear
advection when the `t_n` traces differ from the time-averaged traces. -/
theorem exists_numFluxD1_ne_upwind :
    ∃ a UL UR uL uR : ℝ,
      numFluxD1 (a * UL) (a * UR) uL uR |a| ≠ if 0 ≤ a then a * UL else a * UR :=
  ⟨1, 0, 1, 0, 0, by norm_num [numFluxD1_apply]⟩

/-- Concrete ALW witness on `2`-point GLL nodes (`N = 1`, `f = id`, `dx = 1`, `dt = 1 / 2`):
comparing `u_L = ![0, 0]` and `u_R = ![0, 2]` at the shared interface shows `numFluxD1`
evaluates to `-1 / 4 ≠ 0` (failing the upwind property), whereas `numFluxD2` evaluates to `0`. -/
theorem numFluxD1_gll1_alw_ne_upwind :
    let ξ := Quadrature.gaussLobattoUnitNodes 1
    let uLeft : Fin 2 → ℝ := ![0, 0]
    let uRight : Fin 2 → ℝ := ![0, 2]
    let ULeft := vandermondeRight ξ ⬝ᵥ alwN1TimeAvgSol ξ 1 (1 / 2) id uLeft
    let URight := vandermondeLeft ξ ⬝ᵥ alwN1TimeAvgSol ξ 1 (1 / 2) id uRight
    let FLeft := vandermondeRight ξ ⬝ᵥ alwN1TimeAvgFlux ξ 1 (1 / 2) id uLeft
    let FRight := vandermondeLeft ξ ⬝ᵥ alwN1TimeAvgFlux ξ 1 (1 / 2) id uRight
    let uFaceL := vandermondeRight ξ ⬝ᵥ uLeft
    let uFaceR := vandermondeLeft ξ ⬝ᵥ uRight
    numFluxD1 FLeft FRight uFaceL uFaceR |1| = -(1 / 4 : ℝ) ∧
      numFluxD1 FLeft FRight uFaceL uFaceR |1| ≠ FLeft ∧
      numFluxD2 FLeft FRight ULeft URight |1| = FLeft := by
  intro ξ uLeft uRight ULeft URight FLeft FRight uFaceL uFaceR
  have hξ : Function.Injective ξ := Quadrature.injective_gaussLobattoUnitNodes 1
  have hL : ∀ w : Fin 2 → ℝ, vandermondeLeft ξ ⬝ᵥ w = w 0 := fun w ↦ by
    rw [dotProduct_vandermondeLeft_eq_nodalReconstruct, ← Quadrature.gaussLobattoUnitNodes_zero 1]
    exact Lagrange.nodalReconstruct_node hξ w 0
  have hR : ∀ w : Fin 2 → ℝ, vandermondeRight ξ ⬝ᵥ w = w (Fin.last 1) := fun w ↦ by
    rw [dotProduct_vandermondeRight_eq_nodalReconstruct,
      ← Quadrature.gaussLobattoUnitNodes_last le_rfl]
    exact Lagrange.nodalReconstruct_node hξ w (Fin.last 1)
  have hp0 : (0 : ℝ[X]).natDegree ≤ 1 := by simp
  have hp1 : (Polynomial.C (2 : ℝ) * Polynomial.X : ℝ[X]).natDegree ≤ 1 :=
    (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
  have hD_L : Lagrange.derivMatrix ξ *ᵥ uLeft = 0 := by
    have hm := Lagrange.derivMatrix_mulVec_const hξ 0
    simpa [uLeft, show (fun _ : Fin 2 ↦ (0 : ℝ)) = ![0, 0] by ext i; fin_cases i <;> rfl]
      using hm
  have hD_R : Lagrange.derivMatrix ξ *ᵥ uRight = ![2, 2] := by
    have heq : (fun j ↦ (Polynomial.C (2 : ℝ) * Polynomial.X).eval (ξ j)) = uRight := by
      ext j; fin_cases j
      · simp [ξ, Quadrature.gaussLobattoUnitNodes_zero, uRight]
      · dsimp only [ξ, uRight]
        rw [show (⟨1, by omega⟩ : Fin 2) = Fin.last 1 from rfl,
          Quadrature.gaussLobattoUnitNodes_last le_rfl]
        norm_num
    have hm := Lagrange.derivMatrix_mulVec_poly (M := 1) hξ hp1
    rw [heq] at hm
    rw [hm]; ext j; fin_cases j <;> simp
  have hid : id = fun v : ℝ ↦ 1 * v := funext fun v ↦ (one_mul v).symm
  have hUL : ULeft = 0 := by
    simp only [ULeft, hR, alwN1TimeAvgSol_apply, alwN1SolDerivs_apply, alwStepU_apply, id_eq,
      hD_L, Pi.zero_apply, uLeft]; norm_num
  have hUR : URight = -(1 / 2 : ℝ) := by
    simp only [URight, hL, alwN1TimeAvgSol_apply, alwN1SolDerivs_apply, alwStepU_apply, id_eq,
      hD_R, uRight]; norm_num
  have hFL : FLeft = 0 := by
    have hfl := alwN1TimeAvgFlux_linear ξ 1 (1 / 2) 1 uLeft
    rw [← hid] at hfl
    dsimp only [FLeft]; rw [hfl, dotProduct_smul, smul_eq_mul, one_mul]; exact hUL
  have hFR : FRight = -(1 / 2 : ℝ) := by
    have hfl := alwN1TimeAvgFlux_linear ξ 1 (1 / 2) 1 uRight
    rw [← hid] at hfl
    dsimp only [FRight]; rw [hfl, dotProduct_smul, smul_eq_mul, one_mul]; exact hUR
  have huL : uFaceL = 0 := by simp [uFaceL, hR, uLeft]
  have huR : uFaceR = 0 := by simp [uFaceR, hL, uRight]
  rw [hFL, hFR, huL, huR, hUL, hUR, numFluxD1_apply, numFluxD2_apply]
  refine ⟨by norm_num, by norm_num, by norm_num⟩

end NumericalFluxes

/-! ### 2. AE and EA Face-Flux Procedures (`N = 1, 2, 3, 4`) and Erratum 1 -/

section AEEAFaceFlux

/-- **AE** face-flux evaluation $F_\alpha = V_\alpha^\top F$. -/
def aeFaceFlux {N : ℕ} (vFace F : Fin (N + 1) → ℝ) : ℝ :=
  vFace ⬝ᵥ F

theorem aeFaceFlux_def {N : ℕ} (vFace F : Fin (N + 1) → ℝ) :
    aeFaceFlux vFace F = vFace ⬝ᵥ F := rfl

@[grind =]
theorem aeFaceFlux_apply {N : ℕ} (vFace F : Fin (N + 1) → ℝ) :
    aeFaceFlux vFace F = vFace ⬝ᵥ F := rfl

/-- **EA** face-flux procedure for degree `N = 1`. -/
noncomputable def eaN1FaceFlux {N : ℕ} (ξ vFace : Fin (N + 1) → ℝ) (dx dt : ℝ)
    (f : ℝ → ℝ) (u : Fin (N + 1) → ℝ) : ℝ :=
  let u1 := alwN1SolDerivs ξ dx dt f u 1
  let uFace := vFace ⬝ᵥ u
  let f1 := (1 / 2 : ℝ) * (f (vFace ⬝ᵥ (u + u1)) - f (vFace ⬝ᵥ (u - u1)))
  f uFace + (1 / 2 : ℝ) * f1

theorem eaN1FaceFlux_def {N : ℕ} (ξ vFace : Fin (N + 1) → ℝ) (dx dt : ℝ)
    (f : ℝ → ℝ) (u : Fin (N + 1) → ℝ) :
    eaN1FaceFlux ξ vFace dx dt f u =
      f (vFace ⬝ᵥ u) + (1 / 2 : ℝ) *
        ((1 / 2 : ℝ) * (f (vFace ⬝ᵥ (u + alwN1SolDerivs ξ dx dt f u 1)) -
          f (vFace ⬝ᵥ (u - alwN1SolDerivs ξ dx dt f u 1)))) := rfl

@[grind =]
theorem eaN1FaceFlux_apply {N : ℕ} (ξ vFace : Fin (N + 1) → ℝ) (dx dt : ℝ)
    (f : ℝ → ℝ) (u : Fin (N + 1) → ℝ) :
    eaN1FaceFlux ξ vFace dx dt f u =
      f (vFace ⬝ᵥ u) + (1 / 2 : ℝ) *
        ((1 / 2 : ℝ) * (f (vFace ⬝ᵥ (u + alwN1SolDerivs ξ dx dt f u 1)) -
          f (vFace ⬝ᵥ (u - alwN1SolDerivs ξ dx dt f u 1)))) := rfl

/-- **EA** face-flux procedure for degree `N = 2`. -/
noncomputable def eaN2FaceFlux {N : ℕ} (ξ vFace : Fin (N + 1) → ℝ) (dx dt : ℝ)
    (f : ℝ → ℝ) (u : Fin (N + 1) → ℝ) : ℝ :=
  let u1 := alwN2SolDerivs ξ dx dt f u 1
  let u2 := alwN2SolDerivs ξ dx dt f u 2
  let uFace := vFace ⬝ᵥ u
  let uP := vFace ⬝ᵥ (u + u1 + (1 / 2 : ℝ) • u2)
  let uM := vFace ⬝ᵥ (u - u1 + (1 / 2 : ℝ) • u2)
  let f1 := (1 / 2 : ℝ) * (f uP - f uM)
  let f2 := f uM - 2 * f uFace + f uP
  f uFace + (1 / 2 : ℝ) * f1 + (1 / 6 : ℝ) * f2

theorem eaN2FaceFlux_def {N : ℕ} (ξ vFace : Fin (N + 1) → ℝ) (dx dt : ℝ)
    (f : ℝ → ℝ) (u : Fin (N + 1) → ℝ) :
    eaN2FaceFlux ξ vFace dx dt f u =
      let u1 := alwN2SolDerivs ξ dx dt f u 1
      let u2 := alwN2SolDerivs ξ dx dt f u 2
      let uFace := vFace ⬝ᵥ u
      let uP := vFace ⬝ᵥ (u + u1 + (1 / 2 : ℝ) • u2)
      let uM := vFace ⬝ᵥ (u - u1 + (1 / 2 : ℝ) • u2)
      f uFace + (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (f uP - f uM)) +
        (1 / 6 : ℝ) * (f uM - 2 * f uFace + f uP) := rfl

@[grind =]
theorem eaN2FaceFlux_apply {N : ℕ} (ξ vFace : Fin (N + 1) → ℝ) (dx dt : ℝ)
    (f : ℝ → ℝ) (u : Fin (N + 1) → ℝ) :
    eaN2FaceFlux ξ vFace dx dt f u =
      f (vFace ⬝ᵥ u) +
        (1 / 2 : ℝ) * ((1 / 2 : ℝ) *
          (f (vFace ⬝ᵥ (u + alwN2SolDerivs ξ dx dt f u 1 +
              (1 / 2 : ℝ) • alwN2SolDerivs ξ dx dt f u 2)) -
            f (vFace ⬝ᵥ (u - alwN2SolDerivs ξ dx dt f u 1 +
              (1 / 2 : ℝ) • alwN2SolDerivs ξ dx dt f u 2)))) +
        (1 / 6 : ℝ) *
          (f (vFace ⬝ᵥ (u - alwN2SolDerivs ξ dx dt f u 1 +
              (1 / 2 : ℝ) • alwN2SolDerivs ξ dx dt f u 2)) -
            2 * f (vFace ⬝ᵥ u) +
            f (vFace ⬝ᵥ (u + alwN2SolDerivs ξ dx dt f u 1 +
              (1 / 2 : ℝ) • alwN2SolDerivs ξ dx dt f u 2))) := rfl

/-- **EA** face-flux procedure for degree `N = 3`. -/
noncomputable def eaN3FaceFlux {N : ℕ} (ξ vFace : Fin (N + 1) → ℝ) (dx dt : ℝ)
    (f : ℝ → ℝ) (u : Fin (N + 1) → ℝ) : ℝ :=
  let u1 := alwN3SolDerivs ξ dx dt f u 1
  let u2 := alwN3SolDerivs ξ dx dt f u 2
  let u3 := alwN3SolDerivs ξ dx dt f u 3
  let uFace := vFace ⬝ᵥ u
  let uP := vFace ⬝ᵥ (u + u1 + (1 / (2! : ℝ)) • u2 + (1 / (3! : ℝ)) • u3)
  let uM := vFace ⬝ᵥ (u - u1 + (1 / (2! : ℝ)) • u2 - (1 / (3! : ℝ)) • u3)
  let uP2 := vFace ⬝ᵥ (u + (2 : ℝ) • u1 + (2 ^ 2 / (2! : ℝ)) • u2 + (2 ^ 3 / (3! : ℝ)) • u3)
  let uM2 := vFace ⬝ᵥ (u - (2 : ℝ) • u1 + (2 ^ 2 / (2! : ℝ)) • u2 - (2 ^ 3 / (3! : ℝ)) • u3)
  f uFace + (1 / 2 : ℝ) * ((1 / 12 : ℝ) * (-f uP2 + 8 * f uP - 8 * f uM + f uM2)) +
    (1 / 6 : ℝ) * (f uM - 2 * f uFace + f uP) +
    (1 / 24 : ℝ) * ((1 / 2 : ℝ) * (f uP2 - 2 * f uP + 2 * f uM - f uM2))

theorem eaN3FaceFlux_def {N : ℕ} (ξ vFace : Fin (N + 1) → ℝ) (dx dt : ℝ)
    (f : ℝ → ℝ) (u : Fin (N + 1) → ℝ) :
    eaN3FaceFlux ξ vFace dx dt f u =
      let u1 := alwN3SolDerivs ξ dx dt f u 1
      let u2 := alwN3SolDerivs ξ dx dt f u 2
      let u3 := alwN3SolDerivs ξ dx dt f u 3
      let uFace := vFace ⬝ᵥ u
      let uP := vFace ⬝ᵥ (u + u1 + (1 / (2! : ℝ)) • u2 + (1 / (3! : ℝ)) • u3)
      let uM := vFace ⬝ᵥ (u - u1 + (1 / (2! : ℝ)) • u2 - (1 / (3! : ℝ)) • u3)
      let uP2 := vFace ⬝ᵥ (u + (2 : ℝ) • u1 + (2 ^ 2 / (2! : ℝ)) • u2 + (2 ^ 3 / (3! : ℝ)) • u3)
      let uM2 := vFace ⬝ᵥ (u - (2 : ℝ) • u1 + (2 ^ 2 / (2! : ℝ)) • u2 - (2 ^ 3 / (3! : ℝ)) • u3)
      f uFace + (1 / 2 : ℝ) * ((1 / 12 : ℝ) * (-f uP2 + 8 * f uP - 8 * f uM + f uM2)) +
        (1 / 6 : ℝ) * (f uM - 2 * f uFace + f uP) +
        (1 / 24 : ℝ) * ((1 / 2 : ℝ) * (f uP2 - 2 * f uP + 2 * f uM - f uM2)) := rfl

@[grind =]
theorem eaN3FaceFlux_apply {N : ℕ} (ξ vFace : Fin (N + 1) → ℝ) (dx dt : ℝ)
    (f : ℝ → ℝ) (u : Fin (N + 1) → ℝ) :
    eaN3FaceFlux ξ vFace dx dt f u =
      let uP := vFace ⬝ᵥ (u + alwN3SolDerivs ξ dx dt f u 1 +
        (1 / (2! : ℝ)) • alwN3SolDerivs ξ dx dt f u 2 +
        (1 / (3! : ℝ)) • alwN3SolDerivs ξ dx dt f u 3)
      let uM := vFace ⬝ᵥ (u - alwN3SolDerivs ξ dx dt f u 1 +
        (1 / (2! : ℝ)) • alwN3SolDerivs ξ dx dt f u 2 -
        (1 / (3! : ℝ)) • alwN3SolDerivs ξ dx dt f u 3)
      let uP2 := vFace ⬝ᵥ (u + (2 : ℝ) • alwN3SolDerivs ξ dx dt f u 1 +
        (2 ^ 2 / (2! : ℝ)) • alwN3SolDerivs ξ dx dt f u 2 +
        (2 ^ 3 / (3! : ℝ)) • alwN3SolDerivs ξ dx dt f u 3)
      let uM2 := vFace ⬝ᵥ (u - (2 : ℝ) • alwN3SolDerivs ξ dx dt f u 1 +
        (2 ^ 2 / (2! : ℝ)) • alwN3SolDerivs ξ dx dt f u 2 -
        (2 ^ 3 / (3! : ℝ)) • alwN3SolDerivs ξ dx dt f u 3)
      f (vFace ⬝ᵥ u) + (1 / 2 : ℝ) * ((1 / 12 : ℝ) * (-f uP2 + 8 * f uP - 8 * f uM + f uM2)) +
        (1 / 6 : ℝ) * (f uM - 2 * f (vFace ⬝ᵥ u) + f uP) +
        (1 / 24 : ℝ) * ((1 / 2 : ℝ) * (f uP2 - 2 * f uP + 2 * f uM - f uM2)) := rfl

/-- Pointwise combination of face traces for `N = 4` EA face flux. -/
noncomputable def eaN4Combine (f : ℝ → ℝ) (uFace uP uM uP2 uM2 : ℝ) : ℝ :=
  f uFace +
    (1 / 2 : ℝ) * ((1 / 12 : ℝ) * (-f uP2 + 8 * f uP - 8 * f uM + f uM2)) +
    (1 / 6 : ℝ) * ((1 / 12 : ℝ) * (-f uP2 + 16 * f uP - 30 * f uFace + 16 * f uM - f uM2)) +
    (1 / 24 : ℝ) * ((1 / 2 : ℝ) * (f uP2 - 2 * f uP + 2 * f uM - f uM2)) +
    (1 / 120 : ℝ) * (f uP2 - 4 * f uP + 6 * f uFace - 4 * f uM + f uM2)

theorem eaN4Combine_def (f : ℝ → ℝ) (uFace uP uM uP2 uM2 : ℝ) :
    eaN4Combine f uFace uP uM uP2 uM2 =
      f uFace +
        (1 / 2 : ℝ) * ((1 / 12 : ℝ) * (-f uP2 + 8 * f uP - 8 * f uM + f uM2)) +
        (1 / 6 : ℝ) * ((1 / 12 : ℝ) * (-f uP2 + 16 * f uP - 30 * f uFace + 16 * f uM - f uM2)) +
        (1 / 24 : ℝ) * ((1 / 2 : ℝ) * (f uP2 - 2 * f uP + 2 * f uM - f uM2)) +
        (1 / 120 : ℝ) * (f uP2 - 4 * f uP + 6 * f uFace - 4 * f uM + f uM2) := rfl

@[grind =]
theorem eaN4Combine_apply (f : ℝ → ℝ) (uFace uP uM uP2 uM2 : ℝ) :
    eaN4Combine f uFace uP uM uP2 uM2 =
      f uFace +
        (1 / 2 : ℝ) * ((1 / 12 : ℝ) * (-f uP2 + 8 * f uP - 8 * f uM + f uM2)) +
        (1 / 6 : ℝ) * ((1 / 12 : ℝ) * (-f uP2 + 16 * f uP - 30 * f uFace + 16 * f uM - f uM2)) +
        (1 / 24 : ℝ) * ((1 / 2 : ℝ) * (f uP2 - 2 * f uP + 2 * f uM - f uM2)) +
        (1 / 120 : ℝ) * (f uP2 - 4 * f uP + 6 * f uFace - 4 * f uM + f uM2) := rfl

/-- Repaired **EA** face-flux procedure for degree `N = 4`, using `+ (2 ^ 4 / (4! : ℝ)) • u4`
in `u_α^{±2}`. -/
noncomputable def eaN4FaceFlux {N : ℕ} (ξ vFace : Fin (N + 1) → ℝ) (dx dt : ℝ)
    (f : ℝ → ℝ) (u : Fin (N + 1) → ℝ) : ℝ :=
  let u1 := alwN4SolDerivs ξ dx dt f u 1
  let u2 := alwN4SolDerivs ξ dx dt f u 2
  let u3 := alwN4SolDerivs ξ dx dt f u 3
  let u4 := alwN4SolDerivs ξ dx dt f u 4
  eaN4Combine f (vFace ⬝ᵥ u)
    (vFace ⬝ᵥ (u + u1 + (1 / (2! : ℝ)) • u2 + (1 / (3! : ℝ)) • u3 + (1 / (4! : ℝ)) • u4))
    (vFace ⬝ᵥ (u - u1 + (1 / (2! : ℝ)) • u2 - (1 / (3! : ℝ)) • u3 + (1 / (4! : ℝ)) • u4))
    (vFace ⬝ᵥ (u + (2 : ℝ) • u1 + (2 ^ 2 / (2! : ℝ)) • u2 + (2 ^ 3 / (3! : ℝ)) • u3 +
      (2 ^ 4 / (4! : ℝ)) • u4))
    (vFace ⬝ᵥ (u - (2 : ℝ) • u1 + (2 ^ 2 / (2! : ℝ)) • u2 - (2 ^ 3 / (3! : ℝ)) • u3 +
      (2 ^ 4 / (4! : ℝ)) • u4))

theorem eaN4FaceFlux_def {N : ℕ} (ξ vFace : Fin (N + 1) → ℝ) (dx dt : ℝ)
    (f : ℝ → ℝ) (u : Fin (N + 1) → ℝ) :
    eaN4FaceFlux ξ vFace dx dt f u =
      let u1 := alwN4SolDerivs ξ dx dt f u 1
      let u2 := alwN4SolDerivs ξ dx dt f u 2
      let u3 := alwN4SolDerivs ξ dx dt f u 3
      let u4 := alwN4SolDerivs ξ dx dt f u 4
      let uFace := vFace ⬝ᵥ u
      let uP := vFace ⬝ᵥ (u + u1 + (1 / (2! : ℝ)) • u2 + (1 / (3! : ℝ)) • u3 +
        (1 / (4! : ℝ)) • u4)
      let uM := vFace ⬝ᵥ (u - u1 + (1 / (2! : ℝ)) • u2 - (1 / (3! : ℝ)) • u3 +
        (1 / (4! : ℝ)) • u4)
      let uP2 := vFace ⬝ᵥ (u + (2 : ℝ) • u1 + (2 ^ 2 / (2! : ℝ)) • u2 +
        (2 ^ 3 / (3! : ℝ)) • u3 + (2 ^ 4 / (4! : ℝ)) • u4)
      let uM2 := vFace ⬝ᵥ (u - (2 : ℝ) • u1 + (2 ^ 2 / (2! : ℝ)) • u2 -
        (2 ^ 3 / (3! : ℝ)) • u3 + (2 ^ 4 / (4! : ℝ)) • u4)
      f uFace + (1 / 2 : ℝ) * ((1 / 12 : ℝ) * (-f uP2 + 8 * f uP - 8 * f uM + f uM2)) +
        (1 / 6 : ℝ) * ((1 / 12 : ℝ) * (-f uP2 + 16 * f uP - 30 * f uFace + 16 * f uM - f uM2)) +
        (1 / 24 : ℝ) * ((1 / 2 : ℝ) * (f uP2 - 2 * f uP + 2 * f uM - f uM2)) +
        (1 / 120 : ℝ) * (f uP2 - 4 * f uP + 6 * f uFace - 4 * f uM + f uM2) := rfl

@[grind =]
theorem eaN4FaceFlux_apply {N : ℕ} (ξ vFace : Fin (N + 1) → ℝ) (dx dt : ℝ)
    (f : ℝ → ℝ) (u : Fin (N + 1) → ℝ) :
    eaN4FaceFlux ξ vFace dx dt f u =
      let uP := vFace ⬝ᵥ (u + alwN4SolDerivs ξ dx dt f u 1 +
        (1 / (2! : ℝ)) • alwN4SolDerivs ξ dx dt f u 2 +
        (1 / (3! : ℝ)) • alwN4SolDerivs ξ dx dt f u 3 +
        (1 / (4! : ℝ)) • alwN4SolDerivs ξ dx dt f u 4)
      let uM := vFace ⬝ᵥ (u - alwN4SolDerivs ξ dx dt f u 1 +
        (1 / (2! : ℝ)) • alwN4SolDerivs ξ dx dt f u 2 -
        (1 / (3! : ℝ)) • alwN4SolDerivs ξ dx dt f u 3 +
        (1 / (4! : ℝ)) • alwN4SolDerivs ξ dx dt f u 4)
      let uP2 := vFace ⬝ᵥ (u + (2 : ℝ) • alwN4SolDerivs ξ dx dt f u 1 +
        (2 ^ 2 / (2! : ℝ)) • alwN4SolDerivs ξ dx dt f u 2 +
        (2 ^ 3 / (3! : ℝ)) • alwN4SolDerivs ξ dx dt f u 3 +
        (2 ^ 4 / (4! : ℝ)) • alwN4SolDerivs ξ dx dt f u 4)
      let uM2 := vFace ⬝ᵥ (u - (2 : ℝ) • alwN4SolDerivs ξ dx dt f u 1 +
        (2 ^ 2 / (2! : ℝ)) • alwN4SolDerivs ξ dx dt f u 2 -
        (2 ^ 3 / (3! : ℝ)) • alwN4SolDerivs ξ dx dt f u 3 +
        (2 ^ 4 / (4! : ℝ)) • alwN4SolDerivs ξ dx dt f u 4)
      f (vFace ⬝ᵥ u) +
        (1 / 2 : ℝ) * ((1 / 12 : ℝ) * (-f uP2 + 8 * f uP - 8 * f uM + f uM2)) +
        (1 / 6 : ℝ) *
          ((1 / 12 : ℝ) * (-f uP2 + 16 * f uP - 30 * f (vFace ⬝ᵥ u) + 16 * f uM - f uM2)) +
        (1 / 24 : ℝ) * ((1 / 2 : ℝ) * (f uP2 - 2 * f uP + 2 * f uM - f uM2)) +
        (1 / 120 : ℝ) * (f uP2 - 4 * f uP + 6 * f (vFace ⬝ᵥ u) - 4 * f uM + f uM2) := rfl

/-- Literal `N = 4` EA formula from `paper.tex` line 578, which repeats
`+ (2 ^ 3 / (3! : ℝ)) • u3` in `u_α^{±2}` instead of `+ (2 ^ 4 / (4! : ℝ)) • u4`. -/
noncomputable def eaN4FaceFluxLiteral {N : ℕ} (ξ vFace : Fin (N + 1) → ℝ) (dx dt : ℝ)
    (f : ℝ → ℝ) (u : Fin (N + 1) → ℝ) : ℝ :=
  let u1 := alwN4SolDerivs ξ dx dt f u 1
  let u2 := alwN4SolDerivs ξ dx dt f u 2
  let u3 := alwN4SolDerivs ξ dx dt f u 3
  let u4 := alwN4SolDerivs ξ dx dt f u 4
  eaN4Combine f (vFace ⬝ᵥ u)
    (vFace ⬝ᵥ (u + u1 + (1 / (2! : ℝ)) • u2 + (1 / (3! : ℝ)) • u3 + (1 / (4! : ℝ)) • u4))
    (vFace ⬝ᵥ (u - u1 + (1 / (2! : ℝ)) • u2 - (1 / (3! : ℝ)) • u3 + (1 / (4! : ℝ)) • u4))
    (vFace ⬝ᵥ (u + (2 : ℝ) • u1 + (2 ^ 2 / (2! : ℝ)) • u2 + (2 ^ 3 / (3! : ℝ)) • u3 +
      (2 ^ 3 / (3! : ℝ)) • u3))
    (vFace ⬝ᵥ (u - (2 : ℝ) • u1 + (2 ^ 2 / (2! : ℝ)) • u2 - (2 ^ 3 / (3! : ℝ)) • u3 +
      (2 ^ 3 / (3! : ℝ)) • u3))

theorem eaN4FaceFluxLiteral_def {N : ℕ} (ξ vFace : Fin (N + 1) → ℝ) (dx dt : ℝ)
    (f : ℝ → ℝ) (u : Fin (N + 1) → ℝ) :
    eaN4FaceFluxLiteral ξ vFace dx dt f u =
      let u1 := alwN4SolDerivs ξ dx dt f u 1
      let u2 := alwN4SolDerivs ξ dx dt f u 2
      let u3 := alwN4SolDerivs ξ dx dt f u 3
      let u4 := alwN4SolDerivs ξ dx dt f u 4
      let uFace := vFace ⬝ᵥ u
      let uP := vFace ⬝ᵥ (u + u1 + (1 / (2! : ℝ)) • u2 + (1 / (3! : ℝ)) • u3 +
        (1 / (4! : ℝ)) • u4)
      let uM := vFace ⬝ᵥ (u - u1 + (1 / (2! : ℝ)) • u2 - (1 / (3! : ℝ)) • u3 +
        (1 / (4! : ℝ)) • u4)
      let uP2 := vFace ⬝ᵥ (u + (2 : ℝ) • u1 + (2 ^ 2 / (2! : ℝ)) • u2 +
        (2 ^ 3 / (3! : ℝ)) • u3 + (2 ^ 3 / (3! : ℝ)) • u3)
      let uM2 := vFace ⬝ᵥ (u - (2 : ℝ) • u1 + (2 ^ 2 / (2! : ℝ)) • u2 -
        (2 ^ 3 / (3! : ℝ)) • u3 + (2 ^ 3 / (3! : ℝ)) • u3)
      f uFace + (1 / 2 : ℝ) * ((1 / 12 : ℝ) * (-f uP2 + 8 * f uP - 8 * f uM + f uM2)) +
        (1 / 6 : ℝ) * ((1 / 12 : ℝ) * (-f uP2 + 16 * f uP - 30 * f uFace + 16 * f uM - f uM2)) +
        (1 / 24 : ℝ) * ((1 / 2 : ℝ) * (f uP2 - 2 * f uP + 2 * f uM - f uM2)) +
        (1 / 120 : ℝ) * (f uP2 - 4 * f uP + 6 * f uFace - 4 * f uM + f uM2) := rfl

@[grind =]
theorem eaN4FaceFluxLiteral_apply {N : ℕ} (ξ vFace : Fin (N + 1) → ℝ) (dx dt : ℝ)
    (f : ℝ → ℝ) (u : Fin (N + 1) → ℝ) :
    eaN4FaceFluxLiteral ξ vFace dx dt f u =
      let uP := vFace ⬝ᵥ (u + alwN4SolDerivs ξ dx dt f u 1 +
        (1 / (2! : ℝ)) • alwN4SolDerivs ξ dx dt f u 2 +
        (1 / (3! : ℝ)) • alwN4SolDerivs ξ dx dt f u 3 +
        (1 / (4! : ℝ)) • alwN4SolDerivs ξ dx dt f u 4)
      let uM := vFace ⬝ᵥ (u - alwN4SolDerivs ξ dx dt f u 1 +
        (1 / (2! : ℝ)) • alwN4SolDerivs ξ dx dt f u 2 -
        (1 / (3! : ℝ)) • alwN4SolDerivs ξ dx dt f u 3 +
        (1 / (4! : ℝ)) • alwN4SolDerivs ξ dx dt f u 4)
      let uP2 := vFace ⬝ᵥ (u + (2 : ℝ) • alwN4SolDerivs ξ dx dt f u 1 +
        (2 ^ 2 / (2! : ℝ)) • alwN4SolDerivs ξ dx dt f u 2 +
        (2 ^ 3 / (3! : ℝ)) • alwN4SolDerivs ξ dx dt f u 3 +
        (2 ^ 3 / (3! : ℝ)) • alwN4SolDerivs ξ dx dt f u 3)
      let uM2 := vFace ⬝ᵥ (u - (2 : ℝ) • alwN4SolDerivs ξ dx dt f u 1 +
        (2 ^ 2 / (2! : ℝ)) • alwN4SolDerivs ξ dx dt f u 2 -
        (2 ^ 3 / (3! : ℝ)) • alwN4SolDerivs ξ dx dt f u 3 +
        (2 ^ 3 / (3! : ℝ)) • alwN4SolDerivs ξ dx dt f u 3)
      f (vFace ⬝ᵥ u) +
        (1 / 2 : ℝ) * ((1 / 12 : ℝ) * (-f uP2 + 8 * f uP - 8 * f uM + f uM2)) +
        (1 / 6 : ℝ) *
          ((1 / 12 : ℝ) * (-f uP2 + 16 * f uP - 30 * f (vFace ⬝ᵥ u) + 16 * f uM - f uM2)) +
        (1 / 24 : ℝ) * ((1 / 2 : ℝ) * (f uP2 - 2 * f uP + 2 * f uM - f uM2)) +
        (1 / 120 : ℝ) * (f uP2 - 4 * f uP + 6 * f (vFace ⬝ᵥ u) - 4 * f uM + f uM2) := rfl

private lemma dotProduct_vandermondeLeft_gll {M : ℕ} (v : Fin (M + 1) → ℝ) :
    vandermondeLeft (Quadrature.gaussLobattoUnitNodes M) ⬝ᵥ v = v 0 := by
  rw [dotProduct_vandermondeLeft_eq_nodalReconstruct, ← Quadrature.gaussLobattoUnitNodes_zero M]
  exact Lagrange.nodalReconstruct_node (Quadrature.injective_gaussLobattoUnitNodes M) v 0

private lemma dotProduct_vandermondeRight_gll {M : ℕ} (hM : 1 ≤ M) (v : Fin (M + 1) → ℝ) :
    vandermondeRight (Quadrature.gaussLobattoUnitNodes M) ⬝ᵥ v = v (Fin.last M) := by
  rw [dotProduct_vandermondeRight_eq_nodalReconstruct, ← Quadrature.gaussLobattoUnitNodes_last hM]
  exact Lagrange.nodalReconstruct_node (Quadrature.injective_gaussLobattoUnitNodes M) v
    (Fin.last M)

private lemma eaN1FaceFlux_eq_aeFaceFlux_of_eval {N : ℕ} {ξ vFace : Fin (N + 1) → ℝ}
    {i₀ : Fin (N + 1)} (hv : ∀ w : Fin (N + 1) → ℝ, vFace ⬝ᵥ w = w i₀)
    (dx dt : ℝ) (f : ℝ → ℝ) (u : Fin (N + 1) → ℝ) :
    eaN1FaceFlux ξ vFace dx dt f u = aeFaceFlux vFace (alwN1TimeAvgFlux ξ dx dt f u) := by
  rw [eaN1FaceFlux_apply, aeFaceFlux_apply]
  simp_rw [hv]
  rw [alwN1TimeAvgFlux_apply, alwN1FluxDerivs_apply, alwN1FluxDerivs_apply]
  simp only [alwF1Order2_def, Pi.add_apply, Pi.sub_apply]

/-- On `2`-point Gauss–Lobatto–Legendre nodes (`N = 1`), `eaN1FaceFlux` equals `aeFaceFlux` on
both left and right faces for arbitrary flux `f`. -/
theorem eaN1FaceFlux_gll_eq_aeFaceFlux (dx dt : ℝ) (f : ℝ → ℝ) (u : Fin 2 → ℝ) :
    let ξ := Quadrature.gaussLobattoUnitNodes 1
    eaN1FaceFlux ξ (vandermondeLeft ξ) dx dt f u =
        aeFaceFlux (vandermondeLeft ξ) (alwN1TimeAvgFlux ξ dx dt f u) ∧
      eaN1FaceFlux ξ (vandermondeRight ξ) dx dt f u =
        aeFaceFlux (vandermondeRight ξ) (alwN1TimeAvgFlux ξ dx dt f u) :=
  ⟨eaN1FaceFlux_eq_aeFaceFlux_of_eval dotProduct_vandermondeLeft_gll dx dt f u,
    eaN1FaceFlux_eq_aeFaceFlux_of_eval (dotProduct_vandermondeRight_gll le_rfl) dx dt f u⟩

/-- Counterexample to Remark 3 at `N = 2` on `3`-point Gauss–Lobatto–Legendre nodes: for Burgers'
flux `f(v) = v^2 / 2`, `dx = 1`, `dt = 1`, and `u j = 1 - ξ j`, `eaN2FaceFlux` and `aeFaceFlux`
disagree on the left face (`eaN2FaceFlux - aeFaceFlux = 1 / 2 ≠ 0`) despite zero interpolation
error, because **EA** reuses
$u_\alpha^\pm = u_\alpha \pm u_\alpha^{(1)} + \frac{1}{2} u_\alpha^{(2)}$ inside
$f_\alpha^{(1)}$. -/
theorem eaN2FaceFlux_gll2_burgers_ne_aeFaceFlux :
    let ξ := Quadrature.gaussLobattoUnitNodes 2
    let f : ℝ → ℝ := fun v ↦ v ^ 2 / 2
    let u : Fin 3 → ℝ := fun i ↦ 1 - ξ i
    eaN2FaceFlux ξ (vandermondeLeft ξ) 1 1 f u -
        aeFaceFlux (vandermondeLeft ξ) (alwN2TimeAvgFlux ξ 1 1 f u) = 1 / 2 ∧
      eaN2FaceFlux ξ (vandermondeLeft ξ) 1 1 f u ≠
        aeFaceFlux (vandermondeLeft ξ) (alwN2TimeAvgFlux ξ 1 1 f u) := by
  intro ξ f u
  have hξ : Function.Injective ξ := Quadrature.injective_gaussLobattoUnitNodes 2
  have hp_f : (Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X) ^ 2 : ℝ[X]).natDegree ≤ 2 :=
    (Polynomial.natDegree_C_mul_le _ _).trans
      ((Polynomial.natDegree_pow_le).trans (by
        have hsub : (1 - Polynomial.X : ℝ[X]).natDegree ≤ 1 :=
          (Polynomial.natDegree_sub_le _ _).trans (by simp)
        omega))
  have hp_f1 : ((1 - Polynomial.X) ^ 2 : ℝ[X]).natDegree ≤ 2 :=
    (Polynomial.natDegree_pow_le).trans (by
      have hsub : (1 - Polynomial.X : ℝ[X]).natDegree ≤ 1 :=
        (Polynomial.natDegree_sub_le _ _).trans (by simp)
      omega)
  have hfu : (fun j ↦ f (u j)) = fun j ↦
      (Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X) ^ 2).eval (ξ j) := by
    ext j
    simp only [f, u, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
    ring
  have hD1 : Lagrange.derivMatrix ξ *ᵥ (fun j ↦ f (u j)) = fun i ↦ -(1 - ξ i) := by
    rw [hfu, Lagrange.derivMatrix_mulVec_poly (M := 2) hξ hp_f]
    ext i
    simp [Polynomial.derivative_pow, Polynomial.derivative_sub, Polynomial.derivative_one,
      Polynomial.derivative_X]
  have hu1 : alwN2SolDerivs ξ 1 1 f u 1 = fun i ↦ 1 - ξ i := by
    ext i; rw [alwN2SolDerivs_apply]; dsimp only; rw [alwStepU_apply, hD1]; ring
  have hstep1 : alwStepU ξ 1 1 (fun j ↦ f (u j)) = fun i ↦ 1 - ξ i := hu1
  have hf1 : (fun j ↦ alwF1Order2 f (u j) (alwStepU ξ 1 1 (fun j ↦ f (u j)) j)) =
      fun j ↦ ((1 - Polynomial.X) ^ 2 : ℝ[X]).eval (ξ j) := by
    ext j
    rw [hstep1, alwF1Order2_def]
    simp only [f, u, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_X]
    ring
  have hD2 : Lagrange.derivMatrix ξ *ᵥ
        (fun j ↦ alwF1Order2 f (u j) (alwStepU ξ 1 1 (fun j ↦ f (u j)) j)) =
      fun i ↦ -2 * (1 - ξ i) := by
    rw [hf1, Lagrange.derivMatrix_mulVec_poly (M := 2) hξ hp_f1]
    ext i
    simp [Polynomial.derivative_pow, Polynomial.derivative_sub, Polynomial.derivative_one,
      Polynomial.derivative_X]
  have hu2 : alwN2SolDerivs ξ 1 1 f u 2 = fun i ↦ 2 * (1 - ξ i) := by
    ext i; rw [alwN2SolDerivs_apply]; dsimp only; rw [alwStepU_apply, hD2]; ring
  have hu1' : alwN2SolDerivs (Quadrature.gaussLobattoUnitNodes 2) 1 1 f u 1 =
      fun i ↦ 1 - Quadrature.gaussLobattoUnitNodes 2 i := hu1
  have hu2' : alwN2SolDerivs (Quadrature.gaussLobattoUnitNodes 2) 1 1 f u 2 =
      fun i ↦ 2 * (1 - Quadrature.gaussLobattoUnitNodes 2 i) := hu2
  have hξ0 : ξ 0 = 0 := Quadrature.gaussLobattoUnitNodes_zero 2
  have hdiff : eaN2FaceFlux ξ (vandermondeLeft ξ) 1 1 f u -
      aeFaceFlux (vandermondeLeft ξ) (alwN2TimeAvgFlux ξ 1 1 f u) = 1 / 2 := by
    rw [eaN2FaceFlux_apply, aeFaceFlux_apply]
    dsimp only [ξ]
    simp_rw [dotProduct_vandermondeLeft_gll]
    rw [alwN2TimeAvgFlux_apply, alwN2FluxDerivs_apply, alwN2FluxDerivs_apply,
      alwN2FluxDerivs_apply, hu1', hu2']
    simp only [alwF1Order2_def, alwF2Order2_def, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, f, u, hξ0, Quadrature.gaussLobattoUnitNodes_zero]
    norm_num
  exact ⟨hdiff, fun h ↦ by linarith⟩

/-- For linear flux `f(u) = a * u`, `eaN1FaceFlux` equals `aeFaceFlux` for arbitrary nodes `ξ`
and face extrapolation vector `vFace`. -/
theorem eaN1FaceFlux_linear_eq_aeFaceFlux {N : ℕ} (ξ vFace : Fin (N + 1) → ℝ)
    (dx dt a : ℝ) (u : Fin (N + 1) → ℝ) :
    eaN1FaceFlux ξ vFace dx dt (fun v ↦ a * v) u =
      aeFaceFlux vFace (alwN1TimeAvgFlux ξ dx dt (fun v ↦ a * v) u) := by
  rw [eaN1FaceFlux_apply, aeFaceFlux_apply, alwN1TimeAvgFlux_linear, alwN1TimeAvgSol_def]
  simp only [dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  ring

/-- For linear flux `f(u) = a * u`, `eaN2FaceFlux` equals `aeFaceFlux` for arbitrary nodes `ξ`
and face extrapolation vector `vFace`. -/
theorem eaN2FaceFlux_linear_eq_aeFaceFlux {N : ℕ} (ξ vFace : Fin (N + 1) → ℝ)
    (dx dt a : ℝ) (u : Fin (N + 1) → ℝ) :
    eaN2FaceFlux ξ vFace dx dt (fun v ↦ a * v) u =
      aeFaceFlux vFace (alwN2TimeAvgFlux ξ dx dt (fun v ↦ a * v) u) := by
  rw [eaN2FaceFlux_apply, aeFaceFlux_apply, alwN2TimeAvgFlux_linear, alwN2TimeAvgSol_def]
  simp only [dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  ring

/-- For linear flux `f(u) = a * u`, `eaN3FaceFlux` equals `aeFaceFlux` for arbitrary nodes `ξ`
and face extrapolation vector `vFace`. -/
theorem eaN3FaceFlux_linear_eq_aeFaceFlux {N : ℕ} (ξ vFace : Fin (N + 1) → ℝ)
    (dx dt a : ℝ) (u : Fin (N + 1) → ℝ) :
    eaN3FaceFlux ξ vFace dx dt (fun v ↦ a * v) u =
      aeFaceFlux vFace (alwN3TimeAvgFlux ξ dx dt (fun v ↦ a * v) u) := by
  rw [eaN3FaceFlux_apply, aeFaceFlux_apply, alwN3TimeAvgFlux_linear, alwN3TimeAvgSol_def]
  simp only [dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  norm_num [Nat.factorial]; ring

/-- For linear flux `f(u) = a * u`, `eaN4FaceFlux` equals `aeFaceFlux` for arbitrary nodes `ξ`
and face extrapolation vector `vFace`. -/
theorem eaN4FaceFlux_linear_eq_aeFaceFlux {N : ℕ} (ξ vFace : Fin (N + 1) → ℝ)
    (dx dt a : ℝ) (u : Fin (N + 1) → ℝ) :
    eaN4FaceFlux ξ vFace dx dt (fun v ↦ a * v) u =
      aeFaceFlux vFace (alwN4TimeAvgFlux ξ dx dt (fun v ↦ a * v) u) := by
  rw [eaN4FaceFlux_apply, aeFaceFlux_apply, alwN4TimeAvgFlux_linear, alwN4TimeAvgSol_def]
  simp only [dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  norm_num [Nat.factorial]; ring

/-- Concrete separation between **AE** and **EA** for nonlinear Burgers flux `f(u) = u^2 / 2` on
`2`-point Gauss–Legendre nodes (`N = 1`, `dx = 1`, `dt = 1`, `u = ![0, 1]`): on the left face,
`eaN1FaceFlux - aeFaceFlux = 1 / 4 ≠ 0`. -/
theorem eaN1FaceFlux_gl1_burgers_ne_aeFaceFlux :
    let ξ := Quadrature.gaussLegendreUnitNodes 1
    let f : ℝ → ℝ := fun v ↦ v ^ 2 / 2
    let u : Fin 2 → ℝ := ![0, 1]
    eaN1FaceFlux ξ (vandermondeLeft ξ) 1 1 f u -
        aeFaceFlux (vandermondeLeft ξ) (alwN1TimeAvgFlux ξ 1 1 f u) = 1 / 4 ∧
      eaN1FaceFlux ξ (vandermondeLeft ξ) 1 1 f u ≠
        aeFaceFlux (vandermondeLeft ξ) (alwN1TimeAvgFlux ξ 1 1 f u) := by
  intro ξ f u
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hξ : Function.Injective ξ := Quadrature.injective_gaussLegendreUnitNodes 1
  have hξ0 : ξ 0 = (Real.sqrt 3 - 1) / (2 * Real.sqrt 3) :=
    Quadrature.gaussLegendreUnitNodes_one_zero
  have hξ1 : ξ 1 = (Real.sqrt 3 + 1) / (2 * Real.sqrt 3) :=
    Quadrature.gaussLegendreUnitNodes_one_one
  have hv0 : vandermondeLeft ξ 0 = (Real.sqrt 3 + 1) / 2 := by
    have he : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    rw [vandermondeLeft_apply, Lagrange.basis, he, Finset.prod_singleton, Lagrange.basisDivisor]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
      hξ0, hξ1]
    field_simp [hs3_pos.ne']; ring
  have hv1 : vandermondeLeft ξ 1 = -(Real.sqrt 3 - 1) / 2 := by
    have he : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    rw [vandermondeLeft_apply, Lagrange.basis, he, Finset.prod_singleton, Lagrange.basisDivisor]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
      hξ0, hξ1]
    field_simp [hs3_pos.ne']; ring
  have hp_deg : (Polynomial.C (Real.sqrt 3 / 2) * (Polynomial.X - Polynomial.C (ξ 0))).natDegree ≤
      1 :=
    (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  have hf_eq : (fun j : Fin 2 ↦ f (u j)) = fun j ↦
      (Polynomial.C (Real.sqrt 3 / 2) * (Polynomial.X - Polynomial.C (ξ 0))).eval (ξ j) := by
    ext j; fin_cases j
    · simp [f, u]
    · have hj1 : (⟨1, by omega⟩ : Fin 2) = 1 := rfl
      rw [hj1]
      simp only [f, u, Matrix.cons_val_one, Matrix.cons_val_zero, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X, hξ0, hξ1]
      field_simp [hs3_pos.ne']; ring
  have hD : Lagrange.derivMatrix ξ *ᵥ (fun j ↦ f (u j)) = fun _ ↦ Real.sqrt 3 / 2 := by
    rw [hf_eq, Lagrange.derivMatrix_mulVec_poly (M := 1) hξ hp_deg]
    ext i
    simp [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C]
  have hu1 : alwN1SolDerivs ξ 1 1 f u 1 = fun _ ↦ -(Real.sqrt 3 / 2) := by
    ext i; rw [alwN1SolDerivs_apply]; dsimp only; rw [alwStepU_apply, hD]; ring
  have hsum_dot : ∀ w : Fin 2 → ℝ, vandermondeLeft ξ ⬝ᵥ w =
      ((Real.sqrt 3 + 1) / 2) * w 0 + (-(Real.sqrt 3 - 1) / 2) * w 1 := fun w ↦ by
    rw [dotProduct, Fin.sum_univ_two, hv0, hv1]
  have hdiff : eaN1FaceFlux ξ (vandermondeLeft ξ) 1 1 f u -
      aeFaceFlux (vandermondeLeft ξ) (alwN1TimeAvgFlux ξ 1 1 f u) = 1 / 4 := by
    rw [eaN1FaceFlux_apply, aeFaceFlux_apply, alwN1TimeAvgFlux_def]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, alwN1FluxDerivs_apply,
      alwF1Order2_def, hu1, hsum_dot, f, u, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hs3_pos.ne']
    nlinarith [hsq]
  exact ⟨hdiff, fun h ↦ by linarith⟩

private lemma gll4_cubic_alwN4SolDerivs :
    let ξ := Quadrature.gaussLobattoUnitNodes 4
    let u : Fin 5 → ℝ := fun i ↦ (ξ i) ^ 3
    alwN4SolDerivs ξ 1 1 id u 1 = (fun i ↦ -3 * (ξ i) ^ 2) ∧
      alwN4SolDerivs ξ 1 1 id u 2 = (fun i ↦ 6 * ξ i) ∧
      alwN4SolDerivs ξ 1 1 id u 3 = (fun _ ↦ -6) ∧
      alwN4SolDerivs ξ 1 1 id u 4 = 0 := by
  intro ξ u
  have hξ : Function.Injective ξ := Quadrature.injective_gaussLobattoUnitNodes 4
  have hp3 : (Polynomial.X ^ 3 : ℝ[X]).natDegree ≤ 4 := by simp
  have hp2 : (-Polynomial.C (3 : ℝ) * Polynomial.X ^ 2 : ℝ[X]).natDegree ≤ 4 :=
    (Polynomial.natDegree_mul_le).trans (by simp)
  have hp1 : (Polynomial.C (6 : ℝ) * Polynomial.X : ℝ[X]).natDegree ≤ 4 :=
    (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  have hD1 : Lagrange.derivMatrix ξ *ᵥ u = fun i ↦ 3 * (ξ i) ^ 2 := by
    have hm := Lagrange.derivMatrix_mulVec_poly (M := 4) hξ hp3
    simpa [u] using hm.trans (by ext i; norm_num)
  have hu1 : (-(1 : ℝ) • Lagrange.derivMatrix ξ) *ᵥ u = fun i ↦ -3 * (ξ i) ^ 2 := by
    ext i; rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, hD1]; ring
  have hu2 : (-(1 : ℝ) • Lagrange.derivMatrix ξ) ^ 2 *ᵥ u = fun i ↦ 6 * ξ i := by
    rw [sq, ← Matrix.mulVec_mulVec, hu1, Matrix.smul_mulVec]
    have hm := Lagrange.derivMatrix_mulVec_poly (M := 4) hξ hp2
    have heq : (fun j ↦ (-Polynomial.C (3 : ℝ) * Polynomial.X ^ 2).eval (ξ j)) =
        fun i ↦ -3 * (ξ i) ^ 2 := by ext i; simp
    rw [← heq, hm]; ext i; simp; ring
  have hu3 : (-(1 : ℝ) • Lagrange.derivMatrix ξ) ^ 3 *ᵥ u = fun _ ↦ -6 := by
    rw [pow_succ', ← Matrix.mulVec_mulVec, hu2, Matrix.smul_mulVec]
    have hm := Lagrange.derivMatrix_mulVec_poly (M := 4) hξ hp1
    have heq : (fun j ↦ (Polynomial.C (6 : ℝ) * Polynomial.X).eval (ξ j)) =
        fun i ↦ 6 * ξ i := by ext i; simp
    rw [← heq, hm]; ext i; simp
  have hu4 : (-(1 : ℝ) • Lagrange.derivMatrix ξ) ^ 4 *ᵥ u = 0 := by
    rw [pow_succ', ← Matrix.mulVec_mulVec, hu3, Matrix.smul_mulVec,
      Lagrange.derivMatrix_mulVec_const hξ (-6), smul_zero]
  obtain ⟨h1, h2, h3, h4⟩ := alwN4SolDerivs_linear ξ 1 1 1 u
  have hid : (fun v : ℝ ↦ v) = id := rfl
  simp only [one_mul, div_one] at h1 h2 h3 h4
  rw [hid] at h1 h2 h3 h4
  exact ⟨h1.trans hu1, h2.trans hu2, h3.trans hu3, h4.trans hu4⟩

/-- Counterexample to the literal `paper.tex` line 578 `N = 4` EA formula: on `5`-point
Gauss–Lobatto–Legendre nodes with linear flux `f = id`, `dx = 1`, `dt = 1`, and cubic nodal
profile `u i = (ξ i)^3`, `eaN4FaceFluxLiteral` equals `-29 / 180` whereas `aeFaceFlux` equals
`-1 / 4` at the left face. -/
theorem eaN4FaceFluxLiteral_ne_aeFaceFlux_gll_linear :
    let ξ := Quadrature.gaussLobattoUnitNodes 4
    let u : Fin 5 → ℝ := fun i ↦ (ξ i) ^ 3
    eaN4FaceFluxLiteral ξ (vandermondeLeft ξ) 1 1 id u ≠
      aeFaceFlux (vandermondeLeft ξ) (alwN4TimeAvgFlux ξ 1 1 id u) := by
  intro ξ u
  obtain ⟨hu1, hu2, hu3, hu4⟩ := gll4_cubic_alwN4SolDerivs
  have hlhs : eaN4FaceFluxLiteral ξ (vandermondeLeft ξ) 1 1 id u = -(29 : ℝ) / 180 := by
    rw [eaN4FaceFluxLiteral_apply, hu1, hu2, hu3, hu4]
    dsimp only [ξ, u]
    simp only [dotProduct_add, dotProduct_sub, dotProduct_smul, dotProduct_zero, smul_eq_mul,
      dotProduct_vandermondeLeft_gll, Quadrature.gaussLobattoUnitNodes_zero]
    norm_num [Nat.factorial]
  have hrhs : aeFaceFlux (vandermondeLeft ξ) (alwN4TimeAvgFlux ξ 1 1 id u) = -(1 : ℝ) / 4 := by
    have hlin := eaN4FaceFlux_linear_eq_aeFaceFlux ξ (vandermondeLeft ξ) 1 1 1 u
    have hid : (fun v : ℝ ↦ 1 * v) = id := funext fun v ↦ one_mul v
    rw [hid] at hlin
    rw [← hlin, eaN4FaceFlux_apply, hu1, hu2, hu3, hu4]
    dsimp only [ξ, u]
    simp only [dotProduct_add, dotProduct_sub, dotProduct_smul, dotProduct_zero, smul_eq_mul,
      dotProduct_vandermondeLeft_gll, Quadrature.gaussLobattoUnitNodes_zero]
    norm_num [Nat.factorial]
  rw [hlhs, hrhs]; norm_num

/-- Repaired `N = 4` EA face-flux agreement witness on the exact same `5`-point GLL cubic
profile (`u i = (ξ i)^3`, `f = id`, `dx = 1`, `dt = 1`): `eaN4FaceFlux` and `aeFaceFlux` both
equal `-1 / 4` at the left face. -/
theorem eaN4FaceFlux_eq_aeFaceFlux_gll_linear_witness :
    let ξ := Quadrature.gaussLobattoUnitNodes 4
    let u : Fin 5 → ℝ := fun i ↦ (ξ i) ^ 3
    eaN4FaceFlux ξ (vandermondeLeft ξ) 1 1 id u = -(1 : ℝ) / 4 ∧
      aeFaceFlux (vandermondeLeft ξ) (alwN4TimeAvgFlux ξ 1 1 id u) = -(1 : ℝ) / 4 := by
  intro ξ u
  obtain ⟨hu1, hu2, hu3, hu4⟩ := gll4_cubic_alwN4SolDerivs
  have hlin := eaN4FaceFlux_linear_eq_aeFaceFlux ξ (vandermondeLeft ξ) 1 1 1 u
  have hid : (fun v : ℝ ↦ 1 * v) = id := funext fun v ↦ one_mul v
  rw [hid] at hlin
  have hlhs : eaN4FaceFlux ξ (vandermondeLeft ξ) 1 1 id u = -(1 : ℝ) / 4 := by
    rw [eaN4FaceFlux_apply, hu1, hu2, hu3, hu4]
    dsimp only [ξ, u]
    simp only [dotProduct_add, dotProduct_sub, dotProduct_smul, dotProduct_zero, smul_eq_mul,
      dotProduct_vandermondeLeft_gll, Quadrature.gaussLobattoUnitNodes_zero]
    norm_num [Nat.factorial]
  exact ⟨hlhs, hlin ▸ hlhs⟩

end AEEAFaceFlux

end Papers.arxiv_2207_02954
