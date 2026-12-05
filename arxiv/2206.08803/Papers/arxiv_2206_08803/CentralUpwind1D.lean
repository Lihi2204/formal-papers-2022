module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alina Chertock, Shaoshuai Chu, Michael
   Herty, Alexander Kurganov, Maria Lukacova-Medvidova, "Local Characteristic Decomposition
   Based Central-Upwind Scheme", arXiv:2206.08803, https://arxiv.org/abs/2206.08803, DOI:
   https://doi.org/10.1016/j.jcp.2022.111718. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.HyperbolicGTV.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2206_08803.MinmodReconstruction
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# 1-D Central-Upwind Scheme and 1-D LCD-Based Central-Upwind Scheme

Formalization of the 1-D second-order semi-discrete central-upwind (CU) scheme (Section 2), its
characteristic-basis diffusion decomposition, and the new 1-D local characteristic decomposition
(LCD) central-upwind scheme (Section 3) from Chertock, Chu, Herty, Kurganov, and
Lukáčová-Medviďová (`arXiv:2206.08803`).

## Main declarations

- `Papers.arxiv_2206_08803.jacobianMatrix`,
  `Papers.arxiv_2206_08803.jacobianMatrix_eq_of_hasFDerivAt`,
  `Papers.arxiv_2206_08803.jacobianMatrix_mulVec`: Jacobian matrix
  $A(\mathbf{U}) = \frac{\partial \mathbf{F}}{\partial \mathbf{U}}(\mathbf{U})$ delegating to
  `TauCeti.PDE.HyperbolicGTV.jacobianMatrix`, characterization from `HasFDerivAt`, and exactness
  on linear fluxes.
- `Papers.arxiv_2206_08803.oneSidedSpeeds1D`, `Papers.arxiv_2206_08803.cuFlux1D`,
  `Papers.arxiv_2206_08803.semiDiscreteRhs1D`: one-sided local propagation speeds, original 1-D
  CU numerical flux (delegating to `NumericalAnalysis.FiniteVolume.hllStarFlux`), and
  semi-discrete conservation-law ODE right-hand side (delegating to
  `NumericalAnalysis.FiniteVolume.cuSemiDiscreteRhs`).
- `Papers.arxiv_2206_08803.cuCoeffTriple`, `Papers.arxiv_2206_08803.cuDiffusion1D`,
  `Papers.arxiv_2206_08803.cuFlux1D_eq_centered_add_cuDiffusion1D`: characteristic-basis
  decomposition of the original CU flux into centered average plus numerical diffusion.
- `Papers.arxiv_2206_08803.charSpeedPlus1D`, `Papers.arxiv_2206_08803.charSpeedMinus1D`,
  `Papers.arxiv_2206_08803.lcdCoeffTriple`, `Papers.arxiv_2206_08803.lcdDiffusion1D`,
  `Papers.arxiv_2206_08803.lcdFlux1D`, `Papers.arxiv_2206_08803.lcdSemiDiscreteRhs1D`,
  `Papers.arxiv_2206_08803.shuOsherRK3_lcdSemiDiscreteRhs1D_sum_eq`: the new 1-D LCD-based CU
  numerical diffusion, numerical flux, and semi-discrete scheme, along with consistency, discrete
  conservation (both semi-discrete and 3-stage 3rd-order SSP-RK3), and reduction to `cuFlux1D`
  under uniform wave speeds.
- `Papers.arxiv_2206_08803.charSpeedPlus1D_last_eq_oneSidedSpeeds1D_fst`,
  `Papers.arxiv_2206_08803.charSpeedMinus1D_zero_eq_oneSidedSpeeds1D_snd`,
  `Papers.arxiv_2206_08803.charSpeedPlus1D_le_oneSidedSpeeds1D_fst`,
  `Papers.arxiv_2206_08803.oneSidedSpeeds1D_snd_le_charSpeedMinus1D`,
  `Papers.arxiv_2206_08803.lcdCoeffTriple_bounds`,
  `Papers.arxiv_2206_08803.cuCoeffTriple_jump_le_lcdCoeffTriple_jump`: comparison between
  characteristic wave speeds $(\lambda^\pm_i)_{j+1/2}$ and one-sided propagation speeds
  $a^\pm_{j+1/2}$ under ordered eigenvalues $\lambda_1 \le \dots \le \lambda_d$, convex weight
  bounds on $(P^{\mathrm{LCD}}_i, M^{\mathrm{LCD}}_i, Q^{\mathrm{LCD}}_i)$, and jump-dissipation
  comparison $Q_{j+1/2} \le (Q^{\mathrm{LCD}}_i)_{j+1/2} \le 0$.

## Source correspondence

- `Chertock-Chu-Herty-Kurganov-Lukacova.tex`:
  - Eqs. `(2.2)`–`(2.4)` & line `314`: `semiDiscreteRhs1D`, `cuFlux1D`, `oneSidedSpeeds1D`,
    `shuOsherRK3_lcdSemiDiscreteRhs1D_sum_eq`.
  - Eqs. `(3.1)`–`(3.4)`: `cuCoeffTriple`, `cuDiffusion1D`,
    `cuFlux1D_eq_centered_add_cuDiffusion1D`.
  - Eqs. `(3.5)`–`(3.8)`: `lcdSemiDiscreteRhs1D`, `lcdFlux1D`, `lcdDiffusion1D`, `lcdCoeffTriple`,
    `charSpeedPlus1D`, `charSpeedMinus1D`, `charSpeedPlus1D_last_eq_oneSidedSpeeds1D_fst`,
    `charSpeedMinus1D_zero_eq_oneSidedSpeeds1D_snd`, `charSpeedPlus1D_le_oneSidedSpeeds1D_fst`,
    `oneSidedSpeeds1D_snd_le_charSpeedMinus1D`, `lcdCoeffTriple_bounds`,
    `cuCoeffTriple_jump_le_lcdCoeffTriple_jump`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2206_08803

open NumericalAnalysis.FiniteVolume

section Jacobian

/-- Jacobian matrix $A(\mathbf{U}) = \frac{\partial \mathbf{F}}{\partial \mathbf{U}}(\mathbf{U})$
of a flux map $\mathbf{F} : (\mathrm{Fin}\,d \to \mathbb{R}) \to (\mathrm{Fin}\,d \to \mathbb{R})$,
delegating to `TauCeti.PDE.HyperbolicGTV.jacobianMatrix`. -/
public noncomputable abbrev jacobianMatrix {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ))
    (U : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  PaperLib.Analysis.PDE.HyperbolicGTV.jacobianMatrix F U

theorem jacobianMatrix_def {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ)) (U : Fin d → ℝ) :
    jacobianMatrix F U = Matrix.of fun i j ↦ fderiv ℝ (fun V ↦ F V i) U (Pi.single j 1) :=
  PaperLib.Analysis.PDE.HyperbolicGTV.jacobianMatrix_def F U

theorem jacobianMatrix_apply {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ)) (U : Fin d → ℝ)
    (i j : Fin d) : jacobianMatrix F U i j = fderiv ℝ (fun V ↦ F V i) U (Pi.single j 1) :=
  PaperLib.Analysis.PDE.HyperbolicGTV.jacobianMatrix_apply F U i j

/-- When $\mathbf{F}$ has Fréchet derivative $F'$ at $\mathbf{U}$, its Jacobian matrix has
$(i, j)$ entry $(F' \mathbf{e}_j)_i$. -/
theorem jacobianMatrix_eq_of_hasFDerivAt {d : ℕ} {F : (Fin d → ℝ) → (Fin d → ℝ)}
    {F' : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {U : Fin d → ℝ} (hF : HasFDerivAt F F' U) :
    jacobianMatrix F U = Matrix.of fun i j ↦ F' (Pi.single j 1) i := by
  ext i j
  have hi : HasFDerivAt (fun V : Fin d → ℝ ↦ F V i)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).comp F') U :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).hasFDerivAt.comp U hF
  rw [jacobianMatrix_apply, hi.fderiv]
  rfl

/-- The Fréchet Jacobian matrix of a linear flux $\mathbf{U} \mapsto A\mathbf{U}$ equals $A$. -/
theorem jacobianMatrix_mulVec {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (U : Fin d → ℝ) :
    jacobianMatrix (fun V ↦ A.mulVec V) U = A := by
  have hrow : ∀ i : Fin d,
      HasFDerivAt (fun V : Fin d → ℝ ↦ ∑ k : Fin d, A i k * V k)
        (∑ k : Fin d, A i k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) k) U := by
    intro i
    have hsum := HasFDerivAt.sum (u := Finset.univ)
      (A := fun k (V : Fin d → ℝ) ↦ A i k * V k)
      (A' := fun k ↦ A i k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) k)
      fun k _ ↦ (hasFDerivAt_apply k U).const_mul (A i k)
    have heq : (∑ k : Fin d, fun V : Fin d → ℝ ↦ A i k * V k) =
        fun V : Fin d → ℝ ↦ ∑ k : Fin d, A i k * V k := by
      ext V; exact Finset.sum_apply V Finset.univ _
    rwa [heq] at hsum
  have hpi : HasFDerivAt (fun V : Fin d → ℝ ↦ A.mulVec V)
      (ContinuousLinearMap.pi fun i ↦
        ∑ k : Fin d, A i k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) k) U :=
    hasFDerivAt_pi.mpr hrow
  rw [jacobianMatrix_eq_of_hasFDerivAt hpi]
  ext i j
  simp [ContinuousLinearMap.pi_apply, sum_apply, Pi.single_apply]

end Jacobian

section OriginalCentralUpwind1D

/-- One-sided local propagation speeds $(a^+_{j+1/2}, a^-_{j+1/2})$ estimated from the smallest and
largest Jacobian eigenvalues at the left and right reconstructed interface states. -/
noncomputable def oneSidedSpeeds1D (lamMinL lamMaxL lamMinR lamMaxR : ℝ) : ℝ × ℝ :=
  (max lamMaxL (max lamMaxR 0), min lamMinL (min lamMinR 0))

theorem oneSidedSpeeds1D_def (lamMinL lamMaxL lamMinR lamMaxR : ℝ) :
    oneSidedSpeeds1D lamMinL lamMaxL lamMinR lamMaxR =
      (max lamMaxL (max lamMaxR 0), min lamMinL (min lamMinR 0)) := rfl

/-- Nonnegativity of the right-going local propagation speed $a^+_{j+1/2} \ge 0$. -/
theorem oneSidedSpeeds1D_fst_nonneg (lamMinL lamMaxL lamMinR lamMaxR : ℝ) :
    0 ≤ (oneSidedSpeeds1D lamMinL lamMaxL lamMinR lamMaxR).1 :=
  (le_max_right _ 0).trans (le_max_right _ _)

/-- Nonpositivity of the left-going local propagation speed $a^-_{j+1/2} \le 0$. -/
theorem oneSidedSpeeds1D_snd_nonpos (lamMinL lamMaxL lamMinR lamMaxR : ℝ) :
    (oneSidedSpeeds1D lamMinL lamMaxL lamMinR lamMaxR).2 ≤ 0 :=
  (min_le_right _ _).trans (min_le_right _ 0)

/-- Ordering $a^-_{j+1/2} \le a^+_{j+1/2}$ of the one-sided local propagation speeds. -/
theorem oneSidedSpeeds1D_snd_le_fst (lamMinL lamMaxL lamMinR lamMaxR : ℝ) :
    (oneSidedSpeeds1D lamMinL lamMaxL lamMinR lamMaxR).2 ≤
      (oneSidedSpeeds1D lamMinL lamMaxL lamMinR lamMaxR).1 :=
  (oneSidedSpeeds1D_snd_nonpos lamMinL lamMaxL lamMinR lamMaxR).trans
    (oneSidedSpeeds1D_fst_nonneg lamMinL lamMaxL lamMinR lamMaxR)

/-- Original 1-D central-upwind numerical flux
$\bm{\mathcal{F}}_{j+1/2} = \frac{a^+_{j+1/2}\mathbf{F}(\mathbf{U}^-_{j+1/2}) -
a^-_{j+1/2}\mathbf{F}(\mathbf{U}^+_{j+1/2})}{a^+_{j+1/2} - a^-_{j+1/2}} +
\frac{a^+_{j+1/2} a^-_{j+1/2}}{a^+_{j+1/2} - a^-_{j+1/2}}
(\mathbf{U}^+_{j+1/2} - \mathbf{U}^-_{j+1/2})$, delegating to
`NumericalAnalysis.FiniteVolume.hllStarFlux`. -/
noncomputable def cuFlux1D {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ))
    (aPlus aMinus : ℝ) (uMinus uPlus : Fin d → ℝ) : Fin d → ℝ :=
  hllStarFlux aMinus aPlus uMinus uPlus (F uMinus) (F uPlus)

theorem cuFlux1D_def {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ))
    (aPlus aMinus : ℝ) (uMinus uPlus : Fin d → ℝ) :
    cuFlux1D F aPlus aMinus uMinus uPlus =
      (aPlus / (aPlus - aMinus)) • F uMinus - (aMinus / (aPlus - aMinus)) • F uPlus +
        ((aPlus * aMinus) / (aPlus - aMinus)) • (uPlus - uMinus) := by
  rw [cuFlux1D, hllStarFlux_def, smul_add, smul_sub, smul_smul, smul_smul, smul_smul,
    div_eq_inv_mul, div_eq_inv_mul, div_eq_inv_mul, mul_comm aMinus aPlus]

/-- Consistency of `cuFlux1D`: when $\mathbf{U}^- = \mathbf{U}^+ = \mathbf{U}$ and
$a^+ - a^- \neq 0$, the central-upwind numerical flux reduces to $\mathbf{F}(\mathbf{U})$. -/
theorem cuFlux1D_self {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ))
    {aPlus aMinus : ℝ} (hden : aPlus - aMinus ≠ 0) (U : Fin d → ℝ) :
    cuFlux1D F aPlus aMinus U U = F U :=
  hllStarFlux_self (sub_ne_zero.mp hden).symm U (F U)

/-- Semi-discrete 1-D finite-volume conservation-law right-hand side
$-\frac{\bm{\mathcal{F}}_{j+1/2} - \bm{\mathcal{F}}_{j-1/2}}{\Delta x}$, delegating to
`NumericalAnalysis.FiniteVolume.cuSemiDiscreteRhs`. -/
noncomputable def semiDiscreteRhs1D {d : ℕ} (dx : ℝ) (numFlux : ℤ → (Fin d → ℝ)) (j : ℤ) :
    Fin d → ℝ :=
  cuSemiDiscreteRhs dx numFlux j

theorem semiDiscreteRhs1D_def {d : ℕ} (dx : ℝ) (numFlux : ℤ → (Fin d → ℝ)) (j : ℤ) :
    semiDiscreteRhs1D dx numFlux j = -(dx⁻¹ • (numFlux j - numFlux (j - 1))) := by
  rw [semiDiscreteRhs1D, cuSemiDiscreteRhs_def, one_div, neg_smul]

/-- Forward-Euler time stepping of `semiDiscreteRhs1D` coincides with
`NumericalAnalysis.FiniteVolume.conservativeUpdate`. -/
theorem add_smul_semiDiscreteRhs1D_eq_conservativeUpdate {d : ℕ} (dt dx : ℝ)
    (Ubar numFlux : ℤ → (Fin d → ℝ)) (j : ℤ) :
    Ubar j + dt • semiDiscreteRhs1D dx numFlux j = conservativeUpdate dt dx Ubar numFlux j := by
  rw [semiDiscreteRhs1D_def, conservativeUpdate_def, smul_neg, ← sub_eq_add_neg, smul_smul,
    div_eq_mul_inv]

/-- Discrete conservation of `semiDiscreteRhs1D` over any finite integer interval $[j_-, j_+]$. -/
theorem sum_Icc_semiDiscreteRhs1D {d : ℕ} (dx : ℝ) (numFlux : ℤ → (Fin d → ℝ))
    {jMin jMax : ℤ} (h : jMin ≤ jMax) :
    ∑ j ∈ Finset.Icc jMin jMax, semiDiscreteRhs1D dx numFlux j =
      -(dx⁻¹ • (numFlux jMax - numFlux (jMin - 1))) := by
  rw [show semiDiscreteRhs1D dx numFlux = cuSemiDiscreteRhs dx numFlux from rfl,
    sum_Icc_cuSemiDiscreteRhs dx numFlux h, one_div, neg_smul]

end OriginalCentralUpwind1D

section FluxDecomposition1D

/-- Constant diagonal entry triple $\frac{1}{a^+ - a^-}(a^+, -a^-, a^+ a^-)$ entering the
characteristic-basis decomposition of the original central-upwind numerical diffusion. -/
noncomputable def cuCoeffTriple (aPlus aMinus : ℝ) : ℝ × ℝ × ℝ :=
  (aPlus / (aPlus - aMinus), -aMinus / (aPlus - aMinus), (aPlus * aMinus) / (aPlus - aMinus))

theorem cuCoeffTriple_def (aPlus aMinus : ℝ) :
    cuCoeffTriple aPlus aMinus =
      (aPlus / (aPlus - aMinus), -aMinus / (aPlus - aMinus),
        (aPlus * aMinus) / (aPlus - aMinus)) := rfl

/-- Characteristic-basis representation of the original 1-D central-upwind numerical diffusion
$\mathbf{D}_{j+1/2}$ using diagonal matrices $P_{j+1/2}, M_{j+1/2}, Q_{j+1/2}$ with constant
diagonal entries `cuCoeffTriple aPlus aMinus`. -/
noncomputable def cuDiffusion1D {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ))
    (R Rinv : Matrix (Fin d) (Fin d) ℝ) (aPlus aMinus : ℝ)
    (uCellL uCellR uMinus uPlus gammaMinus gammaPlus : Fin d → ℝ) : Fin d → ℝ :=
  let c := cuCoeffTriple aPlus aMinus
  let P : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal (fun _ ↦ c.1)
  let M : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal (fun _ ↦ c.2.1)
  let Q : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal (fun _ ↦ c.2.2)
  let fAvg := (1 / 2 : ℝ) • (F uCellL + F uCellR)
  (R * P * Rinv).mulVec (F uMinus - fAvg) +
    (R * M * Rinv).mulVec (F uPlus - fAvg) +
    (R * Q).mulVec (gammaPlus - gammaMinus)

theorem cuDiffusion1D_def {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ))
    (R Rinv : Matrix (Fin d) (Fin d) ℝ) (aPlus aMinus : ℝ)
    (uCellL uCellR uMinus uPlus gammaMinus gammaPlus : Fin d → ℝ) :
    cuDiffusion1D F R Rinv aPlus aMinus uCellL uCellR uMinus uPlus gammaMinus gammaPlus =
      let c := cuCoeffTriple aPlus aMinus
      let P : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal (fun _ ↦ c.1)
      let M : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal (fun _ ↦ c.2.1)
      let Q : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal (fun _ ↦ c.2.2)
      let fAvg := (1 / 2 : ℝ) • (F uCellL + F uCellR)
      (R * P * Rinv).mulVec (F uMinus - fAvg) +
        (R * M * Rinv).mulVec (F uPlus - fAvg) +
        (R * Q).mulVec (gammaPlus - gammaMinus) := rfl

/-- Equivalence of the original central-upwind numerical flux `cuFlux1D` with the centered flux
average plus characteristic-basis diffusion `cuDiffusion1D` whenever $R R^{-1} = I$,
$a^+ - a^- \neq 0$, and $\mathbf{U}^+ - \mathbf{U}^- = R(\bm{\Gamma}^+ - \bm{\Gamma}^-)$. -/
theorem cuFlux1D_eq_centered_add_cuDiffusion1D {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ))
    {R Rinv : Matrix (Fin d) (Fin d) ℝ} (hInv : R * Rinv = 1)
    {aPlus aMinus : ℝ} (hden : aPlus - aMinus ≠ 0)
    (uCellL uCellR uMinus uPlus gammaMinus gammaPlus : Fin d → ℝ)
    (hJump : uPlus - uMinus = R.mulVec (gammaPlus - gammaMinus)) :
    (1 / 2 : ℝ) • (F uCellL + F uCellR) +
      cuDiffusion1D F R Rinv aPlus aMinus uCellL uCellR uMinus uPlus gammaMinus gammaPlus =
      cuFlux1D F aPlus aMinus uMinus uPlus := by
  have hdiag : ∀ α : ℝ,
      (R * Matrix.diagonal (fun _ : Fin d ↦ α) * Rinv) = α • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    intro α
    have hsmul : Matrix.diagonal (fun _ : Fin d ↦ α) = α • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
    rw [hsmul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hInv]
  have hRQ : ∀ (α : ℝ) (v : Fin d → ℝ),
      (R * Matrix.diagonal (fun _ : Fin d ↦ α)).mulVec v = α • R.mulVec v := by
    intro α v
    have hsmul : Matrix.diagonal (fun _ : Fin d ↦ α) = α • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
    rw [hsmul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mulVec]
  dsimp only [cuDiffusion1D, cuCoeffTriple]
  rw [hdiag, hdiag, hRQ, ← hJump, cuFlux1D_def]
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp [hden]
  ring

end FluxDecomposition1D

section LcdCentralUpwind1D

/-- Right-going characteristic wave speed
$(\lambda^+_i)_{j+1/2} = \max\{\lambda_i(A(\mathbf{U}^-_{j+1/2})),\,
\lambda_i(A(\mathbf{U}^+_{j+1/2})),\, 0\}$. -/
noncomputable def charSpeedPlus1D (lamL lamR : ℝ) : ℝ :=
  max lamL (max lamR 0)

/-- Left-going characteristic wave speed
$(\lambda^-_i)_{j+1/2} = \min\{\lambda_i(A(\mathbf{U}^-_{j+1/2})),\,
\lambda_i(A(\mathbf{U}^+_{j+1/2})),\, 0\}$. -/
noncomputable def charSpeedMinus1D (lamL lamR : ℝ) : ℝ :=
  min lamL (min lamR 0)

theorem charSpeedPlus1D_def (lamL lamR : ℝ) :
    charSpeedPlus1D lamL lamR = max lamL (max lamR 0) := rfl

theorem charSpeedMinus1D_def (lamL lamR : ℝ) :
    charSpeedMinus1D lamL lamR = min lamL (min lamR 0) := rfl

theorem charSpeedPlus1D_nonneg (lamL lamR : ℝ) : 0 ≤ charSpeedPlus1D lamL lamR :=
  (le_max_right _ 0).trans (le_max_right _ _)

theorem charSpeedMinus1D_nonpos (lamL lamR : ℝ) : charSpeedMinus1D lamL lamR ≤ 0 :=
  (min_le_right _ _).trans (min_le_right _ 0)

/-- Characteristic-wise diagonal diffusion coefficient triple
$((P^{\mathrm{LCD}}_i)_{j+1/2}, (M^{\mathrm{LCD}}_i)_{j+1/2}, (Q^{\mathrm{LCD}}_i)_{j+1/2})$
with desingularization threshold $\varepsilon$. -/
noncomputable def lcdCoeffTriple (eps lamPlus lamMinus : ℝ) : ℝ × ℝ × ℝ :=
  if eps < lamPlus - lamMinus then
    (lamPlus / (lamPlus - lamMinus), -lamMinus / (lamPlus - lamMinus),
      (lamPlus * lamMinus) / (lamPlus - lamMinus))
  else
    (0, 0, 0)

theorem lcdCoeffTriple_def (eps lamPlus lamMinus : ℝ) :
    lcdCoeffTriple eps lamPlus lamMinus =
      if eps < lamPlus - lamMinus then
        (lamPlus / (lamPlus - lamMinus), -lamMinus / (lamPlus - lamMinus),
          (lamPlus * lamMinus) / (lamPlus - lamMinus))
      else
        (0, 0, 0) := rfl

/-- For ordered eigenvalues $\lambda_0 \le \dots \le \lambda_n$, the largest right-going
characteristic wave speed $\lambda^+_n$ equals the right-going one-sided speed $a^+$. -/
theorem charSpeedPlus1D_last_eq_oneSidedSpeeds1D_fst {n : ℕ} (lamL lamR : Fin (n + 1) → ℝ) :
    charSpeedPlus1D (lamL (Fin.last n)) (lamR (Fin.last n)) =
      (oneSidedSpeeds1D (lamL 0) (lamL (Fin.last n)) (lamR 0) (lamR (Fin.last n))).1 := rfl

/-- For ordered eigenvalues $\lambda_0 \le \dots \le \lambda_n$, the smallest left-going
characteristic wave speed $\lambda^-_0$ equals the left-going one-sided speed $a^-$. -/
theorem charSpeedMinus1D_zero_eq_oneSidedSpeeds1D_snd {n : ℕ} (lamL lamR : Fin (n + 1) → ℝ) :
    charSpeedMinus1D (lamL 0) (lamR 0) =
      (oneSidedSpeeds1D (lamL 0) (lamL (Fin.last n)) (lamR 0) (lamR (Fin.last n))).2 := rfl

/-- When the left and right eigenvalue families are monotonically ordered, every right-going
characteristic wave speed $\lambda^+_i$ is bounded above by $a^+$. -/
theorem charSpeedPlus1D_le_oneSidedSpeeds1D_fst {n : ℕ} {lamL lamR : Fin (n + 1) → ℝ}
    (hL : Monotone lamL) (hR : Monotone lamR) (i : Fin (n + 1)) :
    charSpeedPlus1D (lamL i) (lamR i) ≤
      (oneSidedSpeeds1D (lamL 0) (lamL (Fin.last n)) (lamR 0) (lamR (Fin.last n))).1 :=
  max_le_max (hL (Fin.le_last i)) (max_le_max (hR (Fin.le_last i)) le_rfl)

/-- When the left and right eigenvalue families are monotonically ordered, every left-going
characteristic wave speed $\lambda^-_i$ is bounded below by $a^-$. -/
theorem oneSidedSpeeds1D_snd_le_charSpeedMinus1D {n : ℕ} {lamL lamR : Fin (n + 1) → ℝ}
    (hL : Monotone lamL) (hR : Monotone lamR) (i : Fin (n + 1)) :
    (oneSidedSpeeds1D (lamL 0) (lamL (Fin.last n)) (lamR 0) (lamR (Fin.last n))).2 ≤
      charSpeedMinus1D (lamL i) (lamR i) :=
  min_le_min (hL (Fin.zero_le i)) (min_le_min (hR (Fin.zero_le i)) le_rfl)

/-- Above the desingularization threshold $\varepsilon < \lambda^+ - \lambda^-$ with
$\lambda^- \le 0 \le \lambda^+$, the LCD diffusion weights satisfy $P^{\mathrm{LCD}} \ge 0$,
$M^{\mathrm{LCD}} \ge 0$, $P^{\mathrm{LCD}} + M^{\mathrm{LCD}} = 1$, and
$Q^{\mathrm{LCD}} \le 0$. -/
theorem lcdCoeffTriple_bounds {eps lamPlus lamMinus : ℝ} (heps : 0 ≤ eps)
    (hgt : eps < lamPlus - lamMinus) (hp : 0 ≤ lamPlus) (hm : lamMinus ≤ 0) :
    0 ≤ (lcdCoeffTriple eps lamPlus lamMinus).1 ∧
      0 ≤ (lcdCoeffTriple eps lamPlus lamMinus).2.1 ∧
      (lcdCoeffTriple eps lamPlus lamMinus).1 + (lcdCoeffTriple eps lamPlus lamMinus).2.1 = 1 ∧
      (lcdCoeffTriple eps lamPlus lamMinus).2.2 ≤ 0 := by
  have hpos : 0 < lamPlus - lamMinus := lt_of_le_of_lt heps hgt
  rw [lcdCoeffTriple_def, ite_eq_left_iff.mpr fun h ↦ (h hgt).elim]
  refine ⟨div_nonneg hp hpos.le, div_nonneg (neg_nonneg.mpr hm) hpos.le, ?_,
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hp hm) hpos.le⟩
  rw [← add_div, ← sub_eq_add_neg, div_self (ne_of_gt hpos)]

/-- For ordered wave-speed bounds $a^- \le \lambda^- \le 0 \le \lambda^+ \le a^+$, the LCD jump
dissipation coefficient $Q^{\mathrm{LCD}}$ is bounded between the original CU coefficient $Q$ and
$0$, i.e., $Q \le Q^{\mathrm{LCD}} \le 0$. -/
theorem cuCoeffTriple_jump_le_lcdCoeffTriple_jump {eps aMinus lamMinus lamPlus aPlus : ℝ}
    (heps : 0 ≤ eps) (haM : aMinus ≤ lamMinus) (hm : lamMinus ≤ 0) (hp : 0 ≤ lamPlus)
    (haP : lamPlus ≤ aPlus) :
    (cuCoeffTriple aPlus aMinus).2.2 ≤ (lcdCoeffTriple eps lamPlus lamMinus).2.2 ∧
      (lcdCoeffTriple eps lamPlus lamMinus).2.2 ≤ 0 := by
  have ha_neg : aMinus ≤ 0 := haM.trans hm
  have ha_pos : 0 ≤ aPlus := hp.trans haP
  have hcu_nonpos : (cuCoeffTriple aPlus aMinus).2.2 ≤ 0 := by
    rw [cuCoeffTriple_def]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos ha_pos ha_neg)
      (by linarith)
  by_cases hgt : eps < lamPlus - lamMinus
  · refine ⟨?_, (lcdCoeffTriple_bounds heps hgt hp hm).2.2.2⟩
    have hdenL : 0 < lamPlus - lamMinus := lt_of_le_of_lt heps hgt
    have hdenA : 0 < aPlus - aMinus := lt_of_lt_of_le hdenL (by linarith)
    rw [cuCoeffTriple_def, lcdCoeffTriple_def, ite_eq_left_iff.mpr fun h ↦ (h hgt).elim,
      div_le_div_iff₀ hdenA hdenL]
    have hdiff :
        (lamPlus * lamMinus) * (aPlus - aMinus) - (aPlus * aMinus) * (lamPlus - lamMinus) =
          (aPlus - lamPlus) * lamMinus ^ 2 + (lamMinus - aMinus) * lamPlus ^ 2 +
            (aPlus - lamPlus) * (lamMinus - aMinus) * (lamPlus - lamMinus) := by
      ring
    have hnonneg :
        0 ≤ (aPlus - lamPlus) * lamMinus ^ 2 + (lamMinus - aMinus) * lamPlus ^ 2 +
          (aPlus - lamPlus) * (lamMinus - aMinus) * (lamPlus - lamMinus) := by
      have h1 : 0 ≤ aPlus - lamPlus := sub_nonneg.mpr haP
      have h2 : 0 ≤ lamMinus - aMinus := sub_nonneg.mpr haM
      have h3 : 0 ≤ lamPlus - lamMinus := hdenL.le
      positivity
    linarith
  · rw [lcdCoeffTriple_def, ite_eq_right_iff.mpr fun h ↦ (hgt h).elim]
    exact ⟨hcu_nonpos, le_rfl⟩

/-- Diagonal matrix $P^{\mathrm{LCD}}_{j+1/2}$ of right-going characteristic diffusion weights. -/
noncomputable def lcdDiagP {d : ℕ} (eps : ℝ) (lamPlus lamMinus : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal fun i ↦ (lcdCoeffTriple eps (lamPlus i) (lamMinus i)).1

theorem lcdDiagP_def {d : ℕ} (eps : ℝ) (lamPlus lamMinus : Fin d → ℝ) :
    lcdDiagP eps lamPlus lamMinus =
      Matrix.diagonal fun i ↦ (lcdCoeffTriple eps (lamPlus i) (lamMinus i)).1 := rfl

/-- Diagonal matrix $M^{\mathrm{LCD}}_{j+1/2}$ of left-going characteristic diffusion weights. -/
noncomputable def lcdDiagM {d : ℕ} (eps : ℝ) (lamPlus lamMinus : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal fun i ↦ (lcdCoeffTriple eps (lamPlus i) (lamMinus i)).2.1

theorem lcdDiagM_def {d : ℕ} (eps : ℝ) (lamPlus lamMinus : Fin d → ℝ) :
    lcdDiagM eps lamPlus lamMinus =
      Matrix.diagonal fun i ↦ (lcdCoeffTriple eps (lamPlus i) (lamMinus i)).2.1 := rfl

/-- Diagonal matrix $Q^{\mathrm{LCD}}_{j+1/2}$ of characteristic jump dissipation weights. -/
noncomputable def lcdDiagQ {d : ℕ} (eps : ℝ) (lamPlus lamMinus : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal fun i ↦ (lcdCoeffTriple eps (lamPlus i) (lamMinus i)).2.2

theorem lcdDiagQ_def {d : ℕ} (eps : ℝ) (lamPlus lamMinus : Fin d → ℝ) :
    lcdDiagQ eps lamPlus lamMinus =
      Matrix.diagonal fun i ↦ (lcdCoeffTriple eps (lamPlus i) (lamMinus i)).2.2 := rfl

/-- 1-D LCD numerical diffusion term
$\mathbf{D}^{\mathrm{LCD}}_{j+1/2} = R_{j+1/2} P^{\mathrm{LCD}}_{j+1/2} R^{-1}_{j+1/2}
[\mathbf{F}^-_{j+1/2} - \frac{\mathbf{F}_j + \mathbf{F}_{j+1}}{2}] +
R_{j+1/2} M^{\mathrm{LCD}}_{j+1/2} R^{-1}_{j+1/2}
[\mathbf{F}^+_{j+1/2} - \frac{\mathbf{F}_j + \mathbf{F}_{j+1}}{2}] +
R_{j+1/2} Q^{\mathrm{LCD}}_{j+1/2}(\bm{\Gamma}^+_{j+1/2} - \bm{\Gamma}^-_{j+1/2})$. -/
noncomputable def lcdDiffusion1D {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ))
    (R Rinv : Matrix (Fin d) (Fin d) ℝ) (eps : ℝ) (lamPlus lamMinus : Fin d → ℝ)
    (uCellL uCellR uMinus uPlus gammaMinus gammaPlus : Fin d → ℝ) : Fin d → ℝ :=
  let P := lcdDiagP eps lamPlus lamMinus
  let M := lcdDiagM eps lamPlus lamMinus
  let Q := lcdDiagQ eps lamPlus lamMinus
  let fAvg := (1 / 2 : ℝ) • (F uCellL + F uCellR)
  (R * P * Rinv).mulVec (F uMinus - fAvg) +
    (R * M * Rinv).mulVec (F uPlus - fAvg) +
    (R * Q).mulVec (gammaPlus - gammaMinus)

theorem lcdDiffusion1D_def {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ))
    (R Rinv : Matrix (Fin d) (Fin d) ℝ) (eps : ℝ) (lamPlus lamMinus : Fin d → ℝ)
    (uCellL uCellR uMinus uPlus gammaMinus gammaPlus : Fin d → ℝ) :
    lcdDiffusion1D F R Rinv eps lamPlus lamMinus uCellL uCellR uMinus uPlus gammaMinus gammaPlus =
      let P := lcdDiagP eps lamPlus lamMinus
      let M := lcdDiagM eps lamPlus lamMinus
      let Q := lcdDiagQ eps lamPlus lamMinus
      let fAvg := (1 / 2 : ℝ) • (F uCellL + F uCellR)
      (R * P * Rinv).mulVec (F uMinus - fAvg) +
        (R * M * Rinv).mulVec (F uPlus - fAvg) +
        (R * Q).mulVec (gammaPlus - gammaMinus) := rfl

/-- 1-D LCD-based central-upwind numerical flux
$\bm{\mathcal{F}}^{\mathrm{LCD}}_{j+1/2} = \frac{\mathbf{F}_j + \mathbf{F}_{j+1}}{2} +
\mathbf{D}^{\mathrm{LCD}}_{j+1/2}$. -/
noncomputable def lcdFlux1D {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ))
    (R Rinv : Matrix (Fin d) (Fin d) ℝ) (eps : ℝ) (lamPlus lamMinus : Fin d → ℝ)
    (uCellL uCellR uMinus uPlus gammaMinus gammaPlus : Fin d → ℝ) : Fin d → ℝ :=
  (1 / 2 : ℝ) • (F uCellL + F uCellR) +
    lcdDiffusion1D F R Rinv eps lamPlus lamMinus uCellL uCellR uMinus uPlus gammaMinus gammaPlus

theorem lcdFlux1D_def {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ))
    (R Rinv : Matrix (Fin d) (Fin d) ℝ) (eps : ℝ) (lamPlus lamMinus : Fin d → ℝ)
    (uCellL uCellR uMinus uPlus gammaMinus gammaPlus : Fin d → ℝ) :
    lcdFlux1D F R Rinv eps lamPlus lamMinus uCellL uCellR uMinus uPlus gammaMinus gammaPlus =
      (1 / 2 : ℝ) • (F uCellL + F uCellR) +
        lcdDiffusion1D F R Rinv eps lamPlus lamMinus uCellL uCellR uMinus uPlus
          gammaMinus gammaPlus := rfl

/-- Vanishing of `lcdDiffusion1D` on a uniform state $\mathbf{U}$. -/
theorem lcdDiffusion1D_const {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ))
    (R Rinv : Matrix (Fin d) (Fin d) ℝ) (eps : ℝ) (lamPlus lamMinus : Fin d → ℝ)
    (U : Fin d → ℝ) (gamma : Fin d → ℝ) :
    lcdDiffusion1D F R Rinv eps lamPlus lamMinus U U U U gamma gamma = 0 := by
  have havg : (1 / 2 : ℝ) • (F U + F U) = F U := by
    rw [← two_smul ℝ (F U), smul_smul]; norm_num
  dsimp only [lcdDiffusion1D]
  rw [havg]
  simp

/-- Consistency of `lcdFlux1D`: on a uniform state $\mathbf{U}$,
$\bm{\mathcal{F}}^{\mathrm{LCD}}_{j+1/2} = \mathbf{F}(\mathbf{U})$. -/
theorem lcdFlux1D_const {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ))
    (R Rinv : Matrix (Fin d) (Fin d) ℝ) (eps : ℝ) (lamPlus lamMinus : Fin d → ℝ)
    (U : Fin d → ℝ) (gamma : Fin d → ℝ) :
    lcdFlux1D F R Rinv eps lamPlus lamMinus U U U U gamma gamma = F U := by
  rw [lcdFlux1D_def, lcdDiffusion1D_const, add_zero, ← two_smul ℝ (F U), smul_smul]
  norm_num

/-- When all characteristic speeds share identical bounds $(a^+, a^-)$ with
$\varepsilon < a^+ - a^-$, $a^+ - a^- \neq 0$, and $R R^{-1} = I$, `lcdFlux1D` reduces to
`cuFlux1D`. -/
theorem lcdFlux1D_eq_cuFlux1D_of_uniform_speeds {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ))
    {R Rinv : Matrix (Fin d) (Fin d) ℝ} (hInv : R * Rinv = 1)
    {eps aPlus aMinus : ℝ} (heps : eps < aPlus - aMinus) (hden : aPlus - aMinus ≠ 0)
    (uCellL uCellR uMinus uPlus gammaMinus gammaPlus : Fin d → ℝ)
    (hJump : uPlus - uMinus = R.mulVec (gammaPlus - gammaMinus)) :
    lcdFlux1D F R Rinv eps (fun _ ↦ aPlus) (fun _ ↦ aMinus)
        uCellL uCellR uMinus uPlus gammaMinus gammaPlus =
      cuFlux1D F aPlus aMinus uMinus uPlus := by
  have hP : lcdDiagP eps (fun _ : Fin d ↦ aPlus) (fun _ : Fin d ↦ aMinus) =
      Matrix.diagonal (fun _ ↦ (cuCoeffTriple aPlus aMinus).1) := by
    ext i j; simp [lcdDiagP, lcdCoeffTriple, cuCoeffTriple, heps]
  have hM : lcdDiagM eps (fun _ : Fin d ↦ aPlus) (fun _ : Fin d ↦ aMinus) =
      Matrix.diagonal (fun _ ↦ (cuCoeffTriple aPlus aMinus).2.1) := by
    ext i j; simp [lcdDiagM, lcdCoeffTriple, cuCoeffTriple, heps]
  have hQ : lcdDiagQ eps (fun _ : Fin d ↦ aPlus) (fun _ : Fin d ↦ aMinus) =
      Matrix.diagonal (fun _ ↦ (cuCoeffTriple aPlus aMinus).2.2) := by
    ext i j; simp [lcdDiagQ, lcdCoeffTriple, cuCoeffTriple, heps]
  rw [lcdFlux1D_def, lcdDiffusion1D, hP, hM, hQ]
  exact cuFlux1D_eq_centered_add_cuDiffusion1D F hInv hden
    uCellL uCellR uMinus uPlus gammaMinus gammaPlus hJump

/-- Semi-discrete 1-D LCD-based central-upwind scheme right-hand side
$-\frac{\bm{\mathcal{F}}^{\mathrm{LCD}}_{j+1/2} -
\bm{\mathcal{F}}^{\mathrm{LCD}}_{j-1/2}}{\Delta x}$. -/
noncomputable def lcdSemiDiscreteRhs1D {d : ℕ} (dx : ℝ) (lcdFlux : ℤ → (Fin d → ℝ)) (j : ℤ) :
    Fin d → ℝ :=
  semiDiscreteRhs1D dx lcdFlux j

theorem lcdSemiDiscreteRhs1D_def {d : ℕ} (dx : ℝ) (lcdFlux : ℤ → (Fin d → ℝ)) (j : ℤ) :
    lcdSemiDiscreteRhs1D dx lcdFlux j = -(dx⁻¹ • (lcdFlux j - lcdFlux (j - 1))) :=
  semiDiscreteRhs1D_def dx lcdFlux j

/-- Discrete conservation of the 1-D LCD-based central-upwind scheme over $[j_-, j_+]$. -/
theorem sum_Icc_lcdSemiDiscreteRhs1D {d : ℕ} (dx : ℝ) (lcdFlux : ℤ → (Fin d → ℝ))
    {jMin jMax : ℤ} (h : jMin ≤ jMax) :
    ∑ j ∈ Finset.Icc jMin jMax, lcdSemiDiscreteRhs1D dx lcdFlux j =
      -(dx⁻¹ • (lcdFlux jMax - lcdFlux (jMin - 1))) :=
  sum_Icc_semiDiscreteRhs1D dx lcdFlux h

/-- Exact discrete conservation of the 3-stage 3rd-order SSP Runge–Kutta time integration
applied to the 1-D LCD-based central-upwind semi-discrete scheme `lcdSemiDiscreteRhs1D` over
$[j_-, j_+]$ whenever outgoing and incoming boundary fluxes match at each stage ($k = 0, 1, 2$). -/
theorem shuOsherRK3_lcdSemiDiscreteRhs1D_sum_eq {d : ℕ} (dx dt : ℝ)
    (fluxOp : (ℤ → (Fin d → ℝ)) → ℤ → (Fin d → ℝ)) (u₀ : ℤ → (Fin d → ℝ))
    {jMin jMax : ℤ} (h : jMin ≤ jMax)
    (hflux : ∀ k < 3,
      fluxOp (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (fun u ↦ lcdSemiDiscreteRhs1D dx (fluxOp u)) dt u₀ k) jMax =
      fluxOp (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (fun u ↦ lcdSemiDiscreteRhs1D dx (fluxOp u)) dt u₀ k) (jMin - 1)) :
    ∑ j ∈ Finset.Icc jMin jMax,
      shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (fun u ↦ lcdSemiDiscreteRhs1D dx (fluxOp u)) dt u₀ 3 j =
      ∑ j ∈ Finset.Icc jMin jMax, u₀ j :=
  shuOsherRK3_cuSemiDiscrete_sum_eq dx dt fluxOp u₀ h hflux

end LcdCentralUpwind1D

end Papers.arxiv_2206_08803
