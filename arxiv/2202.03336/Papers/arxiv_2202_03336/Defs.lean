module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Sinan Ozkan, İbrahim Adalar, "Inverse
   nodal problems for Sturm-Liouville equation with nonlocal boundary conditions",
   arXiv:2202.03336, https://arxiv.org/abs/2202.03336, DOI:
   https://doi.org/10.1016/j.jmaa.2022.126904. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.ODE.SturmAsymptotics.FundSol
public import PaperLib.Analysis.ODE.SturmAsymptotics.SpectralCount

import Mathlib.Analysis.Normed.Field.Basic

/-!
# Problem Setup, Boundary Functionals, Eigenpairs, and Nodal Zeros (`arXiv:2202.03336`)

This module formalizes the setup of the nonlocal Bitsadze–Samarskii Sturm–Liouville boundary
value problem (Equations (1)–(3), (6), and (12)) from `main.tex`
(`arXiv:2202.03336`) on `[0, 1]`, built directly on the canonical fundamental solutions
`ODE.sturmCos`, `ODE.sturmSin`, `ODE.sturmCosDeriv`, `ODE.sturmSinDeriv`, and the Northcott
modulus-ordered zero sequence `Complex.modulusOrderedZeroSeq`.

## Main declarations

* `Papers.arxiv_2202_03336.IsSturmEqOn`: second-order equation `-y'' + q(x) y = λ y` on `[0, 1]`.
* `Papers.arxiv_2202_03336.bdryLeftFinite`, `Papers.arxiv_2202_03336.bdryLeftDirichlet`,
  `Papers.arxiv_2202_03336.bdryRightFinite`, `Papers.arxiv_2202_03336.bdryRightDirichlet`,
  `Papers.arxiv_2202_03336.bdryLeft`, `Papers.arxiv_2202_03336.bdryRight`: left and right
  Bitsadze–Samarskii / Dirichlet boundary functionals for `h, H ∈ WithTop ℝ`.
* `Papers.arxiv_2202_03336.IsEigenpairOf`, `Papers.arxiv_2202_03336.IsEigenpair`:
  eigenvalue/eigenfunction predicate on `[0, 1]`.
* `Papers.arxiv_2202_03336.charFunOf`, `Papers.arxiv_2202_03336.charFun`: characteristic
  function `Δ(λ)` (Equation (6)), its entirety, conjugation symmetry, and exact equivalence
  `IsEigenpair ↔ charFun = 0`.
* `Papers.arxiv_2202_03336.eigenvalSeq`: Northcott modulus-ordered eigenvalue sequence `{λ_n}`.
* `Papers.arxiv_2202_03336.eigenfnOf`, `Papers.arxiv_2202_03336.eigenfn`,
  `Papers.arxiv_2202_03336.eigenfnDeriv`: canonical eigenfunction candidate `φ(x, λ)` (Equation
  (12)) and its derivative, ODE and boundary satisfaction, and realness on real `λ`.
* `Papers.arxiv_2202_03336.reflectedPot`, `Papers.arxiv_2202_03336.sturmHalfInt_reflectedPot`,
  `Papers.arxiv_2202_03336.eq_mul_sturmSin_reflectedPot`: reflected potential `t ↦ q (1 - t)` and
  exact representation of solutions vanishing at `x = 1`.
* `Papers.arxiv_2202_03336.nodalZeroSeq`: canonical strictly increasing sequence of `n` interior
  nodal zeros of `φ(·, λ_n)` in `(0, 1)`.

## Source correspondence

* `main.tex` (`arXiv:2202.03336`), Section 1 Eqs. (1)–(3) and
  Section 2 Eqs. (6), (12).

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology

namespace Papers.arxiv_2202_03336

/-! ### Sturm–Liouville ODE and Boundary Functionals -/

section ProblemSetup

/-- Second-order Sturm–Liouville equation `-y'' + q(x) y = λ y` on `[0, 1]`, phrased as the
first-order `HasDerivWithinAt` system `(y, y')` on `Icc (0 : ℝ) 1`. -/
def IsSturmEqOn (q : ℝ → ℝ) (lam : ℂ) (y y' : ℝ → ℂ) : Prop :=
  (∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt y (y' x) (Icc 0 1) x) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt y' (((q x : ℂ) - lam) * y x) (Icc 0 1) x)

/-- Definitional unfolding of `IsSturmEqOn`. -/
theorem isSturmEqOn_def (q : ℝ → ℝ) (lam : ℂ) (y y' : ℝ → ℂ) :
    IsSturmEqOn q lam y y' =
      ((∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt y (y' x) (Icc 0 1) x) ∧
        (∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt y' (((q x : ℂ) - lam) * y x) (Icc 0 1) x)) :=
  rfl

/-- Characterization of `IsSturmEqOn`. -/
@[simp, grind =]
theorem isSturmEqOn_iff {q : ℝ → ℝ} {lam : ℂ} {y y' : ℝ → ℂ} :
    IsSturmEqOn q lam y y' ↔
      (∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt y (y' x) (Icc 0 1) x) ∧
        (∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt y' (((q x : ℂ) - lam) * y x) (Icc 0 1) x) :=
  Iff.rfl

/-- Canonical fundamental cosine solution `ODE.sturmCos` satisfies `IsSturmEqOn`. -/
theorem isSturmEqOn_sturmCos {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1)) (lam : ℂ) :
    IsSturmEqOn q lam (fun x ↦ ODE.sturmCos q x lam) (fun x ↦ ODE.sturmCosDeriv q x lam) :=
  ⟨fun x _ ↦ ODE.hasDerivWithinAt_sturmCos hq x lam,
   fun _ hx ↦ ODE.hasDerivWithinAt_sturmCosDeriv hq hx lam⟩

/-- Canonical fundamental sine solution `ODE.sturmSin` satisfies `IsSturmEqOn`. -/
theorem isSturmEqOn_sturmSin {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1)) (lam : ℂ) :
    IsSturmEqOn q lam (fun x ↦ ODE.sturmSin q x lam) (fun x ↦ ODE.sturmSinDeriv q x lam) :=
  ⟨fun x _ ↦ ODE.hasDerivWithinAt_sturmSin hq x lam,
   fun _ hx ↦ ODE.hasDerivWithinAt_sturmSinDeriv hq hx lam⟩

/-- Linear combination of `IsSturmEqOn` solutions satisfies `IsSturmEqOn`. -/
theorem isSturmEqOn_linear_comb {q : ℝ → ℝ} {lam a b : ℂ} {y₁ y₁' y₂ y₂' : ℝ → ℂ}
    (h₁ : IsSturmEqOn q lam y₁ y₁') (h₂ : IsSturmEqOn q lam y₂ y₂') :
    IsSturmEqOn q lam (fun x ↦ a * y₁ x + b * y₂ x) (fun x ↦ a * y₁' x + b * y₂' x) := by
  refine ⟨fun x hx ↦ ((h₁.1 x hx).const_mul a).add ((h₂.1 x hx).const_mul b), fun x hx ↦ ?_⟩
  refine (((h₁.2 x hx).const_mul a).add ((h₂.2 x hx).const_mul b)).congr_deriv ?_
  ring

/-- Nonlocal left boundary functional `U(y) = y'(0) + h y(0) - γ₀ y(ξ₀)` for finite `h ∈ ℝ`. -/
def bdryLeftFinite (h γ₀ ξ₀ : ℝ) (y y' : ℝ → ℂ) : ℂ :=
  y' 0 + (h : ℂ) * y 0 - (γ₀ : ℂ) * y ξ₀

/-- Definitional unfolding of `bdryLeftFinite`. -/
theorem bdryLeftFinite_def (h γ₀ ξ₀ : ℝ) :
    bdryLeftFinite h γ₀ ξ₀ = fun y y' ↦ y' 0 + (h : ℂ) * y 0 - (γ₀ : ℂ) * y ξ₀ :=
  rfl

/-- Evaluation formula for `bdryLeftFinite`. -/
@[simp, grind =]
theorem bdryLeftFinite_apply (h γ₀ ξ₀ : ℝ) (y y' : ℝ → ℂ) :
    bdryLeftFinite h γ₀ ξ₀ y y' = y' 0 + (h : ℂ) * y 0 - (γ₀ : ℂ) * y ξ₀ :=
  rfl

/-- Left Dirichlet boundary functional `U(y) = y(0)` corresponding to `h = ∞`. -/
def bdryLeftDirichlet (y _y' : ℝ → ℂ) : ℂ := y 0

/-- Definitional unfolding of `bdryLeftDirichlet`. -/
theorem bdryLeftDirichlet_def : bdryLeftDirichlet = fun y _y' ↦ y 0 := rfl

/-- Evaluation formula for `bdryLeftDirichlet`. -/
@[simp, grind =]
theorem bdryLeftDirichlet_apply (y y' : ℝ → ℂ) : bdryLeftDirichlet y y' = y 0 := rfl

/-- Nonlocal right boundary functional `V(y) = y'(1) + H y(1) - γ₁ y(ξ₁)` for finite `H ∈ ℝ`. -/
def bdryRightFinite (H γ₁ ξ₁ : ℝ) (y y' : ℝ → ℂ) : ℂ :=
  y' 1 + (H : ℂ) * y 1 - (γ₁ : ℂ) * y ξ₁

/-- Definitional unfolding of `bdryRightFinite`. -/
theorem bdryRightFinite_def (H γ₁ ξ₁ : ℝ) :
    bdryRightFinite H γ₁ ξ₁ = fun y y' ↦ y' 1 + (H : ℂ) * y 1 - (γ₁ : ℂ) * y ξ₁ :=
  rfl

/-- Evaluation formula for `bdryRightFinite`. -/
@[simp, grind =]
theorem bdryRightFinite_apply (H γ₁ ξ₁ : ℝ) (y y' : ℝ → ℂ) :
    bdryRightFinite H γ₁ ξ₁ y y' = y' 1 + (H : ℂ) * y 1 - (γ₁ : ℂ) * y ξ₁ :=
  rfl

/-- Right Dirichlet boundary functional `V(y) = y(1)` corresponding to `H = ∞`. -/
def bdryRightDirichlet (y _y' : ℝ → ℂ) : ℂ := y 1

/-- Definitional unfolding of `bdryRightDirichlet`. -/
theorem bdryRightDirichlet_def : bdryRightDirichlet = fun y _y' ↦ y 1 := rfl

/-- Evaluation formula for `bdryRightDirichlet`. -/
@[simp, grind =]
theorem bdryRightDirichlet_apply (y y' : ℝ → ℂ) : bdryRightDirichlet y y' = y 1 := rfl

/-- Unified left boundary functional for `h : WithTop ℝ` (`bdryLeftDirichlet` at `⊤` and
`bdryLeftFinite h₀ γ₀ ξ₀` at finite `h₀ : ℝ`). -/
def bdryLeft (h : WithTop ℝ) (γ₀ ξ₀ : ℝ) (y y' : ℝ → ℂ) : ℂ :=
  WithTop.recTopCoe (bdryLeftDirichlet y y') (fun h₀ ↦ bdryLeftFinite h₀ γ₀ ξ₀ y y') h

/-- Definitional unfolding of `bdryLeft`. -/
theorem bdryLeft_def (h : WithTop ℝ) (γ₀ ξ₀ : ℝ) :
    bdryLeft h γ₀ ξ₀ = fun y y' ↦
      WithTop.recTopCoe (bdryLeftDirichlet y y') (fun h₀ ↦ bdryLeftFinite h₀ γ₀ ξ₀ y y') h :=
  rfl

/-- Evaluation of `bdryLeft` at a finite parameter `(h₀ : ℝ)`. -/
@[simp, grind =]
theorem bdryLeft_coe (h₀ γ₀ ξ₀ : ℝ) (y y' : ℝ → ℂ) :
    bdryLeft (h₀ : WithTop ℝ) γ₀ ξ₀ y y' = bdryLeftFinite h₀ γ₀ ξ₀ y y' :=
  rfl

/-- Evaluation of `bdryLeft` at `⊤` (`h = ∞`). -/
@[simp, grind =]
theorem bdryLeft_top (γ₀ ξ₀ : ℝ) (y y' : ℝ → ℂ) :
    bdryLeft ⊤ γ₀ ξ₀ y y' = bdryLeftDirichlet y y' :=
  rfl

/-- Unified right boundary functional for `H : WithTop ℝ` (`bdryRightDirichlet` at `⊤` and
`bdryRightFinite H₀ γ₁ ξ₁` at finite `H₀ : ℝ`). -/
def bdryRight (H : WithTop ℝ) (γ₁ ξ₁ : ℝ) (y y' : ℝ → ℂ) : ℂ :=
  WithTop.recTopCoe (bdryRightDirichlet y y') (fun H₀ ↦ bdryRightFinite H₀ γ₁ ξ₁ y y') H

/-- Definitional unfolding of `bdryRight`. -/
theorem bdryRight_def (H : WithTop ℝ) (γ₁ ξ₁ : ℝ) :
    bdryRight H γ₁ ξ₁ = fun y y' ↦
      WithTop.recTopCoe (bdryRightDirichlet y y') (fun H₀ ↦ bdryRightFinite H₀ γ₁ ξ₁ y y') H :=
  rfl

/-- Evaluation of `bdryRight` at a finite parameter `(H₀ : ℝ)`. -/
@[simp, grind =]
theorem bdryRight_coe (H₀ γ₁ ξ₁ : ℝ) (y y' : ℝ → ℂ) :
    bdryRight (H₀ : WithTop ℝ) γ₁ ξ₁ y y' = bdryRightFinite H₀ γ₁ ξ₁ y y' :=
  rfl

/-- Evaluation of `bdryRight` at `⊤` (`H = ∞`). -/
@[simp, grind =]
theorem bdryRight_top (γ₁ ξ₁ : ℝ) (y y' : ℝ → ℂ) :
    bdryRight ⊤ γ₁ ξ₁ y y' = bdryRightDirichlet y y' :=
  rfl

/-- Linearity of `bdryLeft`. -/
theorem bdryLeft_linear (h : WithTop ℝ) (γ₀ ξ₀ : ℝ) (a b : ℂ) (y₁ y₁' y₂ y₂' : ℝ → ℂ) :
    bdryLeft h γ₀ ξ₀ (fun x ↦ a * y₁ x + b * y₂ x) (fun x ↦ a * y₁' x + b * y₂' x) =
      a * bdryLeft h γ₀ ξ₀ y₁ y₁' + b * bdryLeft h γ₀ ξ₀ y₂ y₂' := by
  induction h using WithTop.recTopCoe
  · simp
  · simp; ring

/-- Linearity of `bdryRight`. -/
theorem bdryRight_linear (H : WithTop ℝ) (γ₁ ξ₁ : ℝ) (a b : ℂ) (y₁ y₁' y₂ y₂' : ℝ → ℂ) :
    bdryRight H γ₁ ξ₁ (fun x ↦ a * y₁ x + b * y₂ x) (fun x ↦ a * y₁' x + b * y₂' x) =
      a * bdryRight H γ₁ ξ₁ y₁ y₁' + b * bdryRight H γ₁ ξ₁ y₂ y₂' := by
  induction H using WithTop.recTopCoe
  · simp
  · simp; ring

/-- Congruence of `bdryLeft` for functions agreeing on `Icc (0 : ℝ) 1`. -/
theorem bdryLeft_congr_Icc (h : WithTop ℝ) (γ₀ : ℝ) {ξ₀ : ℝ} (hξ₀ : ξ₀ ∈ Icc (0 : ℝ) 1)
    {y₁ y₁' y₂ y₂' : ℝ → ℂ} (hy : ∀ t ∈ Icc (0 : ℝ) 1, y₁ t = y₂ t)
    (hy' : ∀ t ∈ Icc (0 : ℝ) 1, y₁' t = y₂' t) :
    bdryLeft h γ₀ ξ₀ y₁ y₁' = bdryLeft h γ₀ ξ₀ y₂ y₂' := by
  have h0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  induction h using WithTop.recTopCoe with
  | top => simp [hy 0 h0]
  | coe h₀ => simp [hy 0 h0, hy' 0 h0, hy ξ₀ hξ₀]

/-- Congruence of `bdryRight` for functions agreeing on `Icc (0 : ℝ) 1`. -/
theorem bdryRight_congr_Icc (H : WithTop ℝ) (γ₁ : ℝ) {ξ₁ : ℝ} (hξ₁ : ξ₁ ∈ Icc (0 : ℝ) 1)
    {y₁ y₁' y₂ y₂' : ℝ → ℂ} (hy : ∀ t ∈ Icc (0 : ℝ) 1, y₁ t = y₂ t)
    (hy' : ∀ t ∈ Icc (0 : ℝ) 1, y₁' t = y₂' t) :
    bdryRight H γ₁ ξ₁ y₁ y₁' = bdryRight H γ₁ ξ₁ y₂ y₂' := by
  have h1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  induction H using WithTop.recTopCoe with
  | top => simp [hy 1 h1]
  | coe H₀ => simp [hy 1 h1, hy' 1 h1, hy ξ₁ hξ₁]

/-- Complex conjugation equivariance of `bdryLeft`. -/
theorem bdryLeft_conj (h : WithTop ℝ) (γ₀ ξ₀ : ℝ) (y y' : ℝ → ℂ) :
    starRingEnd ℂ (bdryLeft h γ₀ ξ₀ y y') =
      bdryLeft h γ₀ ξ₀ (fun x ↦ starRingEnd ℂ (y x)) (fun x ↦ starRingEnd ℂ (y' x)) := by
  induction h using WithTop.recTopCoe <;> simp

/-- Complex conjugation equivariance of `bdryRight`. -/
theorem bdryRight_conj (H : WithTop ℝ) (γ₁ ξ₁ : ℝ) (y y' : ℝ → ℂ) :
    starRingEnd ℂ (bdryRight H γ₁ ξ₁ y y') =
      bdryRight H γ₁ ξ₁ (fun x ↦ starRingEnd ℂ (y x)) (fun x ↦ starRingEnd ℂ (y' x)) := by
  induction H using WithTop.recTopCoe <;> simp

/-- A scalar `lam : ℂ` and pair `(y, y')` form an eigenpair for `(q, U, V)` on `[0, 1]` iff
`y` is not identically zero on `[0, 1]`, `(y, y')` solves `-y'' + q y = lam y`, and
`U y y' = 0` and `V y y' = 0`. -/
def IsEigenpairOf (q : ℝ → ℝ) (U V : (ℝ → ℂ) → (ℝ → ℂ) → ℂ)
    (lam : ℂ) (y y' : ℝ → ℂ) : Prop :=
  (∃ x ∈ Icc (0 : ℝ) 1, y x ≠ 0) ∧ IsSturmEqOn q lam y y' ∧ U y y' = 0 ∧ V y y' = 0

/-- Eigenpair predicate for the nonlocal problem `L(q, h, H, γ₀, γ₁, ξ₀, ξ₁)`. -/
def IsEigenpair (q : ℝ → ℝ) (h H : WithTop ℝ) (γ₀ γ₁ ξ₀ ξ₁ : ℝ)
    (lam : ℂ) (y y' : ℝ → ℂ) : Prop :=
  IsEigenpairOf q (bdryLeft h γ₀ ξ₀) (bdryRight H γ₁ ξ₁) lam y y'

/-- Definitional unfolding of `IsEigenpair`. -/
theorem isEigenpair_def (q : ℝ → ℝ) (h H : WithTop ℝ) (γ₀ γ₁ ξ₀ ξ₁ : ℝ)
    (lam : ℂ) (y y' : ℝ → ℂ) :
    IsEigenpair q h H γ₀ γ₁ ξ₀ ξ₁ lam y y' =
      IsEigenpairOf q (bdryLeft h γ₀ ξ₀) (bdryRight H γ₁ ξ₁) lam y y' := by
  rfl

/-- Characterization of `IsEigenpair`. -/
@[simp, grind =]
theorem isEigenpair_iff {q : ℝ → ℝ} {h H : WithTop ℝ} {γ₀ γ₁ ξ₀ ξ₁ : ℝ}
    {lam : ℂ} {y y' : ℝ → ℂ} :
    IsEigenpair q h H γ₀ γ₁ ξ₀ ξ₁ lam y y' ↔
      (∃ x ∈ Icc (0 : ℝ) 1, y x ≠ 0) ∧ IsSturmEqOn q lam y y' ∧
        bdryLeft h γ₀ ξ₀ y y' = 0 ∧ bdryRight H γ₁ ξ₁ y y' = 0 :=
  Iff.rfl

end ProblemSetup

/-! ### Characteristic Function, Eigenvalue Equivalence, and Eigenfunctions -/

section CharacteristicAndEigenfunction

/-- Characteristic determinant `Δ(λ) = U(C) V(S) - U(S) V(C)` (Equation (6)) for general boundary
functionals `(U, V)`. -/
def charFunOf (q : ℝ → ℝ) (U V : (ℝ → ℂ) → (ℝ → ℂ) → ℂ) (lam : ℂ) : ℂ :=
  U (fun x ↦ ODE.sturmCos q x lam) (fun x ↦ ODE.sturmCosDeriv q x lam) *
      V (fun x ↦ ODE.sturmSin q x lam) (fun x ↦ ODE.sturmSinDeriv q x lam) -
    U (fun x ↦ ODE.sturmSin q x lam) (fun x ↦ ODE.sturmSinDeriv q x lam) *
      V (fun x ↦ ODE.sturmCos q x lam) (fun x ↦ ODE.sturmCosDeriv q x lam)

/-- Characteristic function `Δ(λ)` (Equation (6)) of `L(q, h, H, γ₀, γ₁, ξ₀, ξ₁)`. -/
def charFun (q : ℝ → ℝ) (h H : WithTop ℝ) (γ₀ γ₁ ξ₀ ξ₁ : ℝ) (lam : ℂ) : ℂ :=
  charFunOf q (bdryLeft h γ₀ ξ₀) (bdryRight H γ₁ ξ₁) lam

/-- Definitional unfolding of `charFun`. -/
theorem charFun_def (q : ℝ → ℝ) (h H : WithTop ℝ) (γ₀ γ₁ ξ₀ ξ₁ : ℝ) (lam : ℂ) :
    charFun q h H γ₀ γ₁ ξ₀ ξ₁ lam =
      charFunOf q (bdryLeft h γ₀ ξ₀) (bdryRight H γ₁ ξ₁) lam := by
  rfl

/-- Explicit expansion of `charFun` in Case (i) (`h, H ∈ ℝ`). -/
theorem charFun_coe_coe (q : ℝ → ℝ) (h H γ₀ γ₁ ξ₀ ξ₁ : ℝ) (lam : ℂ) :
    charFun q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ lam =
      ((h : ℂ) - (γ₀ : ℂ) * ODE.sturmCos q ξ₀ lam) *
          (ODE.sturmSinDeriv q 1 lam + (H : ℂ) * ODE.sturmSin q 1 lam -
            (γ₁ : ℂ) * ODE.sturmSin q ξ₁ lam) -
        (1 - (γ₀ : ℂ) * ODE.sturmSin q ξ₀ lam) *
          (ODE.sturmCosDeriv q 1 lam + (H : ℂ) * ODE.sturmCos q 1 lam -
            (γ₁ : ℂ) * ODE.sturmCos q ξ₁ lam) := by
  simp [charFun, charFunOf]

/-- Explicit expansion of `charFun` in Case (ii) (`h = ∞`, `H ∈ ℝ`). -/
theorem charFun_top_coe (q : ℝ → ℝ) (H γ₀ γ₁ ξ₀ ξ₁ : ℝ) (lam : ℂ) :
    charFun q ⊤ (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ lam =
      ODE.sturmSinDeriv q 1 lam + (H : ℂ) * ODE.sturmSin q 1 lam -
        (γ₁ : ℂ) * ODE.sturmSin q ξ₁ lam := by
  simp [charFun, charFunOf]

/-- Explicit expansion of `charFun` in Case (iii) (`h ∈ ℝ`, `H = ∞`). -/
theorem charFun_coe_top (q : ℝ → ℝ) (h γ₀ γ₁ ξ₀ ξ₁ : ℝ) (lam : ℂ) :
    charFun q (h : WithTop ℝ) ⊤ γ₀ γ₁ ξ₀ ξ₁ lam =
      ((h : ℂ) - (γ₀ : ℂ) * ODE.sturmCos q ξ₀ lam) * ODE.sturmSin q 1 lam -
        (1 - (γ₀ : ℂ) * ODE.sturmSin q ξ₀ lam) * ODE.sturmCos q 1 lam := by
  simp [charFun, charFunOf]

/-- `charFun` is entire (`AnalyticOnNhd ℂ _ univ`) for any continuous potential `q` on `[0, 1]`. -/
theorem analyticOnNhd_charFun {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1))
    (h H : WithTop ℝ) (γ₀ γ₁ ξ₀ ξ₁ : ℝ) :
    AnalyticOnNhd ℂ (charFun q h H γ₀ γ₁ ξ₀ ξ₁) univ := by
  have hC : ∀ x, AnalyticOnNhd ℂ (fun lam ↦ ODE.sturmCos q x lam) univ :=
    fun x ↦ ODE.analyticOnNhd_sturmCos hq x
  have hC' : ∀ x, AnalyticOnNhd ℂ (fun lam ↦ ODE.sturmCosDeriv q x lam) univ :=
    fun x ↦ ODE.analyticOnNhd_sturmCosDeriv hq x
  have hS : ∀ x, AnalyticOnNhd ℂ (fun lam ↦ ODE.sturmSin q x lam) univ :=
    fun x ↦ ODE.analyticOnNhd_sturmSin hq x
  have hS' : ∀ x, AnalyticOnNhd ℂ (fun lam ↦ ODE.sturmSinDeriv q x lam) univ :=
    fun x ↦ ODE.analyticOnNhd_sturmSinDeriv hq x
  induction h using WithTop.recTopCoe <;> induction H using WithTop.recTopCoe
  · have heq : charFun q ⊤ ⊤ γ₀ γ₁ ξ₀ ξ₁ = fun lam ↦ ODE.sturmSin q 1 lam := by
      ext lam; simp [charFun, charFunOf]
    rw [heq]; exact hS 1
  · rename_i H₀
    have heq : charFun q ⊤ (H₀ : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ =
        fun lam ↦ ODE.sturmSinDeriv q 1 lam + (H₀ : ℂ) * ODE.sturmSin q 1 lam -
          (γ₁ : ℂ) * ODE.sturmSin q ξ₁ lam := funext (charFun_top_coe q H₀ γ₀ γ₁ ξ₀ ξ₁)
    rw [heq]
    exact ((hS' 1).add (analyticOnNhd_const.mul (hS 1))).sub (analyticOnNhd_const.mul (hS ξ₁))
  · rename_i h₀
    have heq : charFun q (h₀ : WithTop ℝ) ⊤ γ₀ γ₁ ξ₀ ξ₁ =
        fun lam ↦ ((h₀ : ℂ) - (γ₀ : ℂ) * ODE.sturmCos q ξ₀ lam) * ODE.sturmSin q 1 lam -
          (1 - (γ₀ : ℂ) * ODE.sturmSin q ξ₀ lam) * ODE.sturmCos q 1 lam :=
      funext (charFun_coe_top q h₀ γ₀ γ₁ ξ₀ ξ₁)
    rw [heq]
    exact ((analyticOnNhd_const.sub (analyticOnNhd_const.mul (hC ξ₀))).mul (hS 1)).sub
      ((analyticOnNhd_const.sub (analyticOnNhd_const.mul (hS ξ₀))).mul (hC 1))
  · rename_i h₀ H₀
    have heq : charFun q (h₀ : WithTop ℝ) (H₀ : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ =
        fun lam ↦ ((h₀ : ℂ) - (γ₀ : ℂ) * ODE.sturmCos q ξ₀ lam) *
            (ODE.sturmSinDeriv q 1 lam + (H₀ : ℂ) * ODE.sturmSin q 1 lam -
              (γ₁ : ℂ) * ODE.sturmSin q ξ₁ lam) -
          (1 - (γ₀ : ℂ) * ODE.sturmSin q ξ₀ lam) *
            (ODE.sturmCosDeriv q 1 lam + (H₀ : ℂ) * ODE.sturmCos q 1 lam -
              (γ₁ : ℂ) * ODE.sturmCos q ξ₁ lam) :=
      funext (charFun_coe_coe q h₀ H₀ γ₀ γ₁ ξ₀ ξ₁)
    rw [heq]
    exact ((analyticOnNhd_const.sub (analyticOnNhd_const.mul (hC ξ₀))).mul
      (((hS' 1).add (analyticOnNhd_const.mul (hS 1))).sub
        (analyticOnNhd_const.mul (hS ξ₁)))).sub
      ((analyticOnNhd_const.sub (analyticOnNhd_const.mul (hS ξ₀))).mul
        (((hC' 1).add (analyticOnNhd_const.mul (hC 1))).sub
          (analyticOnNhd_const.mul (hC ξ₁))))

/-- Complex conjugation symmetry `Δ (star z) = star (Δ z)` for `charFun`. -/
theorem charFun_conj {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1))
    (h H : WithTop ℝ) (γ₀ γ₁ ξ₀ ξ₁ : ℝ) (lam : ℂ) :
    charFun q h H γ₀ γ₁ ξ₀ ξ₁ (star lam) = star (charFun q h H γ₀ γ₁ ξ₀ ξ₁ lam) := by
  change charFunOf q (bdryLeft h γ₀ ξ₀) (bdryRight H γ₁ ξ₁) (starRingEnd ℂ lam) =
    starRingEnd ℂ (charFunOf q (bdryLeft h γ₀ ξ₀) (bdryRight H γ₁ ξ₁) lam)
  dsimp only [charFunOf]
  rw [map_sub, map_mul, map_mul, bdryLeft_conj, bdryLeft_conj, bdryRight_conj, bdryRight_conj]
  have h1 : (fun x ↦ starRingEnd ℂ (ODE.sturmCos q x lam)) =
      fun x ↦ ODE.sturmCos q x (starRingEnd ℂ lam) := funext fun x ↦ ODE.sturmCos_conj hq x lam
  have h2 : (fun x ↦ starRingEnd ℂ (ODE.sturmCosDeriv q x lam)) =
      fun x ↦ ODE.sturmCosDeriv q x (starRingEnd ℂ lam) :=
    funext fun x ↦ ODE.sturmCosDeriv_conj hq x lam
  have h3 : (fun x ↦ starRingEnd ℂ (ODE.sturmSin q x lam)) =
      fun x ↦ ODE.sturmSin q x (starRingEnd ℂ lam) := funext fun x ↦ ODE.sturmSin_conj hq x lam
  have h4 : (fun x ↦ starRingEnd ℂ (ODE.sturmSinDeriv q x lam)) =
      fun x ↦ ODE.sturmSinDeriv q x (starRingEnd ℂ lam) :=
    funext fun x ↦ ODE.sturmSinDeriv_conj hq x lam
  rw [h1, h2, h3, h4]

/-- Northcott modulus-ordered eigenvalue sequence `{λ_n}_{n ≥ 0}` of
`L(q, h, H, γ₀, γ₁, ξ₀, ξ₁)`, defined as `Complex.modulusOrderedZeroSeq (charFun ...)`. -/
def eigenvalSeq (q : ℝ → ℝ) (h H : WithTop ℝ) (γ₀ γ₁ ξ₀ ξ₁ : ℝ) (n : ℕ) : ℂ :=
  Complex.modulusOrderedZeroSeq (charFun q h H γ₀ γ₁ ξ₀ ξ₁) n

/-- Definitional unfolding of `eigenvalSeq`. -/
theorem eigenvalSeq_def (q : ℝ → ℝ) (h H : WithTop ℝ) (γ₀ γ₁ ξ₀ ξ₁ : ℝ) (n : ℕ) :
    eigenvalSeq q h H γ₀ γ₁ ξ₀ ξ₁ n =
      Complex.modulusOrderedZeroSeq (charFun q h H γ₀ γ₁ ξ₀ ξ₁) n := by
  rfl

/-- Canonical eigenfunction candidate `φ(x, λ) = U(S) C(x, λ) - U(C) S(x, λ)` (Equation (12))
for general boundary functional `U`. -/
def eigenfnOf (q : ℝ → ℝ) (U : (ℝ → ℂ) → (ℝ → ℂ) → ℂ) (x : ℝ) (lam : ℂ) : ℂ :=
  U (fun t ↦ ODE.sturmSin q t lam) (fun t ↦ ODE.sturmSinDeriv q t lam) * ODE.sturmCos q x lam -
    U (fun t ↦ ODE.sturmCos q t lam) (fun t ↦ ODE.sturmCosDeriv q t lam) * ODE.sturmSin q x lam

/-- Canonical eigenfunction candidate `φ(x, λ)` (Equation (12)) for `bdryLeft h γ₀ ξ₀`. -/
def eigenfn (q : ℝ → ℝ) (h : WithTop ℝ) (γ₀ ξ₀ x : ℝ) (lam : ℂ) : ℂ :=
  eigenfnOf q (bdryLeft h γ₀ ξ₀) x lam

/-- Definitional unfolding of `eigenfn`. -/
theorem eigenfn_def (q : ℝ → ℝ) (h : WithTop ℝ) (γ₀ ξ₀ x : ℝ) (lam : ℂ) :
    eigenfn q h γ₀ ξ₀ x lam =
      bdryLeft h γ₀ ξ₀ (fun t ↦ ODE.sturmSin q t lam) (fun t ↦ ODE.sturmSinDeriv q t lam) *
          ODE.sturmCos q x lam -
        bdryLeft h γ₀ ξ₀ (fun t ↦ ODE.sturmCos q t lam) (fun t ↦ ODE.sturmCosDeriv q t lam) *
          ODE.sturmSin q x lam := by
  rfl

/-- Spatial derivative `φ'(x, λ) = U(S) C'(x, λ) - U(C) S'(x, λ)` of `eigenfn`. -/
def eigenfnDeriv (q : ℝ → ℝ) (h : WithTop ℝ) (γ₀ ξ₀ x : ℝ) (lam : ℂ) : ℂ :=
  bdryLeft h γ₀ ξ₀ (fun t ↦ ODE.sturmSin q t lam) (fun t ↦ ODE.sturmSinDeriv q t lam) *
      ODE.sturmCosDeriv q x lam -
    bdryLeft h γ₀ ξ₀ (fun t ↦ ODE.sturmCos q t lam) (fun t ↦ ODE.sturmCosDeriv q t lam) *
      ODE.sturmSinDeriv q x lam

/-- Definitional unfolding of `eigenfnDeriv`. -/
theorem eigenfnDeriv_def (q : ℝ → ℝ) (h : WithTop ℝ) (γ₀ ξ₀ x : ℝ) (lam : ℂ) :
    eigenfnDeriv q h γ₀ ξ₀ x lam =
      bdryLeft h γ₀ ξ₀ (fun t ↦ ODE.sturmSin q t lam) (fun t ↦ ODE.sturmSinDeriv q t lam) *
          ODE.sturmCosDeriv q x lam -
        bdryLeft h γ₀ ξ₀ (fun t ↦ ODE.sturmCos q t lam) (fun t ↦ ODE.sturmCosDeriv q t lam) *
          ODE.sturmSinDeriv q x lam := by
  rfl

/-- Explicit formula for `eigenfn` when `h₀ ∈ ℝ` is finite. -/
theorem eigenfn_coe (q : ℝ → ℝ) (h₀ γ₀ ξ₀ x : ℝ) (lam : ℂ) :
    eigenfn q (h₀ : WithTop ℝ) γ₀ ξ₀ x lam =
      (1 - (γ₀ : ℂ) * ODE.sturmSin q ξ₀ lam) * ODE.sturmCos q x lam -
        ((h₀ : ℂ) - (γ₀ : ℂ) * ODE.sturmCos q ξ₀ lam) * ODE.sturmSin q x lam := by
  simp [eigenfn_def]

/-- Explicit formula for `eigenfnDeriv` when `h₀ ∈ ℝ` is finite. -/
theorem eigenfnDeriv_coe (q : ℝ → ℝ) (h₀ γ₀ ξ₀ x : ℝ) (lam : ℂ) :
    eigenfnDeriv q (h₀ : WithTop ℝ) γ₀ ξ₀ x lam =
      (1 - (γ₀ : ℂ) * ODE.sturmSin q ξ₀ lam) * ODE.sturmCosDeriv q x lam -
        ((h₀ : ℂ) - (γ₀ : ℂ) * ODE.sturmCos q ξ₀ lam) * ODE.sturmSinDeriv q x lam := by
  simp [eigenfnDeriv_def]

/-- Explicit formula `φ(x, λ) = -S(x, λ)` in Case (ii) (`h = ∞`). -/
theorem eigenfn_top (q : ℝ → ℝ) (γ₀ ξ₀ x : ℝ) (lam : ℂ) :
    eigenfn q ⊤ γ₀ ξ₀ x lam = -ODE.sturmSin q x lam := by
  simp [eigenfn_def]

/-- Explicit formula `φ'(x, λ) = -S'(x, λ)` in Case (ii) (`h = ∞`). -/
theorem eigenfnDeriv_top (q : ℝ → ℝ) (γ₀ ξ₀ x : ℝ) (lam : ℂ) :
    eigenfnDeriv q ⊤ γ₀ ξ₀ x lam = -ODE.sturmSinDeriv q x lam := by
  simp [eigenfnDeriv_def]

/-- Value of `eigenfn` at `x = 0`. -/
theorem eigenfn_zero (q : ℝ → ℝ) (h : WithTop ℝ) (γ₀ ξ₀ : ℝ) (lam : ℂ) :
    eigenfn q h γ₀ ξ₀ 0 lam =
      bdryLeft h γ₀ ξ₀ (fun t ↦ ODE.sturmSin q t lam) (fun t ↦ ODE.sturmSinDeriv q t lam) := by
  simp [eigenfn_def]

/-- Value of `eigenfnDeriv` at `x = 0`. -/
theorem eigenfnDeriv_zero (q : ℝ → ℝ) (h : WithTop ℝ) (γ₀ ξ₀ : ℝ) (lam : ℂ) :
    eigenfnDeriv q h γ₀ ξ₀ 0 lam =
      -bdryLeft h γ₀ ξ₀ (fun t ↦ ODE.sturmCos q t lam) (fun t ↦ ODE.sturmCosDeriv q t lam) := by
  simp [eigenfnDeriv_def]

/-- `(eigenfn, eigenfnDeriv)` solves `-y'' + q(x) y = λ y` on `[0, 1]`. -/
theorem isSturmEqOn_eigenfn {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1))
    (h : WithTop ℝ) (γ₀ ξ₀ : ℝ) (lam : ℂ) :
    IsSturmEqOn q lam (fun x ↦ eigenfn q h γ₀ ξ₀ x lam)
      (fun x ↦ eigenfnDeriv q h γ₀ ξ₀ x lam) := by
  have hcomb := isSturmEqOn_linear_comb (a := bdryLeft h γ₀ ξ₀ (fun t ↦ ODE.sturmSin q t lam)
      (fun t ↦ ODE.sturmSinDeriv q t lam))
    (b := -bdryLeft h γ₀ ξ₀ (fun t ↦ ODE.sturmCos q t lam)
      (fun t ↦ ODE.sturmCosDeriv q t lam))
    (isSturmEqOn_sturmCos hq lam) (isSturmEqOn_sturmSin hq lam)
  simpa only [eigenfn_def, eigenfnDeriv_def, sub_eq_add_neg, neg_mul] using hcomb

/-- `eigenfn` satisfies the left boundary condition `bdryLeft h γ₀ ξ₀ φ φ' = 0` identically. -/
theorem bdryLeft_eigenfn (q : ℝ → ℝ) (h : WithTop ℝ) (γ₀ ξ₀ : ℝ) (lam : ℂ) :
    bdryLeft h γ₀ ξ₀ (fun x ↦ eigenfn q h γ₀ ξ₀ x lam)
      (fun x ↦ eigenfnDeriv q h γ₀ ξ₀ x lam) = 0 := by
  let a := bdryLeft h γ₀ ξ₀ (fun t ↦ ODE.sturmSin q t lam) (fun t ↦ ODE.sturmSinDeriv q t lam)
  let b := bdryLeft h γ₀ ξ₀ (fun t ↦ ODE.sturmCos q t lam) (fun t ↦ ODE.sturmCosDeriv q t lam)
  have heq : (fun x ↦ eigenfn q h γ₀ ξ₀ x lam) =
      fun x ↦ a * ODE.sturmCos q x lam + (-b) * ODE.sturmSin q x lam := by
    ext x; simp [eigenfn_def, a, b, sub_eq_add_neg]
  have heq' : (fun x ↦ eigenfnDeriv q h γ₀ ξ₀ x lam) =
      fun x ↦ a * ODE.sturmCosDeriv q x lam + (-b) * ODE.sturmSinDeriv q x lam := by
    ext x; simp [eigenfnDeriv_def, a, b, sub_eq_add_neg]
  rw [heq, heq', bdryLeft_linear]
  dsimp only [a, b]; ring

/-- `eigenfn` satisfies the right boundary condition `bdryRight H γ₁ ξ₁ φ φ' = -charFun ... lam`. -/
theorem bdryRight_eigenfn (q : ℝ → ℝ) (h H : WithTop ℝ) (γ₀ γ₁ ξ₀ ξ₁ : ℝ) (lam : ℂ) :
    bdryRight H γ₁ ξ₁ (fun x ↦ eigenfn q h γ₀ ξ₀ x lam)
      (fun x ↦ eigenfnDeriv q h γ₀ ξ₀ x lam) =
      -charFun q h H γ₀ γ₁ ξ₀ ξ₁ lam := by
  let a := bdryLeft h γ₀ ξ₀ (fun t ↦ ODE.sturmSin q t lam) (fun t ↦ ODE.sturmSinDeriv q t lam)
  let b := bdryLeft h γ₀ ξ₀ (fun t ↦ ODE.sturmCos q t lam) (fun t ↦ ODE.sturmCosDeriv q t lam)
  have heq : (fun x ↦ eigenfn q h γ₀ ξ₀ x lam) =
      fun x ↦ a * ODE.sturmCos q x lam + (-b) * ODE.sturmSin q x lam := by
    ext x; simp [eigenfn_def, a, b, sub_eq_add_neg]
  have heq' : (fun x ↦ eigenfnDeriv q h γ₀ ξ₀ x lam) =
      fun x ↦ a * ODE.sturmCosDeriv q x lam + (-b) * ODE.sturmSinDeriv q x lam := by
    ext x; simp [eigenfnDeriv_def, a, b, sub_eq_add_neg]
  rw [heq, heq', bdryRight_linear, charFun_def, charFunOf]
  dsimp only [a, b]; ring

/-- `eigenfn` is real-valued for real spectral parameter `(lam : ℝ)`. -/
theorem eigenfn_ofReal_im {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1))
    (h : WithTop ℝ) (γ₀ ξ₀ x lam : ℝ) :
    (eigenfn q h γ₀ ξ₀ x (lam : ℂ)).im = 0 := by
  have heq : starRingEnd ℂ (eigenfn q h γ₀ ξ₀ x (lam : ℂ)) = eigenfn q h γ₀ ξ₀ x (lam : ℂ) := by
    simp only [eigenfn_def, map_sub, map_mul, bdryLeft_conj]
    have hc1 : (fun t ↦ starRingEnd ℂ (ODE.sturmSin q t (lam : ℂ))) =
        fun t ↦ ODE.sturmSin q t (lam : ℂ) := funext fun t ↦ by
      simpa using ODE.sturmSin_conj hq t (lam : ℂ)
    have hc2 : (fun t ↦ starRingEnd ℂ (ODE.sturmSinDeriv q t (lam : ℂ))) =
        fun t ↦ ODE.sturmSinDeriv q t (lam : ℂ) := funext fun t ↦ by
      simpa using ODE.sturmSinDeriv_conj hq t (lam : ℂ)
    have hc3 : (fun t ↦ starRingEnd ℂ (ODE.sturmCos q t (lam : ℂ))) =
        fun t ↦ ODE.sturmCos q t (lam : ℂ) := funext fun t ↦ by
      simpa using ODE.sturmCos_conj hq t (lam : ℂ)
    have hc4 : (fun t ↦ starRingEnd ℂ (ODE.sturmCosDeriv q t (lam : ℂ))) =
        fun t ↦ ODE.sturmCosDeriv q t (lam : ℂ) := funext fun t ↦ by
      simpa using ODE.sturmCosDeriv_conj hq t (lam : ℂ)
    rw [hc1, hc2, hc3, hc4, Complex.conj_eq_iff_im.2 (ODE.sturmCos_ofReal_im hq x lam),
      Complex.conj_eq_iff_im.2 (ODE.sturmSin_ofReal_im hq x lam)]
  exact Complex.conj_eq_iff_im.1 heq

/-- `eigenfnDeriv` is real-valued for real spectral parameter `(lam : ℝ)`. -/
theorem eigenfnDeriv_ofReal_im {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1))
    (h : WithTop ℝ) (γ₀ ξ₀ x lam : ℝ) :
    (eigenfnDeriv q h γ₀ ξ₀ x (lam : ℂ)).im = 0 := by
  have heq : starRingEnd ℂ (eigenfnDeriv q h γ₀ ξ₀ x (lam : ℂ)) =
      eigenfnDeriv q h γ₀ ξ₀ x (lam : ℂ) := by
    simp only [eigenfnDeriv_def, map_sub, map_mul, bdryLeft_conj]
    have hc1 : (fun t ↦ starRingEnd ℂ (ODE.sturmSin q t (lam : ℂ))) =
        fun t ↦ ODE.sturmSin q t (lam : ℂ) := funext fun t ↦ by
      simpa using ODE.sturmSin_conj hq t (lam : ℂ)
    have hc2 : (fun t ↦ starRingEnd ℂ (ODE.sturmSinDeriv q t (lam : ℂ))) =
        fun t ↦ ODE.sturmSinDeriv q t (lam : ℂ) := funext fun t ↦ by
      simpa using ODE.sturmSinDeriv_conj hq t (lam : ℂ)
    have hc3 : (fun t ↦ starRingEnd ℂ (ODE.sturmCos q t (lam : ℂ))) =
        fun t ↦ ODE.sturmCos q t (lam : ℂ) := funext fun t ↦ by
      simpa using ODE.sturmCos_conj hq t (lam : ℂ)
    have hc4 : (fun t ↦ starRingEnd ℂ (ODE.sturmCosDeriv q t (lam : ℂ))) =
        fun t ↦ ODE.sturmCosDeriv q t (lam : ℂ) := funext fun t ↦ by
      simpa using ODE.sturmCosDeriv_conj hq t (lam : ℂ)
    rw [hc1, hc2, hc3, hc4, Complex.conj_eq_iff_im.2 (ODE.sturmCosDeriv_ofReal_im hq x lam),
      Complex.conj_eq_iff_im.2 (ODE.sturmSinDeriv_ofReal_im hq x lam)]
  exact Complex.conj_eq_iff_im.1 heq

/-- **Eigenvalue characterization (Equation (6))**: for `ξ₀, ξ₁ ∈ [0, 1]`, `lam : ℂ` is an
eigenvalue of `L(q, h, H, γ₀, γ₁, ξ₀, ξ₁)` if and only if `charFun q h H γ₀ γ₁ ξ₀ ξ₁ lam = 0`. -/
theorem exists_isEigenpair_iff_charFun_eq_zero {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1))
    (h H : WithTop ℝ) (γ₀ γ₁ : ℝ) {ξ₀ ξ₁ : ℝ}
    (hξ₀ : ξ₀ ∈ Icc (0 : ℝ) 1) (hξ₁ : ξ₁ ∈ Icc (0 : ℝ) 1) (lam : ℂ) :
    (∃ y y' : ℝ → ℂ, IsEigenpair q h H γ₀ γ₁ ξ₀ ξ₁ lam y y') ↔
      charFun q h H γ₀ γ₁ ξ₀ ξ₁ lam = 0 := by
  let U := bdryLeft h γ₀ ξ₀
  let V := bdryRight H γ₁ ξ₁
  let C : ℝ → ℂ := fun x ↦ ODE.sturmCos q x lam
  let C' : ℝ → ℂ := fun x ↦ ODE.sturmCosDeriv q x lam
  let S : ℝ → ℂ := fun x ↦ ODE.sturmSin q x lam
  let S' : ℝ → ℂ := fun x ↦ ODE.sturmSinDeriv q x lam
  constructor
  · rintro ⟨y, y', ⟨x₀, hx₀, hy₀⟩, heq, hU, hV⟩
    have hy_rep : ∀ t ∈ Icc (0 : ℝ) 1, y t = y 0 * C t + y' 0 * S t :=
      fun t ht ↦ ODE.eq_sturmCos_add_sturmSin_of_hasDerivWithinAt hq heq.1 heq.2 ht
    have hy'_rep : ∀ t ∈ Icc (0 : ℝ) 1, y' t = y 0 * C' t + y' 0 * S' t :=
      fun t ht ↦ ODE.eq_sturmCosDeriv_add_sturmSinDeriv_of_hasDerivWithinAt hq heq.1 heq.2 ht
    have hU_eq : U y y' = y 0 * U C C' + y' 0 * U S S' :=
      (bdryLeft_congr_Icc h γ₀ hξ₀ hy_rep hy'_rep).trans
        (bdryLeft_linear h γ₀ ξ₀ (y 0) (y' 0) C C' S S')
    have hV_eq : V y y' = y 0 * V C C' + y' 0 * V S S' :=
      (bdryRight_congr_Icc H γ₁ hξ₁ hy_rep hy'_rep).trans
        (bdryRight_linear H γ₁ ξ₁ (y 0) (y' 0) C C' S S')
    have hnz : y 0 ≠ 0 ∨ y' 0 ≠ 0 := by
      by_contra hzero; push Not at hzero
      apply hy₀
      rw [hy_rep x₀ hx₀, hzero.1, hzero.2, zero_mul, zero_mul, add_zero]
    dsimp only [U] at hU_eq
    dsimp only [V] at hV_eq
    rw [hU] at hU_eq
    rw [hV] at hV_eq
    change U C C' * V S S' - U S S' * V C C' = 0
    rcases hnz with hy0 | hy'0
    · have hmul : (U C C' * V S S' - U S S' * V C C') * y 0 = 0 := by
        linear_combination (V S S') * hU_eq.symm - (U S S') * hV_eq.symm
      exact (mul_eq_zero.mp hmul).resolve_right hy0
    · have hmul : (U C C' * V S S' - U S S' * V C C') * y' 0 = 0 := by
        linear_combination (-V C C') * hU_eq.symm + (U C C') * hV_eq.symm
      exact (mul_eq_zero.mp hmul).resolve_right hy'0
  · intro hΔ
    by_cases hU : U S S' ≠ 0 ∨ U C C' ≠ 0
    · refine ⟨fun x ↦ eigenfn q h γ₀ ξ₀ x lam, fun x ↦ eigenfnDeriv q h γ₀ ξ₀ x lam, ?_,
        isSturmEqOn_eigenfn hq h γ₀ ξ₀ lam, bdryLeft_eigenfn q h γ₀ ξ₀ lam, ?_⟩
      · rcases hU with hUS | hUC
        · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa only [eigenfn_zero] using hUS⟩
        · have heq := isSturmEqOn_eigenfn hq h γ₀ ξ₀ lam
          by_contra hnone; push Not at hnone
          have h0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
          have hzero : HasDerivWithinAt (fun x ↦ eigenfn q h γ₀ ξ₀ x lam) 0 (Icc 0 1) 0 :=
            (hasDerivWithinAt_const (0 : ℝ) (Icc 0 1) (0 : ℂ)).congr
              (fun x hx ↦ hnone x hx) (hnone 0 h0)
          have huniq := (uniqueDiffOn_Icc_zero_one 0 h0).eq (heq.1 0 h0) hzero
          have hderiv0 : eigenfnDeriv q h γ₀ ξ₀ 0 lam = 0 := by
            simpa using congrArg (· (1 : ℝ)) huniq
          rw [eigenfnDeriv_zero, neg_eq_zero] at hderiv0
          exact hUC hderiv0
      · rw [bdryRight_eigenfn, hΔ, neg_zero]
    · push Not at hU
      by_cases hV : V S S' ≠ 0 ∨ V C C' ≠ 0
      · let y : ℝ → ℂ := fun x ↦ V S S' * C x - V C C' * S x
        let y' : ℝ → ℂ := fun x ↦ V S S' * C' x - V C C' * S' x
        have heq_y : IsSturmEqOn q lam y y' := by
          simpa only [y, y', sub_eq_add_neg, neg_mul] using
            isSturmEqOn_linear_comb (a := V S S') (b := -V C C')
              (isSturmEqOn_sturmCos hq lam) (isSturmEqOn_sturmSin hq lam)
        have hUy : U y y' = 0 := by
          dsimp only [U, y, y']
          simp only [sub_eq_add_neg, ← neg_mul]
          rw [bdryLeft_linear (y₁ := C) (y₁' := C') (y₂ := S) (y₂' := S')]
          dsimp only [U] at hU
          rw [hU.1, hU.2, mul_zero, mul_zero, add_zero]
        have hVy : V y y' = 0 := by
          dsimp only [V, y, y']
          simp only [sub_eq_add_neg, ← neg_mul]
          rw [bdryRight_linear (y₁ := C) (y₁' := C') (y₂ := S) (y₂' := S')]; ring
        refine ⟨y, y', ?_, heq_y, hUy, hVy⟩
        rcases hV with hVS | hVC
        · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa [y, C, S] using hVS⟩
        · by_contra hnone; push Not at hnone
          have h0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
          have hzero : HasDerivWithinAt y 0 (Icc 0 1) 0 :=
            (hasDerivWithinAt_const (0 : ℝ) (Icc 0 1) (0 : ℂ)).congr
              (fun x hx ↦ hnone x hx) (hnone 0 h0)
          have huniq := (uniqueDiffOn_Icc_zero_one 0 h0).eq (heq_y.1 0 h0) hzero
          have hderiv0 : y' 0 = 0 := by simpa using congrArg (· (1 : ℝ)) huniq
          simp only [y', C', S', ODE.sturmCosDeriv_zero, ODE.sturmSinDeriv_zero,
            mul_zero, mul_one, zero_sub, neg_eq_zero] at hderiv0
          exact hVC hderiv0
      · push Not at hV
        refine ⟨C, C', ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [C]⟩,
          isSturmEqOn_sturmCos hq lam, hU.2, hV.2⟩

end CharacteristicAndEigenfunction

/-! ### Reflected Potential and `H = ∞` Solutions Vanishing at `x = 1` -/

section ReflectedPotential

/-- Reflected potential `t ↦ q (1 - t)` on `[0, 1]`. -/
def reflectedPot (q : ℝ → ℝ) (t : ℝ) : ℝ := q (1 - t)

/-- Definitional unfolding of `reflectedPot`. -/
theorem reflectedPot_def (q : ℝ → ℝ) : reflectedPot q = fun t ↦ q (1 - t) := by rfl

/-- Evaluation formula for `reflectedPot`. -/
@[simp, grind =]
theorem reflectedPot_apply (q : ℝ → ℝ) (t : ℝ) : reflectedPot q t = q (1 - t) := by rfl

/-- Continuity of `reflectedPot q` on `[0, 1]`. -/
theorem continuousOn_reflectedPot {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1)) :
    ContinuousOn (reflectedPot q) (Icc 0 1) :=
  hq.comp (continuous_const.sub continuous_id).continuousOn fun _ ht ↦
    ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- `ContDiffOn ℝ 1` regularity of `reflectedPot q` on `[0, 1]`. -/
theorem contDiffOn_reflectedPot {q : ℝ → ℝ} (hq : ContDiffOn ℝ 1 q (Icc 0 1)) :
    ContDiffOn ℝ 1 (reflectedPot q) (Icc 0 1) :=
  hq.comp (contDiff_const.sub contDiff_id).contDiffOn fun _ ht ↦
    ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- Half-integral of `reflectedPot q`:
`ODE.sturmHalfInt (reflectedPot q) (1 - x) = ODE.sturmHalfInt q 1 - ODE.sturmHalfInt q x`. -/
theorem sturmHalfInt_reflectedPot {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ODE.sturmHalfInt (reflectedPot q) (1 - x) =
      ODE.sturmHalfInt q 1 - ODE.sturmHalfInt q x := by
  rw [ODE.sturmHalfInt_def, ODE.sturmHalfInt_def, ODE.sturmHalfInt_def]
  have heq : (∫ t in (0 : ℝ)..(1 - x), q (1 - t)) = ∫ u in x..1, q u := by
    simp [sub_zero, sub_sub_cancel]
  have hint1 : IntervalIntegrable q MeasureTheory.volume 0 x :=
    (hq.mono (by rw [uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2)).intervalIntegrable
  have hint2 : IntervalIntegrable q MeasureTheory.volume x 1 :=
    (hq.mono (by rw [uIcc_of_le hx.2]; exact Icc_subset_Icc_left hx.1)).intervalIntegrable
  have hadd := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  rw [reflectedPot_def, heq, ← hadd]
  ring

/-- Any solution `(y, y')` of `IsSturmEqOn q lam y y'` with `y 1 = 0` satisfies
`y x = (-y' 1) * ODE.sturmSin (reflectedPot q) (1 - x) lam` and
`y' x = y' 1 * ODE.sturmSinDeriv (reflectedPot q) (1 - x) lam` for all `x ∈ [0, 1]`. -/
theorem eq_mul_sturmSin_reflectedPot {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1))
    {lam : ℂ} {y y' : ℝ → ℂ} (hy : IsSturmEqOn q lam y y') (hy1 : y 1 = 0)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    y x = (-y' 1) * ODE.sturmSin (reflectedPot q) (1 - x) lam ∧
      y' x = y' 1 * ODE.sturmSinDeriv (reflectedPot q) (1 - x) lam := by
  let u : ℝ → ℂ := fun t ↦ y (1 - t)
  let u' : ℝ → ℂ := fun t ↦ -y' (1 - t)
  have hmaps : MapsTo (fun t : ℝ ↦ 1 - t) (Icc 0 1) (Icc 0 1) :=
    fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hsub : ∀ t : ℝ, HasDerivWithinAt (fun s : ℝ ↦ 1 - s) (-1) (Icc 0 1) t := fun t ↦
    ((hasDerivWithinAt_const t (Icc 0 1) (1 : ℝ)).sub (hasDerivWithinAt_id t (Icc 0 1))).congr_deriv
      (by ring)
  have hu : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt u (u' t) (Icc 0 1) t := fun t ht ↦ by
    have hcomp := (hy.1 (1 - t) (hmaps ht)).scomp t (hsub t) hmaps
    exact hcomp.congr_deriv (by dsimp only [u']; simp)
  have hu' : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt u' (((reflectedPot q t : ℂ) - lam) * u t) (Icc 0 1) t := fun t ht ↦ by
    have hcomp := ((hy.2 (1 - t) (hmaps ht)).scomp t (hsub t) hmaps).neg
    exact hcomp.congr_deriv (by dsimp only [u, reflectedPot]; simp)
  have ht1 : 1 - x ∈ Icc (0 : ℝ) 1 := hmaps hx
  have hrep1 := ODE.eq_sturmCos_add_sturmSin_of_hasDerivWithinAt (continuousOn_reflectedPot hq)
    hu hu' ht1
  have hrep2 := ODE.eq_sturmCosDeriv_add_sturmSinDeriv_of_hasDerivWithinAt
    (continuousOn_reflectedPot hq) hu hu' ht1
  dsimp only [u, u'] at hrep1 hrep2
  rw [sub_sub_cancel, show (1 - 0 : ℝ) = 1 by norm_num, hy1, zero_mul, zero_add] at hrep1 hrep2
  exact ⟨hrep1, by linear_combination -hrep2⟩

end ReflectedPotential

/-! ### Canonical Sequence of Interior Nodal Zeros -/

section NodalZeros

/-- Uniqueness of strictly increasing `Fin n → ℝ` enumerations of `{y ∈ Ioo 0 1 | f y = 0}`. -/
theorem eq_of_strictMono_mem_Ioo_zero_iff {n : ℕ} {f : ℝ → ℂ} {x₁ x₂ : Fin n → ℝ}
    (hm₁ : StrictMono x₁) (hi₁ : ∀ j, x₁ j ∈ Ioo (0 : ℝ) 1)
    (hz₁ : ∀ y ∈ Ioo (0 : ℝ) 1, f y = 0 ↔ ∃ j, x₁ j = y)
    (hm₂ : StrictMono x₂) (hi₂ : ∀ j, x₂ j ∈ Ioo (0 : ℝ) 1)
    (hz₂ : ∀ y ∈ Ioo (0 : ℝ) 1, f y = 0 ↔ ∃ j, x₂ j = y) :
    x₁ = x₂ := by
  have hcount : ∀ j : Fin n, {i : Fin n | x₁ i < x₁ j}.ncard = (j : ℕ) := fun j ↦ by
    have hset : {i : Fin n | x₁ i < x₁ j} = {i : Fin n | i < j} := by
      ext i; simp [hm₁.lt_iff_lt]
    rw [hset, show {i : Fin n | i < j} = ((Finset.univ.filter (· < j)) : Set (Fin n)) by ext; simp]
    rw [Set.ncard_coe_finset]
    have hfin : Finset.univ.filter (· < j) = Finset.Iio j := by ext; simp
    rw [hfin, Fin.card_Iio]
  have him : ∀ j : Fin n, ∃ k : Fin n, x₁ j = x₂ k := fun j ↦ by
    have hk := (hz₂ (x₁ j) (hi₁ j)).1 ((hz₁ (x₁ j) (hi₁ j)).2 ⟨j, rfl⟩)
    exact ⟨hk.choose, hk.choose_spec.symm⟩
  have hinv : ∀ k : Fin n, ∃ j : Fin n, x₂ k = x₁ j := fun k ↦ by
    have hj := (hz₁ (x₂ k) (hi₂ k)).1 ((hz₂ (x₂ k) (hi₂ k)).2 ⟨k, rfl⟩)
    exact ⟨hj.choose, hj.choose_spec.symm⟩
  ext j
  obtain ⟨k, hjk⟩ := him j
  have hbij : ∃ e : {i : Fin n // x₁ i < x₁ j} ≃ {l : Fin n // x₂ l < x₂ k}, True := by
    let fwd : {i : Fin n // x₁ i < x₁ j} → {l : Fin n // x₂ l < x₂ k} := fun ⟨i, hi⟩ ↦
      ⟨(him i).choose, by rw [← (him i).choose_spec, ← hjk]; exact hi⟩
    let bwd : {l : Fin n // x₂ l < x₂ k} → {i : Fin n // x₁ i < x₁ j} := fun ⟨l, hl⟩ ↦
      ⟨(hinv l).choose, by rw [← (hinv l).choose_spec, hjk]; exact hl⟩
    refine ⟨⟨fwd, bwd, ?_, ?_⟩, trivial⟩
    · intro ⟨i, hi⟩
      apply Subtype.ext
      apply hm₁.injective
      exact ((hinv _).choose_spec.symm.trans (him i).choose_spec.symm)
    · intro ⟨l, hl⟩
      apply Subtype.ext
      apply hm₂.injective
      exact ((him _).choose_spec.symm.trans (hinv l).choose_spec.symm)
  obtain ⟨e, _⟩ := hbij
  have hcard1 : {i : Fin n | x₁ i < x₁ j}.ncard = (j : ℕ) := hcount j
  have hcard2 : {l : Fin n | x₂ l < x₂ k}.ncard = (k : ℕ) := by
    have hset : {l : Fin n | x₂ l < x₂ k} = ((Finset.univ.filter (· < k)) : Set (Fin n)) := by
      ext l; simp [hm₂.lt_iff_lt]
    rw [hset, Set.ncard_coe_finset, show Finset.univ.filter (· < k) = Finset.Iio k by ext; simp,
      Fin.card_Iio]
  have hce : {i : Fin n | x₁ i < x₁ j}.ncard = {l : Fin n | x₂ l < x₂ k}.ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_congr e
  have hjk_val : j = k := Fin.ext (by omega)
  rw [hjk, hjk_val]

/-- Predicate asserting that `x : Fin n → ℝ` enumerates in strictly increasing order all interior
nodal zeros of `eigenfn q h γ₀ ξ₀ · (eigenvalSeq q h H γ₀ γ₁ ξ₀ ξ₁ n)` in `(0, 1)`. -/
def IsNodalZeroSeq (q : ℝ → ℝ) (h H : WithTop ℝ) (γ₀ γ₁ ξ₀ ξ₁ : ℝ) (n : ℕ)
    (x : Fin n → ℝ) : Prop :=
  StrictMono x ∧ (∀ j, x j ∈ Ioo (0 : ℝ) 1) ∧
    ∀ y ∈ Ioo (0 : ℝ) 1,
      eigenfn q h γ₀ ξ₀ y (eigenvalSeq q h H γ₀ γ₁ ξ₀ ξ₁ n) = 0 ↔ ∃ j, x j = y

/-- Canonical sequence of `n` strictly increasing nodal zeros `x_n^0 < ⋯ < x_n^{n-1}` in `(0, 1)`
of the `n`-th eigenfunction `φ(·, λ_n)` of `L(q, h, H, γ₀, γ₁, ξ₀, ξ₁)`, defaulting to `0` when
no exact `Fin n` enumeration exists. -/
noncomputable def nodalZeroSeq (q : ℝ → ℝ) (h H : WithTop ℝ) (γ₀ γ₁ ξ₀ ξ₁ : ℝ) (n : ℕ) :
    Fin n → ℝ :=
  @dite _ (∃ x : Fin n → ℝ, IsNodalZeroSeq q h H γ₀ γ₁ ξ₀ ξ₁ n x)
    (Classical.propDecidable _) (fun hx ↦ hx.choose) (fun _ _ ↦ 0)

/-- Definitional unfolding of `nodalZeroSeq`. -/
theorem nodalZeroSeq_def (q : ℝ → ℝ) (h H : WithTop ℝ) (γ₀ γ₁ ξ₀ ξ₁ : ℝ) (n : ℕ) :
    nodalZeroSeq q h H γ₀ γ₁ ξ₀ ξ₁ n =
      @dite _ (∃ x : Fin n → ℝ, IsNodalZeroSeq q h H γ₀ γ₁ ξ₀ ξ₁ n x)
        (Classical.propDecidable _) (fun hx ↦ hx.choose) (fun _ _ ↦ 0) := by
  rfl

/-- Characterization of `nodalZeroSeq` whenever an exact `Fin n` nodal zero enumeration exists. -/
theorem nodalZeroSeq_spec {q : ℝ → ℝ} {h H : WithTop ℝ} {γ₀ γ₁ ξ₀ ξ₁ : ℝ} {n : ℕ}
    (hex : ∃ x : Fin n → ℝ, IsNodalZeroSeq q h H γ₀ γ₁ ξ₀ ξ₁ n x) :
    IsNodalZeroSeq q h H γ₀ γ₁ ξ₀ ξ₁ n (nodalZeroSeq q h H γ₀ γ₁ ξ₀ ξ₁ n) := by
  rw [nodalZeroSeq_def, dite_eq_left hex]
  exact hex.choose_spec

/-- Any enumeration satisfying `IsNodalZeroSeq` coincides with `nodalZeroSeq`. -/
theorem nodalZeroSeq_eq_of_isNodalZeroSeq {q : ℝ → ℝ} {h H : WithTop ℝ} {γ₀ γ₁ ξ₀ ξ₁ : ℝ}
    {n : ℕ} {x : Fin n → ℝ} (hx : IsNodalZeroSeq q h H γ₀ γ₁ ξ₀ ξ₁ n x) :
    x = nodalZeroSeq q h H γ₀ γ₁ ξ₀ ξ₁ n := by
  have hs := nodalZeroSeq_spec ⟨x, hx⟩
  exact eq_of_strictMono_mem_Ioo_zero_iff hx.1 hx.2.1 hx.2.2 hs.1 hs.2.1 hs.2.2

end NodalZeros

end Papers.arxiv_2202_03336
