module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rémi Bourgeois, Pascal Tremblin, Samuel
   Kokh, Thomas Padioleau, "Recasting an operator splitting solver into a standard finite volume
   flux-based algorithm. The case of a Lagrange-Projection-type method for gas dynamics",
   arXiv:2203.14596v2, https://arxiv.org/abs/2203.14596v2. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_14596.Schemes
public import PaperLib.NumericalAnalysis.FiniteVolume.SlopeLimiter

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Second-Order MUSCL and 2D Directional FSLP Extensions

Formalization of the higher-order MUSCL interface reconstruction, subdivided-grid half-step
midpoint theorem, and 2D directional FSLP extension with discrete hydrostatic well-balancing
and printed-sign refutation from Bourgeois–Tremblin–Kokh–Padioleau, *Recasting an operator
splitting solver into a standard finite volume flux-based algorithm. The case of a
Lagrange-Projection-type method for gas dynamics* (`arXiv:2203.14596`), Sections 6.2 and 6.3.

## Main declarations

* Second-order MUSCL reconstruction and subdivided-grid embeddings (Section 6.2):
  `Papers.«arxiv-2203.14596».musclStateLeft`, `Papers.«arxiv-2203.14596».musclStateRight`,
  `Papers.«arxiv-2203.14596».musclStateLeft_midpoint_musclStateRight`,
  `Papers.«arxiv-2203.14596».conservativeFromPrim`,
  `Papers.«arxiv-2203.14596».primMusclStateLeft`, `Papers.«arxiv-2203.14596».primMusclStateRight`,
  `Papers.«arxiv-2203.14596».subgridState`, `Papers.«arxiv-2203.14596».subgridScalar`,
  `Papers.«arxiv-2203.14596».subgridCellConst`, `Papers.«arxiv-2203.14596».subgridFaceParam`,
  `Papers.«arxiv-2203.14596».musclFslpStep`,
  `Papers.«arxiv-2203.14596».musclFslpStep_eq_midpoint`.
* 2D directional FSLP extension and hydrostatic well-balancing (Section 6.3):
  `Papers.«arxiv-2203.14596».velocityX2D`, `Papers.«arxiv-2203.14596».velocityY2D`,
  `Papers.«arxiv-2203.14596».fslpFluxX2D`, `Papers.«arxiv-2203.14596».fslpFluxY2D`,
  `Papers.«arxiv-2203.14596».cellGravitySource2D`, `Papers.«arxiv-2203.14596».fslpStep2D`,
  `Papers.«arxiv-2203.14596».IsDiscreteHydrostaticEquilibrium2D`,
  `Papers.«arxiv-2203.14596».fslpStep2D_hydrostatic_invariant`,
  `Papers.«arxiv-2203.14596».printedFslpStep2D`,
  `Papers.«arxiv-2203.14596».not_printedFslpStep2D_hydrostatic_invariant`.

## Source correspondence

Corresponds to `main.tex`:
* Section 6.2 ("Extension to higher order", `\label{eq:O2}`, `\label{CFL unsplit 2}`):
  `musclStateLeft`, `musclStateRight`, `musclStateLeft_midpoint_musclStateRight`,
  `conservativeFromPrim`, `primMusclStateLeft`, `primMusclStateRight`, `subgridState`,
  `subgridScalar`, `subgridCellConst`, `subgridFaceParam`, `musclFslpStep`,
  `musclFslpStep_eq_midpoint`.
* Section 6.3 ("Multidimensional extension", `\label{unsplit method 2D}`, `\label{u*p*2D}`):
  `velocityX2D`, `velocityY2D`, `fslpFluxX2D`, `fslpFluxY2D`, `cellGravitySource2D`, `fslpStep2D`,
  `IsDiscreteHydrostaticEquilibrium2D`, `fslpStep2D_hydrostatic_invariant`, `printedFslpStep2D`,
  `not_printedFslpStep2D_hydrostatic_invariant`.

## Formalization notes

* In Section 6.2 (`\label{eq:O2}`, `\label{CFL unsplit 2}`), reconstructing primitive variables
  $\mathbf{V} = (\rho, u, p)$ via minmod (`primMusclStateLeft`, `primMusclStateRight`) and mapping
  nonlinearly through `conservativeFromPrim` breaks cell-average midpoint conservation
  $\frac{1}{2}(\mathbf{U}_{j-1/2,+} + \mathbf{U}_{j+1/2,-}) = \mathbf{U}_j$ and fails to preserve
  positivity of internal energy under the half-CFL condition (`StabilityWitnesses.lean`,
  `not_primMusclFslpStep_admissible_of_half_cfl`), whereas componentwise conservative minmod
  (`musclStateLeft`, `musclStateRight`) satisfies `musclStateLeft_midpoint_musclStateRight` (with
  admissibility of reconstructed traces verified separately; see
  `not_musclStateLeft_admissible_of_admissible`). Also line 1344 prints
  $\rho_{j+1/2,-}^{n,HO} + \rho_{j+1/2,-}^{n,HO}$ instead of
  $\rho_{j+1/2,-}^{n,HO} + \rho_{j+1/2,+}^{n,HO}$, normalized in `musclFslpStep`.
* In Section 6.3 (`\label{unsplit method 2D}`–`\label{u*p*2D}` and the 2D source discretization),
  the printed $y$-flux differences carry $+\Delta t / \Delta y$ instead of $-\Delta t / \Delta y$,
  breaking 2D discrete hydrostatic equilibrium (`not_printedFslpStep2D_hydrostatic_invariant`),
  the $\Delta t$ factor is omitted from the 2D gravity source terms, $\Pi_{i,j+1/2}^{*,\theta^y}$
  uses $u$ instead of $v$, and several stencil subscripts contain typographical swaps
  ($v_{i-1/2,j}^*\rho_{i-1/2,j}^n$, $\rho_{j+1}^n$, $\phi_{i+i,j}$, $\phi_{i,j+i}$). The
  formalization `fslpStep2D` uses the consistent directional splitting discretization matching
  `\label{Euler's eqn 2D}` and preserving 2D discrete hydrostatic equilibrium
  (`fslpStep2D_hydrostatic_invariant`).
-/

@[expose] public section

namespace Papers.arxiv_2203_14596

/-! ### 1. Second-order MUSCL reconstruction and half-step midpoint identity (Section 6.2) -/

/-- Left-interface MUSCL conservative state $\mathbf{U}_{j-1/2,+}$ reconstructed componentwise
via `NumericalAnalysis.FiniteVolume.musclLeftPlus`. -/
noncomputable def musclStateLeft (U : ℤ → ℝ × ℝ × ℝ) (j : ℤ) : ℝ × ℝ × ℝ :=
  (NumericalAnalysis.FiniteVolume.musclLeftPlus (U (j - 1)).1 (U j).1 (U (j + 1)).1,
    NumericalAnalysis.FiniteVolume.musclLeftPlus (U (j - 1)).2.1 (U j).2.1 (U (j + 1)).2.1,
    NumericalAnalysis.FiniteVolume.musclLeftPlus (U (j - 1)).2.2 (U j).2.2 (U (j + 1)).2.2)

/-- Definitional unfolding of `musclStateLeft`. -/
theorem musclStateLeft_def (U : ℤ → ℝ × ℝ × ℝ) (j : ℤ) :
    musclStateLeft U j =
      (NumericalAnalysis.FiniteVolume.musclLeftPlus (U (j - 1)).1 (U j).1 (U (j + 1)).1,
        NumericalAnalysis.FiniteVolume.musclLeftPlus (U (j - 1)).2.1 (U j).2.1 (U (j + 1)).2.1,
        NumericalAnalysis.FiniteVolume.musclLeftPlus (U (j - 1)).2.2 (U j).2.2 (U (j + 1)).2.2) :=
  rfl

/-- Right-interface MUSCL conservative state $\mathbf{U}_{j+1/2,-}$ reconstructed componentwise
via `NumericalAnalysis.FiniteVolume.musclRightMinus`. -/
noncomputable def musclStateRight (U : ℤ → ℝ × ℝ × ℝ) (j : ℤ) : ℝ × ℝ × ℝ :=
  (NumericalAnalysis.FiniteVolume.musclRightMinus (U (j - 1)).1 (U j).1 (U (j + 1)).1,
    NumericalAnalysis.FiniteVolume.musclRightMinus (U (j - 1)).2.1 (U j).2.1 (U (j + 1)).2.1,
    NumericalAnalysis.FiniteVolume.musclRightMinus (U (j - 1)).2.2 (U j).2.2 (U (j + 1)).2.2)

/-- Definitional unfolding of `musclStateRight`. -/
theorem musclStateRight_def (U : ℤ → ℝ × ℝ × ℝ) (j : ℤ) :
    musclStateRight U j =
      (NumericalAnalysis.FiniteVolume.musclRightMinus (U (j - 1)).1 (U j).1 (U (j + 1)).1,
        NumericalAnalysis.FiniteVolume.musclRightMinus (U (j - 1)).2.1 (U j).2.1 (U (j + 1)).2.1,
        NumericalAnalysis.FiniteVolume.musclRightMinus
          (U (j - 1)).2.2 (U j).2.2 (U (j + 1)).2.2) :=
  rfl

/-- Cell-average conservation for componentwise MUSCL reconstruction: the midpoint of
`musclStateLeft` and `musclStateRight` recovers $\mathbf{U}_j$. -/
theorem musclStateLeft_midpoint_musclStateRight (U : ℤ → ℝ × ℝ × ℝ) (j : ℤ) :
    (1 / 2 : ℝ) • musclStateLeft U j + (1 / 2 : ℝ) • musclStateRight U j = U j := by
  have h1 := NumericalAnalysis.FiniteVolume.musclLeftPlus_add_musclRightMinus_div_two
    (U (j - 1)).1 (U j).1 (U (j + 1)).1
  have h2 := NumericalAnalysis.FiniteVolume.musclLeftPlus_add_musclRightMinus_div_two
    (U (j - 1)).2.1 (U j).2.1 (U (j + 1)).2.1
  have h3 := NumericalAnalysis.FiniteVolume.musclLeftPlus_add_musclRightMinus_div_two
    (U (j - 1)).2.2 (U j).2.2 (U (j + 1)).2.2
  ext <;> simp [musclStateLeft_def, musclStateRight_def] <;> linarith

/-- Primitive-to-conservative conversion map $H(\rho, u, p) = (\rho, \rho u, \rho e(1/\rho, p) +
\frac{1}{2}\rho u^2)$ parameterized by the specific internal energy law $e(\tau, p)$. -/
noncomputable def conservativeFromPrim (eFromTauP : ℝ → ℝ → ℝ) (ρ u p : ℝ) : ℝ × ℝ × ℝ :=
  (ρ, ρ * u, ρ * (eFromTauP (1 / ρ) p + u ^ 2 / 2))

/-- Definitional unfolding of `conservativeFromPrim`. -/
theorem conservativeFromPrim_def (eFromTauP : ℝ → ℝ → ℝ) (ρ u p : ℝ) :
    conservativeFromPrim eFromTauP ρ u p =
      (ρ, ρ * u, ρ * (eFromTauP (1 / ρ) p + u ^ 2 / 2)) :=
  rfl

/-- Left-interface primitive-variable minmod MUSCL state $H(\tilde{\mathbf{V}}_j(x_{j-1/2}))$
reconstructed componentwise on $\mathbf{V} = (\rho, u, p)$ via `musclLeftPlus`. -/
noncomputable def primMusclStateLeft (eFromTauP : ℝ → ℝ → ℝ) (ρ u p : ℤ → ℝ)
    (j : ℤ) : ℝ × ℝ × ℝ :=
  conservativeFromPrim eFromTauP
    (NumericalAnalysis.FiniteVolume.musclLeftPlus (ρ (j - 1)) (ρ j) (ρ (j + 1)))
    (NumericalAnalysis.FiniteVolume.musclLeftPlus (u (j - 1)) (u j) (u (j + 1)))
    (NumericalAnalysis.FiniteVolume.musclLeftPlus (p (j - 1)) (p j) (p (j + 1)))

/-- Definitional unfolding of `primMusclStateLeft`. -/
theorem primMusclStateLeft_def (eFromTauP : ℝ → ℝ → ℝ) (ρ u p : ℤ → ℝ) (j : ℤ) :
    primMusclStateLeft eFromTauP ρ u p j =
      conservativeFromPrim eFromTauP
        (NumericalAnalysis.FiniteVolume.musclLeftPlus (ρ (j - 1)) (ρ j) (ρ (j + 1)))
        (NumericalAnalysis.FiniteVolume.musclLeftPlus (u (j - 1)) (u j) (u (j + 1)))
        (NumericalAnalysis.FiniteVolume.musclLeftPlus (p (j - 1)) (p j) (p (j + 1))) :=
  rfl

/-- Right-interface primitive-variable minmod MUSCL state $H(\tilde{\mathbf{V}}_j(x_{j+1/2}))$
reconstructed componentwise on $\mathbf{V} = (\rho, u, p)$ via `musclRightMinus`. -/
noncomputable def primMusclStateRight (eFromTauP : ℝ → ℝ → ℝ) (ρ u p : ℤ → ℝ)
    (j : ℤ) : ℝ × ℝ × ℝ :=
  conservativeFromPrim eFromTauP
    (NumericalAnalysis.FiniteVolume.musclRightMinus (ρ (j - 1)) (ρ j) (ρ (j + 1)))
    (NumericalAnalysis.FiniteVolume.musclRightMinus (u (j - 1)) (u j) (u (j + 1)))
    (NumericalAnalysis.FiniteVolume.musclRightMinus (p (j - 1)) (p j) (p (j + 1)))

/-- Definitional unfolding of `primMusclStateRight`. -/
theorem primMusclStateRight_def (eFromTauP : ℝ → ℝ → ℝ) (ρ u p : ℤ → ℝ) (j : ℤ) :
    primMusclStateRight eFromTauP ρ u p j =
      conservativeFromPrim eFromTauP
        (NumericalAnalysis.FiniteVolume.musclRightMinus (ρ (j - 1)) (ρ j) (ρ (j + 1)))
        (NumericalAnalysis.FiniteVolume.musclRightMinus (u (j - 1)) (u j) (u (j + 1)))
        (NumericalAnalysis.FiniteVolume.musclRightMinus (p (j - 1)) (p j) (p (j + 1))) :=
  rfl

/-- Subdivided-grid state embedding pairing $\mathbf{U}_{j-1/2,+}$ on even subcell $2j$ and
$\mathbf{U}_{j+1/2,-}$ on odd subcell $2j + 1$. -/
noncomputable def subgridState (Uminus Uplus : ℤ → ℝ × ℝ × ℝ) (k : ℤ) : ℝ × ℝ × ℝ :=
  if k % 2 = 0 then Uminus (k / 2) else Uplus (k / 2)

/-- Definitional unfolding of `subgridState`. -/
theorem subgridState_def (Uminus Uplus : ℤ → ℝ × ℝ × ℝ) (k : ℤ) :
    subgridState Uminus Uplus k = if k % 2 = 0 then Uminus (k / 2) else Uplus (k / 2) := rfl

/-- Subdivided-grid scalar embedding pairing left-trace and right-trace values inside each cell
$j$. -/
noncomputable def subgridScalar (fminus fplus : ℤ → ℝ) (k : ℤ) : ℝ :=
  if k % 2 = 0 then fminus (k / 2) else fplus (k / 2)

/-- Definitional unfolding of `subgridScalar`. -/
theorem subgridScalar_def (fminus fplus : ℤ → ℝ) (k : ℤ) :
    subgridScalar fminus fplus k = if k % 2 = 0 then fminus (k / 2) else fplus (k / 2) := rfl

/-- Subdivided-grid cell-constant embedding assigning $\phi_j$ to both subcells $2j$ and
$2j + 1$. -/
def subgridCellConst (φ : ℤ → ℝ) (k : ℤ) : ℝ :=
  φ (k / 2)

/-- Definitional unfolding of `subgridCellConst`. -/
theorem subgridCellConst_def (φ : ℤ → ℝ) (k : ℤ) :
    subgridCellConst φ k = φ (k / 2) := rfl

/-- Subdivided-grid interface parameter embedding assigning interior parameters at $2j$ and
cell-boundary parameters at $2j + 1$. -/
noncomputable def subgridFaceParam (fFace fInt : ℤ → ℝ) (k : ℤ) : ℝ :=
  if k % 2 = 0 then fInt (k / 2) else fFace (k / 2)

/-- Definitional unfolding of `subgridFaceParam`. -/
theorem subgridFaceParam_def (fFace fInt : ℤ → ℝ) (k : ℤ) :
    subgridFaceParam fFace fInt k = if k % 2 = 0 then fInt (k / 2) else fFace (k / 2) := rfl

/-- Second-order MUSCL–FSLP update using reconstructed interface states
$\mathbf{U}_{j-1/2,+}, \mathbf{U}_{j+1/2,-}$ and face-centered gravitational source terms. -/
noncomputable def musclFslpStep (dt dx : ℝ) (U Uminus Uplus : ℤ → ℝ × ℝ × ℝ)
    (pminus pplus φ aFace θFace : ℤ → ℝ) (j : ℤ) : ℝ × ℝ × ℝ :=
  let uL := interfaceVel (velocity (Uplus (j - 1))) (velocity (Uminus j))
    (pplus (j - 1)) (pminus j) (Uplus (j - 1)).1 (Uminus j).1 (φ (j - 1)) (φ j) (aFace (j - 1))
  let uR := interfaceVel (velocity (Uplus j)) (velocity (Uminus (j + 1)))
    (pplus j) (pminus (j + 1)) (Uplus j).1 (Uminus (j + 1)).1 (φ j) (φ (j + 1)) (aFace j)
  let piL := interfacePress (velocity (Uplus (j - 1))) (velocity (Uminus j))
    (pplus (j - 1)) (pminus j) (aFace (j - 1)) (θFace (j - 1))
  let piR := interfacePress (velocity (Uplus j)) (velocity (Uminus (j + 1)))
    (pplus j) (pminus (j + 1)) (aFace j) (θFace j)
  let fL := uL • upwindSelect uL (Uplus (j - 1)) (Uminus j) + (0, piL, piL * uL)
  let fR := uR • upwindSelect uR (Uplus j) (Uminus (j + 1)) + (0, piR, piR * uR)
  let gL := interfaceGravityFlux dx (Uplus (j - 1)).1 (Uminus j).1 (φ (j - 1)) (φ j)
  let gR := interfaceGravityFlux dx (Uplus j).1 (Uminus (j + 1)).1 (φ j) (φ (j + 1))
  let S : ℝ × ℝ × ℝ := (0, -(gR + gL) / 2, -(uR * gR + uL * gL) / 2)
  U j - (dt / dx) • (fR - fL) + dt • S

/-- Definitional unfolding of `musclFslpStep`. -/
theorem musclFslpStep_def (dt dx : ℝ) (U Uminus Uplus : ℤ → ℝ × ℝ × ℝ)
    (pminus pplus φ aFace θFace : ℤ → ℝ) (j : ℤ) :
    musclFslpStep dt dx U Uminus Uplus pminus pplus φ aFace θFace j =
      let uL := interfaceVel (velocity (Uplus (j - 1))) (velocity (Uminus j))
        (pplus (j - 1)) (pminus j) (Uplus (j - 1)).1 (Uminus j).1 (φ (j - 1)) (φ j)
        (aFace (j - 1))
      let uR := interfaceVel (velocity (Uplus j)) (velocity (Uminus (j + 1)))
        (pplus j) (pminus (j + 1)) (Uplus j).1 (Uminus (j + 1)).1 (φ j) (φ (j + 1)) (aFace j)
      let piL := interfacePress (velocity (Uplus (j - 1))) (velocity (Uminus j))
        (pplus (j - 1)) (pminus j) (aFace (j - 1)) (θFace (j - 1))
      let piR := interfacePress (velocity (Uplus j)) (velocity (Uminus (j + 1)))
        (pplus j) (pminus (j + 1)) (aFace j) (θFace j)
      let fL := uL • upwindSelect uL (Uplus (j - 1)) (Uminus j) + (0, piL, piL * uL)
      let fR := uR • upwindSelect uR (Uplus j) (Uminus (j + 1)) + (0, piR, piR * uR)
      let gL := interfaceGravityFlux dx (Uplus (j - 1)).1 (Uminus j).1 (φ (j - 1)) (φ j)
      let gR := interfaceGravityFlux dx (Uplus j).1 (Uminus (j + 1)).1 (φ j) (φ (j + 1))
      let S : ℝ × ℝ × ℝ := (0, -(gR + gL) / 2, -(uR * gR + uL * gL) / 2)
      U j - (dt / dx) • (fR - fL) + dt • S := rfl

private lemma int_two_mul_div_two (j : ℤ) : (2 * j) % 2 = 0 ∧ (2 * j) / 2 = j := by
  omega

private lemma int_two_mul_add_one_div_two (j : ℤ) :
    (2 * j + 1) % 2 = 1 ∧ (2 * j + 1) / 2 = j := by
  omega

private lemma int_two_mul_sub_one_div_two (j : ℤ) :
    (2 * j - 1) % 2 = 1 ∧ (2 * j - 1) / 2 = j - 1 := by
  omega

private lemma int_two_mul_add_two_div_two (j : ℤ) :
    (2 * j + 2) % 2 = 0 ∧ (2 * j + 2) / 2 = j + 1 := by
  omega

/-- Half-step midpoint identity: whenever $\mathbf{U}_j = \frac{1}{2}\mathbf{U}_{j-1/2,+} +
\frac{1}{2}\mathbf{U}_{j+1/2,-}$, the second-order MUSCL–FSLP update with step $(\Delta t,
\Delta x)$ equals the arithmetic midpoint of two first-order FSLP updates on the subdivided grid
of width $\Delta x / 2$ (equivalently doubled Courant number $2\Delta t / \Delta x$). -/
theorem musclFslpStep_eq_midpoint (dt dx : ℝ) (U Uminus Uplus : ℤ → ℝ × ℝ × ℝ)
    (pminus pplus φ aFace θFace aInt θInt : ℤ → ℝ) (j : ℤ)
    (hmid : (1 / 2 : ℝ) • Uminus j + (1 / 2 : ℝ) • Uplus j = U j) :
    musclFslpStep dt dx U Uminus Uplus pminus pplus φ aFace θFace j =
      (1 / 2 : ℝ) •
          fslpStep dt (dx / 2) (subgridState Uminus Uplus) (subgridScalar pminus pplus)
            (subgridCellConst φ) (subgridFaceParam aFace aInt)
            (subgridFaceParam θFace θInt) (2 * j) +
        (1 / 2 : ℝ) •
          fslpStep dt (dx / 2) (subgridState Uminus Uplus) (subgridScalar pminus pplus)
            (subgridCellConst φ) (subgridFaceParam aFace aInt)
            (subgridFaceParam θFace θInt) (2 * j + 1) := by
  let V := subgridState Uminus Uplus
  let q := subgridScalar pminus pplus
  let ψ := subgridCellConst φ
  let aSub := subgridFaceParam aFace aInt
  let θSub := subgridFaceParam θFace θInt
  have h0 := int_two_mul_div_two j
  have h1 := int_two_mul_add_one_div_two j
  have hm := int_two_mul_sub_one_div_two j
  have h2 := int_two_mul_add_two_div_two j
  have hV0 : V (2 * j) = Uminus j := by simp [V, subgridState_def, h0.1, h0.2]
  have hV1 : V (2 * j + 1) = Uplus j := by simp [V, subgridState_def, h1.1, h1.2]
  have hVm : V (2 * j - 1) = Uplus (j - 1) := by simp [V, subgridState_def, hm.1, hm.2]
  have hV2 : V (2 * j + 2) = Uminus (j + 1) := by simp [V, subgridState_def, h2.1, h2.2]
  have hq0 : q (2 * j) = pminus j := by simp [q, subgridScalar_def, h0.1, h0.2]
  have hq1 : q (2 * j + 1) = pplus j := by simp [q, subgridScalar_def, h1.1, h1.2]
  have hqm : q (2 * j - 1) = pplus (j - 1) := by simp [q, subgridScalar_def, hm.1, hm.2]
  have hq2 : q (2 * j + 2) = pminus (j + 1) := by simp [q, subgridScalar_def, h2.1, h2.2]
  have hψ0 : ψ (2 * j) = φ j := by simp [ψ, subgridCellConst_def, h0.2]
  have hψ1 : ψ (2 * j + 1) = φ j := by simp [ψ, subgridCellConst_def, h1.2]
  have hψm : ψ (2 * j - 1) = φ (j - 1) := by simp [ψ, subgridCellConst_def, hm.2]
  have hψ2 : ψ (2 * j + 2) = φ (j + 1) := by simp [ψ, subgridCellConst_def, h2.2]
  have ha0 : aSub (2 * j) = aInt j := by simp [aSub, subgridFaceParam_def, h0.1, h0.2]
  have ha1 : aSub (2 * j + 1) = aFace j := by simp [aSub, subgridFaceParam_def, h1.1, h1.2]
  have ham : aSub (2 * j - 1) = aFace (j - 1) := by
    simp [aSub, subgridFaceParam_def, hm.1, hm.2]
  have hθ0 : θSub (2 * j) = θInt j := by simp [θSub, subgridFaceParam_def, h0.1, h0.2]
  have hθ1 : θSub (2 * j + 1) = θFace j := by simp [θSub, subgridFaceParam_def, h1.1, h1.2]
  have hθm : θSub (2 * j - 1) = θFace (j - 1) := by
    simp [θSub, subgridFaceParam_def, hm.1, hm.2]
  have huL : interfaceVelAt V q ψ aSub (2 * j - 1) =
      interfaceVel (velocity (Uplus (j - 1))) (velocity (Uminus j))
        (pplus (j - 1)) (pminus j) (Uplus (j - 1)).1 (Uminus j).1
        (φ (j - 1)) (φ j) (aFace (j - 1)) := by
    rw [interfaceVelAt_def, show 2 * j - 1 + 1 = 2 * j by omega, hVm, hV0, hqm, hq0, hψm, hψ0,
      ham]
  have huR : interfaceVelAt V q ψ aSub (2 * j + 1) =
      interfaceVel (velocity (Uplus j)) (velocity (Uminus (j + 1)))
        (pplus j) (pminus (j + 1)) (Uplus j).1 (Uminus (j + 1)).1
        (φ j) (φ (j + 1)) (aFace j) := by
    rw [interfaceVelAt_def, show 2 * j + 1 + 1 = 2 * j + 2 by omega, hV1, hV2, hq1, hq2,
      hψ1, hψ2, ha1]
  have hpL : interfacePressAt V q aSub θSub (2 * j - 1) =
      interfacePress (velocity (Uplus (j - 1))) (velocity (Uminus j))
        (pplus (j - 1)) (pminus j) (aFace (j - 1)) (θFace (j - 1)) := by
    rw [interfacePressAt_def, show 2 * j - 1 + 1 = 2 * j by omega, hVm, hV0, hqm, hq0, ham,
      hθm]
  have hpR : interfacePressAt V q aSub θSub (2 * j + 1) =
      interfacePress (velocity (Uplus j)) (velocity (Uminus (j + 1)))
        (pplus j) (pminus (j + 1)) (aFace j) (θFace j) := by
    rw [interfacePressAt_def, show 2 * j + 1 + 1 = 2 * j + 2 by omega, hV1, hV2, hq1, hq2,
      ha1, hθ1]
  have hgInt : interfaceGravityFlux (dx / 2) (V (2 * j)).1 (V (2 * j + 1)).1
      (ψ (2 * j)) (ψ (2 * j + 1)) = 0 := by
    rw [interfaceGravityFlux_def, hψ0, hψ1, sub_self, zero_div, mul_zero]
  have hgL : interfaceGravityFlux (dx / 2) (V (2 * j - 1)).1 (V (2 * j)).1
      (ψ (2 * j - 1)) (ψ (2 * j)) =
      2 * interfaceGravityFlux dx (Uplus (j - 1)).1 (Uminus j).1 (φ (j - 1)) (φ j) := by
    rw [interfaceGravityFlux_def, interfaceGravityFlux_def, hVm, hV0, hψm, hψ0]
    ring
  have hgR : interfaceGravityFlux (dx / 2) (V (2 * j + 1)).1 (V (2 * j + 1 + 1)).1
      (ψ (2 * j + 1)) (ψ (2 * j + 1 + 1)) =
      2 * interfaceGravityFlux dx (Uplus j).1 (Uminus (j + 1)).1 (φ j) (φ (j + 1)) := by
    rw [interfaceGravityFlux_def, interfaceGravityFlux_def,
      show 2 * j + 1 + 1 = 2 * j + 2 by omega, hV1, hV2, hψ1, hψ2]
    ring
  have hS0 : cellGravitySource (dx / 2) (V (2 * j - 1)).1 (V (2 * j)).1 (V (2 * j + 1)).1
      (ψ (2 * j - 1)) (ψ (2 * j)) (ψ (2 * j + 1))
      (interfaceVelAt V q ψ aSub (2 * j - 1)) (interfaceVelAt V q ψ aSub (2 * j)) =
      (0, -interfaceGravityFlux dx (Uplus (j - 1)).1 (Uminus j).1 (φ (j - 1)) (φ j),
        -(interfaceVelAt V q ψ aSub (2 * j - 1) *
          interfaceGravityFlux dx (Uplus (j - 1)).1 (Uminus j).1 (φ (j - 1)) (φ j))) := by
    rw [cellGravitySource_def, hgInt, hgL]
    ext <;> simp <;> ring
  have hS1 : cellGravitySource (dx / 2) (V (2 * j + 1 - 1)).1 (V (2 * j + 1)).1
      (V (2 * j + 1 + 1)).1 (ψ (2 * j + 1 - 1)) (ψ (2 * j + 1)) (ψ (2 * j + 1 + 1))
      (interfaceVelAt V q ψ aSub (2 * j + 1 - 1)) (interfaceVelAt V q ψ aSub (2 * j + 1)) =
      (0, -interfaceGravityFlux dx (Uplus j).1 (Uminus (j + 1)).1 (φ j) (φ (j + 1)),
        -(interfaceVelAt V q ψ aSub (2 * j + 1) *
          interfaceGravityFlux dx (Uplus j).1 (Uminus (j + 1)).1 (φ j) (φ (j + 1)))) := by
    rw [cellGravitySource_def, show 2 * j + 1 - 1 = 2 * j by omega, hgInt, hgR]
    ext <;> simp <;> ring
  rw [musclFslpStep_def]
  change _ = (1 / 2 : ℝ) • fslpStep dt (dx / 2) V q ψ aSub θSub (2 * j) +
    (1 / 2 : ℝ) • fslpStep dt (dx / 2) V q ψ aSub θSub (2 * j + 1)
  rw [fslpStep_def, fslpStep_def, NumericalAnalysis.FiniteVolume.conservativeUpdate_def,
    NumericalAnalysis.FiniteVolume.conservativeUpdate_def, hS0, hS1,
    show 2 * j + 1 - 1 = 2 * j by omega,
    show 2 * j - 1 + 1 = 2 * j by omega,
    show 2 * j + 1 + 1 = 2 * j + 2 by omega]
  have hfl :
      (interfaceVelAt V q ψ aSub (2 * j - 1) •
          upwindSelect (interfaceVelAt V q ψ aSub (2 * j - 1)) (V (2 * j - 1)) (V (2 * j)) +
        acousticInterfaceFlux V q ψ aSub θSub (2 * j - 1)) =
      (interfaceVel (velocity (Uplus (j - 1))) (velocity (Uminus j))
          (pplus (j - 1)) (pminus j) (Uplus (j - 1)).1 (Uminus j).1
          (φ (j - 1)) (φ j) (aFace (j - 1)) •
          upwindSelect
            (interfaceVel (velocity (Uplus (j - 1))) (velocity (Uminus j))
              (pplus (j - 1)) (pminus j) (Uplus (j - 1)).1 (Uminus j).1
              (φ (j - 1)) (φ j) (aFace (j - 1)))
            (Uplus (j - 1)) (Uminus j) +
        (0, interfacePress (velocity (Uplus (j - 1))) (velocity (Uminus j))
            (pplus (j - 1)) (pminus j) (aFace (j - 1)) (θFace (j - 1)),
          interfacePress (velocity (Uplus (j - 1))) (velocity (Uminus j))
            (pplus (j - 1)) (pminus j) (aFace (j - 1)) (θFace (j - 1)) *
            interfaceVel (velocity (Uplus (j - 1))) (velocity (Uminus j))
              (pplus (j - 1)) (pminus j) (Uplus (j - 1)).1 (Uminus j).1
              (φ (j - 1)) (φ j) (aFace (j - 1)))) := by
    rw [acousticInterfaceFlux_def, huL, hpL, hVm, hV0]
  have hfr :
      (interfaceVelAt V q ψ aSub (2 * j + 1) •
          upwindSelect (interfaceVelAt V q ψ aSub (2 * j + 1))
            (V (2 * j + 1)) (V (2 * j + 2)) +
        acousticInterfaceFlux V q ψ aSub θSub (2 * j + 1)) =
      (interfaceVel (velocity (Uplus j)) (velocity (Uminus (j + 1)))
          (pplus j) (pminus (j + 1)) (Uplus j).1 (Uminus (j + 1)).1
          (φ j) (φ (j + 1)) (aFace j) •
          upwindSelect
            (interfaceVel (velocity (Uplus j)) (velocity (Uminus (j + 1)))
              (pplus j) (pminus (j + 1)) (Uplus j).1 (Uminus (j + 1)).1
              (φ j) (φ (j + 1)) (aFace j))
            (Uplus j) (Uminus (j + 1)) +
        (0, interfacePress (velocity (Uplus j)) (velocity (Uminus (j + 1)))
            (pplus j) (pminus (j + 1)) (aFace j) (θFace j),
          interfacePress (velocity (Uplus j)) (velocity (Uminus (j + 1)))
            (pplus j) (pminus (j + 1)) (aFace j) (θFace j) *
            interfaceVel (velocity (Uplus j)) (velocity (Uminus (j + 1)))
              (pplus j) (pminus (j + 1)) (Uplus j).1 (Uminus (j + 1)).1
              (φ j) (φ (j + 1)) (aFace j))) := by
    rw [acousticInterfaceFlux_def, huR, hpR, hV1, hV2]
  rw [hfl, hfr, hV0, hV1, huL, huR, ← hmid]
  ext <;> simp <;> ring

/-! ### 2. Two-dimensional directional FSLP extension (Section 6.3) -/

/-- Horizontal velocity component $u = (\rho u) / \rho$ of a 2D conservative state
$(\rho, \rho u, \rho v, \rho E)$. -/
noncomputable def velocityX2D (U : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  U.2.1 / U.1

/-- Definitional unfolding of `velocityX2D`. -/
theorem velocityX2D_def (U : ℝ × ℝ × ℝ × ℝ) : velocityX2D U = U.2.1 / U.1 := rfl

/-- Vertical velocity component $v = (\rho v) / \rho$ of a 2D conservative state
$(\rho, \rho u, \rho v, \rho E)$. -/
noncomputable def velocityY2D (U : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  U.2.2.1 / U.1

/-- Definitional unfolding of `velocityY2D`. -/
theorem velocityY2D_def (U : ℝ × ℝ × ℝ × ℝ) : velocityY2D U = U.2.2.1 / U.1 := rfl

/-- 2D $x$-direction FSLP numerical flux $\mathbf{F}^{\mathrm{FSLP},x}(\mathbf{U}_L,
\mathbf{U}_R)$. -/
noncomputable def fslpFluxX2D (uL uR : ℝ × ℝ × ℝ × ℝ) (pL pR φL φR ax θx : ℝ) :
    ℝ × ℝ × ℝ × ℝ :=
  let uStar := interfaceVel (velocityX2D uL) (velocityX2D uR) pL pR uL.1 uR.1 φL φR ax
  let piStar := interfacePress (velocityX2D uL) (velocityX2D uR) pL pR ax θx
  uStar • upwindFluxSelect uStar uL uR + (0, piStar, 0, piStar * uStar)

/-- Definitional unfolding of `fslpFluxX2D`. -/
theorem fslpFluxX2D_def (uL uR : ℝ × ℝ × ℝ × ℝ) (pL pR φL φR ax θx : ℝ) :
    fslpFluxX2D uL uR pL pR φL φR ax θx =
      let uStar := interfaceVel (velocityX2D uL) (velocityX2D uR) pL pR uL.1 uR.1 φL φR ax
      let piStar := interfacePress (velocityX2D uL) (velocityX2D uR) pL pR ax θx
      uStar • upwindFluxSelect uStar uL uR + (0, piStar, 0, piStar * uStar) := rfl

/-- 2D $y$-direction FSLP numerical flux $\mathbf{G}^{\mathrm{FSLP},y}(\mathbf{U}_D,
\mathbf{U}_U)$. -/
noncomputable def fslpFluxY2D (uD uU : ℝ × ℝ × ℝ × ℝ) (pD pU φD φU ay θy : ℝ) :
    ℝ × ℝ × ℝ × ℝ :=
  let vStar := interfaceVel (velocityY2D uD) (velocityY2D uU) pD pU uD.1 uU.1 φD φU ay
  let piStar := interfacePress (velocityY2D uD) (velocityY2D uU) pD pU ay θy
  vStar • upwindFluxSelect vStar uD uU + (0, 0, piStar, piStar * vStar)

/-- Definitional unfolding of `fslpFluxY2D`. -/
theorem fslpFluxY2D_def (uD uU : ℝ × ℝ × ℝ × ℝ) (pD pU φD φU ay θy : ℝ) :
    fslpFluxY2D uD uU pD pU φD φU ay θy =
      let vStar := interfaceVel (velocityY2D uD) (velocityY2D uU) pD pU uD.1 uU.1 φD φU ay
      let piStar := interfacePress (velocityY2D uD) (velocityY2D uU) pD pU ay θy
      vStar • upwindFluxSelect vStar uD uU + (0, 0, piStar, piStar * vStar) := rfl

/-- 2D cell-centered discrete gravity source vector
$(0, -\{\rho \partial_x \phi\}_{ij}, -\{\rho \partial_y \phi\}_{ij},
-\{(\rho u \partial_x + \rho v \partial_y) \phi\}_{ij})$. -/
noncomputable def cellGravitySource2D
    (dx dy ρXm ρ0 ρXp ρYm ρYp φXm φ0 φXp φYm φYp uXL uXR vYD vYU : ℝ) :
    ℝ × ℝ × ℝ × ℝ :=
  let gXL := interfaceGravityFlux dx ρXm ρ0 φXm φ0
  let gXR := interfaceGravityFlux dx ρ0 ρXp φ0 φXp
  let gYD := interfaceGravityFlux dy ρYm ρ0 φYm φ0
  let gYU := interfaceGravityFlux dy ρ0 ρYp φ0 φYp
  (0, -(gXR + gXL) / 2, -(gYU + gYD) / 2,
    -(uXR * gXR + uXL * gXL) / 2 - (vYU * gYU + vYD * gYD) / 2)

/-- Definitional unfolding of `cellGravitySource2D`. -/
theorem cellGravitySource2D_def
    (dx dy ρXm ρ0 ρXp ρYm ρYp φXm φ0 φXp φYm φYp uXL uXR vYD vYU : ℝ) :
    cellGravitySource2D dx dy ρXm ρ0 ρXp ρYm ρYp φXm φ0 φXp φYm φYp uXL uXR vYD vYU =
      let gXL := interfaceGravityFlux dx ρXm ρ0 φXm φ0
      let gXR := interfaceGravityFlux dx ρ0 ρXp φ0 φXp
      let gYD := interfaceGravityFlux dy ρYm ρ0 φYm φ0
      let gYU := interfaceGravityFlux dy ρ0 ρYp φ0 φYp
      (0, -(gXR + gXL) / 2, -(gYU + gYD) / 2,
        -(uXR * gXR + uXL * gXL) / 2 - (vYU * gYU + vYD * gYD) / 2) := rfl

/-- 2D directional FSLP update $\mathbf{U}_{i,j}^{n+1}$ discretizing the 2D Euler equations
with gravitational potential source terms. -/
noncomputable def fslpStep2D (dt dx dy : ℝ) (U : ℤ → ℤ → ℝ × ℝ × ℝ × ℝ)
    (p φ ax ay θx θy : ℤ → ℤ → ℝ) (i j : ℤ) : ℝ × ℝ × ℝ × ℝ :=
  let uXL := interfaceVel (velocityX2D (U (i - 1) j)) (velocityX2D (U i j))
    (p (i - 1) j) (p i j) (U (i - 1) j).1 (U i j).1 (φ (i - 1) j) (φ i j) (ax (i - 1) j)
  let uXR := interfaceVel (velocityX2D (U i j)) (velocityX2D (U (i + 1) j))
    (p i j) (p (i + 1) j) (U i j).1 (U (i + 1) j).1 (φ i j) (φ (i + 1) j) (ax i j)
  let vYD := interfaceVel (velocityY2D (U i (j - 1))) (velocityY2D (U i j))
    (p i (j - 1)) (p i j) (U i (j - 1)).1 (U i j).1 (φ i (j - 1)) (φ i j) (ay i (j - 1))
  let vYU := interfaceVel (velocityY2D (U i j)) (velocityY2D (U i (j + 1)))
    (p i j) (p i (j + 1)) (U i j).1 (U i (j + 1)).1 (φ i j) (φ i (j + 1)) (ay i j)
  let piXL := interfacePress (velocityX2D (U (i - 1) j)) (velocityX2D (U i j))
    (p (i - 1) j) (p i j) (ax (i - 1) j) (θx (i - 1) j)
  let piXR := interfacePress (velocityX2D (U i j)) (velocityX2D (U (i + 1) j))
    (p i j) (p (i + 1) j) (ax i j) (θx i j)
  let piYD := interfacePress (velocityY2D (U i (j - 1))) (velocityY2D (U i j))
    (p i (j - 1)) (p i j) (ay i (j - 1)) (θy i (j - 1))
  let piYU := interfacePress (velocityY2D (U i j)) (velocityY2D (U i (j + 1)))
    (p i j) (p i (j + 1)) (ay i j) (θy i j)
  let fxL := uXL • upwindSelect uXL (U (i - 1) j) (U i j) + (0, piXL, 0, piXL * uXL)
  let fxR := uXR • upwindSelect uXR (U i j) (U (i + 1) j) + (0, piXR, 0, piXR * uXR)
  let gyD := vYD • upwindSelect vYD (U i (j - 1)) (U i j) + (0, 0, piYD, piYD * vYD)
  let gyU := vYU • upwindSelect vYU (U i j) (U i (j + 1)) + (0, 0, piYU, piYU * vYU)
  let S := cellGravitySource2D dx dy (U (i - 1) j).1 (U i j).1 (U (i + 1) j).1
    (U i (j - 1)).1 (U i (j + 1)).1 (φ (i - 1) j) (φ i j) (φ (i + 1) j)
    (φ i (j - 1)) (φ i (j + 1)) uXL uXR vYD vYU
  U i j - (dt / dx) • (fxR - fxL) - (dt / dy) • (gyU - gyD) + dt • S

/-- Definitional unfolding of `fslpStep2D`. -/
theorem fslpStep2D_def (dt dx dy : ℝ) (U : ℤ → ℤ → ℝ × ℝ × ℝ × ℝ)
    (p φ ax ay θx θy : ℤ → ℤ → ℝ) (i j : ℤ) :
    fslpStep2D dt dx dy U p φ ax ay θx θy i j =
      let uXL := interfaceVel (velocityX2D (U (i - 1) j)) (velocityX2D (U i j))
        (p (i - 1) j) (p i j) (U (i - 1) j).1 (U i j).1 (φ (i - 1) j) (φ i j) (ax (i - 1) j)
      let uXR := interfaceVel (velocityX2D (U i j)) (velocityX2D (U (i + 1) j))
        (p i j) (p (i + 1) j) (U i j).1 (U (i + 1) j).1 (φ i j) (φ (i + 1) j) (ax i j)
      let vYD := interfaceVel (velocityY2D (U i (j - 1))) (velocityY2D (U i j))
        (p i (j - 1)) (p i j) (U i (j - 1)).1 (U i j).1 (φ i (j - 1)) (φ i j) (ay i (j - 1))
      let vYU := interfaceVel (velocityY2D (U i j)) (velocityY2D (U i (j + 1)))
        (p i j) (p i (j + 1)) (U i j).1 (U i (j + 1)).1 (φ i j) (φ i (j + 1)) (ay i j)
      let piXL := interfacePress (velocityX2D (U (i - 1) j)) (velocityX2D (U i j))
        (p (i - 1) j) (p i j) (ax (i - 1) j) (θx (i - 1) j)
      let piXR := interfacePress (velocityX2D (U i j)) (velocityX2D (U (i + 1) j))
        (p i j) (p (i + 1) j) (ax i j) (θx i j)
      let piYD := interfacePress (velocityY2D (U i (j - 1))) (velocityY2D (U i j))
        (p i (j - 1)) (p i j) (ay i (j - 1)) (θy i (j - 1))
      let piYU := interfacePress (velocityY2D (U i j)) (velocityY2D (U i (j + 1)))
        (p i j) (p i (j + 1)) (ay i j) (θy i j)
      let fxL := uXL • upwindSelect uXL (U (i - 1) j) (U i j) + (0, piXL, 0, piXL * uXL)
      let fxR := uXR • upwindSelect uXR (U i j) (U (i + 1) j) + (0, piXR, 0, piXR * uXR)
      let gyD := vYD • upwindSelect vYD (U i (j - 1)) (U i j) + (0, 0, piYD, piYD * vYD)
      let gyU := vYU • upwindSelect vYU (U i j) (U i (j + 1)) + (0, 0, piYU, piYU * vYU)
      let S := cellGravitySource2D dx dy (U (i - 1) j).1 (U i j).1 (U (i + 1) j).1
        (U i (j - 1)).1 (U i (j + 1)).1 (φ (i - 1) j) (φ i j) (φ (i + 1) j)
        (φ i (j - 1)) (φ i (j + 1)) uXL uXR vYD vYU
      U i j - (dt / dx) • (fxR - fxL) - (dt / dy) • (gyU - gyD) + dt • S := rfl

/-- 2D discrete first-order hydrostatic equilibrium: vanishing velocity momenta
$(\rho u)_{i,j} = (\rho v)_{i,j} = 0$ and centered discrete pressure–gravity balance along
both coordinate axes. -/
def IsDiscreteHydrostaticEquilibrium2D (U : ℤ → ℤ → ℝ × ℝ × ℝ × ℝ)
    (p φ : ℤ → ℤ → ℝ) : Prop :=
  ∀ i j,
    (p (i + 1) j - p i j = -((U (i + 1) j).1 + (U i j).1) / 2 * (φ (i + 1) j - φ i j)) ∧
      (p i (j + 1) - p i j = -((U i (j + 1)).1 + (U i j).1) / 2 * (φ i (j + 1) - φ i j)) ∧
      (U i j).2.1 = 0 ∧ (U i j).2.2.1 = 0

/-- Characterization of `IsDiscreteHydrostaticEquilibrium2D`. -/
@[simp, grind =] theorem isDiscreteHydrostaticEquilibrium2D_iff
    (U : ℤ → ℤ → ℝ × ℝ × ℝ × ℝ) (p φ : ℤ → ℤ → ℝ) :
    IsDiscreteHydrostaticEquilibrium2D U p φ ↔
      ∀ i j,
        (p (i + 1) j - p i j =
            -((U (i + 1) j).1 + (U i j).1) / 2 * (φ (i + 1) j - φ i j)) ∧
          (p i (j + 1) - p i j =
            -((U i (j + 1)).1 + (U i j).1) / 2 * (φ i (j + 1) - φ i j)) ∧
          (U i j).2.1 = 0 ∧ (U i j).2.2.1 = 0 := Iff.rfl

/-- Well-balanced invariance of the 2D FSLP scheme `fslpStep2D` on 2D discrete hydrostatic
equilibria for $\Delta x \neq 0$ and $\Delta y \neq 0$. -/
theorem fslpStep2D_hydrostatic_invariant {U : ℤ → ℤ → ℝ × ℝ × ℝ × ℝ} {p φ : ℤ → ℤ → ℝ}
    (h : IsDiscreteHydrostaticEquilibrium2D U p φ) (dt : ℝ) {dx dy : ℝ}
    (hdx : dx ≠ 0) (hdy : dy ≠ 0) (ax ay θx θy : ℤ → ℤ → ℝ) (i j : ℤ) :
    fslpStep2D dt dx dy U p φ ax ay θx θy i j = U i j := by
  have hx0 := h i j
  have hxm := h (i - 1) j
  have hxp := h (i + 1) j
  have hym := h i (j - 1)
  have hyp := h i (j + 1)
  have hpxm := hxm.1
  have hpym := hym.2.1
  rw [sub_add_cancel] at hpxm hpym
  have hu0 : velocityX2D (U i j) = 0 := by simp [velocityX2D_def, hx0.2.2.1]
  have hum : velocityX2D (U (i - 1) j) = 0 := by simp [velocityX2D_def, hxm.2.2.1]
  have hup : velocityX2D (U (i + 1) j) = 0 := by simp [velocityX2D_def, hxp.2.2.1]
  have hv0 : velocityY2D (U i j) = 0 := by simp [velocityY2D_def, hx0.2.2.2]
  have hvm : velocityY2D (U i (j - 1)) = 0 := by simp [velocityY2D_def, hym.2.2.2]
  have hvp : velocityY2D (U i (j + 1)) = 0 := by simp [velocityY2D_def, hyp.2.2.2]
  have huXL : interfaceVel (velocityX2D (U (i - 1) j)) (velocityX2D (U i j))
      (p (i - 1) j) (p i j) (U (i - 1) j).1 (U i j).1 (φ (i - 1) j) (φ i j)
      (ax (i - 1) j) = 0 := by
    rw [interfaceVel_def, hum, hu0, hpxm]
    have hz : -((U i j).1 + (U (i - 1) j).1) / 2 * (φ i j - φ (i - 1) j) +
        ((U i j).1 + (U (i - 1) j).1) / 2 * (φ i j - φ (i - 1) j) = 0 := by ring
    rw [hz]; simp
  have huXR : interfaceVel (velocityX2D (U i j)) (velocityX2D (U (i + 1) j))
      (p i j) (p (i + 1) j) (U i j).1 (U (i + 1) j).1 (φ i j) (φ (i + 1) j) (ax i j) = 0 := by
    rw [interfaceVel_def, hu0, hup, hx0.1]
    have hz : -((U (i + 1) j).1 + (U i j).1) / 2 * (φ (i + 1) j - φ i j) +
        ((U (i + 1) j).1 + (U i j).1) / 2 * (φ (i + 1) j - φ i j) = 0 := by ring
    rw [hz]; simp
  have hvYD : interfaceVel (velocityY2D (U i (j - 1))) (velocityY2D (U i j))
      (p i (j - 1)) (p i j) (U i (j - 1)).1 (U i j).1 (φ i (j - 1)) (φ i j)
      (ay i (j - 1)) = 0 := by
    rw [interfaceVel_def, hvm, hv0, hpym]
    have hz : -((U i j).1 + (U i (j - 1)).1) / 2 * (φ i j - φ i (j - 1)) +
        ((U i j).1 + (U i (j - 1)).1) / 2 * (φ i j - φ i (j - 1)) = 0 := by ring
    rw [hz]; simp
  have hvYU : interfaceVel (velocityY2D (U i j)) (velocityY2D (U i (j + 1)))
      (p i j) (p i (j + 1)) (U i j).1 (U i (j + 1)).1 (φ i j) (φ i (j + 1)) (ay i j) = 0 := by
    rw [interfaceVel_def, hv0, hvp, hx0.2.1]
    have hz : -((U i (j + 1)).1 + (U i j).1) / 2 * (φ i (j + 1) - φ i j) +
        ((U i (j + 1)).1 + (U i j).1) / 2 * (φ i (j + 1) - φ i j) = 0 := by ring
    rw [hz]; simp
  have hpiXL : interfacePress (velocityX2D (U (i - 1) j)) (velocityX2D (U i j))
      (p (i - 1) j) (p i j) (ax (i - 1) j) (θx (i - 1) j) = (p i j + p (i - 1) j) / 2 := by
    rw [interfacePress_def, hum, hu0]; ring
  have hpiXR : interfacePress (velocityX2D (U i j)) (velocityX2D (U (i + 1) j))
      (p i j) (p (i + 1) j) (ax i j) (θx i j) = (p (i + 1) j + p i j) / 2 := by
    rw [interfacePress_def, hu0, hup]; ring
  have hpiYD : interfacePress (velocityY2D (U i (j - 1))) (velocityY2D (U i j))
      (p i (j - 1)) (p i j) (ay i (j - 1)) (θy i (j - 1)) = (p i j + p i (j - 1)) / 2 := by
    rw [interfacePress_def, hvm, hv0]; ring
  have hpiYU : interfacePress (velocityY2D (U i j)) (velocityY2D (U i (j + 1)))
      (p i j) (p i (j + 1)) (ay i j) (θy i j) = (p i (j + 1) + p i j) / 2 := by
    rw [interfacePress_def, hv0, hvp]; ring
  have hgXL : interfaceGravityFlux dx (U (i - 1) j).1 (U i j).1 (φ (i - 1) j) (φ i j) =
      -(p i j - p (i - 1) j) / dx := by
    rw [interfaceGravityFlux_def, hpxm]; field_simp [hdx]
  have hgXR : interfaceGravityFlux dx (U i j).1 (U (i + 1) j).1 (φ i j) (φ (i + 1) j) =
      -(p (i + 1) j - p i j) / dx := by
    rw [interfaceGravityFlux_def, hx0.1]; field_simp [hdx]
  have hgYD : interfaceGravityFlux dy (U i (j - 1)).1 (U i j).1 (φ i (j - 1)) (φ i j) =
      -(p i j - p i (j - 1)) / dy := by
    rw [interfaceGravityFlux_def, hpym]; field_simp [hdy]
  have hgYU : interfaceGravityFlux dy (U i j).1 (U i (j + 1)).1 (φ i j) (φ i (j + 1)) =
      -(p i (j + 1) - p i j) / dy := by
    rw [interfaceGravityFlux_def, hx0.2.1]; field_simp [hdy]
  simp only [fslpStep2D_def, cellGravitySource2D_def]
  rw [huXL, huXR, hvYD, hvYU, hpiXL, hpiXR, hpiYD, hpiYU, hgXL, hgXR, hgYD, hgYU]
  ext <;> simp <;> field_simp [hdx, hdy] <;> ring

/-- 2D directional FSLP update carrying the `+(dt / dy)` sign on the $y$-flux differences
(with normalized stencil indices and $\Delta t$ source factor). -/
noncomputable def printedFslpStep2D (dt dx dy : ℝ) (U : ℤ → ℤ → ℝ × ℝ × ℝ × ℝ)
    (p φ ax ay θx θy : ℤ → ℤ → ℝ) (i j : ℤ) : ℝ × ℝ × ℝ × ℝ :=
  let uXL := interfaceVel (velocityX2D (U (i - 1) j)) (velocityX2D (U i j))
    (p (i - 1) j) (p i j) (U (i - 1) j).1 (U i j).1 (φ (i - 1) j) (φ i j) (ax (i - 1) j)
  let uXR := interfaceVel (velocityX2D (U i j)) (velocityX2D (U (i + 1) j))
    (p i j) (p (i + 1) j) (U i j).1 (U (i + 1) j).1 (φ i j) (φ (i + 1) j) (ax i j)
  let vYD := interfaceVel (velocityY2D (U i (j - 1))) (velocityY2D (U i j))
    (p i (j - 1)) (p i j) (U i (j - 1)).1 (U i j).1 (φ i (j - 1)) (φ i j) (ay i (j - 1))
  let vYU := interfaceVel (velocityY2D (U i j)) (velocityY2D (U i (j + 1)))
    (p i j) (p i (j + 1)) (U i j).1 (U i (j + 1)).1 (φ i j) (φ i (j + 1)) (ay i j)
  let piXL := interfacePress (velocityX2D (U (i - 1) j)) (velocityX2D (U i j))
    (p (i - 1) j) (p i j) (ax (i - 1) j) (θx (i - 1) j)
  let piXR := interfacePress (velocityX2D (U i j)) (velocityX2D (U (i + 1) j))
    (p i j) (p (i + 1) j) (ax i j) (θx i j)
  let piYD := interfacePress (velocityY2D (U i (j - 1))) (velocityY2D (U i j))
    (p i (j - 1)) (p i j) (ay i (j - 1)) (θy i (j - 1))
  let piYU := interfacePress (velocityY2D (U i j)) (velocityY2D (U i (j + 1)))
    (p i j) (p i (j + 1)) (ay i j) (θy i j)
  let fxL := uXL • upwindSelect uXL (U (i - 1) j) (U i j) + (0, piXL, 0, piXL * uXL)
  let fxR := uXR • upwindSelect uXR (U i j) (U (i + 1) j) + (0, piXR, 0, piXR * uXR)
  let gyD := vYD • upwindSelect vYD (U i (j - 1)) (U i j) + (0, 0, piYD, piYD * vYD)
  let gyU := vYU • upwindSelect vYU (U i j) (U i (j + 1)) + (0, 0, piYU, piYU * vYU)
  let S := cellGravitySource2D dx dy (U (i - 1) j).1 (U i j).1 (U (i + 1) j).1
    (U i (j - 1)).1 (U i (j + 1)).1 (φ (i - 1) j) (φ i j) (φ (i + 1) j)
    (φ i (j - 1)) (φ i (j + 1)) uXL uXR vYD vYU
  U i j - (dt / dx) • (fxR - fxL) + (dt / dy) • (gyU - gyD) + dt • S

/-- Definitional unfolding of `printedFslpStep2D`. -/
theorem printedFslpStep2D_def (dt dx dy : ℝ) (U : ℤ → ℤ → ℝ × ℝ × ℝ × ℝ)
    (p φ ax ay θx θy : ℤ → ℤ → ℝ) (i j : ℤ) :
    printedFslpStep2D dt dx dy U p φ ax ay θx θy i j =
      let uXL := interfaceVel (velocityX2D (U (i - 1) j)) (velocityX2D (U i j))
        (p (i - 1) j) (p i j) (U (i - 1) j).1 (U i j).1 (φ (i - 1) j) (φ i j) (ax (i - 1) j)
      let uXR := interfaceVel (velocityX2D (U i j)) (velocityX2D (U (i + 1) j))
        (p i j) (p (i + 1) j) (U i j).1 (U (i + 1) j).1 (φ i j) (φ (i + 1) j) (ax i j)
      let vYD := interfaceVel (velocityY2D (U i (j - 1))) (velocityY2D (U i j))
        (p i (j - 1)) (p i j) (U i (j - 1)).1 (U i j).1 (φ i (j - 1)) (φ i j) (ay i (j - 1))
      let vYU := interfaceVel (velocityY2D (U i j)) (velocityY2D (U i (j + 1)))
        (p i j) (p i (j + 1)) (U i j).1 (U i (j + 1)).1 (φ i j) (φ i (j + 1)) (ay i j)
      let piXL := interfacePress (velocityX2D (U (i - 1) j)) (velocityX2D (U i j))
        (p (i - 1) j) (p i j) (ax (i - 1) j) (θx (i - 1) j)
      let piXR := interfacePress (velocityX2D (U i j)) (velocityX2D (U (i + 1) j))
        (p i j) (p (i + 1) j) (ax i j) (θx i j)
      let piYD := interfacePress (velocityY2D (U i (j - 1))) (velocityY2D (U i j))
        (p i (j - 1)) (p i j) (ay i (j - 1)) (θy i (j - 1))
      let piYU := interfacePress (velocityY2D (U i j)) (velocityY2D (U i (j + 1)))
        (p i j) (p i (j + 1)) (ay i j) (θy i j)
      let fxL := uXL • upwindSelect uXL (U (i - 1) j) (U i j) + (0, piXL, 0, piXL * uXL)
      let fxR := uXR • upwindSelect uXR (U i j) (U (i + 1) j) + (0, piXR, 0, piXR * uXR)
      let gyD := vYD • upwindSelect vYD (U i (j - 1)) (U i j) + (0, 0, piYD, piYD * vYD)
      let gyU := vYU • upwindSelect vYU (U i j) (U i (j + 1)) + (0, 0, piYU, piYU * vYU)
      let S := cellGravitySource2D dx dy (U (i - 1) j).1 (U i j).1 (U (i + 1) j).1
        (U i (j - 1)).1 (U i (j + 1)).1 (φ (i - 1) j) (φ i j) (φ (i + 1) j)
        (φ i (j - 1)) (φ i (j + 1)) uXL uXR vYD vYU
      U i j - (dt / dx) • (fxR - fxL) + (dt / dy) • (gyU - gyD) + dt • S := rfl

/-- Counterexample showing that on an admissible ideal-gas ($\gamma = 5/3$) 2D discrete
hydrostatic equilibrium ($\rho \equiv 1$, $u = v \equiv 0$, $p(i, j) = 2$ for $j \le 0$ and $1$
for $j > 0$, $\phi(i, j) = 0$ for $j \le 0$ and $1$ for $j > 0$), `printedFslpStep2D` with the
`+(dt / dy)` sign fails to preserve equilibrium for every `dt ≠ 0`, `dy ≠ 0`. -/
theorem not_printedFslpStep2D_hydrostatic_invariant
    {dt dx dy : ℝ} (hdt : dt ≠ 0) (hdy : dy ≠ 0)
    (ax ay θx θy : ℤ → ℤ → ℝ) :
    let eos := idealGasEOS (5 / 3) (by norm_num)
    let φ : ℤ → ℤ → ℝ := fun _ j ↦ if j ≤ 0 then 0 else 1
    let p : ℤ → ℤ → ℝ := fun _ j ↦ if j ≤ 0 then 2 else 1
    let U : ℤ → ℤ → ℝ × ℝ × ℝ × ℝ := fun i j ↦ (1, 0, 0, (3 / 2) * p i j)
    (∀ i j, 0 < (U i j).1 ∧ 0 < (U i j).2.2.2 ∧
      p i j = eos.pEOS (1 / (U i j).1)
        (eos.sEOS (1 / (U i j).1) ((U i j).2.2.2 / (U i j).1))) ∧
      IsDiscreteHydrostaticEquilibrium2D U p φ ∧
      printedFslpStep2D dt dx dy U p φ ax ay θx θy 0 0 ≠ U 0 0 := by
  dsimp only
  let eos := idealGasEOS (5 / 3) (by norm_num)
  let φ : ℤ → ℤ → ℝ := fun _ j ↦ if j ≤ 0 then 0 else 1
  let p : ℤ → ℤ → ℝ := fun _ j ↦ if j ≤ 0 then 2 else 1
  let U : ℤ → ℤ → ℝ × ℝ × ℝ × ℝ := fun i j ↦ (1, 0, 0, (3 / 2) * p i j)
  have hadm : ∀ i j, 0 < (U i j).1 ∧ 0 < (U i j).2.2.2 ∧
      p i j = eos.pEOS (1 / (U i j).1)
        (eos.sEOS (1 / (U i j).1) ((U i j).2.2.2 / (U i j).1)) := fun i j ↦ by
    have hp_pos : 0 < p i j := by dsimp [p]; split_ifs <;> norm_num
    have he_pos : 0 < (3 / 2 : ℝ) * p i j := by positivity
    refine ⟨by norm_num [U], by simpa [U] using he_pos, ?_⟩
    dsimp [U]
    rw [div_one, div_one, idealGasEOS_pEOS_apply (5 / 3) (by norm_num) _ one_pos,
      eos.eEOS_sEOS 1 ((3 / 2 : ℝ) * p i j) one_pos he_pos]
    ring
  have heq : IsDiscreteHydrostaticEquilibrium2D U p φ := fun i j ↦ by
    dsimp [U, p, φ]
    refine ⟨by ring, ?_, rfl, rfl⟩
    by_cases hj : j ≤ 0 <;> by_cases hj1 : j + 1 ≤ 0 <;>
      simp only [hj, hj1, ite_true, ite_false] <;> norm_num
  refine ⟨hadm, heq, fun hstep ↦ ?_⟩
  have hcomp := congrArg (fun x : ℝ × ℝ × ℝ × ℝ ↦ x.2.2.1) hstep
  simp only [printedFslpStep2D_def, cellGravitySource2D_def, velocityX2D_def, velocityY2D_def,
    interfaceVel_def, interfacePress_def, interfaceGravityFlux_def] at hcomp
  norm_num at hcomp
  have hzero : -(dt / dy) = 0 := by
    calc -(dt / dy) = -(dt / dy * (1 / 2)) + dt * (-dy⁻¹ / 2) := by ring
    _ = 0 := hcomp
  exact absurd hzero (neg_ne_zero.mpr (div_ne_zero hdt hdy))

end Papers.arxiv_2203_14596
