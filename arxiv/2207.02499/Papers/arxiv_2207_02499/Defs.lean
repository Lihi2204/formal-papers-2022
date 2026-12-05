module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcos Caso-Huerta, Antonio Degasperis,
   Priscila Leal da Silva, Sara Lombardo, Matteo Sommacal, "Periodic and solitary wave solutions
   of the long wave-short wave Yajima-Oikawa-Newell model", arXiv:2207.02499 (v1),
   https://arxiv.org/abs/2207.02499v1, DOI: https://doi.org/10.3390/fluids7070227. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Definitions and Calculus API for the Yajima-Oikawa-Newell (YON) Model

Core PDE predicates and partial-derivative calculus helpers for the coupled long wave-short wave
Yajima-Oikawa (YO), Newell (N), and Yajima-Oikawa-Newell (YON) models from
`arXiv:2207.02499v1`.

## Main declarations

- `dx`, `dt`, `dxx`: first- and second-order spacetime partial derivatives along coordinate lines.
- `yonEq1`, `yonEq2`, `IsYONSolveAt`, `IsYONSolveOn`, `IsYONSolve`: the YON PDE residuals and
  classical solution predicates with explicit differentiability guards.
- `yoEq1`, `yoEq2`, `IsYOSolveAt`, `IsYOSolveOn`, `IsYOSolve`: the Yajima-Oikawa system.
- `newellEq1`, `newellEq2`, `IsNewellSolveAt`, `IsNewellSolveOn`, `IsNewellSolve`: the Newell
  system.
- `hasDerivAt_norm_sq`, `isYONSolveAt_of_hasDerivAt`, `IsYONSolveAt.hasDerivAt_S_t`,
  `IsYONSolveAt.hasDerivAt_L_t`, `isYONSolve_zero_const`, `isYONSolve_const_of_dispersion`:
  derivative identities and elementary solution witnesses.

## Source correspondence

- `YON_fluids_arXiv.tex` (`arXiv:2207.02499v1`):
  - `\eqref{YO}` (`YON_fluids_arXiv.tex:78`): `yoEq1`, `yoEq2`, `IsYOSolveAt`, `IsYOSolve`.
  - `\eqref{N}` (`YON_fluids_arXiv.tex:84-85`): `newellEq1`, `newellEq2`, `IsNewellSolveAt`,
    `IsNewellSolve`.
  - `\eqref{YON}` (`YON_fluids_arXiv.tex:92-93`): `yonEq1`, `yonEq2`, `IsYONSolveAt`,
    `IsYONSolveOn`, `IsYONSolve`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_02499

open Filter Topology

/-! ### Spacetime partial derivatives -/

section PartialDerivatives

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- First spatial partial derivative `∂_x f(x, t)` along the first coordinate. -/
noncomputable def dx (f : ℝ → ℝ → E) (x t : ℝ) : E :=
  deriv (fun ξ ↦ f ξ t) x

/-- First temporal partial derivative `∂_t f(x, t)` along the second coordinate. -/
noncomputable def dt (f : ℝ → ℝ → E) (x t : ℝ) : E :=
  deriv (fun τ ↦ f x τ) t

/-- Second spatial partial derivative `∂_x² f(x, t)` along the first coordinate. -/
noncomputable def dxx (f : ℝ → ℝ → E) (x t : ℝ) : E :=
  deriv (fun ξ ↦ dx f ξ t) x

/-- Unfolding identity for `dx`. -/
theorem dx_def (f : ℝ → ℝ → E) :
    dx f = fun x t ↦ deriv (fun ξ ↦ f ξ t) x := by
  rfl

/-- Pointwise evaluation of `dx`. -/
@[simp, grind =]
theorem dx_apply (f : ℝ → ℝ → E) (x t : ℝ) :
    dx f x t = deriv (fun ξ ↦ f ξ t) x := by
  rfl

/-- Unfolding identity for `dt`. -/
theorem dt_def (f : ℝ → ℝ → E) :
    dt f = fun x t ↦ deriv (fun τ ↦ f x τ) t := by
  rfl

/-- Pointwise evaluation of `dt`. -/
@[simp, grind =]
theorem dt_apply (f : ℝ → ℝ → E) (x t : ℝ) :
    dt f x t = deriv (fun τ ↦ f x τ) t := by
  rfl

/-- Unfolding identity for `dxx`. -/
theorem dxx_def (f : ℝ → ℝ → E) :
    dxx f = fun x t ↦ deriv (fun ξ ↦ dx f ξ t) x := by
  rfl

/-- Pointwise evaluation of `dxx`. -/
@[simp, grind =]
theorem dxx_apply (f : ℝ → ℝ → E) (x t : ℝ) :
    dxx f x t = deriv (fun ξ ↦ dx f ξ t) x := by
  rfl

/-- Value of `dx` from a `HasDerivAt` witness in `x`. -/
theorem dx_eq_of_hasDerivAt {f : ℝ → ℝ → E} {x t : ℝ} {v : E}
    (h : HasDerivAt (fun ξ ↦ f ξ t) v x) : dx f x t = v :=
  h.deriv

/-- Value of `dt` from a `HasDerivAt` witness in `t`. -/
theorem dt_eq_of_hasDerivAt {f : ℝ → ℝ → E} {x t : ℝ} {v : E}
    (h : HasDerivAt (fun τ ↦ f x τ) v t) : dt f x t = v :=
  h.deriv

/-- Value and differentiability of `dx f · t` from an eventual `HasDerivAt` witness in `x`. -/
theorem dxx_eq_of_hasDerivAt_eventually {f : ℝ → ℝ → E} {fx : ℝ → E} {x t : ℝ} {v : E}
    (hfx : ∀ᶠ ξ in 𝓝 x, HasDerivAt (fun u ↦ f u t) (fx ξ) ξ)
    (hv : HasDerivAt fx v x) :
    DifferentiableAt ℝ (fun ξ ↦ dx f ξ t) x ∧ dxx f x t = v := by
  have hcongr : (fun ξ ↦ dx f ξ t) =ᶠ[𝓝 x] fx :=
    hfx.mono fun ξ hξ ↦ hξ.deriv
  have hd : HasDerivAt (fun ξ ↦ dx f ξ t) v x := hv.congr_of_eventuallyEq hcongr
  exact ⟨hd.differentiableAt, hd.deriv⟩

end PartialDerivatives

/-! ### Norm-squared derivative helpers for complex fields -/

/-- Derivative of `t ↦ ‖f t‖ ^ 2` for a complex-valued function of a real variable. -/
theorem hasDerivAt_norm_sq {f : ℝ → ℂ} {f' : ℂ} {x : ℝ}
    (hf : HasDerivAt f f' x) :
    HasDerivAt (fun ξ ↦ ‖f ξ‖ ^ 2) (2 * (starRingEnd ℂ (f x) * f').re) x := by
  have hre : HasDerivAt (fun ξ ↦ (f ξ).re) f'.re x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hf
  have him : HasDerivAt (fun ξ ↦ (f ξ).im) f'.im x :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hf
  have hsq : HasDerivAt (fun ξ ↦ (f ξ).re ^ 2 + (f ξ).im ^ 2)
      (2 * (f x).re ^ (2 - 1) * f'.re + 2 * (f x).im ^ (2 - 1) * f'.im) x :=
    (hre.pow 2).add (him.pow 2)
  refine (hsq.congr_of_eventuallyEq ?_).congr_deriv ?_
  · refine Filter.Eventually.of_forall fun ξ ↦ ?_
    dsimp only
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  · simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring

/-- Pointwise derivative identity for `2 * deriv (fun ξ ↦ ‖S ξ t‖ ^ 2) x`. -/
theorem two_mul_deriv_norm_sq {S : ℝ → ℝ → ℂ} {x t : ℝ}
    (hS : DifferentiableAt ℝ (fun ξ ↦ S ξ t) x) :
    2 * deriv (fun ξ ↦ ‖S ξ t‖ ^ 2) x =
      4 * (starRingEnd ℂ (S x t) * dx S x t).re := by
  have h := hasDerivAt_norm_sq hS.hasDerivAt
  rw [h.deriv, dx_apply]
  ring

/-! ### PDE equations and solution predicates -/

/-- First YON equation residual `i S_t + S_{xx} + (i α L_x + α² L² - β L - 2 α |S|²) S`. -/
noncomputable def yonEq1 (α β : ℝ) (S : ℝ → ℝ → ℂ) (L : ℝ → ℝ → ℝ) (x t : ℝ) : ℂ :=
  Complex.I * dt S x t + dxx S x t +
    (Complex.I * (α : ℂ) * ((dx L x t : ℝ) : ℂ) +
      (((α ^ 2 * L x t ^ 2 - β * L x t - 2 * α * ‖S x t‖ ^ 2 : ℝ) : ℂ))) * S x t

/-- Unfolding identity for `yonEq1`. -/
theorem yonEq1_def (α β : ℝ) (S : ℝ → ℝ → ℂ) (L : ℝ → ℝ → ℝ) :
    yonEq1 α β S L = fun x t ↦
      Complex.I * dt S x t + dxx S x t +
        (Complex.I * (α : ℂ) * ((dx L x t : ℝ) : ℂ) +
          (((α ^ 2 * L x t ^ 2 - β * L x t - 2 * α * ‖S x t‖ ^ 2 : ℝ) : ℂ))) * S x t := by
  rfl

/-- Pointwise evaluation of `yonEq1`. -/
@[simp, grind =]
theorem yonEq1_apply (α β : ℝ) (S : ℝ → ℝ → ℂ) (L : ℝ → ℝ → ℝ) (x t : ℝ) :
    yonEq1 α β S L x t =
      Complex.I * dt S x t + dxx S x t +
        (Complex.I * (α : ℂ) * ((dx L x t : ℝ) : ℂ) +
          (((α ^ 2 * L x t ^ 2 - β * L x t - 2 * α * ‖S x t‖ ^ 2 : ℝ) : ℂ))) * S x t := by
  rfl

/-- Second YON equation residual `L_t - 2 (|S|²)_x`. -/
noncomputable def yonEq2 (S : ℝ → ℝ → ℂ) (L : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  dt L x t - 2 * deriv (fun ξ ↦ ‖S ξ t‖ ^ 2) x

/-- Unfolding identity for `yonEq2`. -/
theorem yonEq2_def (S : ℝ → ℝ → ℂ) (L : ℝ → ℝ → ℝ) :
    yonEq2 S L = fun x t ↦ dt L x t - 2 * deriv (fun ξ ↦ ‖S ξ t‖ ^ 2) x := by
  rfl

/-- Pointwise evaluation of `yonEq2`. -/
@[simp, grind =]
theorem yonEq2_apply (S : ℝ → ℝ → ℂ) (L : ℝ → ℝ → ℝ) (x t : ℝ) :
    yonEq2 S L x t = dt L x t - 2 * deriv (fun ξ ↦ ‖S ξ t‖ ^ 2) x := by
  rfl

/-- Pointwise classical solution predicate for the YON model at `(x, t)` with differentiability
guards on `S_t`, `S_x`, `S_{xx}`, `L_x`, and `L_t`. -/
def IsYONSolveAt (α β : ℝ) (S : ℝ → ℝ → ℂ) (L : ℝ → ℝ → ℝ) (x t : ℝ) : Prop :=
  DifferentiableAt ℝ (fun τ ↦ S x τ) t ∧
    DifferentiableAt ℝ (fun ξ ↦ S ξ t) x ∧
    DifferentiableAt ℝ (fun ξ ↦ dx S ξ t) x ∧
    DifferentiableAt ℝ (fun ξ ↦ L ξ t) x ∧
    DifferentiableAt ℝ (fun τ ↦ L x τ) t ∧
    yonEq1 α β S L x t = 0 ∧
    yonEq2 S L x t = 0

/-- Unfolding identity for `IsYONSolveAt`. -/
theorem isYONSolveAt_def (α β : ℝ) (S : ℝ → ℝ → ℂ) (L : ℝ → ℝ → ℝ) (x t : ℝ) :
    IsYONSolveAt α β S L x t =
      (DifferentiableAt ℝ (fun τ ↦ S x τ) t ∧
        DifferentiableAt ℝ (fun ξ ↦ S ξ t) x ∧
        DifferentiableAt ℝ (fun ξ ↦ dx S ξ t) x ∧
        DifferentiableAt ℝ (fun ξ ↦ L ξ t) x ∧
        DifferentiableAt ℝ (fun τ ↦ L x τ) t ∧
        yonEq1 α β S L x t = 0 ∧
        yonEq2 S L x t = 0) := by
  rfl

/-- Logical characterization of `IsYONSolveAt`. -/
@[simp, grind =]
theorem isYONSolveAt_iff {α β : ℝ} {S : ℝ → ℝ → ℂ} {L : ℝ → ℝ → ℝ} {x t : ℝ} :
    IsYONSolveAt α β S L x t ↔
      DifferentiableAt ℝ (fun τ ↦ S x τ) t ∧
        DifferentiableAt ℝ (fun ξ ↦ S ξ t) x ∧
        DifferentiableAt ℝ (fun ξ ↦ dx S ξ t) x ∧
        DifferentiableAt ℝ (fun ξ ↦ L ξ t) x ∧
        DifferentiableAt ℝ (fun τ ↦ L x τ) t ∧
        yonEq1 α β S L x t = 0 ∧
        yonEq2 S L x t = 0 := by
  rw [isYONSolveAt_def]

/-- Classical solution predicate for the YON model on a spacetime set `Ω ⊆ ℝ × ℝ`. -/
def IsYONSolveOn (α β : ℝ) (S : ℝ → ℝ → ℂ) (L : ℝ → ℝ → ℝ) (Ω : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ Ω, IsYONSolveAt α β S L p.1 p.2

/-- Logical characterization of `IsYONSolveOn`. -/
@[simp, grind =]
theorem isYONSolveOn_iff {α β : ℝ} {S : ℝ → ℝ → ℂ} {L : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)} :
    IsYONSolveOn α β S L Ω ↔ ∀ p ∈ Ω, IsYONSolveAt α β S L p.1 p.2 := by
  rfl

/-- Global classical solution predicate for the YON model on all of `ℝ × ℝ`. -/
def IsYONSolve (α β : ℝ) (S : ℝ → ℝ → ℂ) (L : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t : ℝ, IsYONSolveAt α β S L x t

/-- Logical characterization of `IsYONSolve`. -/
@[simp, grind =]
theorem isYONSolve_iff {α β : ℝ} {S : ℝ → ℝ → ℂ} {L : ℝ → ℝ → ℝ} :
    IsYONSolve α β S L ↔ ∀ x t : ℝ, IsYONSolveAt α β S L x t := by
  rfl

/-- Restrict a global YON solution to any spacetime subset `Ω`. -/
theorem IsYONSolve.isYONSolveOn {α β : ℝ} {S : ℝ → ℝ → ℂ} {L : ℝ → ℝ → ℝ}
    (h : IsYONSolve α β S L) (Ω : Set (ℝ × ℝ)) : IsYONSolveOn α β S L Ω :=
  fun p _ ↦ h p.1 p.2

/-- Restrict a YON solution from `Ω₂` to `Ω₁ ⊆ Ω₂`. -/
theorem IsYONSolveOn.mono {α β : ℝ} {S : ℝ → ℝ → ℂ} {L : ℝ → ℝ → ℝ} {Ω₁ Ω₂ : Set (ℝ × ℝ)}
    (h : IsYONSolveOn α β S L Ω₂) (hsub : Ω₁ ⊆ Ω₂) : IsYONSolveOn α β S L Ω₁ :=
  fun p hp ↦ h p (hsub hp)

/-- Construct `IsYONSolveAt` from explicit `HasDerivAt` witnesses. -/
theorem isYONSolveAt_of_hasDerivAt {α β : ℝ} {S : ℝ → ℝ → ℂ} {L : ℝ → ℝ → ℝ}
    {x t : ℝ} {St Sx Sxx : ℂ} {Lx Lt : ℝ} {SxFun : ℝ → ℂ}
    (hSt : HasDerivAt (fun τ ↦ S x τ) St t)
    (hSx_ev : ∀ᶠ ξ in 𝓝 x, HasDerivAt (fun u ↦ S u t) (SxFun ξ) ξ)
    (hSx_val : SxFun x = Sx)
    (hSxx : HasDerivAt SxFun Sxx x)
    (hLx : HasDerivAt (fun ξ ↦ L ξ t) Lx x)
    (hLt : HasDerivAt (fun τ ↦ L x τ) Lt t)
    (h1 : Complex.I * St + Sxx +
      (Complex.I * (α : ℂ) * (Lx : ℂ) +
        (((α ^ 2 * L x t ^ 2 - β * L x t - 2 * α * ‖S x t‖ ^ 2 : ℝ) : ℂ))) * S x t = 0)
    (h2 : Lt - 4 * (starRingEnd ℂ (S x t) * Sx).re = 0) :
    IsYONSolveAt α β S L x t := by
  have hSx : HasDerivAt (fun ξ ↦ S ξ t) Sx x := hSx_val ▸ hSx_ev.self_of_nhds
  obtain ⟨hdxDiff, hdxx⟩ := dxx_eq_of_hasDerivAt_eventually hSx_ev hSxx
  have hnorm : deriv (fun ξ ↦ ‖S ξ t‖ ^ 2) x = 2 * (starRingEnd ℂ (S x t) * Sx).re :=
    (hasDerivAt_norm_sq hSx).deriv
  refine ⟨hSt.differentiableAt, hSx.differentiableAt, hdxDiff, hLx.differentiableAt,
    hLt.differentiableAt, ?_, ?_⟩
  · simp only [yonEq1_apply, dt_eq_of_hasDerivAt hSt, hdxx, dx_eq_of_hasDerivAt hLx]
    exact h1
  · simp only [yonEq2_apply, dt_eq_of_hasDerivAt hLt, hnorm]
    linarith

/-- Extract the explicit `HasDerivAt` formula for `S_t` from `IsYONSolveAt`. -/
theorem IsYONSolveAt.hasDerivAt_S_t {α β : ℝ} {S : ℝ → ℝ → ℂ} {L : ℝ → ℝ → ℝ} {x t : ℝ}
    (h : IsYONSolveAt α β S L x t) :
    HasDerivAt (fun τ ↦ S x τ)
      (Complex.I * (dxx S x t +
        (Complex.I * (α : ℂ) * ((dx L x t : ℝ) : ℂ) +
          (((α ^ 2 * L x t ^ 2 - β * L x t - 2 * α * ‖S x t‖ ^ 2 : ℝ) : ℂ))) * S x t)) t := by
  rcases h with ⟨hSt, _, _, _, _, h1, _⟩
  rw [yonEq1_apply] at h1
  have hdt : dt S x t = Complex.I * (dxx S x t +
      (Complex.I * (α : ℂ) * ((dx L x t : ℝ) : ℂ) +
        (((α ^ 2 * L x t ^ 2 - β * L x t - 2 * α * ‖S x t‖ ^ 2 : ℝ) : ℂ))) * S x t) := by
    calc dt S x t
        = -Complex.I * (Complex.I * dt S x t) := by
          rw [← mul_assoc]; simp
      _ = -Complex.I * (-(dxx S x t +
            (Complex.I * (α : ℂ) * ((dx L x t : ℝ) : ℂ) +
              (((α ^ 2 * L x t ^ 2 - β * L x t - 2 * α * ‖S x t‖ ^ 2 : ℝ) : ℂ))) * S x t)) := by
          congr 1
          rw [add_assoc] at h1
          exact eq_neg_of_add_eq_zero_left h1
      _ = Complex.I * (dxx S x t +
            (Complex.I * (α : ℂ) * ((dx L x t : ℝ) : ℂ) +
              (((α ^ 2 * L x t ^ 2 - β * L x t - 2 * α * ‖S x t‖ ^ 2 : ℝ) : ℂ))) * S x t) := by
          ring
  rw [dt_apply] at hdt
  exact hdt ▸ hSt.hasDerivAt

/-- Extract the explicit `HasDerivAt` formula for `L_t` from `IsYONSolveAt`. -/
theorem IsYONSolveAt.hasDerivAt_L_t {α β : ℝ} {S : ℝ → ℝ → ℂ} {L : ℝ → ℝ → ℝ} {x t : ℝ}
    (h : IsYONSolveAt α β S L x t) :
    HasDerivAt (fun τ ↦ L x τ) (4 * (starRingEnd ℂ (S x t) * dx S x t).re) t := by
  rcases h with ⟨_, hSx, _, _, hLt, _, h2⟩
  rw [yonEq2_apply, two_mul_deriv_norm_sq hSx] at h2
  have hdt : dt L x t = 4 * (starRingEnd ℂ (S x t) * dx S x t).re := sub_eq_zero.mp h2
  rw [dt_apply] at hdt
  exact hdt ▸ hLt.hasDerivAt

/-- Transfer `IsYONSolveAt` across locally identical functions in `x` and `t`. -/
theorem IsYONSolveAt.congr_local {α β : ℝ} {S₁ S₂ : ℝ → ℝ → ℂ} {L₁ L₂ : ℝ → ℝ → ℝ} {x t : ℝ}
    (h : IsYONSolveAt α β S₁ L₁ x t)
    (hSt_eq : (fun τ ↦ S₁ x τ) =ᶠ[𝓝 t] (fun τ ↦ S₂ x τ))
    (hSx_eq : (fun ξ ↦ S₁ ξ t) =ᶠ[𝓝 x] (fun ξ ↦ S₂ ξ t))
    (hLt_eq : (fun τ ↦ L₁ x τ) =ᶠ[𝓝 t] (fun τ ↦ L₂ x τ))
    (hLx_eq : (fun ξ ↦ L₁ ξ t) =ᶠ[𝓝 x] (fun ξ ↦ L₂ ξ t)) :
    IsYONSolveAt α β S₂ L₂ x t := by
  rcases h with ⟨hSt, hSx, hSxx, hLx, hLt, h1, h2⟩
  have hS_xt : S₁ x t = S₂ x t := hSt_eq.eq_of_nhds
  have hL_xt : L₁ x t = L₂ x t := hLt_eq.eq_of_nhds
  have hdxS_ev : (fun ξ ↦ dx S₁ ξ t) =ᶠ[𝓝 x] (fun ξ ↦ dx S₂ ξ t) := by
    filter_upwards [eventually_eventually_nhds.mpr hSx_eq] with ξ hξ
    exact Filter.EventuallyEq.deriv_eq hξ
  have hdxxS : dxx S₁ x t = dxx S₂ x t := hdxS_ev.deriv_eq
  have hdtS : dt S₁ x t = dt S₂ x t := hSt_eq.deriv_eq
  have hdxL : dx L₁ x t = dx L₂ x t := hLx_eq.deriv_eq
  have hdtL : dt L₁ x t = dt L₂ x t := hLt_eq.deriv_eq
  have hnorm_deriv :
      deriv (fun ξ ↦ ‖S₁ ξ t‖ ^ 2) x = deriv (fun ξ ↦ ‖S₂ ξ t‖ ^ 2) x := by
    refine Filter.EventuallyEq.deriv_eq ?_
    exact hSx_eq.mono fun ξ hξ ↦ congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) hξ
  refine ⟨hSt.congr_of_eventuallyEq hSt_eq.symm, hSx.congr_of_eventuallyEq hSx_eq.symm,
    hSxx.congr_of_eventuallyEq hdxS_ev.symm, hLx.congr_of_eventuallyEq hLx_eq.symm,
    hLt.congr_of_eventuallyEq hLt_eq.symm, ?_, ?_⟩
  · simpa only [yonEq1_apply, ← hdtS, ← hdxxS, ← hdxL, ← hS_xt, ← hL_xt] using h1
  · simpa only [yonEq2_apply, ← hdtL, ← hnorm_deriv] using h2

/-! ### Yajima-Oikawa and Newell models -/

/-- First Yajima-Oikawa equation residual `i S_t + S_{xx} - L S`. -/
noncomputable def yoEq1 (S : ℝ → ℝ → ℂ) (L : ℝ → ℝ → ℝ) (x t : ℝ) : ℂ :=
  Complex.I * dt S x t + dxx S x t - ((L x t : ℝ) : ℂ) * S x t

/-- Pointwise evaluation of `yoEq1`. -/
@[simp, grind =]
theorem yoEq1_apply (S : ℝ → ℝ → ℂ) (L : ℝ → ℝ → ℝ) (x t : ℝ) :
    yoEq1 S L x t = Complex.I * dt S x t + dxx S x t - ((L x t : ℝ) : ℂ) * S x t := by
  rfl

/-- Second Yajima-Oikawa equation residual `L_t - 2 (|S|²)_x`. -/
noncomputable def yoEq2 (S : ℝ → ℝ → ℂ) (L : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  dt L x t - 2 * deriv (fun ξ ↦ ‖S ξ t‖ ^ 2) x

/-- Pointwise evaluation of `yoEq2`. -/
@[simp, grind =]
theorem yoEq2_apply (S : ℝ → ℝ → ℂ) (L : ℝ → ℝ → ℝ) (x t : ℝ) :
    yoEq2 S L x t = dt L x t - 2 * deriv (fun ξ ↦ ‖S ξ t‖ ^ 2) x := by
  rfl

/-- Pointwise classical solution predicate for the Yajima-Oikawa system `(YO)`. -/
def IsYOSolveAt (S : ℝ → ℝ → ℂ) (L : ℝ → ℝ → ℝ) (x t : ℝ) : Prop :=
  DifferentiableAt ℝ (fun τ ↦ S x τ) t ∧
    DifferentiableAt ℝ (fun ξ ↦ S ξ t) x ∧
    DifferentiableAt ℝ (fun ξ ↦ dx S ξ t) x ∧
    DifferentiableAt ℝ (fun ξ ↦ L ξ t) x ∧
    DifferentiableAt ℝ (fun τ ↦ L x τ) t ∧
    yoEq1 S L x t = 0 ∧
    yoEq2 S L x t = 0

/-- Unfolding identity for `IsYOSolveAt`. -/
theorem isYOSolveAt_def (S : ℝ → ℝ → ℂ) (L : ℝ → ℝ → ℝ) (x t : ℝ) :
    IsYOSolveAt S L x t =
      (DifferentiableAt ℝ (fun τ ↦ S x τ) t ∧
        DifferentiableAt ℝ (fun ξ ↦ S ξ t) x ∧
        DifferentiableAt ℝ (fun ξ ↦ dx S ξ t) x ∧
        DifferentiableAt ℝ (fun ξ ↦ L ξ t) x ∧
        DifferentiableAt ℝ (fun τ ↦ L x τ) t ∧
        yoEq1 S L x t = 0 ∧
        yoEq2 S L x t = 0) := by
  rfl

/-- Logical characterization of `IsYOSolveAt`. -/
@[simp, grind =]
theorem isYOSolveAt_iff {S : ℝ → ℝ → ℂ} {L : ℝ → ℝ → ℝ} {x t : ℝ} :
    IsYOSolveAt S L x t ↔
      DifferentiableAt ℝ (fun τ ↦ S x τ) t ∧
        DifferentiableAt ℝ (fun ξ ↦ S ξ t) x ∧
        DifferentiableAt ℝ (fun ξ ↦ dx S ξ t) x ∧
        DifferentiableAt ℝ (fun ξ ↦ L ξ t) x ∧
        DifferentiableAt ℝ (fun τ ↦ L x τ) t ∧
        yoEq1 S L x t = 0 ∧
        yoEq2 S L x t = 0 := by
  rw [isYOSolveAt_def]

/-- Classical solution predicate for `(YO)` on a spacetime set `Ω`. -/
def IsYOSolveOn (S : ℝ → ℝ → ℂ) (L : ℝ → ℝ → ℝ) (Ω : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ Ω, IsYOSolveAt S L p.1 p.2

/-- Logical characterization of `IsYOSolveOn`. -/
@[simp, grind =]
theorem isYOSolveOn_iff {S : ℝ → ℝ → ℂ} {L : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)} :
    IsYOSolveOn S L Ω ↔ ∀ p ∈ Ω, IsYOSolveAt S L p.1 p.2 := by
  rfl

/-- Global classical solution predicate for `(YO)` on `ℝ × ℝ`. -/
def IsYOSolve (S : ℝ → ℝ → ℂ) (L : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t : ℝ, IsYOSolveAt S L x t

/-- Logical characterization of `IsYOSolve`. -/
@[simp, grind =]
theorem isYOSolve_iff {S : ℝ → ℝ → ℂ} {L : ℝ → ℝ → ℝ} :
    IsYOSolve S L ↔ ∀ x t : ℝ, IsYOSolveAt S L x t := by
  rfl

/-- First Newell equation residual `i S_t + S_{xx} + (i L_x + L² - 2 σ |S|²) S`. -/
noncomputable def newellEq1 (σ : ℝ) (S : ℝ → ℝ → ℂ) (L : ℝ → ℝ → ℝ) (x t : ℝ) : ℂ :=
  Complex.I * dt S x t + dxx S x t +
    (Complex.I * ((dx L x t : ℝ) : ℂ) +
      (((L x t ^ 2 - 2 * σ * ‖S x t‖ ^ 2 : ℝ) : ℂ))) * S x t

/-- Pointwise evaluation of `newellEq1`. -/
@[simp, grind =]
theorem newellEq1_apply (σ : ℝ) (S : ℝ → ℝ → ℂ) (L : ℝ → ℝ → ℝ) (x t : ℝ) :
    newellEq1 σ S L x t =
      Complex.I * dt S x t + dxx S x t +
        (Complex.I * ((dx L x t : ℝ) : ℂ) +
          (((L x t ^ 2 - 2 * σ * ‖S x t‖ ^ 2 : ℝ) : ℂ))) * S x t := by
  rfl

/-- Second Newell equation residual `L_t - 2 σ (|S|²)_x`. -/
noncomputable def newellEq2 (σ : ℝ) (S : ℝ → ℝ → ℂ) (L : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  dt L x t - 2 * σ * deriv (fun ξ ↦ ‖S ξ t‖ ^ 2) x

/-- Pointwise evaluation of `newellEq2`. -/
@[simp, grind =]
theorem newellEq2_apply (σ : ℝ) (S : ℝ → ℝ → ℂ) (L : ℝ → ℝ → ℝ) (x t : ℝ) :
    newellEq2 σ S L x t = dt L x t - 2 * σ * deriv (fun ξ ↦ ‖S ξ t‖ ^ 2) x := by
  rfl

/-- Pointwise classical solution predicate for the Newell system `(N)`. -/
def IsNewellSolveAt (σ : ℝ) (S : ℝ → ℝ → ℂ) (L : ℝ → ℝ → ℝ) (x t : ℝ) : Prop :=
  DifferentiableAt ℝ (fun τ ↦ S x τ) t ∧
    DifferentiableAt ℝ (fun ξ ↦ S ξ t) x ∧
    DifferentiableAt ℝ (fun ξ ↦ dx S ξ t) x ∧
    DifferentiableAt ℝ (fun ξ ↦ L ξ t) x ∧
    DifferentiableAt ℝ (fun τ ↦ L x τ) t ∧
    newellEq1 σ S L x t = 0 ∧
    newellEq2 σ S L x t = 0

/-- Unfolding identity for `IsNewellSolveAt`. -/
theorem isNewellSolveAt_def (σ : ℝ) (S : ℝ → ℝ → ℂ) (L : ℝ → ℝ → ℝ) (x t : ℝ) :
    IsNewellSolveAt σ S L x t =
      (DifferentiableAt ℝ (fun τ ↦ S x τ) t ∧
        DifferentiableAt ℝ (fun ξ ↦ S ξ t) x ∧
        DifferentiableAt ℝ (fun ξ ↦ dx S ξ t) x ∧
        DifferentiableAt ℝ (fun ξ ↦ L ξ t) x ∧
        DifferentiableAt ℝ (fun τ ↦ L x τ) t ∧
        newellEq1 σ S L x t = 0 ∧
        newellEq2 σ S L x t = 0) := by
  rfl

/-- Logical characterization of `IsNewellSolveAt`. -/
@[simp, grind =]
theorem isNewellSolveAt_iff {σ : ℝ} {S : ℝ → ℝ → ℂ} {L : ℝ → ℝ → ℝ} {x t : ℝ} :
    IsNewellSolveAt σ S L x t ↔
      DifferentiableAt ℝ (fun τ ↦ S x τ) t ∧
        DifferentiableAt ℝ (fun ξ ↦ S ξ t) x ∧
        DifferentiableAt ℝ (fun ξ ↦ dx S ξ t) x ∧
        DifferentiableAt ℝ (fun ξ ↦ L ξ t) x ∧
        DifferentiableAt ℝ (fun τ ↦ L x τ) t ∧
        newellEq1 σ S L x t = 0 ∧
        newellEq2 σ S L x t = 0 := by
  rw [isNewellSolveAt_def]

/-- Classical solution predicate for `(N)` on a spacetime set `Ω`. -/
def IsNewellSolveOn (σ : ℝ) (S : ℝ → ℝ → ℂ) (L : ℝ → ℝ → ℝ) (Ω : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ Ω, IsNewellSolveAt σ S L p.1 p.2

/-- Logical characterization of `IsNewellSolveOn`. -/
@[simp, grind =]
theorem isNewellSolveOn_iff {σ : ℝ} {S : ℝ → ℝ → ℂ} {L : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)} :
    IsNewellSolveOn σ S L Ω ↔ ∀ p ∈ Ω, IsNewellSolveAt σ S L p.1 p.2 := by
  rfl

/-- Global classical solution predicate for `(N)` on `ℝ × ℝ`. -/
def IsNewellSolve (σ : ℝ) (S : ℝ → ℝ → ℂ) (L : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t : ℝ, IsNewellSolveAt σ S L x t

/-- Logical characterization of `IsNewellSolve`. -/
@[simp, grind =]
theorem isNewellSolve_iff {σ : ℝ} {S : ℝ → ℝ → ℂ} {L : ℝ → ℝ → ℝ} :
    IsNewellSolve σ S L ↔ ∀ x t : ℝ, IsNewellSolveAt σ S L x t := by
  rfl

/-- Trivial constant solution `(0, L₀)` of the YON model for any background `L₀ : ℝ`. -/
theorem isYONSolve_zero_const (α β L₀ : ℝ) :
    IsYONSolve α β (fun _ _ ↦ 0) (fun _ _ ↦ L₀) := by
  intro x t
  refine isYONSolveAt_of_hasDerivAt (St := 0) (Sx := 0) (Sxx := 0) (Lx := 0) (Lt := 0)
    (SxFun := fun _ ↦ 0) (hasDerivAt_const t 0)
    (Filter.Eventually.of_forall fun _ ↦ hasDerivAt_const _ 0) rfl
    (hasDerivAt_const x 0) (hasDerivAt_const x L₀) (hasDerivAt_const t L₀) ?_ ?_ <;>
    simp

/-- Constant non-vanishing amplitude solution `(S₀, L₀)` when the dispersion relation
`α² L₀² - β L₀ - 2 α |S₀|² = 0` holds. -/
theorem isYONSolve_const_of_dispersion {α β : ℝ} {S₀ : ℂ} {L₀ : ℝ}
    (hdisp : α ^ 2 * L₀ ^ 2 - β * L₀ - 2 * α * ‖S₀‖ ^ 2 = 0) :
    IsYONSolve α β (fun _ _ ↦ S₀) (fun _ _ ↦ L₀) := by
  intro x t
  refine isYONSolveAt_of_hasDerivAt (St := 0) (Sx := 0) (Sxx := 0) (Lx := 0) (Lt := 0)
    (SxFun := fun _ ↦ 0) (hasDerivAt_const t S₀)
    (Filter.Eventually.of_forall fun _ ↦ hasDerivAt_const _ S₀) rfl
    (hasDerivAt_const x 0) (hasDerivAt_const x L₀) (hasDerivAt_const t L₀) ?_ ?_
  · simp [hdisp]
  · simp

end Papers.arxiv_2207_02499
