module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aika Tsunematsu, Kenta Nakata, Yuta Tanaka,
   Ken-ichi Maruno, "Delay reductions of the two-dimensional Toda lattice equation",
   arXiv:2201.09473 (v1), https://arxiv.org/abs/2201.09473. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Hirota Bilinear Operator and Two-Dimensional Toda Lattice Equations

This module formalizes the differential operators, Hirota bilinear $D$-operator, and the
two-dimensional Toda lattice (2DTL) equations in both characteristic coordinates `(x, y)` and
laboratory/light-cone coordinates `(t, s)` from Section 2 of Tsunematsu–Nakata–Tanaka–Maruno,
*Delay reductions of the two-dimensional Toda lattice equation* (`arXiv:2201.09473v1`).

## Main declarations

* `Papers.arxiv_2201_09473.partialX`, `Papers.arxiv_2201_09473.partialY`,
  `Papers.arxiv_2201_09473.partialXX`, `Papers.arxiv_2201_09473.partialYY`,
  `Papers.arxiv_2201_09473.partialXY`, `Papers.arxiv_2201_09473.dAlembertian`:
  first and second partial derivatives and the 1+1 wave operator `∂_t^2 - ∂_s^2` on `ℝ → ℝ → ℝ`.
* `Papers.arxiv_2201_09473.hirotaD`: Hirota's bilinear differential operator `D_x^m D_y^n f · g`
  defined via `iteratedDeriv` along `(x, x')` and `(y, y')` evaluated on the diagonal (eq. (6)).
* `Papers.arxiv_2201_09473.hirotaD_one_one_self`,
  `Papers.arxiv_2201_09473.hirotaD_two_zero_self`,
  `Papers.arxiv_2201_09473.hirotaD_zero_two_self`: explicit evaluations of `D_x D_y (f · f)`,
  `D_x^2 (f · f)`, and `D_y^2 (f · f)`, together with logarithmic second-derivative identities
  relating `(∂_x ∂_y log f)` and `(∂_t^2 - ∂_s^2) log f` to Hirota bilinear forms.
* `Papers.arxiv_2201_09473.Is2DTodaV`, `Papers.arxiv_2201_09473.Is2DTodaR`,
  `Papers.arxiv_2201_09473.Is2DTodaU`, `Papers.arxiv_2201_09473.Is2DTodaBilinear`:
  the three nonlinear forms (eqs. (1)–(3)) and the Hirota bilinear form (eq. (4)) of the 2DTL
  equation in `(x, y)` coordinates, together with their dependent-variable equivalences (eq. (5)).
* `Papers.arxiv_2201_09473.lightConeX`, `Papers.arxiv_2201_09473.lightConeY`,
  `Papers.arxiv_2201_09473.pullbackLightCone`, `Papers.arxiv_2201_09473.Is2DTodaWaveV`,
  `Papers.arxiv_2201_09473.Is2DTodaWaveR`, `Papers.arxiv_2201_09473.Is2DTodaWaveU`,
  `Papers.arxiv_2201_09473.Is2DTodaWaveBilinear`:
  the coordinate change `x = (t + s)/2`, `y = (t - s)/2` (eq. (18)), the chain-rule identity
  `(∂_t^2 - ∂_s^2)(g(t, s)) = (∂_x ∂_y f)(x, y)`, and the resulting 2DTL equations in `(t, s)`
  coordinates (eqs. (19)–(21)).

## Source correspondence

* `main.tex` (`arXiv:2201.09473v1`, Section 2, L104–L130,
  L220–L241):
  - Eq.  (eq. (1), L105–L107) -> `Is2DTodaV`
  - Eqs. (2)–(3) and transformation `r_n = u_n - u_{n+1} = log(1 + V_n)` (L109–L117) ->
    `Is2DTodaR`, `Is2DTodaU`, `is2DTodaR_of_is2DTodaV`, `is2DTodaV_of_is2DTodaR`,
    `is2DTodaR_of_is2DTodaU`
  - Eqs. (4)–(5) (L119–L126) -> `Is2DTodaBilinear`, `todaPotentialFromTau`,
    `is2DTodaV_and_potential_eq_of_bilinear`
  - Eq. (6) (L128–L130) -> `hirotaD`, `hirotaD_one_one_self`, `hirotaD_two_zero_self`,
    `hirotaD_zero_two_self`
  - Eqs. (18)–(21),  (L222–L241) -> `lightConeX`, `lightConeY`,
    `pullbackLightCone`, `dAlembertian_pullbackLightCone`, `Is2DTodaWaveV`, `Is2DTodaWaveR`,
    `Is2DTodaWaveU`, `Is2DTodaWaveBilinear`, `is2DTodaWaveV_pullbackLightCone`

## Formalization Notes

None. (In eqs. (20)–(21) at `main.tex` L233 and L238, `\partial^2 / \partial y^2` is a routine
typographical slip for `\partial^2 / \partial s^2`, matching eq. (19) at L228 and eq. (22) at L245.)
-/

public section

namespace Papers.arxiv_2201_09473

open ContDiff

/-! ### 1. Partial derivative operators on `ℝ → ℝ → ℝ` -/

/-- First partial derivative `∂f/∂x` of a two-variable real function `f : ℝ → ℝ → ℝ`. -/
noncomputable def partialX (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun x' ↦ f x' y) x

/-- First partial derivative `∂f/∂y` of a two-variable real function `f : ℝ → ℝ → ℝ`. -/
noncomputable def partialY (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun y' ↦ f x y') y

/-- Second partial derivative `∂²f/∂x²` of `f : ℝ → ℝ → ℝ`. -/
noncomputable def partialXX (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  partialX (partialX f) x y

/-- Second partial derivative `∂²f/∂y²` of `f : ℝ → ℝ → ℝ`. -/
noncomputable def partialYY (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  partialY (partialY f) x y

/-- Mixed second partial derivative `∂²f/(∂x ∂y) = ∂_x (∂_y f)` of `f : ℝ → ℝ → ℝ`. -/
noncomputable def partialXY (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  partialX (partialY f) x y

/-- The 1+1 wave (d'Alembert) operator `(∂_t² - ∂_s²) f` on `f : ℝ → ℝ → ℝ`. -/
noncomputable def dAlembertian (f : ℝ → ℝ → ℝ) (t s : ℝ) : ℝ :=
  partialXX f t s - partialYY f t s

theorem partialX_def (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    partialX f x y = deriv (fun x' ↦ f x' y) x := by rfl

theorem partialY_def (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    partialY f x y = deriv (fun y' ↦ f x y') y := by rfl

theorem partialXX_def (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    partialXX f x y = partialX (partialX f) x y := by rfl

theorem partialYY_def (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    partialYY f x y = partialY (partialY f) x y := by rfl

theorem partialXY_def (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    partialXY f x y = partialX (partialY f) x y := by rfl

theorem dAlembertian_def (f : ℝ → ℝ → ℝ) (t s : ℝ) :
    dAlembertian f t s = partialXX f t s - partialYY f t s := by rfl

@[simp]
theorem partialX_const (c x y : ℝ) : partialX (fun _ _ ↦ c) x y = 0 :=
  deriv_const x c

@[simp]
theorem partialY_const (c x y : ℝ) : partialY (fun _ _ ↦ c) x y = 0 :=
  deriv_const y c

/-- Smoothness predicate for `f : ℝ → ℝ → ℝ`, packaged via `ContDiff ℝ ∞` on `ℝ × ℝ`. -/
def Smooth2D (f : ℝ → ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ (Function.uncurry f)

@[simp]
theorem smooth2D_iff (f : ℝ → ℝ → ℝ) :
    Smooth2D f ↔ ContDiff ℝ ∞ (Function.uncurry f) := by rfl

private lemma contDiff_uncurry_of_smooth2D {f : ℝ → ℝ → ℝ} (hf : Smooth2D f) (k : ℕ) :
    ContDiff ℝ k (Function.uncurry f) :=
  hf.of_le (WithTop.coe_le_coe.mpr le_top)

private lemma differentiable_uncurry_of_smooth2D {f : ℝ → ℝ → ℝ} (hf : Smooth2D f) :
    Differentiable ℝ (Function.uncurry f) :=
  (contDiff_uncurry_of_smooth2D hf 1).differentiable one_ne_zero

private lemma hasDerivAt_fst_of_smooth2D {f : ℝ → ℝ → ℝ} (hf : Smooth2D f) (x y : ℝ) :
    HasDerivAt (fun x' ↦ f x' y) (fderiv ℝ (Function.uncurry f) (x, y) (1, 0)) x := by
  have h1 : HasFDerivAt (Function.uncurry f) (fderiv ℝ (Function.uncurry f) (x, y)) (x, y) :=
    (differentiable_uncurry_of_smooth2D hf (x, y)).hasFDerivAt
  have h2 : HasDerivAt (fun x' : ℝ ↦ (x', y)) (1, 0) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  exact h1.comp_hasDerivAt x h2

private lemma hasDerivAt_snd_of_smooth2D {f : ℝ → ℝ → ℝ} (hf : Smooth2D f) (x y : ℝ) :
    HasDerivAt (fun y' ↦ f x y') (fderiv ℝ (Function.uncurry f) (x, y) (0, 1)) y := by
  have h1 : HasFDerivAt (Function.uncurry f) (fderiv ℝ (Function.uncurry f) (x, y)) (x, y) :=
    (differentiable_uncurry_of_smooth2D hf (x, y)).hasFDerivAt
  have h2 : HasDerivAt (fun y' : ℝ ↦ (x, y')) (0, 1) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
  exact h1.comp_hasDerivAt y h2

private lemma contDiff_fderiv_of_smooth2D {f : ℝ → ℝ → ℝ} (hf : Smooth2D f) :
    ContDiff ℝ ∞ (fderiv ℝ (Function.uncurry f)) :=
  hf.fderiv_right (by simp)

/-- If `f` is smooth on `ℝ²`, its `x`-partial derivative is again smooth on `ℝ²`. -/
theorem Smooth2D.partialX {f : ℝ → ℝ → ℝ} (hf : Smooth2D f) :
    Smooth2D (Papers.arxiv_2201_09473.partialX f) := by
  rw [smooth2D_iff]
  have h_eq : Function.uncurry (Papers.arxiv_2201_09473.partialX f) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) p (1, 0) := by
    ext ⟨x, y⟩
    exact (hasDerivAt_fst_of_smooth2D hf x y).deriv
  rw [h_eq]
  exact (contDiff_fderiv_of_smooth2D hf).clm_apply contDiff_const

/-- If `f` is smooth on `ℝ²`, its `y`-partial derivative is again smooth on `ℝ²`. -/
theorem Smooth2D.partialY {f : ℝ → ℝ → ℝ} (hf : Smooth2D f) :
    Smooth2D (Papers.arxiv_2201_09473.partialY f) := by
  rw [smooth2D_iff]
  have h_eq : Function.uncurry (Papers.arxiv_2201_09473.partialY f) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) p (0, 1) := by
    ext ⟨x, y⟩
    exact (hasDerivAt_snd_of_smooth2D hf x y).deriv
  rw [h_eq]
  exact (contDiff_fderiv_of_smooth2D hf).clm_apply contDiff_const

theorem Smooth2D.hasDerivAt_x {f : ℝ → ℝ → ℝ} (hf : Smooth2D f) (x y : ℝ) :
    HasDerivAt (fun x' ↦ f x' y) (Papers.arxiv_2201_09473.partialX f x y) x := by
  have h := hasDerivAt_fst_of_smooth2D hf x y
  have hd : Papers.arxiv_2201_09473.partialX f x y =
      fderiv ℝ (Function.uncurry f) (x, y) (1, 0) := h.deriv
  rwa [hd]

theorem Smooth2D.hasDerivAt_y {f : ℝ → ℝ → ℝ} (hf : Smooth2D f) (x y : ℝ) :
    HasDerivAt (fun y' ↦ f x y') (Papers.arxiv_2201_09473.partialY f x y) y := by
  have h := hasDerivAt_snd_of_smooth2D hf x y
  have hd : Papers.arxiv_2201_09473.partialY f x y =
      fderiv ℝ (Function.uncurry f) (x, y) (0, 1) := h.deriv
  rwa [hd]

/-- Symmetry of mixed partial derivatives `∂_x (∂_y f) = ∂_y (∂_x f)` for smooth `f`. -/
theorem partialXY_eq_partialYX {f : ℝ → ℝ → ℝ} (hf : Smooth2D f) (x y : ℝ) :
    partialXY f x y = partialY (partialX f) x y := by
  let F := Function.uncurry f
  have hF1 : ∀ p : ℝ × ℝ, HasFDerivAt F (fderiv ℝ F p) p :=
    fun p ↦ (differentiable_uncurry_of_smooth2D hf p).hasFDerivAt
  have hF' : Differentiable ℝ (fderiv ℝ F) :=
    ((contDiff_fderiv_of_smooth2D hf).of_le
      (WithTop.coe_le_coe.mpr le_top : (1 : ℕ∞ω) ≤ ∞)).differentiable one_ne_zero
  have hF2 : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) (x, y)) (x, y) :=
    (hF' (x, y)).hasFDerivAt
  have hsymm := second_derivative_symmetric hF1 hF2 (1, 0) (0, 1)
  have hx_eq : (fun x' ↦ partialY f x' y) = fun x' ↦ fderiv ℝ F (x', y) (0, 1) := by
    ext x'
    exact (hasDerivAt_snd_of_smooth2D hf x' y).deriv
  have hy_eq : (fun y' ↦ partialX f x y') = fun y' ↦ fderiv ℝ F (x, y') (1, 0) := by
    ext y'
    exact (hasDerivAt_fst_of_smooth2D hf x y').deriv
  have hxy : HasDerivAt (fun x' ↦ partialY f x' y)
      ((fderiv ℝ (fderiv ℝ F) (x, y) (1, 0)) (0, 1)) x := by
    rw [hx_eq]
    have hcomp : HasDerivAt (fun x' ↦ fderiv ℝ F (x', y))
        (fderiv ℝ (fderiv ℝ F) (x, y) (1, 0)) x :=
      hF2.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))
    have hc := hcomp.clm_apply (hasDerivAt_const x (0, 1))
    rwa [ContinuousLinearMap.map_zero, add_zero] at hc
  have hyx : HasDerivAt (fun y' ↦ partialX f x y')
      ((fderiv ℝ (fderiv ℝ F) (x, y) (0, 1)) (1, 0)) y := by
    rw [hy_eq]
    have hcomp : HasDerivAt (fun y' ↦ fderiv ℝ F (x, y'))
        (fderiv ℝ (fderiv ℝ F) (x, y) (0, 1)) y :=
      hF2.comp_hasDerivAt y ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))
    have hc := hcomp.clm_apply (hasDerivAt_const y (1, 0))
    rwa [ContinuousLinearMap.map_zero, add_zero] at hc
  rw [partialXY_def, partialX_def, hxy.deriv, partialY_def, hyx.deriv, hsymm]

/-! ### 2. Hirota's bilinear $D$-operator (Equation (6)) -/

/-- **Hirota's bilinear differential operator** `D_x^m D_y^n f · g` (eq. (6) of
`arXiv:2201.09473v1`):
`(∂_x - ∂_{x'})^m (∂_y - ∂_{y'})^n f(x, y) g(x', y') |_{x'=x, y'=y}`,
realized via `iteratedDeriv m` and `iteratedDeriv n` along `(x ± s, y ± u)` at `(0, 0)`. -/
noncomputable def hirotaD (m n : ℕ) (f g : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  iteratedDeriv m
    (fun s ↦ iteratedDeriv n (fun u ↦ f (x + s) (y + u) * g (x - s) (y - u)) 0) 0

theorem hirotaD_def (m n : ℕ) (f g : ℝ → ℝ → ℝ) (x y : ℝ) :
    hirotaD m n f g x y =
      iteratedDeriv m
        (fun s ↦ iteratedDeriv n (fun u ↦ f (x + s) (y + u) * g (x - s) (y - u)) 0) 0 := by
  rfl

@[simp]
theorem hirotaD_zero_zero (f g : ℝ → ℝ → ℝ) (x y : ℝ) :
    hirotaD 0 0 f g x y = f x y * g x y := by
  simp [hirotaD]

private lemma hasDerivAt_add_shift {g : ℝ → ℝ} {g' : ℝ} (x s : ℝ)
    (hg : HasDerivAt g g' (x + s)) :
    HasDerivAt (fun s' ↦ g (x + s')) g' s := by
  have h : HasDerivAt (fun s' ↦ g (x + s')) (g' * 1) s :=
    HasDerivAt.comp s hg ((hasDerivAt_id s).const_add x)
  rwa [mul_one] at h

private lemma hasDerivAt_const_sub_id (x s : ℝ) :
    HasDerivAt (fun s' : ℝ ↦ x - s') (-1) s := by
  have h : HasDerivAt (fun s' : ℝ ↦ x - s') (0 - 1) s :=
    HasDerivAt.sub (hasDerivAt_const s x) (hasDerivAt_id s)
  rwa [zero_sub] at h

private lemma hasDerivAt_sub_shift {g : ℝ → ℝ} {g' : ℝ} (x s : ℝ)
    (hg : HasDerivAt g g' (x - s)) :
    HasDerivAt (fun s' ↦ g (x - s')) (-g') s := by
  have h : HasDerivAt (fun s' ↦ g (x - s')) (g' * (-1)) s :=
    HasDerivAt.comp s hg (hasDerivAt_const_sub_id x s)
  rwa [mul_neg, mul_one] at h

/-- Explicit expansion of `D_x D_y f · f = 2 (f (∂_x ∂_y f) - (∂_x f)(∂_y f))` for smooth `f`. -/
theorem hirotaD_one_one_self {f : ℝ → ℝ → ℝ} (hf : Smooth2D f) (x y : ℝ) :
    hirotaD 1 1 f f x y = 2 * (f x y * partialXY f x y - partialX f x y * partialY f x y) := by
  rw [hirotaD_def, iteratedDeriv_one]
  have hinner : ∀ s : ℝ,
      iteratedDeriv 1 (fun u ↦ f (x + s) (y + u) * f (x - s) (y - u)) 0 =
        partialY f (x + s) y * f (x - s) y - f (x + s) y * partialY f (x - s) y := by
    intro s
    rw [iteratedDeriv_one]
    have h1 : HasDerivAt (fun u ↦ f (x + s) (y + u)) (partialY f (x + s) y) 0 := by
      have h := hasDerivAt_add_shift y 0 (hf.hasDerivAt_y (x + s) (y + 0))
      rwa [add_zero] at h
    have h2 : HasDerivAt (fun u ↦ f (x - s) (y - u)) (-partialY f (x - s) y) 0 := by
      have h := hasDerivAt_sub_shift y 0 (hf.hasDerivAt_y (x - s) (y - 0))
      rwa [sub_zero] at h
    have hmul := h1.mul h2
    have hd : deriv (fun u ↦ f (x + s) (y + u) * f (x - s) (y - u)) 0 = _ := hmul.deriv
    rw [hd, add_zero, sub_zero]
    ring
  simp_rw [hinner]
  have hfy : Smooth2D (partialY f) := hf.partialY
  have hd1 : HasDerivAt (fun s ↦ partialY f (x + s) y) (partialXY f x y) 0 := by
    have h := hasDerivAt_add_shift x 0 (hfy.hasDerivAt_x (x + 0) y)
    rwa [add_zero, ← partialXY_def] at h
  have hd2 : HasDerivAt (fun s ↦ f (x - s) y) (-partialX f x y) 0 := by
    have h := hasDerivAt_sub_shift x 0 (hf.hasDerivAt_x (x - 0) y)
    rwa [sub_zero] at h
  have hd3 : HasDerivAt (fun s ↦ f (x + s) y) (partialX f x y) 0 := by
    have h := hasDerivAt_add_shift x 0 (hf.hasDerivAt_x (x + 0) y)
    rwa [add_zero] at h
  have hd4 : HasDerivAt (fun s ↦ partialY f (x - s) y) (-partialXY f x y) 0 := by
    have h := hasDerivAt_sub_shift x 0 (hfy.hasDerivAt_x (x - 0) y)
    rwa [sub_zero, ← partialXY_def] at h
  have hall := (hd1.mul hd2).sub (hd3.mul hd4)
  have hd : deriv (fun s ↦ partialY f (x + s) y * f (x - s) y -
      f (x + s) y * partialY f (x - s) y) 0 = _ := hall.deriv
  rw [hd, add_zero, sub_zero]
  ring

/-- Explicit expansion of `D_x^2 f · f = 2 (f (∂_x^2 f) - (∂_x f)^2)` for smooth `f`. -/
theorem hirotaD_two_zero_self {f : ℝ → ℝ → ℝ} (hf : Smooth2D f) (x y : ℝ) :
    hirotaD 2 0 f f x y = 2 * (f x y * partialXX f x y - (partialX f x y) ^ 2) := by
  rw [hirotaD_def]
  simp only [iteratedDeriv_zero, add_zero, sub_zero]
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have hfirst : deriv (fun s ↦ f (x + s) y * f (x - s) y) =
      fun s ↦ partialX f (x + s) y * f (x - s) y - f (x + s) y * partialX f (x - s) y := by
    ext s
    have h1 := hasDerivAt_add_shift x s (hf.hasDerivAt_x (x + s) y)
    have h2 := hasDerivAt_sub_shift x s (hf.hasDerivAt_x (x - s) y)
    have hd : deriv (fun s' ↦ f (x + s') y * f (x - s') y) s = _ := (h1.mul h2).deriv
    rw [hd]
    ring
  rw [hfirst]
  have hfx : Smooth2D (partialX f) := hf.partialX
  have hd1 : HasDerivAt (fun s ↦ partialX f (x + s) y) (partialXX f x y) 0 := by
    have h := hasDerivAt_add_shift x 0 (hfx.hasDerivAt_x (x + 0) y)
    rwa [add_zero, ← partialXX_def] at h
  have hd2 : HasDerivAt (fun s ↦ f (x - s) y) (-partialX f x y) 0 := by
    have h := hasDerivAt_sub_shift x 0 (hf.hasDerivAt_x (x - 0) y)
    rwa [sub_zero] at h
  have hd3 : HasDerivAt (fun s ↦ f (x + s) y) (partialX f x y) 0 := by
    have h := hasDerivAt_add_shift x 0 (hf.hasDerivAt_x (x + 0) y)
    rwa [add_zero] at h
  have hd4 : HasDerivAt (fun s ↦ partialX f (x - s) y) (-partialXX f x y) 0 := by
    have h := hasDerivAt_sub_shift x 0 (hfx.hasDerivAt_x (x - 0) y)
    rwa [sub_zero, ← partialXX_def] at h
  have hall := (hd1.mul hd2).sub (hd3.mul hd4)
  have hd : deriv (fun s ↦ partialX f (x + s) y * f (x - s) y -
      f (x + s) y * partialX f (x - s) y) 0 = _ := hall.deriv
  rw [hd, add_zero, sub_zero]
  ring

/-- Explicit expansion of `D_y^2 f · f = 2 (f (∂_y^2 f) - (∂_y f)^2)` for smooth `f`. -/
theorem hirotaD_zero_two_self {f : ℝ → ℝ → ℝ} (hf : Smooth2D f) (x y : ℝ) :
    hirotaD 0 2 f f x y = 2 * (f x y * partialYY f x y - (partialY f x y) ^ 2) := by
  rw [hirotaD_def, iteratedDeriv_zero]
  simp only [add_zero, sub_zero]
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have hfirst : deriv (fun u ↦ f x (y + u) * f x (y - u)) =
      fun u ↦ partialY f x (y + u) * f x (y - u) - f x (y + u) * partialY f x (y - u) := by
    ext u
    have h1 := hasDerivAt_add_shift y u (hf.hasDerivAt_y x (y + u))
    have h2 := hasDerivAt_sub_shift y u (hf.hasDerivAt_y x (y - u))
    have hd : deriv (fun u' ↦ f x (y + u') * f x (y - u')) u = _ := (h1.mul h2).deriv
    rw [hd]
    ring
  rw [hfirst]
  have hfy : Smooth2D (partialY f) := hf.partialY
  have hd1 : HasDerivAt (fun u ↦ partialY f x (y + u)) (partialYY f x y) 0 := by
    have h := hasDerivAt_add_shift y 0 (hfy.hasDerivAt_y x (y + 0))
    rwa [add_zero, ← partialYY_def] at h
  have hd2 : HasDerivAt (fun u ↦ f x (y - u)) (-partialY f x y) 0 := by
    have h := hasDerivAt_sub_shift y 0 (hf.hasDerivAt_y x (y - 0))
    rwa [sub_zero] at h
  have hd3 : HasDerivAt (fun u ↦ f x (y + u)) (partialY f x y) 0 := by
    have h := hasDerivAt_add_shift y 0 (hf.hasDerivAt_y x (y + 0))
    rwa [add_zero] at h
  have hd4 : HasDerivAt (fun u ↦ partialY f x (y - u)) (-partialYY f x y) 0 := by
    have h := hasDerivAt_sub_shift y 0 (hfy.hasDerivAt_y x (y - 0))
    rwa [sub_zero, ← partialYY_def] at h
  have hall := (hd1.mul hd2).sub (hd3.mul hd4)
  have hd : deriv (fun u ↦ partialY f x (y + u) * f x (y - u) -
      f x (y + u) * partialY f x (y - u)) 0 = _ := hall.deriv
  rw [hd, add_zero, sub_zero]
  ring

/-- Logarithmic mixed partial derivative identity: for smooth `f` with `f x' y' ≠ 0` everywhere,
`∂_x ∂_y (log f(x, y)) = (D_x D_y f · f)(x, y) / (2 f(x, y)^2)`. -/
theorem partialXY_log_eq_hirotaD {f : ℝ → ℝ → ℝ} (hf : Smooth2D f)
    (hne : ∀ x y, f x y ≠ 0) (x y : ℝ) :
    partialXY (fun x' y' ↦ Real.log (f x' y')) x y =
      hirotaD 1 1 f f x y / (2 * (f x y) ^ 2) := by
  have hpy : partialY (fun x' y' ↦ Real.log (f x' y')) =
      fun x' y' ↦ partialY f x' y' / f x' y' := by
    ext x' y'
    have hd := (hf.hasDerivAt_y x' y').log (hne x' y')
    rw [partialY_def, hd.deriv, div_eq_mul_inv, mul_comm]
  rw [partialXY_def, hpy, partialX_def]
  have hquot := (hf.partialY.hasDerivAt_x x y).div (hf.hasDerivAt_x x y) (hne x y)
  have hd : deriv (fun x' ↦ partialY f x' y / f x' y) x = _ := hquot.deriv
  rw [hd, hirotaD_one_one_self hf x y, partialXY_def]
  have hfx0 : f x y ≠ 0 := hne x y
  field_simp

/-- Second `x`-partial derivative of `log f` in terms of `D_x^2 f · f`. -/
theorem partialXX_log_eq_hirotaD {f : ℝ → ℝ → ℝ} (hf : Smooth2D f)
    (hne : ∀ x y, f x y ≠ 0) (x y : ℝ) :
    partialXX (fun x' y' ↦ Real.log (f x' y')) x y =
      hirotaD 2 0 f f x y / (2 * (f x y) ^ 2) := by
  have hpx : partialX (fun x' y' ↦ Real.log (f x' y')) =
      fun x' y' ↦ partialX f x' y' / f x' y' := by
    ext x' y'
    have hd := (hf.hasDerivAt_x x' y').log (hne x' y')
    rw [partialX_def, hd.deriv, div_eq_mul_inv, mul_comm]
  rw [partialXX_def, hpx, partialX_def]
  have hquot := (hf.partialX.hasDerivAt_x x y).div (hf.hasDerivAt_x x y) (hne x y)
  have hd : deriv (fun x' ↦ partialX f x' y / f x' y) x = _ := hquot.deriv
  rw [hd, hirotaD_two_zero_self hf x y, partialXX_def]
  have hfx0 : f x y ≠ 0 := hne x y
  field_simp

/-- Second `y`-partial derivative of `log f` in terms of `D_y^2 f · f`. -/
theorem partialYY_log_eq_hirotaD {f : ℝ → ℝ → ℝ} (hf : Smooth2D f)
    (hne : ∀ x y, f x y ≠ 0) (x y : ℝ) :
    partialYY (fun x' y' ↦ Real.log (f x' y')) x y =
      hirotaD 0 2 f f x y / (2 * (f x y) ^ 2) := by
  have hpy : partialY (fun x' y' ↦ Real.log (f x' y')) =
      fun x' y' ↦ partialY f x' y' / f x' y' := by
    ext x' y'
    have hd := (hf.hasDerivAt_y x' y').log (hne x' y')
    rw [partialY_def, hd.deriv, div_eq_mul_inv, mul_comm]
  rw [partialYY_def, hpy, partialY_def]
  have hquot := (hf.partialY.hasDerivAt_y x y).div (hf.hasDerivAt_y x y) (hne x y)
  have hd : deriv (fun y' ↦ partialY f x y' / f x y') y = _ := hquot.deriv
  rw [hd, hirotaD_zero_two_self hf x y, partialYY_def]
  have hfx0 : f x y ≠ 0 := hne x y
  field_simp

/-- Wave-operator logarithmic identity:
`(∂_t² - ∂_s²) log f(t, s) = (D_t² f · f - D_s² f · f) / (2 f(t, s)²)`. -/
theorem dAlembertian_log_eq_hirotaD {f : ℝ → ℝ → ℝ} (hf : Smooth2D f)
    (hne : ∀ t s, f t s ≠ 0) (t s : ℝ) :
    dAlembertian (fun t' s' ↦ Real.log (f t' s')) t s =
      (hirotaD 2 0 f f t s - hirotaD 0 2 f f t s) / (2 * (f t s) ^ 2) := by
  rw [dAlembertian_def, partialXX_log_eq_hirotaD hf hne, partialYY_log_eq_hirotaD hf hne, sub_div]

/-- Smoothness of `log (f x y)` when `f` is smooth and strictly positive everywhere. -/
theorem Smooth2D.log {f : ℝ → ℝ → ℝ} (hf : Smooth2D f) (hpos : ∀ x y, 0 < f x y) :
    Smooth2D (fun x y ↦ Real.log (f x y)) := by
  rw [smooth2D_iff]
  have heq : (Function.uncurry fun x y ↦ Real.log (f x y)) =
      fun p : ℝ × ℝ ↦ Real.log (Function.uncurry f p) := rfl
  rw [heq]
  exact ContDiff.log (smooth2D_iff f |>.mp hf) fun p ↦ (hpos p.1 p.2).ne'

/-! ### 3. Two-dimensional Toda lattice (2DTL) equations in `(x, y)` coordinates (Eqs. (1)–(5)) -/

/-- **2DTL equation in `V_n` form** (eq. (1), ):
`∂²/(∂x ∂y) log(1 + V_n(x, y)) = V_{n+1}(x, y) - 2 V_n(x, y) + V_{n-1}(x, y)` with `1 + V_n > 0`. -/
def Is2DTodaV (V : ℤ → ℝ → ℝ → ℝ) : Prop :=
  (∀ n x y, 0 < 1 + V n x y) ∧
    ∀ n x y, partialXY (fun x' y' ↦ Real.log (1 + V n x' y')) x y =
      V (n + 1) x y - 2 * V n x y + V (n - 1) x y

theorem is2DTodaV_iff (V : ℤ → ℝ → ℝ → ℝ) :
    Is2DTodaV V ↔
      (∀ n x y, 0 < 1 + V n x y) ∧
        ∀ n x y, partialXY (fun x' y' ↦ Real.log (1 + V n x' y')) x y =
          V (n + 1) x y - 2 * V n x y + V (n - 1) x y := by rfl

/-- **2DTL equation in `r_n` form** (eq. (2)):
`∂² r_n / (∂x ∂y) = e^{r_{n+1}} - 2 e^{r_n} + e^{r_{n-1}}`. -/
def Is2DTodaR (r : ℤ → ℝ → ℝ → ℝ) : Prop :=
  ∀ n x y, partialXY (r n) x y =
    Real.exp (r (n + 1) x y) - 2 * Real.exp (r n x y) + Real.exp (r (n - 1) x y)

theorem is2DTodaR_iff (r : ℤ → ℝ → ℝ → ℝ) :
    Is2DTodaR r ↔
      ∀ n x y, partialXY (r n) x y =
        Real.exp (r (n + 1) x y) - 2 * Real.exp (r n x y) + Real.exp (r (n - 1) x y) := by rfl

/-- **2DTL equation in `u_n` form** (eq. (3)):
`∂² u_n / (∂x ∂y) = e^{u_{n-1} - u_n} - e^{u_n - u_{n+1}}`. -/
def Is2DTodaU (u : ℤ → ℝ → ℝ → ℝ) : Prop :=
  ∀ n x y, partialXY (u n) x y =
    Real.exp (u (n - 1) x y - u n x y) - Real.exp (u n x y - u (n + 1) x y)

theorem is2DTodaU_iff (u : ℤ → ℝ → ℝ → ℝ) :
    Is2DTodaU u ↔
      ∀ n x y, partialXY (u n) x y =
        Real.exp (u (n - 1) x y - u n x y) - Real.exp (u n x y - u (n + 1) x y) := by rfl

/-- **2DTL equation in Hirota bilinear form** (eq. (4)):
`D_x D_y τ_n · τ_n = 2 (τ_{n+1} τ_{n-1} - τ_n²)`. -/
def Is2DTodaBilinear (τ : ℤ → ℝ → ℝ → ℝ) : Prop :=
  ∀ n x y, hirotaD 1 1 (τ n) (τ n) x y = 2 * (τ (n + 1) x y * τ (n - 1) x y - (τ n x y) ^ 2)

theorem is2DTodaBilinear_iff (τ : ℤ → ℝ → ℝ → ℝ) :
    Is2DTodaBilinear τ ↔
      ∀ n x y, hirotaD 1 1 (τ n) (τ n) x y =
        2 * (τ (n + 1) x y * τ (n - 1) x y - (τ n x y) ^ 2) := by rfl

/-- Dependent variable transformation `V_n(x, y) = ∂²/(∂x ∂y) log τ_n(x, y)` (first part of
eq. (5)). -/
noncomputable def todaPotentialFromTau (τ : ℤ → ℝ → ℝ → ℝ) (n : ℤ) (x y : ℝ) : ℝ :=
  partialXY (fun x' y' ↦ Real.log (τ n x' y')) x y

/-- Equivalence of the `V_n` and `r_n` forms of the 2DTL equation (eqs. (1)–(2)) under
`r_n = log(1 + V_n)`. -/
theorem is2DTodaR_of_is2DTodaV {V : ℤ → ℝ → ℝ → ℝ} (hV : Is2DTodaV V) :
    Is2DTodaR (fun n x y ↦ Real.log (1 + V n x y)) := by
  intro n x y
  rcases hV with ⟨hpos, heq⟩
  rw [heq n x y, Real.exp_log (hpos (n + 1) x y), Real.exp_log (hpos n x y),
    Real.exp_log (hpos (n - 1) x y)]
  ring

/-- Inverse dependent-variable transformation `V_n = e^{r_n} - 1` from eq. (2) to eq. (1). -/
theorem is2DTodaV_of_is2DTodaR {r : ℤ → ℝ → ℝ → ℝ} (hr : Is2DTodaR r) :
    Is2DTodaV (fun n x y ↦ Real.exp (r n x y) - 1) := by
  refine ⟨fun n x y ↦ by linarith [Real.exp_pos (r n x y)], fun n x y ↦ ?_⟩
  have hlog : (fun x' y' ↦ Real.log (1 + (Real.exp (r n x' y') - 1))) = r n := by
    ext x' y'
    ring_nf
    exact Real.log_exp (r n x' y')
  rw [hlog, hr n x y]
  ring

/-- Dependent-variable reduction `r_n = u_n - u_{n+1}` from the `u_n` form (eq. (3)) to the `r_n`
form (eq. (2)) for smooth lattice fields `u_n`. -/
theorem is2DTodaR_of_is2DTodaU {u : ℤ → ℝ → ℝ → ℝ} (hsm : ∀ n, Smooth2D (u n))
    (hu : Is2DTodaU u) :
    Is2DTodaR (fun n x y ↦ u n x y - u (n + 1) x y) := by
  intro n x y
  have hpy : partialY (fun x' y' ↦ u n x' y' - u (n + 1) x' y') =
      fun x' y' ↦ partialY (u n) x' y' - partialY (u (n + 1)) x' y' := by
    ext x' y'
    exact ((hsm n).hasDerivAt_y x' y' |>.sub ((hsm (n + 1)).hasDerivAt_y x' y')).deriv
  have hpxy : partialXY (fun x' y' ↦ u n x' y' - u (n + 1) x' y') x y =
      partialXY (u n) x y - partialXY (u (n + 1)) x y := by
    rw [partialXY_def, hpy, partialX_def]
    exact ((hsm n).partialY.hasDerivAt_x x y |>.sub ((hsm (n + 1)).partialY.hasDerivAt_x x y)).deriv
  rw [hpxy, hu n x y, hu (n + 1) x y]
  have hn1 : n + 1 - 1 = n := by omega
  have he1 : u (n + 1) x y - u (n + 1 + 1) x y =
      (u (n + 1) x y - u (n + 2) x y) := by
    have hn2 : n + 1 + 1 = n + 2 := by omega
    rw [hn2]
  have hexp_p : Real.exp (u (n + 1) x y - u (n + 2) x y) =
      Real.exp (u (n + 1) x y - u (n + 1 + 1) x y) := by rw [he1]
  have hexp_m : Real.exp (u (n - 1) x y - u (n - 1 + 1) x y) =
      Real.exp (u (n - 1) x y - u n x y) := by
    have hm : n - 1 + 1 = n := by omega
    rw [hm]
  rw [hn1, hexp_m, ← hexp_p]
  ring

/-- **Bilinear-to-nonlinear 2DTL transformation** (eqs. (4)–(5) → eq. (1)): if `τ_n` is smooth,
strictly positive everywhere, and satisfies the Hirota bilinear 2DTL equation (4), then
`V_n(x, y) = ∂²/(∂x ∂y) log τ_n(x, y)` satisfies both the algebraic ratio identity
`V_n = τ_{n+1} τ_{n-1} / τ_n² - 1` (eq. (5)) and the nonlinear 2DTL equation (1). -/
theorem is2DTodaV_and_potential_eq_of_bilinear {τ : ℤ → ℝ → ℝ → ℝ}
    (hsm : ∀ n, Smooth2D (τ n)) (hpos : ∀ n x y, 0 < τ n x y)
    (hbil : Is2DTodaBilinear τ) :
    (∀ n x y, todaPotentialFromTau τ n x y =
        τ (n + 1) x y * τ (n - 1) x y / (τ n x y) ^ 2 - 1) ∧
      Is2DTodaV (todaPotentialFromTau τ) := by
  have hne : ∀ n x y, τ n x y ≠ 0 := fun n x y ↦ (hpos n x y).ne'
  have hratio : ∀ n x y, todaPotentialFromTau τ n x y =
      τ (n + 1) x y * τ (n - 1) x y / (τ n x y) ^ 2 - 1 := by
    intro n x y
    rw [todaPotentialFromTau, partialXY_log_eq_hirotaD (hsm n) (hne n) x y, hbil n x y]
    have hτ0 : τ n x y ≠ 0 := hne n x y
    field_simp
  refine ⟨hratio, ?_, ?_⟩
  · intro n x y
    rw [hratio n x y]
    have h1 : 0 < τ (n + 1) x y * τ (n - 1) x y / (τ n x y) ^ 2 :=
      div_pos (mul_pos (hpos (n + 1) x y) (hpos (n - 1) x y)) (sq_pos_of_pos (hpos n x y))
    linarith
  · intro n x y
    have hlog_eq : (fun x' y' ↦ Real.log (1 + todaPotentialFromTau τ n x' y')) =
        fun x' y' ↦ Real.log (τ (n + 1) x' y') + Real.log (τ (n - 1) x' y') -
          2 * Real.log (τ n x' y') := by
      ext x' y'
      rw [hratio n x' y']
      have hring : 1 + (τ (n + 1) x' y' * τ (n - 1) x' y' / (τ n x' y') ^ 2 - 1) =
          τ (n + 1) x' y' * τ (n - 1) x' y' / (τ n x' y') ^ 2 := by ring
      rw [hring, Real.log_div (mul_ne_zero (hne (n + 1) x' y') (hne (n - 1) x' y'))
        (pow_ne_zero 2 (hne n x' y')),
        Real.log_mul (hne (n + 1) x' y') (hne (n - 1) x' y'), Real.log_pow]
      push_cast
      ring
    rw [hlog_eq]
    have hsl_p : Smooth2D (fun x' y' ↦ Real.log (τ (n + 1) x' y')) :=
      (hsm (n + 1)).log (hpos (n + 1))
    have hsl_m : Smooth2D (fun x' y' ↦ Real.log (τ (n - 1) x' y')) :=
      (hsm (n - 1)).log (hpos (n - 1))
    have hsl_0 : Smooth2D (fun x' y' ↦ Real.log (τ n x' y')) :=
      (hsm n).log (hpos n)
    have hpy : partialY (fun x' y' ↦
        Real.log (τ (n + 1) x' y') + Real.log (τ (n - 1) x' y') - 2 * Real.log (τ n x' y')) =
        fun x' y' ↦ partialY (fun u v ↦ Real.log (τ (n + 1) u v)) x' y' +
          partialY (fun u v ↦ Real.log (τ (n - 1) u v)) x' y' -
          2 * partialY (fun u v ↦ Real.log (τ n u v)) x' y' := by
      ext x' y'
      have hd := ((hsl_p.hasDerivAt_y x' y').add (hsl_m.hasDerivAt_y x' y')).sub
        ((hsl_0.hasDerivAt_y x' y').const_mul 2)
      exact hd.deriv
    rw [partialXY_def, hpy, partialX_def]
    have hdx := ((hsl_p.partialY.hasDerivAt_x x y).add (hsl_m.partialY.hasDerivAt_x x y)).sub
      ((hsl_0.partialY.hasDerivAt_x x y).const_mul 2)
    have hd : deriv (fun x' ↦
        partialY (fun u v ↦ Real.log (τ (n + 1) u v)) x' y +
          partialY (fun u v ↦ Real.log (τ (n - 1) u v)) x' y -
          2 * partialY (fun u v ↦ Real.log (τ n u v)) x' y) x = _ := hdx.deriv
    rw [hd]
    simp only [todaPotentialFromTau, partialXY_def]
    ring

/-! ### 4. Coordinate transformation `x = (t + s)/2`, `y = (t - s)/2` and `(t, s)`-2DTL
(Eqs. (18)–(21)) -/

/-- Characteristic coordinate `x = (t + s) / 2` (eq. (18)). -/
noncomputable def lightConeX (t s : ℝ) : ℝ := (t + s) / 2

/-- Characteristic coordinate `y = (t - s) / 2` (eq. (18)). -/
noncomputable def lightConeY (t s : ℝ) : ℝ := (t - s) / 2

theorem lightConeX_def (t s : ℝ) : lightConeX t s = (t + s) / 2 := by rfl

theorem lightConeY_def (t s : ℝ) : lightConeY t s = (t - s) / 2 := by rfl

/-- Pullback of a function `f(x, y)` along `x = (t + s)/2, y = (t - s)/2` (eq. (18)). -/
noncomputable def pullbackLightCone (f : ℝ → ℝ → ℝ) (t s : ℝ) : ℝ :=
  f (lightConeX t s) (lightConeY t s)

theorem pullbackLightCone_def (f : ℝ → ℝ → ℝ) (t s : ℝ) :
    pullbackLightCone f t s = f (lightConeX t s) (lightConeY t s) := by rfl

theorem pullbackLightCone_apply (f : ℝ → ℝ → ℝ) (t s : ℝ) :
    pullbackLightCone f t s = f ((t + s) / 2) ((t - s) / 2) := by
  rw [pullbackLightCone_def, lightConeX_def, lightConeY_def]

/-- Pullback along the affine isomorphism `(t, s) ↦ ((t + s)/2, (t - s)/2)` preserves `Smooth2D`. -/
theorem Smooth2D.pullbackLightCone {f : ℝ → ℝ → ℝ} (hf : Smooth2D f) :
    Smooth2D (Papers.arxiv_2201_09473.pullbackLightCone f) := by
  rw [smooth2D_iff]
  have heq : Function.uncurry (Papers.arxiv_2201_09473.pullbackLightCone f) =
      (Function.uncurry f) ∘ (fun p : ℝ × ℝ ↦ ((p.1 + p.2) / 2, (p.1 - p.2) / 2)) := by
    ext ⟨t, s⟩
    simp only [Function.uncurry_apply_pair, Function.comp_apply, pullbackLightCone_apply]
  rw [heq]
  refine (smooth2D_iff f |>.mp hf).comp ?_
  exact ((contDiff_fst.add contDiff_snd).div_const 2).prodMk
    ((contDiff_fst.sub contDiff_snd).div_const 2)

private lemma hasDerivAt_pullback_t {f : ℝ → ℝ → ℝ} (hf : Smooth2D f) (t s : ℝ) :
    HasDerivAt (fun t' ↦ pullbackLightCone f t' s)
      ((partialX f (lightConeX t s) (lightConeY t s) +
        partialY f (lightConeX t s) (lightConeY t s)) / 2) t := by
  let F := Function.uncurry f
  have hF : HasFDerivAt F (fderiv ℝ F (lightConeX t s, lightConeY t s))
      (lightConeX t s, lightConeY t s) :=
    (differentiable_uncurry_of_smooth2D hf _).hasFDerivAt
  have hγ : HasDerivAt (fun t' : ℝ ↦ (lightConeX t' s, lightConeY t' s)) (1 / 2, 1 / 2) t := by
    have h1 : HasDerivAt (fun t' : ℝ ↦ lightConeX t' s) (1 / 2) t := by
      simp only [lightConeX_def]
      exact ((hasDerivAt_id t).add_const s).div_const 2
    have h2 : HasDerivAt (fun t' : ℝ ↦ lightConeY t' s) (1 / 2) t := by
      simp only [lightConeY_def]
      exact ((hasDerivAt_id t).sub_const s).div_const 2
    exact h1.prodMk h2
  have hcomp := hF.comp_hasDerivAt t hγ
  have hlin : fderiv ℝ F (lightConeX t s, lightConeY t s) (1 / 2, 1 / 2) =
      (partialX f (lightConeX t s) (lightConeY t s) +
        partialY f (lightConeX t s) (lightConeY t s)) / 2 := by
    have hsplit : ((1 / 2 : ℝ), (1 / 2 : ℝ)) = (1 / 2 : ℝ) • (1, 0) + (1 / 2 : ℝ) • (0, 1) := by
      ext <;> norm_num
    have hx_val : fderiv ℝ F (lightConeX t s, lightConeY t s) (1, 0) =
        partialX f (lightConeX t s) (lightConeY t s) :=
      (hasDerivAt_fst_of_smooth2D hf (lightConeX t s) (lightConeY t s)).deriv.symm
    have hy_val : fderiv ℝ F (lightConeX t s, lightConeY t s) (0, 1) =
        partialY f (lightConeX t s) (lightConeY t s) :=
      (hasDerivAt_snd_of_smooth2D hf (lightConeX t s) (lightConeY t s)).deriv.symm
    rw [hsplit, ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul,
      ContinuousLinearMap.map_smul, hx_val, hy_val]
    simp only [smul_eq_mul]
    ring
  rwa [hlin] at hcomp

private lemma hasDerivAt_pullback_s {f : ℝ → ℝ → ℝ} (hf : Smooth2D f) (t s : ℝ) :
    HasDerivAt (fun s' ↦ pullbackLightCone f t s')
      ((partialX f (lightConeX t s) (lightConeY t s) -
        partialY f (lightConeX t s) (lightConeY t s)) / 2) s := by
  let F := Function.uncurry f
  have hF : HasFDerivAt F (fderiv ℝ F (lightConeX t s, lightConeY t s))
      (lightConeX t s, lightConeY t s) :=
    (differentiable_uncurry_of_smooth2D hf _).hasFDerivAt
  have hγ : HasDerivAt (fun s' : ℝ ↦ (lightConeX t s', lightConeY t s')) (1 / 2, -(1 / 2)) s := by
    have h1 : HasDerivAt (fun s' : ℝ ↦ lightConeX t s') (1 / 2) s := by
      simp only [lightConeX_def]
      exact ((hasDerivAt_id s).const_add t).div_const 2
    have h2 : HasDerivAt (fun s' : ℝ ↦ lightConeY t s') (-(1 / 2)) s := by
      simp only [lightConeY_def]
      have hdiv := (hasDerivAt_const_sub_id t s).div_const 2
      rwa [neg_div] at hdiv
    exact h1.prodMk h2
  have hcomp := hF.comp_hasDerivAt s hγ
  have hlin : fderiv ℝ F (lightConeX t s, lightConeY t s) (1 / 2, -(1 / 2)) =
      (partialX f (lightConeX t s) (lightConeY t s) -
        partialY f (lightConeX t s) (lightConeY t s)) / 2 := by
    have hsplit : ((1 / 2 : ℝ), -(1 / 2 : ℝ)) = (1 / 2 : ℝ) • (1, 0) - (1 / 2 : ℝ) • (0, 1) := by
      ext <;> norm_num
    have hx_val : fderiv ℝ F (lightConeX t s, lightConeY t s) (1, 0) =
        partialX f (lightConeX t s) (lightConeY t s) :=
      (hasDerivAt_fst_of_smooth2D hf (lightConeX t s) (lightConeY t s)).deriv.symm
    have hy_val : fderiv ℝ F (lightConeX t s, lightConeY t s) (0, 1) =
        partialY f (lightConeX t s) (lightConeY t s) :=
      (hasDerivAt_snd_of_smooth2D hf (lightConeX t s) (lightConeY t s)).deriv.symm
    rw [hsplit, ContinuousLinearMap.map_sub, ContinuousLinearMap.map_smul,
      ContinuousLinearMap.map_smul, hx_val, hy_val]
    simp only [smul_eq_mul]
    ring
  rwa [hlin] at hcomp

/-- **Light-cone wave operator identity**: under `x = (t + s)/2` and `y = (t - s)/2` (eq. (18)),
`(∂_t² - ∂_s²)(f((t + s)/2, (t - s)/2)) = (∂_x ∂_y f)((t + s)/2, (t - s)/2)` for every smooth
`f : ℝ → ℝ → ℝ`. -/
theorem dAlembertian_pullbackLightCone {f : ℝ → ℝ → ℝ} (hf : Smooth2D f) (t s : ℝ) :
    dAlembertian (pullbackLightCone f) t s = partialXY f (lightConeX t s) (lightConeY t s) := by
  have hpt : partialX (pullbackLightCone f) =
      fun t' s' ↦ (pullbackLightCone (partialX f) t' s' +
        pullbackLightCone (partialY f) t' s') / 2 := by
    ext t' s'
    exact (hasDerivAt_pullback_t hf t' s').deriv
  have hps : partialY (pullbackLightCone f) =
      fun t' s' ↦ (pullbackLightCone (partialX f) t' s' -
        pullbackLightCone (partialY f) t' s') / 2 := by
    ext t' s'
    exact (hasDerivAt_pullback_s hf t' s').deriv
  have hfx : Smooth2D (partialX f) := hf.partialX
  have hfy : Smooth2D (partialY f) := hf.partialY
  have hptt : partialXX (pullbackLightCone f) t s =
      ((partialXX f (lightConeX t s) (lightConeY t s) +
          partialY (partialX f) (lightConeX t s) (lightConeY t s)) / 2 +
        (partialXY f (lightConeX t s) (lightConeY t s) +
          partialYY f (lightConeX t s) (lightConeY t s)) / 2) / 2 := by
    rw [partialXX_def, hpt, partialX_def]
    have hd := ((hasDerivAt_pullback_t hfx t s).add (hasDerivAt_pullback_t hfy t s)).div_const 2
    exact hd.deriv
  have hpss : partialYY (pullbackLightCone f) t s =
      ((partialXX f (lightConeX t s) (lightConeY t s) -
          partialY (partialX f) (lightConeX t s) (lightConeY t s)) / 2 -
        (partialXY f (lightConeX t s) (lightConeY t s) -
          partialYY f (lightConeX t s) (lightConeY t s)) / 2) / 2 := by
    rw [partialYY_def, hps, partialY_def]
    have hd := ((hasDerivAt_pullback_s hfx t s).sub (hasDerivAt_pullback_s hfy t s)).div_const 2
    exact hd.deriv
  rw [dAlembertian_def, hptt, hpss, ← partialXY_eq_partialYX hf (lightConeX t s) (lightConeY t s)]
  ring

/-- **2DTL equation in `(t, s)` wave coordinates, `V_n` form** (eq. (19), ):
`(∂_t² - ∂_s²) log(1 + V_n(t, s)) = V_{n+1}(t, s) - 2 V_n(t, s) + V_{n-1}(t, s)`. -/
def Is2DTodaWaveV (V : ℤ → ℝ → ℝ → ℝ) : Prop :=
  (∀ n t s, 0 < 1 + V n t s) ∧
    ∀ n t s, dAlembertian (fun t' s' ↦ Real.log (1 + V n t' s')) t s =
      V (n + 1) t s - 2 * V n t s + V (n - 1) t s

theorem is2DTodaWaveV_iff (V : ℤ → ℝ → ℝ → ℝ) :
    Is2DTodaWaveV V ↔
      (∀ n t s, 0 < 1 + V n t s) ∧
        ∀ n t s, dAlembertian (fun t' s' ↦ Real.log (1 + V n t' s')) t s =
          V (n + 1) t s - 2 * V n t s + V (n - 1) t s := by rfl

/-- **2DTL equation in `(t, s)` wave coordinates, `r_n` form** (eq. (20)):
`(∂_t² - ∂_s²) r_n = e^{r_{n+1}} - 2 e^{r_n} + e^{r_{n-1}}`. -/
def Is2DTodaWaveR (r : ℤ → ℝ → ℝ → ℝ) : Prop :=
  ∀ n t s, dAlembertian (r n) t s =
    Real.exp (r (n + 1) t s) - 2 * Real.exp (r n t s) + Real.exp (r (n - 1) t s)

theorem is2DTodaWaveR_iff (r : ℤ → ℝ → ℝ → ℝ) :
    Is2DTodaWaveR r ↔
      ∀ n t s, dAlembertian (r n) t s =
        Real.exp (r (n + 1) t s) - 2 * Real.exp (r n t s) + Real.exp (r (n - 1) t s) := by rfl

/-- **2DTL equation in `(t, s)` wave coordinates, `u_n` form** (eq. (21)):
`(∂_t² - ∂_s²) u_n = e^{u_{n-1} - u_n} - e^{u_n - u_{n+1}}`. -/
def Is2DTodaWaveU (u : ℤ → ℝ → ℝ → ℝ) : Prop :=
  ∀ n t s, dAlembertian (u n) t s =
    Real.exp (u (n - 1) t s - u n t s) - Real.exp (u n t s - u (n + 1) t s)

theorem is2DTodaWaveU_iff (u : ℤ → ℝ → ℝ → ℝ) :
    Is2DTodaWaveU u ↔
      ∀ n t s, dAlembertian (u n) t s =
        Real.exp (u (n - 1) t s - u n t s) - Real.exp (u n t s - u (n + 1) t s) := by rfl

/-- **Hirota bilinear 2DTL equation in `(t, s)` wave coordinates**:
`(D_t² - D_s²) τ_n · τ_n = 2 (τ_{n+1} τ_{n-1} - τ_n²)`. -/
def Is2DTodaWaveBilinear (τ : ℤ → ℝ → ℝ → ℝ) : Prop :=
  ∀ n t s, hirotaD 2 0 (τ n) (τ n) t s - hirotaD 0 2 (τ n) (τ n) t s =
    2 * (τ (n + 1) t s * τ (n - 1) t s - (τ n t s) ^ 2)

theorem is2DTodaWaveBilinear_iff (τ : ℤ → ℝ → ℝ → ℝ) :
    Is2DTodaWaveBilinear τ ↔
      ∀ n t s, hirotaD 2 0 (τ n) (τ n) t s - hirotaD 0 2 (τ n) (τ n) t s =
        2 * (τ (n + 1) t s * τ (n - 1) t s - (τ n t s) ^ 2) := by rfl

/-- Dependent variable transformation `V_n(t, s) = (∂_t² - ∂_s²) log τ_n(t, s)` (first part of
eq. (22), ). -/
noncomputable def todaWavePotentialFromTau (τ : ℤ → ℝ → ℝ → ℝ) (n : ℤ) (t s : ℝ) : ℝ :=
  dAlembertian (fun t' s' ↦ Real.log (τ n t' s')) t s

/-- Equivalence of eq. (19) and eq. (20) under `r_n = log(1 + V_n)`. -/
theorem is2DTodaWaveR_of_is2DTodaWaveV {V : ℤ → ℝ → ℝ → ℝ} (hV : Is2DTodaWaveV V) :
    Is2DTodaWaveR (fun n t s ↦ Real.log (1 + V n t s)) := by
  intro n t s
  rcases hV with ⟨hpos, heq⟩
  rw [heq n t s, Real.exp_log (hpos (n + 1) t s), Real.exp_log (hpos n t s),
    Real.exp_log (hpos (n - 1) t s)]
  ring

/-- Dependent-variable reduction `r_n = u_n - u_{n+1}` from eq. (21) to eq. (20). -/
theorem is2DTodaWaveR_of_is2DTodaWaveU {u : ℤ → ℝ → ℝ → ℝ} (hsm : ∀ n, Smooth2D (u n))
    (hu : Is2DTodaWaveU u) :
    Is2DTodaWaveR (fun n t s ↦ u n t s - u (n + 1) t s) := by
  intro n t s
  have hpx : partialX (fun t' s' ↦ u n t' s' - u (n + 1) t' s') =
      fun t' s' ↦ partialX (u n) t' s' - partialX (u (n + 1)) t' s' := by
    ext t' s'
    exact (((hsm n).hasDerivAt_x t' s').sub ((hsm (n + 1)).hasDerivAt_x t' s')).deriv
  have hpy : partialY (fun t' s' ↦ u n t' s' - u (n + 1) t' s') =
      fun t' s' ↦ partialY (u n) t' s' - partialY (u (n + 1)) t' s' := by
    ext t' s'
    exact (((hsm n).hasDerivAt_y t' s').sub ((hsm (n + 1)).hasDerivAt_y t' s')).deriv
  have hpxx : partialXX (fun t' s' ↦ u n t' s' - u (n + 1) t' s') t s =
      partialXX (u n) t s - partialXX (u (n + 1)) t s := by
    rw [partialXX_def, hpx, partialX_def]
    exact (((hsm n).partialX.hasDerivAt_x t s).sub ((hsm (n + 1)).partialX.hasDerivAt_x t s)).deriv
  have hpyy : partialYY (fun t' s' ↦ u n t' s' - u (n + 1) t' s') t s =
      partialYY (u n) t s - partialYY (u (n + 1)) t s := by
    rw [partialYY_def, hpy, partialY_def]
    exact (((hsm n).partialY.hasDerivAt_y t s).sub ((hsm (n + 1)).partialY.hasDerivAt_y t s)).deriv
  have hd : dAlembertian (fun t' s' ↦ u n t' s' - u (n + 1) t' s') t s =
      dAlembertian (u n) t s - dAlembertian (u (n + 1)) t s := by
    rw [dAlembertian_def, hpxx, hpyy, dAlembertian_def, dAlembertian_def]
    ring
  rw [hd, hu n t s, hu (n + 1) t s]
  have hn1 : n + 1 - 1 = n := by omega
  have hexp_m : Real.exp (u (n - 1) t s - u (n - 1 + 1) t s) =
      Real.exp (u (n - 1) t s - u n t s) := by
    have hm : n - 1 + 1 = n := by omega
    rw [hm]
  rw [hn1, hexp_m]
  ring

/-- **Coordinate transformation of the 2DTL equation** (eqs. (18)–(19)): if `V_n(x, y)` is smooth
and solves the `(x, y)`-2DTL equation (1), then `Ṽ_n(t, s) = V_n((t + s)/2, (t - s)/2)` solves the
`(t, s)`-2DTL equation (19). -/
theorem is2DTodaWaveV_pullbackLightCone {V : ℤ → ℝ → ℝ → ℝ}
    (hsm : ∀ n, Smooth2D (V n)) (hV : Is2DTodaV V) :
    Is2DTodaWaveV (fun n ↦ pullbackLightCone (V n)) := by
  rcases hV with ⟨hpos, heq⟩
  refine ⟨fun n t s ↦ hpos n (lightConeX t s) (lightConeY t s), fun n t s ↦ ?_⟩
  have h1V_sm : Smooth2D (fun x y ↦ 1 + V n x y) := by
    rw [smooth2D_iff]
    exact contDiff_const.add (hsm n)
  have hlog_sm : Smooth2D (fun x y ↦ Real.log (1 + V n x y)) :=
    h1V_sm.log (hpos n)
  have hp : (fun t' s' ↦ Real.log (1 + pullbackLightCone (V n) t' s')) =
      pullbackLightCone (fun x y ↦ Real.log (1 + V n x y)) := rfl
  rw [hp, dAlembertian_pullbackLightCone hlog_sm t s, heq n (lightConeX t s) (lightConeY t s)]
  rfl

/-- Pullback along `(t, s) ↦ ((t + s)/2, (t - s)/2)` maps `todaPotentialFromTau` to
`todaWavePotentialFromTau` and preserves the Hirota bilinear 2DTL equation. -/
theorem todaWavePotentialFromTau_pullbackLightCone {τ : ℤ → ℝ → ℝ → ℝ}
    (hsm : ∀ n, Smooth2D (τ n)) (hpos : ∀ n x y, 0 < τ n x y) (n : ℤ) (t s : ℝ) :
    todaWavePotentialFromTau (fun m ↦ pullbackLightCone (τ m)) n t s =
      pullbackLightCone (todaPotentialFromTau τ n) t s := by
  have hlog_sm : Smooth2D (fun x y ↦ Real.log (τ n x y)) := (hsm n).log (hpos n)
  have hp : (fun t' s' ↦ Real.log (pullbackLightCone (τ n) t' s')) =
      pullbackLightCone (fun x y ↦ Real.log (τ n x y)) := rfl
  rw [todaWavePotentialFromTau, hp, dAlembertian_pullbackLightCone hlog_sm t s,
    pullbackLightCone_def, todaPotentialFromTau]

/-- If `τ_n(x, y)` is smooth, strictly positive, and satisfies `Is2DTodaBilinear τ`, then its
pullback `τ̃_n(t, s) = τ_n((t + s)/2, (t - s)/2)` satisfies `Is2DTodaWaveBilinear τ̃`, eq. (22),
and `Is2DTodaWaveV`. -/
theorem is2DTodaWaveBilinear_pullbackLightCone {τ : ℤ → ℝ → ℝ → ℝ}
    (hsm : ∀ n, Smooth2D (τ n)) (hpos : ∀ n x y, 0 < τ n x y)
    (hbil : Is2DTodaBilinear τ) :
    Is2DTodaWaveBilinear (fun m ↦ pullbackLightCone (τ m)) ∧
      (∀ n t s, todaWavePotentialFromTau (fun m ↦ pullbackLightCone (τ m)) n t s =
        pullbackLightCone (τ (n + 1)) t s * pullbackLightCone (τ (n - 1)) t s /
          (pullbackLightCone (τ n) t s) ^ 2 - 1) ∧
      Is2DTodaWaveV (todaWavePotentialFromTau (fun m ↦ pullbackLightCone (τ m))) := by
  obtain ⟨hratio, hV⟩ := is2DTodaV_and_potential_eq_of_bilinear hsm hpos hbil
  have hsm_pb : ∀ m, Smooth2D (pullbackLightCone (τ m)) := fun m ↦ (hsm m).pullbackLightCone
  have hne_pb : ∀ m t s, pullbackLightCone (τ m) t s ≠ 0 :=
    fun m t s ↦ (hpos m (lightConeX t s) (lightConeY t s)).ne'
  have hratio_pb : ∀ n t s, todaWavePotentialFromTau (fun m ↦ pullbackLightCone (τ m)) n t s =
      pullbackLightCone (τ (n + 1)) t s * pullbackLightCone (τ (n - 1)) t s /
        (pullbackLightCone (τ n) t s) ^ 2 - 1 := by
    intro n t s
    rw [todaWavePotentialFromTau_pullbackLightCone hsm hpos n t s, pullbackLightCone_def, hratio]
    simp only [pullbackLightCone_def]
  refine ⟨fun n t s ↦ ?_, hratio_pb, ?_⟩
  · have hd := dAlembertian_log_eq_hirotaD (hsm_pb n) (hne_pb n) t s
    have hpot : dAlembertian (fun t' s' ↦ Real.log (pullbackLightCone (τ n) t' s')) t s =
        todaWavePotentialFromTau (fun m ↦ pullbackLightCone (τ m)) n t s := rfl
    rw [hpot, hratio_pb n t s] at hd
    have hτn : pullbackLightCone (τ n) t s ≠ 0 := hne_pb n t s
    have hden : 2 * (pullbackLightCone (τ n) t s) ^ 2 ≠ 0 :=
      mul_ne_zero two_ne_zero (pow_ne_zero 2 hτn)
    have hmul : hirotaD 2 0 (pullbackLightCone (τ n)) (pullbackLightCone (τ n)) t s -
        hirotaD 0 2 (pullbackLightCone (τ n)) (pullbackLightCone (τ n)) t s =
        (pullbackLightCone (τ (n + 1)) t s * pullbackLightCone (τ (n - 1)) t s /
          (pullbackLightCone (τ n) t s) ^ 2 - 1) * (2 * (pullbackLightCone (τ n) t s) ^ 2) :=
      (div_eq_iff hden).mp hd.symm
    rw [hmul]
    field_simp
  · have hsm_pot : ∀ n, Smooth2D (todaPotentialFromTau τ n) := by
      intro n
      have heq : todaPotentialFromTau τ n =
          fun x y ↦ τ (n + 1) x y * τ (n - 1) x y / (τ n x y) ^ 2 - 1 := by
        ext x y
        exact hratio n x y
      rw [heq, smooth2D_iff]
      have hnum : ContDiff ℝ ∞
          (fun p : ℝ × ℝ ↦ Function.uncurry (τ (n + 1)) p * Function.uncurry (τ (n - 1)) p) :=
        (hsm (n + 1)).mul (hsm (n - 1))
      have hden : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ (Function.uncurry (τ n) p) ^ 2) :=
        (hsm n).pow 2
      exact (hnum.div hden fun p ↦ pow_ne_zero 2 (hpos n p.1 p.2).ne').sub contDiff_const
    have hV_pb := is2DTodaWaveV_pullbackLightCone hsm_pot hV
    have hpot_eq : todaWavePotentialFromTau (fun m ↦ pullbackLightCone (τ m)) =
        fun n ↦ pullbackLightCone (todaPotentialFromTau τ n) := by
      ext n t s
      exact todaWavePotentialFromTau_pullbackLightCone hsm hpos n t s
    rwa [hpot_eq]

end Papers.arxiv_2201_09473
