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

public import Papers.arxiv_2201_09473.DelayReduction2DTL

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Delay Reduction to the One-Dimensional Toda Lattice and Surviving 1-Soliton Solution

This module formalizes the reduction from Delay Reduction II of the two-dimensional Toda lattice
equation to the delay one-dimensional Toda lattice (1DTL) equation (eqs. (38)–(45),
) in Section 2 of Tsunematsu–Nakata–Tanaka–Maruno, *Delay reductions of the
two-dimensional Toda lattice equation* (`arXiv:2201.09473v1`), together with concrete joint
non-vacuity witnesses for both the 1-soliton delay 1DTL solution (`N = 1`) and the 2-soliton delay
2DTL solution (`N = 2`).

## Main declarations

* `Papers.arxiv_2201_09473.Smooth1D`, `Papers.arxiv_2201_09473.deriv1`,
  `Papers.arxiv_2201_09473.deriv2`, `Papers.arxiv_2201_09473.hirotaDz`,
  `Papers.arxiv_2201_09473.hirotaDz_two_self`, `Papers.arxiv_2201_09473.deriv2_log_eq_hirotaDz`:
  one-dimensional derivatives, Hirota's `D_z`-operator, and the logarithmic identity
  `(d²/dz²) log f(z) = (D_z² f · f)(z) / (2 f(z)²)`.
* `Papers.arxiv_2201_09473.IsDelay1DTodaV`, `Papers.arxiv_2201_09473.IsDelay1DTodaR`,
  `Papers.arxiv_2201_09473.IsDelay1DTodaU`, `Papers.arxiv_2201_09473.IsDelay1DTodaBilinear`,
  `Papers.arxiv_2201_09473.delay1DPotentialFromTau`: the three nonlinear forms (eqs. (38)–(40))
  and the Hirota bilinear form (eq. (41)) of the delay 1DTL equation, together with their
  dependent-variable transformations (`isDelay1DTodaR_of_V`, `isDelay1DTodaV_of_R`,
  `isDelay1DTodaR_of_U`, `isDelay1DTodaV_and_potential_eq_of_bilinear`).
* `Papers.arxiv_2201_09473.isDelay2DToda2V_constS_iff`,
  `Papers.arxiv_2201_09473.isDelay2DToda2Bilinear_constS_iff`: exact reduction of `s`-independent
  solutions of Delay Reduction II (eqs. (24), (27)) to the delay 1DTL equation (eqs. (38), (41)).
* `Papers.arxiv_2201_09473.sWaveCoeff_eq_zero_iff`,
  `Papers.arxiv_2201_09473.reciprocal_p_eq_of_delayReductionCond2`,
  `Papers.arxiv_2201_09473.no_reciprocal_twoSoliton_of_injective`,
  `Papers.arxiv_2201_09473.no_orderedWaveNumbers_reciprocal_twoSoliton`,
  `Papers.arxiv_2201_09473.delayGramTau2_reciprocal_eq_oneSoliton`: exact parameter
  characterization showing that `s`-independence forces `q_j = p_j⁻¹` (eq. (43)) on distinct wave
  numbers, all reciprocal wave numbers `p_j` must coincide for `h ≠ 0` (so no `N ≥ 2` soliton with
  injective `P.p` survives, and any general `N ≥ 1` reciprocal determinant collapses to a
  1-soliton).
* `Papers.arxiv_2201_09473.Delay1DReductionCond`, `Papers.arxiv_2201_09473.delay1DSolitonTau`,
  `Papers.arxiv_2201_09473.delay1DSolitonW`,
  `Papers.arxiv_2201_09473.delayGramTau2_oneSoliton_eq_delay1DSolitonTau`,
  `Papers.arxiv_2201_09473.isDelay1DToda_oneSoliton`,
  `Papers.arxiv_2201_09473.isDelay1DToda_oneSoliton_of_one_lt`: the surviving 1-soliton solution
  (eqs. (43)–(45)) under `2 log p₁ = h (p₁ - p₁⁻¹)`.
* `Papers.arxiv_2201_09473.exists_delay1DSoliton_witness`,
  `Papers.arxiv_2201_09473.exists_delay2DToda1_twoSoliton_witness`,
  `Papers.arxiv_2201_09473.exists_delay2DToda2_twoSoliton_witness`,
  `Papers.arxiv_2201_09473.exists_delay2DToda3_twoSoliton_witness`: constructive joint
  non-vacuity witnesses (`N = 1` for delay 1DTL and `N = 2` ordered wave numbers for delay
  2DTL I, II, and III).

## Source correspondence

* `main.tex` (`arXiv:2201.09473v1`, Section 2, L380–L421):
  - Eqs. (38)–(42),  (L381–L404) -> `IsDelay1DTodaV`, `IsDelay1DTodaR`,
    `IsDelay1DTodaU`, `IsDelay1DTodaBilinear`, `delay1DPotentialFromTau`,
    `isDelay1DTodaR_of_V`, `isDelay1DTodaV_of_R`, `isDelay1DTodaR_of_U`,
    `isDelay1DTodaV_and_potential_eq_of_bilinear`, `isDelay2DToda2V_constS_iff`,
    `isDelay2DToda2Bilinear_constS_iff`
  - Surviving 1-soliton remark & eqs. (43)–(45) (L405–L420) -> `sWaveCoeff_eq_zero_iff`,
    `reciprocal_p_eq_of_delayReductionCond2`, `no_reciprocal_twoSoliton_of_injective`,
    `no_orderedWaveNumbers_reciprocal_twoSoliton`, `delayGramTau2_reciprocal_eq_oneSoliton`,
    `Delay1DReductionCond`, `delay1DSolitonTau`, `delay1DSolitonW`,
    `delayGramTau2_oneSoliton_eq_delay1DSolitonTau`, `delayReductionCond2_oneSoliton_iff`,
    `isDelay1DToda_oneSoliton`, `isDelay1DToda_oneSoliton_of_one_lt`
-/

public section

namespace Papers.arxiv_2201_09473

open ContDiff

/-! ### 1. One-Dimensional Differential and Hirota `D_z` Operators -/

/-- Smoothness (`C^∞`) of a one-variable real function `f : ℝ → ℝ`. -/
def Smooth1D (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ f

@[simp]
theorem smooth1D_iff (f : ℝ → ℝ) : Smooth1D f ↔ ContDiff ℝ ∞ f := by rfl

/-- First derivative `df/dz` of a real function `f : ℝ → ℝ`. -/
noncomputable def deriv1 (f : ℝ → ℝ) (z : ℝ) : ℝ :=
  deriv f z

/-- Second derivative `d²f/dz²` of a real function `f : ℝ → ℝ`. -/
noncomputable def deriv2 (f : ℝ → ℝ) (z : ℝ) : ℝ :=
  deriv (deriv f) z

theorem deriv1_def (f : ℝ → ℝ) (z : ℝ) : deriv1 f z = deriv f z := by rfl

theorem deriv2_def (f : ℝ → ℝ) (z : ℝ) : deriv2 f z = deriv (deriv f) z := by rfl

private lemma smooth1D_deriv {f : ℝ → ℝ} (hf : Smooth1D f) : Smooth1D (deriv f) := by
  rw [smooth1D_iff] at hf ⊢
  have heq : deriv f = fun x ↦ fderiv ℝ f x 1 := by
    ext x
    exact ((hf.differentiable (by simp) x).hasFDerivAt.hasDerivAt).deriv
  rw [heq]
  exact (ContDiff.fderiv_right hf (by simp)).clm_apply contDiff_const

private lemma hasDerivAt_of_smooth1D {f : ℝ → ℝ} (hf : Smooth1D f) (z : ℝ) :
    HasDerivAt f (deriv1 f z) z := by
  rw [smooth1D_iff] at hf
  rw [deriv1_def]
  exact (hf.differentiable (by simp) z).hasDerivAt

private lemma hasDerivAt_deriv_of_smooth1D {f : ℝ → ℝ} (hf : Smooth1D f) (z : ℝ) :
    HasDerivAt (deriv f) (deriv2 f z) z := by
  rw [deriv2_def]
  exact hasDerivAt_of_smooth1D (smooth1D_deriv hf) z

private lemma smooth1D_shift {f : ℝ → ℝ} (hf : Smooth1D f) (a : ℝ) :
    Smooth1D (fun z ↦ f (z + a)) := by
  rw [smooth1D_iff] at hf ⊢
  exact hf.comp (contDiff_id.add contDiff_const)

private lemma deriv1_shift {f : ℝ → ℝ} (hf : Smooth1D f) (a z : ℝ) :
    deriv1 (fun z' ↦ f (z' + a)) z = deriv1 f (z + a) := by
  rw [deriv1_def]
  have h1 := hasDerivAt_of_smooth1D hf (z + a)
  have h2 : HasDerivAt (fun z' : ℝ ↦ z' + a) 1 z := by
    simpa using (hasDerivAt_id z).add_const a
  have hcomp : HasDerivAt (fun z' ↦ f (z' + a)) (deriv1 f (z + a) * 1) z :=
    HasDerivAt.comp (h₂ := f) (h := fun z' : ℝ ↦ z' + a) z h1 h2
  rw [mul_one] at hcomp
  exact hcomp.deriv

private lemma deriv2_shift {f : ℝ → ℝ} (hf : Smooth1D f) (a z : ℝ) :
    deriv2 (fun z' ↦ f (z' + a)) z = deriv2 f (z + a) := by
  have heq : deriv (fun z' ↦ f (z' + a)) = fun z' ↦ deriv f (z' + a) := by
    ext z'
    simpa [deriv1_def] using deriv1_shift hf a z'
  rw [deriv2_def, heq]
  simpa [deriv1_def, deriv2_def] using deriv1_shift (smooth1D_deriv hf) a z

/-- Hirota's one-variable bilinear operator
`D_z^m f · g = (∂_z - ∂_{z'})^m f(z) g(z')|_{z = z'}` (eq. (41)). -/
noncomputable def hirotaDz (m : ℕ) (f g : ℝ → ℝ) (z : ℝ) : ℝ :=
  iteratedDeriv m (fun s ↦ f (z + s) * g (z - s)) 0

theorem hirotaDz_def (m : ℕ) (f g : ℝ → ℝ) (z : ℝ) :
    hirotaDz m f g z = iteratedDeriv m (fun s ↦ f (z + s) * g (z - s)) 0 := by rfl

/-- Explicit formula `D_z^2 (f · f)(z) = 2 (f(z) f''(z) - (f'(z))^2)` for smooth `f`. -/
theorem hirotaDz_two_self {f : ℝ → ℝ} (hf : Smooth1D f) (z : ℝ) :
    hirotaDz 2 f f z = 2 * (f z * deriv2 f z - (deriv1 f z) ^ 2) := by
  rw [hirotaDz_def, iteratedDeriv_succ, iteratedDeriv_one]
  have h1 : ∀ s : ℝ, HasDerivAt (fun u ↦ f (z + u) * f (z - u))
      (deriv1 f (z + s) * f (z - s) - f (z + s) * deriv1 f (z - s)) s := by
    intro s
    have ha : HasDerivAt (fun u ↦ f (z + u)) (deriv1 f (z + s) * 1) s :=
      HasDerivAt.comp (h₂ := f) (h := fun u : ℝ ↦ z + u) s
        (hasDerivAt_of_smooth1D hf (z + s)) (by simpa using (hasDerivAt_id s).const_add z)
    have hb : HasDerivAt (fun u ↦ f (z - u)) (deriv1 f (z - s) * (-1)) s :=
      HasDerivAt.comp (h₂ := f) (h := fun u : ℝ ↦ z - u) s
        (hasDerivAt_of_smooth1D hf (z - s)) (by simpa using (hasDerivAt_id s).const_sub z)
    convert ha.mul hb using 1
    ring
  have hderiv1 : deriv (fun u ↦ f (z + u) * f (z - u)) =
      fun s ↦ deriv1 f (z + s) * f (z - s) - f (z + s) * deriv1 f (z - s) := by
    ext s
    exact (h1 s).deriv
  rw [hderiv1]
  have ha0 : HasDerivAt (fun s ↦ deriv1 f (z + s)) (deriv2 f (z + 0) * 1) 0 :=
    HasDerivAt.comp (h₂ := deriv f) (h := fun s : ℝ ↦ z + s) 0
      (hasDerivAt_deriv_of_smooth1D hf (z + 0))
      (by simpa using (hasDerivAt_id (0 : ℝ)).const_add z)
  have hb0 : HasDerivAt (fun s ↦ f (z - s)) (deriv1 f (z - 0) * (-1)) 0 :=
    HasDerivAt.comp (h₂ := f) (h := fun s : ℝ ↦ z - s) 0
      (hasDerivAt_of_smooth1D hf (z - 0)) (by simpa using (hasDerivAt_id (0 : ℝ)).const_sub z)
  have hc0 : HasDerivAt (fun s ↦ f (z + s)) (deriv1 f (z + 0) * 1) 0 :=
    HasDerivAt.comp (h₂ := f) (h := fun s : ℝ ↦ z + s) 0
      (hasDerivAt_of_smooth1D hf (z + 0)) (by simpa using (hasDerivAt_id (0 : ℝ)).const_add z)
  have hd0 : HasDerivAt (fun s ↦ deriv1 f (z - s)) (deriv2 f (z - 0) * (-1)) 0 :=
    HasDerivAt.comp (h₂ := deriv f) (h := fun s : ℝ ↦ z - s) 0
      (hasDerivAt_deriv_of_smooth1D hf (z - 0))
      (by simpa using (hasDerivAt_id (0 : ℝ)).const_sub z)
  have h2 := (ha0.mul hb0).sub (hc0.mul hd0)
  have hcongr : deriv (fun s ↦ deriv1 f (z + s) * f (z - s) - f (z + s) * deriv1 f (z - s)) 0 =
      deriv (((fun s ↦ deriv1 f (z + s)) * fun s ↦ f (z - s)) -
        (fun s ↦ f (z + s)) * fun s ↦ deriv1 f (z - s)) 0 := rfl
  rw [hcongr, h2.deriv]
  simp only [add_zero, sub_zero]
  ring

/-- Logarithmic second derivative identity:
`(d²/dz²) log f(z) = (D_z² f · f)(z) / (2 f(z)²)` whenever `f(z) ≠ 0`. -/
theorem deriv2_log_eq_hirotaDz {f : ℝ → ℝ} (hf : Smooth1D f)
    {z : ℝ} (hne : f z ≠ 0) :
    deriv2 (fun z' ↦ Real.log (f z')) z = hirotaDz 2 f f z / (2 * (f z) ^ 2) := by
  rw [hirotaDz_two_self hf z, deriv2_def]
  have hlog1 : ∀ᶠ z' in nhds z, deriv (fun u ↦ Real.log (f u)) z' = deriv1 f z' / f z' := by
    have hcont : ContinuousAt f z := (hasDerivAt_of_smooth1D hf z).continuousAt
    filter_upwards [hcont.eventually_ne hne] with z' hz'
    exact ((hasDerivAt_of_smooth1D hf z').log hz').deriv
  have hcongr : deriv (deriv (fun u ↦ Real.log (f u))) z =
      deriv (fun z' ↦ deriv1 f z' / f z') z :=
    Filter.EventuallyEq.deriv_eq hlog1
  rw [hcongr]
  have hq : HasDerivAt (fun z' ↦ deriv1 f z' / f z')
      ((deriv2 f z * f z - deriv1 f z * deriv1 f z) / (f z) ^ 2) z :=
    (hasDerivAt_deriv_of_smooth1D hf z).div (hasDerivAt_of_smooth1D hf z) hne
  rw [hq.deriv]
  field_simp

/-- Smoothness of `z ↦ Real.log (f z)` for globally positive smooth `f`. -/
theorem Smooth1D.log {f : ℝ → ℝ} (hf : Smooth1D f) (hpos : ∀ z, 0 < f z) :
    Smooth1D (fun z ↦ Real.log (f z)) := by
  rw [smooth1D_iff] at hf ⊢
  exact hf.log (fun z ↦ (hpos z).ne')

/-! ### 2. Delay One-Dimensional Toda Lattice Equations (eqs. (38)–(42)) -/

/-- **Delay 1DTL equation in `w`-form** (eq. (38), ):
`(d²/dz²) log(1 + w(z)) = w(z + h) - 2 w(z) + w(z - h)` with `1 + w(z) > 0`. -/
def IsDelay1DTodaV (h : ℝ) (w : ℝ → ℝ) : Prop :=
  (∀ z, 0 < 1 + w z) ∧
    ∀ z, deriv2 (fun z' ↦ Real.log (1 + w z')) z = w (z + h) - 2 * w z + w (z - h)

theorem isDelay1DTodaV_iff (h : ℝ) (w : ℝ → ℝ) :
    IsDelay1DTodaV h w ↔
      (∀ z, 0 < 1 + w z) ∧
        ∀ z, deriv2 (fun z' ↦ Real.log (1 + w z')) z = w (z + h) - 2 * w z + w (z - h) := by rfl

/-- **Delay 1DTL equation in `r`-form** (eq. (39)):
`d²r(z)/dz² = e^{r(z + h)} - 2 e^{r(z)} + e^{r(z - h)}`. -/
def IsDelay1DTodaR (h : ℝ) (r : ℝ → ℝ) : Prop :=
  ∀ z, deriv2 r z = Real.exp (r (z + h)) - 2 * Real.exp (r z) + Real.exp (r (z - h))

theorem isDelay1DTodaR_iff (h : ℝ) (r : ℝ → ℝ) :
    IsDelay1DTodaR h r ↔
      ∀ z, deriv2 r z = Real.exp (r (z + h)) - 2 * Real.exp (r z) + Real.exp (r (z - h)) := by rfl

/-- **Delay 1DTL equation in `u`-form** (eq. (40)):
`d²u(z)/dz² = e^{u(z - h) - u(z)} - e^{u(z) - u(z + h)}`. -/
def IsDelay1DTodaU (h : ℝ) (u : ℝ → ℝ) : Prop :=
  ∀ z, deriv2 u z = Real.exp (u (z - h) - u z) - Real.exp (u z - u (z + h))

theorem isDelay1DTodaU_iff (h : ℝ) (u : ℝ → ℝ) :
    IsDelay1DTodaU h u ↔
      ∀ z, deriv2 u z = Real.exp (u (z - h) - u z) - Real.exp (u z - u (z + h)) := by rfl

/-- **Hirota bilinear delay 1DTL equation** (eq. (41)):
`D_z^2 f(z) · f(z) = 2 (f(z + h) f(z - h) - f(z)²)`. -/
def IsDelay1DTodaBilinear (h : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ z, hirotaDz 2 f f z = 2 * (f (z + h) * f (z - h) - (f z) ^ 2)

theorem isDelay1DTodaBilinear_iff (h : ℝ) (f : ℝ → ℝ) :
    IsDelay1DTodaBilinear h f ↔
      ∀ z, hirotaDz 2 f f z = 2 * (f (z + h) * f (z - h) - (f z) ^ 2) := by rfl

/-- Dependent variable transformation `w(z) = (d²/dz²) log f(z)` (eq. (42)). -/
noncomputable def delay1DPotentialFromTau (f : ℝ → ℝ) (z : ℝ) : ℝ :=
  deriv2 (fun z' ↦ Real.log (f z')) z

theorem delay1DPotentialFromTau_def (f : ℝ → ℝ) (z : ℝ) :
    delay1DPotentialFromTau f z = deriv2 (fun z' ↦ Real.log (f z')) z := by rfl

/-- Dependent variable transformation `r(z) = log(1 + w(z))` from eq. (38) to eq. (39). -/
theorem isDelay1DTodaR_of_V {h : ℝ} {w : ℝ → ℝ} (hw : IsDelay1DTodaV h w) :
    IsDelay1DTodaR h (fun z ↦ Real.log (1 + w z)) := by
  intro z
  rw [hw.2 z, Real.exp_log (hw.1 (z + h)), Real.exp_log (hw.1 z), Real.exp_log (hw.1 (z - h))]
  ring

/-- Inverse transformation `w(z) = e^{r(z)} - 1` from eq. (39) to eq. (38). -/
theorem isDelay1DTodaV_of_R {h : ℝ} {r : ℝ → ℝ} (hr : IsDelay1DTodaR h r) :
    IsDelay1DTodaV h (fun z ↦ Real.exp (r z) - 1) := by
  refine ⟨fun z ↦ ?_, fun z ↦ ?_⟩
  · linarith [Real.exp_pos (r z)]
  · have hlog : (fun z' ↦ Real.log (1 + (Real.exp (r z') - 1))) = r := by
      ext z'
      ring_nf
      exact Real.log_exp (r z')
    rw [hlog, hr z]
    ring

/-- Transformation `r(z) = u(z) - u(z + h)` from eq. (40) to eq. (39). -/
theorem isDelay1DTodaR_of_U {h : ℝ} {u : ℝ → ℝ} (hsm : Smooth1D u)
    (hu : IsDelay1DTodaU h u) :
    IsDelay1DTodaR h (fun z ↦ u z - u (z + h)) := by
  intro z
  have hsub : deriv2 (fun z' ↦ u z' - u (z' + h)) z =
      deriv2 u z - deriv2 (fun z' ↦ u (z' + h)) z := by
    rw [deriv2_def, deriv2_def, deriv2_def]
    have hd1 : deriv (fun z' ↦ u z' - u (z' + h)) =
        fun z' ↦ deriv u z' - deriv (fun y' ↦ u (y' + h)) z' := by
      ext z'
      exact ((hasDerivAt_of_smooth1D hsm z').sub
        (hasDerivAt_of_smooth1D (smooth1D_shift hsm h) z')).deriv
    rw [hd1]
    exact ((hasDerivAt_deriv_of_smooth1D hsm z).sub
      (hasDerivAt_deriv_of_smooth1D (smooth1D_shift hsm h) z)).deriv
  rw [hsub, deriv2_shift hsm h z, hu z, hu (z + h)]
  have e1 : u (z + h - h) = u z := by
    congr 1
    ring
  rw [e1]
  have e2 : (fun z' ↦ u z' - u (z' + h)) (z + h) = u (z + h) - u (z + h + h) := rfl
  have e3 : (fun z' ↦ u z' - u (z' + h)) (z - h) = u (z - h) - u (z - h + h) := rfl
  have e4 : z - h + h = z := sub_add_cancel z h
  rw [e2, e3, e4]
  ring

/-- **Bilinear-to-nonlinear transformation for Delay 1DTL** (eqs. (41)–(42) → eq. (38)):
for smooth positive `f` solving `D_z^2 f · f = 2 (f(z+h) f(z-h) - f(z)²)`,
`w(z) = (d²/dz²) log f(z) = f(z+h) f(z-h) / f(z)² - 1` solves eq. (38). -/
theorem isDelay1DTodaV_and_potential_eq_of_bilinear {h : ℝ} {f : ℝ → ℝ}
    (hsm : Smooth1D f) (hpos : ∀ z, 0 < f z) (hbil : IsDelay1DTodaBilinear h f) :
    (∀ z, delay1DPotentialFromTau f z = f (z + h) * f (z - h) / (f z) ^ 2 - 1) ∧
      IsDelay1DTodaV h (delay1DPotentialFromTau f) := by
  have hne : ∀ z, f z ≠ 0 := fun z ↦ (hpos z).ne'
  have hratio : ∀ z, delay1DPotentialFromTau f z =
      f (z + h) * f (z - h) / (f z) ^ 2 - 1 := by
    intro z
    rw [delay1DPotentialFromTau_def, deriv2_log_eq_hirotaDz hsm (hne z), hbil z]
    have hf0 : f z ≠ 0 := hne z
    field_simp
  refine ⟨hratio, ?_⟩
  have h1w : ∀ z, 1 + delay1DPotentialFromTau f z =
      f (z + h) * f (z - h) / (f z) ^ 2 := by
    intro z
    rw [hratio z]
    ring
  have hpos1w : ∀ z, 0 < 1 + delay1DPotentialFromTau f z := by
    intro z
    rw [h1w z]
    exact div_pos (mul_pos (hpos (z + h)) (hpos (z - h))) (sq_pos_of_pos (hpos z))
  refine ⟨hpos1w, fun z ↦ ?_⟩
  have hlog : ∀ z', Real.log (1 + delay1DPotentialFromTau f z') =
      Real.log (f (z' + h)) + Real.log (f (z' - h)) - 2 * Real.log (f z') := by
    intro z'
    rw [h1w z', Real.log_div (mul_ne_zero (hne (z' + h)) (hne (z' - h))) (pow_ne_zero 2 (hne z')),
      Real.log_mul (hne (z' + h)) (hne (z' - h)), Real.log_pow]
    push_cast
    ring
  have hlogfn : (fun z' ↦ Real.log (1 + delay1DPotentialFromTau f z')) =
      fun z' ↦ Real.log (f (z' + h)) + Real.log (f (z' - h)) - 2 * Real.log (f z') :=
    funext hlog
  have hlogsm : Smooth1D (fun z' ↦ Real.log (f z')) := hsm.log hpos
  rw [hlogfn, deriv2_def]
  have hd1 : deriv (fun z' ↦ Real.log (f (z' + h)) + Real.log (f (z' - h)) - 2 * Real.log (f z')) =
      fun z' ↦ deriv (fun u ↦ Real.log (f (u + h))) z' +
        deriv (fun u ↦ Real.log (f (u - h))) z' - 2 * deriv (fun u ↦ Real.log (f u)) z' := by
    ext z'
    have ha := hasDerivAt_of_smooth1D (smooth1D_shift hlogsm h) z'
    have hb := hasDerivAt_of_smooth1D (smooth1D_shift hlogsm (-h)) z'
    have hc := (hasDerivAt_of_smooth1D hlogsm z').const_mul 2
    exact ((ha.add hb).sub hc).deriv
  rw [hd1]
  have ha2 := hasDerivAt_deriv_of_smooth1D (smooth1D_shift hlogsm h) z
  have hb2 := hasDerivAt_deriv_of_smooth1D (smooth1D_shift hlogsm (-h)) z
  have hc2 := (hasDerivAt_deriv_of_smooth1D hlogsm z).const_mul 2
  have hcongr2 :
      deriv (fun z' ↦ deriv (fun u ↦ Real.log (f (u + h))) z' +
        deriv (fun u ↦ Real.log (f (u - h))) z' - 2 * deriv (fun u ↦ Real.log (f u)) z') z =
      deriv (((deriv fun z ↦ Real.log (f (z + h))) + deriv fun z ↦ Real.log (f (z + -h))) -
        fun y ↦ 2 * deriv (fun z' ↦ Real.log (f z')) y) z := rfl
  rw [hcongr2, ((ha2.add hb2).sub hc2).deriv]
  have hs1 : deriv2 (fun u ↦ Real.log (f (u + h))) z = delay1DPotentialFromTau f (z + h) :=
    deriv2_shift hlogsm h z
  have hs2 : deriv2 (fun u ↦ Real.log (f (u + -h))) z = delay1DPotentialFromTau f (z + -h) :=
    deriv2_shift hlogsm (-h) z
  rw [hs1, hs2, ← delay1DPotentialFromTau_def, ← sub_eq_add_neg,
    hratio (z + h), hratio (z - h), hratio z]
  ring

/-! ### 3. Reduction from Delay 2DTL II and Surviving 1-Soliton Solution (eqs. (43)–(45)) -/

private lemma partialXX_constS (g : ℝ → ℝ) (z s : ℝ) :
    partialXX (fun z' _ ↦ g z') z s = deriv2 g z := by
  rw [partialXX_def]
  have h1 : partialX (fun z' _ ↦ g z') = fun z' _ ↦ deriv g z' := by
    ext z' s'
    rw [partialX_def]
  rw [h1, partialX_def, deriv2_def]

private lemma partialYY_constS (g : ℝ → ℝ) (z s : ℝ) :
    partialYY (fun z' _ ↦ g z') z s = 0 := by
  rw [partialYY_def]
  have h1 : partialY (fun z' _ ↦ g z') = fun _ _ ↦ 0 := by
    ext z' s'
    rw [partialY_def, deriv_const']
  rw [h1, partialY_def, deriv_const']

private lemma dAlembertian_constS (g : ℝ → ℝ) (z s : ℝ) :
    dAlembertian (fun z' _ ↦ g z') z s = deriv2 g z := by
  rw [dAlembertian_def, partialXX_constS, partialYY_constS, sub_zero]

/-- **1D reduction of Delay 2DTL II** (`main.tex` L380–L384): an `s`-independent field
`w(z, s) = w(z)` solves eq. (24) iff `w` solves the delay 1DTL equation (38). -/
theorem isDelay2DToda2V_constS_iff (h : ℝ) (w : ℝ → ℝ) :
    IsDelay2DToda2V h (fun z _ ↦ w z) ↔ IsDelay1DTodaV h w := by
  rw [isDelay2DToda2V_iff, isDelay1DTodaV_iff]
  simp only [dAlembertian_constS]
  exact ⟨fun ⟨hp, he⟩ ↦ ⟨fun z ↦ hp z 0, fun z ↦ he z 0⟩,
    fun ⟨hp, he⟩ ↦ ⟨fun z _ ↦ hp z, fun z _ ↦ he z⟩⟩

/-- **1D reduction of the Hirota bilinear delay 2DTL II equation** (`main.tex` L394–L398):
an `s`-independent `f(z, s) = f(z)` solves eq. (27) iff `f` solves eq. (41). -/
theorem isDelay2DToda2Bilinear_constS_iff (h : ℝ) (f : ℝ → ℝ) :
    IsDelay2DToda2Bilinear h (fun z _ ↦ f z) ↔ IsDelay1DTodaBilinear h f := by
  rw [isDelay2DToda2Bilinear_iff, isDelay1DTodaBilinear_iff]
  have hD : ∀ z s,
      hirotaD 2 0 (fun z' _ ↦ f z') (fun z' _ ↦ f z') z s -
        hirotaD 0 2 (fun z' _ ↦ f z') (fun z' _ ↦ f z') z s = hirotaDz 2 f f z := by
    intro z s
    rw [hirotaD_def, hirotaD_def, hirotaDz_def]
    simp only [iteratedDeriv_zero, add_zero, sub_zero]
    have hs : iteratedDeriv 2 (fun _ : ℝ ↦ f z * f z) 0 = 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      simp
    rw [hs, sub_zero]
  simp only [hD]
  exact ⟨fun he z ↦ he z 0, fun he z _ ↦ he z⟩

/-- **Vanishing of the `s`-wave-number coefficient**: for `p > 0` and `q > 0`,
`p + p⁻¹ - q - q⁻¹ = 0` holds iff `q = p` or `q = p⁻¹`. -/
theorem sWaveCoeff_eq_zero_iff {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    p + p⁻¹ - q - q⁻¹ = 0 ↔ q = p ∨ q = p⁻¹ := by
  have hp0 : p ≠ 0 := hp.ne'
  have hq0 : q ≠ 0 := hq.ne'
  constructor
  · intro h
    have hmul : (p - q) * (p * q - 1) = 0 := by
      have h1 : p * q * (p + p⁻¹ - q - q⁻¹) = 0 := by rw [h, mul_zero]
      field_simp at h1
      linarith
    rcases mul_eq_zero.mp hmul with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1).symm
    · right
      have hpq : p * q = 1 := sub_eq_zero.mp h2
      exact eq_inv_of_mul_eq_one_right hpq
  · rintro (rfl | rfl)
    · ring
    · simp

private lemma strictConvex_recDisp_on_Ioi (h : ℝ) (hh : 0 < h) :
    ∀ ⦃p₀ p₁ : ℝ⦄, 1 < p₀ → p₀ < p₁ →
      h * (p₀ - p₀⁻¹) - 2 * Real.log p₀ = 0 →
      h * (p₁ - p₁⁻¹) - 2 * Real.log p₁ = 0 → False := by
  intro p₀ p₁ h10 hp01 h0 h1
  let g : ℝ → ℝ := fun x ↦ h * (x - x⁻¹) - 2 * Real.log x
  have hg_diff : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivAt g (h * (1 + x⁻¹ ^ 2) - 2 * x⁻¹) x := by
    intro x hx
    have hx0 : x ≠ 0 := hx.ne'
    have hinv : HasDerivAt (fun t : ℝ ↦ t⁻¹) (-(x ^ 2)⁻¹) x := hasDerivAt_inv hx0
    have hsub : HasDerivAt (fun t : ℝ ↦ t - t⁻¹) (1 - (-(x ^ 2)⁻¹)) x :=
      (hasDerivAt_id x).sub hinv
    have hlog : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx0
    convert (hsub.const_mul h).sub (hlog.const_mul 2) using 1
    field_simp
    ring
  have hg_cont : ∀ x ∈ Set.Ioi (0 : ℝ), ContinuousAt g x :=
    fun x hx ↦ (hg_diff x hx).continuousAt
  have hp0_pos : 0 < p₀ := lt_trans zero_lt_one h10
  have hp1_pos : 0 < p₁ := lt_trans hp0_pos hp01
  have hg1 : g 1 = 0 := by
    simp [g]
  have hg_p0 : g p₀ = 0 := h0
  have hg_p1 : g p₁ = 0 := h1
  obtain ⟨c₁, ⟨hc1_gt, hc1_lt⟩, hc1_deriv⟩ := exists_hasDerivAt_eq_zero
    (f := g) (f' := fun x ↦ h * (1 + x⁻¹ ^ 2) - 2 * x⁻¹) h10
    (fun x hx ↦ (hg_cont x (lt_of_lt_of_le zero_lt_one hx.1)).continuousWithinAt)
    (hg1.trans hg_p0.symm)
    (fun x hx ↦ hg_diff x (lt_trans zero_lt_one hx.1))
  obtain ⟨c₂, ⟨hc2_gt, hc2_lt⟩, hc2_deriv⟩ := exists_hasDerivAt_eq_zero
    (f := g) (f' := fun x ↦ h * (1 + x⁻¹ ^ 2) - 2 * x⁻¹) hp01
    (fun x hx ↦ (hg_cont x (lt_of_lt_of_le hp0_pos hx.1)).continuousWithinAt)
    (hg_p0.trans hg_p1.symm)
    (fun x hx ↦ hg_diff x (lt_trans hp0_pos hx.1))
  have hc1_pos : 0 < c₁ := lt_trans zero_lt_one hc1_gt
  have hc2_pos : 0 < c₂ := lt_trans hp0_pos hc2_gt
  have hc1_ne : c₁ ≠ 0 := hc1_pos.ne'
  have hc2_ne : c₂ ≠ 0 := hc2_pos.ne'
  have heq1 : h * (c₁ ^ 2 + 1) = 2 * c₁ := by
    field_simp at hc1_deriv
    linarith
  have heq2 : h * (c₂ ^ 2 + 1) = 2 * c₂ := by
    field_simp at hc2_deriv
    linarith
  have hprod : h * (2 * (c₁ - c₂) * (c₁ * c₂ - 1)) = 0 := by
    have hdiff : h * (c₁ ^ 2 + 1) * (2 * c₂) - h * (c₂ ^ 2 + 1) * (2 * c₁) = 0 := by
      rw [heq1, heq2]
      ring
    have hfactor : h * (c₁ ^ 2 + 1) * (2 * c₂) - h * (c₂ ^ 2 + 1) * (2 * c₁) =
        h * (2 * (c₁ - c₂) * (c₁ * c₂ - 1)) := by ring
    rwa [hfactor] at hdiff
  have hnz : 2 * (c₁ - c₂) * (c₁ * c₂ - 1) = 0 :=
    (mul_eq_zero.mp hprod).resolve_left hh.ne'
  have hc12_lt : c₁ < c₂ := lt_trans hc1_lt hc2_gt
  have hc2_gt_one : 1 < c₂ := lt_trans hc1_gt hc12_lt
  rcases mul_eq_zero.mp hnz with hlin | hquad
  · linarith
  · nlinarith

private lemma eq_of_recDisp_gt_one {h : ℝ} (hh : h ≠ 0) {r₁ r₂ : ℝ}
    (hr₁ : 1 < r₁) (hr₂ : 1 < r₂)
    (h1 : h * (r₁ - r₁⁻¹) - 2 * Real.log r₁ = 0)
    (h2 : h * (r₂ - r₂⁻¹) - 2 * Real.log r₂ = 0) : r₁ = r₂ := by
  rcases lt_trichotomy h 0 with hh_neg | rfl | hh_pos
  · have hlog : 0 < 2 * Real.log r₁ := mul_pos zero_lt_two (Real.log_pos hr₁)
    have hdiff : 0 < r₁ - r₁⁻¹ := by
      have hinv : r₁⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr₁
      linarith
    have hneg : h * (r₁ - r₁⁻¹) < 0 := mul_neg_of_neg_of_pos hh_neg hdiff
    linarith
  · exact absurd rfl hh
  · rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
    · exact absurd hlt (fun hlt' ↦ strictConvex_recDisp_on_Ioi h hh_pos hr₁ hlt' h1 h2)
    · rfl
    · exact absurd hgt (fun hgt' ↦ strictConvex_recDisp_on_Ioi h hh_pos hr₂ hgt' h2 h1)

/-- **Rigidity of reciprocal wave numbers** (`main.tex` L405): for `h ≠ 0`, any
`P : SolitonParams N` satisfying `q_j = p_j⁻¹` and `DelayReductionCond2 h P` must have all
wave numbers `p_j` equal. -/
theorem reciprocal_p_eq_of_delayReductionCond2 {h : ℝ} (hh : h ≠ 0)
    {N : ℕ} {P : SolitonParams N}
    (hrecip : ∀ j : Fin N, P.q j = (P.p j)⁻¹)
    (hcond : DelayReductionCond2 h P) (i j : Fin N) :
    P.p i = P.p j := by
  rw [delayReductionCond2_iff] at hcond
  have hdisp : ∀ k : Fin N, h * (P.p k - (P.p k)⁻¹) - 2 * Real.log (P.p k) = 0 := by
    intro k
    have hk := hcond k
    rw [hrecip k, Real.log_inv, inv_inv] at hk
    linarith
  have hdisp_inv : ∀ k : Fin N,
      h * ((P.p k)⁻¹ - ((P.p k)⁻¹)⁻¹) - 2 * Real.log (P.p k)⁻¹ = 0 := by
    intro k
    rw [inv_inv, Real.log_inv]
    linarith [hdisp k]
  have hp_ne_one : ∀ k : Fin N, P.p k ≠ 1 := by
    intro k hk
    exact P.p_ne_q k k (hk.trans (by rw [hrecip k, hk, inv_one]))
  let r : Fin N → ℝ := fun k ↦ if 1 < P.p k then P.p k else (P.p k)⁻¹
  have hr_gt_one : ∀ k : Fin N, 1 < r k := by
    intro k
    dsimp [r]
    split_ifs with hk
    · exact hk
    · exact (one_lt_inv₀ (P.p_pos k)).mpr (lt_of_le_of_ne (not_lt.mp hk) (hp_ne_one k))
  have hr_disp : ∀ k : Fin N, h * (r k - (r k)⁻¹) - 2 * Real.log (r k) = 0 := by
    intro k
    dsimp [r]
    split_ifs
    · exact hdisp k
    · exact hdisp_inv k
  have hreq : r i = r j :=
    eq_of_recDisp_gt_one hh (hr_gt_one i) (hr_gt_one j) (hr_disp i) (hr_disp j)
  have h_eq_or_inv : ∀ k : Fin N, P.p k = r k ∨ P.p k = (r k)⁻¹ := by
    intro k
    dsimp [r]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr (inv_inv (P.p k)).symm
  rcases h_eq_or_inv i with hi | hi <;> rcases h_eq_or_inv j with hj | hj
  · exact hi.trans (hreq.trans hj.symm)
  · exfalso
    apply P.p_ne_q i j
    rw [hi, hrecip j, hj, hreq, inv_inv]
  · exfalso
    apply P.p_ne_q j i
    rw [hj, hrecip i, hi, hreq, inv_inv]
  · exact hi.trans (congrArg Inv.inv hreq |>.trans hj.symm)

/-- **Non-existence of `N ≥ 2` reciprocal-wave-number solitons for injective `P.p`**
(`main.tex` L405): for `h ≠ 0`, no `N ≥ 2` parameter family with injective `P.p` and
`q_j = p_j⁻¹` satisfies `DelayReductionCond2 h P`. Together with `sWaveCoeff_eq_zero_iff`, this
proves why only the 1-soliton solution survives under the 1D reduction `q_1 = 1 / p_1`. -/
theorem no_reciprocal_twoSoliton_of_injective {h : ℝ} (hh : h ≠ 0)
    {N : ℕ} (hN : 2 ≤ N) {P : SolitonParams N}
    (hinj : Function.Injective P.p) (hrecip : ∀ j : Fin N, P.q j = (P.p j)⁻¹)
    (hcond : DelayReductionCond2 h P) : False := by
  let i0 : Fin N := ⟨0, lt_of_lt_of_le Nat.zero_lt_two hN⟩
  let i1 : Fin N := ⟨1, lt_of_lt_of_le (by decide : 1 < 2) hN⟩
  have hne : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  exact hne (hinj (reciprocal_p_eq_of_delayReductionCond2 hh hrecip hcond i0 i1))

/-- **Non-existence of `N ≥ 2` ordered-wave-number reciprocal solitons** (`main.tex` L405):
specialization of `no_reciprocal_twoSoliton_of_injective` to `OrderedWaveNumbers`. -/
theorem no_orderedWaveNumbers_reciprocal_twoSoliton {h : ℝ} (hh : h ≠ 0)
    {N : ℕ} (hN : 2 ≤ N) {P : SolitonParams N}
    (hord : P.OrderedWaveNumbers) (hrecip : ∀ j : Fin N, P.q j = (P.p j)⁻¹)
    (hcond : DelayReductionCond2 h P) : False :=
  no_reciprocal_twoSoliton_of_injective hh hN
    ((SolitonParams.orderedWaveNumbers_iff P).mp hord).1.injective hrecip hcond

/-- **1D soliton dispersion condition** (eq. (45)): `2 log p₁ = h (p₁ - p₁⁻¹)`. -/
def Delay1DReductionCond (h p₁ : ℝ) : Prop :=
  2 * Real.log p₁ = h * (p₁ - p₁⁻¹)

@[simp]
theorem delay1DReductionCond_iff (h p₁ : ℝ) :
    Delay1DReductionCond h p₁ ↔ 2 * Real.log p₁ = h * (p₁ - p₁⁻¹) := by rfl

/-- **Surviving 1-soliton `f`-function** (eq. (44)):
`f(z) = 1 + exp((p₁ - p₁⁻¹) z + Φ⁽⁰⁾) / (p₁ - p₁⁻¹)`. -/
noncomputable def delay1DSolitonTau (p₁ phi0 z : ℝ) : ℝ :=
  1 + Real.exp ((p₁ - p₁⁻¹) * z + phi0) / (p₁ - p₁⁻¹)

theorem delay1DSolitonTau_def (p₁ phi0 z : ℝ) :
    delay1DSolitonTau p₁ phi0 z =
      1 + Real.exp ((p₁ - p₁⁻¹) * z + phi0) / (p₁ - p₁⁻¹) := by rfl

/-- **Surviving 1-soliton field `w(z)`** (eq. (44)):
`w(z) = (d²/dz²) log f(z)`. -/
noncomputable def delay1DSolitonW (p₁ phi0 z : ℝ) : ℝ :=
  delay1DPotentialFromTau (delay1DSolitonTau p₁ phi0) z

theorem delay1DSolitonW_def (p₁ phi0 z : ℝ) :
    delay1DSolitonW p₁ phi0 z = delay1DPotentialFromTau (delay1DSolitonTau p₁ phi0) z := by rfl

/-- Under `q₁ = 1 / p₁` (eq. (43)), the 1-soliton Gram determinant `delayGramTau2 P z s`
reduces identically to the `s`-independent `delay1DSolitonTau` (eq. (44)). -/
theorem delayGramTau2_oneSoliton_eq_delay1DSolitonTau {P : SolitonParams 1}
    (hq : P.q 0 = (P.p 0)⁻¹) (z s : ℝ) :
    delayGramTau2 P z s = delay1DSolitonTau (P.p 0) (P.phi0 0 + P.psi0 0) z := by
  rw [delayGramTau2_def, Matrix.det_fin_one, delayGramMatrix2_def, Matrix.of_apply,
    delayGramPhi2_def, delay1DSolitonTau_def, hq, inv_inv]
  simp only [↓reduceIte]
  congr 2
  congr 1
  ring

/-- **1-soliton collapse of general `N ≥ 1` reciprocal determinants** (`main.tex` L405):
even without assuming injectivity of `P.p`, for `h ≠ 0` and `N ≥ 1`, any `P : SolitonParams N`
satisfying `q_j = p_j⁻¹` and `DelayReductionCond2 h P` yields a `delayGramTau2 P z s` that
collapses identically to the `s`-independent 1-soliton `delay1DSolitonTau`. -/
theorem delayGramTau2_reciprocal_eq_oneSoliton {h : ℝ} (hh : h ≠ 0)
    {N : ℕ} (hN : 1 ≤ N) {P : SolitonParams N}
    (hrecip : ∀ j : Fin N, P.q j = (P.p j)⁻¹)
    (hcond : DelayReductionCond2 h P) (z s : ℝ) :
    delayGramTau2 P z s =
      delay1DSolitonTau (P.p ⟨0, hN⟩)
        (Real.log (∑ j : Fin N, Real.exp (P.phi0 j + P.psi0 j))) z := by
  let i0 : Fin N := ⟨0, hN⟩
  have hp_eq : ∀ j : Fin N, P.p j = P.p i0 :=
    fun j ↦ reciprocal_p_eq_of_delayReductionCond2 hh hrecip hcond j i0
  have hq_eq : ∀ j : Fin N, P.q j = (P.p i0)⁻¹ := fun j ↦ by
    rw [hrecip j, hp_eq j]
  have hphi : ∀ j : Fin N,
      delayGramPhi2 P z s j =
        Real.exp ((P.p i0 - (P.p i0)⁻¹) * z) * Real.exp (P.phi0 j + P.psi0 j) := by
    intro j
    rw [delayGramPhi2_def, hp_eq j, hq_eq j, inv_inv, ← Real.exp_add]
    congr 1
    ring
  let u : Fin N → ℝ := fun _ ↦ (P.p i0 - (P.p i0)⁻¹)⁻¹
  let v : Fin N → ℝ := fun j ↦ delayGramPhi2 P z s j
  have hmat : delayGramMatrix2 P z s = 1 + Matrix.vecMulVec u v := by
    ext i j
    rw [delayGramMatrix2_def, Matrix.of_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.vecMulVec_apply, hp_eq i, hq_eq j, div_eq_mul_inv, mul_comm (v j) (u i)]
  rw [delayGramTau2_def, hmat, det_add_vecMulVec, Matrix.det_one, Matrix.adjugate_one,
    Matrix.one_mulVec]
  have hdot : dotProduct v u =
      (Real.exp ((P.p i0 - (P.p i0)⁻¹) * z) * ∑ j : Fin N, Real.exp (P.phi0 j + P.psi0 j)) /
        (P.p i0 - (P.p i0)⁻¹) := by
    simp only [dotProduct, u, v, hphi, div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
  have hsum_pos : 0 < ∑ j : Fin N, Real.exp (P.phi0 j + P.psi0 j) :=
    Finset.sum_pos (fun j _ ↦ Real.exp_pos _) ⟨i0, Finset.mem_univ i0⟩
  rw [hdot, delay1DSolitonTau_def, Real.exp_add, Real.exp_log hsum_pos]

/-- Under `q₁ = 1 / p₁` (eq. (43)), `DelayReductionCond2 h P` on `N = 1` is equivalent to
`2 log p₁ = h (p₁ - p₁⁻¹)` (eq. (45)). -/
theorem delayReductionCond2_oneSoliton_iff (h : ℝ) {P : SolitonParams 1}
    (hq : P.q 0 = (P.p 0)⁻¹) :
    DelayReductionCond2 h P ↔ Delay1DReductionCond h (P.p 0) := by
  rw [delayReductionCond2_iff, delay1DReductionCond_iff]
  constructor
  · intro hcond
    have h0 := hcond 0
    rw [hq, Real.log_inv, inv_inv] at h0
    linarith
  · intro h1 i
    fin_cases i
    dsimp
    rw [hq, Real.log_inv, inv_inv]
    linarith

theorem smooth1D_delay1DSolitonTau (p₁ phi0 : ℝ) :
    Smooth1D (delay1DSolitonTau p₁ phi0) := by
  rw [smooth1D_iff]
  have heq : delay1DSolitonTau p₁ phi0 =
      fun z ↦ 1 + Real.exp ((p₁ - p₁⁻¹) * z + phi0) / (p₁ - p₁⁻¹) :=
    funext (delay1DSolitonTau_def p₁ phi0)
  rw [heq]
  exact contDiff_const.add
    (((contDiff_const.mul contDiff_id).add contDiff_const).exp.div_const _)

theorem delay1DSolitonTau_gt_one {p₁ : ℝ} (hp : 1 < p₁) (phi0 z : ℝ) :
    1 < delay1DSolitonTau p₁ phi0 z := by
  rw [delay1DSolitonTau_def]
  have hdiff : 0 < p₁ - p₁⁻¹ := by
    have hinv : p₁⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp
    linarith
  linarith [div_pos (Real.exp_pos ((p₁ - p₁⁻¹) * z + phi0)) hdiff]

theorem delay1DSolitonTau_pos {p₁ : ℝ} (hp : 1 < p₁) (phi0 z : ℝ) :
    0 < delay1DSolitonTau p₁ phi0 z :=
  lt_trans zero_lt_one (delay1DSolitonTau_gt_one hp phi0 z)

/-- **1-soliton solution theorem for the delay 1DTL equation** (eqs. (43)–(45), (38)):
whenever `0 < p₁`, `p₁ ≠ 1`, `2 log p₁ = h (p₁ - p₁⁻¹)`, and
`f(z) = delay1DSolitonTau p₁ phi0 z > 0`, `f` solves the bilinear delay 1DTL equation (41)
and `w(z) = (d²/dz²) log f(z)` satisfies both `w(z) = f(z+h) f(z-h) / f(z)² - 1` (eq. (44))
and the delay 1DTL equation (38). -/
theorem isDelay1DToda_oneSoliton {h p₁ phi0 : ℝ} (hp_pos : 0 < p₁) (hp_ne : p₁ ≠ 1)
    (hcond : Delay1DReductionCond h p₁) (hpos : ∀ z, 0 < delay1DSolitonTau p₁ phi0 z) :
    IsDelay1DTodaBilinear h (delay1DSolitonTau p₁ phi0) ∧
      (∀ z, delay1DSolitonW p₁ phi0 z =
        delay1DSolitonTau p₁ phi0 (z + h) * delay1DSolitonTau p₁ phi0 (z - h) /
          (delay1DSolitonTau p₁ phi0 z) ^ 2 - 1) ∧
      IsDelay1DTodaV h (delay1DSolitonW p₁ phi0) := by
  have hpq : p₁ ≠ p₁⁻¹ := by
    intro heq
    have hsq : p₁ ^ 2 = 1 := by
      calc
        p₁ ^ 2 = p₁ * p₁ := sq p₁
        _ = p₁ * p₁⁻¹ := by rw [← heq]
        _ = 1 := mul_inv_cancel₀ hp_pos.ne'
    rcases sq_eq_one_iff.mp hsq with h1 | hm1
    · exact hp_ne h1
    · linarith
  let P : SolitonParams 1 :=
    { p := fun _ ↦ p₁
      q := fun _ ↦ p₁⁻¹
      phi0 := fun _ ↦ phi0
      psi0 := fun _ ↦ 0
      p_pos := fun _ ↦ hp_pos
      q_pos := fun _ ↦ inv_pos.mpr hp_pos
      p_ne_q := fun _ _ ↦ hpq }
  have hPcond : DelayReductionCond2 h P :=
    (delayReductionCond2_oneSoliton_iff h (P := P) rfl).mpr hcond
  have hPpos : ∀ z s, 0 < delayGramTau2 P z s := by
    intro z s
    rw [delayGramTau2_oneSoliton_eq_delay1DSolitonTau rfl z s]
    simpa [P] using hpos z
  have h2d := (isDelay2DToda2_gramSoliton P hPcond hPpos).1
  have hconst : delayGramTau2 P = fun z _ ↦ delay1DSolitonTau p₁ phi0 z := by
    ext z s
    rw [delayGramTau2_oneSoliton_eq_delay1DSolitonTau rfl z s]
    simp [P]
  rw [hconst, isDelay2DToda2Bilinear_constS_iff] at h2d
  exact ⟨h2d, isDelay1DTodaV_and_potential_eq_of_bilinear
    (smooth1D_delay1DSolitonTau p₁ phi0) hpos h2d⟩

/-- Unconditional 1-soliton theorem for the delay 1DTL equation whenever `1 < p₁` and
`2 log p₁ = h (p₁ - p₁⁻¹)`. -/
theorem isDelay1DToda_oneSoliton_of_one_lt {h p₁ phi0 : ℝ} (hp : 1 < p₁)
    (hcond : Delay1DReductionCond h p₁) :
    IsDelay1DTodaBilinear h (delay1DSolitonTau p₁ phi0) ∧
      (∀ z, delay1DSolitonW p₁ phi0 z =
        delay1DSolitonTau p₁ phi0 (z + h) * delay1DSolitonTau p₁ phi0 (z - h) /
          (delay1DSolitonTau p₁ phi0 z) ^ 2 - 1) ∧
      IsDelay1DTodaV h (delay1DSolitonW p₁ phi0) :=
  isDelay1DToda_oneSoliton (lt_trans zero_lt_one hp) hp.ne' hcond (delay1DSolitonTau_pos hp phi0)

/-! ### 4. Joint Non-Vacuity Witnesses (`N = 1` and `N = 2`) -/

/-- **Non-vacuity witness for the 1-soliton delay 1DTL solution**: for `h = 1 / 2`, there exists
`p₁ > 2` satisfying `2 log p₁ = h (p₁ - p₁⁻¹)` and yielding a global smooth positive solution
`delay1DSolitonW p₁ 0` to `IsDelay1DTodaV h`. -/
theorem exists_delay1DSoliton_witness :
    ∃ p₁ : ℝ, 2 < p₁ ∧ Delay1DReductionCond (1 / 2) p₁ ∧
      (∀ z, 0 < delay1DSolitonTau p₁ 0 z) ∧
      IsDelay1DTodaV (1 / 2) (delay1DSolitonW p₁ 0) := by
  let g : ℝ → ℝ := fun p ↦ (1 / 2) * (p - p⁻¹) - 2 * Real.log p
  have hg_cont : ContinuousOn g (Set.Icc 2 16) := by
    refine (continuousOn_const.mul (continuousOn_id.sub (continuousOn_inv₀.mono ?_))).sub
      (continuousOn_const.mul (Real.continuousOn_log.mono ?_))
    · intro x hx
      exact ne_of_gt (by linarith [hx.1] : (0 : ℝ) < x)
    · intro x hx
      exact ne_of_gt (by linarith [hx.1] : (0 : ℝ) < x)
  have hlog2_gt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog2_lt : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hg2 : g 2 < 0 := by
    dsimp [g]
    norm_num
    linarith
  have hg16 : 0 < g 16 := by
    have h16 : Real.log 16 = 4 * Real.log 2 := by
      have hpow : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
      rw [hpow, Real.log_pow]
      push_cast
      ring
    dsimp [g]
    rw [h16]
    norm_num
    linarith
  have hmem : (0 : ℝ) ∈ Set.Ioo (g 2) (g 16) := ⟨hg2, hg16⟩
  obtain ⟨p₁, hp1_mem, hp1_root⟩ :=
    intermediate_value_Ioo (by norm_num : (2 : ℝ) ≤ 16) hg_cont hmem
  have hp1_gt2 : 2 < p₁ := hp1_mem.1
  have hp1_gt1 : 1 < p₁ := by linarith
  have hcond : Delay1DReductionCond (1 / 2) p₁ := by
    rw [delay1DReductionCond_iff]
    dsimp [g] at hp1_root
    linarith
  exact ⟨p₁, hp1_gt2, hcond, delay1DSolitonTau_pos hp1_gt1 0,
    (isDelay1DToda_oneSoliton_of_one_lt hp1_gt1 hcond).2.2⟩

private lemma exists_root_logSubHalf_left (c : ℝ) (hc1 : (-1 / 2 : ℝ) < c)
    (hc2 : c < Real.log 2 - 1) :
    ∃ q ∈ Set.Ioo (1 : ℝ) 2, Real.log q - (1 / 2) * q = c := by
  let φ : ℝ → ℝ := fun x ↦ Real.log x - (1 / 2) * x
  have hcont : ContinuousOn φ (Set.Icc 1 2) :=
    (Real.continuousOn_log.mono (fun x hx ↦ ne_of_gt (by linarith [hx.1] : (0 : ℝ) < x))).sub
      (continuousOn_const.mul continuousOn_id)
  have hφ1 : φ 1 = -1 / 2 := by
    simp only [φ, Real.log_one, mul_one, zero_sub]
    norm_num
  have hφ2 : φ 2 = Real.log 2 - 1 := by
    simp only [φ]
    ring
  exact intermediate_value_Ioo (by norm_num : (1 : ℝ) ≤ 2) hcont ⟨by linarith, by linarith⟩

private lemma exists_root_logSubHalf_right (c : ℝ) (hc1 : 2 * Real.log 2 - 2 < c)
    (hc2 : c < Real.log 2 - 1) :
    ∃ p ∈ Set.Ioo (2 : ℝ) 4, Real.log p - (1 / 2) * p = c := by
  let φ : ℝ → ℝ := fun x ↦ Real.log x - (1 / 2) * x
  have hcont : ContinuousOn φ (Set.Icc 2 4) :=
    (Real.continuousOn_log.mono
      (fun x (hx : x ∈ Set.Icc 2 4) ↦ ne_of_gt (by linarith [hx.1] : (0 : ℝ) < x))).sub
      (continuousOn_const.mul continuousOn_id)
  have hφ2 : φ 2 = Real.log 2 - 1 := by
    simp only [φ]
    ring
  have hφ4 : φ 4 = 2 * Real.log 2 - 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    dsimp [φ]
    rw [h4, Real.log_pow]
    push_cast
    ring
  exact intermediate_value_Ioo' (by norm_num : (2 : ℝ) ≤ 4) hcont ⟨by linarith, by linarith⟩

private lemma strictMonoOn_logSubHalf_Ioo :
    StrictMonoOn (fun x : ℝ ↦ Real.log x - (1 / 2) * x) (Set.Ioo 0 2) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 2) ?_ ?_
  · exact (Real.continuousOn_log.mono
      (fun x (hx : x ∈ Set.Ioo 0 2) ↦ hx.1.ne')).sub
      (continuousOn_const.mul continuousOn_id)
  · intro x hx
    simp only [interior_Ioo, Set.mem_Ioo] at hx
    have hx0 : x ≠ 0 := hx.1.ne'
    have hd : HasDerivAt (fun t : ℝ ↦ Real.log t - (1 / 2) * t) (x⁻¹ - 1 / 2) x := by
      have hsub : HasDerivAt (fun t : ℝ ↦ Real.log t - (1 / 2) * t) (x⁻¹ - (1 / 2) * 1) x :=
        (Real.hasDerivAt_log hx0).sub ((hasDerivAt_id x).const_mul (1 / 2))
      simpa only [mul_one] using hsub
    rw [hd.deriv]
    have hinv : (1 / 2 : ℝ) < x⁻¹ := by
      rw [one_div]
      exact inv_strictAnti₀ hx.1 hx.2
    linarith

private lemma strictAntiOn_logSubHalf_Ioi :
    StrictAntiOn (fun x : ℝ ↦ Real.log x - (1 / 2) * x) (Set.Ioi 2) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 2) ?_ ?_
  · exact (Real.continuousOn_log.mono
      (fun x (hx : x ∈ Set.Ioi 2) ↦ ne_of_gt (by linarith [Set.mem_Ioi.mp hx] : (0 : ℝ) < x))).sub
      (continuousOn_const.mul continuousOn_id)
  · intro x hx
    simp only [interior_Ioi, Set.mem_Ioi] at hx
    have hx_pos : 0 < x := by linarith
    have hd : HasDerivAt (fun t : ℝ ↦ Real.log t - (1 / 2) * t) (x⁻¹ - 1 / 2) x := by
      have hsub : HasDerivAt (fun t : ℝ ↦ Real.log t - (1 / 2) * t) (x⁻¹ - (1 / 2) * 1) x :=
        (Real.hasDerivAt_log hx_pos.ne').sub ((hasDerivAt_id x).const_mul (1 / 2))
      simpa only [mul_one] using hsub
    rw [hd.deriv]
    have hinv : x⁻¹ < (1 / 2 : ℝ) := by
      rw [one_div]
      exact inv_strictAnti₀ (by norm_num : (0 : ℝ) < 2) hx
    linarith

/-- **Non-vacuity witness for the 2-soliton delay 2DTL solution**: for `h = 1 / 2`, there exists
an `N = 2` parameter configuration `P : SolitonParams 2` satisfying `P.OrderedWaveNumbers` and
`DelayReductionCond1 (1 / 2) P`, hence yielding a globally positive (`1 ≤ f(z, y)`) 2-soliton
solution to `IsDelay2DToda1V (1 / 2)`. -/
theorem exists_delay2DToda1_twoSoliton_witness :
    ∃ P : SolitonParams 2, P.OrderedWaveNumbers ∧ DelayReductionCond1 (1 / 2) P ∧
      (∀ z y, 1 ≤ delayGramTau1 P z y) ∧
      IsDelay2DToda1V (1 / 2) (delayPotential1FromTau (delayGramTau1 P)) := by
  have hlog2_gt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog2_lt : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  obtain ⟨q₀, hq0_mem, hq0_eq⟩ := exists_root_logSubHalf_left (-2 / 5)
    (by norm_num) (by linarith)
  obtain ⟨q₁, hq1_mem, hq1_eq⟩ := exists_root_logSubHalf_left (-9 / 20)
    (by norm_num) (by linarith)
  obtain ⟨p₀, hp0_mem, hp0_eq⟩ := exists_root_logSubHalf_right (-2 / 5)
    (by linarith) (by linarith)
  obtain ⟨p₁, hp1_mem, hp1_eq⟩ := exists_root_logSubHalf_right (-9 / 20)
    (by linarith) (by linarith)
  have hq1_lt_q0 : q₁ < q₀ := by
    have hq0_in : q₀ ∈ Set.Ioo (0 : ℝ) 2 := ⟨by linarith [hq0_mem.1], hq0_mem.2⟩
    have hq1_in : q₁ ∈ Set.Ioo (0 : ℝ) 2 := ⟨by linarith [hq1_mem.1], hq1_mem.2⟩
    by_contra hle
    push Not at hle
    have := strictMonoOn_logSubHalf_Ioo.monotoneOn hq0_in hq1_in hle
    linarith
  have hp0_lt_p1 : p₀ < p₁ := by
    have hp0_in : p₀ ∈ Set.Ioi (2 : ℝ) := hp0_mem.1
    have hp1_in : p₁ ∈ Set.Ioi (2 : ℝ) := hp1_mem.1
    by_contra hle
    push Not at hle
    have := strictAntiOn_logSubHalf_Ioi.antitoneOn hp1_in hp0_in hle
    linarith
  let pFun : Fin 2 → ℝ := ![p₀, p₁]
  let qFun : Fin 2 → ℝ := ![q₀, q₁]
  have hp_pos : ∀ i : Fin 2, 0 < pFun i := by
    intro i
    fin_cases i <;> simp [pFun] <;> linarith [hp0_mem.1, hp1_mem.1]
  have hq_pos : ∀ i : Fin 2, 0 < qFun i := by
    intro i
    fin_cases i <;> simp [qFun] <;> linarith [hq0_mem.1, hq1_mem.1]
  have hq_lt_p : ∀ i j : Fin 2, qFun j < pFun i := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [pFun, qFun] <;>
      linarith [hq0_mem.2, hq1_mem.2, hp0_mem.1, hp1_mem.1]
  let P : SolitonParams 2 :=
    { p := pFun
      q := qFun
      phi0 := fun _ ↦ 0
      psi0 := fun _ ↦ 0
      p_pos := hp_pos
      q_pos := hq_pos
      p_ne_q := fun i j ↦ ne_of_gt (hq_lt_p i j) }
  have hord : P.OrderedWaveNumbers := by
    rw [SolitonParams.orderedWaveNumbers_iff]
    refine ⟨?_, ?_, hq_lt_p⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [P, pFun]
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [P, qFun]
  have hcond : DelayReductionCond1 (1 / 2) P := by
    rw [delayReductionCond1_iff]
    intro i
    fin_cases i
    · dsimp [P, pFun, qFun]
      linarith
    · dsimp [P, pFun, qFun]
      linarith
  exact ⟨P, hord, hcond, delayGramTau1_ge_one_of_orderedWaveNumbers hord,
    (isDelay2DToda1_gramSoliton_of_orderedWaveNumbers hcond hord).2.2⟩

private lemma continuousOn_logSubLinInv (a b : ℝ) {u v : ℝ} (hu : 0 < u) :
    ContinuousOn (fun x : ℝ ↦ Real.log x - a * x + b * x⁻¹) (Set.Icc u v) := by
  have hnz : ∀ x ∈ Set.Icc u v, x ≠ 0 := fun x hx ↦ ne_of_gt (lt_of_lt_of_le hu hx.1)
  exact ((Real.continuousOn_log.mono hnz).sub (continuousOn_const.mul continuousOn_id)).add
    (continuousOn_const.mul (continuousOn_inv₀.mono hnz))

private lemma hasDerivAt_logSubLinInv (a b x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ Real.log t - a * t + b * t⁻¹)
      (x⁻¹ - a - b * x⁻¹ ^ 2) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.log t - a * t) (x⁻¹ - a * 1) x :=
    (Real.hasDerivAt_log hx).sub ((hasDerivAt_id x).const_mul a)
  have h2 : HasDerivAt (fun t : ℝ ↦ b * t⁻¹) (b * (-(x ^ 2)⁻¹)) x :=
    (hasDerivAt_inv hx).const_mul b
  convert h1.add h2 using 1
  field_simp
  ring

private lemma exists_ordered_twoSoliton_logSubLinInv {a b M c₀ c₁ : ℝ}
    (hM : 4 < M) (hc : c₁ < c₀)
    (hL0 : Real.log (1 / 2) - a * (1 / 2) + b * (1 / 2)⁻¹ < c₁)
    (hL1 : c₀ < Real.log 1 - a * 1 + b * 1⁻¹)
    (hR1 : c₀ < Real.log 4 - a * 4 + b * 4⁻¹)
    (hR2 : Real.log M - a * M + b * M⁻¹ < c₁)
    (hmonoL : StrictMonoOn (fun x : ℝ ↦ Real.log x - a * x + b * x⁻¹) (Set.Ioo (1 / 2) 1))
    (hantiR : StrictAntiOn (fun x : ℝ ↦ Real.log x - a * x + b * x⁻¹) (Set.Ioo 4 M)) :
    ∃ P : SolitonParams 2, P.OrderedWaveNumbers ∧
      ∀ i : Fin 2, Real.log (P.p i) - Real.log (P.q i) =
        a * P.p i - b * (P.p i)⁻¹ - (a * P.q i - b * (P.q i)⁻¹) := by
  let φ : ℝ → ℝ := fun x ↦ Real.log x - a * x + b * x⁻¹
  have hφL0 : φ (1 / 2) < c₁ := hL0
  have hφL1 : c₀ < φ 1 := hL1
  have hφR1 : c₀ < φ 4 := hR1
  have hφR2 : φ M < c₁ := hR2
  have hcontL : ContinuousOn φ (Set.Icc (1 / 2) 1) :=
    continuousOn_logSubLinInv a b (by norm_num)
  have hcontR : ContinuousOn φ (Set.Icc 4 M) :=
    continuousOn_logSubLinInv a b (by norm_num)
  obtain ⟨q₀, hq0_mem, hq0_eq⟩ :=
    intermediate_value_Ioo (by norm_num : (1 / 2 : ℝ) ≤ 1) hcontL ⟨by linarith, hφL1⟩
  obtain ⟨q₁, hq1_mem, hq1_eq⟩ :=
    intermediate_value_Ioo (by norm_num : (1 / 2 : ℝ) ≤ 1) hcontL ⟨hφL0, by linarith⟩
  obtain ⟨p₀, hp0_mem, hp0_eq⟩ :=
    intermediate_value_Ioo' (le_of_lt hM) hcontR ⟨by linarith, hφR1⟩
  obtain ⟨p₁, hp1_mem, hp1_eq⟩ :=
    intermediate_value_Ioo' (le_of_lt hM) hcontR ⟨hφR2, by linarith⟩
  have hq1_lt_q0 : q₁ < q₀ := by
    by_contra hle
    push Not at hle
    have := hmonoL.monotoneOn hq0_mem hq1_mem hle
    linarith
  have hp0_lt_p1 : p₀ < p₁ := by
    by_contra hle
    push Not at hle
    have := hantiR.antitoneOn hp1_mem hp0_mem hle
    linarith
  let pFun : Fin 2 → ℝ := ![p₀, p₁]
  let qFun : Fin 2 → ℝ := ![q₀, q₁]
  have hp_pos : ∀ i : Fin 2, 0 < pFun i := by
    intro i
    fin_cases i <;> simp [pFun] <;> linarith [hp0_mem.1, hp1_mem.1]
  have hq_pos : ∀ i : Fin 2, 0 < qFun i := by
    intro i
    fin_cases i <;> simp [qFun] <;> linarith [hq0_mem.1, hq1_mem.1]
  have hq_lt_p : ∀ i j : Fin 2, qFun j < pFun i := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [pFun, qFun] <;>
      linarith [hq0_mem.2, hq1_mem.2, hp0_mem.1, hp1_mem.1]
  let P : SolitonParams 2 :=
    { p := pFun
      q := qFun
      phi0 := fun _ ↦ 0
      psi0 := fun _ ↦ 0
      p_pos := hp_pos
      q_pos := hq_pos
      p_ne_q := fun i j ↦ ne_of_gt (hq_lt_p i j) }
  have hord : P.OrderedWaveNumbers := by
    rw [SolitonParams.orderedWaveNumbers_iff]
    refine ⟨?_, ?_, hq_lt_p⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [P, pFun]
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [P, qFun]
  refine ⟨P, hord, fun i ↦ ?_⟩
  fin_cases i
  · dsimp [P, pFun, qFun]
    dsimp [φ] at hp0_eq hq0_eq
    linarith
  · dsimp [P, pFun, qFun]
    dsimp [φ] at hp1_eq hq1_eq
    linarith

/-- **Non-vacuity witness for the 2-soliton Delay Reduction II solution**: for `h = 1 / 2`, there
exists an `N = 2` parameter configuration `P : SolitonParams 2` satisfying `P.OrderedWaveNumbers`
and `DelayReductionCond2 (1 / 2) P`, yielding a globally positive (`1 ≤ f(z, s)`) 2-soliton
solution to `IsDelay2DToda2V (1 / 2)`. -/
theorem exists_delay2DToda2_twoSoliton_witness :
    ∃ P : SolitonParams 2, P.OrderedWaveNumbers ∧ DelayReductionCond2 (1 / 2) P ∧
      (∀ z s, 1 ≤ delayGramTau2 P z s) ∧
      IsDelay2DToda2V (1 / 2) (delayPotential2FromTau (delayGramTau2 P)) := by
  have hlog2_gt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog2_lt : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hlogHalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [one_div, Real.log_inv]
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    have hpow : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [hpow, Real.log_pow]
    push_cast
    ring
  have hlog16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
    have hpow : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
    rw [hpow, Real.log_pow]
    push_cast
    ring
  have hmonoL : StrictMonoOn
      (fun x : ℝ ↦ Real.log x - (1 / 4) * x + (1 / 4) * x⁻¹) (Set.Ioo (1 / 2) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo (1 / 2) 1)
      ((continuousOn_logSubLinInv (1 / 4) (1 / 4) (by norm_num)).mono Set.Ioo_subset_Icc_self) ?_
    intro x hx
    simp only [interior_Ioo, Set.mem_Ioo] at hx
    have hx_pos : 0 < x := by linarith [hx.1]
    rw [(hasDerivAt_logSubLinInv (1 / 4) (1 / 4) x hx_pos.ne').deriv]
    have hnum : 0 < 4 * x - x ^ 2 - 1 := by nlinarith [hx.1, hx.2]
    have hden : 0 < 4 * x ^ 2 := by positivity
    have hid : x⁻¹ - 1 / 4 - (1 / 4) * x⁻¹ ^ 2 = (4 * x - x ^ 2 - 1) / (4 * x ^ 2) := by
      field_simp
    rw [hid]
    exact div_pos hnum hden
  have hantiR : StrictAntiOn
      (fun x : ℝ ↦ Real.log x - (1 / 4) * x + (1 / 4) * x⁻¹) (Set.Ioo 4 16) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioo 4 16)
      ((continuousOn_logSubLinInv (1 / 4) (1 / 4) (by norm_num)).mono Set.Ioo_subset_Icc_self) ?_
    intro x hx
    simp only [interior_Ioo, Set.mem_Ioo] at hx
    have hx_pos : 0 < x := by linarith [hx.1]
    rw [(hasDerivAt_logSubLinInv (1 / 4) (1 / 4) x hx_pos.ne').deriv]
    have hnum : 0 < x ^ 2 - 4 * x + 1 := by nlinarith [hx.1]
    have hden : 0 < 4 * x ^ 2 := by positivity
    have hid : x⁻¹ - 1 / 4 - (1 / 4) * x⁻¹ ^ 2 = -((x ^ 2 - 4 * x + 1) / (4 * x ^ 2)) := by
      field_simp
      ring
    rw [hid, neg_lt_zero]
    exact div_pos hnum hden
  obtain ⟨P, hord, hrel⟩ := exists_ordered_twoSoliton_logSubLinInv
    (a := 1 / 4) (b := 1 / 4) (M := 16) (c₀ := -1 / 10) (c₁ := -1 / 5)
    (by norm_num) (by norm_num)
    (by rw [hlogHalf]; norm_num; linarith)
    (by norm_num)
    (by rw [hlog4]; norm_num; linarith)
    (by rw [hlog16]; norm_num; linarith)
    hmonoL hantiR
  have hcond : DelayReductionCond2 (1 / 2) P := by
    rw [delayReductionCond2_iff]
    intro i
    have hi := hrel i
    linarith
  exact ⟨P, hord, hcond, delayGramTau2_ge_one_of_orderedWaveNumbers hord,
    (isDelay2DToda2_gramSoliton_of_orderedWaveNumbers hcond hord).2.2⟩

/-- **Non-vacuity witness for the 2-soliton Delay Reduction III solution**: for `h₁ = 1 / 2` and
`h₂ = 1 / 4`, there exists an `N = 2` parameter configuration `P : SolitonParams 2` satisfying
`P.OrderedWaveNumbers` and `DelayReductionCond3 (1 / 2) (1 / 4) P`, yielding a globally positive
(`1 ≤ f(z₁, z₂)`) 2-soliton solution to `IsDelay2DToda3V (1 / 2) (1 / 4)`. -/
theorem exists_delay2DToda3_twoSoliton_witness :
    ∃ P : SolitonParams 2, P.OrderedWaveNumbers ∧ DelayReductionCond3 (1 / 2) (1 / 4) P ∧
      (∀ z₁ z₂, 1 ≤ delayGramTau3 P z₁ z₂) ∧
      IsDelay2DToda3V (1 / 2) (1 / 4) (delayPotential3FromTau (delayGramTau3 P)) := by
  have hlog2_gt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog2_lt : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hlogHalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [one_div, Real.log_inv]
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    have hpow : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [hpow, Real.log_pow]
    push_cast
    ring
  have hlog8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
    have hpow : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
    rw [hpow, Real.log_pow]
    push_cast
    ring
  have hmonoL : StrictMonoOn
      (fun x : ℝ ↦ Real.log x - (3 / 8) * x + (1 / 8) * x⁻¹) (Set.Ioo (1 / 2) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo (1 / 2) 1)
      ((continuousOn_logSubLinInv (3 / 8) (1 / 8) (by norm_num)).mono Set.Ioo_subset_Icc_self) ?_
    intro x hx
    simp only [interior_Ioo, Set.mem_Ioo] at hx
    have hx_pos : 0 < x := by linarith [hx.1]
    rw [(hasDerivAt_logSubLinInv (3 / 8) (1 / 8) x hx_pos.ne').deriv]
    have hnum : 0 < 8 * x - 3 * x ^ 2 - 1 := by nlinarith [hx.1, hx.2]
    have hden : 0 < 8 * x ^ 2 := by positivity
    have hid : x⁻¹ - 3 / 8 - (1 / 8) * x⁻¹ ^ 2 = (8 * x - 3 * x ^ 2 - 1) / (8 * x ^ 2) := by
      field_simp
    rw [hid]
    exact div_pos hnum hden
  have hantiR : StrictAntiOn
      (fun x : ℝ ↦ Real.log x - (3 / 8) * x + (1 / 8) * x⁻¹) (Set.Ioo 4 8) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioo 4 8)
      ((continuousOn_logSubLinInv (3 / 8) (1 / 8) (by norm_num)).mono Set.Ioo_subset_Icc_self) ?_
    intro x hx
    simp only [interior_Ioo, Set.mem_Ioo] at hx
    have hx_pos : 0 < x := by linarith [hx.1]
    rw [(hasDerivAt_logSubLinInv (3 / 8) (1 / 8) x hx_pos.ne').deriv]
    have hnum : 0 < 3 * x ^ 2 - 8 * x + 1 := by nlinarith [hx.1]
    have hden : 0 < 8 * x ^ 2 := by positivity
    have hid : x⁻¹ - 3 / 8 - (1 / 8) * x⁻¹ ^ 2 = -((3 * x ^ 2 - 8 * x + 1) / (8 * x ^ 2)) := by
      field_simp
      ring
    rw [hid, neg_lt_zero]
    exact div_pos hnum hden
  obtain ⟨P, hord, hrel⟩ := exists_ordered_twoSoliton_logSubLinInv
    (a := 3 / 8) (b := 1 / 8) (M := 8) (c₀ := -3 / 10) (c₁ := -2 / 5)
    (by norm_num) (by norm_num)
    (by rw [hlogHalf]; norm_num; linarith)
    (by norm_num)
    (by rw [hlog4]; norm_num; linarith)
    (by rw [hlog8]; norm_num; linarith)
    hmonoL hantiR
  have hcond : DelayReductionCond3 (1 / 2) (1 / 4) P := by
    rw [delayReductionCond3_iff]
    intro i
    have hi := hrel i
    linarith
  exact ⟨P, hord, hcond, delayGramTau3_ge_one_of_orderedWaveNumbers hord,
    (isDelay2DToda3_gramSoliton_of_orderedWaveNumbers hcond hord).2.2⟩

end Papers.arxiv_2201_09473
