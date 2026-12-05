/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wentao Hu, Zhengce Zhang, "Liouville--type
   Theorems for Steady MHD and Hall--MHD Equations in $\R^2 \times \T$", arXiv:2212.05809,
   https://arxiv.org/abs/2212.05809. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_05809.Bogovskii
public import Papers.arxiv_2212_05809.Cylindrical
public import Papers.arxiv_2212_05809.CylindricalBoxIntegrals
public import Papers.arxiv_2212_05809.CutoffEnergyBasic
public import Papers.arxiv_2212_05809.ParametricBogovskiiSlices
public import Papers.arxiv_2212_05809.Poincare

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Parametric 2D Bogovskii Potential Family in Cylindrical Coordinates

Constructs the parameter-dependent 2D Bogovskii potential `(vr, vz)` and its weak derivatives
`(∂_r vr, ∂_z vr, ∂_r vz, ∂_z vz, ∂_θ vr, ∂_θ vz)` on `(R - 1, R) × (0, 2π) × (0, 1)` for
smooth `2π`-periodic `z`-mean-zero data `f(r, θ, z)` (`\eqref{eq: divV=rur}` and
`\eqref{eq: divV'=rur'}` of `arXiv:2212.05809`), together with `L^2` and integration-by-parts
estimates on the cylindrical parameter box.

## Main declarations

* `Papers.arxiv_2212_05809.bogovskiiConstP`:
  `R`-independent `L^2` Bogovskii constant for the parametric 2D solver.
* `Papers.arxiv_2212_05809.exists_bogovskii_rect2D_full`:
  existence, measurability, `L^2` bounds, and `(r, z, θ)` integration-by-parts identities for
  the parametric 2D Bogovskii potential family.

## Source correspondence

Corresponds to `main.tex` (arXiv:2212.05809) Section 3.1:
* Parametric 2D Bogovskii family (`\eqref{eq: divV=rur}`, `\eqref{eq: divV'=rur'}`,
  `\eqref{eq: DV_estimate}`, `\eqref{eq: DV'_estimate}`): `exists_bogovskii_rect2D_full`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2212_05809

open MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace Real Interval

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

section ParametricBogovskiiFull

private abbrev W1pSqP := TauCeti.W1p volume unitSquareOpen 2

private def bogovskiiOpSqP : Lp ℝ 2 μSqP →L[ℝ] TauCeti.PDE.SobolevH10Vec unitSquareOpen :=
  Classical.choose exists_bogovskii_unitSquare

private lemma bogovskiiOpSqP_div (g : Lp ℝ 2 μSqP)
    (hmean : ∫ x in (unitSquareOpen : Set Euclid2P), (g : Euclid2P → ℝ) x = 0) :
    TauCeti.PDE.sobolevDivH10L (bogovskiiOpSqP g) = g :=
  Classical.choose_spec exists_bogovskii_unitSquare g hmean

/-- `R`-independent `L^2` Bogovskii constant on `[R - 1, R] × [0, 1]`. -/
def bogovskiiConstP : ℝ :=
  3 * (‖Classical.choose exists_bogovskii_unitSquare‖ ^ 2 + 1)

lemma bogovskiiConstP_def :
    bogovskiiConstP = 3 * (‖Classical.choose exists_bogovskii_unitSquare‖ ^ 2 + 1) := rfl

lemma bogovskiiConstP_pos : 0 < bogovskiiConstP := by
  rw [bogovskiiConstP]
  have h0 : 0 ≤ ‖Classical.choose exists_bogovskii_unitSquare‖ ^ 2 := sq_nonneg _
  linarith

private def evalRect2DP (R : ℝ) (u : Lp ℝ 2 μSqP) (r z : ℝ) : ℝ :=
  (u : Euclid2P → ℝ) (toEuclid2P (r - (R - 1), z))

private lemma toEuclid2P_eta (x : Euclid2P) : toEuclid2P (x 0, x 1) = x := by
  ext i; fin_cases i <;> rfl

private lemma deriv_line_eq_fderivP {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {x v : E} (hg : DifferentiableAt ℝ g x) :
    deriv (fun t : ℝ ↦ g (x + t • v)) 0 = fderiv ℝ g x v := by
  have h1 : HasFDerivAt (fun t : ℝ ↦ t • v) ((ContinuousLinearMap.id ℝ ℝ).smulRight v) 0 :=
    (hasFDerivAt_id (0 : ℝ)).smul_const v
  have hp : HasDerivAt (fun t : ℝ ↦ x + t • v) v (0 : ℝ) := by
    simpa using (h1.const_add x).hasDerivAt
  have hg0 : HasFDerivAt g (fderiv ℝ g x) (x + (0 : ℝ) • v) := by simpa using hg.hasFDerivAt
  exact (hg0.comp_hasDerivAt (0 : ℝ) hp).deriv

private lemma deriv_add_const_eqP {g : ℝ → ℝ} (hg : Differentiable ℝ g) (c θ : ℝ) :
    deriv (fun φ ↦ g (φ + c)) θ = deriv g (θ + c) := by
  have hc : HasDerivAt (fun φ : ℝ ↦ g (φ + c)) (deriv g (θ + c) * 1) θ :=
    (hg (θ + c)).hasDerivAt.comp θ ((hasDerivAt_id θ).add_const c)
  simpa using hc.deriv

private lemma deriv_zero_add_constP {g : ℝ → ℝ} (hg : Differentiable ℝ g) (c : ℝ) :
    deriv (fun t : ℝ ↦ g (c + t)) 0 = deriv g c := by
  have heq : (fun t : ℝ ↦ g (c + t)) = fun t ↦ g (t + c) := funext fun t ↦ by rw [add_comm]
  rw [heq, deriv_add_const_eqP hg c 0, zero_add]

private lemma contDiff_shift2DP {k : WithTop ℕ∞} {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ k (fun q : ℝ × ℝ ↦ f q.1 q.2)) (R : ℝ) :
    ContDiff ℝ k (fun x : Euclid2P ↦ f (R - 1 + x 0) (x 1)) :=
  hf.comp ((contDiff_const.add ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff)).prodMk
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)

private lemma fderiv_shift2D_singleP {G : ℝ → ℝ → ℝ}
    (hG : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ G q.1 q.2))
    (R : ℝ) (x : Euclid2P) (i : Fin 2) :
    fderiv ℝ (fun y : Euclid2P ↦ G (R - 1 + y 0) (y 1)) x (EuclideanSpace.single i (1 : ℝ)) =
      if i = 0 then deriv (fun ρ ↦ G ρ (x 1)) (R - 1 + x 0)
      else deriv (fun ζ ↦ G (R - 1 + x 0) ζ) (x 1) := by
  rw [← deriv_line_eq_fderivP (((contDiff_shift2DP hG R).differentiable one_ne_zero) x)]
  fin_cases i
  · change deriv (fun t : ℝ ↦
        G (R - 1 + (x + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp 0)
          ((x + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp 1)) 0 =
      deriv (fun ρ ↦ G ρ (x 1)) (R - 1 + x 0)
    have hd : Differentiable ℝ (fun ρ : ℝ ↦ G ρ (x 1)) :=
      (hG.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero
    have heqfn : (fun t : ℝ ↦
        G (R - 1 + (x + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp 0)
          ((x + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp 1)) =
        fun t ↦ G (R - 1 + x 0 + t) (x 1) := by
      funext t; simp [EuclideanSpace.single, add_assoc]
    rw [heqfn, deriv_zero_add_constP hd]
  · change deriv (fun t : ℝ ↦
        G (R - 1 + (x + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)).ofLp 0)
          ((x + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)).ofLp 1)) 0 =
      deriv (fun ζ ↦ G (R - 1 + x 0) ζ) (x 1)
    have hd : Differentiable ℝ (fun ζ : ℝ ↦ G (R - 1 + x 0) ζ) :=
      (hG.comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero
    have heqfn : (fun t : ℝ ↦
        G (R - 1 + (x + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)).ofLp 0)
          ((x + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)).ofLp 1)) =
        fun t ↦ G (R - 1 + x 0) (x 1 + t) := by
      funext t; simp [EuclideanSpace.single]
    rw [heqfn, deriv_zero_add_constP hd]

private lemma integrableOn_rectDomP_of_unitSquareOpen (R : ℝ) {g : ℝ → ℝ → ℝ}
    (hh : IntegrableOn (fun x : Euclid2P ↦ g (R - 1 + x 0) (x 1))
      (unitSquareOpen : Set Euclid2P) volume) :
    IntegrableOn (fun q : ℝ × ℝ ↦ g q.1 q.2) (rectDomP R) volume :=
  (integrableOn_shift_rect2D_iffP R).mp (integrableOn_unitSquareOpen_iffP.mp hh)

private lemma integrableOn_mul_evalRect2DP (R : ℝ) {c : ℝ → ℝ → ℝ}
    (hc : Continuous (fun q : ℝ × ℝ ↦ c q.1 q.2)) (u : Lp ℝ 2 μSqP) :
    IntegrableOn (fun q : ℝ × ℝ ↦ c q.1 q.2 * evalRect2DP R u q.1 q.2) (rectDomP R) volume := by
  refine integrableOn_rectDomP_of_unitSquareOpen R (g := fun r z ↦ c r z * evalRect2DP R u r z) ?_
  have hc' : Continuous (fun x : Euclid2P ↦ c (R - 1 + x 0) (x 1)) :=
    hc.comp ((continuous_const.add (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).prodMk
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
  have hint := (memLp_two_of_continuous_of_isBounded bornology_isBounded_unitSquareOpen
    hc').integrable_mul (Lp.memLp u)
  refine hint.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [evalRect2DP, toEuclid2P_eta]

private lemma rectIntP_mul_rep_eq_evalRect2DP (R : ℝ) {c : ℝ → ℝ → ℝ}
    (hc : Continuous (fun q : ℝ × ℝ ↦ c q.1 q.2))
    {rep : Euclid2P → ℝ} {u : Lp ℝ 2 μSqP} (hae : rep =ᵐ[μSqP] (u : Euclid2P → ℝ)) :
    rectIntP R (fun r z ↦ c r z * rep (toEuclid2P (r - (R - 1), z))) =
      rectIntP R (fun r z ↦ c r z * evalRect2DP R u r z) := by
  have hc' : Continuous (fun x : Euclid2P ↦ c (R - 1 + x 0) (x 1)) :=
    hc.comp ((continuous_const.add (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).prodMk
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
  have hu_int : IntegrableOn (fun x : Euclid2P ↦ c (R - 1 + x 0) (x 1) * (u : Euclid2P → ℝ) x)
      (unitSquareOpen : Set Euclid2P) volume :=
    (memLp_two_of_continuous_of_isBounded bornology_isBounded_unitSquareOpen hc').integrable_mul
      (Lp.memLp u)
  have hrep_int : IntegrableOn
      (fun x : Euclid2P ↦ c (R - 1 + x 0) (x 1) * rep (toEuclid2P (x 0, x 1)))
      (unitSquareOpen : Set Euclid2P) volume := by
    refine hu_int.congr (hae.symm.mono fun x hx ↦ ?_)
    simp [toEuclid2P_eta, hx]
  have hrep_rect : IntegrableOn
      (fun q : ℝ × ℝ ↦ c q.1 q.2 * rep (toEuclid2P (q.1 - (R - 1), q.2)))
      (rectDomP R) volume :=
    integrableOn_rectDomP_of_unitSquareOpen R
      (g := fun r z ↦ c r z * rep (toEuclid2P (r - (R - 1), z)))
      (by simpa [add_sub_cancel_left] using hrep_int)
  rw [rectIntP_eq_unitSquareOpen R _ hrep_rect,
    rectIntP_eq_unitSquareOpen R _ (integrableOn_mul_evalRect2DP R hc u)]
  refine integral_congr_ae (hae.mono fun x hx ↦ ?_)
  simp [evalRect2DP, toEuclid2P_eta, hx]

private lemma ibp_rect2D_divP (R : ℝ) {f : ℝ → ℝ → ℝ}
    (V : TauCeti.PDE.SobolevH10Vec unitSquareOpen)
    (hdiv : (TauCeti.PDE.sobolevDivH10L V : Euclid2P → ℝ) =ᵐ[μSqP]
      fun x : Euclid2P ↦ f (R - 1 + x 0) (x 1))
    {G : ℝ → ℝ → ℝ} (hG : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ G q.1 q.2)) :
    rectIntP R (fun r z ↦ G r z * f r z) =
      -(rectIntP R (fun r z ↦
        deriv (fun ρ ↦ G ρ z) r * evalRect2DP R (TauCeti.W1p.value (V 0 : W1pSqP)) r z +
        deriv (fun ζ ↦ G r ζ) z * evalRect2DP R (TauCeti.W1p.value (V 1 : W1pSqP)) r z)) := by
  have hibp := integral_mul_sobolevDivH10L_unitSquare (contDiff_shift2DP hG R) V
  have hG_mem : MemLp (fun x : Euclid2P ↦ G (R - 1 + x 0) (x 1)) 2 μSqP :=
    memLp_two_of_continuous_of_isBounded bornology_isBounded_unitSquareOpen
      (contDiff_shift2DP hG R).continuous
  have hL_int_sq : IntegrableOn (fun x : Euclid2P ↦ G (R - 1 + x 0) (x 1) * f (R - 1 + x 0) (x 1))
      (unitSquareOpen : Set Euclid2P) volume :=
    (hG_mem.integrable_mul (Lp.memLp (TauCeti.PDE.sobolevDivH10L V))).congr
      (hdiv.mono fun _ hx ↦ by simp only [Pi.mul_apply]; rw [hx])
  have hL : rectIntP R (fun r z ↦ G r z * f r z) =
      ∫ x in (unitSquareOpen : Set Euclid2P),
        G (R - 1 + x 0) (x 1) * (TauCeti.PDE.sobolevDivH10L V : Euclid2P → ℝ) x := by
    rw [rectIntP_eq_unitSquareOpen R _ (integrableOn_rectDomP_of_unitSquareOpen R hL_int_sq)]
    exact integral_congr_ae (hdiv.mono fun _ hx ↦ by dsimp only; rw [hx])
  have hint : ∀ i : Fin 2, IntegrableOn (fun x : Euclid2P ↦
      fderiv ℝ (fun y : Euclid2P ↦ G (R - 1 + y 0) (y 1)) x (EuclideanSpace.single i (1 : ℝ)) *
        TauCeti.W1p.value (V i : W1pSqP) x) (unitSquareOpen : Set Euclid2P) volume := fun i ↦
    (memLp_two_of_continuous_of_isBounded bornology_isBounded_unitSquareOpen
      (((contDiff_shift2DP hG R).continuous_fderiv one_ne_zero).clm_apply
        continuous_const)).integrable_mul (Lp.memLp _)
  have hsum := integral_add (hint 0) (hint 1)
  dsimp only at hsum
  have hR_int_sq : IntegrableOn (fun x : Euclid2P ↦
      deriv (fun ρ ↦ G ρ (x 1)) (R - 1 + x 0) *
        evalRect2DP R (TauCeti.W1p.value (V 0 : W1pSqP)) (R - 1 + x 0) (x 1) +
      deriv (fun ζ ↦ G (R - 1 + x 0) ζ) (x 1) *
        evalRect2DP R (TauCeti.W1p.value (V 1 : W1pSqP)) (R - 1 + x 0) (x 1))
      (unitSquareOpen : Set Euclid2P) volume := by
    refine ((hint 0).add (hint 1)).congr (Filter.Eventually.of_forall fun x ↦ ?_)
    have h0 := fderiv_shift2D_singleP hG R x 0
    have h1 := fderiv_shift2D_singleP hG R x 1
    simp only [↓reduceIte, Fin.reduceEq] at h0 h1
    simp only [Pi.add_apply, evalRect2DP, add_sub_cancel_left, toEuclid2P_eta]
    exact congrArg₂ (· + ·) (congrArg (· * _) h0) (congrArg (· * _) h1)
  have hR_eq : (∫ x in (unitSquareOpen : Set Euclid2P),
      ((fderiv ℝ (fun y : Euclid2P ↦ G (R - 1 + y 0) (y 1)) x)
          (EuclideanSpace.single (0 : Fin 2) 1) *
        TauCeti.W1p.value (V 0 : W1pSqP) x +
      (fderiv ℝ (fun y : Euclid2P ↦ G (R - 1 + y 0) (y 1)) x)
          (EuclideanSpace.single (1 : Fin 2) 1) *
        TauCeti.W1p.value (V 1 : W1pSqP) x)) =
      rectIntP R (fun r z ↦
        deriv (fun ρ ↦ G ρ z) r * evalRect2DP R (TauCeti.W1p.value (V 0 : W1pSqP)) r z +
        deriv (fun ζ ↦ G r ζ) z * evalRect2DP R (TauCeti.W1p.value (V 1 : W1pSqP)) r z) := by
    rw [rectIntP_eq_unitSquareOpen R _ (integrableOn_rectDomP_of_unitSquareOpen R hR_int_sq)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    have h0 := fderiv_shift2D_singleP hG R x 0
    have h1 := fderiv_shift2D_singleP hG R x 1
    simp only [↓reduceIte, Fin.reduceEq] at h0 h1
    simp only [evalRect2DP, add_sub_cancel_left, toEuclid2P_eta]
    exact congrArg₂ (· + ·) (congrArg (· * _) h0) (congrArg (· * _) h1)
  rw [hL, hibp, Fin.sum_univ_two, ← hsum, hR_eq]

private lemma ibp_rect2D_partialP (R : ℝ) (w : TauCeti.W1p0 volume unitSquareOpen 2)
    (j : Fin 2) {G : ℝ → ℝ → ℝ} (hG : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ G q.1 q.2)) :
    rectIntP R (fun r z ↦
        G r z * evalRect2DP R (TauCeti.PDE.w1pPartialDerivL j (w : W1pSqP)) r z) =
      -(rectIntP R (fun r z ↦
        (if j = 0 then deriv (fun ρ ↦ G ρ z) r else deriv (fun ζ ↦ G r ζ) z) *
          evalRect2DP R (TauCeti.W1p.value (w : W1pSqP)) r z)) := by
  have hibp := integral_mul_w1pPartialDerivL_eq_neg_integral_fderiv_mul
    bornology_isBounded_unitSquareOpen (contDiff_shift2DP hG R) j w
  have hL : rectIntP R (fun r z ↦
      G r z * evalRect2DP R (TauCeti.PDE.w1pPartialDerivL j (w : W1pSqP)) r z) =
      ∫ x in (unitSquareOpen : Set Euclid2P),
        G (R - 1 + x 0) (x 1) *
          (TauCeti.PDE.w1pPartialDerivL j (w : W1pSqP) : Euclid2P → ℝ) x := by
    rw [rectIntP_eq_unitSquareOpen R _ (integrableOn_mul_evalRect2DP R hG.continuous _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [evalRect2DP, add_sub_cancel_left, toEuclid2P_eta]
  have hR_int_sq : IntegrableOn (fun x : Euclid2P ↦
      (if j = 0 then deriv (fun ρ ↦ G ρ (x 1)) (R - 1 + x 0)
        else deriv (fun ζ ↦ G (R - 1 + x 0) ζ) (x 1)) *
        evalRect2DP R (TauCeti.W1p.value (w : W1pSqP)) (R - 1 + x 0) (x 1))
      (unitSquareOpen : Set Euclid2P) volume := by
    have hfd_int : IntegrableOn (fun x : Euclid2P ↦
        fderiv ℝ (fun y : Euclid2P ↦ G (R - 1 + y 0) (y 1)) x (EuclideanSpace.single j (1 : ℝ)) *
          TauCeti.W1p.value (w : W1pSqP) x) (unitSquareOpen : Set Euclid2P) volume :=
      (memLp_two_of_continuous_of_isBounded bornology_isBounded_unitSquareOpen
        (((contDiff_shift2DP hG R).continuous_fderiv one_ne_zero).clm_apply
          (continuous_const : Continuous fun _ : Euclid2P ↦
            EuclideanSpace.single j (1 : ℝ)))).integrable_mul
        (Lp.memLp (TauCeti.W1p.value (w : W1pSqP)))
    refine hfd_int.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [evalRect2DP, add_sub_cancel_left, toEuclid2P_eta,
      fderiv_shift2D_singleP hG R x j]
  have hR_eq : rectIntP R (fun r z ↦
      (if j = 0 then deriv (fun ρ ↦ G ρ z) r else deriv (fun ζ ↦ G r ζ) z) *
        evalRect2DP R (TauCeti.W1p.value (w : W1pSqP)) r z) =
      ∫ x in (unitSquareOpen : Set Euclid2P),
        fderiv ℝ (fun y : Euclid2P ↦ G (R - 1 + y 0) (y 1)) x (EuclideanSpace.single j 1) *
          TauCeti.W1p.value (w : W1pSqP) x := by
    rw [rectIntP_eq_unitSquareOpen R _ (integrableOn_rectDomP_of_unitSquareOpen R hR_int_sq)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [evalRect2DP, add_sub_cancel_left, toEuclid2P_eta, fderiv_shift2D_singleP hG R x j]
  rw [hL, hibp, hR_eq]

private lemma sum_sq_sobolevH10Vec2D_le (V : TauCeti.PDE.SobolevH10Vec unitSquareOpen) :
    ‖TauCeti.W1p.value (V 0 : W1pSqP)‖ ^ 2 + ‖TauCeti.W1p.value (V 1 : W1pSqP)‖ ^ 2 +
      ‖TauCeti.PDE.w1pPartialDerivL 0 (V 0 : W1pSqP)‖ ^ 2 +
      ‖TauCeti.PDE.w1pPartialDerivL 1 (V 0 : W1pSqP)‖ ^ 2 +
      ‖TauCeti.PDE.w1pPartialDerivL 0 (V 1 : W1pSqP)‖ ^ 2 +
      ‖TauCeti.PDE.w1pPartialDerivL 1 (V 1 : W1pSqP)‖ ^ 2 ≤ 3 * ‖V‖ ^ 2 := by
  have hcomp (i : Fin 2) :
      ‖TauCeti.W1p.value (V i : W1pSqP)‖ ^ 2 +
        ‖TauCeti.PDE.w1pPartialDerivL 0 (V i : W1pSqP)‖ ^ 2 +
        ‖TauCeti.PDE.w1pPartialDerivL 1 (V i : W1pSqP)‖ ^ 2 = ‖V i‖ ^ 2 := by
    have hsum := TauCeti.PDE.sum_norm_sq_w1pPartialDerivL_eq (V i : W1pSqP)
    rw [Fin.sum_univ_two] at hsum
    have hnorm := TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (V i : W1pSqP)
    have hcoe : ‖(V i : W1pSqP)‖ = ‖V i‖ := rfl
    rw [hcoe] at hnorm
    linarith
  have hpi : ‖V‖ ^ 2 = ‖V 0‖ ^ 2 + ‖V 1‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  linarith [hcomp 0, hcomp 1, sq_nonneg ‖V‖]

private def compSqL (i : Fin 2) :
    TauCeti.PDE.SobolevH10Vec unitSquareOpen →L[ℝ] W1pSqP :=
  (TauCeti.w1p0Submodule volume unitSquareOpen 2).toSubmodule.subtypeL.comp
    (PiLp.proj (p := 2) (fun _ : Fin 2 ↦ TauCeti.W1p0 volume unitSquareOpen 2) i)

private def valSqL (i : Fin 2) :
    TauCeti.PDE.SobolevH10Vec unitSquareOpen →L[ℝ] Lp ℝ 2 μSqP :=
  TauCeti.W1p.valueL.comp (compSqL i)

private lemma valSqL_apply (i : Fin 2) (V : TauCeti.PDE.SobolevH10Vec unitSquareOpen) :
    valSqL i V = TauCeti.W1p.value (V i : W1pSqP) :=
  TauCeti.W1p.valueL_apply (V i : W1pSqP)

private def derSqL (i j : Fin 2) :
    TauCeti.PDE.SobolevH10Vec unitSquareOpen →L[ℝ] Lp ℝ 2 μSqP :=
  (TauCeti.PDE.w1pPartialDerivL j).comp (compSqL i)

private lemma derSqL_apply (i j : Fin 2) (V : TauCeti.PDE.SobolevH10Vec unitSquareOpen) :
    derSqL i j V = TauCeti.PDE.w1pPartialDerivL j (V i : W1pSqP) := rfl

private lemma measurable_shiftBox3DP (R : ℝ) :
    Measurable (fun q : (ℝ × ℝ) × ℝ ↦ (q.1.2, toEuclid2P (q.1.1 - (R - 1), q.2))) :=
  (measurable_snd.comp measurable_fst).prodMk (measurableEmbedding_toEuclid2P.measurable.comp
    (((measurable_fst.comp measurable_fst).sub measurable_const).prodMk measurable_snd))

private lemma box_ibp_partialP (R : ℝ) (V : ℝ → TauCeti.PDE.SobolevH10Vec unitSquareOpen)
    (i j : Fin 2) (sd sv : SliceRep2DP R)
    (hwd : ∀ θ, sd.w θ = derSqL i j (V θ)) (hwv : ∀ θ, sv.w θ = valSqL i (V θ))
    {G : ℝ → ℝ → ℝ → ℝ} (hG : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ G q.1.1 q.1.2 q.2)) :
    boxIntP R (fun r θ z ↦ G r θ z * sd.fn r θ z) =
      -boxIntP R (fun r θ z ↦
        (if j = 0 then deriv (fun ρ ↦ G ρ θ z) r else deriv (fun ζ ↦ G r θ ζ) z) *
          sv.fn r θ z) := by
  let dG : ℝ → ℝ → ℝ → ℝ := fun r θ z ↦
    if j = 0 then deriv (fun ρ ↦ G ρ θ z) r else deriv (fun ζ ↦ G r θ ζ) z
  have hdG_cd : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ dG q.1.1 q.1.2 q.2) := by
    fin_cases j
    · simpa [dG, cylPartialR_def] using contDiff_cylPartialR hG
    · simpa [dG, cylPartialZ_def] using contDiff_cylPartialZ hG
  have hslice (θ : ℝ) : rectIntP R (fun r z ↦ G r θ z * sd.fn r θ z) =
      -rectIntP R (fun r z ↦ dG r θ z * sv.fn r θ z) := by
    have hGθ : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ G q.1 θ q.2) :=
      (hG.of_le (by simp)).comp ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd)
    have hibp := ibp_rect2D_partialP R (V θ i) j (G := fun r z ↦ G r θ z) hGθ
    have hGθ_cont : Continuous (fun q : ℝ × ℝ ↦ G q.1 θ q.2) := hGθ.continuous
    have hdGθ_cont : Continuous (fun q : ℝ × ℝ ↦ dG q.1 θ q.2) :=
      hdG_cd.continuous.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)
    have hL : rectIntP R (fun r z ↦ G r θ z * sd.fn r θ z) = rectIntP R (fun r z ↦
        G r θ z * evalRect2DP R (TauCeti.PDE.w1pPartialDerivL j (V θ i : W1pSqP)) r z) := by
      simpa only [SliceRep2DP.fn_def] using
        rectIntP_mul_rep_eq_evalRect2DP R hGθ_cont
          (by rw [← derSqL_apply, ← hwd θ]; exact sd.hae θ)
    have hR_eq : rectIntP R (fun r z ↦ dG r θ z * sv.fn r θ z) = rectIntP R (fun r z ↦
        dG r θ z * evalRect2DP R (TauCeti.W1p.value (V θ i : W1pSqP)) r z) := by
      simpa only [SliceRep2DP.fn_def] using
        rectIntP_mul_rep_eq_evalRect2DP R hdGθ_cont
          (by rw [← valSqL_apply, ← hwv θ]; exact sv.hae θ)
    rw [hL, hibp, hR_eq]
  rw [boxIntP_swap_r_theta (integrableOn_cont_mul_meas_box3DP R hG.continuous
      (sd.hmeas.comp (measurable_shiftBox3DP R)) sd.hsq),
    boxIntP_swap_r_theta (integrableOn_cont_mul_meas_box3DP R hdG_cd.continuous
      (sv.hmeas.comp (measurable_shiftBox3DP R)) sv.hsq), ← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_congr fun θ _ ↦ hslice θ

private lemma inner_weightedSlice_eq_rectIntP (R : ℝ) {w : ℝ → ℝ}
    (hw : ContinuousOn w (Icc (R - 1) R)) {K : ℝ → ℝ → ℝ → ℝ}
    (hK : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ K q.1.1 q.1.2 q.2))
    (s : SliceRep2DP R) (θ : ℝ) :
    inner ℝ (weightedSliceLp2D R hw hK θ) (s.w θ) =
      rectIntP R (fun r z ↦ w r * K r θ z * s.fn r θ z) := by
  have hmem := memLp_weightedSliceLp2D R hw hK θ
  have h_int_sq : IntegrableOn (fun x : Euclid2P ↦
      w (R - 1 + x 0) * K (R - 1 + x 0) θ (x 1) * s.rep θ (toEuclid2P (x 0, x 1)))
      (unitSquareOpen : Set Euclid2P) volume := by
    refine (hmem.integrable_mul (Lp.memLp (s.w θ))).congr ((s.hae θ).symm.mono fun x hx ↦ ?_)
    simp [toEuclid2P_eta, hx]
  have h_rect : IntegrableOn (fun q : ℝ × ℝ ↦ w q.1 * K q.1 θ q.2 * s.fn q.1 θ q.2)
      (rectDomP R) volume :=
    integrableOn_rectDomP_of_unitSquareOpen R (g := fun r z ↦ w r * K r θ z * s.fn r θ z)
      (by simpa [SliceRep2DP.fn_def, add_sub_cancel_left] using h_int_sq)
  rw [L2.inner_def, rectIntP_eq_unitSquareOpen R _ h_rect]
  refine integral_congr_ae ?_
  filter_upwards [weightedSliceLp2D_ae R hw hK θ, s.hae θ] with x h1 h2
  rw [h1, ← h2]
  simp [SliceRep2DP.fn_def, toEuclid2P_eta, mul_comm]

private lemma box_ibp_thetaP (R : ℝ)
    {γf γf' : ℝ → Lp ℝ 2 μSqP}
    (hγf_per : ∀ θ : ℝ, γf (θ + 2 * Real.pi) = γf θ)
    (hγf_deriv : ∀ θ : ℝ, HasDerivAt γf (γf' θ) θ)
    (i : Fin 2) (sd sv : SliceRep2DP R)
    (hwd : ∀ θ, sd.w θ = valSqL i (bogovskiiOpSqP (γf' θ)))
    (hwv : ∀ θ, sv.w θ = valSqL i (bogovskiiOpSqP (γf θ)))
    {w : ℝ → ℝ} (hw : ContinuousOn w (Icc (R - 1) R))
    {H : ℝ → ℝ → ℝ → ℝ} (hH : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ H q.1.1 q.1.2 q.2))
    (hH_per : ∀ r θ z, H r (θ + 2 * Real.pi) z = H r θ z) :
    boxIntP R (fun r θ z ↦ w r * H r θ z * sd.fn r θ z) =
      -boxIntP R (fun r θ z ↦ w r * deriv (fun φ ↦ H r φ z) θ * sv.fn r θ z) := by
  let η : ℝ → Lp ℝ 2 μSqP := weightedSliceLp2D R hw hH.continuous
  let η' : ℝ → Lp ℝ 2 μSqP := weightedSliceLp2D R hw (contDiff_cylPartialTheta hH).continuous
  have hη_per : η (2 * Real.pi) = η 0 := by
    apply Lp.ext
    filter_upwards [weightedSliceLp2D_ae R hw hH.continuous (2 * Real.pi),
      weightedSliceLp2D_ae R hw hH.continuous 0] with x h1 h2
    rw [h1, h2]; simpa using congrArg (w (R - 1 + x 0) * ·) (hH_per (R - 1 + x 0) 0 (x 1))
  have hw_per2 : sv.w (2 * Real.pi) = sv.w 0 := by
    have h0 : γf (2 * Real.pi) = γf 0 := by simpa [zero_add] using hγf_per 0
    rw [hwv (2 * Real.pi), hwv 0]
    exact congrArg (fun g ↦ valSqL i (bogovskiiOpSqP g)) h0
  have hw_val_deriv : ∀ θ : ℝ, HasDerivAt sv.w (sd.w θ) θ := fun θ ↦ by
    have hraw := (valSqL i).hasFDerivAt.comp_hasDerivAt θ
      (hasDerivAt_bogovskii_unitSquare bogovskiiOpSqP (hγf_deriv θ))
    exact Eq.mp (congrArg₂ (fun f y ↦ HasDerivAt f y θ) (funext hwv).symm (hwd θ).symm) hraw
  let Φ : ℝ → ℝ := fun θ ↦ inner ℝ (η θ) (sv.w θ)
  have hΦ_deriv : ∀ θ : ℝ, HasDerivAt Φ
      (inner ℝ (η' θ) (sv.w θ) + inner ℝ (η θ) (sd.w θ)) θ := fun θ ↦ by
    have hb := (((innerSL ℝ).isBoundedBilinearMap.hasFDerivAt (η θ, sv.w θ)).comp θ
      ((hasDerivAt_weightedSliceLp2D R hw hH θ).prodMk (hw_val_deriv θ))).hasDerivAt
    simpa [Φ, Function.comp_def, innerSL_apply_apply ℝ, add_comm] using hb
  have hcont_d : Continuous (fun θ : ℝ ↦
      inner ℝ (η' θ) (sv.w θ) + inner ℝ (η θ) (sd.w θ)) :=
    (continuous_inner.comp
      ((continuous_weightedSliceLp2D R hw (contDiff_cylPartialTheta hH)).prodMk sv.hw)).add
      (continuous_inner.comp ((continuous_weightedSliceLp2D R hw hH).prodMk sd.hw))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun θ _ ↦ hΦ_deriv θ) (hcont_d.intervalIntegrable 0 (2 * Real.pi))
  have hΦ0 : Φ (2 * Real.pi) - Φ 0 = 0 := by dsimp only [Φ]; rw [hη_per, hw_per2, sub_self]
  rw [hΦ0, intervalIntegral.integral_add
    ((continuous_inner.comp
      ((continuous_weightedSliceLp2D R hw (contDiff_cylPartialTheta hH)).prodMk
        sv.hw)).intervalIntegrable 0 (2 * Real.pi))
    ((continuous_inner.comp ((continuous_weightedSliceLp2D R hw hH).prodMk
      sd.hw)).intervalIntegrable 0 (2 * Real.pi))] at hftc
  have hinner1 : ∀ θ : ℝ, inner ℝ (η θ) (sd.w θ) =
      rectIntP R (fun r z ↦ w r * H r θ z * sd.fn r θ z) :=
    fun θ ↦ inner_weightedSlice_eq_rectIntP R hw hH.continuous sd θ
  have hinner2 : ∀ θ : ℝ, inner ℝ (η' θ) (sv.w θ) =
      rectIntP R (fun r z ↦ w r * deriv (fun φ ↦ H r φ z) θ * sv.fn r θ z) := fun θ ↦ by
    simpa [cylPartialTheta_def] using
      inner_weightedSlice_eq_rectIntP R hw (contDiff_cylPartialTheta hH).continuous sv θ
  simp_rw [hinner1, hinner2] at hftc
  have hbox_meas : MeasurableSet (boxDomP R) := by
    rw [boxDomP_def]
    exact (measurableSet_Icc.prod measurableSet_Icc).prod measurableSet_Icc
  have hbox_comp : IsCompact (boxDomP R) := by
    rw [boxDomP_def]
    exact (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  have : IsFiniteMeasure (volume.restrict (boxDomP R)) :=
    ⟨by simpa using hbox_comp.measure_lt_top⟩
  have hint_w : ∀ {G0 : ℝ → ℝ → ℝ → ℝ},
      Continuous (fun q : (ℝ × ℝ) × ℝ ↦ G0 q.1.1 q.1.2 q.2) →
      ∀ s : SliceRep2DP R,
      IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ w q.1.1 * G0 q.1.1 q.1.2 q.2 * s.fn q.1.1 q.1.2 q.2)
        (boxDomP R) volume := fun {G0} hG0 s ↦ by
    have hw_on : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ w q.1.1) (boxDomP R) :=
      hw.comp (continuous_fst.comp continuous_fst).continuousOn fun q hq ↦ by
        rw [boxDomP_def] at hq; exact hq.1.1
    have hwG_cont : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ w q.1.1 * G0 q.1.1 q.1.2 q.2)
        (boxDomP R) := hw_on.mul hG0.continuousOn
    obtain ⟨M, hM⟩ := hbox_comp.exists_bound_of_continuousOn hwG_cont
    have hs_int : IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ s.fn q.1.1 q.1.2 q.2)
        (boxDomP R) volume :=
      ((memLp_two_iff_integrable_sq
        (s.hmeas.comp (measurable_shiftBox3DP R)).aestronglyMeasurable).2 s.hsq).integrable
        one_le_two
    exact hs_int.bdd_mul (hwG_cont.aestronglyMeasurable hbox_meas)
      ((ae_restrict_iff' hbox_meas).2 (Filter.Eventually.of_forall hM))
  rw [boxIntP_swap_r_theta (hint_w hH.continuous sd),
    boxIntP_swap_r_theta (hint_w (contDiff_cylPartialTheta hH).continuous sv)]
  simp only [rectIntP_def] at hftc
  linarith

private lemma box_ibp_divP (R : ℝ) {f : ℝ → ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ f q.1.1 q.1.2 q.2))
    (V : ℝ → TauCeti.PDE.SobolevH10Vec unitSquareOpen)
    (hdiv : ∀ θ : ℝ, (TauCeti.PDE.sobolevDivH10L (V θ) : Euclid2P → ℝ) =ᵐ[μSqP]
      fun x : Euclid2P ↦ f (R - 1 + x 0) θ (x 1))
    (svr svz : SliceRep2DP R)
    (hwr : ∀ θ, svr.w θ = valSqL 0 (V θ)) (hwz : ∀ θ, svz.w θ = valSqL 1 (V θ))
    {G : ℝ → ℝ → ℝ → ℝ} (hG : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ G q.1.1 q.1.2 q.2)) :
    boxIntP R (fun r θ z ↦ G r θ z * f r θ z) =
      -boxIntP R (fun r θ z ↦
        deriv (fun ρ ↦ G ρ θ z) r * svr.fn r θ z +
        deriv (fun ζ ↦ G r θ ζ) z * svz.fn r θ z) := by
  have hslice (θ : ℝ) : rectIntP R (fun r z ↦ G r θ z * f r θ z) = -rectIntP R (fun r z ↦
      deriv (fun ρ ↦ G ρ θ z) r * svr.fn r θ z + deriv (fun ζ ↦ G r θ ζ) z * svz.fn r θ z) := by
    have hGθ : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ G q.1 θ q.2) :=
      (hG.of_le (by simp)).comp ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd)
    have hdr_eq : (fun q : ℝ × ℝ ↦ deriv (fun ρ ↦ G ρ θ q.2) q.1) =
        fun q : ℝ × ℝ ↦ cylPartialR G q.1 θ q.2 :=
      funext fun q ↦ (cylPartialR_def G q.1 θ q.2).symm
    have hdr_cont : Continuous (fun q : ℝ × ℝ ↦ deriv (fun ρ ↦ G ρ θ q.2) q.1) := by
      rw [hdr_eq]
      exact (contDiff_cylPartialR hG).continuous.comp
        ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)
    have hdz_eq : (fun q : ℝ × ℝ ↦ deriv (fun ζ ↦ G q.1 θ ζ) q.2) =
        fun q : ℝ × ℝ ↦ cylPartialZ G q.1 θ q.2 :=
      funext fun q ↦ (cylPartialZ_def G q.1 θ q.2).symm
    have hdz_cont : Continuous (fun q : ℝ × ℝ ↦ deriv (fun ζ ↦ G q.1 θ ζ) q.2) := by
      rw [hdz_eq]
      exact (contDiff_cylPartialZ hG).continuous.comp
        ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)
    have hr_hae : svr.rep θ =ᵐ[μSqP] (TauCeti.W1p.value (V θ 0 : W1pSqP) : Euclid2P → ℝ) :=
      ((hwr θ).trans (valSqL_apply 0 (V θ))) ▸ svr.hae θ
    have hz_hae : svz.rep θ =ᵐ[μSqP] (TauCeti.W1p.value (V θ 1 : W1pSqP) : Euclid2P → ℝ) :=
      ((hwz θ).trans (valSqL_apply 1 (V θ))) ▸ svz.hae θ
    have hr_eq := rectIntP_mul_rep_eq_evalRect2DP R (c := fun r z ↦ deriv (fun ρ ↦ G ρ θ z) r)
      hdr_cont hr_hae
    have hz_eq := rectIntP_mul_rep_eq_evalRect2DP R (c := fun r z ↦ deriv (fun ζ ↦ G r θ ζ) z)
      hdz_cont hz_hae
    have hr_int1 : IntegrableOn
        (fun q : ℝ × ℝ ↦ deriv (fun ρ ↦ G ρ θ q.2) q.1 * svr.fn q.1 θ q.2)
        (rectDomP R) volume := by
      refine integrableOn_rectDomP_of_unitSquareOpen R
        (g := fun r z ↦ deriv (fun ρ ↦ G ρ θ z) r * svr.fn r θ z) ?_
      have hc' : Continuous (fun x : Euclid2P ↦ deriv (fun ρ ↦ G ρ θ (x 1)) (R - 1 + x 0)) :=
        hdr_cont.comp ((continuous_const.add
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).prodMk
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
      have hint := (memLp_two_of_continuous_of_isBounded bornology_isBounded_unitSquareOpen
        hc').integrable_mul (Lp.memLp (svr.w θ))
      refine hint.congr ((svr.hae θ).symm.mono fun x hx ↦ ?_)
      simp [SliceRep2DP.fn_def, toEuclid2P_eta, hx]
    have hz_int1 : IntegrableOn
        (fun q : ℝ × ℝ ↦ deriv (fun ζ ↦ G q.1 θ ζ) q.2 * svz.fn q.1 θ q.2)
        (rectDomP R) volume := by
      refine integrableOn_rectDomP_of_unitSquareOpen R
        (g := fun r z ↦ deriv (fun ζ ↦ G r θ ζ) z * svz.fn r θ z) ?_
      have hc' : Continuous (fun x : Euclid2P ↦ deriv (fun ζ ↦ G (R - 1 + x 0) θ ζ) (x 1)) :=
        hdz_cont.comp ((continuous_const.add
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).prodMk
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
      have hint := (memLp_two_of_continuous_of_isBounded bornology_isBounded_unitSquareOpen
        hc').integrable_mul (Lp.memLp (svz.w θ))
      refine hint.congr ((svz.hae θ).symm.mono fun x hx ↦ ?_)
      simp [SliceRep2DP.fn_def, toEuclid2P_eta, hx]
    have hr_int2 := integrableOn_mul_evalRect2DP R (c := fun r z ↦ deriv (fun ρ ↦ G ρ θ z) r)
      hdr_cont (TauCeti.W1p.value (V θ 0 : W1pSqP))
    have hz_int2 := integrableOn_mul_evalRect2DP R (c := fun r z ↦ deriv (fun ζ ↦ G r θ ζ) z)
      hdz_cont (TauCeti.W1p.value (V θ 1 : W1pSqP))
    rw [ibp_rect2D_divP R (V θ) (hdiv θ) hGθ, rectIntP_add R hr_int2 hz_int2,
      rectIntP_add R hr_int1 hz_int1]
    simp only [SliceRep2DP.fn_def] at hr_eq hz_eq ⊢
    rw [hr_eq, hz_eq]
  have hint_R : IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦
      deriv (fun ρ ↦ G ρ q.1.2 q.2) q.1.1 * svr.fn q.1.1 q.1.2 q.2 +
      deriv (fun ζ ↦ G q.1.1 q.1.2 ζ) q.2 * svz.fn q.1.1 q.1.2 q.2) (boxDomP R) volume :=
    (integrableOn_cont_mul_meas_box3DP R (contDiff_cylPartialR hG).continuous
      (svr.hmeas.comp (measurable_shiftBox3DP R)) svr.hsq).add
    (integrableOn_cont_mul_meas_box3DP R (contDiff_cylPartialZ hG).continuous
      (svz.hmeas.comp (measurable_shiftBox3DP R)) svz.hsq)
  rw [boxIntP_swap_r_theta (integrableOn_box3DP_of_continuous (hG.continuous.mul hf.continuous)),
    boxIntP_swap_r_theta hint_R, ← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_congr fun θ _ ↦ hslice θ

private lemma box_l2_main_leP (R : ℝ) {f : ℝ → ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ f q.1.1 q.1.2 q.2))
    (γf : ℝ → Lp ℝ 2 μSqP)
    (hγf_ae : ∀ θ : ℝ, (γf θ : Euclid2P → ℝ) =ᵐ[μSqP]
      fun x : Euclid2P ↦ f (R - 1 + x 0) θ (x 1))
    (svr svz sdr_vr sdz_vr sdr_vz sdz_vz : SliceRep2DP R)
    (h1 : ∀ θ, svr.w θ = valSqL 0 (bogovskiiOpSqP (γf θ)))
    (h2 : ∀ θ, svz.w θ = valSqL 1 (bogovskiiOpSqP (γf θ)))
    (h3 : ∀ θ, sdr_vr.w θ = derSqL 0 0 (bogovskiiOpSqP (γf θ)))
    (h4 : ∀ θ, sdz_vr.w θ = derSqL 0 1 (bogovskiiOpSqP (γf θ)))
    (h5 : ∀ θ, sdr_vz.w θ = derSqL 1 0 (bogovskiiOpSqP (γf θ)))
    (h6 : ∀ θ, sdz_vz.w θ = derSqL 1 1 (bogovskiiOpSqP (γf θ))) :
    boxIntP R (fun r θ z ↦
        svr.fn r θ z ^ 2 + svz.fn r θ z ^ 2 + sdr_vr.fn r θ z ^ 2 + sdz_vr.fn r θ z ^ 2 +
          sdr_vz.fn r θ z ^ 2 + sdz_vz.fn r θ z ^ 2) ≤
      bogovskiiConstP * boxIntP R (fun r θ z ↦ f r θ z ^ 2) := by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hslice_eq : ∀ θ : ℝ,
      rectIntP R (fun r z ↦ svr.fn r θ z ^ 2 + svz.fn r θ z ^ 2 + sdr_vr.fn r θ z ^ 2 +
        sdz_vr.fn r θ z ^ 2 + sdr_vz.fn r θ z ^ 2 + sdz_vz.fn r θ z ^ 2) =
      ‖svr.w θ‖ ^ 2 + ‖svz.w θ‖ ^ 2 + ‖sdr_vr.w θ‖ ^ 2 + ‖sdz_vr.w θ‖ ^ 2 +
        ‖sdr_vz.w θ‖ ^ 2 + ‖sdz_vz.w θ‖ ^ 2 := fun θ ↦ by
    have i1 := integrableOn_sq_evalRep2D R (svr.w θ) (svr.rep θ) (svr.hae θ)
    have i2 := integrableOn_sq_evalRep2D R (svz.w θ) (svz.rep θ) (svz.hae θ)
    have i3 := integrableOn_sq_evalRep2D R (sdr_vr.w θ) (sdr_vr.rep θ) (sdr_vr.hae θ)
    have i4 := integrableOn_sq_evalRep2D R (sdz_vr.w θ) (sdz_vr.rep θ) (sdz_vr.hae θ)
    have i5 := integrableOn_sq_evalRep2D R (sdr_vz.w θ) (sdr_vz.rep θ) (sdr_vz.hae θ)
    have i6 := integrableOn_sq_evalRep2D R (sdz_vz.w θ) (sdz_vz.rep θ) (sdz_vz.hae θ)
    simp only [SliceRep2DP.fn_def]
    rw [rectIntP_add R ((((i1.add i2).add i3).add i4).add i5) i6,
      rectIntP_add R (((i1.add i2).add i3).add i4) i5,
      rectIntP_add R ((i1.add i2).add i3) i4,
      rectIntP_add R (i1.add i2) i3,
      rectIntP_add R i1 i2,
      integral_sq_evalRep2D R _ _ (svr.hae θ), integral_sq_evalRep2D R _ _ (svz.hae θ),
      integral_sq_evalRep2D R _ _ (sdr_vr.hae θ), integral_sq_evalRep2D R _ _ (sdz_vr.hae θ),
      integral_sq_evalRep2D R _ _ (sdr_vz.hae θ), integral_sq_evalRep2D R _ _ (sdz_vz.hae θ)]
  have hslice_le : ∀ θ : ℝ,
      rectIntP R (fun r z ↦ svr.fn r θ z ^ 2 + svz.fn r θ z ^ 2 + sdr_vr.fn r θ z ^ 2 +
        sdz_vr.fn r θ z ^ 2 + sdr_vz.fn r θ z ^ 2 + sdz_vz.fn r θ z ^ 2) ≤
      bogovskiiConstP * rectIntP R (fun r z ↦ f r θ z ^ 2) := fun θ ↦ by
    have hV_le : ‖bogovskiiOpSqP (γf θ)‖ ^ 2 ≤ ‖bogovskiiOpSqP‖ ^ 2 * ‖γf θ‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (bogovskiiOpSqP.le_opNorm _) 2).trans_eq (mul_pow _ _ _)
    have hf_sq_int : IntegrableOn (fun x : Euclid2P ↦ f (R - 1 + x 0) θ (x 1) ^ 2)
        (unitSquareOpen : Set Euclid2P) volume := by
      have := isFiniteMeasure_μSqP
      have hf_cd : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ f q.1 θ q.2) :=
        hf.comp ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd)
      exact (memLp_two_of_continuous_of_isBounded bornology_isBounded_unitSquareOpen
        ((contDiff_shift2DP (f := fun r z ↦ f r θ z) hf_cd R).continuous.pow 2)).integrable
        one_le_two
    have hγ_int : (∫ x : Euclid2P, (γf θ : Euclid2P → ℝ) x ^ 2 ∂μSqP) =
        ∫ x in (unitSquareOpen : Set Euclid2P), f (R - 1 + x 0) θ (x 1) ^ 2 :=
      integral_congr_ae ((hγf_ae θ).mono fun _ hx ↦ congrArg (· ^ 2) hx)
    have hγ_norm : ‖γf θ‖ ^ 2 = rectIntP R (fun r z ↦ f r θ z ^ 2) := by
      rw [norm_sq_lp2_sqP, hγ_int, integral_unitSquareOpen_eqP hf_sq_int]
      simp only [toEuclid2P_def, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact integral_shift_rect2DP R (g := fun r z ↦ f r θ z ^ 2)
    have hnn : 0 ≤ rectIntP R (fun r z ↦ f r θ z ^ 2) := by rw [← hγ_norm]; exact sq_nonneg _
    have hc : 3 * ‖bogovskiiOpSqP‖ ^ 2 ≤ bogovskiiConstP := by
      change 3 * ‖bogovskiiOpSqP‖ ^ 2 ≤ 3 * (‖bogovskiiOpSqP‖ ^ 2 + 1); linarith
    have e1 : svr.w θ = TauCeti.W1p.value (bogovskiiOpSqP (γf θ) 0 : W1pSqP) :=
      (h1 θ).trans (valSqL_apply 0 _)
    have e2 : svz.w θ = TauCeti.W1p.value (bogovskiiOpSqP (γf θ) 1 : W1pSqP) :=
      (h2 θ).trans (valSqL_apply 1 _)
    have e3 : sdr_vr.w θ = TauCeti.PDE.w1pPartialDerivL 0 (bogovskiiOpSqP (γf θ) 0 : W1pSqP) :=
      (h3 θ).trans (derSqL_apply 0 0 _)
    have e4 : sdz_vr.w θ = TauCeti.PDE.w1pPartialDerivL 1 (bogovskiiOpSqP (γf θ) 0 : W1pSqP) :=
      (h4 θ).trans (derSqL_apply 0 1 _)
    have e5 : sdr_vz.w θ = TauCeti.PDE.w1pPartialDerivL 0 (bogovskiiOpSqP (γf θ) 1 : W1pSqP) :=
      (h5 θ).trans (derSqL_apply 1 0 _)
    have e6 : sdz_vz.w θ = TauCeti.PDE.w1pPartialDerivL 1 (bogovskiiOpSqP (γf θ) 1 : W1pSqP) :=
      (h6 θ).trans (derSqL_apply 1 1 _)
    have hsum_le : ‖svr.w θ‖ ^ 2 + ‖svz.w θ‖ ^ 2 + ‖sdr_vr.w θ‖ ^ 2 + ‖sdz_vr.w θ‖ ^ 2 +
        ‖sdr_vz.w θ‖ ^ 2 + ‖sdz_vz.w θ‖ ^ 2 ≤ 3 * ‖bogovskiiOpSqP (γf θ)‖ ^ 2 := by
      have h := sum_sq_sobolevH10Vec2D_le (bogovskiiOpSqP (γf θ))
      linarith [congrArg (‖·‖ ^ 2) e1, congrArg (‖·‖ ^ 2) e2, congrArg (‖·‖ ^ 2) e3,
        congrArg (‖·‖ ^ 2) e4, congrArg (‖·‖ ^ 2) e5, congrArg (‖·‖ ^ 2) e6, h]
    calc _ = ‖svr.w θ‖ ^ 2 + ‖svz.w θ‖ ^ 2 + ‖sdr_vr.w θ‖ ^ 2 + ‖sdz_vr.w θ‖ ^ 2 +
            ‖sdr_vz.w θ‖ ^ 2 + ‖sdz_vz.w θ‖ ^ 2 := hslice_eq θ
      _ ≤ 3 * ‖bogovskiiOpSqP (γf θ)‖ ^ 2 := hsum_le
      _ ≤ 3 * (‖bogovskiiOpSqP‖ ^ 2 * ‖γf θ‖ ^ 2) := by linarith
      _ = (3 * ‖bogovskiiOpSqP‖ ^ 2) * rectIntP R (fun r z ↦ f r θ z ^ 2) := by
          rw [hγ_norm]; ring
      _ ≤ bogovskiiConstP * rectIntP R (fun r z ↦ f r θ z ^ 2) :=
          mul_le_mul_of_nonneg_right hc hnn
  have hcont_L : Continuous (fun θ : ℝ ↦
      rectIntP R (fun r z ↦ svr.fn r θ z ^ 2 + svz.fn r θ z ^ 2 + sdr_vr.fn r θ z ^ 2 +
        sdz_vr.fn r θ z ^ 2 + sdr_vz.fn r θ z ^ 2 + sdz_vz.fn r θ z ^ 2)) := by
    simp_rw [hslice_eq]
    exact ((((((continuous_norm.comp svr.hw).pow 2).add
      ((continuous_norm.comp svz.hw).pow 2)).add
      ((continuous_norm.comp sdr_vr.hw).pow 2)).add
      ((continuous_norm.comp sdz_vr.hw).pow 2)).add
      ((continuous_norm.comp sdr_vz.hw).pow 2)).add
      ((continuous_norm.comp sdz_vz.hw).pow 2)
  have hcont_R : Continuous (fun θ : ℝ ↦
      bogovskiiConstP * rectIntP R (fun r z ↦ f r θ z ^ 2)) :=
    continuous_const.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun θ r ↦ ∫ z in (0 : ℝ)..1, f r θ z ^ 2)
        (continuous_int01P ((hf.continuous.comp
          ((continuous_snd.comp continuous_fst).prodMk
            (continuous_fst.comp continuous_fst) |>.prodMk continuous_snd)).pow 2))
        (R - 1) R)
  have hint_th := intervalIntegral.integral_mono_on (μ := volume) h2pi_pos.le
    (hcont_L.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
    (hcont_R.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
    fun θ _ ↦ hslice_le θ
  rw [intervalIntegral.integral_const_mul] at hint_th
  rw [boxIntP_swap_r_theta
      ((((svr.hsq.add svz.hsq).add sdr_vr.hsq).add sdz_vr.hsq).add sdr_vz.hsq |>.add sdz_vz.hsq),
    boxIntP_swap_r_theta (integrableOn_box3DP_of_continuous (hf.continuous.pow 2))]
  exact hint_th

private lemma box_l2_theta_leP (R : ℝ) {f : ℝ → ℝ → ℝ → ℝ}
    (hf' : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ deriv (fun φ ↦ f q.1.1 φ q.2) q.1.2))
    (γf' : ℝ → Lp ℝ 2 μSqP)
    (hγf'_ae : ∀ θ : ℝ, (γf' θ : Euclid2P → ℝ) =ᵐ[μSqP]
      fun x : Euclid2P ↦ deriv (fun φ ↦ f (R - 1 + x 0) φ (x 1)) θ)
    (sdθ_vr sdθ_vz : SliceRep2DP R)
    (h1 : ∀ θ, sdθ_vr.w θ = valSqL 0 (bogovskiiOpSqP (γf' θ)))
    (h2 : ∀ θ, sdθ_vz.w θ = valSqL 1 (bogovskiiOpSqP (γf' θ))) :
    boxIntP R (fun r θ z ↦ sdθ_vr.fn r θ z ^ 2 + sdθ_vz.fn r θ z ^ 2) ≤
      bogovskiiConstP * boxIntP R (fun r θ z ↦ deriv (fun φ ↦ f r φ z) θ ^ 2) := by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hslice_eq : ∀ θ : ℝ, rectIntP R (fun r z ↦ sdθ_vr.fn r θ z ^ 2 + sdθ_vz.fn r θ z ^ 2) =
      ‖sdθ_vr.w θ‖ ^ 2 + ‖sdθ_vz.w θ‖ ^ 2 := fun θ ↦ by
    have i1 := integrableOn_sq_evalRep2D R (sdθ_vr.w θ) (sdθ_vr.rep θ) (sdθ_vr.hae θ)
    have i2 := integrableOn_sq_evalRep2D R (sdθ_vz.w θ) (sdθ_vz.rep θ) (sdθ_vz.hae θ)
    simp only [SliceRep2DP.fn_def]
    rw [rectIntP_add R i1 i2,
      integral_sq_evalRep2D R _ _ (sdθ_vr.hae θ), integral_sq_evalRep2D R _ _ (sdθ_vz.hae θ)]
  have hslice_le : ∀ θ : ℝ, rectIntP R (fun r z ↦ sdθ_vr.fn r θ z ^ 2 + sdθ_vz.fn r θ z ^ 2) ≤
      bogovskiiConstP * rectIntP R (fun r z ↦ deriv (fun φ ↦ f r φ z) θ ^ 2) := fun θ ↦ by
    have e1 : sdθ_vr.w θ = TauCeti.W1p.value (bogovskiiOpSqP (γf' θ) 0 : W1pSqP) :=
      (h1 θ).trans (valSqL_apply 0 _)
    have e2 : sdθ_vz.w θ = TauCeti.W1p.value (bogovskiiOpSqP (γf' θ) 1 : W1pSqP) :=
      (h2 θ).trans (valSqL_apply 1 _)
    have hsum_le : ‖sdθ_vr.w θ‖ ^ 2 + ‖sdθ_vz.w θ‖ ^ 2 ≤ 3 * ‖bogovskiiOpSqP (γf' θ)‖ ^ 2 := by
      have h := sum_sq_sobolevH10Vec2D_le (bogovskiiOpSqP (γf' θ))
      linarith [congrArg (‖·‖ ^ 2) e1, congrArg (‖·‖ ^ 2) e2, h,
        sq_nonneg ‖TauCeti.PDE.w1pPartialDerivL 0 (bogovskiiOpSqP (γf' θ) 0 : W1pSqP)‖,
        sq_nonneg ‖TauCeti.PDE.w1pPartialDerivL 1 (bogovskiiOpSqP (γf' θ) 0 : W1pSqP)‖,
        sq_nonneg ‖TauCeti.PDE.w1pPartialDerivL 0 (bogovskiiOpSqP (γf' θ) 1 : W1pSqP)‖,
        sq_nonneg ‖TauCeti.PDE.w1pPartialDerivL 1 (bogovskiiOpSqP (γf' θ) 1 : W1pSqP)‖]
    have hV'_le : ‖bogovskiiOpSqP (γf' θ)‖ ^ 2 ≤ ‖bogovskiiOpSqP‖ ^ 2 * ‖γf' θ‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (bogovskiiOpSqP.le_opNorm _) 2).trans_eq (mul_pow _ _ _)
    have hf'_sq_int : IntegrableOn
        (fun x : Euclid2P ↦ deriv (fun φ ↦ f (R - 1 + x 0) φ (x 1)) θ ^ 2)
        (unitSquareOpen : Set Euclid2P) volume := by
      have := isFiniteMeasure_μSqP
      have hf'_cd : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ deriv (fun φ ↦ f q.1 φ q.2) θ) :=
        hf'.comp ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd)
      exact (memLp_two_of_continuous_of_isBounded bornology_isBounded_unitSquareOpen
        ((contDiff_shift2DP (f := fun r z ↦ deriv (fun φ ↦ f r φ z) θ)
          hf'_cd R).continuous.pow 2)).integrable one_le_two
    have hγ'_int : (∫ x : Euclid2P, (γf' θ : Euclid2P → ℝ) x ^ 2 ∂μSqP) =
        ∫ x in (unitSquareOpen : Set Euclid2P), deriv (fun φ ↦ f (R - 1 + x 0) φ (x 1)) θ ^ 2 :=
      integral_congr_ae ((hγf'_ae θ).mono fun _ hx ↦ congrArg (· ^ 2) hx)
    have hγ'_norm : ‖γf' θ‖ ^ 2 = rectIntP R (fun r z ↦ deriv (fun φ ↦ f r φ z) θ ^ 2) := by
      rw [norm_sq_lp2_sqP, hγ'_int, integral_unitSquareOpen_eqP hf'_sq_int]
      simp only [toEuclid2P_def, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact integral_shift_rect2DP R (g := fun r z ↦ deriv (fun φ ↦ f r φ z) θ ^ 2)
    have hnn : 0 ≤ rectIntP R (fun r z ↦ deriv (fun φ ↦ f r φ z) θ ^ 2) := by
      rw [← hγ'_norm]; exact sq_nonneg _
    have hc : 3 * ‖bogovskiiOpSqP‖ ^ 2 ≤ bogovskiiConstP := by
      change 3 * ‖bogovskiiOpSqP‖ ^ 2 ≤ 3 * (‖bogovskiiOpSqP‖ ^ 2 + 1); linarith
    calc _ = ‖sdθ_vr.w θ‖ ^ 2 + ‖sdθ_vz.w θ‖ ^ 2 := hslice_eq θ
      _ ≤ 3 * ‖bogovskiiOpSqP (γf' θ)‖ ^ 2 := hsum_le
      _ ≤ 3 * (‖bogovskiiOpSqP‖ ^ 2 * ‖γf' θ‖ ^ 2) := by linarith
      _ = (3 * ‖bogovskiiOpSqP‖ ^ 2) * rectIntP R (fun r z ↦ deriv (fun φ ↦ f r φ z) θ ^ 2) := by
          rw [hγ'_norm]; ring
      _ ≤ bogovskiiConstP * rectIntP R (fun r z ↦ deriv (fun φ ↦ f r φ z) θ ^ 2) :=
          mul_le_mul_of_nonneg_right hc hnn
  have hcont_L : Continuous (fun θ : ℝ ↦
      rectIntP R (fun r z ↦ sdθ_vr.fn r θ z ^ 2 + sdθ_vz.fn r θ z ^ 2)) := by
    simp_rw [hslice_eq]
    exact ((continuous_norm.comp sdθ_vr.hw).pow 2).add ((continuous_norm.comp sdθ_vz.hw).pow 2)
  have hcont_R : Continuous (fun θ : ℝ ↦
      bogovskiiConstP * rectIntP R (fun r z ↦ deriv (fun φ ↦ f r φ z) θ ^ 2)) :=
    continuous_const.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun θ r ↦ ∫ z in (0 : ℝ)..1, deriv (fun φ ↦ f r φ z) θ ^ 2)
        (continuous_int01P ((hf'.continuous.comp
          ((continuous_snd.comp continuous_fst).prodMk
            (continuous_fst.comp continuous_fst) |>.prodMk continuous_snd)).pow 2))
        (R - 1) R)
  have hint_th := intervalIntegral.integral_mono_on (μ := volume) h2pi_pos.le
    (hcont_L.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
    (hcont_R.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
    fun θ _ ↦ hslice_le θ
  rw [intervalIntegral.integral_const_mul] at hint_th
  rw [boxIntP_swap_r_theta (sdθ_vr.hsq.add sdθ_vz.hsq),
    boxIntP_swap_r_theta (integrableOn_box3DP_of_continuous (hf'.continuous.pow 2))]
  exact hint_th

/-- **Parametric 2D Bogovskii family (`\eqref{eq: divV=rur}`, `\eqref{eq: divV'=rur'}`)**:
for smooth `2π`-periodic `z`-mean-zero data `f(r, θ, z)` on `[R - 1, R] × [0, 2π] × [0, 1]`,
constructs jointly measurable `L^2` representatives `(vr, vz)` and their weak derivatives
`(∂_r vr, ∂_z vr, ∂_r vz, ∂_z vz, ∂_θ vr, ∂_θ vz)` satisfying integration by parts in `(r, z)`
and weighted `2π`-periodic integration by parts in `θ`, together with uniform `L^2` bounds
controlled by `bogovskiiConstP`. -/
theorem exists_bogovskii_rect2D_full {R : ℝ} {f : ℝ → ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ f q.1.1 q.1.2 q.2))
    (hper : ∀ r θ z, f r (θ + 2 * Real.pi) z = f r θ z)
    (hmean : ∀ r ∈ Set.Icc (R - 1) R, ∀ θ, ∫ z in (0 : ℝ)..1, f r θ z = 0) :
    ∃ (vr vz dr_vr dz_vr dr_vz dz_vz dθ_vr dθ_vz : ℝ → ℝ → ℝ → ℝ),
      Measurable (fun q : (ℝ × ℝ) × ℝ ↦ vr q.1.1 q.1.2 q.2) ∧
      Measurable (fun q : (ℝ × ℝ) × ℝ ↦ vz q.1.1 q.1.2 q.2) ∧
      Measurable (fun q : (ℝ × ℝ) × ℝ ↦ dr_vr q.1.1 q.1.2 q.2) ∧
      Measurable (fun q : (ℝ × ℝ) × ℝ ↦ dz_vr q.1.1 q.1.2 q.2) ∧
      Measurable (fun q : (ℝ × ℝ) × ℝ ↦ dr_vz q.1.1 q.1.2 q.2) ∧
      Measurable (fun q : (ℝ × ℝ) × ℝ ↦ dz_vz q.1.1 q.1.2 q.2) ∧
      Measurable (fun q : (ℝ × ℝ) × ℝ ↦ dθ_vr q.1.1 q.1.2 q.2) ∧
      Measurable (fun q : (ℝ × ℝ) × ℝ ↦ dθ_vz q.1.1 q.1.2 q.2) ∧
      IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ vr q.1.1 q.1.2 q.2 ^ 2) (boxDomP R) volume ∧
      IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ vz q.1.1 q.1.2 q.2 ^ 2) (boxDomP R) volume ∧
      IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ dr_vr q.1.1 q.1.2 q.2 ^ 2) (boxDomP R) volume ∧
      IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ dz_vr q.1.1 q.1.2 q.2 ^ 2) (boxDomP R) volume ∧
      IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ dr_vz q.1.1 q.1.2 q.2 ^ 2) (boxDomP R) volume ∧
      IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ dz_vz q.1.1 q.1.2 q.2 ^ 2) (boxDomP R) volume ∧
      IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ dθ_vr q.1.1 q.1.2 q.2 ^ 2) (boxDomP R) volume ∧
      IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ dθ_vz q.1.1 q.1.2 q.2 ^ 2) (boxDomP R) volume ∧
      (∀ {G : ℝ → ℝ → ℝ → ℝ}, ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ G q.1.1 q.1.2 q.2) →
        boxIntP R (fun r θ z ↦ G r θ z * f r θ z) =
          -boxIntP R (fun r θ z ↦
            deriv (fun ρ ↦ G ρ θ z) r * vr r θ z + deriv (fun ζ ↦ G r θ ζ) z * vz r θ z)) ∧
      (∀ {G : ℝ → ℝ → ℝ → ℝ}, ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ G q.1.1 q.1.2 q.2) →
        boxIntP R (fun r θ z ↦ G r θ z * dr_vr r θ z) =
          -boxIntP R (fun r θ z ↦ deriv (fun ρ ↦ G ρ θ z) r * vr r θ z)) ∧
      (∀ {G : ℝ → ℝ → ℝ → ℝ}, ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ G q.1.1 q.1.2 q.2) →
        boxIntP R (fun r θ z ↦ G r θ z * dz_vr r θ z) =
          -boxIntP R (fun r θ z ↦ deriv (fun ζ ↦ G r θ ζ) z * vr r θ z)) ∧
      (∀ {G : ℝ → ℝ → ℝ → ℝ}, ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ G q.1.1 q.1.2 q.2) →
        boxIntP R (fun r θ z ↦ G r θ z * dr_vz r θ z) =
          -boxIntP R (fun r θ z ↦ deriv (fun ρ ↦ G ρ θ z) r * vz r θ z)) ∧
      (∀ {G : ℝ → ℝ → ℝ → ℝ}, ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ G q.1.1 q.1.2 q.2) →
        boxIntP R (fun r θ z ↦ G r θ z * dz_vz r θ z) =
          -boxIntP R (fun r θ z ↦ deriv (fun ζ ↦ G r θ ζ) z * vz r θ z)) ∧
      (∀ {w : ℝ → ℝ}, ContinuousOn w (Icc (R - 1) R) →
        ∀ {H : ℝ → ℝ → ℝ → ℝ}, ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ H q.1.1 q.1.2 q.2) →
        (∀ r θ z, H r (θ + 2 * Real.pi) z = H r θ z) →
        boxIntP R (fun r θ z ↦ w r * H r θ z * dθ_vr r θ z) =
          -boxIntP R (fun r θ z ↦ w r * deriv (fun φ ↦ H r φ z) θ * vr r θ z)) ∧
      (∀ {w : ℝ → ℝ}, ContinuousOn w (Icc (R - 1) R) →
        ∀ {H : ℝ → ℝ → ℝ → ℝ}, ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ H q.1.1 q.1.2 q.2) →
        (∀ r θ z, H r (θ + 2 * Real.pi) z = H r θ z) →
        boxIntP R (fun r θ z ↦ w r * H r θ z * dθ_vz r θ z) =
          -boxIntP R (fun r θ z ↦ w r * deriv (fun φ ↦ H r φ z) θ * vz r θ z)) ∧
      (boxIntP R (fun r θ z ↦
          vr r θ z ^ 2 + vz r θ z ^ 2 + dr_vr r θ z ^ 2 + dz_vr r θ z ^ 2 +
            dr_vz r θ z ^ 2 + dz_vz r θ z ^ 2) ≤
        bogovskiiConstP * boxIntP R (fun r θ z ↦ f r θ z ^ 2)) ∧
      (boxIntP R (fun r θ z ↦ dθ_vr r θ z ^ 2 + dθ_vz r θ z ^ 2) ≤
        bogovskiiConstP * boxIntP R (fun r θ z ↦ deriv (fun φ ↦ f r φ z) θ ^ 2)) := by
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have hf' : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ deriv (fun φ ↦ f q.1.1 φ q.2) q.1.2) :=
    contDiff_cylPartialTheta hf
  have hconst1 : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc (R - 1) R) := continuousOn_const
  let γf : ℝ → Lp ℝ 2 μSqP := weightedSliceLp2D R hconst1 hf.continuous
  let γf' : ℝ → Lp ℝ 2 μSqP :=
    weightedSliceLp2D R hconst1 (F := fun r φ z ↦ deriv (fun t ↦ f r t z) φ) hf'.continuous
  have hγf_ae : ∀ θ : ℝ,
      (γf θ : Euclid2P → ℝ) =ᵐ[μSqP] fun x : Euclid2P ↦ f (R - 1 + x 0) θ (x 1) :=
    fun θ ↦ (weightedSliceLp2D_ae R hconst1 hf.continuous θ).mono fun x hx ↦ by simpa using hx
  have hγf'_ae : ∀ θ : ℝ, (γf' θ : Euclid2P → ℝ) =ᵐ[μSqP]
      fun x : Euclid2P ↦ deriv (fun φ ↦ f (R - 1 + x 0) φ (x 1)) θ := fun θ ↦
    (weightedSliceLp2D_ae R hconst1 (F := fun r φ z ↦ deriv (fun t ↦ f r t z) φ)
      hf'.continuous θ).mono fun x hx ↦ by simpa using hx
  have hγf_mean : ∀ θ : ℝ, ∫ x in (unitSquareOpen : Set Euclid2P), (γf θ : Euclid2P → ℝ) x = 0 :=
    fun θ ↦ by
      have hf_int : IntegrableOn (fun x : Euclid2P ↦ f (R - 1 + x 0) θ (x 1))
          (unitSquareOpen : Set Euclid2P) volume := by
        have := isFiniteMeasure_μSqP
        have hf_cd : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ f q.1 θ q.2) :=
          hf.comp ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd)
        exact (memLp_two_of_continuous_of_isBounded bornology_isBounded_unitSquareOpen
          (contDiff_shift2DP (f := fun r z ↦ f r θ z) hf_cd R).continuous).integrable one_le_two
      rw [integral_congr_ae (hγf_ae θ), integral_unitSquareOpen_eqP hf_int]
      have hzero : ∀ s ∈ Icc (0 : ℝ) 1,
          ∫ z in (0 : ℝ)..1, f (R - 1 + (toEuclid2P (s, z)) 0) θ ((toEuclid2P (s, z)) 1) = 0 :=
        fun s hs ↦ by
          simpa [toEuclid2P_def] using
            hmean (R - 1 + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩ θ
      rw [intervalIntegral.integral_congr (fun s hs ↦ hzero s (uIcc_of_le h01 ▸ hs)),
        intervalIntegral.integral_zero]
  have hγf_per : ∀ θ : ℝ, γf (θ + 2 * Real.pi) = γf θ := fun θ ↦ by
    apply Lp.ext
    filter_upwards [hγf_ae (θ + 2 * Real.pi), hγf_ae θ] with x h1 h2; rw [h1, h2, hper]
  have hγf'_per : ∀ θ : ℝ, γf' (θ + 2 * Real.pi) = γf' θ := fun θ ↦ by
    apply Lp.ext; filter_upwards [hγf'_ae (θ + 2 * Real.pi), hγf'_ae θ] with x h1 h2
    have hdiff_φ : Differentiable ℝ (fun φ : ℝ ↦ f (R - 1 + x 0) φ (x 1)) :=
      (hf.comp ((contDiff_const.prodMk contDiff_id).prodMk contDiff_const)).differentiable
        (by simp)
    have hfn : (fun φ : ℝ ↦ f (R - 1 + x 0) (φ + 2 * Real.pi) (x 1)) =
        fun φ : ℝ ↦ f (R - 1 + x 0) φ (x 1) := funext fun φ ↦ hper _ _ _
    rw [h1, h2, ← deriv_add_const_eqP hdiff_φ (2 * Real.pi) θ, hfn]
  have hγf_deriv : ∀ θ : ℝ, HasDerivAt γf (γf' θ) θ := fun θ ↦ by
    have hd := hasDerivAt_weightedSliceLp2D R hconst1 hf θ
    have heq : weightedSliceLp2D R hconst1 (contDiff_cylPartialTheta hf).continuous θ =
        γf' θ := by
      apply Lp.ext
      filter_upwards [weightedSliceLp2D_ae R hconst1
        (contDiff_cylPartialTheta hf).continuous θ, hγf'_ae θ] with x h1 h2
      rw [cylPartialTheta_def, one_mul] at h1
      exact h1.trans h2.symm
    rwa [heq] at hd
  let V : ℝ → TauCeti.PDE.SobolevH10Vec unitSquareOpen := fun θ ↦ bogovskiiOpSqP (γf θ)
  let V' : ℝ → TauCeti.PDE.SobolevH10Vec unitSquareOpen := fun θ ↦ bogovskiiOpSqP (γf' θ)
  have hcont_V : Continuous V := bogovskiiOpSqP.continuous.comp
    (continuous_iff_continuousAt.2 fun θ ↦ (hγf_deriv θ).continuousAt)
  have hcont_V' : Continuous V' := bogovskiiOpSqP.continuous.comp
    (continuous_weightedSliceLp2D R hconst1 hf')
  let svr := mkSliceRep2DP R (fun θ ↦ valSqL 0 (V θ)) ((valSqL 0).continuous.comp hcont_V)
    (fun θ ↦ by simp [V, hγf_per])
  let svz := mkSliceRep2DP R (fun θ ↦ valSqL 1 (V θ)) ((valSqL 1).continuous.comp hcont_V)
    (fun θ ↦ by simp [V, hγf_per])
  let sdr_vr := mkSliceRep2DP R (fun θ ↦ derSqL 0 0 (V θ)) ((derSqL 0 0).continuous.comp hcont_V)
    (fun θ ↦ by simp [V, hγf_per])
  let sdz_vr := mkSliceRep2DP R (fun θ ↦ derSqL 0 1 (V θ)) ((derSqL 0 1).continuous.comp hcont_V)
    (fun θ ↦ by simp [V, hγf_per])
  let sdr_vz := mkSliceRep2DP R (fun θ ↦ derSqL 1 0 (V θ)) ((derSqL 1 0).continuous.comp hcont_V)
    (fun θ ↦ by simp [V, hγf_per])
  let sdz_vz := mkSliceRep2DP R (fun θ ↦ derSqL 1 1 (V θ)) ((derSqL 1 1).continuous.comp hcont_V)
    (fun θ ↦ by simp [V, hγf_per])
  let sdθ_vr := mkSliceRep2DP R (fun θ ↦ valSqL 0 (V' θ)) ((valSqL 0).continuous.comp hcont_V')
    (fun θ ↦ by simp [V', hγf'_per])
  let sdθ_vz := mkSliceRep2DP R (fun θ ↦ valSqL 1 (V' θ)) ((valSqL 1).continuous.comp hcont_V')
    (fun θ ↦ by simp [V', hγf'_per])
  have hshift3 := measurable_shiftBox3DP R
  have hdiv : ∀ θ : ℝ, (TauCeti.PDE.sobolevDivH10L (V θ) : Euclid2P → ℝ) =ᵐ[μSqP]
      fun x : Euclid2P ↦ f (R - 1 + x 0) θ (x 1) := fun θ ↦ by
    dsimp only [V]; rw [bogovskiiOpSqP_div (γf θ) (hγf_mean θ)]; exact hγf_ae θ
  refine ⟨svr.fn, svz.fn, sdr_vr.fn, sdz_vr.fn, sdr_vz.fn, sdz_vz.fn, sdθ_vr.fn, sdθ_vz.fn,
    svr.hmeas.comp hshift3, svz.hmeas.comp hshift3, sdr_vr.hmeas.comp hshift3,
    sdz_vr.hmeas.comp hshift3, sdr_vz.hmeas.comp hshift3, sdz_vz.hmeas.comp hshift3,
    sdθ_vr.hmeas.comp hshift3, sdθ_vz.hmeas.comp hshift3,
    svr.hsq, svz.hsq, sdr_vr.hsq, sdz_vr.hsq, sdr_vz.hsq, sdz_vz.hsq, sdθ_vr.hsq, sdθ_vz.hsq,
    fun {G} hG ↦ box_ibp_divP R hf V hdiv svr svz (fun _ ↦ rfl) (fun _ ↦ rfl) hG,
    fun {G} hG ↦ box_ibp_partialP R V 0 0 sdr_vr svr (fun _ ↦ rfl) (fun _ ↦ rfl) hG,
    fun {G} hG ↦ box_ibp_partialP R V 0 1 sdz_vr svr (fun _ ↦ rfl) (fun _ ↦ rfl) hG,
    fun {G} hG ↦ box_ibp_partialP R V 1 0 sdr_vz svz (fun _ ↦ rfl) (fun _ ↦ rfl) hG,
    fun {G} hG ↦ box_ibp_partialP R V 1 1 sdz_vz svz (fun _ ↦ rfl) (fun _ ↦ rfl) hG,
    fun {w} hw {H} hH hH_per ↦
      box_ibp_thetaP R hγf_per hγf_deriv 0 sdθ_vr svr (fun _ ↦ rfl) (fun _ ↦ rfl) hw hH hH_per,
    fun {w} hw {H} hH hH_per ↦
      box_ibp_thetaP R hγf_per hγf_deriv 1 sdθ_vz svz (fun _ ↦ rfl) (fun _ ↦ rfl) hw hH hH_per,
    box_l2_main_leP R hf γf hγf_ae svr svz sdr_vr sdz_vr sdr_vz sdz_vz
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl),
    box_l2_theta_leP R hf' γf' hγf'_ae sdθ_vr sdθ_vz (fun _ ↦ rfl) (fun _ ↦ rfl)⟩

end ParametricBogovskiiFull

end Papers.arxiv_2212_05809
