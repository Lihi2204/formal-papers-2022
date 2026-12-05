module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amit Acharya, "A dual variational principle for nonlinear dislocation dynamics",
arXiv:2211.00079 (2022-10-27), https://arxiv.org/abs/2211.00079. Original paper copyright
(c) 2022 the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Spacetime Partial Derivatives on $\mathbb{R}^d \times \mathbb{R}$

This module defines spatial coordinate partial derivatives $\partial_{x_i} f(x, t)$ and temporal
partial derivatives $\partial_t f(x, t)$ on `EuclideanSpace ℝ (Fin d) × ℝ` together with
linearity, Leibniz product rules, `ContDiff` regularity reduction on open neighborhoods,
variation derivatives along $f + \varepsilon \delta f$, and Schwarz symmetry of mixed second partial
derivatives.

## Main declarations

* `spacePartial`, `spacePartial_def`, `spacePartial_apply`: spatial coordinate partial derivative
  $\partial_{x_i} f(x, t) = D_x f(x, t)(e_i)$ on `EuclideanSpace ℝ (Fin d) × ℝ`.
* `timePartial`, `timePartial_def`, `timePartial_apply`: temporal partial derivative
  $\partial_t f(x, t) = \frac{d}{dt} f(x, t)$ on `EuclideanSpace ℝ (Fin d) × ℝ`.
* `spacePartial_eq_fderiv`, `timePartial_eq_fderiv`: identification with directional Fréchet
  derivatives at jointly differentiable points.
* `contDiffAt_spacePartial`, `contDiffOn_spacePartial`, `contDiff_spacePartial`,
  `contDiffAt_timePartial`, `contDiffOn_timePartial`, `contDiff_timePartial`,
  `continuousOn_spacePartial`, `continuousOn_timePartial`: `C^n`-to-`C^m` regularity reduction for
  `m + 1 ≤ n`.
* `spacePartial_variation`, `timePartial_variation`, `hasDerivAt_variation_eval`,
  `deriv_variation_eval`, `hasDerivAt_spacePartial_variation`, `deriv_spacePartial_variation`,
  `hasDerivAt_timePartial_variation`, `deriv_timePartial_variation`: first-variation derivatives
  along $f + \varepsilon \delta f$.
* `spacePartial_comm`, `spacePartial_timePartial_comm`: Schwarz symmetry of mixed spatial and
  spacetime second partial derivatives for $C^2$ fields.

## Source correspondence

Supports the spacetime first-variation and Euler--Lagrange derivations in
`Dislocations_dual.tex`:
* `\label{sec:dual_finite_disloc}`
* `\label{sec:dual_lin_disloc}`
* `\label{sec:nonlin_bc}`

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function Set
open scoped ContDiff Topology

namespace Papers.arxiv_2211_00079

/-! ### Spacetime Partial Derivatives on `EuclideanSpace ℝ (Fin d) × ℝ` -/

section SpacetimePartials

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Spatial coordinate partial derivative $\partial_{x_i} f(x, t)$ of
$f : \mathbb{R}^d \times \mathbb{R} \to F$ at $p = (x, t)$, defined by evaluating the Fréchet
derivative of $y \mapsto f(y, p_2)$ at $p_1$ on `EuclideanSpace.single i 1`. -/
def spacePartial (i : Fin d) (f : EuclideanSpace ℝ (Fin d) × ℝ → F)
    (p : EuclideanSpace ℝ (Fin d) × ℝ) : F :=
  fderiv ℝ (fun x ↦ f (x, p.2)) p.1 (EuclideanSpace.single i 1)

theorem spacePartial_def (i : Fin d) (f : EuclideanSpace ℝ (Fin d) × ℝ → F) :
    spacePartial i f = fun p ↦ fderiv ℝ (fun x ↦ f (x, p.2)) p.1 (EuclideanSpace.single i 1) := by
  rfl

@[grind =] theorem spacePartial_apply (i : Fin d) (f : EuclideanSpace ℝ (Fin d) × ℝ → F)
    (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    spacePartial i f p = fderiv ℝ (fun x ↦ f (x, p.2)) p.1 (EuclideanSpace.single i 1) := by rfl

/-- Temporal partial derivative $\partial_t f(x, t)$ of $f : \mathbb{R}^d \times \mathbb{R} \to F$
at $p = (x, t)$, defined as the derivative of $t \mapsto f(p_1, t)$ at $p_2$. -/
def timePartial (f : EuclideanSpace ℝ (Fin d) × ℝ → F) (p : EuclideanSpace ℝ (Fin d) × ℝ) : F :=
  deriv (fun t ↦ f (p.1, t)) p.2

theorem timePartial_def (f : EuclideanSpace ℝ (Fin d) × ℝ → F) :
    timePartial f = fun p ↦ deriv (fun t ↦ f (p.1, t)) p.2 := by rfl

@[grind =] theorem timePartial_apply (f : EuclideanSpace ℝ (Fin d) × ℝ → F)
    (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    timePartial f p = deriv (fun t ↦ f (p.1, t)) p.2 := by rfl

/-- Joint differentiability at $p$ implies spatial slice differentiability at $p_1$. -/
theorem differentiableAt_spaceSlice {f : EuclideanSpace ℝ (Fin d) × ℝ → F}
    {p : EuclideanSpace ℝ (Fin d) × ℝ} (hf : DifferentiableAt ℝ f p) :
    DifferentiableAt ℝ (fun x ↦ f (x, p.2)) p.1 :=
  hf.comp p.1 (differentiableAt_id.prodMk (differentiableAt_const p.2))

/-- Joint differentiability at $p$ implies temporal slice differentiability at $p_2$. -/
theorem differentiableAt_timeSlice {f : EuclideanSpace ℝ (Fin d) × ℝ → F}
    {p : EuclideanSpace ℝ (Fin d) × ℝ} (hf : DifferentiableAt ℝ f p) :
    DifferentiableAt ℝ (fun t ↦ f (p.1, t)) p.2 :=
  hf.comp p.2 ((differentiableAt_const p.1).prodMk differentiableAt_id)

/-- At a differentiable point, `spacePartial i f p` equals `fderiv ℝ f p (single i 1, 0)`. -/
theorem spacePartial_eq_fderiv {f : EuclideanSpace ℝ (Fin d) × ℝ → F}
    {p : EuclideanSpace ℝ (Fin d) × ℝ} (i : Fin d) (hf : DifferentiableAt ℝ f p) :
    spacePartial i f p = fderiv ℝ f p (EuclideanSpace.single i 1, 0) := by
  have hslice : HasFDerivAt (fun x ↦ f (x, p.2))
      ((fderiv ℝ f p).comp ((ContinuousLinearMap.id ℝ _).prod 0)) p.1 :=
    hf.hasFDerivAt.comp p.1 ((hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1))
  rw [spacePartial_apply, hslice.fderiv]; rfl

/-- At a differentiable point, `timePartial f p` equals `fderiv ℝ f p (0, 1)`. -/
theorem timePartial_eq_fderiv {f : EuclideanSpace ℝ (Fin d) × ℝ → F}
    {p : EuclideanSpace ℝ (Fin d) × ℝ} (hf : DifferentiableAt ℝ f p) :
    timePartial f p = fderiv ℝ f p (0, 1) := by
  have hslice : HasDerivAt (fun t ↦ f (p.1, t)) (fderiv ℝ f p (0, 1)) p.2 :=
    hf.hasFDerivAt.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
  rw [timePartial_apply, hslice.deriv]

@[simp, grind =] theorem spacePartial_zero (i : Fin d) (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    spacePartial i (0 : EuclideanSpace ℝ (Fin d) × ℝ → F) p = 0 := by simp [spacePartial_apply]

@[simp] theorem spacePartial_const (i : Fin d) (c : F) (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    spacePartial i (fun _ ↦ c) p = 0 := by simp [spacePartial_apply]

/-- Negation rule for `spacePartial`. -/
theorem spacePartial_neg (i : Fin d) (f : EuclideanSpace ℝ (Fin d) × ℝ → F)
    (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    spacePartial i (fun q ↦ -f q) p = -spacePartial i f p := by
  simp only [spacePartial_apply, fderiv_fun_neg, neg_apply]

/-- Constant scalar multiplication rule for `spacePartial`. -/
theorem spacePartial_const_smul (i : Fin d) (c : ℝ) (f : EuclideanSpace ℝ (Fin d) × ℝ → F)
    (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    spacePartial i (fun q ↦ c • f q) p = c • spacePartial i f p := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [spacePartial_const]
  · by_cases hf : DifferentiableAt ℝ (fun x ↦ f (x, p.2)) p.1
    · change (fderiv ℝ (c • fun x ↦ f (x, p.2)) p.1) (EuclideanSpace.single i 1) = _
      rw [(hf.hasFDerivAt.const_smul c).fderiv, smul_apply, spacePartial_apply]
    · have hcf : ¬ DifferentiableAt ℝ (fun x ↦ c • f (x, p.2)) p.1 := fun h ↦ hf <| by
        have h' := h.const_smul c⁻¹
        rwa [show (c⁻¹ • fun x ↦ c • f (x, p.2)) = fun x ↦ f (x, p.2) from
          funext fun x ↦ by simp [smul_smul, inv_mul_cancel₀ hc] ] at h'
      simp [spacePartial_apply, fderiv_zero_of_not_differentiableAt hf,
        fderiv_zero_of_not_differentiableAt hcf]

/-- Addition rule for `spacePartial`. -/
theorem spacePartial_add {f g : EuclideanSpace ℝ (Fin d) × ℝ → F}
    {p : EuclideanSpace ℝ (Fin d) × ℝ} (i : Fin d)
    (hf : DifferentiableAt ℝ (fun x ↦ f (x, p.2)) p.1)
    (hg : DifferentiableAt ℝ (fun x ↦ g (x, p.2)) p.1) :
    spacePartial i (fun q ↦ f q + g q) p = spacePartial i f p + spacePartial i g p := by
  simp only [spacePartial_apply, fderiv_fun_add hf hg, add_apply]

/-- Subtraction rule for `spacePartial`. -/
theorem spacePartial_sub {f g : EuclideanSpace ℝ (Fin d) × ℝ → F}
    {p : EuclideanSpace ℝ (Fin d) × ℝ} (i : Fin d)
    (hf : DifferentiableAt ℝ (fun x ↦ f (x, p.2)) p.1)
    (hg : DifferentiableAt ℝ (fun x ↦ g (x, p.2)) p.1) :
    spacePartial i (fun q ↦ f q - g q) p = spacePartial i f p - spacePartial i g p := by
  simp only [spacePartial_apply, fderiv_fun_sub hf hg, sub_apply]

/-- Scalar-vector product rule for `spacePartial`. -/
theorem spacePartial_smul {φ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin d) × ℝ → F} {p : EuclideanSpace ℝ (Fin d) × ℝ} (i : Fin d)
    (hφ : DifferentiableAt ℝ (fun x ↦ φ (x, p.2)) p.1)
    (hf : DifferentiableAt ℝ (fun x ↦ f (x, p.2)) p.1) :
    spacePartial i (fun q ↦ φ q • f q) p =
      spacePartial i φ p • f p + φ p • spacePartial i f p := by
  simp only [spacePartial_apply, fderiv_fun_smul hφ hf, add_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply, add_comm]

/-- Finite-sum linearity of `spacePartial`. -/
theorem spacePartial_sum {ι : Type*} (s : Finset ι) {f : ι → EuclideanSpace ℝ (Fin d) × ℝ → F}
    {p : EuclideanSpace ℝ (Fin d) × ℝ} (i : Fin d)
    (hf : ∀ k ∈ s, DifferentiableAt ℝ (fun x ↦ f k (x, p.2)) p.1) :
    spacePartial i (fun q ↦ ∑ k ∈ s, f k q) p = ∑ k ∈ s, spacePartial i (f k) p := by
  simp only [spacePartial_apply, fderiv_fun_sum hf, sum_apply]

/-- Local congruence of `spacePartial` under equality in `𝓝 p`. -/
theorem spacePartial_congr_nhds {f g : EuclideanSpace ℝ (Fin d) × ℝ → F}
    {p : EuclideanSpace ℝ (Fin d) × ℝ} (i : Fin d) (h : f =ᶠ[𝓝 p] g) :
    spacePartial i f p = spacePartial i g p := by
  have hs : (fun x ↦ f (x, p.2)) =ᶠ[𝓝 p.1] fun x ↦ g (x, p.2) :=
    (continuous_id.prodMk continuous_const).continuousAt.eventually h
  simp only [spacePartial_apply, hs.fderiv_eq]

@[simp, grind =] theorem timePartial_zero (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    timePartial (0 : EuclideanSpace ℝ (Fin d) × ℝ → F) p = 0 := by simp [timePartial_apply]

@[simp] theorem timePartial_const (c : F) (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    timePartial (fun _ : EuclideanSpace ℝ (Fin d) × ℝ ↦ c) p = 0 := by simp [timePartial_apply]

/-- Negation rule for `timePartial`. -/
theorem timePartial_neg (f : EuclideanSpace ℝ (Fin d) × ℝ → F)
    (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    timePartial (fun q ↦ -f q) p = -timePartial f p :=
  deriv.neg

/-- Constant scalar multiplication rule for `timePartial`. -/
theorem timePartial_const_smul (c : ℝ) (f : EuclideanSpace ℝ (Fin d) × ℝ → F)
    (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    timePartial (fun q ↦ c • f q) p = c • timePartial f p := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [timePartial_const]
  · by_cases hf : DifferentiableAt ℝ (fun t ↦ f (p.1, t)) p.2
    · change deriv (c • fun t ↦ f (p.1, t)) p.2 = _
      rw [(hf.hasDerivAt.const_smul c).deriv, timePartial_apply]
    · have hcf : ¬ DifferentiableAt ℝ (fun t ↦ c • f (p.1, t)) p.2 := fun h ↦ hf <| by
        have h' := h.const_smul c⁻¹
        rwa [show (c⁻¹ • fun t ↦ c • f (p.1, t)) = fun t ↦ f (p.1, t) from
          funext fun t ↦ by simp [smul_smul, inv_mul_cancel₀ hc] ] at h'
      simp [timePartial_apply, deriv_zero_of_not_differentiableAt hf,
        deriv_zero_of_not_differentiableAt hcf]

/-- Addition rule for `timePartial`. -/
theorem timePartial_add {f g : EuclideanSpace ℝ (Fin d) × ℝ → F}
    {p : EuclideanSpace ℝ (Fin d) × ℝ} (hf : DifferentiableAt ℝ (fun t ↦ f (p.1, t)) p.2)
    (hg : DifferentiableAt ℝ (fun t ↦ g (p.1, t)) p.2) :
    timePartial (fun q ↦ f q + g q) p = timePartial f p + timePartial g p := by
  change deriv ((fun t ↦ f (p.1, t)) + fun t ↦ g (p.1, t)) p.2 = _
  rw [(hf.hasDerivAt.add hg.hasDerivAt).deriv, timePartial_apply, timePartial_apply]

/-- Subtraction rule for `timePartial`. -/
theorem timePartial_sub {f g : EuclideanSpace ℝ (Fin d) × ℝ → F}
    {p : EuclideanSpace ℝ (Fin d) × ℝ} (hf : DifferentiableAt ℝ (fun t ↦ f (p.1, t)) p.2)
    (hg : DifferentiableAt ℝ (fun t ↦ g (p.1, t)) p.2) :
    timePartial (fun q ↦ f q - g q) p = timePartial f p - timePartial g p := by
  change deriv ((fun t ↦ f (p.1, t)) - fun t ↦ g (p.1, t)) p.2 = _
  rw [(hf.hasDerivAt.sub hg.hasDerivAt).deriv, timePartial_apply, timePartial_apply]

/-- Scalar-vector product rule for `timePartial`. -/
theorem timePartial_smul {φ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin d) × ℝ → F} {p : EuclideanSpace ℝ (Fin d) × ℝ}
    (hφ : DifferentiableAt ℝ (fun t ↦ φ (p.1, t)) p.2)
    (hf : DifferentiableAt ℝ (fun t ↦ f (p.1, t)) p.2) :
    timePartial (fun q ↦ φ q • f q) p = timePartial φ p • f p + φ p • timePartial f p := by
  change deriv ((fun t ↦ φ (p.1, t)) • fun t ↦ f (p.1, t)) p.2 = _
  rw [(hφ.hasDerivAt.smul hf.hasDerivAt).deriv, add_comm]; rfl

/-- Finite-sum linearity of `timePartial`. -/
theorem timePartial_sum {ι : Type*} (s : Finset ι) {f : ι → EuclideanSpace ℝ (Fin d) × ℝ → F}
    {p : EuclideanSpace ℝ (Fin d) × ℝ}
    (hf : ∀ k ∈ s, DifferentiableAt ℝ (fun t ↦ f k (p.1, t)) p.2) :
    timePartial (fun q ↦ ∑ k ∈ s, f k q) p = ∑ k ∈ s, timePartial (f k) p := by
  have hd : HasDerivAt (fun t ↦ ∑ k ∈ s, f k (p.1, t)) (∑ k ∈ s, timePartial (f k) p) p.2 := by
    simpa only [timePartial_apply] using HasDerivAt.fun_sum fun k hk ↦ (hf k hk).hasDerivAt
  rw [timePartial_apply, hd.deriv]

/-- Local congruence of `timePartial` under equality in `𝓝 p`. -/
theorem timePartial_congr_nhds {f g : EuclideanSpace ℝ (Fin d) × ℝ → F}
    {p : EuclideanSpace ℝ (Fin d) × ℝ} (h : f =ᶠ[𝓝 p] g) :
    timePartial f p = timePartial g p := by
  have hs : (fun t ↦ f (p.1, t)) =ᶠ[𝓝 p.2] fun t ↦ g (p.1, t) :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually h
  simp only [timePartial_apply, hs.deriv_eq]

/-- `spacePartial` reduces `ContDiffAt` regularity by one order. -/
theorem contDiffAt_spacePartial {n m : WithTop ℕ∞}
    {f : EuclideanSpace ℝ (Fin d) × ℝ → F} {p : EuclideanSpace ℝ (Fin d) × ℝ}
    (hf : ContDiffAt ℝ n f p) (hm : m + 1 ≤ n) (i : Fin d) :
    ContDiffAt ℝ m (spacePartial i f) p := by
  have h1 : (1 : WithTop ℕ∞) ≤ n := le_trans (by simp) hm
  have hev : spacePartial i f =ᶠ[𝓝 p] fun q ↦ fderiv ℝ f q (EuclideanSpace.single i 1, 0) :=
    ((hf.of_le h1).eventually (by simp)).mono fun _ hq ↦
      spacePartial_eq_fderiv i (hq.differentiableAt one_ne_zero)
  let ev := ContinuousLinearMap.apply ℝ F (EuclideanSpace.single i (1 : ℝ), (0 : ℝ))
  exact (ev.contDiff.contDiffAt.comp p (hf.fderiv_right hm)).congr_of_eventuallyEq hev

/-- `spacePartial` reduces `ContDiffOn` regularity by one order on an open set. -/
theorem contDiffOn_spacePartial {n m : WithTop ℕ∞}
    {f : EuclideanSpace ℝ (Fin d) × ℝ → F} {W : Set (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hf : ContDiffOn ℝ n f W) (hW : IsOpen W) (hm : m + 1 ≤ n) (i : Fin d) :
    ContDiffOn ℝ m (spacePartial i f) W :=
  fun _ hp ↦ (contDiffAt_spacePartial (hf.contDiffAt (hW.mem_nhds hp)) hm i).contDiffWithinAt

/-- `spacePartial` reduces global `ContDiff` regularity by one order. -/
theorem contDiff_spacePartial {n m : WithTop ℕ∞}
    {f : EuclideanSpace ℝ (Fin d) × ℝ → F} (hf : ContDiff ℝ n f) (hm : m + 1 ≤ n) (i : Fin d) :
    ContDiff ℝ m (spacePartial i f) :=
  contDiff_iff_contDiffAt.mpr fun _ ↦ contDiffAt_spacePartial hf.contDiffAt hm i

/-- `timePartial` reduces `ContDiffAt` regularity by one order. -/
theorem contDiffAt_timePartial {n m : WithTop ℕ∞}
    {f : EuclideanSpace ℝ (Fin d) × ℝ → F} {p : EuclideanSpace ℝ (Fin d) × ℝ}
    (hf : ContDiffAt ℝ n f p) (hm : m + 1 ≤ n) :
    ContDiffAt ℝ m (timePartial f) p := by
  have h1 : (1 : WithTop ℕ∞) ≤ n := le_trans (by simp) hm
  have hev : timePartial f =ᶠ[𝓝 p] fun q ↦ fderiv ℝ f q (0, 1) :=
    ((hf.of_le h1).eventually (by simp)).mono fun _ hq ↦
      timePartial_eq_fderiv (hq.differentiableAt one_ne_zero)
  let ev := ContinuousLinearMap.apply ℝ F ((0 : EuclideanSpace ℝ (Fin d)), (1 : ℝ))
  exact (ev.contDiff.contDiffAt.comp p (hf.fderiv_right hm)).congr_of_eventuallyEq hev

/-- `timePartial` reduces `ContDiffOn` regularity by one order on an open set. -/
theorem contDiffOn_timePartial {n m : WithTop ℕ∞}
    {f : EuclideanSpace ℝ (Fin d) × ℝ → F} {W : Set (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hf : ContDiffOn ℝ n f W) (hW : IsOpen W) (hm : m + 1 ≤ n) :
    ContDiffOn ℝ m (timePartial f) W :=
  fun _ hp ↦ (contDiffAt_timePartial (hf.contDiffAt (hW.mem_nhds hp)) hm).contDiffWithinAt

/-- `timePartial` reduces global `ContDiff` regularity by one order. -/
theorem contDiff_timePartial {n m : WithTop ℕ∞}
    {f : EuclideanSpace ℝ (Fin d) × ℝ → F} (hf : ContDiff ℝ n f) (hm : m + 1 ≤ n) :
    ContDiff ℝ m (timePartial f) :=
  contDiff_iff_contDiffAt.mpr fun _ ↦ contDiffAt_timePartial hf.contDiffAt hm

/-- For `f` of class `C¹` on open `U ×ˢ J`, `spacePartial i f` is continuous on `U ×ˢ J`. -/
theorem continuousOn_spacePartial {U : Set (EuclideanSpace ℝ (Fin d))} {J : Set ℝ}
    {f : EuclideanSpace ℝ (Fin d) × ℝ → F} (i : Fin d) (hU : IsOpen U) (hJ : IsOpen J)
    (hf : ContDiffOn ℝ 1 f (U ×ˢ J)) : ContinuousOn (spacePartial i f) (U ×ˢ J) :=
  (contDiffOn_spacePartial hf (hU.prod hJ) (m := 0) (by norm_num) i).continuousOn

/-- For `f` of class `C¹` on open `U ×ˢ J`, `timePartial f` is continuous on `U ×ˢ J`. -/
theorem continuousOn_timePartial {U : Set (EuclideanSpace ℝ (Fin d))} {J : Set ℝ}
    {f : EuclideanSpace ℝ (Fin d) × ℝ → F} (hU : IsOpen U) (hJ : IsOpen J)
    (hf : ContDiffOn ℝ 1 f (U ×ˢ J)) : ContinuousOn (timePartial f) (U ×ˢ J) :=
  (contDiffOn_timePartial hf (hU.prod hJ) (m := 0) (by norm_num)).continuousOn

/-- Affine expansion of `spacePartial` along `f + ε • δf`. -/
theorem spacePartial_variation {f δf : EuclideanSpace ℝ (Fin d) × ℝ → F}
    {p : EuclideanSpace ℝ (Fin d) × ℝ} (i : Fin d) (ε : ℝ)
    (hf : DifferentiableAt ℝ (fun x ↦ f (x, p.2)) p.1)
    (hδf : DifferentiableAt ℝ (fun x ↦ δf (x, p.2)) p.1) :
    spacePartial i (fun q ↦ f q + ε • δf q) p = spacePartial i f p + ε • spacePartial i δf p := by
  rw [spacePartial_add i hf (hδf.const_smul ε), spacePartial_const_smul]

/-- Affine expansion of `timePartial` along `f + ε • δf`. -/
theorem timePartial_variation {f δf : EuclideanSpace ℝ (Fin d) × ℝ → F}
    {p : EuclideanSpace ℝ (Fin d) × ℝ} (ε : ℝ)
    (hf : DifferentiableAt ℝ (fun t ↦ f (p.1, t)) p.2)
    (hδf : DifferentiableAt ℝ (fun t ↦ δf (p.1, t)) p.2) :
    timePartial (fun q ↦ f q + ε • δf q) p = timePartial f p + ε • timePartial δf p := by
  rw [timePartial_add hf (hδf.const_smul ε), timePartial_const_smul]

/-- Directional derivative with respect to `ε` of pointwise evaluation `(f + ε • δf) p`. -/
theorem hasDerivAt_variation_eval (f δf : EuclideanSpace ℝ (Fin d) × ℝ → F)
    (p : EuclideanSpace ℝ (Fin d) × ℝ) (ε₀ : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ f p + ε • δf p) (δf p) ε₀ := by
  have hd := (hasDerivAt_const ε₀ (f p)).fun_add ((hasDerivAt_id ε₀).smul_const (δf p))
  dsimp only [id_eq] at hd; simpa only [one_smul, zero_add] using hd

/-- `deriv` with respect to `ε` of pointwise evaluation `(f + ε • δf) p`. -/
theorem deriv_variation_eval (f δf : EuclideanSpace ℝ (Fin d) × ℝ → F)
    (p : EuclideanSpace ℝ (Fin d) × ℝ) (ε₀ : ℝ) :
    deriv (fun ε : ℝ ↦ f p + ε • δf p) ε₀ = δf p :=
  (hasDerivAt_variation_eval f δf p ε₀).deriv

/-- Directional derivative with respect to `ε` of `spacePartial i (f + ε • δf) p`. -/
theorem hasDerivAt_spacePartial_variation {f δf : EuclideanSpace ℝ (Fin d) × ℝ → F}
    {p : EuclideanSpace ℝ (Fin d) × ℝ} (i : Fin d) (ε₀ : ℝ)
    (hf : DifferentiableAt ℝ (fun x ↦ f (x, p.2)) p.1)
    (hδf : DifferentiableAt ℝ (fun x ↦ δf (x, p.2)) p.1) :
    HasDerivAt (fun ε ↦ spacePartial i (fun q ↦ f q + ε • δf q) p) (spacePartial i δf p) ε₀ := by
  rw [funext fun ε ↦ spacePartial_variation i ε hf hδf]
  exact hasDerivAt_variation_eval (spacePartial i f) (spacePartial i δf) p ε₀

/-- `deriv` with respect to `ε` of `spacePartial i (f + ε • δf) p`. -/
theorem deriv_spacePartial_variation {f δf : EuclideanSpace ℝ (Fin d) × ℝ → F}
    {p : EuclideanSpace ℝ (Fin d) × ℝ} (i : Fin d) (ε₀ : ℝ)
    (hf : DifferentiableAt ℝ (fun x ↦ f (x, p.2)) p.1)
    (hδf : DifferentiableAt ℝ (fun x ↦ δf (x, p.2)) p.1) :
    deriv (fun ε ↦ spacePartial i (fun q ↦ f q + ε • δf q) p) ε₀ = spacePartial i δf p :=
  (hasDerivAt_spacePartial_variation i ε₀ hf hδf).deriv

/-- Directional derivative with respect to `ε` of `timePartial (f + ε • δf) p`. -/
theorem hasDerivAt_timePartial_variation {f δf : EuclideanSpace ℝ (Fin d) × ℝ → F}
    {p : EuclideanSpace ℝ (Fin d) × ℝ} (ε₀ : ℝ)
    (hf : DifferentiableAt ℝ (fun t ↦ f (p.1, t)) p.2)
    (hδf : DifferentiableAt ℝ (fun t ↦ δf (p.1, t)) p.2) :
    HasDerivAt (fun ε ↦ timePartial (fun q ↦ f q + ε • δf q) p) (timePartial δf p) ε₀ := by
  rw [funext fun ε ↦ timePartial_variation ε hf hδf]
  exact hasDerivAt_variation_eval (timePartial f) (timePartial δf) p ε₀

/-- `deriv` with respect to `ε` of `timePartial (f + ε • δf) p`. -/
theorem deriv_timePartial_variation {f δf : EuclideanSpace ℝ (Fin d) × ℝ → F}
    {p : EuclideanSpace ℝ (Fin d) × ℝ} (ε₀ : ℝ)
    (hf : DifferentiableAt ℝ (fun t ↦ f (p.1, t)) p.2)
    (hδf : DifferentiableAt ℝ (fun t ↦ δf (p.1, t)) p.2) :
    deriv (fun ε ↦ timePartial (fun q ↦ f q + ε • δf q) p) ε₀ = timePartial δf p :=
  (hasDerivAt_timePartial_variation ε₀ hf hδf).deriv

/-- **Schwarz symmetry of spatial partial derivatives** for `C²` spacetime functions at `p`. -/
theorem spacePartial_comm {f : EuclideanSpace ℝ (Fin d) × ℝ → F}
    {p : EuclideanSpace ℝ (Fin d) × ℝ} (hf : ContDiffAt ℝ 2 f p) (i j : Fin d) :
    spacePartial i (spacePartial j f) p = spacePartial j (spacePartial i f) p := by
  have hf' := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hev : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ 2 f q := hf.eventually (by simp)
  have h2 : ∀ a b : Fin d, spacePartial a (spacePartial b f) p =
      fderiv ℝ (fderiv ℝ f) p (EuclideanSpace.single a 1, 0) (EuclideanSpace.single b 1, 0) := by
    intro a b
    have hb_eq : spacePartial b f =ᶠ[𝓝 p]
        fun q ↦ fderiv ℝ f q (EuclideanSpace.single b 1, 0) :=
      hev.mono fun _ hq ↦ spacePartial_eq_fderiv b (hq.differentiableAt (by norm_num))
    have hb_diff := (contDiffAt_spacePartial hf (m := 1) (by norm_num) b).differentiableAt
      (by norm_num)
    rw [spacePartial_eq_fderiv a hb_diff, hb_eq.fderiv_eq,
      fderiv_clm_apply hf' (differentiableAt_const _)]; simp
  rw [h2 i j, h2 j i, (hf.isSymmSndFDerivAt (by simp)).eq]

/-- **Schwarz symmetry of spatial and temporal partial derivatives** for `C²` functions at `p`. -/
theorem spacePartial_timePartial_comm {f : EuclideanSpace ℝ (Fin d) × ℝ → F}
    {p : EuclideanSpace ℝ (Fin d) × ℝ} (hf : ContDiffAt ℝ 2 f p) (i : Fin d) :
    spacePartial i (timePartial f) p = timePartial (spacePartial i f) p := by
  have hf' := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hev : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ 2 f q := hf.eventually (by simp)
  have ht_eq : timePartial f =ᶠ[𝓝 p] fun q ↦ fderiv ℝ f q (0, 1) :=
    hev.mono fun _ hq ↦ timePartial_eq_fderiv (hq.differentiableAt (by norm_num))
  have hs_eq : spacePartial i f =ᶠ[𝓝 p] fun q ↦ fderiv ℝ f q (EuclideanSpace.single i 1, 0) :=
    hev.mono fun _ hq ↦ spacePartial_eq_fderiv i (hq.differentiableAt (by norm_num))
  have ht_diff := (contDiffAt_timePartial hf (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hs_diff := (contDiffAt_spacePartial hf (m := 1) (by norm_num) i).differentiableAt
    (by norm_num)
  rw [spacePartial_eq_fderiv i ht_diff, ht_eq.fderiv_eq,
    fderiv_clm_apply hf' (differentiableAt_const _), timePartial_eq_fderiv hs_diff,
    hs_eq.fderiv_eq, fderiv_clm_apply hf' (differentiableAt_const _)]
  simpa using (hf.isSymmSndFDerivAt (by simp)).eq (EuclideanSpace.single i 1, 0) (0, 1)

end SpacetimePartials

section SpacetimePartialsScalarAndCLM

variable {d : ℕ}

/-- Constant multiplication rule for scalar `spacePartial`. -/
theorem spacePartial_const_mul (i : Fin d) (c : ℝ)
    (f : EuclideanSpace ℝ (Fin d) × ℝ → ℝ) (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    spacePartial i (fun q ↦ c * f q) p = c * spacePartial i f p := by
  simpa only [smul_eq_mul] using spacePartial_const_smul i c f p

/-- Leibniz product rule for scalar `spacePartial`. -/
theorem spacePartial_mul {f g : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    {p : EuclideanSpace ℝ (Fin d) × ℝ} (i : Fin d)
    (hf : DifferentiableAt ℝ (fun x ↦ f (x, p.2)) p.1)
    (hg : DifferentiableAt ℝ (fun x ↦ g (x, p.2)) p.1) :
    spacePartial i (fun q ↦ f q * g q) p =
      spacePartial i f p * g p + f p * spacePartial i g p := by
  simpa only [smul_eq_mul] using spacePartial_smul i hf hg

/-- Constant multiplication rule for scalar `timePartial`. -/
theorem timePartial_const_mul (c : ℝ) (f : EuclideanSpace ℝ (Fin d) × ℝ → ℝ)
    (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    timePartial (fun q ↦ c * f q) p = c * timePartial f p := by
  simpa only [smul_eq_mul] using timePartial_const_smul c f p

/-- Leibniz product rule for scalar `timePartial`. -/
theorem timePartial_mul {f g : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    {p : EuclideanSpace ℝ (Fin d) × ℝ} (hf : DifferentiableAt ℝ (fun t ↦ f (p.1, t)) p.2)
    (hg : DifferentiableAt ℝ (fun t ↦ g (p.1, t)) p.2) :
    timePartial (fun q ↦ f q * g q) p = timePartial f p * g p + f p * timePartial g p := by
  simpa only [smul_eq_mul] using timePartial_smul hf hg

/-- Commutation of `spacePartial` with a continuous linear map. -/
theorem spacePartial_comp_clm {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G)
    {f : EuclideanSpace ℝ (Fin d) × ℝ → F} {p : EuclideanSpace ℝ (Fin d) × ℝ} (i : Fin d)
    (hf : DifferentiableAt ℝ (fun x ↦ f (x, p.2)) p.1) :
    spacePartial i (fun q ↦ L (f q)) p = L (spacePartial i f p) := by
  have h : HasFDerivAt (fun x ↦ L (f (x, p.2)))
      (L.comp (fderiv ℝ (fun x ↦ f (x, p.2)) p.1)) p.1 := L.hasFDerivAt.comp p.1 hf.hasFDerivAt
  simp only [spacePartial_apply, h.fderiv, ContinuousLinearMap.comp_apply]

/-- Commutation of `timePartial` with a continuous linear map. -/
theorem timePartial_comp_clm {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G)
    {f : EuclideanSpace ℝ (Fin d) × ℝ → F} {p : EuclideanSpace ℝ (Fin d) × ℝ}
    (hf : DifferentiableAt ℝ (fun t ↦ f (p.1, t)) p.2) :
    timePartial (fun q ↦ L (f q)) p = L (timePartial f p) := by
  have h : HasDerivAt (fun t ↦ L (f (p.1, t))) (L (deriv (fun t ↦ f (p.1, t)) p.2)) p.2 :=
    L.hasFDerivAt.comp_hasDerivAt p.2 hf.hasDerivAt
  rw [timePartial_apply, h.deriv, timePartial_apply]

end SpacetimePartialsScalarAndCLM

end Papers.arxiv_2211_00079

end
