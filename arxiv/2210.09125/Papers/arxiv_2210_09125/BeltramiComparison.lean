module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhong-Heng Tan and Zhenyue Zhang, "Stable Discrete Minimization of Conformal Energy for Disk
Conformal Parameterization", arXiv:2210.09125 (v1), https://arxiv.org/abs/2210.09125. Original
paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Analysis.CoronaCauchyBeltrami.BeltramiPullback.Pullback

import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Complex-Analytic Beltrami Composition, Cayley Linearization, and Disk Reflection

This module formalizes the complex-analytic comparison theory from Section 5.4 of Zhong-Heng Tan
and Zhenyue Zhang, *Stable Discrete Minimization of Conformal Energy for Disk Conformal
Parameterization* (`arXiv:2210.09125v1`), governing coupled quasiconformal factorizations
`f = g₂ ∘ g₁`, boundary linearization via the Cayley transformation `c(z) = i (1 + z) / (1 - z)`,
and exterior extension via disk reflection `z ↦ 1 / conj z`.

## Main declarations

- **Beltrami equation composition criterion**:
  - `Papers.arxiv_2210_09125.beltramiCoeff_eq_zero_of_differentiableAt`: vanishing of the Beltrami
    coefficient at any complex-differentiable point.
  - `Papers.arxiv_2210_09125.planarWirtingerDerivBar_comp_eq_zero_of_same_beltrami`,
    `Papers.arxiv_2210_09125.differentiableAt_comp_of_same_beltrami`,
    `Papers.arxiv_2210_09125.beltramiCoeff_comp_eq_zero_of_same_beltrami`: if `g₁_inv` is a local
    left inverse to `g₁` at `w` and `g₁_inv`, `g₂` satisfy the Beltrami equation with the same
    coefficient `b` at `g₁ w`, then `g₂ ∘ g₁` has vanishing `∂_{\bar z}`, is complex-differentiable
    at `w`, and has zero Beltrami coefficient at `w`.
  - `Papers.arxiv_2210_09125.beltramiCoeff_eq_of_differentiableAt_comp`: converse equality of
    Beltrami coefficients `μ_{g₂}(g₁ w) = μ_{g₁⁻¹}(g₁ w)` when `g₂ ∘ g₁` is complex-differentiable
    at `w` and `∂_z g₁⁻¹(g₁ w) ≠ 0`, `∂_z g₂(g₁ w) ≠ 0`.
  - `Papers.arxiv_2210_09125.differentiableOn_comp_of_same_beltrami`: open-set holomorphicity of
    `g₂ ∘ g₁` on `U` when `g₁_inv (g₁ w) = w` on `U` and `g₁_inv`, `g₂` share a Beltrami
    coefficient function `b` on `g₁ '' U`.
- **Cayley transformation and Beltrami invariance**:
  - `Papers.arxiv_2210_09125.cayleyTransform`, `Papers.arxiv_2210_09125.cayleyTransformInv`:
    the Cayley map `c(z) = i (1 + z) / (1 - z)` from the open unit disk onto the upper half-plane
    and its inverse `c⁻¹(w) = (w - i) / (w + i)`.
  - `Papers.arxiv_2210_09125.cayleyTransform_im`,
    `Papers.arxiv_2210_09125.cayleyTransform_im_pos_of_norm_lt_one`,
    `Papers.arxiv_2210_09125.cayleyTransform_im_eq_zero_of_norm_eq_one`,
    `Papers.arxiv_2210_09125.cayleyTransform_im_neg_of_one_lt_norm`,
    `Papers.arxiv_2210_09125.cayleyTransform_cayleyTransformInv`,
    `Papers.arxiv_2210_09125.cayleyTransformInv_cayleyTransform`,
    `Papers.arxiv_2210_09125.norm_cayleyTransformInv_lt_one_of_im_pos`,
    `Papers.arxiv_2210_09125.norm_cayleyTransformInv_eq_one_of_im_eq_zero`,
    `Papers.arxiv_2210_09125.hasDerivAt_cayleyTransform`,
    `Papers.arxiv_2210_09125.hasDerivAt_cayleyTransformInv`.
  - `Papers.arxiv_2210_09125.beltramiCoeff_cayleyTransform_comp`,
    `Papers.arxiv_2210_09125.beltramiCoeff_cayley_conj`,
    `Papers.arxiv_2210_09125.beltramiCoeff_cayley_conj_eq_beltramiPullback`,
    `Papers.arxiv_2210_09125.norm_beltramiCoeff_cayley_conj`: exact Beltrami invariance under
    post-composition by `cayleyTransform` and unimodular phase transformation / modulus
    preservation under conjugation `cayleyTransform ∘ g ∘ cayleyTransformInv`.
- **Disk reflection**:
  - `Papers.arxiv_2210_09125.diskReflection`,
    `Papers.arxiv_2210_09125.diskReflection_involutive`,
    `Papers.arxiv_2210_09125.diskReflection_eq_self_of_norm_eq_one`,
    `Papers.arxiv_2210_09125.norm_diskReflection`,
    `Papers.arxiv_2210_09125.one_lt_norm_diskReflection_of_norm_lt_one`,
    `Papers.arxiv_2210_09125.cayleyTransform_diskReflection`.
- **Quasiconformal non-vacuity witnesses**:
  - `Papers.arxiv_2210_09125.differentiable_affineBeltramiHomeomorph_symm`,
    `Papers.arxiv_2210_09125.beltramiCoeff_affineBeltramiHomeomorph`,
    `Papers.arxiv_2210_09125.beltramiCoeff_mul_affineBeltramiHomeomorph`,
    `Papers.arxiv_2210_09125.differentiableOn_mul_affineBeltramiHomeomorph_comp_symm`,
    `Papers.arxiv_2210_09125.beltramiCoeff_mul_affineBeltramiHomeomorph_comp_symm_eq_zero`,
    `Papers.arxiv_2210_09125.exists_quasiconformal_pair_holomorphic_comp`.

## Source correspondence

- `SMDCE_R.tex`, Section 5.4 (`\subsection{Comparisons}`,
  lines 777–817):
  - Coupled quasiconformal Beltrami system (, lines 783–793) and vanishing
    Beltrami coefficient of conformal maps (line 810):
    `Papers.arxiv_2210_09125.beltramiCoeff_eq_zero_of_differentiableAt`,
    `Papers.arxiv_2210_09125.planarWirtingerDerivBar_comp_eq_zero_of_same_beltrami`,
    `Papers.arxiv_2210_09125.differentiableAt_comp_of_same_beltrami`,
    `Papers.arxiv_2210_09125.beltramiCoeff_comp_eq_zero_of_same_beltrami`,
    `Papers.arxiv_2210_09125.beltramiCoeff_eq_of_differentiableAt_comp`,
    `Papers.arxiv_2210_09125.differentiableOn_comp_of_same_beltrami`,
    `Papers.arxiv_2210_09125.exists_quasiconformal_pair_holomorphic_comp`.
  - Cayley boundary linearization `c(z) = i (1 + z) / (1 - z)` preserving the Beltrami equation
    and disk reflection `z ↦ 1 / conj z` (line 794):
    `Papers.arxiv_2210_09125.cayleyTransform`,
    `Papers.arxiv_2210_09125.cayleyTransformInv`,
    `Papers.arxiv_2210_09125.cayleyTransform_im`,
    `Papers.arxiv_2210_09125.cayleyTransform_im_pos_of_norm_lt_one`,
    `Papers.arxiv_2210_09125.cayleyTransform_im_eq_zero_of_norm_eq_one`,
    `Papers.arxiv_2210_09125.cayleyTransform_im_neg_of_one_lt_norm`,
    `Papers.arxiv_2210_09125.cayleyTransform_cayleyTransformInv`,
    `Papers.arxiv_2210_09125.cayleyTransformInv_cayleyTransform`,
    `Papers.arxiv_2210_09125.norm_cayleyTransformInv_lt_one_of_im_pos`,
    `Papers.arxiv_2210_09125.norm_cayleyTransformInv_eq_one_of_im_eq_zero`,
    `Papers.arxiv_2210_09125.hasDerivAt_cayleyTransform`,
    `Papers.arxiv_2210_09125.hasDerivAt_cayleyTransformInv`,
    `Papers.arxiv_2210_09125.beltramiCoeff_cayleyTransform_comp`,
    `Papers.arxiv_2210_09125.beltramiCoeff_cayley_conj`,
    `Papers.arxiv_2210_09125.norm_beltramiCoeff_cayley_conj`,
    `Papers.arxiv_2210_09125.diskReflection`,
    `Papers.arxiv_2210_09125.cayleyTransform_diskReflection`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_09125

open Filter Set
open scoped ComplexConjugate Topology

/-! ### 1. Beltrami Equation Composition Criterion -/

section BeltramiComposition

/-- Every map `f : ℂ → ℂ` that is complex-differentiable at `w` has zero Beltrami coefficient at
`w`. -/
theorem beltramiCoeff_eq_zero_of_differentiableAt {f : ℂ → ℂ} {w : ℂ}
    (hf : DifferentiableAt ℂ f w) : Complex.beltramiCoeff f w = 0 := by
  rw [Complex.beltramiCoeff_apply, Complex.planarWirtingerDerivBar_of_differentiableAt hf, zero_div]

/-- Pointwise Beltrami cancellation for a composition `g₂ ∘ g₁`: if `g₁_inv ∘ g₁ =ᶠ[𝓝 w] id`,
`g₁` is `ℝ`-differentiable at `w`, `g₁_inv` and `g₂` are `ℝ`-differentiable at `g₁ w`, and both
`g₁_inv` and `g₂` satisfy the Beltrami equation at `g₁ w` with the same scalar coefficient `b`,
then `∂_{\bar z} (g₂ ∘ g₁)(w) = 0`. -/
theorem planarWirtingerDerivBar_comp_eq_zero_of_same_beltrami {g₁ g₁_inv g₂ : ℂ → ℂ} {w b : ℂ}
    (hinv : g₁_inv ∘ g₁ =ᶠ[𝓝 w] id) (hg₁ : DifferentiableAt ℝ g₁ w)
    (hg₁_inv : DifferentiableAt ℝ g₁_inv (g₁ w)) (hg₂ : DifferentiableAt ℝ g₂ (g₁ w))
    (hb₁ : Complex.planarWirtingerDerivBar g₁_inv (g₁ w) =
      b * Complex.planarWirtingerDeriv g₁_inv (g₁ w))
    (hb₂ : Complex.planarWirtingerDerivBar g₂ (g₁ w) =
      b * Complex.planarWirtingerDeriv g₂ (g₁ w)) :
    Complex.planarWirtingerDerivBar (g₂ ∘ g₁) w = 0 := by
  have h1 : Complex.planarWirtingerDeriv (g₁_inv ∘ g₁) w = 1 := by
    rw [hinv.planarWirtingerDeriv, Complex.planarWirtingerDeriv_id']
  have h0 : Complex.planarWirtingerDerivBar (g₁_inv ∘ g₁) w = 0 := by
    rw [hinv.planarWirtingerDerivBar, Complex.planarWirtingerDerivBar_id']
  rw [Complex.planarWirtingerDeriv_comp hg₁_inv hg₁, hb₁] at h1
  have hfac1 : Complex.planarWirtingerDeriv g₁_inv (g₁ w) *
      (Complex.planarWirtingerDeriv g₁ w +
        b * conj (Complex.planarWirtingerDerivBar g₁ w)) = 1 := by
    linear_combination h1
  have hP_ne : Complex.planarWirtingerDeriv g₁_inv (g₁ w) ≠ 0 :=
    left_ne_zero_of_mul_eq_one hfac1
  rw [Complex.planarWirtingerDerivBar_comp hg₁_inv hg₁, hb₁] at h0
  have hfac0 : Complex.planarWirtingerDeriv g₁_inv (g₁ w) *
      (Complex.planarWirtingerDerivBar g₁ w +
        b * conj (Complex.planarWirtingerDeriv g₁ w)) = 0 := by
    linear_combination h0
  have hrel :
      Complex.planarWirtingerDerivBar g₁ w + b * conj (Complex.planarWirtingerDeriv g₁ w) = 0 :=
    (mul_eq_zero.mp hfac0).resolve_left hP_ne
  rw [Complex.planarWirtingerDerivBar_comp hg₂ hg₁, hb₂]
  calc Complex.planarWirtingerDeriv g₂ (g₁ w) * Complex.planarWirtingerDerivBar g₁ w +
        b * Complex.planarWirtingerDeriv g₂ (g₁ w) * conj (Complex.planarWirtingerDeriv g₁ w)
      = Complex.planarWirtingerDeriv g₂ (g₁ w) *
          (Complex.planarWirtingerDerivBar g₁ w +
            b * conj (Complex.planarWirtingerDeriv g₁ w)) := by ring
    _ = 0 := by rw [hrel, mul_zero]

/-- If `g₁_inv ∘ g₁ =ᶠ[𝓝 w] id`, `g₁`, `g₁_inv`, `g₂` are `ℝ`-differentiable at `w` / `g₁ w`, and
both `g₁_inv` and `g₂` satisfy the Beltrami equation at `g₁ w` with the same coefficient `b`, then
`g₂ ∘ g₁` is complex-differentiable at `w`. -/
theorem differentiableAt_comp_of_same_beltrami {g₁ g₁_inv g₂ : ℂ → ℂ} {w b : ℂ}
    (hinv : g₁_inv ∘ g₁ =ᶠ[𝓝 w] id) (hg₁ : DifferentiableAt ℝ g₁ w)
    (hg₁_inv : DifferentiableAt ℝ g₁_inv (g₁ w)) (hg₂ : DifferentiableAt ℝ g₂ (g₁ w))
    (hb₁ : Complex.planarWirtingerDerivBar g₁_inv (g₁ w) =
      b * Complex.planarWirtingerDeriv g₁_inv (g₁ w))
    (hb₂ : Complex.planarWirtingerDerivBar g₂ (g₁ w) =
      b * Complex.planarWirtingerDeriv g₂ (g₁ w)) :
    DifferentiableAt ℂ (g₂ ∘ g₁) w :=
  (Complex.differentiableAt_iff_planarWirtingerDerivBar_eq_zero (hg₂.comp w hg₁)).mpr
    (planarWirtingerDerivBar_comp_eq_zero_of_same_beltrami hinv hg₁ hg₁_inv hg₂ hb₁ hb₂)

/-- Under the hypotheses of `differentiableAt_comp_of_same_beltrami`, the composition `g₂ ∘ g₁`
has vanishing Beltrami coefficient at `w`. -/
theorem beltramiCoeff_comp_eq_zero_of_same_beltrami {g₁ g₁_inv g₂ : ℂ → ℂ} {w b : ℂ}
    (hinv : g₁_inv ∘ g₁ =ᶠ[𝓝 w] id) (hg₁ : DifferentiableAt ℝ g₁ w)
    (hg₁_inv : DifferentiableAt ℝ g₁_inv (g₁ w)) (hg₂ : DifferentiableAt ℝ g₂ (g₁ w))
    (hb₁ : Complex.planarWirtingerDerivBar g₁_inv (g₁ w) =
      b * Complex.planarWirtingerDeriv g₁_inv (g₁ w))
    (hb₂ : Complex.planarWirtingerDerivBar g₂ (g₁ w) =
      b * Complex.planarWirtingerDeriv g₂ (g₁ w)) :
    Complex.beltramiCoeff (g₂ ∘ g₁) w = 0 :=
  beltramiCoeff_eq_zero_of_differentiableAt
    (differentiableAt_comp_of_same_beltrami hinv hg₁ hg₁_inv hg₂ hb₁ hb₂)

/-- Converse Beltrami composition criterion: if `g₁_inv ∘ g₁ =ᶠ[𝓝 w] id`, `g₁`, `g₁_inv`, `g₂` are
`ℝ`-differentiable at `w` / `g₁ w`, `g₂ ∘ g₁` is `ℂ`-differentiable at `w`, and both
`∂_z g₁_inv(g₁ w) ≠ 0` and `∂_z g₂(g₁ w) ≠ 0`, then `g₂` and `g₁_inv` have equal Beltrami
coefficients at `g₁ w`. -/
theorem beltramiCoeff_eq_of_differentiableAt_comp {g₁ g₁_inv g₂ : ℂ → ℂ} {w : ℂ}
    (hinv : g₁_inv ∘ g₁ =ᶠ[𝓝 w] id) (hg₁ : DifferentiableAt ℝ g₁ w)
    (hg₁_inv : DifferentiableAt ℝ g₁_inv (g₁ w)) (hg₂ : DifferentiableAt ℝ g₂ (g₁ w))
    (hcomp : DifferentiableAt ℂ (g₂ ∘ g₁) w)
    (hderiv₁ : Complex.planarWirtingerDeriv g₁_inv (g₁ w) ≠ 0)
    (hderiv₂ : Complex.planarWirtingerDeriv g₂ (g₁ w) ≠ 0) :
    Complex.beltramiCoeff g₂ (g₁ w) = Complex.beltramiCoeff g₁_inv (g₁ w) := by
  have h1 : Complex.planarWirtingerDeriv (g₁_inv ∘ g₁) w = 1 := by
    rw [hinv.planarWirtingerDeriv, Complex.planarWirtingerDeriv_id']
  have h0_inv : Complex.planarWirtingerDerivBar (g₁_inv ∘ g₁) w = 0 := by
    rw [hinv.planarWirtingerDerivBar, Complex.planarWirtingerDerivBar_id']
  have h0_g₂ : Complex.planarWirtingerDerivBar (g₂ ∘ g₁) w = 0 :=
    Complex.planarWirtingerDerivBar_of_differentiableAt hcomp
  rw [Complex.planarWirtingerDeriv_comp hg₁_inv hg₁] at h1
  rw [Complex.planarWirtingerDerivBar_comp hg₁_inv hg₁] at h0_inv
  rw [Complex.planarWirtingerDerivBar_comp hg₂ hg₁] at h0_g₂
  have hP₁_conj_ne : conj (Complex.planarWirtingerDeriv g₁ w) ≠ 0 := fun hc0 ↦ by
    have hP₁_zero : Complex.planarWirtingerDeriv g₁ w = 0 := by
      simpa using congrArg conj hc0
    rw [hc0, mul_zero, add_zero] at h0_inv
    have hQ₁_zero : Complex.planarWirtingerDerivBar g₁ w = 0 :=
      (mul_eq_zero.mp h0_inv).resolve_left hderiv₁
    rw [hP₁_zero, hQ₁_zero, map_zero, mul_zero, mul_zero, add_zero] at h1
    exact zero_ne_one h1
  have hcross : (Complex.planarWirtingerDerivBar g₂ (g₁ w) *
        Complex.planarWirtingerDeriv g₁_inv (g₁ w) -
      Complex.planarWirtingerDerivBar g₁_inv (g₁ w) *
        Complex.planarWirtingerDeriv g₂ (g₁ w)) *
      conj (Complex.planarWirtingerDeriv g₁ w) = 0 := by
    linear_combination
      Complex.planarWirtingerDeriv g₁_inv (g₁ w) * h0_g₂ -
        Complex.planarWirtingerDeriv g₂ (g₁ w) * h0_inv
  have heq : Complex.planarWirtingerDerivBar g₂ (g₁ w) *
      Complex.planarWirtingerDeriv g₁_inv (g₁ w) =
      Complex.planarWirtingerDerivBar g₁_inv (g₁ w) *
        Complex.planarWirtingerDeriv g₂ (g₁ w) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hcross).resolve_right hP₁_conj_ne)
  rw [Complex.beltramiCoeff_apply, Complex.beltramiCoeff_apply, div_eq_div_iff hderiv₂ hderiv₁]
  exact heq

/-- Open-set Beltrami composition criterion: on an open set `U ⊆ ℂ`, if `g₁_inv (g₁ w) = w` for
every `w ∈ U`, `g₁` is `ℝ`-differentiable on `U`, and `g₁_inv` and `g₂` are `ℝ`-differentiable at
every point of `g₁ '' U` where they satisfy the Beltrami equation with a common coefficient
function `b : ℂ → ℂ`, then `g₂ ∘ g₁` is `ℂ`-differentiable on `U`. -/
theorem differentiableOn_comp_of_same_beltrami {g₁ g₁_inv g₂ b : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hinv : ∀ w ∈ U, g₁_inv (g₁ w) = w) (hg₁ : DifferentiableOn ℝ g₁ U)
    (hg₁_inv : ∀ z ∈ g₁ '' U, DifferentiableAt ℝ g₁_inv z)
    (hg₂ : ∀ z ∈ g₁ '' U, DifferentiableAt ℝ g₂ z)
    (hb₁ : ∀ z ∈ g₁ '' U,
      Complex.planarWirtingerDerivBar g₁_inv z = b z * Complex.planarWirtingerDeriv g₁_inv z)
    (hb₂ : ∀ z ∈ g₁ '' U,
      Complex.planarWirtingerDerivBar g₂ z = b z * Complex.planarWirtingerDeriv g₂ z) :
    DifferentiableOn ℂ (g₂ ∘ g₁) U := by
  intro w hw
  have hz : g₁ w ∈ g₁ '' U := mem_image_of_mem g₁ hw
  have hev : g₁_inv ∘ g₁ =ᶠ[𝓝 w] id := Filter.eventually_of_mem (hU.mem_nhds hw) hinv
  exact (differentiableAt_comp_of_same_beltrami hev
    ((hg₁ w hw).differentiableAt (hU.mem_nhds hw))
    (hg₁_inv (g₁ w) hz) (hg₂ (g₁ w) hz)
    (hb₁ (g₁ w) hz) (hb₂ (g₁ w) hz)).differentiableWithinAt

end BeltramiComposition

/-! ### 2. Cayley Transformation and Disk Reflection -/

section CayleyAndReflection

/-- The Cayley transformation `c(z) = i * (1 + z) / (1 - z)` mapping the open unit disk onto the
upper half-plane and the punctured unit circle `S¹ \ {1}` onto the real axis. -/
noncomputable def cayleyTransform (z : ℂ) : ℂ :=
  Complex.I * (1 + z) / (1 - z)

/-- Function-level unfolding of `Papers.arxiv_2210_09125.cayleyTransform`. -/
lemma cayleyTransform_def :
    cayleyTransform = fun z : ℂ ↦ Complex.I * (1 + z) / (1 - z) := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2210_09125.cayleyTransform`. -/
@[simp, grind =]
lemma cayleyTransform_apply (z : ℂ) :
    cayleyTransform z = Complex.I * (1 + z) / (1 - z) := by rfl

/-- The inverse Cayley transformation `c⁻¹(w) = (w - i) / (w + i)` mapping the upper half-plane
onto the open unit disk and the real axis onto `S¹ \ {1}`. -/
noncomputable def cayleyTransformInv (w : ℂ) : ℂ :=
  (w - Complex.I) / (w + Complex.I)

/-- Function-level unfolding of `Papers.arxiv_2210_09125.cayleyTransformInv`. -/
lemma cayleyTransformInv_def :
    cayleyTransformInv = fun w : ℂ ↦ (w - Complex.I) / (w + Complex.I) := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2210_09125.cayleyTransformInv`. -/
@[simp, grind =]
lemma cayleyTransformInv_apply (w : ℂ) :
    cayleyTransformInv w = (w - Complex.I) / (w + Complex.I) := by rfl

private lemma two_I_ne_zero : (2 : ℂ) * Complex.I ≠ 0 :=
  mul_ne_zero two_ne_zero Complex.I_ne_zero

/-- Explicit imaginary-part formula `(cayleyTransform z).im = (1 - ‖z‖ ^ 2) / ‖1 - z‖ ^ 2` away
from the pole `z = 1`. -/
theorem cayleyTransform_im (z : ℂ) (hz : z ≠ 1) :
    (cayleyTransform z).im = (1 - ‖z‖ ^ 2) / ‖1 - z‖ ^ 2 := by
  have h1z_conj : conj (1 - z) ≠ 0 :=
    (map_ne_zero_iff (starRingEnd ℂ) (starRingEnd ℂ).injective).mpr (sub_ne_zero.mpr hz.symm)
  have hmul : cayleyTransform z =
      Complex.I * (1 + z) * conj (1 - z) / ((1 - z) * conj (1 - z)) := by
    rw [cayleyTransform_apply, mul_div_mul_right _ _ h1z_conj]
  rw [hmul, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.div_ofReal_im]
  congr 1
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [map_sub, map_one, Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
    Complex.conj_re, Complex.conj_im]
  ring

/-- The Cayley transformation maps the open unit disk `{z : ℂ | ‖z‖ < 1}` into the open upper
half-plane `{w : ℂ | 0 < w.im}`. -/
theorem cayleyTransform_im_pos_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) :
    0 < (cayleyTransform z).im := by
  have hne : z ≠ 1 := fun h ↦ by simp [h] at hz
  rw [cayleyTransform_im z hne]
  exact div_pos (by nlinarith [norm_nonneg z])
    (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)))

/-- The Cayley transformation maps every point of the punctured unit circle (`‖z‖ = 1`, `z ≠ 1`)
onto the real axis (`(cayleyTransform z).im = 0`). -/
theorem cayleyTransform_im_eq_zero_of_norm_eq_one {z : ℂ} (hnorm : ‖z‖ = 1) (hz : z ≠ 1) :
    (cayleyTransform z).im = 0 := by
  rw [cayleyTransform_im z hz, hnorm]
  norm_num

/-- The Cayley transformation maps the exterior `{z : ℂ | 1 < ‖z‖}` into the open lower
half-plane `{w : ℂ | w.im < 0}`. -/
theorem cayleyTransform_im_neg_of_one_lt_norm {z : ℂ} (hz : 1 < ‖z‖) :
    (cayleyTransform z).im < 0 := by
  have hne : z ≠ 1 := fun h ↦ by simp [h] at hz
  rw [cayleyTransform_im z hne]
  exact div_neg_of_neg_of_pos (by nlinarith [norm_nonneg z])
    (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)))

/-- Right-inverse identity `cayleyTransform (cayleyTransformInv w) = w` away from `w = -i`. -/
theorem cayleyTransform_cayleyTransformInv {w : ℂ} (hw : w ≠ -Complex.I) :
    cayleyTransform (cayleyTransformInv w) = w := by
  have hden : w + Complex.I ≠ 0 := fun h ↦ hw (eq_neg_of_add_eq_zero_left h)
  rw [cayleyTransform_apply, cayleyTransformInv_apply]
  have hnum : 1 + (w - Complex.I) / (w + Complex.I) = 2 * w / (w + Complex.I) := by
    field_simp [hden]; ring
  have hsub : 1 - (w - Complex.I) / (w + Complex.I) = 2 * Complex.I / (w + Complex.I) := by
    field_simp [hden]; ring
  rw [hnum, hsub]
  field_simp [hden, two_I_ne_zero]

/-- Left-inverse identity `cayleyTransformInv (cayleyTransform z) = z` away from `z = 1`. -/
theorem cayleyTransformInv_cayleyTransform {z : ℂ} (hz : z ≠ 1) :
    cayleyTransformInv (cayleyTransform z) = z := by
  have hden : 1 - z ≠ 0 := sub_ne_zero.mpr hz.symm
  rw [cayleyTransformInv_apply, cayleyTransform_apply]
  have hnum : Complex.I * (1 + z) / (1 - z) - Complex.I = 2 * Complex.I * z / (1 - z) := by
    field_simp [hden]; ring
  have hadd : Complex.I * (1 + z) / (1 - z) + Complex.I = 2 * Complex.I / (1 - z) := by
    field_simp [hden]; ring
  rw [hnum, hadd]
  field_simp [hden, two_I_ne_zero]

/-- The inverse Cayley transformation maps the open upper half-plane `{w : ℂ | 0 < w.im}` into the
open unit disk `{z : ℂ | ‖z‖ < 1}`. -/
theorem norm_cayleyTransformInv_lt_one_of_im_pos {w : ℂ} (hw : 0 < w.im) :
    ‖cayleyTransformInv w‖ < 1 := by
  have hden_ne : w + Complex.I ≠ 0 := fun h ↦ by
    have him := congrArg Complex.im h
    simp only [Complex.add_im, Complex.I_im, Complex.zero_im] at him
    linarith
  have hden_pos : 0 < ‖w + Complex.I‖ := norm_pos_iff.mpr hden_ne
  rw [cayleyTransformInv_apply, norm_div, div_lt_one hden_pos]
  have hsq : ‖w - Complex.I‖ ^ 2 < ‖w + Complex.I‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.I_re,
      Complex.I_im]
    linarith
  nlinarith [norm_nonneg (w - Complex.I), norm_nonneg (w + Complex.I)]

/-- The inverse Cayley transformation maps the real axis (`w.im = 0`) into the unit circle
(`‖cayleyTransformInv w‖ = 1`). -/
theorem norm_cayleyTransformInv_eq_one_of_im_eq_zero {w : ℂ} (hw : w.im = 0) :
    ‖cayleyTransformInv w‖ = 1 := by
  have hden_ne : w + Complex.I ≠ 0 := fun h ↦ by
    have him := congrArg Complex.im h
    simp only [Complex.add_im, Complex.I_im, Complex.zero_im, hw] at him
    norm_num at him
  have hden_pos : 0 < ‖w + Complex.I‖ := norm_pos_iff.mpr hden_ne
  rw [cayleyTransformInv_apply, norm_div, div_eq_one_iff_eq hden_pos.ne']
  have hsq : ‖w - Complex.I‖ ^ 2 = ‖w + Complex.I‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.I_re,
      Complex.I_im, hw]
    ring
  nlinarith [norm_nonneg (w - Complex.I), norm_nonneg (w + Complex.I)]

/-- Complex derivative of `cayleyTransform`: `c'(z) = 2 * i / (1 - z) ^ 2` for `z ≠ 1`. -/
theorem hasDerivAt_cayleyTransform {z : ℂ} (hz : z ≠ 1) :
    HasDerivAt cayleyTransform (2 * Complex.I / (1 - z) ^ 2) z := by
  have hden : 1 - z ≠ 0 := sub_ne_zero.mpr hz.symm
  have hnum : HasDerivAt (fun ζ : ℂ ↦ Complex.I * (1 + ζ)) Complex.I z := by
    simpa using ((hasDerivAt_id z).const_add 1).const_mul Complex.I
  have hsub : HasDerivAt (fun ζ : ℂ ↦ 1 - ζ) (-1) z := by
    simpa using (hasDerivAt_id z).const_sub 1
  rw [cayleyTransform_def]
  convert hnum.fun_div hsub hden using 1
  congr 1
  ring

/-- Complex derivative of `cayleyTransformInv`: `(c⁻¹)'(w) = 2 * i / (w + i) ^ 2` for `w ≠ -i`. -/
theorem hasDerivAt_cayleyTransformInv {w : ℂ} (hw : w ≠ -Complex.I) :
    HasDerivAt cayleyTransformInv (2 * Complex.I / (w + Complex.I) ^ 2) w := by
  have hden : w + Complex.I ≠ 0 := fun h ↦ hw (eq_neg_of_add_eq_zero_left h)
  have hnum : HasDerivAt (fun ζ : ℂ ↦ ζ - Complex.I) 1 w := (hasDerivAt_id w).sub_const Complex.I
  have hadd : HasDerivAt (fun ζ : ℂ ↦ ζ + Complex.I) 1 w := (hasDerivAt_id w).add_const Complex.I
  rw [cayleyTransformInv_def]
  convert hnum.fun_div hadd hden using 1
  congr 1
  ring

private lemma deriv_cayleyTransform_ne_zero {z : ℂ} (hz : z ≠ 1) :
    deriv cayleyTransform z ≠ 0 := by
  rw [(hasDerivAt_cayleyTransform hz).deriv]
  exact div_ne_zero two_I_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hz.symm))

private lemma deriv_cayleyTransformInv_ne_zero {w : ℂ} (hw : w ≠ -Complex.I) :
    deriv cayleyTransformInv w ≠ 0 := by
  have hden : w + Complex.I ≠ 0 := fun h ↦ hw (eq_neg_of_add_eq_zero_left h)
  rw [(hasDerivAt_cayleyTransformInv hw).deriv]
  exact div_ne_zero two_I_ne_zero (pow_ne_zero 2 hden)

private lemma beltramiCoeff_comp_of_differentiableAt_left {h g : ℂ → ℂ} {z : ℂ}
    (hh : DifferentiableAt ℂ h (g z)) (hdh : deriv h (g z) ≠ 0)
    (hg : DifferentiableAt ℝ g z) :
    Complex.beltramiCoeff (h ∘ g) z = Complex.beltramiCoeff g z := by
  rw [Complex.beltramiCoeff_apply, Complex.beltramiCoeff_apply,
    Complex.planarWirtingerDerivBar_comp_of_differentiableAt_left hh hg,
    Complex.planarWirtingerDeriv_comp_of_differentiableAt_left hh hg,
    mul_div_mul_left _ _ hdh]

private lemma beltramiCoeff_comp_of_differentiableAt_right {F φ : ℂ → ℂ} {w : ℂ}
    (hF : DifferentiableAt ℝ F (φ w)) (hφ : DifferentiableAt ℂ φ w) :
    Complex.beltramiCoeff (F ∘ φ) w =
      Complex.beltramiCoeff F (φ w) * (conj (deriv φ w) / deriv φ w) := by
  have hφR : DifferentiableAt ℝ φ w := hφ.restrictScalars ℝ
  rw [Complex.beltramiCoeff_apply, Complex.beltramiCoeff_apply,
    Complex.planarWirtingerDerivBar_comp hF hφR, Complex.planarWirtingerDeriv_comp hF hφR,
    Complex.planarWirtingerDeriv_of_differentiableAt hφ,
    Complex.planarWirtingerDerivBar_of_differentiableAt hφ,
    map_zero, mul_zero, mul_zero, zero_add, add_zero, mul_div_mul_comm]

/-- Post-composition by `cayleyTransform` leaves the Beltrami coefficient unchanged at any
`ℝ`-differentiable point `z` with `g z ≠ 1`. -/
theorem beltramiCoeff_cayleyTransform_comp {g : ℂ → ℂ} {z : ℂ}
    (hg : DifferentiableAt ℝ g z) (hgz : g z ≠ 1) :
    Complex.beltramiCoeff (cayleyTransform ∘ g) z = Complex.beltramiCoeff g z :=
  beltramiCoeff_comp_of_differentiableAt_left
    (hasDerivAt_cayleyTransform hgz).differentiableAt (deriv_cayleyTransform_ne_zero hgz) hg

/-- Conjugating a real-differentiable map `g` by the Cayley transformation (`c ∘ g ∘ c⁻¹`)
multiplies its Beltrami coefficient at `c⁻¹(w)` by the unimodular phase factor
`conj (deriv cayleyTransformInv w) / deriv cayleyTransformInv w`. -/
theorem beltramiCoeff_cayley_conj {g : ℂ → ℂ} {w : ℂ} (hw : w ≠ -Complex.I)
    (hg : DifferentiableAt ℝ g (cayleyTransformInv w)) (hgz : g (cayleyTransformInv w) ≠ 1) :
    Complex.beltramiCoeff (cayleyTransform ∘ g ∘ cayleyTransformInv) w =
      Complex.beltramiCoeff g (cayleyTransformInv w) *
        (conj (deriv cayleyTransformInv w) / deriv cayleyTransformInv w) := by
  have hcR : DifferentiableAt ℝ (cayleyTransform ∘ g) (cayleyTransformInv w) :=
    ((hasDerivAt_cayleyTransform hgz).differentiableAt.restrictScalars ℝ).comp
      (cayleyTransformInv w) hg
  change Complex.beltramiCoeff ((cayleyTransform ∘ g) ∘ cayleyTransformInv) w = _
  rw [beltramiCoeff_comp_of_differentiableAt_right hcR
      (hasDerivAt_cayleyTransformInv hw).differentiableAt,
    beltramiCoeff_cayleyTransform_comp hg hgz]

/-- Bridge identifying the Beltrami coefficient of the Cayley conjugate
`cayleyTransform ∘ g ∘ cayleyTransformInv` with `Complex.beltramiPullback` along
`cayleyTransformInv`. -/
theorem beltramiCoeff_cayley_conj_eq_beltramiPullback {g : ℂ → ℂ} {w : ℂ}
    (hw : w ≠ -Complex.I) (hg : DifferentiableAt ℝ g (cayleyTransformInv w))
    (hgz : g (cayleyTransformInv w) ≠ 1) :
    Complex.beltramiCoeff (cayleyTransform ∘ g ∘ cayleyTransformInv) w =
      Complex.beltramiPullback (Complex.beltramiCoeff g) cayleyTransformInv w := by
  rw [beltramiCoeff_cayley_conj hw hg hgz,
    Complex.beltramiPullback_of_differentiableAt
      (hasDerivAt_cayleyTransformInv hw).differentiableAt]

/-- Conjugation `cayleyTransform ∘ g ∘ cayleyTransformInv` strictly preserves the modulus of the
Beltrami coefficient at `w ≠ -i`. -/
theorem norm_beltramiCoeff_cayley_conj {g : ℂ → ℂ} {w : ℂ} (hw : w ≠ -Complex.I)
    (hg : DifferentiableAt ℝ g (cayleyTransformInv w)) (hgz : g (cayleyTransformInv w) ≠ 1) :
    ‖Complex.beltramiCoeff (cayleyTransform ∘ g ∘ cayleyTransformInv) w‖ =
      ‖Complex.beltramiCoeff g (cayleyTransformInv w)‖ := by
  rw [beltramiCoeff_cayley_conj_eq_beltramiPullback hw hg hgz]
  exact Complex.norm_beltramiPullback_of_differentiableAt
    (hasDerivAt_cayleyTransformInv hw).differentiableAt (deriv_cayleyTransformInv_ne_zero hw)

/-- Reflection across the unit circle `z ↦ 1 / conj z = (starRingEnd ℂ z)⁻¹`. -/
noncomputable def diskReflection (z : ℂ) : ℂ :=
  (starRingEnd ℂ z)⁻¹

/-- Function-level unfolding of `Papers.arxiv_2210_09125.diskReflection`. -/
lemma diskReflection_def :
    diskReflection = fun z : ℂ ↦ (starRingEnd ℂ z)⁻¹ := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2210_09125.diskReflection`. -/
@[simp, grind =]
lemma diskReflection_apply (z : ℂ) :
    diskReflection z = (starRingEnd ℂ z)⁻¹ := by rfl

/-- Disk reflection `z ↦ 1 / conj z` is an involution on `ℂ`. -/
theorem diskReflection_involutive : Function.Involutive diskReflection := fun z ↦ by
  rw [diskReflection_apply, diskReflection_apply, map_inv₀, Complex.conj_conj, inv_inv]

/-- Disk reflection fixes every point on the unit circle (`‖z‖ = 1`). -/
theorem diskReflection_eq_self_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    diskReflection z = z := by
  have hmul : starRingEnd ℂ z * z = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    norm_num
  rw [diskReflection_apply]
  exact inv_eq_of_mul_eq_one_right hmul

/-- Modulus formula `‖diskReflection z‖ = ‖z‖⁻¹` for all `z ∈ ℂ`. -/
theorem norm_diskReflection (z : ℂ) : ‖diskReflection z‖ = ‖z‖⁻¹ := by
  rw [diskReflection_apply, norm_inv, Complex.norm_conj]

/-- Disk reflection maps the punctured open unit disk (`z ≠ 0`, `‖z‖ < 1`) into the exterior of
the closed unit disk (`1 < ‖diskReflection z‖`). -/
theorem one_lt_norm_diskReflection_of_norm_lt_one {z : ℂ} (hz0 : z ≠ 0) (hz1 : ‖z‖ < 1) :
    1 < ‖diskReflection z‖ := by
  rw [norm_diskReflection]
  exact (one_lt_inv₀ (norm_pos_iff.mpr hz0)).mpr hz1

/-- The Cayley transformation intertwines disk reflection across the unit circle with complex
conjugation across the real axis: `c(1 / conj z) = conj (c(z))` for `z ≠ 0`, `z ≠ 1`. -/
theorem cayleyTransform_diskReflection {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    cayleyTransform (diskReflection z) = starRingEnd ℂ (cayleyTransform z) := by
  have hcz0 : starRingEnd ℂ z ≠ 0 :=
    (map_ne_zero_iff (starRingEnd ℂ) (starRingEnd ℂ).injective).mpr hz0
  have hcz1 : starRingEnd ℂ z ≠ 1 := fun h ↦ hz1 (by simpa using congrArg conj h)
  have hden_lhs : 1 - (starRingEnd ℂ z)⁻¹ ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hcz1 (inv_eq_one.mp h.symm)
  have hden_rhs : 1 - starRingEnd ℂ z ≠ 0 := sub_ne_zero.mpr hcz1.symm
  rw [diskReflection_apply, cayleyTransform_apply, cayleyTransform_apply, map_div₀, map_sub,
    map_one, map_mul, Complex.conj_I, map_add, map_one, div_eq_div_iff hden_lhs hden_rhs]
  field_simp [hcz0]
  ring

end CayleyAndReflection

/-! ### 3. Quasiconformal Non-Vacuity Witnesses -/

section NonVacuityWitnesses

private lemma differentiable_const_mul_complex (a : ℂ) :
    Differentiable ℝ (fun w : ℂ ↦ a * w) :=
  ((differentiable_id (𝕜 := ℂ)).const_mul a).restrictScalars ℝ

private lemma differentiable_affineBeltramiHomeomorph {c : ℂ} (hc : ‖c‖ < 1) :
    Differentiable ℝ (Complex.affineBeltramiHomeomorph c hc) := by
  have hfn : (⇑(Complex.affineBeltramiHomeomorph c hc) : ℂ → ℂ) = Complex.affineBeltramiMap c :=
    funext (Complex.affineBeltramiHomeomorph_apply c hc)
  rw [hfn]
  exact Complex.differentiable_affineBeltramiMap c

private lemma differentiable_mul_affineBeltramiHomeomorph (a : ℂ) {c : ℂ} (hc : ‖c‖ < 1) :
    Differentiable ℝ (fun w ↦ a * Complex.affineBeltramiHomeomorph c hc w) :=
  (differentiable_const_mul_complex a).comp (differentiable_affineBeltramiHomeomorph hc)

/-- The inverse `(Complex.affineBeltramiHomeomorph c hc).symm` of a `(0, 1)`-normalized affine
Beltrami homeomorphism (`‖c‖ < 1`) is globally `ℝ`-differentiable on `ℂ`. -/
theorem differentiable_affineBeltramiHomeomorph_symm {c : ℂ} (hc : ‖c‖ < 1) :
    Differentiable ℝ ⇑(Complex.affineBeltramiHomeomorph c hc).symm := by
  have hfn : (⇑(Complex.affineBeltramiHomeomorph c hc).symm : ℂ → ℂ) =
      fun w ↦ (1 - ‖c‖ ^ 2)⁻¹ • ((1 + c) * w - c * conj ((1 + c) * w)) :=
    funext (Complex.affineBeltramiHomeomorph_symm_apply c hc)
  rw [hfn]
  have hlin : Differentiable ℝ (fun w : ℂ ↦ (1 + c) * w) :=
    differentiable_const_mul_complex (1 + c)
  exact (hlin.sub ((Complex.conjCLE.differentiable.comp hlin).const_mul c)).const_smul
    (1 - ‖c‖ ^ 2)⁻¹

private lemma one_add_ne_zero_of_norm_lt_one {c : ℂ} (hc : ‖c‖ < 1) : 1 + c ≠ 0 := fun h ↦ by
  have hneg : c = -1 := eq_neg_of_add_eq_zero_right h
  simp [hneg] at hc

/-- For `‖c‖ < 1`, `Complex.affineBeltramiHomeomorph c hc` has constant Beltrami coefficient `c`
everywhere on `ℂ`. -/
theorem beltramiCoeff_affineBeltramiHomeomorph {c : ℂ} (hc : ‖c‖ < 1) (z : ℂ) :
    Complex.beltramiCoeff (Complex.affineBeltramiHomeomorph c hc) z = c := by
  have hfn : (⇑(Complex.affineBeltramiHomeomorph c hc) : ℂ → ℂ) = Complex.affineBeltramiMap c :=
    funext (Complex.affineBeltramiHomeomorph_apply c hc)
  rw [hfn, Complex.beltramiCoeff_apply, Complex.planarWirtingerDerivBar_affineBeltramiMap,
    Complex.planarWirtingerDeriv_affineBeltramiMap, div_inv_eq_mul,
    div_mul_cancel₀ c (one_add_ne_zero_of_norm_lt_one hc)]

/-- For `a ≠ 0` and `‖c‖ < 1`, the rotated/scaled affine Beltrami map
`z ↦ a * Complex.affineBeltramiHomeomorph c hc z` has constant Beltrami coefficient `c` everywhere
on `ℂ`. -/
theorem beltramiCoeff_mul_affineBeltramiHomeomorph {a c : ℂ} (ha : a ≠ 0) (hc : ‖c‖ < 1)
    (z : ℂ) :
    Complex.beltramiCoeff (fun w ↦ a * Complex.affineBeltramiHomeomorph c hc w) z = c := by
  have hm : HasDerivAt (fun w : ℂ ↦ a * w) a (Complex.affineBeltramiHomeomorph c hc z) := by
    simpa using (hasDerivAt_id (Complex.affineBeltramiHomeomorph c hc z)).const_mul a
  change Complex.beltramiCoeff ((fun w ↦ a * w) ∘ Complex.affineBeltramiHomeomorph c hc) z = c
  rw [beltramiCoeff_comp_of_differentiableAt_left hm.differentiableAt (by rwa [hm.deriv])
      (differentiable_affineBeltramiHomeomorph hc z)]
  exact beltramiCoeff_affineBeltramiHomeomorph hc z

private lemma planarWirtingerDerivBar_mul_affineBeltramiHomeomorph (a c : ℂ) (hc : ‖c‖ < 1)
    (z : ℂ) :
    Complex.planarWirtingerDerivBar (fun w ↦ a * Complex.affineBeltramiHomeomorph c hc w) z =
      c * Complex.planarWirtingerDeriv (fun w ↦ a * Complex.affineBeltramiHomeomorph c hc w) z := by
  have hm : HasDerivAt (fun w : ℂ ↦ a * w) a (Complex.affineBeltramiMap c z) := by
    simpa using (hasDerivAt_id (Complex.affineBeltramiMap c z)).const_mul a
  have hfn : (fun w ↦ a * Complex.affineBeltramiHomeomorph c hc w) =
      (fun w ↦ a * w) ∘ Complex.affineBeltramiMap c :=
    funext fun w ↦ by simp [Complex.affineBeltramiHomeomorph_apply]
  rw [hfn, Complex.planarWirtingerDerivBar_comp_of_differentiableAt_left hm.differentiableAt
      (Complex.differentiable_affineBeltramiMap c z),
    Complex.planarWirtingerDeriv_comp_of_differentiableAt_left hm.differentiableAt
      (Complex.differentiable_affineBeltramiMap c z),
    Complex.planarWirtingerDerivBar_affineBeltramiMap_eq_mul]
  ring

/-- Non-vacuity instantiation of `differentiableOn_comp_of_same_beltrami` on
`g₁ = (Complex.affineBeltramiHomeomorph c hc).symm`,
`g₁_inv = Complex.affineBeltramiHomeomorph c hc`, and
`g₂ = fun z ↦ a * Complex.affineBeltramiHomeomorph c hc z` over any open set `U ⊆ ℂ`. -/
theorem differentiableOn_mul_affineBeltramiHomeomorph_comp_symm {a c : ℂ} (hc : ‖c‖ < 1)
    {U : Set ℂ} (hU : IsOpen U) :
    DifferentiableOn ℂ ((fun z ↦ a * Complex.affineBeltramiHomeomorph c hc z) ∘
      ⇑(Complex.affineBeltramiHomeomorph c hc).symm) U := by
  have hcoe : (⇑(Complex.affineBeltramiHomeomorph c hc) : ℂ → ℂ) = Complex.affineBeltramiMap c :=
    funext (Complex.affineBeltramiHomeomorph_apply c hc)
  refine differentiableOn_comp_of_same_beltrami (g₁_inv := Complex.affineBeltramiHomeomorph c hc)
    (b := fun _ ↦ c) hU (fun w _ ↦ (Complex.affineBeltramiHomeomorph c hc).apply_symm_apply w)
    (differentiable_affineBeltramiHomeomorph_symm hc).differentiableOn
    (fun z _ ↦ differentiable_affineBeltramiHomeomorph hc z)
    (fun z _ ↦ differentiable_mul_affineBeltramiHomeomorph a hc z) ?_
    (fun z _ ↦ planarWirtingerDerivBar_mul_affineBeltramiHomeomorph a c hc z)
  intro z _
  rw [hcoe]
  exact Complex.planarWirtingerDerivBar_affineBeltramiMap_eq_mul c z

/-- Non-vacuity instantiation of `beltramiCoeff_comp_eq_zero_of_same_beltrami` showing vanishing
Beltrami coefficient for `(fun z ↦ a * Complex.affineBeltramiHomeomorph c hc z) ∘
(Complex.affineBeltramiHomeomorph c hc).symm`. -/
theorem beltramiCoeff_mul_affineBeltramiHomeomorph_comp_symm_eq_zero {a c : ℂ} (hc : ‖c‖ < 1)
    (w : ℂ) :
    Complex.beltramiCoeff ((fun z ↦ a * Complex.affineBeltramiHomeomorph c hc z) ∘
      ⇑(Complex.affineBeltramiHomeomorph c hc).symm) w = 0 := by
  have hcoe : (⇑(Complex.affineBeltramiHomeomorph c hc) : ℂ → ℂ) = Complex.affineBeltramiMap c :=
    funext (Complex.affineBeltramiHomeomorph_apply c hc)
  refine beltramiCoeff_comp_eq_zero_of_same_beltrami
    (g₁_inv := Complex.affineBeltramiHomeomorph c hc) (b := c)
    (Eventually.of_forall (Complex.affineBeltramiHomeomorph c hc).apply_symm_apply)
    (differentiable_affineBeltramiHomeomorph_symm hc w)
    (differentiable_affineBeltramiHomeomorph hc _)
    (differentiable_mul_affineBeltramiHomeomorph a hc _) ?_
    (planarWirtingerDerivBar_mul_affineBeltramiHomeomorph a c hc _)
  rw [hcoe]
  exact Complex.planarWirtingerDerivBar_affineBeltramiMap_eq_mul c _

/-- Concrete strictly quasiconformal witness (`c = 1/2`, `a = i`): there exist globally
`ℝ`-differentiable maps `g₁, g₁_inv, g₂ : ℂ → ℂ` with `g₁_inv` left-inverse to `g₁`, `g₂ ≠ g₁_inv`,
and nonzero constant Beltrami coefficient `1/2` (hence neither `g₁_inv` nor `g₂` is holomorphic),
whose composition `g₂ ∘ g₁` is globally holomorphic with identically zero Beltrami coefficient. -/
theorem exists_quasiconformal_pair_holomorphic_comp :
    ∃ g₁ g₁_inv g₂ : ℂ → ℂ,
      Function.LeftInverse g₁_inv g₁ ∧
        Differentiable ℝ g₁ ∧
        Differentiable ℝ g₁_inv ∧
        Differentiable ℝ g₂ ∧
        g₂ ≠ g₁_inv ∧
        (∀ z : ℂ,
          Complex.beltramiCoeff g₁_inv z = (2 : ℂ)⁻¹ ∧
            Complex.beltramiCoeff g₂ z = (2 : ℂ)⁻¹) ∧
        Differentiable ℂ (g₂ ∘ g₁) ∧
        ∀ w : ℂ, Complex.beltramiCoeff (g₂ ∘ g₁) w = 0 := by
  have hc : ‖((2 : ℂ)⁻¹)‖ < 1 := by norm_num
  let e := Complex.affineBeltramiHomeomorph (2 : ℂ)⁻¹ hc
  refine ⟨⇑e.symm, ⇑e, fun z ↦ Complex.I * e z, e.apply_symm_apply,
    differentiable_affineBeltramiHomeomorph_symm hc,
    differentiable_affineBeltramiHomeomorph hc,
    differentiable_mul_affineBeltramiHomeomorph Complex.I hc, ?_,
    fun z ↦ ⟨beltramiCoeff_affineBeltramiHomeomorph hc z,
      beltramiCoeff_mul_affineBeltramiHomeomorph Complex.I_ne_zero hc z⟩,
    ?_, beltramiCoeff_mul_affineBeltramiHomeomorph_comp_symm_eq_zero hc⟩
  · intro heq
    have h1 := congrFun heq 1
    simp only [e, Complex.affineBeltramiHomeomorph_apply, Complex.affineBeltramiMap_one hc,
      mul_one] at h1
    have hre := congrArg Complex.re h1
    norm_num at hre
  · rw [← differentiableOn_univ]
    exact differentiableOn_mul_affineBeltramiHomeomorph_comp_symm hc isOpen_univ

end NonVacuityWitnesses

end Papers.arxiv_2210_09125
