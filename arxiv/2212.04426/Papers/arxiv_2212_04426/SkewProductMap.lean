module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramanpreet Kaur, "Baker Domain for a
   transcendental skew-product", arXiv:2212.04426, https://arxiv.org/abs/2212.04426. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_04426.FatouInvariance

import Mathlib.Analysis.Complex.OpenMapping


/-!
# The Transcendental Skew-Product $F$

This module defines the explicit mapping
$$F(z, w) = (e^{-(z + w)} + z + w,\; e^{-2w} + 2w + 1)$$
from Equation (1) of Ramanpreet Kaur, *Baker domain for a transcendental skew-product*
(`arXiv:2212.04426v1`, Section 1, lines 38--41), and proves that $F$ is complex differentiable, a
transcendental skew-product, and an open map $\mathbb{C}^2 \to \mathbb{C}^2$, all under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2212_04426.skewFst`, `Papers.arxiv_2212_04426.skewSnd`,
  `Papers.arxiv_2212_04426.skewMap`: coordinate maps and skew-product $F$ (Equation (1)).
* `Papers.arxiv_2212_04426.differentiable_skewFst`,
  `Papers.arxiv_2212_04426.differentiable_skewSnd`,
  `Papers.arxiv_2212_04426.differentiable_skewMap`: holomorphicity of `skewMap` and its
  coordinate maps.
* `Papers.arxiv_2212_04426.isTranscendentalEntire2_skewFst`,
  `Papers.arxiv_2212_04426.isTranscendentalEntire_skewSnd`,
  `Papers.arxiv_2212_04426.isTranscendentalSkewProduct_skewMap`,
  `Papers.arxiv_2212_04426.isOpenMap_skewMap`: transcendence and openness of `skewMap`.

## Source correspondence

* `main.tex`, Section 1, Equation (1) (lines 38--41).
-/

public section
noncomputable section

open Filter Function Metric Set Topology

namespace Papers.arxiv_2212_04426

/-- First coordinate map $(z, w) \mapsto e^{-(z + w)} + z + w$ of the transcendental skew-product.
-/
def skewFst (p : ℂ × ℂ) : ℂ :=
  Complex.exp (-(p.1 + p.2)) + p.1 + p.2

/-- Definitional formula for `skewFst`. -/
theorem skewFst_def (p : ℂ × ℂ) : skewFst p = Complex.exp (-(p.1 + p.2)) + p.1 + p.2 := by
  rfl

/-- Simp characterization of `skewFst`. -/
@[simp]
theorem skewFst_apply (z w : ℂ) : skewFst (z, w) = Complex.exp (-(z + w)) + z + w := by
  rfl

/-- Second coordinate map $w \mapsto e^{-2w} + 2w + 1$ of the transcendental skew-product. -/
def skewSnd (w : ℂ) : ℂ :=
  Complex.exp (-2 * w) + 2 * w + 1

/-- Definitional formula for `skewSnd`. -/
theorem skewSnd_def (w : ℂ) : skewSnd w = Complex.exp (-2 * w) + 2 * w + 1 := by
  rfl

/-- Simp characterization of `skewSnd`. -/
@[simp]
theorem skewSnd_apply (w : ℂ) : skewSnd w = Complex.exp (-2 * w) + 2 * w + 1 := by
  rfl

/-- The transcendental skew-product $F(z, w) = (e^{-(z + w)} + z + w,\; e^{-2w} + 2w + 1)$. -/
def skewMap (p : ℂ × ℂ) : ℂ × ℂ :=
  (skewFst p, skewSnd p.2)

/-- Definitional formula for `skewMap`. -/
theorem skewMap_def (p : ℂ × ℂ) : skewMap p = (skewFst p, skewSnd p.2) := by
  rfl

/-- Coordinate application formula for `skewMap`. -/
@[simp]
theorem skewMap_apply (z w : ℂ) : skewMap (z, w) = (skewFst (z, w), skewSnd w) := by
  rfl

/-- First coordinate of `skewMap`. -/
@[simp]
theorem skewMap_fst (p : ℂ × ℂ) : (skewMap p).1 = skewFst p := by
  rfl

/-- Second coordinate of `skewMap`. -/
@[simp]
theorem skewMap_snd (p : ℂ × ℂ) : (skewMap p).2 = skewSnd p.2 := by
  rfl

/-- `skewFst` is complex differentiable on $\mathbb{C}^2$. -/
theorem differentiable_skewFst : Differentiable ℂ skewFst :=
  ((Complex.differentiable_exp.comp (differentiable_fst.add differentiable_snd).neg).add
    differentiable_fst).add differentiable_snd

/-- `skewSnd` is complex differentiable on $\mathbb{C}$. -/
theorem differentiable_skewSnd : Differentiable ℂ skewSnd :=
  ((Complex.differentiable_exp.comp (differentiable_id.const_mul (-2))).add
    (differentiable_id.const_mul 2)).add_const 1

/-- `skewMap` is complex differentiable on $\mathbb{C}^2$. -/
theorem differentiable_skewMap : Differentiable ℂ skewMap :=
  differentiable_skewFst.prodMk (differentiable_skewSnd.comp differentiable_snd)

/-- `skewFst` is transcendental entire on $\mathbb{C}^2$. -/
theorem isTranscendentalEntire2_skewFst : IsTranscendentalEntire2 skewFst := by
  rw [isTranscendentalEntire2_iff]
  refine ⟨differentiable_skewFst, fun P hP ↦ ?_⟩
  let q : Polynomial ℂ :=
    MvPolynomial.eval₂ Polynomial.C (fun i : Fin 2 ↦ if i = 0 then Polynomial.X else 0) P
  have h1 : Complex.IsTranscendentalEntire (fun z : ℂ ↦ 1 * Complex.exp ((-1) * z) + 0) :=
    Complex.isTranscendentalEntire_const_mul_exp_add one_ne_zero (neg_ne_zero.mpr one_ne_zero)
  refine h1.ne_polynomial_eval (q - Polynomial.X) ?_
  ext z
  have hz := congrFun hP (z, 0)
  have hpol : ∀ R : MvPolynomial (Fin 2) ℂ,
      MvPolynomial.eval ![z, (0 : ℂ)] R =
        (MvPolynomial.eval₂ Polynomial.C
          (fun i : Fin 2 ↦ if i = 0 then Polynomial.X else 0) R).eval z := by
    intro R
    induction R using MvPolynomial.induction_on with
    | C a => simp
    | add p₁ p₂ hp₁ hp₂ => simp [hp₁, hp₂]
    | mul_X p i hp =>
      fin_cases i
      · simp [hp]
      · simp [hp]
  have hz' : Complex.exp (-z) + z = q.eval z := by
    simpa [skewFst, hpol P, q] using hz
  simp only [Polynomial.eval_sub, Polynomial.eval_X, one_mul, neg_mul, add_zero]
  linear_combination hz'

/-- `skewSnd` is transcendental entire on $\mathbb{C}$. -/
theorem isTranscendentalEntire_skewSnd : Complex.IsTranscendentalEntire skewSnd := by
  rw [Complex.isTranscendentalEntire_iff]
  refine ⟨differentiable_skewSnd, fun p hp ↦ ?_⟩
  have h1 : Complex.IsTranscendentalEntire (fun w : ℂ ↦ 1 * Complex.exp ((-2) * w) + 1) :=
    Complex.isTranscendentalEntire_const_mul_exp_add one_ne_zero (by norm_num)
  refine h1.ne_polynomial_eval (p - 2 • Polynomial.X) ?_
  ext w
  have hw := congrFun hp w
  simp only [skewSnd] at hw
  simp only [Polynomial.eval_sub, Polynomial.eval_smul, Polynomial.eval_X, one_mul]
  linear_combination hw

/-- `skewMap` is a transcendental skew-product. -/
theorem isTranscendentalSkewProduct_skewMap : IsTranscendentalSkewProduct skewMap :=
  isTranscendentalSkewProduct_iff.mpr
    ⟨skewFst, skewSnd, isTranscendentalEntire2_skewFst, isTranscendentalEntire_skewSnd,
      fun _ _ ↦ rfl⟩

/-- `skewMap` is an open map $\mathbb{C}^2 \to \mathbb{C}^2$. -/
theorem isOpenMap_skewMap : IsOpenMap skewMap := by
  let f₁ : ℂ → ℂ := fun ζ ↦ Complex.exp (-ζ) + ζ
  have hf₁_diff : Differentiable ℂ f₁ :=
    (Complex.differentiable_exp.comp differentiable_id.neg).add differentiable_id
  have hf₁_open : IsOpenMap f₁ := by
    rcases (hf₁_diff.differentiableOn.analyticOnNhd isOpen_univ).is_constant_or_isOpenMap with
      ⟨c, hc⟩ | hopen
    · exfalso
      have h0 : f₁ 0 = c := hc 0
      have h2pi : f₁ (2 * Real.pi * Complex.I) = c := hc (2 * Real.pi * Complex.I)
      have hexp0 : Complex.exp (-(0 : ℂ)) = 1 := by simp
      have hexp2 : Complex.exp (-(2 * Real.pi * Complex.I)) = 1 := by
        have harg : -(2 * (Real.pi : ℂ) * Complex.I) = (-1 : ℤ) * (2 * Real.pi * Complex.I) := by
          push_cast; ring
        rw [harg]
        exact Complex.exp_int_mul_two_pi_mul_I (-1)
      have heq : (1 : ℂ) + 0 = 1 + 2 * Real.pi * Complex.I := by
        simpa [f₁, hexp0, hexp2] using h0.trans h2pi.symm
      have him : (0 : ℝ) = 2 * Real.pi := by
        simpa using congrArg Complex.im heq
      linarith [Real.pi_pos]
    · exact hopen
  have hf₂_open : IsOpenMap skewSnd := by
    rcases (differentiable_skewSnd.differentiableOn.analyticOnNhd
        isOpen_univ).is_constant_or_isOpenMap with ⟨c, hc⟩ | hopen
    · exfalso
      have h0 : skewSnd 0 = c := hc 0
      have hpi : skewSnd (Real.pi * Complex.I) = c := hc (Real.pi * Complex.I)
      have hexp2pi : Complex.exp (-2 * (Real.pi * Complex.I)) = 1 := by
        have harg : -2 * ((Real.pi : ℂ) * Complex.I) = (-1 : ℤ) * (2 * Real.pi * Complex.I) := by
          push_cast; ring
        rw [harg]
        exact Complex.exp_int_mul_two_pi_mul_I (-1)
      have heq : (2 : ℂ) = 2 * (Real.pi * Complex.I) + 2 := by
        have h0' : skewSnd 0 = 2 := by simp [skewSnd]; norm_num
        have hpi' : skewSnd (Real.pi * Complex.I) = 2 * (Real.pi * Complex.I) + 2 := by
          dsimp only [skewSnd]; rw [hexp2pi]; ring
        exact h0'.symm.trans (h0.trans (hpi.symm.trans hpi'))
      have him : (0 : ℝ) = 2 * Real.pi := by
        simpa using congrArg Complex.im heq
      linarith [Real.pi_pos]
    · exact hopen
  let shear : (ℂ × ℂ) ≃ₜ (ℂ × ℂ) :=
    { toFun := fun p ↦ (p.1 + p.2, p.2)
      invFun := fun q ↦ (q.1 - q.2, q.2)
      left_inv := fun ⟨z, w⟩ ↦ by ext <;> simp
      right_inv := fun ⟨ζ, w⟩ ↦ by ext <;> simp
      continuous_toFun := (continuous_fst.add continuous_snd).prodMk continuous_snd
      continuous_invFun := (continuous_fst.sub continuous_snd).prodMk continuous_snd }
  have hcomp : skewMap = Prod.map f₁ skewSnd ∘ shear := by
    ext ⟨z, w⟩ <;> simp [skewMap, skewFst, skewSnd, f₁, shear, add_assoc]
  rw [hcomp]
  exact (hf₁_open.prodMap hf₂_open).comp shear.isOpenMap

end Papers.arxiv_2212_04426
