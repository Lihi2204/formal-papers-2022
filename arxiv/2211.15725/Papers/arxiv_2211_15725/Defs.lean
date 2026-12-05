module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xavier Buff, Sarah Koch, "Totally real
   points in the Mandelbrot Set", arXiv:2211.15725, https://arxiv.org/abs/2211.15725v1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Complex.QuadraticArithmetic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

import Mathlib.NumberTheory.Real.Irrational

/-!
# Core Definitions for Totally Real Points in the Mandelbrot Set

This module provides the core definitions and basic API for Xavier Buff and Sarah Koch,
*"Totally real points in the Mandelbrot set"* (`arXiv:2211.15725v1`), all strictly scoped inside
`namespace Papers.arxiv_2211_15725` on canonical `Mathlib` and `PaperLib` carriers:

1. **Postcritically finite parameters (`totallyreal.tex:178-180`, Definition 1)**:
   `Papers.arxiv_2211_15725.IsPostcriticallyFiniteQuadratic` (re-exporting
   `Complex.IsPostcriticallyFiniteQuadratic`).
2. **Parabolic parameters (`totallyreal.tex:182-184`, Definition 2)**:
   `Papers.arxiv_2211_15725.IsParabolicQuadratic` (re-exporting
   `Complex.IsParabolicQuadratic`).
3. **Totally real algebraic numbers (`totallyreal.tex:188-190`, Definition 3)**:
   `Papers.arxiv_2211_15725.IsTotallyRealElem` on `algebraicClosure ℚ ℂ`, together with its
   definitional unfoldings, real-range characterization, and complex coercion lemmas.
4. **Quadratic totally real witnesses $(\pm\sqrt{5} - 13) / 8 \in \overline{\mathbb{Q}}$**:
   `Papers.arxiv_2211_15725.sqrtFiveMinusThirteenDivEight` and
   `Papers.arxiv_2211_15725.negSqrtFiveMinusThirteenDivEight`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_15725

open Polynomial
open scoped ComplexConjugate

/-! ### Definitions 1 and 2: Postcritically Finite and Parabolic Quadratic Parameters -/

/-- Definition 1 (`totallyreal.tex:178-180`): a complex parameter $c \in \mathbb{C}$ is
*postcritically finite* if the forward orbit $\{f_c^{\circ n}(0) \mid n \in \mathbb{N}\}$ of the
critical point $0$ under $f_c(z) = z^2 + c$ is finite. -/
public abbrev IsPostcriticallyFiniteQuadratic (c : ℂ) : Prop :=
  Complex.IsPostcriticallyFiniteQuadratic c

/-- Definitional unfolding of `IsPostcriticallyFiniteQuadratic`. -/
theorem isPostcriticallyFiniteQuadratic_def (c : ℂ) :
    IsPostcriticallyFiniteQuadratic c =
      (Set.range fun n : ℕ ↦ (Complex.quadraticMap c)^[n] 0).Finite := rfl

/-- Characterization of `IsPostcriticallyFiniteQuadratic`. -/
theorem isPostcriticallyFiniteQuadratic_iff {c : ℂ} :
    IsPostcriticallyFiniteQuadratic c ↔
      (Set.range fun n : ℕ ↦ (Complex.quadraticMap c)^[n] 0).Finite := Iff.rfl

/-- Definition 2 (`totallyreal.tex:182-184`): a complex parameter $c \in \mathbb{C}$ is *parabolic*
if $f_c(z) = z^2 + c$ admits a periodic cycle whose multiplier is a root of unity. -/
public abbrev IsParabolicQuadratic (c : ℂ) : Prop :=
  Complex.IsParabolicQuadratic c

/-- Definitional unfolding of `IsParabolicQuadratic`. -/
theorem isParabolicQuadratic_def (c : ℂ) :
    IsParabolicQuadratic c =
      (∃ z ∈ Function.periodicPts (Complex.quadraticMap c),
        ∃ m : ℕ, 0 < m ∧ Dynamics.minimalMultiplier (Complex.quadraticMap c) z ^ m = 1) := rfl

/-- Characterization of `IsParabolicQuadratic`. -/
theorem isParabolicQuadratic_iff {c : ℂ} :
    IsParabolicQuadratic c ↔
      ∃ z ∈ Function.periodicPts (Complex.quadraticMap c),
        ∃ m : ℕ, 0 < m ∧ Dynamics.minimalMultiplier (Complex.quadraticMap c) z ^ m = 1 := Iff.rfl

/-! ### Definition 3: Totally Real Algebraic Numbers in `algebraicClosure ℚ ℂ` -/

/-- Definition 3 (`totallyreal.tex:188-190`): an algebraic number $c \in \overline{\mathbb{Q}}$
(`algebraicClosure ℚ ℂ`) is *totally real* if all of its Galois conjugates in $\mathbb{C}$ belong
to $\overline{\mathbb{Q}} \cap \mathbb{R}$. -/
@[expose]
def IsTotallyRealElem (c : algebraicClosure ℚ ℂ) : Prop :=
  ∀ z ∈ (minpoly ℚ c).rootSet ℂ,
    z ∈ (algebraicClosure ℚ ℂ : Set ℂ) ∩ Set.range Complex.ofReal

/-- Definitional unfolding of `IsTotallyRealElem`. -/
theorem isTotallyRealElem_def (c : algebraicClosure ℚ ℂ) :
    IsTotallyRealElem c ↔
      ∀ z ∈ (minpoly ℚ c).rootSet ℂ,
        z ∈ (algebraicClosure ℚ ℂ : Set ℂ) ∩ Set.range Complex.ofReal :=
  Iff.rfl

/-- Characterization of `IsTotallyRealElem` by real-range membership of all complex roots of
`minpoly ℚ c` (every complex root of `minpoly ℚ c` automatically lies in `algebraicClosure ℚ ℂ`).
-/
@[simp, grind =]
theorem isTotallyRealElem_iff {c : algebraicClosure ℚ ℂ} :
    IsTotallyRealElem c ↔ ∀ z ∈ (minpoly ℚ c).rootSet ℂ, z ∈ Set.range Complex.ofReal := by
  rw [isTotallyRealElem_def]
  refine forall₂_congr fun z hz ↦ ?_
  simp [mem_algebraicClosure_iff.mpr (isAlgebraic_of_mem_rootSet hz)]

private lemma ringHom_aeval_rat_eq {F R S : Type*} [Ring R] [Ring S] [Algebra ℚ R] [Algebra ℚ S]
    [FunLike F R S] [RingHomClass F R S] (φ : F) (p : ℚ[X]) (x : R) :
    p.aeval (φ x) = φ (p.aeval x) := by
  let ψ : R →+* S := RingHomClass.toRingHom φ
  have hcomp : ψ.comp (algebraMap ℚ R) = algebraMap ℚ S := Subsingleton.elim _ _
  change p.aeval (ψ x) = ψ (p.aeval x)
  rw [aeval_def, aeval_def, ← hcomp, ← hom_eval₂]

/-- Coercing $c \in \overline{\mathbb{Q}} \subseteq \mathbb{C}$ to $\mathbb{C}$ preserves its
minimal polynomial over $\mathbb{Q}$. -/
theorem minpoly_rat_coe_algebraicClosure (c : algebraicClosure ℚ ℂ) :
    minpoly ℚ (c : ℂ) = minpoly ℚ c :=
  minpoly.algHom_eq (algebraicClosure ℚ ℂ).val (algebraicClosure ℚ ℂ).val.injective c

/-- Every algebraic number $c \in \overline{\mathbb{Q}} \subseteq \mathbb{C}$ is a complex root of
its minimal polynomial over $\mathbb{Q}$. -/
theorem self_mem_rootSet_minpoly_complex (c : algebraicClosure ℚ ℂ) :
    (c : ℂ) ∈ (minpoly ℚ c).rootSet ℂ := by
  rw [mem_rootSet]
  refine ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral c), ?_⟩
  rw [← minpoly_rat_coe_algebraicClosure c]
  exact minpoly.aeval ℚ (c : ℂ)

/-- Every totally real element $c \in \overline{\mathbb{Q}}$ coerces into the real line inside
$\mathbb{C}$. -/
theorem IsTotallyRealElem.coe_mem_range_ofReal {c : algebraicClosure ℚ ℂ}
    (hc : IsTotallyRealElem c) : (c : ℂ) ∈ Set.range Complex.ofReal :=
  (hc (c : ℂ) (self_mem_rootSet_minpoly_complex c)).2

/-- Every totally real element $c \in \overline{\mathbb{Q}}$ has zero imaginary part in
$\mathbb{C}$. -/
theorem IsTotallyRealElem.im_coe_eq_zero {c : algebraicClosure ℚ ℂ}
    (hc : IsTotallyRealElem c) : (c : ℂ).im = 0 := by
  obtain ⟨r, hr⟩ := hc.coe_mem_range_ofReal
  rw [← hr, Complex.ofReal_im]

/-! ### Quadratic Algebraic Candidates $(\pm\sqrt{5} - 13) / 8 \in \overline{\mathbb{Q}}$ -/

private lemma monic_parabolic_five_poly :
    (X ^ 2 + C (13 / 4 : ℚ) * X + C (41 / 16 : ℚ) : ℚ[X]).Monic := by
  rw [add_assoc]
  refine monic_X_pow_add ?_
  compute_degree!

private lemma aeval_parabolic_five_poly_pos :
    (X ^ 2 + C (13 / 4 : ℚ) * X + C (41 / 16 : ℚ) : ℚ[X]).aeval
      (((Real.sqrt 5 - 13) / 8 : ℝ) : ℂ) = 0 := by
  have h5 : ((Real.sqrt 5 : ℝ) : ℂ) ^ 2 = 5 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  simp only [map_add, map_mul, map_pow, aeval_X, aeval_C, eq_ratCast]
  push_cast
  linear_combination h5 / 64

private lemma aeval_parabolic_five_poly_neg :
    (X ^ 2 + C (13 / 4 : ℚ) * X + C (41 / 16 : ℚ) : ℚ[X]).aeval
      (((-Real.sqrt 5 - 13) / 8 : ℝ) : ℂ) = 0 := by
  have h5 : ((Real.sqrt 5 : ℝ) : ℂ) ^ 2 = 5 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  simp only [map_add, map_mul, map_pow, aeval_X, aeval_C, eq_ratCast]
  push_cast
  linear_combination h5 / 64

/-- Membership of $((\sqrt{5} - 13) / 8 : \mathbb{C})$ in `algebraicClosure ℚ ℂ`. -/
theorem sqrtFiveMinusThirteenDivEight_mem_algebraicClosure :
    (((Real.sqrt 5 - 13) / 8 : ℝ) : ℂ) ∈ algebraicClosure ℚ ℂ :=
  mem_algebraicClosure_iff'.mpr
    ⟨X ^ 2 + C (13 / 4 : ℚ) * X + C (41 / 16 : ℚ),
      monic_parabolic_five_poly, aeval_parabolic_five_poly_pos⟩

/-- Membership of $((-\sqrt{5} - 13) / 8 : \mathbb{C})$ in `algebraicClosure ℚ ℂ`. -/
theorem negSqrtFiveMinusThirteenDivEight_mem_algebraicClosure :
    (((-Real.sqrt 5 - 13) / 8 : ℝ) : ℂ) ∈ algebraicClosure ℚ ℂ :=
  mem_algebraicClosure_iff'.mpr
    ⟨X ^ 2 + C (13 / 4 : ℚ) * X + C (41 / 16 : ℚ),
      monic_parabolic_five_poly, aeval_parabolic_five_poly_neg⟩

/-- The quadratic algebraic number $(\sqrt{5} - 13) / 8 \in \overline{\mathbb{Q}}$. -/
@[expose]
noncomputable def sqrtFiveMinusThirteenDivEight : algebraicClosure ℚ ℂ :=
  ⟨(((Real.sqrt 5 - 13) / 8 : ℝ) : ℂ), sqrtFiveMinusThirteenDivEight_mem_algebraicClosure⟩

/-- Definitional unfolding of `sqrtFiveMinusThirteenDivEight`. -/
theorem sqrtFiveMinusThirteenDivEight_def :
    sqrtFiveMinusThirteenDivEight =
      ⟨(((Real.sqrt 5 - 13) / 8 : ℝ) : ℂ), sqrtFiveMinusThirteenDivEight_mem_algebraicClosure⟩ :=
  rfl

/-- Coercion of `sqrtFiveMinusThirteenDivEight` to `ℂ`. -/
@[simp, grind =]
theorem coe_sqrtFiveMinusThirteenDivEight :
    (sqrtFiveMinusThirteenDivEight : ℂ) = (((Real.sqrt 5 - 13) / 8 : ℝ) : ℂ) :=
  rfl

/-- Expanded complex quotient form of `sqrtFiveMinusThirteenDivEight`. -/
theorem coe_sqrtFiveMinusThirteenDivEight_eq_div :
    (sqrtFiveMinusThirteenDivEight : ℂ) = ((Real.sqrt 5 : ℂ) - 13) / 8 := by
  rw [coe_sqrtFiveMinusThirteenDivEight]
  push_cast
  rfl

/-- The conjugate quadratic algebraic number $(-\sqrt{5} - 13) / 8 \in \overline{\mathbb{Q}}$. -/
@[expose]
noncomputable def negSqrtFiveMinusThirteenDivEight : algebraicClosure ℚ ℂ :=
  ⟨(((-Real.sqrt 5 - 13) / 8 : ℝ) : ℂ), negSqrtFiveMinusThirteenDivEight_mem_algebraicClosure⟩

/-- Definitional unfolding of `negSqrtFiveMinusThirteenDivEight`. -/
theorem negSqrtFiveMinusThirteenDivEight_def :
    negSqrtFiveMinusThirteenDivEight =
      ⟨(((-Real.sqrt 5 - 13) / 8 : ℝ) : ℂ),
        negSqrtFiveMinusThirteenDivEight_mem_algebraicClosure⟩ :=
  rfl

/-- Coercion of `negSqrtFiveMinusThirteenDivEight` to `ℂ`. -/
@[simp, grind =]
theorem coe_negSqrtFiveMinusThirteenDivEight :
    (negSqrtFiveMinusThirteenDivEight : ℂ) = (((-Real.sqrt 5 - 13) / 8 : ℝ) : ℂ) :=
  rfl

/-- Expanded complex quotient form of `negSqrtFiveMinusThirteenDivEight`. -/
theorem coe_negSqrtFiveMinusThirteenDivEight_eq_div :
    (negSqrtFiveMinusThirteenDivEight : ℂ) = (-(Real.sqrt 5 : ℂ) - 13) / 8 := by
  rw [coe_negSqrtFiveMinusThirteenDivEight]
  push_cast
  rfl

end Papers.arxiv_2211_15725
