module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitriy Dmitrishin, Daniel Gray, Alexander
   Stokolos, "Koebe's theorem for trinomials with fold symmetry", arXiv:2206.01697v1,
   https://arxiv.org/abs/2206.01697. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_01697.Section1

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Trinomials, Parametric Curves, and Objective Functions for Fold-Symmetric Trinomials

This module introduces the $T$-fold symmetric real trinomials, univalence domain, boundary
curves, generalized Suffridge trinomial, and objective functions for the Koebe problem on real
univalent trinomials with $T$-fold rotational symmetry, building on and publicly re-exporting
`Papers.arxiv_2206_01697.Section1`, formalized under standard Lean axioms.

## Main declarations

* Fold-symmetric trinomials, univalence domain, and extremal trinomial: `foldTrinomialPoly`,
  `foldTrinomial`, `foldSchlichtTrinomialSet`, `univalenceDomain`, `foldAlpha`,
  `extremalCoeffA`, `extremalCoeffB`, `extremalTrinomial`, `trinomialKoebeRadius`,
  `foldExtremalPolyBT_three`.
* Boundary curves and generalized Suffridge trinomial: `tildeCurveA`, `tildeCurveB`,
  `tildeCurveACont`, `tildeCurveBCont`, `curveU`, `curveV`, `curveW`, `curveA`, `curveB`,
  `curveACont`, `curveBCont`, `gamma1Set`, `gamma2PlusSet`, `gamma2MinusSet`, `gamma3PlusSet`,
  `gamma3MinusSet`, `suffridgeCoeffA`, `suffridgeCoeffB`, `suffridgeTrinomial`.
* Objective functions and directional decomposition: `boundaryDistSq`, `mainDirSigned`,
  `mainDirDistSq`, `specialDirParam`, `specialDirVal`, `exists_unique_specialDir_angle`.

## Source correspondence

Formalizes the definitions, parametric representations, trigonometric equivalences, and structural
properties of Sections 2, 3.1--3.5, and 4 of `koebe.tex`
(re-exporting Section 1 preliminaries from `Section1.lean`).

## Formalization Notes

* The trinomial coefficient display prints `\cos(\pi / (2 + 2T))` instead of
  `\cos(\pi / (2 + 3T))` from the general `n`-term formula;
  `extremalCoeffA_two_ne_literal_two_add_two_T` and `extremalCoeffB_two_ne_literal_two_add_two_T`
  record explicit discrepancies at `T = 2`.
-/

public section

open Filter Metric Set
open scoped Polynomial Real Topology

namespace Papers.arxiv_2206_01697

/-! ### Section 3: Fold-Symmetric Trinomials, Univalence Domain, and Extremal Trinomial -/

/-- The `T`-fold symmetric trinomial polynomial `X + C a * X^(1 + T) + C b * X^(1 + 2 * T)`. -/
noncomputable def foldTrinomialPoly (T : ℕ) (a b : ℝ) : ℝ[X] :=
  Polynomial.X + Polynomial.C a * Polynomial.X ^ (1 + T) +
    Polynomial.C b * Polynomial.X ^ (1 + 2 * T)

theorem foldTrinomialPoly_def (T : ℕ) (a b : ℝ) :
    foldTrinomialPoly T a b = Polynomial.X + Polynomial.C a * Polynomial.X ^ (1 + T) +
      Polynomial.C b * Polynomial.X ^ (1 + 2 * T) := by rfl

/-- Degree bound for `foldTrinomialPoly`. -/
theorem natDegree_foldTrinomialPoly_le (T : ℕ) (a b : ℝ) :
    (foldTrinomialPoly T a b).natDegree ≤ 1 + 2 * T := by
  rw [foldTrinomialPoly_def]
  exact (Polynomial.natDegree_add_le _ _).trans (max_le
    ((Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
      ((Polynomial.natDegree_C_mul_X_pow_le a _).trans (by omega))))
    (Polynomial.natDegree_C_mul_X_pow_le b _))

/-- The `T`-fold symmetric trinomial `F(z) = z + a z^(1 + T) + b z^(1 + 2T)` on `ℂ`. -/
noncomputable def foldTrinomial (T : ℕ) (a b : ℝ) (z : ℂ) : ℂ :=
  z + (a : ℂ) * z ^ (1 + T) + (b : ℂ) * z ^ (1 + 2 * T)

theorem foldTrinomial_def (T : ℕ) (a b : ℝ) :
    foldTrinomial T a b = fun z : ℂ ↦ z + (a : ℂ) * z ^ (1 + T) + (b : ℂ) * z ^ (1 + 2 * T) := by
  rfl

@[simp, grind =] theorem foldTrinomial_apply (T : ℕ) (a b : ℝ) (z : ℂ) :
    foldTrinomial T a b z = z + (a : ℂ) * z ^ (1 + T) + (b : ℂ) * z ^ (1 + 2 * T) := by rfl

/-- Evaluation of `foldTrinomialPoly` equals `foldTrinomial`. -/
theorem foldTrinomial_eq_aeval (T : ℕ) (a b : ℝ) (z : ℂ) :
    foldTrinomial T a b z = Polynomial.aeval z (foldTrinomialPoly T a b) := by
  rw [foldTrinomial_apply, foldTrinomialPoly_def, map_add, map_add, map_mul, map_mul,
    Polynomial.aeval_X, Polynomial.aeval_C, Polynomial.aeval_C, map_pow, map_pow,
    Polynomial.aeval_X, Complex.coe_algebraMap]

theorem foldTrinomial_zero_zero (T : ℕ) (z : ℂ) : foldTrinomial T 0 0 z = z := by simp
theorem foldTrinomial_zero (T : ℕ) (a b : ℝ) : foldTrinomial T a b 0 = 0 := by simp

/-- Exact derivative of `foldTrinomial T a b` at any `z : ℂ`. -/
theorem hasDerivAt_foldTrinomial (T : ℕ) (a b : ℝ) (z : ℂ) :
    HasDerivAt (foldTrinomial T a b)
      (1 + ((1 + T : ℕ) : ℂ) * (a : ℂ) * z ^ T +
        ((1 + 2 * T : ℕ) : ℂ) * (b : ℂ) * z ^ (2 * T)) z := by
  have d : HasDerivAt _ (1 + ((1 + T : ℕ) : ℂ) * (a : ℂ) * z ^ T +
      ((1 + 2 * T : ℕ) : ℂ) * (b : ℂ) * z ^ (2 * T)) z :=
    (((hasDerivAt_id z).add ((hasDerivAt_pow (1 + T) z).const_mul (a : ℂ))).add
      ((hasDerivAt_pow (1 + 2 * T) z).const_mul (b : ℂ))).congr_deriv
      (by rw [show 1 + T - 1 = T by omega, show 1 + 2 * T - 1 = 2 * T by omega]; ring)
  exact d.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by simp [foldTrinomial_apply])

theorem differentiable_foldTrinomial (T : ℕ) (a b : ℝ) :
    Differentiable ℂ (foldTrinomial T a b) := fun z ↦
  (hasDerivAt_foldTrinomial T a b z).differentiableAt

theorem continuous_foldTrinomial (T : ℕ) (a b : ℝ) :
    Continuous (foldTrinomial T a b) := (differentiable_foldTrinomial T a b).continuous

theorem deriv_foldTrinomial (T : ℕ) (a b : ℝ) (z : ℂ) :
    deriv (foldTrinomial T a b) z =
      1 + ((1 + T : ℕ) : ℂ) * (a : ℂ) * z ^ T +
        ((1 + 2 * T : ℕ) : ℂ) * (b : ℂ) * z ^ (2 * T) :=
  (hasDerivAt_foldTrinomial T a b z).deriv

theorem deriv_foldTrinomial_zero {T : ℕ} (hT : 1 ≤ T) (a b : ℝ) :
    deriv (foldTrinomial T a b) 0 = 1 := by
  rw [deriv_foldTrinomial, zero_pow (by omega), zero_pow (by omega)]; ring

/-- Every `foldTrinomial T a b` is `T`-fold symmetric. -/
theorem isFoldSymmetric_foldTrinomial (T : ℕ) (a b : ℝ) :
    IsFoldSymmetric T (foldTrinomial T a b) := by
  rw [isFoldSymmetric_iff]; intro z _ ζ hζ
  simp only [foldTrinomial_apply, mul_pow, pow_add, pow_one, mul_comm 2 T, pow_mul, hζ]; ring

theorem foldTrinomial_conj (T : ℕ) (a b : ℝ) (z : ℂ) :
    foldTrinomial T a b (starRingEnd ℂ z) = starRingEnd ℂ (foldTrinomial T a b z) := by
  simp [foldTrinomial_apply]

/-- Negating the first coefficient rotates `foldTrinomial` by `exp (π * I / T)` when `1 ≤ T`. -/
theorem foldTrinomial_neg_a {T : ℕ} (hT : 1 ≤ T) (a b : ℝ) (z : ℂ) :
    foldTrinomial T (-a) b (Complex.exp (Real.pi * Complex.I / (T : ℂ)) * z) =
      Complex.exp (Real.pi * Complex.I / (T : ℂ)) * foldTrinomial T a b z := by
  let ω : ℂ := Complex.exp (Real.pi * Complex.I / (T : ℂ))
  have hT0 : (T : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hωT : ω ^ T = -1 := by
    dsimp [ω]; rw [← Complex.exp_nat_mul, show (T : ℂ) * (Real.pi * Complex.I / (T : ℂ)) =
      Real.pi * Complex.I by field_simp [hT0], Complex.exp_pi_mul_I]
  have h1 : (ω * z) ^ (1 + T) = -(ω * z ^ (1 + T)) := by
    rw [mul_pow, pow_add ω 1 T, pow_one, hωT]; ring
  have h2 : (ω * z) ^ (1 + 2 * T) = ω * z ^ (1 + 2 * T) := by
    rw [mul_pow, pow_add ω 1 (2 * T), pow_one, mul_comm 2 T, pow_mul ω T 2, hωT]; ring
  rw [foldTrinomial_apply, h1, h2, foldTrinomial_apply]; push_cast; ring

/-- The family `𝒮^T` of normalized schlicht `T`-fold symmetric real trinomials. -/
def foldSchlichtTrinomialSet (T : ℕ) : Set (ℂ → ℂ) :=
  {F : ℂ → ℂ | ∃ a b : ℝ, F = foldTrinomial T a b ∧ Complex.IsSchlicht F}

theorem foldSchlichtTrinomialSet_def (T : ℕ) :
    foldSchlichtTrinomialSet T =
      {F : ℂ → ℂ | ∃ a b : ℝ, F = foldTrinomial T a b ∧ Complex.IsSchlicht F} := by rfl

@[simp, grind =] theorem mem_foldSchlichtTrinomialSet_iff {T : ℕ} {F : ℂ → ℂ} :
    F ∈ foldSchlichtTrinomialSet T ↔
      ∃ a b : ℝ, F = foldTrinomial T a b ∧ Complex.IsSchlicht F := by rfl

/-- The coefficient univalence domain `U_T ⊆ ℝ × ℝ` of `T`-fold symmetric real trinomials. -/
def univalenceDomain (T : ℕ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | Complex.IsSchlicht (foldTrinomial T p.1 p.2)}

theorem univalenceDomain_def (T : ℕ) :
    univalenceDomain T = {p : ℝ × ℝ | Complex.IsSchlicht (foldTrinomial T p.1 p.2)} := by rfl

@[simp, grind =] theorem mem_univalenceDomain_iff {T : ℕ} {p : ℝ × ℝ} :
    p ∈ univalenceDomain T ↔ Complex.IsSchlicht (foldTrinomial T p.1 p.2) := by rfl

theorem zero_mem_univalenceDomain (T : ℕ) : (0, 0) ∈ univalenceDomain T := by
  rw [mem_univalenceDomain_iff]
  exact Complex.isSchlicht_id.congr fun z _ ↦ by simp

theorem univalenceDomain_nonempty (T : ℕ) : (univalenceDomain T).Nonempty :=
  ⟨(0, 0), zero_mem_univalenceDomain T⟩

theorem foldTrinomial_zero_zero_mem_foldSchlichtTrinomialSet (T : ℕ) :
    foldTrinomial T 0 0 ∈ foldSchlichtTrinomialSet T :=
  ⟨0, 0, rfl, zero_mem_univalenceDomain T⟩

theorem foldSchlichtTrinomialSet_nonempty (T : ℕ) : (foldSchlichtTrinomialSet T).Nonempty :=
  ⟨foldTrinomial T 0 0, foldTrinomial_zero_zero_mem_foldSchlichtTrinomialSet T⟩

theorem foldSchlichtTrinomialSet_subset_isSchlicht {T : ℕ} {F : ℂ → ℂ}
    (hF : F ∈ foldSchlichtTrinomialSet T) : Complex.IsSchlicht F :=
  let ⟨_, _, _, hS⟩ := hF; hS

theorem foldSchlichtTrinomialSet_subset_isFoldSymmetric {T : ℕ} {F : ℂ → ℂ}
    (hF : F ∈ foldSchlichtTrinomialSet T) : IsFoldSymmetric T F := by
  rcases hF with ⟨a, b, rfl, _⟩; exact isFoldSymmetric_foldTrinomial T a b

private lemma neg_fst_mem_univalenceDomain_imp {T : ℕ} (hT : 1 ≤ T) {a b : ℝ}
    (hab : (a, b) ∈ univalenceDomain T) : (-a, b) ∈ univalenceDomain T := by
  rw [mem_univalenceDomain_iff] at hab ⊢
  refine Complex.isSchlicht_iff.mpr ⟨(differentiable_foldTrinomial T (-a) b).differentiableOn, ?_,
    foldTrinomial_zero T (-a) b, deriv_foldTrinomial_zero hT (-a) b⟩
  intro z₁ hz₁ z₂ hz₂ heq
  let ω : ℂ := Complex.exp (Real.pi * Complex.I / (T : ℂ))
  let ω' : ℂ := Complex.exp (-(Real.pi * Complex.I / (T : ℂ)))
  have hωω' : ω * ω' = 1 := by
    dsimp [ω, ω']; rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hnorm_ω' : ‖ω'‖ = 1 := by
    dsimp [ω']; rw [show -(Real.pi * Complex.I / (T : ℂ)) = ((-(Real.pi / T) : ℝ) : ℂ) *
      Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hz₁' : ω' * z₁ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, hnorm_ω', one_mul]; exact mem_ball_zero_iff.mp hz₁
  have hz₂' : ω' * z₂ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, hnorm_ω', one_mul]; exact mem_ball_zero_iff.mp hz₂
  have heq' : foldTrinomial T (-a) b (ω * (ω' * z₁)) = foldTrinomial T (-a) b (ω * (ω' * z₂)) := by
    simpa [← mul_assoc, hωω'] using heq
  rw [foldTrinomial_neg_a hT a b, foldTrinomial_neg_a hT a b] at heq'
  have hinj := hab.injOn hz₁' hz₂' (mul_left_cancel₀ (Complex.exp_ne_zero _) heq')
  exact mul_left_cancel₀ (Complex.exp_ne_zero _) hinj

/-- Symmetry of `univalenceDomain T` in the first coordinate when `1 ≤ T`. -/
theorem neg_fst_mem_univalenceDomain_iff {T : ℕ} (hT : 1 ≤ T) (a b : ℝ) :
    (-a, b) ∈ univalenceDomain T ↔ (a, b) ∈ univalenceDomain T :=
  ⟨fun h ↦ by simpa using neg_fst_mem_univalenceDomain_imp hT h,
   neg_fst_mem_univalenceDomain_imp hT⟩

/-- Equivalence between `foldSchlichtTrinomialSet T` and `univalenceDomain T`. -/
theorem mem_foldSchlichtTrinomialSet_iff_exists_mem_univalenceDomain {T : ℕ} {F : ℂ → ℂ} :
    F ∈ foldSchlichtTrinomialSet T ↔
      ∃ p ∈ univalenceDomain T, F = foldTrinomial T p.1 p.2 :=
  ⟨fun ⟨a, b, hF, hS⟩ ↦ ⟨(a, b), mem_univalenceDomain_iff.mpr (hF ▸ hS), hF⟩,
   fun ⟨p, hp, hF⟩ ↦ ⟨p.1, p.2, hF, hF ▸ hp⟩⟩

/-- Correspondence between `foldRealSchlichtPolyClass T 3` and `univalenceDomain T`. -/
theorem foldRealSchlichtPolyClass_three_iff (T : ℕ) {p : ℝ[X]} :
    p ∈ foldRealSchlichtPolyClass T 3 ↔
      ∃ a b : ℝ, p = foldTrinomialPoly T a b ∧ (a, b) ∈ univalenceDomain T := by
  rw [mem_foldRealSchlichtPolyClass_iff]; constructor
  · rintro ⟨⟨c, rfl⟩, hS⟩
    refine ⟨c 2, c 3, ?_, ?_⟩
    · rw [foldTrinomialPoly_def, show Finset.Icc 2 3 = {2, 3} by decide,
        Finset.sum_pair (by decide), mul_comm T 2]
      simp [add_assoc]
    · refine hS.congr fun z _ ↦ ?_
      rw [foldTrinomial_apply, show Finset.Icc 2 3 = {2, 3} by decide, Finset.sum_pair (by decide),
        mul_comm T 2]
      simp [Polynomial.aeval_def, add_assoc]
  · rintro ⟨a, b, rfl, hab⟩
    refine ⟨⟨fun j ↦ if j = 2 then a else if j = 3 then b else 0, ?_⟩, ?_⟩
    · rw [foldTrinomialPoly_def, show Finset.Icc 2 3 = {2, 3} by decide,
        Finset.sum_pair (by decide), mul_comm T 2]
      simp [add_assoc]
    · exact hab.congr fun z _ ↦ foldTrinomial_eq_aeval T a b z

/-- For `(a, b) ∈ univalenceDomain T`, the Koebe radius of `foldTrinomial T a b '' ball 0 1`
equals `Metric.infDist 0 (foldTrinomial T a b '' sphere 0 1)`. -/
theorem koebeRadius_foldTrinomial_eq_infDist_sphere {T : ℕ} {a b : ℝ}
    (hab : (a, b) ∈ univalenceDomain T) :
    Complex.koebeRadius (foldTrinomial T a b '' Metric.ball 0 1) =
      Metric.infDist 0 (foldTrinomial T a b '' Metric.sphere 0 1) := by
  have hS := mem_univalenceDomain_iff.mp hab
  exact Complex.koebeRadius_image_ball_eq_infDist_sphere
    (continuous_foldTrinomial T a b).continuousOn hS.differentiableOn hS.injOn hS.map_zero

/-- Dimensionless symmetry parameter `α = 1 / (1 + T)`. -/
noncomputable def foldAlpha (T : ℕ) : ℝ := 1 / (1 + (T : ℝ))

theorem foldAlpha_def (T : ℕ) : foldAlpha T = 1 / (1 + (T : ℝ)) := by rfl
theorem foldAlpha_pos (T : ℕ) : 0 < foldAlpha T := by rw [foldAlpha_def]; positivity

theorem foldAlpha_le_half {T : ℕ} (hT : 1 ≤ T) : foldAlpha T ≤ 1 / 2 := by
  rw [foldAlpha_def, one_div, one_div]
  exact inv_anti₀ two_pos (by linarith [show (1 : ℝ) ≤ T by exact_mod_cast hT])

theorem foldAlpha_lt_one {T : ℕ} (hT : 1 ≤ T) : foldAlpha T < 1 :=
  (foldAlpha_le_half hT).trans_lt (by norm_num)

theorem natCast_eq_inv_foldAlpha_sub_one (T : ℕ) : (T : ℝ) = 1 / foldAlpha T - 1 := by
  rw [foldAlpha_def, one_div_one_div]; ring

/-- First extremal coefficient `a₀(T)`. -/
noncomputable def extremalCoeffA (T : ℕ) : ℝ :=
  2 / (2 + 3 * (T : ℝ)) *
    (-(T : ℝ) + (2 + 2 * (T : ℝ)) * Real.cos (Real.pi * (T : ℝ) / (2 + 3 * (T : ℝ))))

theorem extremalCoeffA_def (T : ℕ) :
    extremalCoeffA T = 2 / (2 + 3 * (T : ℝ)) *
      (-(T : ℝ) + (2 + 2 * (T : ℝ)) * Real.cos (Real.pi * (T : ℝ) / (2 + 3 * (T : ℝ)))) := by rfl

/-- Second extremal coefficient `b₀(T)`. -/
noncomputable def extremalCoeffB (T : ℕ) : ℝ :=
  1 / (2 + 3 * (T : ℝ)) *
    (2 + (T : ℝ) - 2 * (T : ℝ) * Real.cos (Real.pi * (T : ℝ) / (2 + 3 * (T : ℝ))))

theorem extremalCoeffB_def (T : ℕ) :
    extremalCoeffB T = 1 / (2 + 3 * (T : ℝ)) *
      (2 + (T : ℝ) - 2 * (T : ℝ) * Real.cos (Real.pi * (T : ℝ) / (2 + 3 * (T : ℝ)))) := by rfl

/-- The extremal `T`-fold symmetric trinomial `B^{(T)}(z)`. -/
noncomputable def extremalTrinomial (T : ℕ) (z : ℂ) : ℂ :=
  foldTrinomial T (extremalCoeffA T) (extremalCoeffB T) z

theorem extremalTrinomial_def (T : ℕ) :
    extremalTrinomial T = foldTrinomial T (extremalCoeffA T) (extremalCoeffB T) := by rfl

@[simp, grind =] theorem extremalTrinomial_apply (T : ℕ) (z : ℂ) :
    extremalTrinomial T z = foldTrinomial T (extremalCoeffA T) (extremalCoeffB T) z := by rfl

/-- Exact Koebe radius `r_T = 4 cos²(π (1 + T) / (2 + 3T))` for `T`-fold symmetric trinomials. -/
noncomputable def trinomialKoebeRadius (T : ℕ) : ℝ :=
  4 * Real.cos (Real.pi * (1 + (T : ℝ)) / (2 + 3 * (T : ℝ))) ^ 2

theorem trinomialKoebeRadius_def (T : ℕ) :
    trinomialKoebeRadius T = 4 * Real.cos (Real.pi * (1 + (T : ℝ)) / (2 + 3 * (T : ℝ))) ^ 2 := by
  rfl

private lemma three_sub_foldAlpha (T : ℕ) :
    3 - foldAlpha T = (2 + 3 * (T : ℝ)) / (1 + (T : ℝ)) := by
  rw [foldAlpha_def]; field_simp [show (1 : ℝ) + T ≠ 0 by positivity]; ring

private lemma cos_pi_mul_T_eq_two_sin_sq_sub_one (T : ℕ) :
    Real.cos (Real.pi * (T : ℝ) / (2 + 3 * (T : ℝ))) =
      2 * Real.sin (Real.pi / (3 - foldAlpha T)) ^ 2 - 1 := by
  have h1 : Real.pi * (T : ℝ) / (2 + 3 * (T : ℝ)) =
      Real.pi - 2 * (Real.pi / (3 - foldAlpha T)) := by
    rw [three_sub_foldAlpha]
    field_simp [show (2 + 3 * (T : ℝ)) ≠ 0 by positivity, show (1 : ℝ) + T ≠ 0 by positivity]; ring
  rw [h1, Real.cos_pi_sub, Real.cos_two_mul]
  nlinarith [Real.sin_sq_add_cos_sq (Real.pi / (3 - foldAlpha T))]

/-- Representation of `trinomialKoebeRadius T` in terms of `α = foldAlpha T`. -/
theorem trinomialKoebeRadius_eq_alpha (T : ℕ) :
    trinomialKoebeRadius T = 4 * Real.cos (Real.pi / (3 - foldAlpha T)) ^ 2 := by
  rw [trinomialKoebeRadius_def, three_sub_foldAlpha]
  congr 3; field_simp [show (1 : ℝ) + T ≠ 0 by positivity]

/-- Cosine representation of `extremalCoeffA T` in terms of `α = foldAlpha T`. -/
theorem extremalCoeffA_eq_alpha_cos (T : ℕ) :
    extremalCoeffA T = -(2 - 2 * foldAlpha T) / (3 - foldAlpha T) +
      4 / (3 - foldAlpha T) * Real.cos (Real.pi * (1 - foldAlpha T) / (3 - foldAlpha T)) := by
  rw [extremalCoeffA_def, three_sub_foldAlpha, foldAlpha_def]
  have h1T : (1 : ℝ) + T ≠ 0 := by positivity
  have h23 : (2 : ℝ) + 3 * T ≠ 0 := by positivity
  rw [show Real.pi * (1 - 1 / (1 + (T : ℝ))) / ((2 + 3 * (T : ℝ)) / (1 + (T : ℝ))) =
    Real.pi * (T : ℝ) / (2 + 3 * (T : ℝ)) by field_simp [h1T, h23]; ring]
  field_simp [h1T, h23]; ring

/-- Squared-sine representation of `extremalCoeffA T` in terms of `α = foldAlpha T`. -/
theorem extremalCoeffA_eq_alpha_sin_sq (T : ℕ) :
    extremalCoeffA T = -2 + 8 / (3 - foldAlpha T) *
      Real.sin (Real.pi / (3 - foldAlpha T)) ^ 2 := by
  rw [extremalCoeffA_def, cos_pi_mul_T_eq_two_sin_sq_sub_one, three_sub_foldAlpha]
  field_simp [show (1 : ℝ) + T ≠ 0 by positivity, show (2 : ℝ) + 3 * T ≠ 0 by positivity]; ring

/-- Cosine representation of `extremalCoeffB T` in terms of `α = foldAlpha T`. -/
theorem extremalCoeffB_eq_alpha_cos (T : ℕ) :
    extremalCoeffB T = (1 + foldAlpha T) / (3 - foldAlpha T) -
      (2 - 2 * foldAlpha T) / (3 - foldAlpha T) *
        Real.cos (Real.pi * (1 - foldAlpha T) / (3 - foldAlpha T)) := by
  rw [extremalCoeffB_def, three_sub_foldAlpha, foldAlpha_def]
  have h1T : (1 : ℝ) + T ≠ 0 := by positivity
  have h23 : (2 : ℝ) + 3 * T ≠ 0 := by positivity
  rw [show Real.pi * (1 - 1 / (1 + (T : ℝ))) / ((2 + 3 * (T : ℝ)) / (1 + (T : ℝ))) =
    Real.pi * (T : ℝ) / (2 + 3 * (T : ℝ)) by field_simp [h1T, h23]; ring]
  field_simp [h1T, h23]; ring

/-- Squared-sine representation of `extremalCoeffB T` in terms of `α = foldAlpha T`. -/
theorem extremalCoeffB_eq_alpha_sin_sq (T : ℕ) :
    extremalCoeffB T = 1 - 4 * (1 - foldAlpha T) / (3 - foldAlpha T) *
      Real.sin (Real.pi / (3 - foldAlpha T)) ^ 2 := by
  rw [extremalCoeffB_def, cos_pi_mul_T_eq_two_sin_sq_sub_one, three_sub_foldAlpha, foldAlpha_def]
  field_simp [show (1 : ℝ) + T ≠ 0 by positivity, show (2 : ℝ) + 3 * T ≠ 0 by positivity]; ring

/-- Identity `1 - extremalCoeffA T + extremalCoeffB T = trinomialKoebeRadius T`. -/
theorem one_sub_extremalCoeffA_add_extremalCoeffB (T : ℕ) :
    1 - extremalCoeffA T + extremalCoeffB T = trinomialKoebeRadius T := by
  rw [extremalCoeffA_eq_alpha_sin_sq, extremalCoeffB_eq_alpha_sin_sq, trinomialKoebeRadius_eq_alpha]
  have h3a : 3 - foldAlpha T ≠ 0 := by rw [three_sub_foldAlpha]; positivity
  have hsc : Real.cos (Real.pi / (3 - foldAlpha T)) ^ 2 =
      1 - Real.sin (Real.pi / (3 - foldAlpha T)) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (Real.pi / (3 - foldAlpha T))]
  rw [hsc]; field_simp [h3a]; ring

/-- For `1 ≤ T`, `0 < trinomialKoebeRadius T`. -/
theorem trinomialKoebeRadius_pos {T : ℕ} (hT : 1 ≤ T) : 0 < trinomialKoebeRadius T := by
  rw [trinomialKoebeRadius_def]
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hpos : 0 < Real.pi * (1 + (T : ℝ)) / (2 + 3 * (T : ℝ)) := by positivity
  exact mul_pos (by norm_num) (sq_pos_of_pos (Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos, hpos],
      by rw [div_lt_div_iff₀ (by positivity) two_pos]; nlinarith [Real.pi_pos]⟩))

/-- At `T = 1`, `trinomialKoebeRadius 1 = 1 / 4 / Real.cos (Real.pi / 5) ^ 2`. -/
theorem trinomialKoebeRadius_one :
    trinomialKoebeRadius 1 = 1 / 4 / Real.cos (Real.pi / 5) ^ 2 := by
  rw [trinomialKoebeRadius_def, show Real.pi * (1 + ((1 : ℕ) : ℝ)) / (2 + 3 * ((1 : ℕ) : ℝ)) =
    2 * (Real.pi / 5) by norm_num; ring]
  have hsin5 : Real.sin (Real.pi / 5) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).ne'
  have hcos5 : Real.cos (Real.pi / 5) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).ne'
  have hid : Real.sin (2 * (2 * (Real.pi / 5))) = Real.sin (Real.pi / 5) := by
    rw [show 2 * (2 * (Real.pi / 5)) = Real.pi - Real.pi / 5 by ring, Real.sin_pi_sub]
  rw [Real.sin_two_mul, Real.sin_two_mul] at hid
  have hprod : 4 * Real.cos (Real.pi / 5) * Real.cos (2 * (Real.pi / 5)) = 1 :=
    mul_left_cancel₀ hsin5 (by linarith)
  have hsq : 16 * Real.cos (Real.pi / 5) ^ 2 * Real.cos (2 * (Real.pi / 5)) ^ 2 = 1 := by
    linear_combination (4 * Real.cos (Real.pi / 5) * Real.cos (2 * (Real.pi / 5)) + 1) * hprod
  rw [show 2 * (Real.pi / 5) = 2 * Real.pi / 5 by ring] at hsq
  field_simp [hcos5]; linarith

/-- At `T = 2`, `trinomialKoebeRadius 2 = 1 / 2 / Real.cos (Real.pi / 8) ^ 2`. -/
theorem trinomialKoebeRadius_two :
    trinomialKoebeRadius 2 = 1 / 2 / Real.cos (Real.pi / 8) ^ 2 := by
  rw [trinomialKoebeRadius_def, show Real.pi * (1 + ((2 : ℕ) : ℝ)) / (2 + 3 * ((2 : ℕ) : ℝ)) =
    Real.pi / 2 - Real.pi / 8 by norm_num; ring, Real.cos_pi_div_two_sub]
  have hcos8 : Real.cos (Real.pi / 8) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).ne'
  have hdbl : 2 * Real.sin (Real.pi / 8) * Real.cos (Real.pi / 8) = Real.sqrt 2 / 2 := by
    rw [← Real.sin_two_mul, show 2 * (Real.pi / 8) = Real.pi / 4 by ring, Real.sin_pi_div_four]
  have hsq : 4 * Real.sin (Real.pi / 8) ^ 2 * Real.cos (Real.pi / 8) ^ 2 = 1 / 2 := by
    have h := congrArg (· ^ 2) hdbl; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp [hcos8]; linarith

/-- Evaluation of `foldTrinomial T a b` in the main direction `exp (π * I / T)` (`1 ≤ T`). -/
theorem foldTrinomial_exp_pi_div_mul_I {T : ℕ} (hT : 1 ≤ T) (a b : ℝ) :
    foldTrinomial T a b (Complex.exp (Real.pi * Complex.I / (T : ℂ))) =
      Complex.exp (Real.pi * Complex.I / (T : ℂ)) * ((1 - a + b : ℝ) : ℂ) := by
  have h := foldTrinomial_neg_a hT (-a) b 1
  simpa [foldTrinomial_apply, mul_one, sub_eq_add_neg, add_assoc] using h

/-- Norm of `extremalTrinomial T` at `exp (π * I / T)` equals `trinomialKoebeRadius T` (`1 ≤ T`).
-/
theorem norm_extremalTrinomial_exp_pi_div {T : ℕ} (hT : 1 ≤ T) :
    ‖extremalTrinomial T (Complex.exp (Real.pi * Complex.I / (T : ℂ)))‖ =
      trinomialKoebeRadius T := by
  rw [extremalTrinomial_apply, foldTrinomial_exp_pi_div_mul_I hT, norm_mul,
    show Real.pi * Complex.I / (T : ℂ) = ((Real.pi / T : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    one_sub_extremalCoeffA_add_extremalCoeffB, abs_of_pos (trinomialKoebeRadius_pos hT)]

/-- For `1 ≤ T`, `foldExtremalPolyBT T 3` equals
`foldTrinomialPoly T (extremalCoeffA T) (extremalCoeffB T)`. -/
theorem foldExtremalPolyBT_three {T : ℕ} (hT : 1 ≤ T) :
    foldExtremalPolyBT T 3 = foldTrinomialPoly T (extremalCoeffA T) (extremalCoeffB T) := by
  rw [foldExtremalPolyBT_def, foldTrinomialPoly_def, show Finset.Icc 2 3 = {2, 3} by decide,
    Finset.sum_pair (by decide), show 1 + (2 - 1) * T = 1 + T by omega,
    show 1 + (3 - 1) * T = 1 + 2 * T by omega, ← add_assoc]
  let φ : ℝ := Real.pi / (3 * (T : ℝ) + 2)
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hsinφ : Real.sin φ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos (by positivity))
    (div_lt_self Real.pi_pos (by linarith))).ne'
  have hsin2φ : Real.sin (2 * φ) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by
    rw [show 2 * φ = 2 * Real.pi / (3 * (T : ℝ) + 2) by dsimp [φ]; ring,
      div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos])).ne'
  have hsinTφ : Real.sin ((T : ℝ) * φ) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by
    rw [show (T : ℝ) * φ = (T : ℝ) * Real.pi / (3 * (T : ℝ) + 2) by dsimp [φ]; ring,
      div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos])).ne'
  have hcosTφ : Real.cos ((T : ℝ) * φ) ≠ 0 := (Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos, show (0 : ℝ) < (T : ℝ) * φ by positivity], by
      rw [show (T : ℝ) * φ = (T : ℝ) * Real.pi / (3 * (T : ℝ) + 2) by dsimp [φ]; ring,
        div_lt_div_iff₀ (by positivity) two_pos]; nlinarith [Real.pi_pos]⟩).ne'
  have hsin2Tφ : Real.sin (2 * (T : ℝ) * φ) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by
    rw [show 2 * (T : ℝ) * φ = 2 * (T : ℝ) * Real.pi / (3 * (T : ℝ) + 2) by dsimp [φ]; ring,
      div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos])).ne'
  have hg2 : foldExtremalGamma T 3 2 = Real.sin (2 * φ) / Real.sin ((T : ℝ) * φ) := by
    rw [foldExtremalGamma_eq_sin_div hT (by omega) (by omega),
      show Finset.Ico 1 2 = {1} by decide, Finset.prod_singleton]
    have h3T : (3 : ℝ) + 2 / (T : ℝ) ≠ 0 := by positivity
    push_cast
    rw [show Real.pi * (1 + 2 / (T : ℝ) - 1) / (3 + 2 / (T : ℝ)) = 2 * φ by
          dsimp [φ]; field_simp [hT_pos.ne', h3T]; ring,
      show Real.pi * 1 / (3 + 2 / (T : ℝ)) = (T : ℝ) * φ by
        dsimp [φ]; field_simp [hT_pos.ne', h3T]]
  have hg3 : foldExtremalGamma T 3 3 = (Real.sin (2 * φ) / Real.sin ((T : ℝ) * φ)) *
      (Real.sin (((T : ℝ) + 2) * φ) / Real.sin (2 * (T : ℝ) * φ)) := by
    rw [foldExtremalGamma_eq_sin_div hT (by omega) (by omega),
      show Finset.Ico 1 3 = {1, 2} by decide, Finset.prod_pair (by decide)]
    have h3T : (3 : ℝ) + 2 / (T : ℝ) ≠ 0 := by positivity
    push_cast
    rw [show Real.pi * (1 + 2 / (T : ℝ) - 1) / (3 + 2 / (T : ℝ)) = 2 * φ by
          dsimp [φ]; field_simp [hT_pos.ne', h3T]; ring,
      show Real.pi * 1 / (3 + 2 / (T : ℝ)) = (T : ℝ) * φ by
        dsimp [φ]; field_simp [hT_pos.ne', h3T],
      show Real.pi * (2 + 2 / (T : ℝ) - 1) / (3 + 2 / (T : ℝ)) = ((T : ℝ) + 2) * φ by
        dsimp [φ]; field_simp [hT_pos.ne', h3T]; ring,
      show Real.pi * 2 / (3 + 2 / (T : ℝ)) = 2 * (T : ℝ) * φ by
        dsimp [φ]; field_simp [hT_pos.ne', h3T]]
  have hsin3T2 : Real.sin (((3 * T : ℕ) : ℝ) * φ) = Real.sin (2 * φ) ∧
      Real.sin ((((3 * T : ℕ) : ℝ) + 2) * φ) = 0 := by
    push_cast
    exact ⟨by rw [show (3 * (T : ℝ)) * φ = Real.pi - 2 * φ by dsimp [φ]; field_simp; ring,
      Real.sin_pi_sub], by rw [show (3 * (T : ℝ) + 2) * φ = Real.pi by dsimp [φ]; field_simp,
      Real.sin_pi]⟩
  have hsin2T2 : Real.sin ((((T * (3 - 2 + 1) : ℕ) : ℝ) + 2) * φ) = Real.sin ((T : ℝ) * φ) := by
    rw [show T * (3 - 2 + 1) = 2 * T by omega]; push_cast
    rw [show (2 * (T : ℝ) + 2) * φ = Real.pi - (T : ℝ) * φ by dsimp [φ]; field_simp; ring,
      Real.sin_pi_sub]
  have hsinT2 : Real.sin ((((T * (3 - 3 + 1) : ℕ) : ℝ) + 2) * φ) = Real.sin (2 * (T : ℝ) * φ) := by
    rw [show T * (3 - 3 + 1) = T by omega]
    rw [show ((T : ℝ) + 2) * φ = Real.pi - 2 * (T : ℝ) * φ by dsimp [φ]; field_simp; ring,
      Real.sin_pi_sub]
  have h2sin_T : Real.sin (2 * (T : ℝ) * φ) =
      2 * Real.sin ((T : ℝ) * φ) * Real.cos ((T : ℝ) * φ) := by
    rw [show 2 * (T : ℝ) * φ = 2 * ((T : ℝ) * φ) by ring, Real.sin_two_mul]
  have h3T2 : (2 : ℝ) + 3 * T ≠ 0 := by positivity
  have hsin_pow : 2 * Real.sin φ ^ 3 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 3 hsinφ)
  have hA : foldExtremalBeta T 3 2 * foldExtremalGamma T 3 2 = extremalCoeffA T := by
    rw [foldExtremalBeta_def]
    have harg : Real.pi / ((T : ℝ) * (3 : ℕ) + 2) = φ := by dsimp [φ]; ring
    have h3 : T * 3 = 3 * T := mul_comm T 3
    rw [harg, h3, derivative_U_eval_cos hsinφ, derivative_U_eval_cos hsinφ, hg2, hsin3T2.1,
      hsin3T2.2, hsin2T2,
      show ((T * (3 - 2 + 1) : ℕ) : ℝ) = 2 * (T : ℝ) by
        rw [show T * (3 - 2 + 1) = 2 * T by omega]; push_cast; ring,
      h2sin_T, extremalCoeffA_def,
      show Real.pi * (T : ℝ) / (2 + 3 * (T : ℝ)) = (T : ℝ) * φ by dsimp [φ]; ring]
    push_cast; field_simp [hsin_pow, hsin2φ, hsinTφ, hcosTφ, h3T2]; ring
  have hB : foldExtremalBeta T 3 3 * foldExtremalGamma T 3 3 = extremalCoeffB T := by
    rw [foldExtremalBeta_def]
    have harg : Real.pi / ((T : ℝ) * (3 : ℕ) + 2) = φ := by dsimp [φ]; ring
    have h3 : T * 3 = 3 * T := mul_comm T 3
    rw [harg, h3, derivative_U_eval_cos hsinφ, derivative_U_eval_cos hsinφ, hg3, hsin3T2.1,
      hsin3T2.2, hsinT2,
      show ((T * (3 - 3 + 1) : ℕ) : ℝ) = (T : ℝ) by rw [show T * (3 - 3 + 1) = T by omega],
      show ((T : ℝ) + 2) * φ = Real.pi - 2 * (T : ℝ) * φ by dsimp [φ]; field_simp; ring,
      Real.sin_pi_sub, h2sin_T, extremalCoeffB_def,
      show Real.pi * (T : ℝ) / (2 + 3 * (T : ℝ)) = (T : ℝ) * φ by dsimp [φ]; ring]
    push_cast; field_simp [hsin_pow, hsin2φ, hsinTφ, hcosTφ, hsin2Tφ, h3T2]; ring
  rw [hA, hB]

private lemma deriv_U_pi_div_six :
    (Polynomial.Chebyshev.U ℝ 2).derivative.eval (Real.cos (Real.pi / 6)) = 4 * Real.sqrt 3 ∧
      (Polynomial.Chebyshev.U ℝ 4).derivative.eval (Real.cos (Real.pi / 6)) = 12 * Real.sqrt 3 ∧
      (Polynomial.Chebyshev.U ℝ 6).derivative.eval (Real.cos (Real.pi / 6)) = 12 * Real.sqrt 3 := by
  have hsin : Real.sin (Real.pi / 6) ≠ 0 := by rw [Real.sin_pi_div_six]; norm_num
  have h2 := derivative_U_eval_cos (k := 2) hsin
  have h4 := derivative_U_eval_cos (k := 4) hsin
  have h6 := derivative_U_eval_cos (k := 6) hsin
  have hs1 : Real.sin (((2 : ℕ) : ℝ) * (Real.pi / 6)) = Real.sqrt 3 / 2 := by
    rw [show ((2 : ℕ) : ℝ) * (Real.pi / 6) = Real.pi / 3 by norm_num; ring, Real.sin_pi_div_three]
  have hs2 : Real.sin ((((2 : ℕ) : ℝ) + 2) * (Real.pi / 6)) = Real.sqrt 3 / 2 := by
    rw [show (((2 : ℕ) : ℝ) + 2) * (Real.pi / 6) = Real.pi - Real.pi / 3 by norm_num; ring,
      Real.sin_pi_sub, Real.sin_pi_div_three]
  have hs3 : Real.sin (((4 : ℕ) : ℝ) * (Real.pi / 6)) = Real.sqrt 3 / 2 := by
    rw [show ((4 : ℕ) : ℝ) * (Real.pi / 6) = Real.pi - Real.pi / 3 by norm_num; ring,
      Real.sin_pi_sub, Real.sin_pi_div_three]
  have hs4 : Real.sin ((((4 : ℕ) : ℝ) + 2) * (Real.pi / 6)) = 0 := by
    rw [show (((4 : ℕ) : ℝ) + 2) * (Real.pi / 6) = Real.pi by norm_num; ring, Real.sin_pi]
  have hs5 : Real.sin (((6 : ℕ) : ℝ) * (Real.pi / 6)) = 0 := by
    rw [show ((6 : ℕ) : ℝ) * (Real.pi / 6) = Real.pi by norm_num; ring, Real.sin_pi]
  have hs6 : Real.sin ((((6 : ℕ) : ℝ) + 2) * (Real.pi / 6)) = -(Real.sqrt 3 / 2) := by
    rw [show (((6 : ℕ) : ℝ) + 2) * (Real.pi / 6) = Real.pi / 3 + Real.pi by norm_num; ring,
      Real.sin_add_pi, Real.sin_pi_div_three]
  refine ⟨?_, ?_, ?_⟩
  · change (Polynomial.Chebyshev.U ℝ ((2 : ℕ) : ℤ)).derivative.eval (Real.cos (Real.pi / 6)) = _
    rw [h2, hs1, hs2, Real.sin_pi_div_six]; norm_num; ring
  · change (Polynomial.Chebyshev.U ℝ ((4 : ℕ) : ℤ)).derivative.eval (Real.cos (Real.pi / 6)) = _
    rw [h4, hs3, hs4, Real.sin_pi_div_six]; norm_num; ring
  · change (Polynomial.Chebyshev.U ℝ ((6 : ℕ) : ℤ)).derivative.eval (Real.cos (Real.pi / 6)) = _
    rw [h6, hs5, hs6, Real.sin_pi_div_six]; norm_num; ring

/-- At `T = 2`, the literal `cos (π / (2 + 2T))` display for `a₀` differs from `extremalCoeffA 2`.
-/
theorem extremalCoeffA_two_ne_literal_two_add_two_T :
    extremalCoeffA 2 ≠
      ((Polynomial.Chebyshev.U ℝ ((2 * 2 : ℕ) : ℤ)).derivative.eval
          (Real.cos (Real.pi / (2 + 2 * 2))) /
        (Polynomial.Chebyshev.U ℝ ((3 * 2 : ℕ) : ℤ)).derivative.eval
          (Real.cos (Real.pi / (2 + 2 * 2)))) *
        (Real.sin (2 * Real.pi / (2 + 3 * 2)) / Real.sin (Real.pi * 2 / (2 + 3 * 2))) := by
  have hU := deriv_U_pi_div_six
  have hrhs : ((Polynomial.Chebyshev.U ℝ ((2 * 2 : ℕ) : ℤ)).derivative.eval
        (Real.cos (Real.pi / (2 + 2 * 2))) /
      (Polynomial.Chebyshev.U ℝ ((3 * 2 : ℕ) : ℤ)).derivative.eval
        (Real.cos (Real.pi / (2 + 2 * 2)))) *
      (Real.sin (2 * Real.pi / (2 + 3 * 2)) / Real.sin (Real.pi * 2 / (2 + 3 * 2))) = 1 := by
    rw [show (2 + 2 * 2 : ℝ) = 6 by norm_num, show (2 + 3 * 2 : ℝ) = 8 by norm_num,
      show 2 * Real.pi / 8 = Real.pi / 4 by ring, show Real.pi * 2 / 8 = Real.pi / 4 by ring]
    change ((Polynomial.Chebyshev.U ℝ 4).derivative.eval (Real.cos (Real.pi / 6)) /
        (Polynomial.Chebyshev.U ℝ 6).derivative.eval (Real.cos (Real.pi / 6))) *
        (Real.sin (Real.pi / 4) / Real.sin (Real.pi / 4)) = 1
    rw [hU.2.1, hU.2.2, div_self (by positivity),
      div_self (by rw [Real.sin_pi_div_four]; positivity), mul_one]
  rw [hrhs, extremalCoeffA_def,
    show Real.pi * ((2 : ℕ) : ℝ) / (2 + 3 * ((2 : ℕ) : ℝ)) = Real.pi / 4 by norm_num; ring,
    Real.cos_pi_div_four]
  have hlt : Real.sqrt 2 < 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  norm_num; linarith

/-- At `T = 2`, the literal `cos (π / (2 + 2T))` display for `b₀` differs from `extremalCoeffB 2`.
-/
theorem extremalCoeffB_two_ne_literal_two_add_two_T :
    extremalCoeffB 2 ≠
      ((Polynomial.Chebyshev.U ℝ (2 : ℤ)).derivative.eval (Real.cos (Real.pi / (2 + 2 * 2))) /
        (Polynomial.Chebyshev.U ℝ ((3 * 2 : ℕ) : ℤ)).derivative.eval
          (Real.cos (Real.pi / (2 + 2 * 2)))) *
        ((Real.sin (2 * Real.pi / (2 + 3 * 2)) * Real.sin ((2 + 2) * Real.pi / (2 + 3 * 2))) /
          (Real.sin (Real.pi * 2 / (2 + 3 * 2)) * Real.sin (2 * Real.pi * 2 / (2 + 3 * 2)))) := by
  have hU := deriv_U_pi_div_six
  have hrhs : ((Polynomial.Chebyshev.U ℝ (2 : ℤ)).derivative.eval
        (Real.cos (Real.pi / (2 + 2 * 2))) /
      (Polynomial.Chebyshev.U ℝ ((3 * 2 : ℕ) : ℤ)).derivative.eval
        (Real.cos (Real.pi / (2 + 2 * 2)))) *
      ((Real.sin (2 * Real.pi / (2 + 3 * 2)) * Real.sin ((2 + 2) * Real.pi / (2 + 3 * 2))) /
        (Real.sin (Real.pi * 2 / (2 + 3 * 2)) * Real.sin (2 * Real.pi * 2 / (2 + 3 * 2)))) =
      1 / 3 := by
    rw [show (2 + 2 * 2 : ℝ) = 6 by norm_num, show (2 + 3 * 2 : ℝ) = 8 by norm_num,
      show 2 * Real.pi / 8 = Real.pi / 4 by ring, show Real.pi * 2 / 8 = Real.pi / 4 by ring,
      show (2 + 2 : ℝ) * Real.pi / 8 = Real.pi / 2 by ring,
      show 2 * Real.pi * 2 / 8 = Real.pi / 2 by ring]
    change ((Polynomial.Chebyshev.U ℝ 2).derivative.eval (Real.cos (Real.pi / 6)) /
        (Polynomial.Chebyshev.U ℝ 6).derivative.eval (Real.cos (Real.pi / 6))) *
        ((Real.sin (Real.pi / 4) * Real.sin (Real.pi / 2)) /
          (Real.sin (Real.pi / 4) * Real.sin (Real.pi / 2))) = 1 / 3
    rw [hU.1, hU.2.2, Real.sin_pi_div_four, Real.sin_pi_div_two]
    field_simp [show Real.sqrt 3 ≠ 0 by positivity, show Real.sqrt 2 ≠ 0 by positivity]; norm_num
  rw [hrhs, extremalCoeffB_def,
    show Real.pi * ((2 : ℕ) : ℝ) / (2 + 3 * ((2 : ℕ) : ℝ)) = Real.pi / 4 by norm_num; ring,
    Real.cos_pi_div_four]
  intro heq
  have hsq : Real.sqrt 2 = 2 / 3 := by norm_num at heq; linarith
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [hsq] at hsq2; norm_num at hsq2

/-! ### Section 4: Boundary Curves of `U_T` and Generalized Suffridge Trinomial -/

/-- `T`-parameterized boundary curve `\tilde{A}(t)` on `(0, π / (2 + 2T)]`. -/
noncomputable def tildeCurveA (T : ℕ) (t : ℝ) : ℝ :=
  (2 * (T : ℝ) * Real.sin ((2 + 2 * (T : ℝ)) * t) -
      (2 + 2 * (T : ℝ)) * Real.sin (2 * (T : ℝ) * t)) /
    ((T : ℝ) * Real.sin ((2 + 3 * (T : ℝ)) * t) - (2 + 3 * (T : ℝ)) * Real.sin ((T : ℝ) * t))

/-- `T`-parameterized boundary curve `\tilde{B}(t)` on `(0, π / (2 + 2T)]`. -/
noncomputable def tildeCurveB (T : ℕ) (t : ℝ) : ℝ :=
  ((T : ℝ) * Real.sin ((2 + (T : ℝ)) * t) - (2 + (T : ℝ)) * Real.sin ((T : ℝ) * t)) /
    ((T : ℝ) * Real.sin ((2 + 3 * (T : ℝ)) * t) - (2 + 3 * (T : ℝ)) * Real.sin ((T : ℝ) * t))

/-- Continuous extension of `\tilde{A}(t)` at `t = 0`. -/
noncomputable def tildeCurveACont (T : ℕ) (t : ℝ) : ℝ :=
  if t = 0 then 4 / (2 + 3 * (T : ℝ)) else tildeCurveA T t

/-- Continuous extension of `\tilde{B}(t)` at `t = 0`. -/
noncomputable def tildeCurveBCont (T : ℕ) (t : ℝ) : ℝ :=
  if t = 0 then (2 + (T : ℝ)) / ((1 + 2 * (T : ℝ)) * (2 + 3 * (T : ℝ))) else tildeCurveB T t

theorem tildeCurveA_def (T : ℕ) (t : ℝ) :
    tildeCurveA T t =
      (2 * (T : ℝ) * Real.sin ((2 + 2 * (T : ℝ)) * t) -
          (2 + 2 * (T : ℝ)) * Real.sin (2 * (T : ℝ) * t)) /
        ((T : ℝ) * Real.sin ((2 + 3 * (T : ℝ)) * t) -
          (2 + 3 * (T : ℝ)) * Real.sin ((T : ℝ) * t)) := by rfl

theorem tildeCurveB_def (T : ℕ) (t : ℝ) :
    tildeCurveB T t =
      ((T : ℝ) * Real.sin ((2 + (T : ℝ)) * t) - (2 + (T : ℝ)) * Real.sin ((T : ℝ) * t)) /
        ((T : ℝ) * Real.sin ((2 + 3 * (T : ℝ)) * t) -
          (2 + 3 * (T : ℝ)) * Real.sin ((T : ℝ) * t)) := by rfl

theorem tildeCurveACont_def (T : ℕ) (t : ℝ) :
    tildeCurveACont T t = if t = 0 then 4 / (2 + 3 * (T : ℝ)) else tildeCurveA T t := by rfl

theorem tildeCurveBCont_def (T : ℕ) (t : ℝ) :
    tildeCurveBCont T t =
      if t = 0 then (2 + (T : ℝ)) / ((1 + 2 * (T : ℝ)) * (2 + 3 * (T : ℝ)))
      else tildeCurveB T t := by rfl

/-- Numerator `U(α, t)` of the `α`-parameterized curve `A(α, t) = U(α, t) / W(α, t)`. -/
noncomputable def curveU (α t : ℝ) : ℝ :=
  2 * Real.sin (2 * (1 - α) * t) - 2 * (1 - α) * Real.sin (2 * t)

/-- Numerator `V(α, t)` of the `α`-parameterized curve `B(α, t) = V(α, t) / W(α, t)`. -/
noncomputable def curveV (α t : ℝ) : ℝ :=
  (1 + α) * Real.sin ((1 - α) * t) - (1 - α) * Real.sin ((1 + α) * t)

/-- Common denominator `W(α, t)` of the `α`-parameterized boundary curve `Γ₃⁺`. -/
noncomputable def curveW (α t : ℝ) : ℝ :=
  (3 - α) * Real.sin ((1 - α) * t) - (1 - α) * Real.sin ((3 - α) * t)

/-- First `α`-parameterized coordinate `A(α, t) = U(α, t) / W(α, t)` on `Γ₃⁺`. -/
noncomputable def curveA (α t : ℝ) : ℝ := curveU α t / curveW α t
/-- Second `α`-parameterized coordinate `B(α, t) = V(α, t) / W(α, t)` on `Γ₃⁺`. -/
noncomputable def curveB (α t : ℝ) : ℝ := curveV α t / curveW α t

/-- Continuous extension of `A(α, t)` to `t = 0` with value `4α / (3 - α)`. -/
noncomputable def curveACont (α t : ℝ) : ℝ := if t = 0 then 4 * α / (3 - α) else curveA α t
/-- Continuous extension of `B(α, t)` to `t = 0` with value `(4α / (3 - α) - α) / (2 - α)`. -/
noncomputable def curveBCont (α t : ℝ) : ℝ :=
  if t = 0 then (4 * α / (3 - α) - α) / (2 - α) else curveB α t

theorem curveU_def (α t : ℝ) :
    curveU α t = 2 * Real.sin (2 * (1 - α) * t) - 2 * (1 - α) * Real.sin (2 * t) := by rfl
theorem curveV_def (α t : ℝ) :
    curveV α t = (1 + α) * Real.sin ((1 - α) * t) - (1 - α) * Real.sin ((1 + α) * t) := by rfl
theorem curveW_def (α t : ℝ) :
    curveW α t = (3 - α) * Real.sin ((1 - α) * t) - (1 - α) * Real.sin ((3 - α) * t) := by rfl
theorem curveA_def (α t : ℝ) : curveA α t = curveU α t / curveW α t := by rfl
theorem curveB_def (α t : ℝ) : curveB α t = curveV α t / curveW α t := by rfl
theorem curveACont_def (α t : ℝ) :
    curveACont α t = if t = 0 then 4 * α / (3 - α) else curveA α t := by rfl
theorem curveBCont_def (α t : ℝ) :
    curveBCont α t = if t = 0 then (4 * α / (3 - α) - α) / (2 - α) else curveB α t := by rfl

/-- Equivalence `tildeCurveA T (foldAlpha T * t) = curveA (foldAlpha T) t`. -/
theorem tildeCurveA_eq_curveA (T : ℕ) (t : ℝ) :
    tildeCurveA T (foldAlpha T * t) = curveA (foldAlpha T) t := by
  rw [tildeCurveA, curveA_def, curveU_def, curveW_def, foldAlpha_def]
  have h1T : (1 : ℝ) + T ≠ 0 := by positivity
  rw [show (2 + 2 * (T : ℝ)) * (1 / (1 + (T : ℝ)) * t) = 2 * t by field_simp [h1T],
    show 2 * (T : ℝ) * (1 / (1 + (T : ℝ)) * t) = 2 * (1 - 1 / (1 + (T : ℝ))) * t by
      field_simp [h1T]; ring,
    show (2 + 3 * (T : ℝ)) * (1 / (1 + (T : ℝ)) * t) = (3 - 1 / (1 + (T : ℝ))) * t by
      field_simp [h1T]; ring,
    show (T : ℝ) * (1 / (1 + (T : ℝ)) * t) = (1 - 1 / (1 + (T : ℝ))) * t by
      field_simp [h1T]; ring]
  have hnum : 2 * (T : ℝ) * Real.sin (2 * t) - (2 + 2 * (T : ℝ)) *
        Real.sin (2 * (1 - 1 / (1 + (T : ℝ))) * t) =
      -(1 + (T : ℝ)) * (2 * Real.sin (2 * (1 - 1 / (1 + (T : ℝ))) * t) -
        2 * (1 - 1 / (1 + (T : ℝ))) * Real.sin (2 * t)) := by field_simp [h1T]; ring
  have hden : (T : ℝ) * Real.sin ((3 - 1 / (1 + (T : ℝ))) * t) -
        (2 + 3 * (T : ℝ)) * Real.sin ((1 - 1 / (1 + (T : ℝ))) * t) =
      -(1 + (T : ℝ)) * ((3 - 1 / (1 + (T : ℝ))) * Real.sin ((1 - 1 / (1 + (T : ℝ))) * t) -
        (1 - 1 / (1 + (T : ℝ))) * Real.sin ((3 - 1 / (1 + (T : ℝ))) * t)) := by
    field_simp [h1T]; ring
  rw [hnum, hden, mul_div_mul_left _ _ (by linarith)]

/-- Equivalence `tildeCurveB T (foldAlpha T * t) = curveB (foldAlpha T) t`. -/
theorem tildeCurveB_eq_curveB (T : ℕ) (t : ℝ) :
    tildeCurveB T (foldAlpha T * t) = curveB (foldAlpha T) t := by
  rw [tildeCurveB, curveB_def, curveV_def, curveW_def, foldAlpha_def]
  have h1T : (1 : ℝ) + T ≠ 0 := by positivity
  rw [show (2 + (T : ℝ)) * (1 / (1 + (T : ℝ)) * t) = (1 + 1 / (1 + (T : ℝ))) * t by
      field_simp [h1T]; ring,
    show (T : ℝ) * (1 / (1 + (T : ℝ)) * t) = (1 - 1 / (1 + (T : ℝ))) * t by
      field_simp [h1T]; ring,
    show (2 + 3 * (T : ℝ)) * (1 / (1 + (T : ℝ)) * t) = (3 - 1 / (1 + (T : ℝ))) * t by
      field_simp [h1T]; ring]
  have hnum : (T : ℝ) * Real.sin ((1 + 1 / (1 + (T : ℝ))) * t) -
        (2 + (T : ℝ)) * Real.sin ((1 - 1 / (1 + (T : ℝ))) * t) =
      -(1 + (T : ℝ)) * ((1 + 1 / (1 + (T : ℝ))) * Real.sin ((1 - 1 / (1 + (T : ℝ))) * t) -
        (1 - 1 / (1 + (T : ℝ))) * Real.sin ((1 + 1 / (1 + (T : ℝ))) * t)) := by
    field_simp [h1T]; ring
  have hden : (T : ℝ) * Real.sin ((3 - 1 / (1 + (T : ℝ))) * t) -
        (2 + 3 * (T : ℝ)) * Real.sin ((1 - 1 / (1 + (T : ℝ))) * t) =
      -(1 + (T : ℝ)) * ((3 - 1 / (1 + (T : ℝ))) * Real.sin ((1 - 1 / (1 + (T : ℝ))) * t) -
        (1 - 1 / (1 + (T : ℝ))) * Real.sin ((3 - 1 / (1 + (T : ℝ))) * t)) := by
    field_simp [h1T]; ring
  rw [hnum, hden, mul_div_mul_left _ _ (by linarith)]

/-- Equivalence `tildeCurveACont T (foldAlpha T * t) = curveACont (foldAlpha T) t`. -/
theorem tildeCurveACont_eq_curveACont (T : ℕ) (t : ℝ) :
    tildeCurveACont T (foldAlpha T * t) = curveACont (foldAlpha T) t := by
  rw [tildeCurveACont, curveACont_def]
  by_cases ht : t = 0
  · subst ht; rw [mul_zero, ite_eq_left rfl, ite_eq_left rfl, foldAlpha_def]
    have h1T : (1 : ℝ) + T ≠ 0 := by positivity
    have h23T : (2 : ℝ) + 3 * T ≠ 0 := by positivity
    have h3sub : 3 - 1 / (1 + (T : ℝ)) = (2 + 3 * (T : ℝ)) / (1 + (T : ℝ)) := by
      field_simp [h1T]; ring
    rw [h3sub]; field_simp [h1T, h23T]
  · rw [ite_eq_right (mul_ne_zero (foldAlpha_pos T).ne' ht), ite_eq_right ht, tildeCurveA_eq_curveA]

/-- Equivalence `tildeCurveBCont T (foldAlpha T * t) = curveBCont (foldAlpha T) t`. -/
theorem tildeCurveBCont_eq_curveBCont (T : ℕ) (t : ℝ) :
    tildeCurveBCont T (foldAlpha T * t) = curveBCont (foldAlpha T) t := by
  rw [tildeCurveBCont, curveBCont_def]
  by_cases ht : t = 0
  · subst ht; rw [mul_zero, ite_eq_left rfl, ite_eq_left rfl, foldAlpha_def]
    have h1T : (1 : ℝ) + T ≠ 0 := by positivity
    have h23T : (2 : ℝ) + 3 * T ≠ 0 := by positivity
    have h12T : (1 : ℝ) + 2 * T ≠ 0 := by positivity
    have h2sub : 2 - 1 / (1 + (T : ℝ)) = (1 + 2 * (T : ℝ)) / (1 + (T : ℝ)) := by
      field_simp [h1T]; ring
    have h3sub : 3 - 1 / (1 + (T : ℝ)) = (2 + 3 * (T : ℝ)) / (1 + (T : ℝ)) := by
      field_simp [h1T]; ring
    rw [h2sub, h3sub]; field_simp [h1T, h23T, h12T]; ring
  · rw [ite_eq_right (mul_ne_zero (foldAlpha_pos T).ne' ht), ite_eq_right ht, tildeCurveB_eq_curveB]

/-- Boundary segment `Γ₁` of `U_T`. -/
noncomputable def gamma1Set (T : ℕ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | ∃ t ∈ Set.Icc (-(2 / (2 - foldAlpha T) * Real.sin (Real.pi * foldAlpha T / 2)))
      (2 / (2 - foldAlpha T) * Real.sin (Real.pi * foldAlpha T / 2)),
    p = (t, foldAlpha T / (2 - foldAlpha T))}

theorem gamma1Set_def (T : ℕ) :
    gamma1Set T = {p : ℝ × ℝ | ∃ t ∈ Set.Icc
      (-(2 / (2 - foldAlpha T) * Real.sin (Real.pi * foldAlpha T / 2)))
      (2 / (2 - foldAlpha T) * Real.sin (Real.pi * foldAlpha T / 2)),
      p = (t, foldAlpha T / (2 - foldAlpha T))} := by rfl

/-- Boundary segment `Γ₂⁺` of `U_T`. -/
noncomputable def gamma2PlusSet (T : ℕ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | ∃ t ∈ Set.Icc 0 (4 * foldAlpha T / (3 - foldAlpha T)),
    p = (t, (t - foldAlpha T) / (2 - foldAlpha T))}

theorem gamma2PlusSet_def (T : ℕ) :
    gamma2PlusSet T = {p : ℝ × ℝ | ∃ t ∈ Set.Icc 0 (4 * foldAlpha T / (3 - foldAlpha T)),
      p = (t, (t - foldAlpha T) / (2 - foldAlpha T))} := by rfl

/-- Boundary segment `Γ₂⁻` of `U_T`. -/
noncomputable def gamma2MinusSet (T : ℕ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | ∃ t ∈ Set.Icc 0 (4 * foldAlpha T / (3 - foldAlpha T)),
    p = (-t, (t - foldAlpha T) / (2 - foldAlpha T))}

theorem gamma2MinusSet_def (T : ℕ) :
    gamma2MinusSet T = {p : ℝ × ℝ | ∃ t ∈ Set.Icc 0 (4 * foldAlpha T / (3 - foldAlpha T)),
      p = (-t, (t - foldAlpha T) / (2 - foldAlpha T))} := by rfl

/-- Boundary curve `Γ₃⁺` of `U_T`. -/
noncomputable def gamma3PlusSet (T : ℕ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | ∃ t ∈ Set.Icc 0 (Real.pi / 2),
    p = (curveACont (foldAlpha T) t, curveBCont (foldAlpha T) t)}

theorem gamma3PlusSet_def (T : ℕ) :
    gamma3PlusSet T = {p : ℝ × ℝ | ∃ t ∈ Set.Icc 0 (Real.pi / 2),
      p = (curveACont (foldAlpha T) t, curveBCont (foldAlpha T) t)} := by rfl

/-- Boundary curve `Γ₃⁻` of `U_T`. -/
noncomputable def gamma3MinusSet (T : ℕ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | ∃ t ∈ Set.Icc 0 (Real.pi / 2),
    p = (-curveACont (foldAlpha T) t, curveBCont (foldAlpha T) t)}

theorem gamma3MinusSet_def (T : ℕ) :
    gamma3MinusSet T = {p : ℝ × ℝ | ∃ t ∈ Set.Icc 0 (Real.pi / 2),
      p = (-curveACont (foldAlpha T) t, curveBCont (foldAlpha T) t)} := by rfl

/-- Equivalence between `gamma1Set T` and the `T`-parameterized segment. -/
theorem gamma1Set_eq_T_param (T : ℕ) :
    gamma1Set T = {p : ℝ × ℝ | ∃ s ∈ Set.Icc
      (-(2 * ((1 + (T : ℝ)) / (1 + 2 * (T : ℝ))) * Real.sin (Real.pi / (2 + 2 * (T : ℝ)))))
      (2 * ((1 + (T : ℝ)) / (1 + 2 * (T : ℝ))) * Real.sin (Real.pi / (2 + 2 * (T : ℝ)))),
      p = (s, 1 / (1 + 2 * (T : ℝ)))} := by
  have h1T : (1 : ℝ) + T ≠ 0 := by positivity
  have h12T : (1 : ℝ) + 2 * T ≠ 0 := by positivity
  have h22T : (2 : ℝ) + 2 * T ≠ 0 := by positivity
  have h2sub : 2 - 1 / (1 + (T : ℝ)) = (1 + 2 * (T : ℝ)) / (1 + (T : ℝ)) := by
    field_simp [h1T]; ring
  have heq1 : 2 / (2 - foldAlpha T) * Real.sin (Real.pi * foldAlpha T / 2) =
      2 * ((1 + (T : ℝ)) / (1 + 2 * (T : ℝ))) * Real.sin (Real.pi / (2 + 2 * (T : ℝ))) := by
    rw [foldAlpha_def, h2sub,
      show Real.pi * (1 / (1 + (T : ℝ))) / 2 = Real.pi / (2 + 2 * (T : ℝ)) by
        field_simp [h1T, h22T]]
    field_simp [h1T, h12T]
  have heq2 : foldAlpha T / (2 - foldAlpha T) = 1 / (1 + 2 * (T : ℝ)) := by
    rw [foldAlpha_def, h2sub]; field_simp [h1T, h12T]
  simp only [gamma1Set, heq1, heq2]

/-- Equivalence between `gamma2PlusSet T` and the `T`-parameterized segment. -/
theorem gamma2PlusSet_eq_T_param (T : ℕ) :
    gamma2PlusSet T = {p : ℝ × ℝ | ∃ s ∈ Set.Icc 0 (4 / (2 + 3 * (T : ℝ))),
      p = (s, ((1 + (T : ℝ)) * s - 1) / (1 + 2 * (T : ℝ)))} := by
  have h1T : (1 : ℝ) + T ≠ 0 := by positivity
  have h12T : (1 : ℝ) + 2 * T ≠ 0 := by positivity
  have h23T : (2 : ℝ) + 3 * T ≠ 0 := by positivity
  have h3sub : 3 - 1 / (1 + (T : ℝ)) = (2 + 3 * (T : ℝ)) / (1 + (T : ℝ)) := by
    field_simp [h1T]; ring
  have h2sub : 2 - 1 / (1 + (T : ℝ)) = (1 + 2 * (T : ℝ)) / (1 + (T : ℝ)) := by
    field_simp [h1T]; ring
  have heq1 : 4 * foldAlpha T / (3 - foldAlpha T) = 4 / (2 + 3 * (T : ℝ)) := by
    rw [foldAlpha_def, h3sub]; field_simp [h1T, h23T]
  have heq2 : ∀ s : ℝ, (s - foldAlpha T) / (2 - foldAlpha T) =
      ((1 + (T : ℝ)) * s - 1) / (1 + 2 * (T : ℝ)) := fun s ↦ by
    rw [foldAlpha_def, h2sub]; field_simp [h1T, h12T]
  simp only [gamma2PlusSet, heq1, heq2]

/-- Equivalence between `gamma2MinusSet T` and the `T`-parameterized segment. -/
theorem gamma2MinusSet_eq_T_param (T : ℕ) :
    gamma2MinusSet T = {p : ℝ × ℝ | ∃ s ∈ Set.Icc 0 (4 / (2 + 3 * (T : ℝ))),
      p = (-s, ((1 + (T : ℝ)) * s - 1) / (1 + 2 * (T : ℝ)))} := by
  have h1T : (1 : ℝ) + T ≠ 0 := by positivity
  have h12T : (1 : ℝ) + 2 * T ≠ 0 := by positivity
  have h23T : (2 : ℝ) + 3 * T ≠ 0 := by positivity
  have h3sub : 3 - 1 / (1 + (T : ℝ)) = (2 + 3 * (T : ℝ)) / (1 + (T : ℝ)) := by
    field_simp [h1T]; ring
  have h2sub : 2 - 1 / (1 + (T : ℝ)) = (1 + 2 * (T : ℝ)) / (1 + (T : ℝ)) := by
    field_simp [h1T]; ring
  have heq1 : 4 * foldAlpha T / (3 - foldAlpha T) = 4 / (2 + 3 * (T : ℝ)) := by
    rw [foldAlpha_def, h3sub]; field_simp [h1T, h23T]
  have heq2 : ∀ s : ℝ, (s - foldAlpha T) / (2 - foldAlpha T) =
      ((1 + (T : ℝ)) * s - 1) / (1 + 2 * (T : ℝ)) := fun s ↦ by
    rw [foldAlpha_def, h2sub]; field_simp [h1T, h12T]
  simp only [gamma2MinusSet, heq1, heq2]

/-- Equivalence between `gamma3PlusSet T` and the `T`-parameterized curve. -/
theorem gamma3PlusSet_eq_T_param (T : ℕ) :
    gamma3PlusSet T = {p : ℝ × ℝ | ∃ s ∈ Set.Icc 0 (Real.pi / (2 + 2 * (T : ℝ))),
      p = (tildeCurveACont T s, tildeCurveBCont T s)} := by
  have h1T : (1 : ℝ) + T ≠ 0 := by positivity
  have h22T : (2 : ℝ) + 2 * T ≠ 0 := by positivity
  ext p; constructor
  · rintro ⟨t, ⟨ht0, htpi⟩, rfl⟩
    refine ⟨foldAlpha T * t, ⟨mul_nonneg (foldAlpha_pos T).le ht0, ?_⟩,
      (tildeCurveACont_eq_curveACont T t).symm ▸ (tildeCurveBCont_eq_curveBCont T t).symm ▸ rfl⟩
    rw [foldAlpha_def]
    calc 1 / (1 + (T : ℝ)) * t ≤ 1 / (1 + (T : ℝ)) * (Real.pi / 2) :=
          mul_le_mul_of_nonneg_left htpi (by positivity)
      _ = Real.pi / (2 + 2 * (T : ℝ)) := by field_simp [h1T, h22T]
  · rintro ⟨s, ⟨hs0, hspi⟩, rfl⟩
    refine ⟨s / foldAlpha T, ⟨div_nonneg hs0 (foldAlpha_pos T).le, ?_⟩, ?_⟩
    · have hmul : Real.pi / (2 + 2 * (T : ℝ)) * (1 + (T : ℝ)) = Real.pi / 2 := by
        field_simp [h1T, h22T]
      rw [foldAlpha_def, one_div, div_inv_eq_mul]
      calc s * (1 + (T : ℝ)) ≤ (Real.pi / (2 + 2 * (T : ℝ))) * (1 + (T : ℝ)) :=
            mul_le_mul_of_nonneg_right hspi (by positivity)
        _ = Real.pi / 2 := hmul
    · have hmul : foldAlpha T * (s / foldAlpha T) = s := mul_div_cancel₀ s (foldAlpha_pos T).ne'
      rw [← tildeCurveACont_eq_curveACont, ← tildeCurveBCont_eq_curveBCont, hmul]

/-- Equivalence between `gamma3MinusSet T` and the `T`-parameterized curve. -/
theorem gamma3MinusSet_eq_T_param (T : ℕ) :
    gamma3MinusSet T = {p : ℝ × ℝ | ∃ s ∈ Set.Icc 0 (Real.pi / (2 + 2 * (T : ℝ))),
      p = (-tildeCurveACont T s, tildeCurveBCont T s)} := by
  have h1T : (1 : ℝ) + T ≠ 0 := by positivity
  have h22T : (2 : ℝ) + 2 * T ≠ 0 := by positivity
  ext p; constructor
  · rintro ⟨t, ⟨ht0, htpi⟩, rfl⟩
    refine ⟨foldAlpha T * t, ⟨mul_nonneg (foldAlpha_pos T).le ht0, ?_⟩, ?_⟩
    · rw [foldAlpha_def]
      calc 1 / (1 + (T : ℝ)) * t ≤ 1 / (1 + (T : ℝ)) * (Real.pi / 2) :=
            mul_le_mul_of_nonneg_left htpi (by positivity)
        _ = Real.pi / (2 + 2 * (T : ℝ)) := by field_simp [h1T, h22T]
    · rw [tildeCurveACont_eq_curveACont, tildeCurveBCont_eq_curveBCont]
  · rintro ⟨s, ⟨hs0, hspi⟩, rfl⟩
    refine ⟨s / foldAlpha T, ⟨div_nonneg hs0 (foldAlpha_pos T).le, ?_⟩, ?_⟩
    · have hmul : Real.pi / (2 + 2 * (T : ℝ)) * (1 + (T : ℝ)) = Real.pi / 2 := by
        field_simp [h1T, h22T]
      rw [foldAlpha_def, one_div, div_inv_eq_mul]
      calc s * (1 + (T : ℝ)) ≤ (Real.pi / (2 + 2 * (T : ℝ))) * (1 + (T : ℝ)) :=
            mul_le_mul_of_nonneg_right hspi (by positivity)
        _ = Real.pi / 2 := hmul
    · have hmul : foldAlpha T * (s / foldAlpha T) = s := mul_div_cancel₀ s (foldAlpha_pos T).ne'
      rw [← tildeCurveACont_eq_curveACont, ← tildeCurveBCont_eq_curveBCont, hmul]

/-- `curveACont (foldAlpha T) (π / (3 - foldAlpha T)) = extremalCoeffA T` for `1 ≤ T`. -/
theorem curveACont_pi_div_three_sub {T : ℕ} (hT : 1 ≤ T) :
    curveACont (foldAlpha T) (Real.pi / (3 - foldAlpha T)) = extremalCoeffA T := by
  let α := foldAlpha T
  have hα_pos : 0 < α := foldAlpha_pos T
  have hα_half : α ≤ 1 / 2 := foldAlpha_le_half hT
  let t : ℝ := Real.pi / (3 - α)
  have ht_pos : 0 < t := div_pos Real.pi_pos (by linarith)
  have hsin_ne : Real.sin ((1 - α) * t) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi
    (mul_pos (by linarith) ht_pos) (by
      rw [show (1 - α) * t = (1 - α) * Real.pi / (3 - α) by dsimp [t]; ring,
        div_lt_iff₀ (by linarith)]; nlinarith [Real.pi_pos])).ne'
  rw [curveACont_def, ite_eq_right ht_pos.ne', curveA_def, curveU_def, curveW_def]
  have h3t : (3 - α) * t = Real.pi := by dsimp [t]; field_simp [show 3 - α ≠ 0 by linarith]
  have hsin_3 : Real.sin ((3 - α) * t) = 0 := by rw [h3t, Real.sin_pi]
  have hsin_2 : Real.sin (2 * t) = Real.sin ((1 - α) * t) := by
    rw [show 2 * t = Real.pi - (1 - α) * t by linear_combination h3t, Real.sin_pi_sub]
  have hsin_2a : Real.sin (2 * (1 - α) * t) =
      2 * Real.sin ((1 - α) * t) * Real.cos ((1 - α) * t) := by
    rw [show 2 * (1 - α) * t = 2 * ((1 - α) * t) by ring, Real.sin_two_mul]
  rw [hsin_3, mul_zero, sub_zero, hsin_2, hsin_2a, extremalCoeffA_eq_alpha_cos]
  change (2 * (2 * Real.sin ((1 - α) * t) * Real.cos ((1 - α) * t)) -
      2 * (1 - α) * Real.sin ((1 - α) * t)) / ((3 - α) * Real.sin ((1 - α) * t)) =
    -(2 - 2 * α) / (3 - α) + 4 / (3 - α) * Real.cos (Real.pi * (1 - α) / (3 - α))
  rw [show Real.cos ((1 - α) * t) = Real.cos (Real.pi * (1 - α) / (3 - α)) by
    congr 1; dsimp [t]; ring]
  field_simp [hsin_ne, show 3 - α ≠ 0 by linarith]; ring

/-- `curveBCont (foldAlpha T) (π / (3 - foldAlpha T)) = extremalCoeffB T` for `1 ≤ T`. -/
theorem curveBCont_pi_div_three_sub {T : ℕ} (hT : 1 ≤ T) :
    curveBCont (foldAlpha T) (Real.pi / (3 - foldAlpha T)) = extremalCoeffB T := by
  let α := foldAlpha T
  have hα_pos : 0 < α := foldAlpha_pos T
  have hα_half : α ≤ 1 / 2 := foldAlpha_le_half hT
  let t : ℝ := Real.pi / (3 - α)
  have ht_pos : 0 < t := div_pos Real.pi_pos (by linarith)
  have hsin_ne : Real.sin ((1 - α) * t) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi
    (mul_pos (by linarith) ht_pos) (by
      rw [show (1 - α) * t = (1 - α) * Real.pi / (3 - α) by dsimp [t]; ring,
        div_lt_iff₀ (by linarith)]; nlinarith [Real.pi_pos])).ne'
  rw [curveBCont_def, ite_eq_right ht_pos.ne', curveB_def, curveV_def, curveW_def]
  have h3t : (3 - α) * t = Real.pi := by dsimp [t]; field_simp [show 3 - α ≠ 0 by linarith]
  have hsin_3 : Real.sin ((3 - α) * t) = 0 := by rw [h3t, Real.sin_pi]
  have hsin_1a : Real.sin ((1 + α) * t) =
      2 * Real.sin ((1 - α) * t) * Real.cos ((1 - α) * t) := by
    rw [show (1 + α) * t = Real.pi - 2 * ((1 - α) * t) by linear_combination h3t,
      Real.sin_pi_sub, Real.sin_two_mul]
  rw [hsin_3, mul_zero, sub_zero, hsin_1a, extremalCoeffB_eq_alpha_cos]
  change ((1 + α) * Real.sin ((1 - α) * t) -
      (1 - α) * (2 * Real.sin ((1 - α) * t) * Real.cos ((1 - α) * t))) /
      ((3 - α) * Real.sin ((1 - α) * t)) =
    (1 + α) / (3 - α) - (2 - 2 * α) / (3 - α) * Real.cos (Real.pi * (1 - α) / (3 - α))
  rw [show Real.cos ((1 - α) * t) = Real.cos (Real.pi * (1 - α) / (3 - α)) by
    congr 1; dsimp [t]; ring]
  field_simp [hsin_ne, show 3 - α ≠ 0 by linarith]

/-- `(extremalCoeffA T, extremalCoeffB T) ∈ gamma3PlusSet T` for `1 ≤ T`. -/
theorem extremalCoeffs_mem_gamma3PlusSet {T : ℕ} (hT : 1 ≤ T) :
    (extremalCoeffA T, extremalCoeffB T) ∈ gamma3PlusSet T := by
  refine ⟨Real.pi / (3 - foldAlpha T),
    ⟨div_nonneg Real.pi_pos.le (by linarith [foldAlpha_le_half hT]),
     div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num)
       (by linarith [foldAlpha_le_half hT])⟩, ?_⟩
  rw [curveACont_pi_div_three_sub hT, curveBCont_pi_div_three_sub hT]

/-- First coefficient `a = 2 / (2 - α) * sin (π * α / 2)` of the generalized Suffridge trinomial. -/
noncomputable def suffridgeCoeffA (T : ℕ) : ℝ :=
  2 / (2 - foldAlpha T) * Real.sin (Real.pi * foldAlpha T / 2)

theorem suffridgeCoeffA_def (T : ℕ) :
    suffridgeCoeffA T = 2 / (2 - foldAlpha T) * Real.sin (Real.pi * foldAlpha T / 2) := by rfl

/-- Second coefficient `b = α / (2 - α)` of the generalized Suffridge trinomial. -/
noncomputable def suffridgeCoeffB (T : ℕ) : ℝ := foldAlpha T / (2 - foldAlpha T)

theorem suffridgeCoeffB_def (T : ℕ) :
    suffridgeCoeffB T = foldAlpha T / (2 - foldAlpha T) := by rfl

/-- Generalized Suffridge trinomial `S(z)` at the common endpoint of `Γ₁` and `Γ₃⁺`. -/
noncomputable def suffridgeTrinomial (T : ℕ) (z : ℂ) : ℂ :=
  foldTrinomial T (suffridgeCoeffA T) (suffridgeCoeffB T) z

theorem suffridgeTrinomial_def (T : ℕ) (z : ℂ) :
    suffridgeTrinomial T z = foldTrinomial T (suffridgeCoeffA T) (suffridgeCoeffB T) z := by rfl

/-- `suffridgeCoeffA T = curveACont (foldAlpha T) (Real.pi / 2)` for `1 ≤ T`. -/
theorem suffridgeCoeffA_eq_curveACont_pi_div_two {T : ℕ} (hT : 1 ≤ T) :
    suffridgeCoeffA T = curveACont (foldAlpha T) (Real.pi / 2) := by
  set α := foldAlpha T
  have hα_pos : 0 < α := foldAlpha_pos T
  have hα_half : α ≤ 1 / 2 := foldAlpha_le_half hT
  have hcos : Real.cos (Real.pi * α / 2) ≠ 0 := (Real.cos_pos_of_mem_Ioo
    ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩).ne'
  rw [curveACont_def, ite_eq_right (half_pos Real.pi_pos).ne', curveA_def, curveU_def, curveW_def,
    suffridgeCoeffA]
  have h1 : Real.sin (2 * (1 - α) * (Real.pi / 2)) = Real.sin (Real.pi * α) := by
    rw [show 2 * (1 - α) * (Real.pi / 2) = Real.pi - Real.pi * α by ring, Real.sin_pi_sub]
  have h2 : Real.sin (2 * (Real.pi / 2)) = 0 := by rw [mul_div_cancel₀ _ two_ne_zero, Real.sin_pi]
  have h3 : Real.sin ((1 - α) * (Real.pi / 2)) = Real.cos (Real.pi * α / 2) := by
    rw [show (1 - α) * (Real.pi / 2) = Real.pi / 2 - Real.pi * α / 2 by ring,
      Real.sin_pi_div_two_sub]
  have h4 : Real.sin ((3 - α) * (Real.pi / 2)) = -Real.cos (Real.pi * α / 2) := by
    rw [show (3 - α) * (Real.pi / 2) = (Real.pi / 2 - Real.pi * α / 2) + Real.pi by ring,
      Real.sin_add_pi, Real.sin_pi_div_two_sub]
  have h5 : Real.sin (Real.pi * α) =
      2 * Real.sin (Real.pi * α / 2) * Real.cos (Real.pi * α / 2) := by
    conv_lhs => rw [show Real.pi * α = 2 * (Real.pi * α / 2) by ring, Real.sin_two_mul]
  have hnum : 2 * Real.sin (Real.pi * α) - 2 * (1 - α) * 0 =
      4 * Real.sin (Real.pi * α / 2) * Real.cos (Real.pi * α / 2) := by rw [h5]; ring
  have hden : (3 - α) * Real.cos (Real.pi * α / 2) - (1 - α) * (-Real.cos (Real.pi * α / 2)) =
      2 * (2 - α) * Real.cos (Real.pi * α / 2) := by ring
  change 2 / (2 - α) * Real.sin (Real.pi * α / 2) = _
  rw [h1, h2, h3, h4, hnum, hden, mul_div_mul_right _ _ hcos]
  field_simp [show 2 - α ≠ 0 by linarith]; ring

/-- `suffridgeCoeffB T = curveBCont (foldAlpha T) (Real.pi / 2)` for `1 ≤ T`. -/
theorem suffridgeCoeffB_eq_curveBCont_pi_div_two {T : ℕ} (hT : 1 ≤ T) :
    suffridgeCoeffB T = curveBCont (foldAlpha T) (Real.pi / 2) := by
  set α := foldAlpha T
  have hα_pos : 0 < α := foldAlpha_pos T
  have hα_half : α ≤ 1 / 2 := foldAlpha_le_half hT
  have hcos : Real.cos (Real.pi * α / 2) ≠ 0 := (Real.cos_pos_of_mem_Ioo
    ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩).ne'
  rw [curveBCont_def, ite_eq_right (half_pos Real.pi_pos).ne', curveB_def, curveV_def, curveW_def,
    suffridgeCoeffB]
  have h1 : Real.sin ((1 - α) * (Real.pi / 2)) = Real.cos (Real.pi * α / 2) := by
    rw [show (1 - α) * (Real.pi / 2) = Real.pi / 2 - Real.pi * α / 2 by ring,
      Real.sin_pi_div_two_sub]
  have h2 : Real.sin ((1 + α) * (Real.pi / 2)) = Real.cos (Real.pi * α / 2) := by
    rw [show (1 + α) * (Real.pi / 2) = Real.pi / 2 - (- (Real.pi * α / 2)) by ring,
      Real.sin_pi_div_two_sub, Real.cos_neg]
  have h3 : Real.sin ((3 - α) * (Real.pi / 2)) = -Real.cos (Real.pi * α / 2) := by
    rw [show (3 - α) * (Real.pi / 2) = (Real.pi / 2 - Real.pi * α / 2) + Real.pi by ring,
      Real.sin_add_pi, Real.sin_pi_div_two_sub]
  have hnum : (1 + α) * Real.cos (Real.pi * α / 2) - (1 - α) * Real.cos (Real.pi * α / 2) =
      2 * α * Real.cos (Real.pi * α / 2) := by ring
  have hden : (3 - α) * Real.cos (Real.pi * α / 2) - (1 - α) * (-Real.cos (Real.pi * α / 2)) =
      2 * (2 - α) * Real.cos (Real.pi * α / 2) := by ring
  change α / (2 - α) = _
  rw [h1, h2, h3, hnum, hden, mul_div_mul_right _ _ hcos]
  field_simp [show 2 - α ≠ 0 by linarith]

/-- `(suffridgeCoeffA T, suffridgeCoeffB T) ∈ gamma1Set T` for `1 ≤ T`. -/
theorem suffridgeCoeffs_mem_gamma1Set {T : ℕ} (hT : 1 ≤ T) :
    (suffridgeCoeffA T, suffridgeCoeffB T) ∈ gamma1Set T := by
  refine ⟨suffridgeCoeffA T, ⟨?_, le_rfl⟩, rfl⟩
  have hα_pos : 0 < foldAlpha T := foldAlpha_pos T
  have hα_half : foldAlpha T ≤ 1 / 2 := foldAlpha_le_half hT
  have hsin : 0 ≤ Real.sin (Real.pi * foldAlpha T / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
  change -(2 / (2 - foldAlpha T) * Real.sin (Real.pi * foldAlpha T / 2)) ≤
    2 / (2 - foldAlpha T) * Real.sin (Real.pi * foldAlpha T / 2)
  have hnn : 0 ≤ 2 / (2 - foldAlpha T) * Real.sin (Real.pi * foldAlpha T / 2) :=
    mul_nonneg (div_nonneg two_pos.le (by linarith)) hsin
  linarith

/-- `(suffridgeCoeffA T, suffridgeCoeffB T) ∈ gamma3PlusSet T` for `1 ≤ T`. -/
theorem suffridgeCoeffs_mem_gamma3PlusSet {T : ℕ} (hT : 1 ≤ T) :
    (suffridgeCoeffA T, suffridgeCoeffB T) ∈ gamma3PlusSet T := by
  refine ⟨Real.pi / 2, ⟨(half_pos Real.pi_pos).le, le_rfl⟩, ?_⟩
  rw [suffridgeCoeffA_eq_curveACont_pi_div_two hT, suffridgeCoeffB_eq_curveBCont_pi_div_two hT]

/-! ### Section 5: Objective Functions `Φ`, `h`, `H`, `μ`, and Special Directions -/

/-- Squared boundary modulus `Φ(a, b, φ) = |F(e^{iφ})|^2`. -/
noncomputable def boundaryDistSq (T : ℕ) (a b φ : ℝ) : ℝ :=
  1 + a ^ 2 + b ^ 2 + 2 * a * (1 + b) * Real.cos ((T : ℝ) * φ) +
    2 * b * Real.cos (2 * (T : ℝ) * φ)

theorem boundaryDistSq_def (T : ℕ) (a b φ : ℝ) :
    boundaryDistSq T a b φ =
      1 + a ^ 2 + b ^ 2 + 2 * a * (1 + b) * Real.cos ((T : ℝ) * φ) +
        2 * b * Real.cos (2 * (T : ℝ) * φ) := by rfl

/-- Exact equality `boundaryDistSq T a b φ = ‖foldTrinomial T a b (exp (φ * I))‖ ^ 2`. -/
theorem boundaryDistSq_eq_norm_sq (T : ℕ) (a b φ : ℝ) :
    boundaryDistSq T a b φ = ‖foldTrinomial T a b (Complex.exp ((φ : ℂ) * Complex.I))‖ ^ 2 := by
  let z : ℂ := Complex.exp ((φ : ℂ) * Complex.I)
  have hz : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I φ
  have hfact : foldTrinomial T a b z = z * (1 + (a : ℂ) * z ^ T + (b : ℂ) * z ^ (2 * T)) := by
    rw [foldTrinomial_apply]; ring
  rw [hfact, norm_mul, hz, one_mul, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hpow1 : z ^ T = Complex.exp ((((T : ℝ) * φ : ℝ) : ℂ) * Complex.I) := by
    dsimp [z]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hpow2 : z ^ (2 * T) = Complex.exp (((2 * (T : ℝ) * φ : ℝ) : ℂ) * Complex.I) := by
    dsimp [z]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [hpow1, hpow2]
  have hre : (1 + (a : ℂ) * Complex.exp ((((T : ℝ) * φ : ℝ) : ℂ) * Complex.I) +
      (b : ℂ) * Complex.exp (((2 * (T : ℝ) * φ : ℝ) : ℂ) * Complex.I)).re =
      1 + a * Real.cos ((T : ℝ) * φ) + b * Real.cos (2 * (T : ℝ) * φ) := by
    rw [Complex.add_re, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]; ring
  have him : (1 + (a : ℂ) * Complex.exp ((((T : ℝ) * φ : ℝ) : ℂ) * Complex.I) +
      (b : ℂ) * Complex.exp (((2 * (T : ℝ) * φ : ℝ) : ℂ) * Complex.I)).im =
      a * Real.sin ((T : ℝ) * φ) + b * Real.sin (2 * (T : ℝ) * φ) := by
    rw [Complex.add_im, Complex.add_im, Complex.one_im, Complex.mul_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]; ring
  rw [hre, him]
  have hsc1 := Real.sin_sq_add_cos_sq ((T : ℝ) * φ)
  have hsc2 := Real.sin_sq_add_cos_sq (2 * (T : ℝ) * φ)
  have hcos_sub : Real.cos (2 * (T : ℝ) * φ) * Real.cos ((T : ℝ) * φ) +
      Real.sin (2 * (T : ℝ) * φ) * Real.sin ((T : ℝ) * φ) = Real.cos ((T : ℝ) * φ) := by
    rw [← Real.cos_sub, show 2 * (T : ℝ) * φ - (T : ℝ) * φ = (T : ℝ) * φ by ring]
  rw [boundaryDistSq_def]
  linear_combination -(a ^ 2 * hsc1) - b ^ 2 * hsc2 - 2 * a * b * hcos_sub

theorem boundaryDistSq_nonneg (T : ℕ) (a b φ : ℝ) : 0 ≤ boundaryDistSq T a b φ := by
  rw [boundaryDistSq_eq_norm_sq]; positivity

theorem boundaryDistSq_neg_phi (T : ℕ) (a b φ : ℝ) :
    boundaryDistSq T a b (-φ) = boundaryDistSq T a b φ := by
  simp [boundaryDistSq_def, mul_neg]

/-- Periodicity of `boundaryDistSq` by `2π / T` (`1 ≤ T`). -/
theorem boundaryDistSq_add_two_pi_div {T : ℕ} (hT : 1 ≤ T) (a b φ : ℝ) :
    boundaryDistSq T a b (φ + 2 * Real.pi / (T : ℝ)) = boundaryDistSq T a b φ := by
  have hT0 : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [boundaryDistSq_def, boundaryDistSq_def,
    show (T : ℝ) * (φ + 2 * Real.pi / (T : ℝ)) = (T : ℝ) * φ + 2 * Real.pi by field_simp [hT0],
    show 2 * (T : ℝ) * (φ + 2 * Real.pi / (T : ℝ)) =
      (2 * (T : ℝ) * φ + 2 * Real.pi) + 2 * Real.pi by field_simp [hT0]; ring,
    Real.cos_add_two_pi, Real.cos_add_two_pi, Real.cos_add_two_pi]

theorem boundaryDistSq_two_pi_div_sub {T : ℕ} (hT : 1 ≤ T) (a b φ : ℝ) :
    boundaryDistSq T a b (2 * Real.pi / (T : ℝ) - φ) = boundaryDistSq T a b φ := by
  rw [show 2 * Real.pi / (T : ℝ) - φ = (-φ) + 2 * Real.pi / (T : ℝ) by ring,
    boundaryDistSq_add_two_pi_div hT, boundaryDistSq_neg_phi]

theorem boundaryDistSq_neg_a {T : ℕ} (hT : 1 ≤ T) (a b φ : ℝ) :
    boundaryDistSq T (-a) b (Real.pi / (T : ℝ) - φ) = boundaryDistSq T a b φ := by
  have hT0 : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [boundaryDistSq_def, boundaryDistSq_def,
    show (T : ℝ) * (Real.pi / (T : ℝ) - φ) = Real.pi - (T : ℝ) * φ by field_simp [hT0],
    show 2 * (T : ℝ) * (Real.pi / (T : ℝ) - φ) = 2 * Real.pi - 2 * (T : ℝ) * φ by
      field_simp [hT0],
    Real.cos_pi_sub, Real.cos_two_pi_sub]
  ring

/-- Reduction of any angle `φ : ℝ` to `ψ ∈ [0, π / T]` preserving `boundaryDistSq` (`1 ≤ T`). -/
theorem exists_mem_Icc_pi_div_boundaryDistSq_eq {T : ℕ} (hT : 1 ≤ T) (a b φ : ℝ) :
    ∃ ψ ∈ Set.Icc 0 (Real.pi / (T : ℝ)), boundaryDistSq T a b ψ = boundaryDistSq T a b φ := by
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  let q : ℝ := Real.pi / (T : ℝ); let p : ℝ := 2 * q
  have hp : 0 < p := by positivity
  let r : ℝ := φ - ⌊φ / p⌋ * p
  have hr0 : 0 ≤ r := by have := Int.floor_le (φ / p); nlinarith [div_mul_cancel₀ φ hp.ne']
  have hrp : r < p := by have := Int.lt_floor_add_one (φ / p); nlinarith [div_mul_cancel₀ φ hp.ne']
  have hφ_eq : boundaryDistSq T a b r = boundaryDistSq T a b φ := by
    have hcos1 := (Real.cos_periodic.int_mul (-⌊φ / p⌋)) ((T : ℝ) * φ)
    have hcos2 := (Real.cos_periodic.int_mul (-(2 * ⌊φ / p⌋))) (2 * (T : ℝ) * φ)
    rw [boundaryDistSq_def, boundaryDistSq_def,
      show (T : ℝ) * r = (T : ℝ) * φ + ((-⌊φ / p⌋ : ℤ) : ℝ) * (2 * Real.pi) by
        dsimp [r, p, q]; push_cast; field_simp [hT_pos.ne']; ring,
      show 2 * (T : ℝ) * r = 2 * (T : ℝ) * φ + ((-(2 * ⌊φ / p⌋) : ℤ) : ℝ) * (2 * Real.pi) by
        dsimp [r, p, q]; push_cast; field_simp [hT_pos.ne']; ring,
      hcos1, hcos2]
  rcases le_total r q with hr_le | hr_ge
  · exact ⟨r, ⟨hr0, hr_le⟩, hφ_eq⟩
  · refine ⟨p - r, ⟨by linarith, by dsimp [p]; linarith⟩, ?_⟩
    rw [show p - r = 2 * Real.pi / (T : ℝ) - r by dsimp [p, q]; ring,
      boundaryDistSq_two_pi_div_sub hT, hφ_eq]

/-- Upper bound `koebeRadius (foldTrinomial T a b '' ball 0 1) ^ 2 ≤ boundaryDistSq T a b φ`. -/
theorem koebeRadius_foldTrinomial_sq_le_boundaryDistSq {T : ℕ} {a b : ℝ}
    (hab : (a, b) ∈ univalenceDomain T) (φ : ℝ) :
    Complex.koebeRadius (foldTrinomial T a b '' Metric.ball 0 1) ^ 2 ≤ boundaryDistSq T a b φ := by
  rw [koebeRadius_foldTrinomial_eq_infDist_sphere hab, boundaryDistSq_eq_norm_sq]
  have hmem : Complex.exp ((φ : ℂ) * Complex.I) ∈ Metric.sphere (0 : ℂ) 1 := by
    simp [Complex.norm_exp_ofReal_mul_I]
  have hle : Metric.infDist 0 (foldTrinomial T a b '' Metric.sphere 0 1) ≤
      ‖foldTrinomial T a b (Complex.exp ((φ : ℂ) * Complex.I))‖ := by
    simpa [dist_zero_left] using Metric.infDist_le_dist_of_mem (x := (0 : ℂ))
      (Set.mem_image_of_mem (foldTrinomial T a b) hmem)
  have hnn : 0 ≤ Metric.infDist 0 (foldTrinomial T a b '' Metric.sphere 0 1) :=
    Metric.infDist_nonneg
  nlinarith

/-- Lower bound on `koebeRadius (foldTrinomial T a b '' ball 0 1)` from `boundaryDistSq`. -/
theorem le_koebeRadius_foldTrinomial_of_le_boundaryDistSq {T : ℕ} (hT : 1 ≤ T) {a b r : ℝ}
    (hab : (a, b) ∈ univalenceDomain T)
    (hmin : ∀ φ ∈ Set.Icc 0 (Real.pi / (T : ℝ)), r ^ 2 ≤ boundaryDistSq T a b φ) :
    r ≤ Complex.koebeRadius (foldTrinomial T a b '' Metric.ball 0 1) := by
  rw [koebeRadius_foldTrinomial_eq_infDist_sphere hab,
    Metric.le_infDist ⟨foldTrinomial T a b 1, Set.mem_image_of_mem _ (by simp)⟩]
  rintro w ⟨z, hz, rfl⟩
  rw [Metric.mem_sphere, dist_zero_right] at hz
  have hz_exp : z = Complex.exp (((Complex.arg z : ℝ) : ℂ) * Complex.I) := by
    simpa [hz] using (Complex.norm_mul_exp_arg_mul_I z).symm
  obtain ⟨ψ, hψ, hψ_eq⟩ := exists_mem_Icc_pi_div_boundaryDistSq_eq hT a b (Complex.arg z)
  have hsq : r ^ 2 ≤ ‖foldTrinomial T a b z‖ ^ 2 := by
    rw [hz_exp, ← boundaryDistSq_eq_norm_sq, ← hψ_eq]; exact hmin ψ hψ
  have hle : r ≤ ‖foldTrinomial T a b z‖ := by nlinarith [norm_nonneg (foldTrinomial T a b z)]
  simpa [dist_zero_left] using hle

/-- Derivative of `a ↦ boundaryDistSq T a b φ`. -/
theorem hasDerivAt_boundaryDistSq_a (T : ℕ) (a b φ : ℝ) :
    HasDerivAt (fun x ↦ boundaryDistSq T x b φ)
      (2 * a + 2 * (1 + b) * Real.cos ((T : ℝ) * φ)) a := by
  have d : HasDerivAt _ (2 * a + 2 * (1 + b) * Real.cos ((T : ℝ) * φ)) a :=
    ((((hasDerivAt_const a (1 + b ^ 2)).add (hasDerivAt_pow 2 a)).add
      ((hasDerivAt_id a).mul_const (2 * (1 + b) * Real.cos ((T : ℝ) * φ)))).add_const
      (2 * b * Real.cos (2 * (T : ℝ) * φ))).congr_deriv (by simp)
  exact d.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by
    dsimp only; rw [boundaryDistSq_def]; simp only [Pi.add_apply, id_eq]; ring)

theorem deriv_boundaryDistSq_a (T : ℕ) (a b φ : ℝ) :
    deriv (fun x ↦ boundaryDistSq T x b φ) a = 2 * a + 2 * (1 + b) * Real.cos ((T : ℝ) * φ) :=
  (hasDerivAt_boundaryDistSq_a T a b φ).deriv

/-- Derivative of `b ↦ boundaryDistSq T a b φ`. -/
theorem hasDerivAt_boundaryDistSq_b (T : ℕ) (a b φ : ℝ) :
    HasDerivAt (fun y ↦ boundaryDistSq T a y φ)
      (2 * a * Real.cos ((T : ℝ) * φ) + 2 * b + 2 * Real.cos (2 * (T : ℝ) * φ)) b := by
  have d : HasDerivAt _
      (2 * a * Real.cos ((T : ℝ) * φ) + 2 * b + 2 * Real.cos (2 * (T : ℝ) * φ)) b :=
    ((((hasDerivAt_const b (1 + a ^ 2)).add (hasDerivAt_pow 2 b)).add
      (((hasDerivAt_id b).const_add 1).const_mul (2 * a * Real.cos ((T : ℝ) * φ)))).add
      ((hasDerivAt_id b).mul_const (2 * Real.cos (2 * (T : ℝ) * φ)))).congr_deriv
      (by norm_num; ring)
  exact d.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
    dsimp only; rw [boundaryDistSq_def]; simp only [Pi.add_apply, id_eq]; ring)

theorem deriv_boundaryDistSq_b (T : ℕ) (a b φ : ℝ) :
    deriv (fun y ↦ boundaryDistSq T a y φ) b =
      2 * a * Real.cos ((T : ℝ) * φ) + 2 * b + 2 * Real.cos (2 * (T : ℝ) * φ) :=
  (hasDerivAt_boundaryDistSq_b T a b φ).deriv

/-- Derivative of `φ ↦ boundaryDistSq T a b φ`. -/
theorem hasDerivAt_boundaryDistSq_phi (T : ℕ) (a b φ : ℝ) :
    HasDerivAt (fun ψ ↦ boundaryDistSq T a b ψ)
      (-2 * a * (T : ℝ) * (1 + b) * Real.sin ((T : ℝ) * φ) -
        4 * b * (T : ℝ) * Real.sin (2 * (T : ℝ) * φ)) φ := by
  have dc1 : HasDerivAt (fun ψ ↦ Real.cos ((T : ℝ) * ψ))
      (-(T : ℝ) * Real.sin ((T : ℝ) * φ)) φ :=
    (((Real.hasDerivAt_cos ((T : ℝ) * φ)).comp φ
      ((hasDerivAt_id φ).const_mul (T : ℝ))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp; ring)
  have dc2 : HasDerivAt (fun ψ ↦ Real.cos (2 * (T : ℝ) * ψ))
      (-(2 * (T : ℝ)) * Real.sin (2 * (T : ℝ) * φ)) φ :=
    (((Real.hasDerivAt_cos (2 * (T : ℝ) * φ)).comp φ
      ((hasDerivAt_id φ).const_mul (2 * (T : ℝ)))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp; ring)
  have d : HasDerivAt _
      (-2 * a * (T : ℝ) * (1 + b) * Real.sin ((T : ℝ) * φ) -
        4 * b * (T : ℝ) * Real.sin (2 * (T : ℝ) * φ)) φ :=
    (((dc1.const_mul (2 * a * (1 + b))).const_add (1 + a ^ 2 + b ^ 2)).add
      (dc2.const_mul (2 * b))).congr_deriv (by ring)
  exact d.congr_of_eventuallyEq (Eventually.of_forall fun ψ ↦ by
    dsimp only; rw [boundaryDistSq_def]; simp only [Pi.add_apply])

theorem deriv_boundaryDistSq_phi (T : ℕ) (a b φ : ℝ) :
    deriv (fun ψ ↦ boundaryDistSq T a b ψ) φ =
      -2 * a * (T : ℝ) * (1 + b) * Real.sin ((T : ℝ) * φ) -
        4 * b * (T : ℝ) * Real.sin (2 * (T : ℝ) * φ) :=
  (hasDerivAt_boundaryDistSq_phi T a b φ).deriv

/-- Critical-point characterization for `(a, b) ↦ boundaryDistSq T a b φ`. -/
theorem deriv_boundaryDistSq_a_b_eq_zero_iff (T : ℕ) (a b φ : ℝ) :
    (deriv (fun x ↦ boundaryDistSq T x b φ) a = 0 ∧
        deriv (fun y ↦ boundaryDistSq T a y φ) b = 0) ↔
      (a = -2 * Real.cos ((T : ℝ) * φ) ∧ b = 1) ∨
        (Real.sin ((T : ℝ) * φ) = 0 ∧ a = -(1 + b) * Real.cos ((T : ℝ) * φ)) := by
  rw [deriv_boundaryDistSq_a, deriv_boundaryDistSq_b]
  have hcos2 : Real.cos (2 * (T : ℝ) * φ) = 2 * Real.cos ((T : ℝ) * φ) ^ 2 - 1 := by
    rw [show 2 * (T : ℝ) * φ = 2 * ((T : ℝ) * φ) by ring, Real.cos_two_mul]
  have hsc : Real.cos ((T : ℝ) * φ) ^ 2 = 1 - Real.sin ((T : ℝ) * φ) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq ((T : ℝ) * φ)]
  constructor
  · rintro ⟨ha, hb⟩
    have ha' : a = -(1 + b) * Real.cos ((T : ℝ) * φ) := by linarith
    have hfac : 2 * (b - 1) * Real.sin ((T : ℝ) * φ) ^ 2 = 0 := by
      rw [ha', hcos2] at hb; linear_combination hb + 2 * (b - 1) * hsc
    rcases mul_eq_zero.mp (show (b - 1) * Real.sin ((T : ℝ) * φ) ^ 2 = 0 by linarith) with
      hb1 | hsin0
    · left; exact ⟨by rw [sub_eq_zero.mp hb1] at ha'; linarith, sub_eq_zero.mp hb1⟩
    · right; exact ⟨sq_eq_zero_iff.mp hsin0, ha'⟩
  · rintro (⟨rfl, rfl⟩ | ⟨hsin0, rfl⟩)
    · exact ⟨by ring, by rw [hcos2]; ring⟩
    · have hcos1 : Real.cos ((T : ℝ) * φ) ^ 2 = 1 := by rw [hsc, hsin0]; norm_num
      exact ⟨by ring, by rw [hcos2]; linear_combination 2 * (1 - b) * hcos1⟩

theorem deriv_boundaryDistSq_a_b_eq_zero_of_sin_ne_zero_iff (T : ℕ) (a b φ : ℝ)
    (hsin : Real.sin ((T : ℝ) * φ) ≠ 0) :
    (deriv (fun x ↦ boundaryDistSq T x b φ) a = 0 ∧
        deriv (fun y ↦ boundaryDistSq T a y φ) b = 0) ↔
      a = -2 * Real.cos ((T : ℝ) * φ) ∧ b = 1 := by
  rw [deriv_boundaryDistSq_a_b_eq_zero_iff]; simp [hsin]

theorem deriv_boundaryDistSq_a_b_eq_zero_of_ne_zero {T : ℕ} {a b φ : ℝ}
    (hne : boundaryDistSq T a b φ ≠ 0)
    (ha : deriv (fun x ↦ boundaryDistSq T x b φ) a = 0)
    (hb : deriv (fun y ↦ boundaryDistSq T a y φ) b = 0) :
    a = -2 * Real.cos ((T : ℝ) * φ) ∧ b = 1 := by
  rcases (deriv_boundaryDistSq_a_b_eq_zero_iff T a b φ).mp ⟨ha, hb⟩ with h | ⟨_, ha'⟩
  · exact h
  · exfalso; apply hne
    have hcos1 : Real.cos ((T : ℝ) * φ) ^ 2 = 1 := by
      nlinarith [Real.sin_sq_add_cos_sq ((T : ℝ) * φ)]
    have hcos2 : Real.cos (2 * (T : ℝ) * φ) = 1 := by
      rw [show 2 * (T : ℝ) * φ = 2 * ((T : ℝ) * φ) by ring, Real.cos_two_mul, hcos1]; norm_num
    rw [boundaryDistSq_def, ha', hcos2]
    rw [show 1 + (-(1 + b) * Real.cos ((T : ℝ) * φ)) ^ 2 + b ^ 2 +
        2 * (-(1 + b) * Real.cos ((T : ℝ) * φ)) * (1 + b) * Real.cos ((T : ℝ) * φ) + 2 * b * 1 =
      (1 + b) ^ 2 * (1 - Real.cos ((T : ℝ) * φ) ^ 2) by ring, hcos1]
    ring

/-- Signed main-direction shift `h(a, b) = -a + b`. -/
def mainDirSigned (a b : ℝ) : ℝ := -a + b
/-- Squared main-direction boundary distance `H(a, b) = (1 - a + b) ^ 2`. -/
def mainDirDistSq (a b : ℝ) : ℝ := (1 - a + b) ^ 2

theorem mainDirSigned_def (a b : ℝ) : mainDirSigned a b = -a + b := by rfl
theorem mainDirDistSq_def (a b : ℝ) : mainDirDistSq a b = (1 - a + b) ^ 2 := by rfl

theorem mainDirDistSq_eq_one_add_mainDirSigned_sq (a b : ℝ) :
    mainDirDistSq a b = (1 + mainDirSigned a b) ^ 2 := by
  rw [mainDirDistSq_def, mainDirSigned_def]; ring

theorem boundaryDistSq_pi_div {T : ℕ} (hT : 1 ≤ T) (a b : ℝ) :
    boundaryDistSq T a b (Real.pi / (T : ℝ)) = mainDirDistSq a b := by
  have hT0 : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [boundaryDistSq_def, mainDirDistSq_def,
    show (T : ℝ) * (Real.pi / (T : ℝ)) = Real.pi by field_simp [hT0],
    show 2 * (T : ℝ) * (Real.pi / (T : ℝ)) = 2 * Real.pi by field_simp [hT0],
    Real.cos_pi, Real.cos_two_pi]; ring

/-- Main-direction decomposition of `boundaryDistSq` valid for all `b : ℝ`. -/
theorem boundaryDistSq_eq_mainDirDistSq_add_poly (T : ℕ) (a b φ : ℝ) :
    boundaryDistSq T a b φ = mainDirDistSq a b +
      4 * Real.cos ((T : ℝ) * φ / 2) ^ 2 *
        (a * (1 + b) - 4 * b * Real.sin ((T : ℝ) * φ / 2) ^ 2) := by
  let θ := (T : ℝ) * φ / 2
  have hc1 : Real.cos ((T : ℝ) * φ) = 2 * Real.cos θ ^ 2 - 1 := by
    rw [show (T : ℝ) * φ = 2 * θ by dsimp [θ]; ring, Real.cos_two_mul]
  have hc2 : Real.cos (2 * (T : ℝ) * φ) = 1 - 8 * Real.sin θ ^ 2 * Real.cos θ ^ 2 := by
    have h1 : Real.cos (2 * (2 * θ)) = 1 - 2 * Real.sin (2 * θ) ^ 2 := by
      rw [Real.cos_two_mul]; nlinarith [Real.sin_sq_add_cos_sq (2 * θ)]
    rw [show 2 * (T : ℝ) * φ = 2 * (2 * θ) by dsimp [θ]; ring, h1, Real.sin_two_mul]; ring
  rw [boundaryDistSq_def, mainDirDistSq_def, hc1, hc2]; ring

/-- Main-direction decomposition of `boundaryDistSq` when `b ≠ 0`. -/
theorem boundaryDistSq_eq_mainDirDistSq_add (T : ℕ) (a : ℝ) {b : ℝ} (hb : b ≠ 0) (φ : ℝ) :
    boundaryDistSq T a b φ = mainDirDistSq a b +
      16 * b * Real.cos ((T : ℝ) * φ / 2) ^ 2 *
        (a * (1 + b) / (4 * b) - Real.sin ((T : ℝ) * φ / 2) ^ 2) := by
  rw [boundaryDistSq_eq_mainDirDistSq_add_poly]; field_simp [hb]; ring

/-- Special-direction parameter `μ(a, b) = a * (1 + b) / (4 * b)`. -/
noncomputable def specialDirParam (a b : ℝ) : ℝ := a * (1 + b) / (4 * b)
/-- Squared boundary distance `(1 - b) ^ 2 * (1 - a ^ 2 / (4 * b))` in the special direction. -/
noncomputable def specialDirVal (a b : ℝ) : ℝ := (1 - b) ^ 2 * (1 - a ^ 2 / (4 * b))

theorem specialDirParam_def (a b : ℝ) : specialDirParam a b = a * (1 + b) / (4 * b) := by rfl
theorem specialDirVal_def (a b : ℝ) :
    specialDirVal a b = (1 - b) ^ 2 * (1 - a ^ 2 / (4 * b)) := by rfl

/-- Completing-the-square identity in `cos(Tφ)` for `b ≠ 0`. -/
theorem boundaryDistSq_eq_specialDirVal_add (T : ℕ) (a : ℝ) {b : ℝ} (hb : b ≠ 0) (φ : ℝ) :
    boundaryDistSq T a b φ =
      specialDirVal a b + 4 * b * (Real.cos ((T : ℝ) * φ) + specialDirParam a b) ^ 2 := by
  have hc2 : Real.cos (2 * (T : ℝ) * φ) = 2 * Real.cos ((T : ℝ) * φ) ^ 2 - 1 := by
    rw [show 2 * (T : ℝ) * φ = 2 * ((T : ℝ) * φ) by ring, Real.cos_two_mul]
  rw [boundaryDistSq_def, specialDirVal_def, specialDirParam_def, hc2]
  field_simp [hb]; ring

theorem specialDirVal_le_boundaryDistSq (T : ℕ) (a : ℝ) {b : ℝ} (hb : 0 < b) (φ : ℝ) :
    specialDirVal a b ≤ boundaryDistSq T a b φ := by
  rw [boundaryDistSq_eq_specialDirVal_add T a hb.ne' φ]
  linarith [mul_nonneg (by positivity : 0 ≤ 4 * b)
    (sq_nonneg (Real.cos ((T : ℝ) * φ) + specialDirParam a b))]

theorem specialDirVal_eq_mainDirDistSq_sub (a : ℝ) {b : ℝ} (hb : b ≠ 0) :
    specialDirVal a b = mainDirDistSq a b - 4 * b * (1 - specialDirParam a b) ^ 2 := by
  rw [specialDirVal_def, mainDirDistSq_def, specialDirParam_def]; field_simp [hb]; ring

theorem specialDirVal_lt_mainDirDistSq (a : ℝ) {b : ℝ} (hb : 0 < b) (hμ : specialDirParam a b < 1) :
    specialDirVal a b < mainDirDistSq a b := by
  rw [specialDirVal_eq_mainDirDistSq_sub a hb.ne']
  linarith [mul_pos (by positivity : 0 < 4 * b)
    (sq_pos_of_pos (by linarith : 0 < 1 - specialDirParam a b))]

/-- Existence and uniqueness of the special direction `φ̂ ∈ [0, π / T)` with
`cos (T φ̂) = -μ(a, b)` when `1 ≤ T`, `0 < b`, `-1 ≤ μ(a, b) < 1`, together with
`boundaryDistSq T a b φ̂ = specialDirVal a b`. -/
theorem exists_unique_specialDir_angle {T : ℕ} (hT : 1 ≤ T) (a : ℝ) {b : ℝ} (hb : 0 < b)
    (hμ_lo : -1 ≤ specialDirParam a b) (hμ_hi : specialDirParam a b < 1) :
    ∃! φ : ℝ, φ ∈ Set.Ico 0 (Real.pi / (T : ℝ)) ∧
      Real.cos ((T : ℝ) * φ) = -specialDirParam a b ∧
      boundaryDistSq T a b φ = specialDirVal a b := by
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  let φ₀ : ℝ := Real.arccos (-specialDirParam a b) / (T : ℝ)
  have hcos₀ : Real.cos ((T : ℝ) * φ₀) = -specialDirParam a b := by
    dsimp [φ₀]; rw [mul_div_cancel₀ _ hT_pos.ne']
    exact Real.cos_arccos (by linarith) (by linarith)
  refine ⟨φ₀, ⟨⟨div_nonneg (Real.arccos_nonneg _) hT_pos.le,
      (div_lt_div_iff_of_pos_right hT_pos).mpr (Real.arccos_lt_pi.mpr (by linarith))⟩,
      hcos₀, by simp [boundaryDistSq_eq_specialDirVal_add T a hb.ne' φ₀, hcos₀]⟩, ?_⟩
  rintro φ ⟨⟨hφ0, hφpi⟩, hcos, _⟩
  have h1 : (T : ℝ) * φ ∈ Set.Icc 0 Real.pi := ⟨mul_nonneg hT_pos.le hφ0, by
    rw [← mul_div_cancel₀ Real.pi hT_pos.ne']
    exact mul_le_mul_of_nonneg_left hφpi.le hT_pos.le⟩
  have h2 : (T : ℝ) * φ₀ ∈ Set.Icc 0 Real.pi :=
    ⟨mul_nonneg hT_pos.le (div_nonneg (Real.arccos_nonneg _) hT_pos.le),
      by dsimp [φ₀]; rw [mul_div_cancel₀ _ hT_pos.ne']; exact Real.arccos_le_pi _⟩
  exact mul_left_cancel₀ hT_pos.ne' (Real.injOn_cos h1 h2 (hcos.trans hcos₀.symm))

theorem mainDirDistSq_le_boundaryDistSq_of_one_le_specialDirParam (T : ℕ) (a : ℝ) {b : ℝ}
    (hb : 0 < b) (hμ : 1 ≤ specialDirParam a b) (φ : ℝ) :
    mainDirDistSq a b ≤ boundaryDistSq T a b φ := by
  rw [boundaryDistSq_eq_mainDirDistSq_add T a hb.ne' φ]
  have hsin : Real.sin ((T : ℝ) * φ / 2) ^ 2 ≤ 1 := by
    nlinarith [Real.sin_sq_add_cos_sq ((T : ℝ) * φ / 2), sq_nonneg (Real.cos ((T : ℝ) * φ / 2))]
  rw [specialDirParam_def] at hμ
  have hterm : 0 ≤ 16 * b * Real.cos ((T : ℝ) * φ / 2) ^ 2 *
      (a * (1 + b) / (4 * b) - Real.sin ((T : ℝ) * φ / 2) ^ 2) :=
    mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (by linarith)
  linarith

theorem mainDirDistSq_le_boundaryDistSq_of_nonpos (T : ℕ) {a b : ℝ} (hb_lo : -1 ≤ b)
    (hb_hi : b ≤ 0) (ha : 0 ≤ a) (φ : ℝ) : mainDirDistSq a b ≤ boundaryDistSq T a b φ := by
  rw [boundaryDistSq_eq_mainDirDistSq_add_poly]
  have h1 : 0 ≤ a * (1 + b) := mul_nonneg ha (by linarith)
  have h2 : 0 ≤ -(4 * b * Real.sin ((T : ℝ) * φ / 2) ^ 2) := by
    nlinarith [sq_nonneg (Real.sin ((T : ℝ) * φ / 2))]
  have hterm : 0 ≤ 4 * Real.cos ((T : ℝ) * φ / 2) ^ 2 *
      (a * (1 + b) - 4 * b * Real.sin ((T : ℝ) * φ / 2) ^ 2) :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by linarith)
  linarith

end Papers.arxiv_2206_01697
