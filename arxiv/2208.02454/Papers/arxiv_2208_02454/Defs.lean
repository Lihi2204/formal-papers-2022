module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thanathat Dechakulkamjorn, Nithi
   Rungtanapirom, "An algebraic approach to count the number of representations of an integer by
   the quadratic form $x^2+ay^2$ for certain values of $a$", arXiv:2208.02454 (v1,
   arXiv:2208.02454v1), https://arxiv.org/abs/2208.02454. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import TauCeti.NumberTheory.ClassNumberOne.HeegnerNumbers
public import TauCeti.NumberTheory.NumberField.Quadratic.Model

import TauCeti.NumberTheory.NumberField.ClassNumber.RingEquiv
import TauCeti.NumberTheory.NumberField.Quadratic.PrimeDecomposition
import TauCeti.NumberTheory.NumberField.Quadratic.Units
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Norm

/-!
# Representation Sets, Imaginary Quadratic Generators, and Connecting Maps

This module develops under standard Lean axioms the foundational definitions and algebraic
infrastructure for counting integer solutions to $x^2 + a y^2 = n$ via
$\mathcal{O}_{\mathbb{Q}(\sqrt{-a})}$ on `QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0`: solution and
norm-fiber sets $X(n, a)$ and $Y(n, a)$, the integral generators $\sqrt{-a}$ and
$\lambda_a = \frac{-1 + \sqrt{-a}}{2}$ with conjugation $\overline{z}$, unit-group and Heegner
UFD/PID properties together with inertness of $2$ for $a \equiv 3 \pmod{8}$, and the connecting
injection $\varphi_{n, a} : X(n, a) \to Y(n, a)$ and its surjectivity regimes.

## Main declarations

* `Papers.«arxiv-2208.02454».quadFormSolutions`,
  `Papers.«arxiv-2208.02454».quadFormSolutionsFinset`,
  `Papers.«arxiv-2208.02454».normSolutions`,
  `Papers.«arxiv-2208.02454».normSolutionsFinset`,
  `Papers.«arxiv-2208.02454».norm_nonneg_ringOfIntegers_neg`,
  `Papers.«arxiv-2208.02454».norm_eq_zero_iff_ringOfIntegers_neg`,
  `Papers.«arxiv-2208.02454».isUnit_iff_norm_eq_one_ringOfIntegers_neg`: solution sets $X(n, a)$
  and $Y(n, a)$, `Finset` counterparts, and basic norm properties.
* `Papers.«arxiv-2208.02454».imagSqrt`, `Papers.«arxiv-2208.02454».imagHalfGen`,
  `Papers.«arxiv-2208.02454».imagConj`: $\sqrt{-a}$, $\lambda_a = \frac{-1 + \sqrt{-a}}{2}$, and
  conjugation $\overline{z}$.
* `Papers.«arxiv-2208.02454».natCard_units_ringOfIntegers_neg`,
  `Papers.«arxiv-2208.02454».eq_one_or_neg_one_of_unit_ringOfIntegers_neg`,
  `Papers.«arxiv-2208.02454».isPrincipalIdealRing_of_mem_heegnerNumbers`,
  `Papers.«arxiv-2208.02454».uniqueFactorizationMonoid_of_mem_heegnerNumbers`: unit structure and
  Heegner PID/UFD properties.
* `Papers.«arxiv-2208.02454».prime_two_ringOfIntegers_of_mod_eight_eq_three`: inertness of $2$
  for squarefree $a \equiv 3 \pmod{8}$.
* `Papers.«arxiv-2208.02454».quadFormToNorm`,
  `Papers.«arxiv-2208.02454».bijective_quadFormToNorm_of_mod_four_eq_one_or_two`,
  `Papers.«arxiv-2208.02454».bijective_quadFormToNorm_of_mod_eight_eq_three_of_even`:
  $\varphi_{n, a} : X(n, a) \to Y(n, a)$ and its surjectivity criteria.

## Source correspondence

* `main.tex` (`arXiv:2208.02454v1`), Section 1 (lines 585–589, 639–656):
  `Papers.«arxiv-2208.02454».quadFormSolutions`, `Papers.«arxiv-2208.02454».normSolutions`,
  `Papers.«arxiv-2208.02454».imagSqrt`, `Papers.«arxiv-2208.02454».imagHalfGen`,
  `Papers.«arxiv-2208.02454».imagConj`, `Papers.«arxiv-2208.02454».quadFormToNorm`,
  `Papers.«arxiv-2208.02454».isPrincipalIdealRing_of_mem_heegnerNumbers`, and
  `Papers.«arxiv-2208.02454».uniqueFactorizationMonoid_of_mem_heegnerNumbers`.
* `main.tex` (`arXiv:2208.02454v1`), Section 2 (line 673):
  `Papers.«arxiv-2208.02454».natCard_units_ringOfIntegers_neg` and
  `Papers.«arxiv-2208.02454».eq_one_or_neg_one_of_unit_ringOfIntegers_neg`.
* `main.tex` (`arXiv:2208.02454v1`), Section 3 (`\label{eqn:ph-a-n}`, lines 706–714, 796–797):
  `Papers.«arxiv-2208.02454».injective_quadFormToNorm`,
  `Papers.«arxiv-2208.02454».bijective_quadFormToNorm_of_mod_four_eq_one_or_two`,
  `Papers.«arxiv-2208.02454».
    ncard_quadFormSolutions_eq_ncard_normSolutions_of_mod_four_eq_one_or_two`,
  `Papers.«arxiv-2208.02454».mem_range_quadFormToNorm_iff_of_mod_four_eq_three`, and
  `Papers.«arxiv-2208.02454».mem_range_quadFormToNorm_iff_two_dvd_sub_one_of_odd`.
* `main.tex` (`arXiv:2208.02454v1`), Lemma `\label{lem:x2ay2even-a3mod8}` (lines 763–768):
  `Papers.«arxiv-2208.02454».prime_two_ringOfIntegers_of_mod_eight_eq_three`,
  `Papers.«arxiv-2208.02454».bijective_quadFormToNorm_of_mod_eight_eq_three_of_even`, and
  `Papers.«arxiv-2208.02454».
    ncard_quadFormSolutions_eq_ncard_normSolutions_of_mod_eight_eq_three_of_even`.
-/

public section

open scoped NumberField

namespace Papers.arxiv_2208_02454

open QuadraticAlgebra

/-- For every nonzero natural number `a`, `((-(a : ℤ)) : ℚ)` is not a square in `ℚ`, enabling
automatic `Field` and `NumberField` synthesis on `QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0`. -/
scoped instance instFactNotIsSquareNegIntCastRat (a : ℕ) [NeZero a] :
    Fact (¬ IsSquare ((-(a : ℤ)) : ℚ)) :=
  ⟨not_isSquare_of_neg (neg_lt_zero.mpr (by exact_mod_cast NeZero.pos a))⟩
private abbrev ImagQuadField (a : ℕ) : Type := QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0


/-! ### Part 1: Solution sets $X(n, a)$ and $Y(n, a)$ -/

section SolutionSets

/-- For natural numbers `n` and `a`, the set $X(n, a)$ of integer pairs `(x, y) : ℤ × ℤ`
satisfying `x ^ 2 + a * y ^ 2 = n`. -/
def quadFormSolutions (n a : ℕ) : Set (ℤ × ℤ) :=
  {p : ℤ × ℤ | p.1 ^ 2 + (a : ℤ) * p.2 ^ 2 = (n : ℤ)}
/-- Definitional unfolding of `quadFormSolutions`. -/
theorem quadFormSolutions_def (n a : ℕ) :
    quadFormSolutions n a = {p : ℤ × ℤ | p.1 ^ 2 + (a : ℤ) * p.2 ^ 2 = (n : ℤ)} := by rfl
@[simp, grind =] theorem mem_quadFormSolutions {n a : ℕ} {p : ℤ × ℤ} :
    p ∈ quadFormSolutions n a ↔ p.1 ^ 2 + (a : ℤ) * p.2 ^ 2 = (n : ℤ) := by rfl
/-- For natural numbers `n` and `a`, the finite set of integer pairs `(x, y) : ℤ × ℤ` in
`[-n, n] × [-n, n]` satisfying `x ^ 2 + a * y ^ 2 = n` (equal to `quadFormSolutions n a` when
`a ≠ 0`). -/
def quadFormSolutionsFinset (n a : ℕ) : Finset (ℤ × ℤ) :=
  {p ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) ×ˢ Finset.Icc (-(n : ℤ)) (n : ℤ) |
    p.1 ^ 2 + (a : ℤ) * p.2 ^ 2 = (n : ℤ)}
/-- Definitional unfolding of `quadFormSolutionsFinset`. -/
theorem quadFormSolutionsFinset_def (n a : ℕ) : quadFormSolutionsFinset n a =
    {p ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) ×ˢ Finset.Icc (-(n : ℤ)) (n : ℤ) |
      p.1 ^ 2 + (a : ℤ) * p.2 ^ 2 = (n : ℤ)} := by rfl
private lemma abs_le_of_sq_le_natCast {z : ℤ} {n : ℕ} (hz : z ^ 2 ≤ (n : ℤ)) :
    -(n : ℤ) ≤ z ∧ z ≤ (n : ℤ) := by
  refine ⟨by by_contra h; have h1 : (n : ℤ) + 1 + z ≤ 0 := by omega
             have h2 : 0 ≤ (n : ℤ) + 1 - z := by omega
             nlinarith [mul_nonpos_of_nonpos_of_nonneg h1 h2],
    by by_contra h; have h1 : 0 ≤ z - ((n : ℤ) + 1) := by omega
       have h2 : 0 ≤ z + ((n : ℤ) + 1) := by omega
       nlinarith [mul_nonneg h1 h2]⟩
@[simp, grind =] theorem mem_quadFormSolutionsFinset {n a : ℕ} [NeZero a] {p : ℤ × ℤ} :
    p ∈ quadFormSolutionsFinset n a ↔ p.1 ^ 2 + (a : ℤ) * p.2 ^ 2 = (n : ℤ) := by
  rw [quadFormSolutionsFinset_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    Finset.mem_Icc]
  refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
  have ha : (1 : ℤ) ≤ (a : ℤ) := by exact_mod_cast NeZero.one_le
  exact ⟨abs_le_of_sq_le_natCast (by nlinarith [sq_nonneg p.2]),
    abs_le_of_sq_le_natCast (by nlinarith [sq_nonneg p.1, sq_nonneg p.2])⟩
@[simp] theorem coe_quadFormSolutionsFinset (n a : ℕ) [NeZero a] :
    (quadFormSolutionsFinset n a : Set (ℤ × ℤ)) = quadFormSolutions n a := by ext p; simp
/-- For `a ≠ 0`, the representation set `quadFormSolutions n a` is finite. -/
theorem finite_quadFormSolutions (n a : ℕ) [NeZero a] : (quadFormSolutions n a).Finite := by
  rw [← coe_quadFormSolutionsFinset]; exact Finset.finite_toSet _
@[simp] theorem ncard_quadFormSolutions_eq_card (n a : ℕ) [NeZero a] :
    (quadFormSolutions n a).ncard = (quadFormSolutionsFinset n a).card := by
  rw [← coe_quadFormSolutionsFinset, Set.ncard_coe_finset]
@[simp] theorem quadFormSolutions_zero_of_neZero (a : ℕ) [NeZero a] :
    quadFormSolutions 0 a = {(0, 0)} := by
  ext ⟨x, y⟩; simp only [mem_quadFormSolutions, Nat.cast_zero, Set.mem_singleton_iff, Prod.mk.injEq]
  have ha : (1 : ℤ) ≤ (a : ℤ) := by exact_mod_cast NeZero.one_le
  exact ⟨fun h ↦ ⟨by nlinarith [sq_nonneg x, sq_nonneg y],
    by nlinarith [sq_nonneg x, sq_nonneg y]⟩, fun ⟨hx, hy⟩ ↦ by simp [hx, hy]⟩
@[simp] theorem quadFormSolutionsFinset_zero (a : ℕ) [NeZero a] :
    quadFormSolutionsFinset 0 a = {(0, 0)} := by
  rw [← Finset.coe_inj, coe_quadFormSolutionsFinset, quadFormSolutions_zero_of_neZero,
    Finset.coe_singleton]
/-- For `a ≠ 0`, the equation `x ^ 2 + a * y ^ 2 = 0` has a single integer solution `(0, 0)`. -/
theorem ncard_quadFormSolutions_zero (a : ℕ) [NeZero a] :
    (quadFormSolutions 0 a).ncard = 1 := by simp
/-- For natural numbers `n` and `a` with `a ≠ 0`, the set $Y(n, a)$ of algebraic integers
`z : 𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0)` whose norm equals `n`. -/
def normSolutions (n a : ℕ) [NeZero a] : Set (𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0)) :=
  {z | Algebra.norm ℤ z = (n : ℤ)}
/-- Definitional unfolding of `normSolutions`. -/
theorem normSolutions_def (n a : ℕ) [NeZero a] : normSolutions n a =
    {z : 𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0) | Algebra.norm ℤ z = (n : ℤ)} := by rfl
@[simp, grind =] theorem mem_normSolutions {n a : ℕ} [NeZero a]
    {z : 𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0)} :
    z ∈ normSolutions n a ↔ Algebra.norm ℤ z = (n : ℤ) := by rfl
private lemma coe_int_norm_apply_neg (a : ℕ) [NeZero a] (z : 𝓞 (ImagQuadField a)) :
    (Algebra.norm ℤ z : ℚ) =
      (z : ImagQuadField a).re ^ 2 + (a : ℚ) * (z : ImagQuadField a).im ^ 2 := by
  have h : Algebra.norm ℚ (z : ImagQuadField a) = QuadraticAlgebra.norm (z : ImagQuadField a) := by
    rw [Algebra.norm_apply, ← det_toLinearMap_eq_norm]; rfl
  rw [Algebra.coe_norm_int, h, QuadraticAlgebra.norm_def]; push_cast; ring
/-- Every element of `𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0)` has nonnegative norm over `ℤ`. -/
theorem norm_nonneg_ringOfIntegers_neg (a : ℕ) [NeZero a]
    (z : 𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0)) : 0 ≤ Algebra.norm ℤ z := by
  have hq : (0 : ℚ) ≤ (Algebra.norm ℤ z : ℚ) := by rw [coe_int_norm_apply_neg]; positivity
  exact_mod_cast hq
/-- An algebraic integer in `𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0)` has norm `0` if and only
if it is `0`. -/
theorem norm_eq_zero_iff_ringOfIntegers_neg {a : ℕ} [NeZero a]
    {z : 𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0)} : Algebra.norm ℤ z = 0 ↔ z = 0 :=
  Algebra.norm_eq_zero_iff
/-- An element of `𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0)` is a unit if and only if its
`ℤ`-norm equals `1`. -/
theorem isUnit_iff_norm_eq_one_ringOfIntegers_neg {a : ℕ} [NeZero a]
    {z : 𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0)} : IsUnit z ↔ Algebra.norm ℤ z = 1 := by
  refine ⟨fun hu ↦ ?_, fun h1 ↦ ?_⟩
  · have hnn := norm_nonneg_ringOfIntegers_neg a z
    rcases Int.isUnit_iff.mp (hu.map (Algebra.norm ℤ)) with h | h <;> omega
  · have hdvd := NumberField.RingOfIntegers.dvd_natAbs_norm z
    rw [h1] at hdvd; exact isUnit_of_dvd_one (by simpa using hdvd)
/-- Every nonzero non-unit in `𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0)` has `ℤ`-norm strictly
greater than `1`. -/
theorem norm_gt_one_of_not_isUnit_ringOfIntegers_neg {a : ℕ} [NeZero a]
    {z : 𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0)} (hz0 : z ≠ 0) (hzu : ¬ IsUnit z) :
    1 < Algebra.norm ℤ z := by
  have := norm_nonneg_ringOfIntegers_neg a z; have := mt norm_eq_zero_iff_ringOfIntegers_neg.mp hz0
  have := mt isUnit_iff_norm_eq_one_ringOfIntegers_neg.mpr hzu; omega
private lemma exists_int_two_re_and_two_mul_im {a : ℕ} [NeZero a] (z : 𝓞 (ImagQuadField a)) :
    (∃ A : ℤ, (A : ℚ) = 2 * (z : ImagQuadField a).re) ∧
      ∃ B : ℤ, (B : ℚ) = 2 * (a : ℚ) * (z : ImagQuadField a).im := by
  let σ : 𝓞 (ImagQuadField a) ≃+* 𝓞 (ImagQuadField a) := NumberField.RingOfIntegers.mapRingEquiv
    (starAlgEquiv (R := ℚ) (a := ((-(a : ℤ)) : ℚ)) (b := 0)).toRingEquiv
  let θ : 𝓞 (ImagQuadField a) :=
    NumberField.integralSqrt (omega_sq_eq_algebraMap_int (d := -(a : ℤ)))
  have hθ : (θ : ImagQuadField a) = ω := by
    let K' := QuadraticAlgebra ℚ ((-a : ℤ) : ℚ) 0
    have h : (NumberField.integralSqrt (omega_sq_eq_algebraMap_int (d := -(a : ℤ))) : K') = ω := by
      rw [NumberField.RingOfIntegers.coe_eq_algebraMap, NumberField.algebraMap_integralSqrt]
    exact h
  have hint {q : ℚ} {w : 𝓞 (ImagQuadField a)} (hw : (⟨q, 0⟩ : ImagQuadField a) = (w : _)) :
      ∃ m : ℤ, (m : ℚ) = q := by
    have h1 : algebraMap ℚ (ImagQuadField a) q = ⟨q, 0⟩ := by ext <;> simp
    have hwint : IsIntegral ℤ (algebraMap ℚ (ImagQuadField a) q) := (h1.trans hw) ▸ w.isIntegral_coe
    exact IsIntegrallyClosed.isIntegral_iff.mp ((isIntegral_algHom_iff
      (IsScalarTower.toAlgHom ℤ ℚ (ImagQuadField a))
      (FaithfulSMul.algebraMap_injective ℚ _)).mp hwint)
  refine ⟨hint (w := z + σ z) ?_, hint (w := -(z - σ z) * θ) ?_⟩
  · change (⟨_, 0⟩ : ImagQuadField a) = (z : ImagQuadField a) + star (z : ImagQuadField a)
    ext <;> simp [two_mul]
  · have hmul : (((-(z - σ z) * θ : 𝓞 (ImagQuadField a)) : ImagQuadField a)) =
        -((z : ImagQuadField a) - star (z : ImagQuadField a)) * ω := by
      simp [σ, ← hθ, NumberField.RingOfIntegers.coe_eq_algebraMap]
    rw [hmul]; ext <;> simp; ring
/-- For every `n` and `a ≠ 0`, the norm-fiber set `normSolutions n a` is finite. -/
theorem finite_normSolutions (n a : ℕ) [NeZero a] : (normSolutions n a).Finite := by
  have ha0 : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne a)
  let M : ℕ := 4 * a * n
  have hbox : (Set.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Set.Icc (-(M : ℤ)) (M : ℤ)).Finite :=
    (Set.finite_Icc _ _).prod (Set.finite_Icc _ _)
  let coords : 𝓞 (ImagQuadField a) → ℤ × ℤ := fun z ↦
    ((exists_int_two_re_and_two_mul_im z).1.choose, (exists_int_two_re_and_two_mul_im z).2.choose)
  refine (Set.finite_image_iff (f := coords) ?_).mp (hbox.subset ?_)
  · intro z₁ _ z₂ _ hEq
    have hA₁ := (exists_int_two_re_and_two_mul_im z₁).1.choose_spec
    have hB₁ := (exists_int_two_re_and_two_mul_im z₁).2.choose_spec
    have hA₂ := (exists_int_two_re_and_two_mul_im z₂).1.choose_spec
    have hB₂ := (exists_int_two_re_and_two_mul_im z₂).2.choose_spec
    have hEq1 : (((coords z₁).1 : ℤ) : ℚ) = (coords z₂).1 := by exact_mod_cast congrArg Prod.fst hEq
    have hEq2 : (((coords z₁).2 : ℤ) : ℚ) = (coords z₂).2 := by exact_mod_cast congrArg Prod.snd hEq
    dsimp only [coords] at hEq1 hEq2
    exact NumberField.RingOfIntegers.ext (QuadraticAlgebra.ext (by linarith)
      (mul_left_cancel₀ (mul_ne_zero two_ne_zero ha0) (by linarith)))
  · rintro _ ⟨z, hz, rfl⟩
    have hA := (exists_int_two_re_and_two_mul_im z).1.choose_spec
    have hB := (exists_int_two_re_and_two_mul_im z).2.choose_spec
    have hnorm : ((a : ℤ) * (coords z).1 ^ 2 + (coords z).2 ^ 2 : ℚ) = (M : ℕ) := by
      have hzQ : ((n : ℤ) : ℚ) =
          (z : ImagQuadField a).re ^ 2 + (a : ℚ) * (z : ImagQuadField a).im ^ 2 := by
        rw [← mem_normSolutions.mp hz, coe_int_norm_apply_neg]
      dsimp only [M, coords]; push_cast; rw [hA, hB]; linear_combination 4 * (a : ℚ) * hzQ.symm
    have hZ : (a : ℤ) * (coords z).1 ^ 2 + (coords z).2 ^ 2 = (M : ℤ) := by exact_mod_cast hnorm
    have ha1 : (1 : ℤ) ≤ (a : ℤ) := by exact_mod_cast NeZero.one_le
    exact ⟨abs_le_of_sq_le_natCast (by nlinarith [sq_nonneg (coords z).1, sq_nonneg (coords z).2]),
      abs_le_of_sq_le_natCast (by nlinarith [sq_nonneg (coords z).1, sq_nonneg (coords z).2])⟩
/-- Finite set of elements of `𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0)` of norm `n`. -/
noncomputable def normSolutionsFinset (n a : ℕ) [NeZero a] :
    Finset (𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0)) := (finite_normSolutions n a).toFinset
/-- Definitional unfolding of `normSolutionsFinset`. -/
theorem normSolutionsFinset_def (n a : ℕ) [NeZero a] :
    normSolutionsFinset n a = (finite_normSolutions n a).toFinset := by rfl
@[simp, grind =] theorem mem_normSolutionsFinset {n a : ℕ} [NeZero a]
    {z : 𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0)} :
    z ∈ normSolutionsFinset n a ↔ Algebra.norm ℤ z = (n : ℤ) := by
  rw [normSolutionsFinset_def, Set.Finite.mem_toFinset, mem_normSolutions]
@[simp] theorem coe_normSolutionsFinset (n a : ℕ) [NeZero a] :
    (normSolutionsFinset n a : Set (𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0))) =
      normSolutions n a := by exact (finite_normSolutions n a).coe_toFinset
@[simp] theorem ncard_normSolutions_eq_card (n a : ℕ) [NeZero a] :
    (normSolutions n a).ncard = (normSolutionsFinset n a).card := by
  rw [← coe_normSolutionsFinset, Set.ncard_coe_finset]
@[simp] theorem normSolutions_zero (a : ℕ) [NeZero a] : normSolutions 0 a = {0} := by ext z; simp
@[simp] theorem normSolutionsFinset_zero (a : ℕ) [NeZero a] : normSolutionsFinset 0 a = {0} := by
  rw [← Finset.coe_inj, coe_normSolutionsFinset, normSolutions_zero, Finset.coe_singleton]
/-- For `a ≠ 0`, `0` is the unique element of `𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0)` of
norm `0`. -/
theorem ncard_normSolutions_zero (a : ℕ) [NeZero a] : (normSolutions 0 a).ncard = 1 := by
  simp
/-- Equivalence between units of `𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0)` and
`normSolutions 1 a`. -/
noncomputable def unitsEquivNormSolutionsOne (a : ℕ) [NeZero a] :
    (𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0))ˣ ≃ normSolutions 1 a where
  toFun u := ⟨u, (mem_normSolutions.trans (by simp)).mpr
    (isUnit_iff_norm_eq_one_ringOfIntegers_neg.mp u.isUnit)⟩
  invFun z := (isUnit_iff_norm_eq_one_ringOfIntegers_neg.mpr
    (by have hz := z.2; rwa [mem_normSolutions, Nat.cast_one] at hz)).unit
  left_inv u := Units.ext rfl
  right_inv z := Subtype.ext rfl
/-- The cardinality of `normSolutions 1 a` equals the number of units of
`𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0)`. -/
theorem ncard_normSolutions_one (a : ℕ) [NeZero a] :
    (normSolutions 1 a).ncard = Nat.card (𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0))ˣ := by
  rw [Set.ncard_def]; exact Nat.card_congr (unitsEquivNormSolutionsOne a).symm

end SolutionSets

/-! ### Part 2: Integral generators $\sqrt{-a}$, $\lambda_a$, conjugation, and coordinates -/

section GeneratorsAndConjugation
private lemma coe_intCast_add_intCast_mul {a : ℕ} [NeZero a] (b c : ℤ) (g : 𝓞 (ImagQuadField a)) :
    (((b : 𝓞 (ImagQuadField a)) + c * g : 𝓞 (ImagQuadField a)) : ImagQuadField a) =
      (b : ImagQuadField a) + (c : ImagQuadField a) * (g : ImagQuadField a) := by
  simp [NumberField.RingOfIntegers.coe_eq_algebraMap]
/-- The integral square root $\sqrt{-a}$ in `𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0)`. -/
noncomputable def imagSqrt (a : ℕ) [NeZero a] : 𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0) :=
  NumberField.integralSqrt (omega_sq_eq_algebraMap_int (d := -(a : ℤ)))
/-- Definitional unfolding of `imagSqrt`. -/
theorem imagSqrt_def (a : ℕ) [NeZero a] :
    imagSqrt a = NumberField.integralSqrt (omega_sq_eq_algebraMap_int (d := -(a : ℤ))) := by rfl
@[simp] theorem coe_imagSqrt (a : ℕ) [NeZero a] :
    (imagSqrt a : QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0) = ω := by
  let K' := QuadraticAlgebra ℚ ((-a : ℤ) : ℚ) 0
  have h : (NumberField.integralSqrt (omega_sq_eq_algebraMap_int (d := -(a : ℤ))) : K') = ω := by
    rw [NumberField.RingOfIntegers.coe_eq_algebraMap, NumberField.algebraMap_integralSqrt]
  rw [imagSqrt_def]; exact h
@[simp] theorem imagSqrt_sq (a : ℕ) [NeZero a] :
    imagSqrt a ^ 2 = -(a : 𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0)) := by simp [imagSqrt_def]
/-- In `𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0)`, the `ℤ`-norm of `x + y * imagSqrt a` is
`x ^ 2 + a * y ^ 2`. -/
theorem norm_intCast_add_intCast_mul_imagSqrt (a : ℕ) [NeZero a] (x y : ℤ) :
    Algebra.norm ℤ ((x : 𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0)) + y * imagSqrt a) =
      x ^ 2 + (a : ℤ) * y ^ 2 := by
  have hQ : (Algebra.norm ℤ ((x : 𝓞 (ImagQuadField a)) + y * imagSqrt a) : ℚ) =
      ((x ^ 2 + (a : ℤ) * y ^ 2 : ℤ) : ℚ) := by
    rw [coe_int_norm_apply_neg, coe_intCast_add_intCast_mul, coe_imagSqrt]; simp
  exact_mod_cast hQ
/-- For `a % 4 = 3`, the half-integral generator $\lambda_a = \frac{-1 + \sqrt{-a}}{2}$ in
`𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0)`. -/
noncomputable def imagHalfGen (a : ℕ) [NeZero a] (ha4 : a % 4 = 3) :
    𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0) :=
  (NumberField.halfGen (minpoly_integralSqrt_omega (d := -(a : ℤ))) (by omega) :
    𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0)) - 1
/-- Definitional unfolding of `imagHalfGen`. -/
theorem imagHalfGen_def (a : ℕ) [NeZero a] (ha4 : a % 4 = 3) : imagHalfGen a ha4 =
    (NumberField.halfGen (minpoly_integralSqrt_omega (d := -(a : ℤ))) (by omega) :
      𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0)) - 1 := by rfl
@[simp] theorem coe_imagHalfGen (a : ℕ) [NeZero a] (ha4 : a % 4 = 3) :
    (imagHalfGen a ha4 : QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0) = ⟨-1 / 2, 1 / 2⟩ := by
  let K' := QuadraticAlgebra ℚ ((-a : ℤ) : ℚ) 0
  have h : ((NumberField.halfGen (minpoly_integralSqrt_omega (d := -(a : ℤ))) (by omega) :
      𝓞 K') : K') = (1 + ω) / 2 := by
    rw [NumberField.coe_halfGen, NumberField.RingOfIntegers.coe_eq_algebraMap,
      NumberField.algebraMap_integralSqrt]
  have h' : ((NumberField.halfGen (minpoly_integralSqrt_omega (d := -(a : ℤ))) (by omega) :
      𝓞 (ImagQuadField a)) : ImagQuadField a) = (1 + ω) / 2 := h
  rw [imagHalfGen_def]
  change ((NumberField.halfGen (minpoly_integralSqrt_omega (d := -(a : ℤ))) (by omega) :
      𝓞 (ImagQuadField a)) : ImagQuadField a) - 1 = ⟨-1 / 2, 1 / 2⟩
  have h2 : ((1 + ω) / 2 : ImagQuadField a) = ⟨1 / 2, 1 / 2⟩ := by
    rw [div_eq_iff two_ne_zero]; ext <;> norm_num
  rw [h', h2]; ext <;> norm_num
/-- Identity `1 + 2 * λ_a = √(-a)` in `𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0)` when
`a % 4 = 3`. -/
theorem one_add_two_mul_imagHalfGen (a : ℕ) [NeZero a] (ha4 : a % 4 = 3) :
    1 + 2 * imagHalfGen a ha4 = imagSqrt a := by
  apply NumberField.RingOfIntegers.ext
  change (1 : ImagQuadField a) + 2 * (imagHalfGen a ha4 : ImagQuadField a) =
    (imagSqrt a : ImagQuadField a)
  rw [coe_imagHalfGen, coe_imagSqrt]; ext <;> norm_num
/-- Minimal quadratic relation `λ_a ^ 2 + λ_a + (a + 1) / 4 = 0` in
`𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0)` when `a % 4 = 3`. -/
theorem imagHalfGen_sq_add_self (a : ℕ) [NeZero a] (ha4 : a % 4 = 3) :
    imagHalfGen a ha4 ^ 2 + imagHalfGen a ha4 +
      (((a + 1) / 4 : ℕ) : 𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0)) = 0 := by
  have hdiv : (((a + 1) / 4 : ℕ) : ℚ) = ((a : ℚ) + 1) / 4 := by
    have hQ : (4 : ℚ) * (((a + 1) / 4 : ℕ) : ℚ) = (a : ℚ) + 1 := by exact_mod_cast (by omega :
      4 * ((a + 1) / 4) = a + 1)
    linarith
  apply NumberField.RingOfIntegers.ext
  change (imagHalfGen a ha4 : ImagQuadField a) ^ 2 + (imagHalfGen a ha4 : ImagQuadField a) +
    (((a + 1) / 4 : ℕ) : ImagQuadField a) = 0
  rw [coe_imagHalfGen, sq]; ext <;> simp [hdiv] <;> ring
/-- For `a % 4 = 3`, the `ℤ`-norm of `b + c * imagHalfGen a ha4` equals
`b ^ 2 - b * c + ((a + 1) / 4) * c ^ 2`. -/
theorem norm_intCast_add_intCast_mul_imagHalfGen (a : ℕ) [NeZero a] (ha4 : a % 4 = 3) (b c : ℤ) :
    Algebra.norm ℤ ((b : 𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0)) + c * imagHalfGen a ha4) =
      b ^ 2 - b * c + (((a + 1) / 4 : ℕ) : ℤ) * c ^ 2 := by
  set q₀ : ℕ := (a + 1) / 4
  have hdiv : (q₀ : ℚ) = ((a : ℚ) + 1) / 4 := by
    have hQ : (4 : ℚ) * (q₀ : ℚ) = (a : ℚ) + 1 := by exact_mod_cast (by omega : 4 * q₀ = a + 1)
    linarith
  have hQ : (Algebra.norm ℤ ((b : 𝓞 (ImagQuadField a)) + c * imagHalfGen a ha4) : ℚ) =
      ((b ^ 2 - b * c + (q₀ : ℤ) * c ^ 2 : ℤ) : ℚ) := by
    rw [coe_int_norm_apply_neg, coe_intCast_add_intCast_mul, coe_imagHalfGen]; simp [hdiv]; ring
  exact_mod_cast hQ
/-- Uniqueness of coordinates in `x + y * imagSqrt a`. -/
theorem intCast_add_intCast_mul_imagSqrt_eq_iff {a : ℕ} [NeZero a] {x₁ y₁ x₂ y₂ : ℤ} :
    (x₁ : 𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0)) + y₁ * imagSqrt a =
      (x₂ : 𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0)) + y₂ * imagSqrt a ↔
      x₁ = x₂ ∧ y₁ = y₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨hx, hy⟩ ↦ by rw [hx, hy]⟩
  have hK := congrArg (fun z : 𝓞 (ImagQuadField a) ↦ (z : ImagQuadField a)) h
  rw [coe_intCast_add_intCast_mul, coe_intCast_add_intCast_mul, coe_imagSqrt] at hK
  exact ⟨by exact_mod_cast (by simpa using congrArg QuadraticAlgebra.re hK : (x₁ : ℚ) = x₂),
    by exact_mod_cast (by simpa using congrArg QuadraticAlgebra.im hK : (y₁ : ℚ) = y₂)⟩
/-- Uniqueness of coordinates in `b + c * imagHalfGen a ha4`. -/
theorem intCast_add_intCast_mul_imagHalfGen_eq_iff {a : ℕ} [NeZero a] (ha4 : a % 4 = 3)
    {b₁ c₁ b₂ c₂ : ℤ} :
    (b₁ : 𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0)) + c₁ * imagHalfGen a ha4 =
      (b₂ : 𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0)) + c₂ * imagHalfGen a ha4 ↔
      b₁ = b₂ ∧ c₁ = c₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨hb, hc⟩ ↦ by rw [hb, hc]⟩
  have hK := congrArg (fun z : 𝓞 (ImagQuadField a) ↦ (z : ImagQuadField a)) h
  rw [coe_intCast_add_intCast_mul, coe_intCast_add_intCast_mul, coe_imagHalfGen] at hK
  have hre := congrArg QuadraticAlgebra.re hK; have him := congrArg QuadraticAlgebra.im hK
  simp only [re_add, re_mul, re_intCast, im_intCast, im_add, im_mul] at hre him
  exact ⟨by exact_mod_cast (by linarith : (b₁ : ℚ) = b₂),
    by exact_mod_cast (by linarith : (c₁ : ℚ) = c₂)⟩
/-- When `a` is squarefree and `a % 4 = 1` or `a % 4 = 2`, every element of
`𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0)` has integral coordinates `x + y * imagSqrt a`. -/
theorem exists_intCast_add_intCast_mul_imagSqrt {a : ℕ} [NeZero a] (hsf : Squarefree a)
    (ha4 : a % 4 = 1 ∨ a % 4 = 2) (z : 𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0)) :
    ∃ x y : ℤ, z = (x : 𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0)) + y * imagSqrt a := by
  have hsf' : Squarefree (-(a : ℤ)) := (Int.squarefree_natCast.mpr hsf).neg
  have hd4 : (-(a : ℤ)) % 4 ≠ 1 := by omega
  let w := ringOfIntegersEquiv hsf' hd4 z; refine ⟨w.re, w.im, NumberField.RingOfIntegers.ext ?_⟩
  have hre : (w.re : ℚ) = (z : ImagQuadField a).re := ringOfIntegersEquiv_apply_re hsf' hd4 z
  have him : (w.im : ℚ) = (z : ImagQuadField a).im := ringOfIntegersEquiv_apply_im hsf' hd4 z
  rw [coe_intCast_add_intCast_mul, coe_imagSqrt]; ext <;> simp [hre, him]
@[simp] theorem intCast_dvd_intCast_add_intCast_mul_imagSqrt_iff {a : ℕ} [NeZero a]
    (hsf : Squarefree a) (ha4 : a % 4 = 1 ∨ a % 4 = 2) {m x y : ℤ} :
    (m : 𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0)) ∣
      (x : 𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0)) + y * imagSqrt a ↔ m ∣ x ∧ m ∣ y := by
  refine ⟨fun ⟨z, hz⟩ ↦ ?_,
    fun ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ ↦ ⟨u + v * imagSqrt a, by rw [hu, hv]; push_cast; ring⟩⟩
  obtain ⟨u, v, rfl⟩ := exists_intCast_add_intCast_mul_imagSqrt hsf ha4 z
  have hEq : (x : 𝓞 (ImagQuadField a)) + y * imagSqrt a =
      ((m * u : ℤ) : 𝓞 (ImagQuadField a)) + (m * v : ℤ) * imagSqrt a := by rw [hz]; push_cast; ring
  obtain ⟨hx, hy⟩ := intCast_add_intCast_mul_imagSqrt_eq_iff.mp hEq; exact ⟨⟨u, hx⟩, ⟨v, hy⟩⟩
/-- When `a` is squarefree and `a % 4 = 3`, every element of
`𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0)` has integral coordinates `b + c * imagHalfGen a ha4`. -/
theorem exists_intCast_add_intCast_mul_imagHalfGen {a : ℕ} [NeZero a] (hsf : Squarefree a)
    (ha4 : a % 4 = 3) (z : 𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0)) :
    ∃ b c : ℤ, z = (b : 𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0)) + c * imagHalfGen a ha4 := by
  have hsf' : Squarefree (-(a : ℤ)) := (Int.squarefree_natCast.mpr hsf).neg
  have hd4 : (-(a : ℤ)) % 4 = 1 := by omega
  let w := ringOfIntegersEquivHalf hsf' hd4 z
  refine ⟨w.re + w.im, w.im, NumberField.RingOfIntegers.ext ?_⟩
  have hre : (w.re : ℚ) = (z : ImagQuadField a).re - (z : ImagQuadField a).im :=
    ringOfIntegersEquivHalf_apply_re hsf' hd4 z
  have him : (w.im : ℚ) = 2 * (z : ImagQuadField a).im :=
    ringOfIntegersEquivHalf_apply_im hsf' hd4 z
  rw [coe_intCast_add_intCast_mul, coe_imagHalfGen]; ext <;> simp <;> linarith
@[simp] theorem intCast_dvd_intCast_add_intCast_mul_imagHalfGen_iff {a : ℕ} [NeZero a]
    (hsf : Squarefree a) (ha4 : a % 4 = 3) {m b c : ℤ} :
    (m : 𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0)) ∣
      (b : 𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0)) + c * imagHalfGen a ha4 ↔ m ∣ b ∧ m ∣ c := by
  refine ⟨fun ⟨z, hz⟩ ↦ ?_,
    fun ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ ↦ ⟨u + v * imagHalfGen a ha4, by rw [hu, hv]; push_cast; ring⟩⟩
  obtain ⟨u, v, rfl⟩ := exists_intCast_add_intCast_mul_imagHalfGen hsf ha4 z
  have hEq : (b : 𝓞 (ImagQuadField a)) + c * imagHalfGen a ha4 =
      ((m * u : ℤ) : 𝓞 (ImagQuadField a)) + (m * v : ℤ) * imagHalfGen a ha4 := by
    rw [hz]; push_cast; ring
  obtain ⟨hb, hc⟩ := (intCast_add_intCast_mul_imagHalfGen_eq_iff ha4).mp hEq
  exact ⟨⟨u, hb⟩, ⟨v, hc⟩⟩
/-- Quadratic conjugation $z \mapsto \overline{z}$ on `𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0)`,
restricting the quadratic involution `star` of `QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0`. -/
noncomputable def imagConj (a : ℕ) [NeZero a] :
    𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0) ≃+* 𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0) :=
  NumberField.RingOfIntegers.mapRingEquiv
    (starAlgEquiv (R := ℚ) (a := ((-(a : ℤ)) : ℚ)) (b := 0)).toRingEquiv
/-- Definitional unfolding of `imagConj`. -/
theorem imagConj_def (a : ℕ) [NeZero a] : imagConj a = NumberField.RingOfIntegers.mapRingEquiv
    (starAlgEquiv (R := ℚ) (a := ((-(a : ℤ)) : ℚ)) (b := 0)).toRingEquiv := by rfl
@[simp] theorem coe_imagConj (a : ℕ) [NeZero a] (z : 𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0)) :
    (imagConj a z : QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0) =
      star (z : QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0) := by rfl
@[simp] theorem imagConj_symm (a : ℕ) [NeZero a] : (imagConj a).symm = imagConj a := by
  refine RingEquiv.ext fun z ↦ NumberField.RingOfIntegers.ext ?_; rw [imagConj_def]; rfl
@[simp] theorem imagConj_imagConj (a : ℕ) [NeZero a]
    (z : 𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0)) : imagConj a (imagConj a z) = z := by
  apply NumberField.RingOfIntegers.ext; simp
/-- The product of `z` with its quadratic conjugate `imagConj a z` equals
`(Algebra.norm ℤ z : 𝓞 K)`. -/
theorem mul_imagConj_eq_norm (a : ℕ) [NeZero a] (z : 𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0)) :
    z * imagConj a z = (Algebra.norm ℤ z : 𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0)) := by
  apply NumberField.RingOfIntegers.ext
  change (z : ImagQuadField a) * star (z : ImagQuadField a) =
    ((Algebra.norm ℤ z : ℤ) : ImagQuadField a)
  have hN : QuadraticAlgebra.norm (z : ImagQuadField a) = (Algebra.norm ℤ z : ℚ) := by
    rw [Algebra.coe_norm_int, Algebra.norm_apply, ← det_toLinearMap_eq_norm]; rfl
  rw [← algebraMap_norm_eq_mul_star, hN, eq_ratCast, Rat.cast_intCast]
@[simp] theorem norm_imagConj (a : ℕ) [NeZero a] (z : 𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0)) :
    Algebra.norm ℤ (imagConj a z) = Algebra.norm ℤ z := by
  have hQ : (Algebra.norm ℤ (imagConj a z) : ℚ) = (Algebra.norm ℤ z : ℚ) := by
    rw [coe_int_norm_apply_neg, coe_int_norm_apply_neg, coe_imagConj]; simp
  exact_mod_cast hQ
@[simp] theorem imagConj_imagSqrt (a : ℕ) [NeZero a] : imagConj a (imagSqrt a) = -imagSqrt a := by
  apply NumberField.RingOfIntegers.ext
  change star (imagSqrt a : ImagQuadField a) = -(imagSqrt a : ImagQuadField a)
  rw [coe_imagSqrt]; ext <;> simp
@[simp] theorem imagConj_imagHalfGen (a : ℕ) [NeZero a] (ha4 : a % 4 = 3) :
    imagConj a (imagHalfGen a ha4) = -1 - imagHalfGen a ha4 := by
  apply NumberField.RingOfIntegers.ext
  change star (imagHalfGen a ha4 : ImagQuadField a) =
    (-1 : ImagQuadField a) - (imagHalfGen a ha4 : ImagQuadField a)
  rw [coe_imagHalfGen]; ext <;> norm_num
@[simp] theorem prime_imagConj_iff {a : ℕ} [NeZero a]
    {z : 𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0)} : Prime (imagConj a z) ↔ Prime z :=
  MulEquiv.prime_iff (imagConj a).toMulEquiv

end GeneratorsAndConjugation

/-! ### Part 3: Units, Heegner PID/UFD instances, and UFD arithmetic for $a \ge 11$ -/

section UnitsAndHeegner

/-- For squarefree `a ≠ 0`, the unit group `𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0)ˣ` has
order `4` if `a = 1`, `6` if `a = 3`, and `2` otherwise. -/
theorem natCard_units_ringOfIntegers_neg {a : ℕ} [NeZero a] (hsf : Squarefree a) :
    Nat.card (𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0))ˣ =
      if a = 1 then 4 else if a = 3 then 6 else 2 := by
  have : NumberField.IsTotallyComplex (ImagQuadField a) :=
    isTotallyComplex_iff.mpr (neg_lt_zero.mpr (by exact_mod_cast NeZero.pos a))
  have hcard : Nat.card (𝓞 (ImagQuadField a))ˣ =
      if -(a : ℤ) = -1 then 4 else if -(a : ℤ) = -3 then 6 else 2 :=
    TauCeti.NumberField.Units.card_units_of_isTotallyComplex (QuadraticAlgebra.finrank_eq_two _ _)
      (minpoly_integralSqrt_omega (d := -(a : ℤ))) (Int.squarefree_natCast.mpr hsf).neg
  have h1 : (-(a : ℤ) = -1) ↔ a = 1 := by omega
  have h3 : (-(a : ℤ) = -3) ↔ a = 3 := by omega
  simp only [hcard, h1, h3]
/-- For squarefree `a` with `a ≠ 1` and `a ≠ 3`, every unit of
`𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0)` is `1` or `-1`. -/
theorem eq_one_or_neg_one_of_unit_ringOfIntegers_neg {a : ℕ} [NeZero a] (hsf : Squarefree a)
    (ha1 : a ≠ 1) (ha3 : a ≠ 3) (u : (𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0))ˣ) :
    (u : 𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0)) = 1 ∨
      (u : 𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0)) = -1 := by
  let K' := QuadraticAlgebra ℚ ((-a : ℤ) : ℚ) 0
  have : NumberField.IsTotallyComplex K' :=
    isTotallyComplex_iff.mpr (by exact_mod_cast neg_lt_zero.mpr (Nat.cast_pos.mpr (NeZero.pos a)))
  have hsf' : Squarefree (-(a : ℤ)) := (Int.squarefree_natCast.mpr hsf).neg
  have hdisc : NumberField.discr K' ≠ -4 ∧ NumberField.discr K' ≠ -3 := by
    by_cases hd4 : (-(a : ℤ)) % 4 = 1
    · rw [discr_eq_of_mod_four_eq_one hsf' hd4]; omega
    · rw [discr_eq_four_mul_of_mod_four_ne_one hsf' hd4]; omega
  rcases TauCeti.NumberField.Units.eq_one_or_neg_one_of_isTotallyComplex
      (QuadraticAlgebra.finrank_eq_two _ _) hdisc.1 hdisc.2 (u : (𝓞 K')ˣ) with h | h
  · exact Or.inl (congrArg Units.val h)
  · exact Or.inr (congrArg Units.val h)
/-- Every Heegner number is nonzero. -/
theorem neZero_of_mem_heegnerNumbers {a : ℕ} (ha : a ∈ TauCeti.heegnerNumbers) : NeZero a := by
  rw [TauCeti.mem_heegnerNumbers] at ha; exact ⟨by omega⟩
/-- For every Heegner number `a`, `𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0)` is a principal ideal
ring. -/
theorem isPrincipalIdealRing_of_mem_heegnerNumbers {a : ℕ} [NeZero a]
    (ha : a ∈ TauCeti.heegnerNumbers) :
    IsPrincipalIdealRing (𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0)) :=
  NumberField.classNumber_eq_one_iff.mp (TauCeti.classNumber_eq_one_of_mem_heegnerNumbers ha)
/-- For every Heegner number `a`, `𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0)` is a unique
factorization domain. -/
theorem uniqueFactorizationMonoid_of_mem_heegnerNumbers {a : ℕ} [NeZero a]
    (ha : a ∈ TauCeti.heegnerNumbers) :
    UniqueFactorizationMonoid (𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0)) :=
  NumberField.classNumber_eq_one_iff_uniqueFactorizationMonoid.mp
    (TauCeti.classNumber_eq_one_of_mem_heegnerNumbers ha)
/-- For any squarefree natural number `a` with `a % 8 = 3`, the rational prime `2` remains prime in
`𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0)`. -/
theorem prime_two_ringOfIntegers_of_mod_eight_eq_three {a : ℕ} [NeZero a] (hsf : Squarefree a)
    (ha8 : a % 8 = 3) : Prime (2 : 𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hsf' : Squarefree (-(a : ℤ)) := (Int.squarefree_natCast.mpr hsf).neg
  have hmax : (Ideal.span {(2 : 𝓞 (ImagQuadField a))}).IsMaximal := by
    refine (isMaximal_span_natCast_iff_of_mod_four_eq_one (d := -(a : ℤ)) (p := 2) hsf'
      (by omega)).mpr fun r ↦ ?_
    rw [show ((-(a : ℤ)) - 1) / 4 = -2 * ((a / 8 : ℕ) : ℤ) - 1 by omega]
    rcases Int.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact fun ⟨m, hm⟩ ↦ by
        have : 2 * (2 * k ^ 2 - k + (a / 8 : ℕ)) + 1 = 2 * m := by linear_combination hm
        omega
    · exact fun ⟨m, hm⟩ ↦ by
        have : 2 * (2 * k ^ 2 + k + (a / 8 : ℕ)) + 1 = 2 * m := by linear_combination hm
        omega
  exact (Ideal.span_singleton_prime two_ne_zero).mp hmax.isPrime

end UnitsAndHeegner

/-! ### Part 4: Connecting map $\varphi_{n, a} : X(n, a) \to Y(n, a)$ and surjectivity -/

section ConnectingMap

/-- The canonical map $\varphi_{n, a} : X(n, a) \to Y(n, a)$ sending `(x, y)` with
`x ^ 2 + a * y ^ 2 = n` to `x + y * imagSqrt a`. -/
noncomputable def quadFormToNorm (n a : ℕ) [NeZero a] : quadFormSolutions n a → normSolutions n a :=
  fun p ↦ ⟨(p.1.1 : 𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0)) + p.1.2 * imagSqrt a, by
    rw [mem_normSolutions, norm_intCast_add_intCast_mul_imagSqrt]; exact p.2⟩
/-- Definitional unfolding of `quadFormToNorm`. -/
theorem quadFormToNorm_def (n a : ℕ) [NeZero a] : quadFormToNorm n a = fun p ↦
    ⟨(p.1.1 : 𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0)) + p.1.2 * imagSqrt a, by
      rw [mem_normSolutions, norm_intCast_add_intCast_mul_imagSqrt]; exact p.2⟩ := by rfl
@[simp] theorem coe_quadFormToNorm_apply {n a : ℕ} [NeZero a] (p : quadFormSolutions n a) :
    ((quadFormToNorm n a p : normSolutions n a) : 𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0)) =
      (p.1.1 : 𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0)) + p.1.2 * imagSqrt a := by rfl
/-- For every `n` and `a ≠ 0`, `quadFormToNorm n a` is injective. -/
theorem injective_quadFormToNorm (n a : ℕ) [NeZero a] :
    Function.Injective (quadFormToNorm n a) := by
  intro p q h
  have hval := intCast_add_intCast_mul_imagSqrt_eq_iff.mp
    (congrArg (fun z : normSolutions n a ↦ (z.1 : 𝓞 (ImagQuadField a))) h)
  exact Subtype.ext (Prod.ext hval.1 hval.2)
/-- When `a` is squarefree with `a % 4 = 1` or `a % 4 = 2`, `quadFormToNorm n a` is bijective. -/
theorem bijective_quadFormToNorm_of_mod_four_eq_one_or_two (n : ℕ) {a : ℕ} [NeZero a]
    (hsf : Squarefree a) (ha4 : a % 4 = 1 ∨ a % 4 = 2) :
    Function.Bijective (quadFormToNorm n a) := by
  refine ⟨injective_quadFormToNorm n a, fun z ↦ ?_⟩
  obtain ⟨x, y, hz⟩ := exists_intCast_add_intCast_mul_imagSqrt hsf ha4 z.1
  refine ⟨⟨(x, y), ?_⟩, Subtype.ext hz.symm⟩
  rw [mem_quadFormSolutions, ← norm_intCast_add_intCast_mul_imagSqrt, ← hz]; exact z.2
/-- When `a` is squarefree with `a % 4 = 1` or `a % 4 = 2`, `|X(n, a)| = |Y(n, a)|`. -/
theorem ncard_quadFormSolutions_eq_ncard_normSolutions_of_mod_four_eq_one_or_two (n : ℕ) {a : ℕ}
    [NeZero a] (hsf : Squarefree a) (ha4 : a % 4 = 1 ∨ a % 4 = 2) :
    (quadFormSolutions n a).ncard = (normSolutions n a).ncard := by
  rw [Set.ncard_def, Set.ncard_def]
  exact Nat.card_congr (Equiv.ofBijective _
    (bijective_quadFormToNorm_of_mod_four_eq_one_or_two n hsf ha4))
/-- For `a % 4 = 3`, an element `z : normSolutions n a` lies in the range of `quadFormToNorm n a`
if and only if `z = b + (2 * y) * imagHalfGen a ha4` for some integers `b` and `y`. -/
theorem mem_range_quadFormToNorm_iff_of_mod_four_eq_three {n a : ℕ} [NeZero a]
    (ha4 : a % 4 = 3) (z : normSolutions n a) :
    z ∈ Set.range (quadFormToNorm n a) ↔
      ∃ b y : ℤ, (z : 𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0)) =
        (b : 𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0)) + (2 * y : ℤ) * imagHalfGen a ha4 := by
  constructor
  · rintro ⟨⟨⟨x, y⟩, _⟩, rfl⟩
    exact ⟨x + y, y, by rw [coe_quadFormToNorm_apply, ← one_add_two_mul_imagHalfGen a ha4]
                        push_cast; ring⟩
  · rintro ⟨b, y, hz⟩
    have hsub : (z : 𝓞 (ImagQuadField a)) =
        ((b - y : ℤ) : 𝓞 (ImagQuadField a)) + y * imagSqrt a := by
      rw [hz, ← one_add_two_mul_imagHalfGen a ha4]; push_cast; ring
    refine ⟨⟨(b - y, y), ?_⟩, Subtype.ext hsub.symm⟩
    rw [mem_quadFormSolutions, ← norm_intCast_add_intCast_mul_imagSqrt, ← hsub]; exact z.2
/-- For squarefree `a` with `a % 4 = 3` and odd `n`, an element `z : normSolutions n a` lies in
the range of `quadFormToNorm n a` if and only if `2 ∣ z - 1` in
`𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0)`. -/
theorem mem_range_quadFormToNorm_iff_two_dvd_sub_one_of_odd {n a : ℕ} [NeZero a]
    (hsf : Squarefree a) (ha4 : a % 4 = 3) (hodd : Odd n) (z : normSolutions n a) :
    z ∈ Set.range (quadFormToNorm n a) ↔
      (2 : 𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0)) ∣
        (z : 𝓞 (QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0)) - 1 := by
  rw [mem_range_quadFormToNorm_iff_of_mod_four_eq_three ha4]
  constructor
  · rintro ⟨b, y, hz⟩
    set q₀ : ℕ := (a + 1) / 4
    have hnorm : b ^ 2 - b * (2 * y) + (q₀ : ℤ) * (2 * y) ^ 2 = (n : ℤ) := by
      rw [← norm_intCast_add_intCast_mul_imagHalfGen a ha4, ← hz]; exact z.2
    obtain ⟨k, hk⟩ := hodd
    have hb_odd : Odd b := by
      rcases Int.even_or_odd b with ⟨m, rfl⟩ | hb
      · exfalso
        have hcast : (n : ℤ) = 2 * (k : ℤ) + 1 := by rw [hk]; push_cast; ring
        rw [hcast] at hnorm
        have : 2 * (2 * m ^ 2 - 2 * m * y + 2 * (q₀ : ℤ) * y ^ 2) = 2 * (k : ℤ) + 1 := by
          linear_combination hnorm
        omega
      · exact hb
    obtain ⟨m, rfl⟩ := hb_odd; exact ⟨m + y * imagHalfGen a ha4, by rw [hz]; push_cast; ring⟩
  · intro hdvd
    obtain ⟨b, c, hz⟩ := exists_intCast_add_intCast_mul_imagHalfGen hsf ha4 z.1
    have hsub : (z : 𝓞 (ImagQuadField a)) - 1 =
        ((b - 1 : ℤ) : 𝓞 (ImagQuadField a)) + c * imagHalfGen a ha4 := by rw [hz]; push_cast; ring
    rw [hsub, ← Int.cast_two, intCast_dvd_intCast_add_intCast_mul_imagHalfGen_iff hsf ha4] at hdvd
    obtain ⟨y, rfl⟩ := hdvd.2; exact ⟨b, y, hz⟩
/-- For any squarefree natural number `a` with `a % 8 = 3` and any even natural number `n`,
`quadFormToNorm n a` is bijective. -/
theorem bijective_quadFormToNorm_of_mod_eight_eq_three_of_even {n a : ℕ} [NeZero a]
    (hsf : Squarefree a) (ha8 : a % 8 = 3) (heven : Even n) :
    Function.Bijective (quadFormToNorm n a) := by
  have ha4 : a % 4 = 3 := by omega
  refine ⟨injective_quadFormToNorm n a, fun z ↦ ?_⟩
  rw [← Set.mem_range, mem_range_quadFormToNorm_iff_of_mod_four_eq_three ha4]
  have h2_prime := prime_two_ringOfIntegers_of_mod_eight_eq_three hsf ha8
  have h2_dvd_prod : (2 : 𝓞 (ImagQuadField a)) ∣ z.1 * imagConj a z.1 := by
    rw [mul_imagConj_eq_norm, mem_normSolutions.mp z.2]
    obtain ⟨k, rfl⟩ := heven; exact ⟨k, by push_cast; ring⟩
  have h2_dvd_z : (2 : 𝓞 (ImagQuadField a)) ∣ z.1 := by
    rcases h2_prime.dvd_or_dvd h2_dvd_prod with h | ⟨w, hw⟩
    · exact h
    · refine ⟨imagConj a w, ?_⟩
      have hc := congrArg (imagConj a) hw; rwa [imagConj_imagConj, map_mul, map_ofNat] at hc
  obtain ⟨w, hw⟩ := h2_dvd_z
  obtain ⟨b, c, rfl⟩ := exists_intCast_add_intCast_mul_imagHalfGen hsf ha4 w
  exact ⟨2 * b, c, by rw [hw]; push_cast; ring⟩
/-- For any squarefree natural number `a` with `a % 8 = 3` and any even natural number `n`,
`|X(n, a)| = |Y(n, a)|`. -/
theorem ncard_quadFormSolutions_eq_ncard_normSolutions_of_mod_eight_eq_three_of_even {n a : ℕ}
    [NeZero a] (hsf : Squarefree a) (ha8 : a % 8 = 3) (heven : Even n) :
    (quadFormSolutions n a).ncard = (normSolutions n a).ncard := by
  rw [Set.ncard_def, Set.ncard_def]
  exact Nat.card_congr (Equiv.ofBijective _
    (bijective_quadFormToNorm_of_mod_eight_eq_three_of_even hsf ha8 heven))

end ConnectingMap

end Papers.arxiv_2208_02454
