module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fiammetta Battaglia, Elisa Prato,
   "Generalized Laurent monomials in nonrational toric geometry", arXiv:2212.11104,
   https://arxiv.org/abs/2212.11104, DOI: https://doi.org/10.1090/conm/794/15927. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_11104.Quasilattice

import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.NumberTheory.Real.Irrational

/-!
# Generalized Laurent Monomials and Descent to Local Quasitorus Models

Section 1 generalized Laurent monomials from Battaglia–Prato (`arXiv:2212.11104`), together with
the exact descent criterion between local quasitorus models `(ℂ*)^m / Γ' → (ℂ*)^n / Γ` and a
compiling counterexample documenting the missing orbit-invariance condition in Section 1.

## Main declarations

- `Papers.arxiv_2212_11104.expRealPower`, `chosenLog`, `exp_chosenLog`, `torusExp_chosenLog`,
  `exists_int_sub_chosenLog`: real powers via logarithm branches.
- `Papers.arxiv_2212_11104.singleLaurentVec`, `singleLaurentMonomial`,
  `singleLaurentMonomial_eq_of_exp`: single-variable generalized Laurent monomials
  `z ↦ [z_l^{a_1} : ⋯ : z_l^{a_n}]`.
- `Papers.arxiv_2212_11104.laurentMonomialVec`, `laurentMonomial`, `laurentMonomial_eq_of_exp`,
  `laurentMonomial_singleton_eq_single`: multi-variable generalized Laurent monomials
  `z ↦ [∏_{l ∈ I} z_l^{a_{1l}} : ⋯ : ∏_{l ∈ I} z_l^{a_{nl}}]`.
- `Papers.arxiv_2212_11104.laurentMonomial_descends_iff`, `laurentMonomialQuot`,
  `singleLaurentMonomial_descends_iff`: necessary and sufficient condition for descent from
  `(ℂ*)^m / exp(Q')` to `(ℂ*)^n / exp(Q)`.
- `Papers.arxiv_2212_11104.halfSqrtTwoQuasilattice`, `isQuasilattice_halfSqrtTwo`,
  `not_discrete_halfSqrtTwo`, `singleLaurentMonomial_not_descends_counterexample`: non-discrete
  quasilattice counterexample showing that `a ∈ Q` alone guarantees branch independence on
  `(ℂ*)^n` but not `Γ = exp(Q)`-orbit invariance on `(ℂ*)^n / Γ`.

## Source correspondence

Compiled source: `laurent.tex` (`arXiv:2212.11104`).
- Section 1 (`\label{laurent}`, lines 363–383): single-variable and multi-variable generalized
  Laurent monomials and their branch-independence computation `exp(h_l a) ∈ Γ`.

## Formalization Notes

In `laurent.tex` (Section 1, lines 364–379), the paper claims that for `a ∈ Q` and
`[z_1 : ⋯ : z_n] ∈ (ℂ*)^n / Γ` with `Γ = exp(Q)`, the class `[z_l^{a_1} : ⋯ : z_l^{a_n}]`
(and similarly `[∏_{l ∈ I} z_l^{a_{1l}} : ⋯ : ∏_{l ∈ I} z_l^{a_{nl}}]`) is well defined in
`(ℂ*)^n / Γ`. The argument given (`exp(h_l a) ∈ Γ` for `h_l ∈ ℤ`) establishes well-definedness
on `(ℂ*)^n` (independence of the choice of logarithm branch), whereas descent to `(ℂ*)^n / Γ`
additionally requires `q_l a ∈ Q + ℤ^n` for every `q ∈ Q` (`singleLaurentMonomial_descends_iff`).
For `Q = (1/2)ℤ + √2 ℤ ⊂ ℝ` (`halfSqrtTwoQuasilattice`) and `a = 1/2 ∈ Q`, the elements
`1, -1 ∈ ℂ*` represent the same class in `ℂ* / exp(Q)` while producing distinct classes under
`singleLaurentMonomial Q a 0` (`singleLaurentMonomial_not_descends_counterexample`).
-/

public section

namespace Papers.arxiv_2212_11104

/-! ### 1. Real Powers via Logarithm Branches -/

section RealPowers

/-- Real power `exp(2πi a w)` representing `z^a` for a chosen logarithm branch `w` with
`z = exp(2πi w)`. -/
noncomputable def expRealPower (a : ℝ) (w : ℂ) : ℂ :=
  Complex.exp (2 * ↑Real.pi * Complex.I * (a : ℂ) * w)

/-- Definitional unfolding of `expRealPower`. -/
theorem expRealPower_def (a : ℝ) (w : ℂ) :
    expRealPower a w = Complex.exp (2 * ↑Real.pi * Complex.I * (a : ℂ) * w) := by rfl

/-- `expRealPower a w` is never zero. -/
theorem expRealPower_ne_zero (a : ℝ) (w : ℂ) : expRealPower a w ≠ 0 :=
  Complex.exp_ne_zero _

/-- Additivity of `expRealPower` in the logarithm argument. -/
theorem expRealPower_add_right (a : ℝ) (w₁ w₂ : ℂ) :
    expRealPower a (w₁ + w₂) = expRealPower a w₁ * expRealPower a w₂ := by
  rw [expRealPower_def, expRealPower_def, expRealPower_def, ← Complex.exp_add]
  congr 1
  ring

/-- Additivity of `expRealPower` in the real exponent. -/
theorem expRealPower_add_left (a b : ℝ) (w : ℂ) :
    expRealPower (a + b) w = expRealPower a w * expRealPower b w := by
  rw [expRealPower_def, expRealPower_def, expRealPower_def, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- `expRealPower 0 w = 1`. -/
@[simp]
theorem expRealPower_zero_left (w : ℂ) : expRealPower 0 w = 1 := by
  rw [expRealPower_def]
  simp

/-- `expRealPower a 0 = 1`. -/
@[simp]
theorem expRealPower_zero_right (a : ℝ) : expRealPower a 0 = 1 := by
  rw [expRealPower_def]
  simp

/-- `expRealPower 1 w = exp(2πi w)`. -/
@[simp]
theorem expRealPower_one_left (w : ℂ) :
    expRealPower 1 w = Complex.exp (2 * ↑Real.pi * Complex.I * w) := by
  rw [expRealPower_def]
  simp

/-- `expRealPower (-1) w = (exp(2πi w))⁻¹`. -/
@[simp]
theorem expRealPower_neg_one_left (w : ℂ) :
    expRealPower (-1) w = (Complex.exp (2 * ↑Real.pi * Complex.I * w))⁻¹ := by
  rw [expRealPower_def, ← Complex.exp_neg]
  congr 1
  push_cast
  ring

/-- For an integer exponent `k`, `expRealPower k w = (exp(2πi w)) ^ k`. -/
theorem expRealPower_int_left (k : ℤ) (w : ℂ) :
    expRealPower (k : ℝ) w = Complex.exp (2 * ↑Real.pi * Complex.I * w) ^ k := by
  rw [expRealPower_def, ← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

/-- Principal normalized logarithm `log z / (2πi)` inverting `w ↦ exp(2πi w)` on `ℂ*`. -/
noncomputable def chosenLog (z : ℂ) : ℂ :=
  Complex.log z / (2 * ↑Real.pi * Complex.I)

/-- Definitional unfolding of `chosenLog`. -/
theorem chosenLog_def (z : ℂ) :
    chosenLog z = Complex.log z / (2 * ↑Real.pi * Complex.I) := by rfl

/-- `exp(2πi · chosenLog z) = z` for every nonzero `z : ℂ`. -/
theorem exp_chosenLog {z : ℂ} (hz : z ≠ 0) :
    Complex.exp (2 * ↑Real.pi * Complex.I * chosenLog z) = z := by
  have h2piI : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  rw [chosenLog_def, mul_div_cancel₀ _ h2piI, Complex.exp_log hz]

/-- Every coordinate of a unit in `(ι → ℂ)ˣ` is nonzero. -/
private theorem unit_coord_ne_zero {ι : Type*} (z : (ι → ℂ)ˣ) (j : ι) :
    (z : ι → ℂ) j ≠ 0 := by
  have hmul : (z : ι → ℂ) j * (((z⁻¹ : (ι → ℂ)ˣ) : ι → ℂ) j) = 1 :=
    congrFun z.val_inv j
  exact left_ne_zero_of_mul_eq_one hmul

/-- Applying `torusExp` coordinatewise to `chosenLog` recovers any unit `z : (ι → ℂ)ˣ`. -/
theorem torusExp_chosenLog {ι : Type*} (z : (ι → ℂ)ˣ) :
    torusExp (fun j ↦ chosenLog ((z : ι → ℂ) j)) = z := by
  ext j
  rw [torusExp_coe_apply]
  exact exp_chosenLog (unit_coord_ne_zero z j)

/-- Any normalized logarithm `w` of `z` differs from `chosenLog z` by an integer. -/
theorem exists_int_sub_chosenLog {z : ℂ} {w : ℂ}
    (hw : Complex.exp (2 * ↑Real.pi * Complex.I * w) = z) :
    ∃ h : ℤ, w - chosenLog z = h := by
  have hz : z ≠ 0 := hw ▸ Complex.exp_ne_zero _
  have h2piI : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hexp : Complex.exp (2 * ↑Real.pi * Complex.I * (w - chosenLog z)) = 1 := by
    rw [mul_sub, Complex.exp_sub, hw, exp_chosenLog hz, div_self hz]
  obtain ⟨h, hh⟩ := Complex.exp_eq_one_iff.mp hexp
  refine ⟨h, ?_⟩
  apply mul_left_cancel₀ h2piI
  rw [hh]
  ring

end RealPowers

/-! ### 2. Single-Variable Generalized Laurent Monomials -/

section SingleVariable

/-- The torus vector `(exp(2πi a_1 w), ..., exp(2πi a_n w)) ∈ (ℂ*)^n` attached to an exponent
vector `a ∈ ℝ^n` and a logarithm branch `w ∈ ℂ`. -/
noncomputable def singleLaurentVec {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) (w : ℂ) :
    (Fin n → ℂ)ˣ :=
  torusExp (fun i ↦ (a i : ℂ) * w)

/-- Definitional unfolding of `singleLaurentVec`. -/
theorem singleLaurentVec_def {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) (w : ℂ) :
    singleLaurentVec a w = torusExp (fun i ↦ (a i : ℂ) * w) := by rfl

/-- Coordinate value of `singleLaurentVec a w`. -/
@[simp]
theorem singleLaurentVec_coe_apply {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) (w : ℂ) (i : Fin n) :
    (singleLaurentVec a w : Fin n → ℂ) i = expRealPower (a i) w := by
  rw [singleLaurentVec_def, torusExp_coe_apply, expRealPower_def]
  congr 1
  ring

/-- `singleLaurentVec a 0 = 1`. -/
@[simp]
theorem singleLaurentVec_zero_right {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) :
    singleLaurentVec a 0 = 1 := by
  ext i
  simp

/-- Additivity of `singleLaurentVec` in the logarithm argument. -/
theorem singleLaurentVec_add_right {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) (w₁ w₂ : ℂ) :
    singleLaurentVec a (w₁ + w₂) = singleLaurentVec a w₁ * singleLaurentVec a w₂ := by
  ext i
  simp [expRealPower_add_right]

/-- Evaluating `singleLaurentVec a` at an integer branch shift `h : ℤ` yields `exp(h • a)`. -/
theorem singleLaurentVec_int {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) (h : ℤ) :
    singleLaurentVec a (h : ℂ) = realTorusExp (WithLp.ofLp (h • a)) := by
  ext i
  rw [singleLaurentVec_coe_apply, expRealPower_def, realTorusExp_coe_apply]
  congr 1
  change 2 * ↑Real.pi * Complex.I * (a i : ℂ) * (h : ℂ) =
    2 * ↑Real.pi * Complex.I * (((h • a) i : ℝ) : ℂ)
  simp [zsmul_eq_mul]
  ring

/-- For `a ∈ Q` and `h : ℤ`, the branch-shift factor `exp(h • a)` lies in `Γ = exp(Q)`. -/
theorem singleLaurentVec_int_mem_expQuasilattice {n : ℕ}
    {Q : Submodule ℤ (EuclideanSpace ℝ (Fin n))} {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ Q)
    (h : ℤ) :
    singleLaurentVec a (h : ℂ) ∈ expQuasilattice Q := by
  rw [singleLaurentVec_int, mem_expQuasilattice_iff]
  exact ⟨h • a, Q.smul_mem h ha, rfl⟩

/-- The single-variable generalized Laurent monomial `z ↦ [z_l^{a_1} : ⋯ : z_l^{a_n}]`
valued in the local quasitorus model `(ℂ*)^n / exp(Q)`. -/
noncomputable def singleLaurentMonomial {n : ℕ}
    (Q : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (a : EuclideanSpace ℝ (Fin n)) (l : Fin n)
    (z : (Fin n → ℂ)ˣ) : LocalQuasitorusModel n (expQuasilattice Q) :=
  Quotient.mk'' (singleLaurentVec a (chosenLog ((z : Fin n → ℂ) l)))

/-- Definitional unfolding of `singleLaurentMonomial`. -/
theorem singleLaurentMonomial_def {n : ℕ}
    (Q : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (a : EuclideanSpace ℝ (Fin n)) (l : Fin n)
    (z : (Fin n → ℂ)ˣ) :
    singleLaurentMonomial Q a l z =
      Quotient.mk'' (singleLaurentVec a (chosenLog ((z : Fin n → ℂ) l))) := by rfl

/-- Independence of `singleLaurentMonomial` from the choice of logarithm branch when `a ∈ Q`:
any `w` with `exp(2πi w) = z_l` represents the same class in `(ℂ*)^n / exp(Q)`. -/
theorem singleLaurentMonomial_eq_of_exp {n : ℕ}
    {Q : Submodule ℤ (EuclideanSpace ℝ (Fin n))} {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ Q)
    (l : Fin n) (z : (Fin n → ℂ)ˣ) {w : ℂ}
    (hw : Complex.exp (2 * ↑Real.pi * Complex.I * w) = (z : Fin n → ℂ) l) :
    singleLaurentMonomial Q a l z = Quotient.mk'' (singleLaurentVec a w) := by
  obtain ⟨h, hh⟩ := exists_int_sub_chosenLog hw
  rw [singleLaurentMonomial_def, localQuasitorusModel_mk_eq_iff]
  refine ⟨singleLaurentVec a ((-h : ℤ) : ℂ), singleLaurentVec_int_mem_expQuasilattice ha (-h), ?_⟩
  rw [← singleLaurentVec_add_right]
  congr 1
  push_cast
  linear_combination hh

end SingleVariable

/-! ### 3. Multi-Variable Generalized Laurent Monomials -/

section MultiVariable

/-- The torus vector `(∏_{l ∈ I} exp(2πi a_{l,i} w_l))_i ∈ (ℂ*)^n` attached to an indexed family
of exponent vectors `a : ι → ℝ^n` and logarithm branches `w : ι → ℂ`. -/
noncomputable def laurentMonomialVec {n : ℕ} {ι : Type*} (I : Finset ι)
    (a : ι → EuclideanSpace ℝ (Fin n)) (w : ι → ℂ) : (Fin n → ℂ)ˣ :=
  torusExp (fun i ↦ ∑ l ∈ I, (a l i : ℂ) * w l)

/-- Definitional unfolding of `laurentMonomialVec`. -/
theorem laurentMonomialVec_def {n : ℕ} {ι : Type*} (I : Finset ι)
    (a : ι → EuclideanSpace ℝ (Fin n)) (w : ι → ℂ) :
    laurentMonomialVec I a w = torusExp (fun i ↦ ∑ l ∈ I, (a l i : ℂ) * w l) := by rfl

/-- Coordinate value of `laurentMonomialVec I a w` as a product of `expRealPower` factors. -/
@[simp]
theorem laurentMonomialVec_coe_apply {n : ℕ} {ι : Type*} (I : Finset ι)
    (a : ι → EuclideanSpace ℝ (Fin n)) (w : ι → ℂ) (i : Fin n) :
    (laurentMonomialVec I a w : Fin n → ℂ) i = ∏ l ∈ I, expRealPower (a l i) (w l) := by
  rw [laurentMonomialVec_def, torusExp_coe_apply, Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  rw [expRealPower_def]
  congr 1
  ring

/-- `laurentMonomialVec I a 0 = 1`. -/
@[simp]
theorem laurentMonomialVec_zero_right {n : ℕ} {ι : Type*} (I : Finset ι)
    (a : ι → EuclideanSpace ℝ (Fin n)) :
    laurentMonomialVec I a 0 = 1 := by
  ext i
  simp

/-- Additivity of `laurentMonomialVec` in the logarithm vector. -/
theorem laurentMonomialVec_add_right {n : ℕ} {ι : Type*} (I : Finset ι)
    (a : ι → EuclideanSpace ℝ (Fin n)) (w₁ w₂ : ι → ℂ) :
    laurentMonomialVec I a (w₁ + w₂) =
      laurentMonomialVec I a w₁ * laurentMonomialVec I a w₂ := by
  ext i
  simp [expRealPower_add_right, Finset.prod_mul_distrib]

/-- Evaluating `laurentMonomialVec` on real shifts yields a `realTorusExp` vector. -/
theorem laurentMonomialVec_ofReal {n : ℕ} {ι : Type*} (I : Finset ι)
    (a : ι → EuclideanSpace ℝ (Fin n)) (x : ι → ℝ) :
    laurentMonomialVec I a (fun l ↦ (x l : ℂ)) =
      realTorusExp (fun i ↦ ∑ l ∈ I, x l * a l i) := by
  ext i
  rw [laurentMonomialVec_def, torusExp_coe_apply, realTorusExp_coe_apply]
  congr 2
  push_cast
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-- Evaluating `laurentMonomialVec` on integer shifts `h : ι → ℤ` yields `exp(∑_{l ∈ I} h_l • a_l)`.
-/
theorem laurentMonomialVec_int {n : ℕ} {ι : Type*} (I : Finset ι)
    (a : ι → EuclideanSpace ℝ (Fin n)) (h : ι → ℤ) :
    laurentMonomialVec I a (fun l ↦ (h l : ℂ)) =
      realTorusExp (WithLp.ofLp (∑ l ∈ I, h l • a l)) := by
  ext i
  rw [laurentMonomialVec_def, torusExp_coe_apply, realTorusExp_coe_apply]
  congr 2
  have hsum : (∑ l ∈ I, h l • a l) i = ∑ l ∈ I, (h l : ℝ) * a l i := by
    induction I using Finset.cons_induction with
    | empty => simp
    | cons l s hl ih =>
      simp only [Finset.sum_cons, PiLp.add_apply, PiLp.smul_apply, zsmul_eq_mul, ih]
  change ∑ l ∈ I, (a l i : ℂ) * (h l : ℂ) = (((∑ l ∈ I, h l • a l) i : ℝ) : ℂ)
  rw [hsum]
  push_cast
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-- Restricting `laurentMonomialVec` to a singleton index set recovers `singleLaurentVec`. -/
theorem laurentMonomialVec_singleton {n : ℕ} {ι : Type*} (l : ι)
    (a : ι → EuclideanSpace ℝ (Fin n)) (w : ι → ℂ) :
    laurentMonomialVec {l} a w = singleLaurentVec (a l) (w l) := by
  ext i
  simp

/-- The multi-variable generalized Laurent monomial
`z ↦ [∏_{l ∈ I} z_l^{a_{1l}} : ⋯ : ∏_{l ∈ I} z_l^{a_{nl}}]` valued in `(ℂ*)^n / exp(Q)`. -/
noncomputable def laurentMonomial {n : ℕ} {ι : Type*}
    (Q : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (I : Finset ι)
    (a : ι → EuclideanSpace ℝ (Fin n)) (z : (ι → ℂ)ˣ) :
    LocalQuasitorusModel n (expQuasilattice Q) :=
  Quotient.mk'' (laurentMonomialVec I a (fun l ↦ chosenLog ((z : ι → ℂ) l)))

/-- Definitional unfolding of `laurentMonomial`. -/
theorem laurentMonomial_def {n : ℕ} {ι : Type*}
    (Q : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (I : Finset ι)
    (a : ι → EuclideanSpace ℝ (Fin n)) (z : (ι → ℂ)ˣ) :
    laurentMonomial Q I a z =
      Quotient.mk'' (laurentMonomialVec I a (fun l ↦ chosenLog ((z : ι → ℂ) l))) := by rfl

/-- Independence of `laurentMonomial` from the choice of logarithm branches when `a l ∈ Q` for all
`l ∈ I`. -/
theorem laurentMonomial_eq_of_exp {n : ℕ} {ι : Type*}
    {Q : Submodule ℤ (EuclideanSpace ℝ (Fin n))} {I : Finset ι}
    {a : ι → EuclideanSpace ℝ (Fin n)} (ha : ∀ l ∈ I, a l ∈ Q) (z : (ι → ℂ)ˣ) {w : ι → ℂ}
    (hw : ∀ l ∈ I, Complex.exp (2 * ↑Real.pi * Complex.I * w l) = (z : ι → ℂ) l) :
    laurentMonomial Q I a z = Quotient.mk'' (laurentMonomialVec I a w) := by
  classical
  have hex : ∀ l : ι, ∃ h : ℤ, l ∈ I → w l - chosenLog ((z : ι → ℂ) l) = h := by
    intro l
    by_cases hl : l ∈ I
    · obtain ⟨h, hh⟩ := exists_int_sub_chosenLog (hw l hl)
      exact ⟨h, fun _ ↦ hh⟩
    · exact ⟨0, fun h ↦ absurd h hl⟩
  choose h hh using hex
  rw [laurentMonomial_def, localQuasitorusModel_mk_eq_iff]
  refine ⟨laurentMonomialVec I a (fun l ↦ ((-h l : ℤ) : ℂ)), ?_, ?_⟩
  · rw [laurentMonomialVec_int, mem_expQuasilattice_iff]
    refine ⟨∑ l ∈ I, (-h l) • a l, ?_, rfl⟩
    exact Q.sum_mem fun l hl ↦ Q.smul_mem (-h l) (ha l hl)
  · rw [← laurentMonomialVec_add_right]
    ext i
    simp only [laurentMonomialVec_coe_apply]
    refine Finset.prod_congr rfl fun l hl ↦ ?_
    congr 1
    have hhl := hh l hl
    change ((-h l : ℤ) : ℂ) + w l = chosenLog ((z : ι → ℂ) l)
    push_cast
    linear_combination hhl

/-- A multi-variable generalized Laurent monomial over a singleton index set `{l}` agrees with
`singleLaurentMonomial`. -/
theorem laurentMonomial_singleton_eq_single {n : ℕ}
    (Q : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (a : EuclideanSpace ℝ (Fin n)) (l : Fin n)
    (z : (Fin n → ℂ)ˣ) :
    laurentMonomial Q {l} (fun _ ↦ a) z = singleLaurentMonomial Q a l z := by
  rw [laurentMonomial_def, singleLaurentMonomial_def, laurentMonomialVec_singleton]

end MultiVariable

/-! ### 4. Exact Descent Criterion Between Local Quasitorus Models -/

section DescentCriterion

/-- Two real torus exponentials agree if and only if their difference is integer-valued. -/
private theorem realTorusExp_eq_iff {ι : Type*} {x y : ι → ℝ} :
    realTorusExp x = realTorusExp y ↔ ∀ j, ∃ k : ℤ, x j - y j = k := by
  rw [← mul_inv_eq_one, ← realTorusExp_neg, ← realTorusExp_add, realTorusExp_eq_one_iff]
  simp [sub_eq_add_neg]

/-- Exact descent criterion: assuming `a l ∈ Q` for every `l ∈ I`, the generalized Laurent monomial
`laurentMonomial Q I a : (ℂ*)^m → (ℂ*)^n / exp(Q)` factors through `(ℂ*)^m / exp(Q')` if and only
if for every `q ∈ Q'` there exists `r ∈ Q` such that `(∑_{l ∈ I} q_l a_{l,i}) - r_i ∈ ℤ` for all
`i : Fin n`. -/
theorem laurentMonomial_descends_iff {m n : ℕ}
    (Q' : Submodule ℤ (EuclideanSpace ℝ (Fin m)))
    (Q : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    (I : Finset (Fin m))
    (a : Fin m → EuclideanSpace ℝ (Fin n))
    (ha : ∀ l ∈ I, a l ∈ Q) :
    (∀ z₁ z₂ : (Fin m → ℂ)ˣ,
      (Quotient.mk'' z₁ : LocalQuasitorusModel m (expQuasilattice Q')) = Quotient.mk'' z₂ →
      laurentMonomial Q I a z₁ = laurentMonomial Q I a z₂) ↔
    (∀ q ∈ Q', ∃ r ∈ Q, ∀ i : Fin n, ∃ k : ℤ, (∑ l ∈ I, q l * a l i) - r i = k) := by
  constructor
  · intro hdesc q hq
    let z₁ : (Fin m → ℂ)ˣ := realTorusExp (WithLp.ofLp q)
    let z₂ : (Fin m → ℂ)ˣ := 1
    have hmk :
        (Quotient.mk'' z₁ : LocalQuasitorusModel m (expQuasilattice Q')) = Quotient.mk'' z₂ := by
      rw [localQuasitorusModel_mk_eq_iff]
      exact ⟨z₁, mem_expQuasilattice_iff.mpr ⟨q, hq, rfl⟩, mul_one z₁⟩
    have heq := hdesc z₁ z₂ hmk
    have hz₁ :
        laurentMonomial Q I a z₁ =
          Quotient.mk'' (laurentMonomialVec I a (fun l ↦ (q l : ℂ))) := by
      refine laurentMonomial_eq_of_exp ha z₁ fun l _ ↦ ?_
      exact (realTorusExp_coe_apply (WithLp.ofLp q) l).symm
    have hz₂ : laurentMonomial Q I a z₂ = Quotient.mk'' (laurentMonomialVec I a 0) := by
      refine laurentMonomial_eq_of_exp ha z₂ fun l _ ↦ ?_
      simp [z₂]
    rw [hz₁, hz₂, laurentMonomialVec_ofReal, laurentMonomialVec_zero_right,
      localQuasitorusModel_mk_eq_iff] at heq
    obtain ⟨γ, hγ, hγmul⟩ := heq
    rw [mul_one] at hγmul
    obtain ⟨r, hr, hrγ⟩ := mem_expQuasilattice_iff.mp hγ
    refine ⟨r, hr, ?_⟩
    have hreal :
        realTorusExp (fun i ↦ ∑ l ∈ I, q l * a l i) = realTorusExp (WithLp.ofLp r) :=
      hγmul.symm.trans hrγ.symm
    exact realTorusExp_eq_iff.mp hreal
  · intro hcrit z₁ z₂ hmk
    obtain ⟨γ, hγ, hγz⟩ := localQuasitorusModel_mk_eq_iff.mp hmk
    obtain ⟨q, hq, hqγ⟩ := mem_expQuasilattice_iff.mp hγ
    let w₂ : Fin m → ℂ := fun l ↦ chosenLog ((z₂ : Fin m → ℂ) l)
    let w₁ : Fin m → ℂ := fun l ↦ (q l : ℂ) + w₂ l
    have hw₁ : ∀ l ∈ I, Complex.exp (2 * ↑Real.pi * Complex.I * w₁ l) = (z₁ : Fin m → ℂ) l := by
      intro l _
      have hcoord :
          (realTorusExp (WithLp.ofLp q) : Fin m → ℂ) l * (z₂ : Fin m → ℂ) l =
            (z₁ : Fin m → ℂ) l := by
        have hmul : realTorusExp (WithLp.ofLp q) * z₂ = z₁ := by rw [hqγ, hγz]
        exact congrFun (congrArg Units.val hmul) l
      rw [← hcoord, realTorusExp_coe_apply, ← exp_chosenLog (unit_coord_ne_zero z₂ l),
        ← Complex.exp_add]
      congr 1
      change 2 * ↑Real.pi * Complex.I * ((q l : ℂ) + w₂ l) = _
      ring
    rw [laurentMonomial_eq_of_exp ha z₁ hw₁, laurentMonomial_def]
    have hsplit :
        laurentMonomialVec I a w₁ =
          realTorusExp (fun i ↦ ∑ l ∈ I, q l * a l i) * laurentMonomialVec I a w₂ := by
      have hw1eq : w₁ = (fun l ↦ (q l : ℂ)) + w₂ := rfl
      rw [hw1eq, laurentMonomialVec_add_right, laurentMonomialVec_ofReal]
    rw [hsplit, localQuasitorusModel_mk_eq_iff]
    obtain ⟨r, hr, hkr⟩ := hcrit q hq
    refine ⟨realTorusExp (WithLp.ofLp r), mem_expQuasilattice_iff.mpr ⟨r, hr, rfl⟩, ?_⟩
    have hreal :
        realTorusExp (WithLp.ofLp r) = realTorusExp (fun i ↦ ∑ l ∈ I, q l * a l i) :=
      (realTorusExp_eq_iff.mpr hkr).symm
    rw [hreal]

/-- The descended generalized Laurent monomial map
`LocalQuasitorusModel m (expQuasilattice Q') → LocalQuasitorusModel n (expQuasilattice Q)`
under the exact descent criterion. -/
noncomputable def laurentMonomialQuot {m n : ℕ}
    (Q' : Submodule ℤ (EuclideanSpace ℝ (Fin m)))
    (Q : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    (I : Finset (Fin m))
    (a : Fin m → EuclideanSpace ℝ (Fin n))
    (ha : ∀ l ∈ I, a l ∈ Q)
    (hdesc : ∀ q ∈ Q', ∃ r ∈ Q, ∀ i : Fin n, ∃ k : ℤ, (∑ l ∈ I, q l * a l i) - r i = k) :
    LocalQuasitorusModel m (expQuasilattice Q') → LocalQuasitorusModel n (expQuasilattice Q) :=
  fun q ↦ Quotient.liftOn' q (laurentMonomial Q I a) fun z₁ z₂ h ↦
    (laurentMonomial_descends_iff Q' Q I a ha).mpr hdesc z₁ z₂ (Quotient.sound' h)

/-- Evaluation of `laurentMonomialQuot` on a quotient class. -/
@[simp]
theorem laurentMonomialQuot_mk {m n : ℕ}
    (Q' : Submodule ℤ (EuclideanSpace ℝ (Fin m)))
    (Q : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    (I : Finset (Fin m))
    (a : Fin m → EuclideanSpace ℝ (Fin n))
    (ha : ∀ l ∈ I, a l ∈ Q)
    (hdesc : ∀ q ∈ Q', ∃ r ∈ Q, ∀ i : Fin n, ∃ k : ℤ, (∑ l ∈ I, q l * a l i) - r i = k)
    (z : (Fin m → ℂ)ˣ) :
    laurentMonomialQuot Q' Q I a ha hdesc (Quotient.mk'' z) = laurentMonomial Q I a z := by rfl

/-- Specialization of the exact descent criterion to a single-variable generalized Laurent monomial
`singleLaurentMonomial Q a l : (ℂ*)^n → (ℂ*)^n / exp(Q)`. -/
theorem singleLaurentMonomial_descends_iff {n : ℕ}
    (Q : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    (a : EuclideanSpace ℝ (Fin n))
    (ha : a ∈ Q)
    (l : Fin n) :
    (∀ z₁ z₂ : (Fin n → ℂ)ˣ,
      (Quotient.mk'' z₁ : LocalQuasitorusModel n (expQuasilattice Q)) = Quotient.mk'' z₂ →
      singleLaurentMonomial Q a l z₁ = singleLaurentMonomial Q a l z₂) ↔
    (∀ q ∈ Q, ∃ r ∈ Q, ∀ i : Fin n, ∃ k : ℤ, q l * a i - r i = k) := by
  have h := laurentMonomial_descends_iff Q Q {l} (fun _ ↦ a) (by simpa using ha)
  simpa only [laurentMonomial_singleton_eq_single, Finset.sum_singleton] using h

end DescentCriterion

/-! ### 5. Counterexample to Section 1 Orbit-Invariance Claim (Erratum 1) -/

section Counterexample

/-- The non-discrete one-dimensional quasilattice `Q = (1/2)ℤ + √2 ℤ ⊂ ℝ`. -/
noncomputable def halfSqrtTwoQuasilattice : Submodule ℤ (EuclideanSpace ℝ (Fin 1)) :=
  Submodule.span ℤ {WithLp.toLp 2 ![1 / 2], WithLp.toLp 2 ![Real.sqrt 2]}

/-- Definitional unfolding of `halfSqrtTwoQuasilattice`. -/
theorem halfSqrtTwoQuasilattice_def :
    halfSqrtTwoQuasilattice =
      Submodule.span ℤ {WithLp.toLp 2 ![1 / 2], WithLp.toLp 2 ![Real.sqrt 2]} := by rfl

/-- `halfSqrtTwoQuasilattice` is a quasilattice in `ℝ¹`. -/
theorem isQuasilattice_halfSqrtTwo : IsQuasilattice halfSqrtTwoQuasilattice := by
  classical
  rw [isQuasilattice_iff_exists_finset_span]
  refine ⟨{WithLp.toLp 2 ![1 / 2], WithLp.toLp 2 ![Real.sqrt 2]}, ?_, ?_⟩
  · refine top_unique fun x _ ↦ ?_
    have hmem :
        (WithLp.toLp 2 ![(1 / 2 : ℝ)] : EuclideanSpace ℝ (Fin 1)) ∈
          Submodule.span ℝ
            (({WithLp.toLp 2 ![1 / 2], WithLp.toLp 2 ![Real.sqrt 2]} :
              Finset (EuclideanSpace ℝ (Fin 1))) : Set (EuclideanSpace ℝ (Fin 1))) :=
      Submodule.subset_span (by simp)
    have hscale := Submodule.smul_mem _ (2 * x 0) hmem
    have hxeq : (2 * x 0) • (WithLp.toLp 2 ![(1 / 2 : ℝ)] : EuclideanSpace ℝ (Fin 1)) = x := by
      ext i
      fin_cases i
      simp
      ring
    rwa [hxeq] at hscale
  · rw [halfSqrtTwoQuasilattice_def]
    simp

/-- `halfSqrtTwoQuasilattice` is not discrete (hence is a genuine non-lattice quasilattice). -/
theorem not_discrete_halfSqrtTwo : ¬ DiscreteTopology halfSqrtTwoQuasilattice := by
  intro hdisc
  obtain ⟨b, hb⟩ := (isQuasilattice_discrete_iff_exists_basis isQuasilattice_halfSqrtTwo).mp hdisc
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
  let i₀ : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1))) := ⟨0, by omega⟩
  have hrange : Set.range b = {b i₀} := by
    ext x
    simp only [Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨j, rfl⟩
      congr 1
      ext
      have hj := j.isLt
      omega
    · rintro rfl
      exact ⟨i₀, rfl⟩
  rw [hrange] at hb
  have hhalf :
      (WithLp.toLp 2 ![(1 / 2 : ℝ)] : EuclideanSpace ℝ (Fin 1)) ∈ Submodule.span ℤ {b i₀} := by
    rw [← hb, halfSqrtTwoQuasilattice_def]
    exact Submodule.subset_span (by simp)
  have hsqrt :
      (WithLp.toLp 2 ![Real.sqrt 2] : EuclideanSpace ℝ (Fin 1)) ∈ Submodule.span ℤ {b i₀} := by
    rw [← hb, halfSqrtTwoQuasilattice_def]
    exact Submodule.subset_span (by simp)
  obtain ⟨k₁, hk₁⟩ := Submodule.mem_span_singleton.mp hhalf
  obtain ⟨k₂, hk₂⟩ := Submodule.mem_span_singleton.mp hsqrt
  have h1 : (k₁ : ℝ) * b i₀ 0 = 1 / 2 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hk₁
    simpa [zsmul_eq_mul] using this
  have h2 : (k₂ : ℝ) * b i₀ 0 = Real.sqrt 2 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hk₂
    simpa [zsmul_eq_mul] using this
  have hk₁_ne : (k₁ : ℝ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h1
    norm_num at h1
  have hbv : b i₀ 0 = 1 / (2 * (k₁ : ℝ)) := by
    have h2k : (2 * (k₁ : ℝ)) ≠ 0 := mul_ne_zero two_ne_zero hk₁_ne
    field_simp [h2k]
    linarith
  have hrat : ((((k₂ : ℚ) / (2 * (k₁ : ℚ)) : ℚ) : ℝ)) = Real.sqrt 2 := by
    push_cast
    rw [← h2, hbv]
    ring
  exact irrational_sqrt_two ⟨(k₂ : ℚ) / (2 * (k₁ : ℚ)), hrat⟩

/-- Counterexample to the Section 1 orbit-invariance claim (`laurent.tex`, lines 364–379): for
`Q = (1/2)ℤ + √2 ℤ` and `a = 1/2 ∈ Q`, the elements `z₁ = 1` and `z₂ = -1` lie in the same
`exp(Q)`-orbit in `ℂ*`, yet `singleLaurentMonomial Q a 0 z₁ ≠ singleLaurentMonomial Q a 0 z₂`. -/
theorem singleLaurentMonomial_not_descends_counterexample :
    let Q := halfSqrtTwoQuasilattice
    let a : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 / 2]
    let z₁ : (Fin 1 → ℂ)ˣ := 1
    let z₂ : (Fin 1 → ℂ)ˣ := -1
    a ∈ Q ∧
      (Quotient.mk'' z₁ : LocalQuasitorusModel 1 (expQuasilattice Q)) = Quotient.mk'' z₂ ∧
      singleLaurentMonomial Q a 0 z₁ ≠ singleLaurentMonomial Q a 0 z₂ := by
  dsimp only
  set Q := halfSqrtTwoQuasilattice
  set a : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 / 2]
  set z₁ : (Fin 1 → ℂ)ˣ := 1
  set z₂ : (Fin 1 → ℂ)ˣ := -1
  have ha : a ∈ Q := by
    rw [show Q = Submodule.span ℤ {WithLp.toLp 2 ![1 / 2], WithLp.toLp 2 ![Real.sqrt 2]} from rfl]
    exact Submodule.subset_span (by simp [a])
  have hexp_a : realTorusExp (WithLp.ofLp a) = z₂ := by
    ext i
    fin_cases i
    rw [realTorusExp_coe_apply]
    change Complex.exp (2 * ↑Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ)) = (-1 : ℂ)
    have harg :
        2 * ↑Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ) = ↑Real.pi * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_pi_mul_I]
  have hmk :
      (Quotient.mk'' z₁ : LocalQuasitorusModel 1 (expQuasilattice Q)) = Quotient.mk'' z₂ := by
    rw [localQuasitorusModel_mk_eq_iff]
    refine ⟨z₂, ?_, by simp [z₁, z₂]⟩
    rw [← hexp_a, mem_expQuasilattice_iff]
    exact ⟨a, ha, rfl⟩
  refine ⟨ha, hmk, ?_⟩
  intro heq
  have hdesc := singleLaurentMonomial_descends_iff Q a ha 0
  have hz₁ : singleLaurentMonomial Q a 0 z₁ = Quotient.mk'' (singleLaurentVec a 0) := by
    refine singleLaurentMonomial_eq_of_exp ha 0 z₁ ?_
    simp [z₁]
  have hz₂ : singleLaurentMonomial Q a 0 z₂ = Quotient.mk'' (singleLaurentVec a (1 / 2)) := by
    refine singleLaurentMonomial_eq_of_exp ha 0 z₂ ?_
    change Complex.exp (2 * ↑Real.pi * Complex.I * (1 / 2)) = (-1 : ℂ)
    have harg : 2 * ↑Real.pi * Complex.I * (1 / 2 : ℂ) = ↑Real.pi * Complex.I := by ring
    rw [harg, Complex.exp_pi_mul_I]
  rw [hz₁, hz₂, singleLaurentVec_zero_right, localQuasitorusModel_mk_eq_iff] at heq
  obtain ⟨γ, hγ, hγmul⟩ := heq
  obtain ⟨r, hr, hrγ⟩ := mem_expQuasilattice_iff.mp hγ
  have hvec : singleLaurentVec a (1 / 2) = realTorusExp ![1 / 4] := by
    ext i
    fin_cases i
    rw [singleLaurentVec_coe_apply, expRealPower_def, realTorusExp_coe_apply]
    congr 1
    change 2 * ↑Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ) * (1 / 2 : ℂ) =
      2 * ↑Real.pi * Complex.I * ((1 / 4 : ℝ) : ℂ)
    push_cast
    ring
  rw [← hrγ, hvec, ← realTorusExp_add, realTorusExp_eq_one_iff] at hγmul
  obtain ⟨k, hk⟩ := hγmul 0
  have hk' : r 0 + 1 / 4 = (k : ℝ) := by
    simpa using hk
  have hr' :
      r ∈ Submodule.span ℤ
        ({WithLp.toLp 2 ![(1 / 2 : ℝ)], WithLp.toLp 2 ![Real.sqrt 2]} :
          Set (EuclideanSpace ℝ (Fin 1))) := by
    simpa [Q, halfSqrtTwoQuasilattice_def] using hr
  obtain ⟨c₁, c₂, hc⟩ := Submodule.mem_span_pair.mp hr'
  have hr0 : r 0 = (c₁ : ℝ) * (1 / 2) + (c₂ : ℝ) * Real.sqrt 2 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hc
    simpa [zsmul_eq_mul] using this.symm
  rw [hr0] at hk'
  by_cases hc₂ : c₂ = 0
  · rw [hc₂] at hk'
    simp only [Int.cast_zero, zero_mul, add_zero] at hk'
    have hint : ((4 * k - 2 * c₁ - 1 : ℤ) : ℝ) = 0 := by
      push_cast
      linarith
    have hintZ : 4 * k - 2 * c₁ - 1 = 0 := Int.cast_eq_zero.mp hint
    omega
  · have hc₂R : (4 * (c₂ : ℝ)) ≠ 0 := by
      exact mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr hc₂)
    have hrat :
        ((((4 * k - 2 * c₁ - 1 : ℤ) : ℚ) / (4 * (c₂ : ℚ)) : ℚ) : ℝ) = Real.sqrt 2 := by
      push_cast
      field_simp [hc₂R]
      linarith
    exact irrational_sqrt_two ⟨((4 * k - 2 * c₁ - 1 : ℤ) : ℚ) / (4 * (c₂ : ℚ)), hrat⟩

end Counterexample

end Papers.arxiv_2212_11104
