module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amílcar Branquinho, Ana Foulquié Moreno, Teresa E. Pérez, "Quadratic decomposition of bivariate
orthogonal polynomials", arXiv:2202.09575 (2022-02-19), https://arxiv.org/abs/2202.09575.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.OrthogonalPolynomials.Bivariate.Basic
public import PaperLib.Analysis.OrthogonalPolynomials.Bivariate.Christoffel
public import Mathlib.Algebra.MvPolynomial.Monad

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Polynomial Symmetries, Quadratic Substitution, and Parity Decomposition

Formalization of polynomial reflection symmetries, quadratic variable substitution
`(x, y) ↦ (x^2, y^2)`, four-component parity extraction, and the parity-pair cancellation
lemma for bivariate polynomials.

## Main declarations

* **Evaluation injectivity & reflection algebra homomorphisms**:
  `eval2Prod_injective`, `reflectXPoly`,
  `reflectYPoly`, `reflectXYPoly`, and their `eval2Prod` and
  coefficient formulas.
* **Coordinate & central polynomial symmetries**: `IsCentrallySymmetricPoly`,
  `IsXSymmetricPoly`, `IsYSymmetricPoly`, `bind₁` characterizations,
  coefficient parity characterizations, closure operations, and
  `isCentrallySymmetricPoly_of_isXSymmetricPoly_of_isYSymmetricPoly`.
* **Quadratic substitution & 4-component parity extraction**: `quadSubst`,
  `eval2Prod_quadSubst`, `quadSubst_injective`,
  `totalDegree_quadSubst_eq`, `extractParityPoly`,
  `eq_sum_extractParityPoly`, `extractParityPoly_unique`,
  `extractParityPoly_eq_zero_of_isXYSymmetric`,
  `totalDegree_extractParityPoly_le`, and monic leading-term preservation across
  all four parity sectors.
* **Parity-pair cancellation**: `parity_pair_eq_of_add_X_mul_eq`,
  `parity_pair_eq_of_add_Y_mul_eq`, `parity_vec_eq_of_add_X_mul_eq`,
  `parity_vec_eq_of_add_Y_mul_eq`,
  `parity_matrix_eq_of_mulVec_one_X`,
  `parity_matrix_eq_of_mulVec_one_Y`,
  `parity_matrix2_eq_of_mulVec_one_X`, and
  `parity_matrix2_eq_of_mulVec_one_Y`.

## Source correspondence

`Quad_22_02_04.tex` (`arXiv:2202.09575`):
* Section : central, `x`-, and `y`-symmetries of bivariate polynomials.
* Section : quadratic variable
  substitution `(x^2, y^2)` and four-sector parity extraction.
* Section : parity-pair cancellation for polynomial
  pairs and `2 × 2` matrices multiplying `[1, x]ᵀ` (and `[1, y]ᵀ`).

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2202_09575

open BivariateOrthogonal

open Finset MvPolynomial
open scoped Matrix

private lemma mem_restrictTotalDegree_ps {R : Type*} [CommSemiring R] {m : ℕ}
    {p : MvPolynomial (Fin 2) R} : p ∈ restrictTotalDegree (Fin 2) R m ↔ p.totalDegree ≤ m :=
  MvPolynomial.mem_restrictTotalDegree (Fin 2) m p

private lemma coeff_add_ps {R : Type*} [CommSemiring R] (p q : MvPolynomial (Fin 2) R)
    (s : Fin 2 →₀ ℕ) : (p + q).coeff s = p.coeff s + q.coeff s :=
  DFunLike.congr_fun (AddMonoidAlgebra.coeff_add p q) s

private lemma coeff_sub_ps {R : Type*} [CommRing R] (p q : MvPolynomial (Fin 2) R)
    (s : Fin 2 →₀ ℕ) : (p - q).coeff s = p.coeff s - q.coeff s :=
  DFunLike.congr_fun (AddMonoidAlgebra.coeff_sub p q) s

private lemma coeff_neg_ps {R : Type*} [CommRing R] (p : MvPolynomial (Fin 2) R)
    (s : Fin 2 →₀ ℕ) : (-p).coeff s = -p.coeff s :=
  DFunLike.congr_fun (AddMonoidAlgebra.coeff_neg p) s

private lemma eval2Prod_bind₁ {g : Fin 2 → MvPolynomial (Fin 2) ℝ}
    (p : MvPolynomial (Fin 2) ℝ) (z : ℝ × ℝ) :
    eval2Prod (bind₁ g p) z = eval (fun i ↦ eval2Prod (g i) z) p := by
  simp only [eval2Prod_def, eval]
  change (eval₂Hom (RingHom.id ℝ) ![z.1, z.2]) (bind₁ g p) = _
  rw [eval₂Hom_bind₁]

private lemma eval2Prod_eq_eval {p : MvPolynomial (Fin 2) ℝ} {f : Fin 2 → ℝ} {z : ℝ × ℝ}
    (hf0 : f 0 = z.1) (hf1 : f 1 = z.2) : eval f p = eval2Prod p z := by
  rw [eval2Prod_def]
  have hf : f = ![z.1, z.2] := by
    ext i
    fin_cases i <;> simp [hf0, hf1]
  rw [hf]

private lemma fin2_exp_eq (s : Fin 2 →₀ ℕ) :
    s = Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1) := by
  ext i
  fin_cases i <;> simp

private lemma fin2_exp_sum (s : Fin 2 →₀ ℕ) : (s.sum fun _ e ↦ e) = s 0 + s 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]

/-! ### 1. Evaluation Injectivity and Polynomial Reflection Homomorphisms -/

section PolynomialReflections

/-- Polynomial evaluation `eval2Prod : MvPolynomial (Fin 2) ℝ → (ℝ × ℝ → ℝ)` is injective. -/
theorem eval2Prod_injective :
    Function.Injective (eval2Prod : MvPolynomial (Fin 2) ℝ → (ℝ × ℝ → ℝ)) := by
  intro p q hpq
  refine MvPolynomial.funext fun x ↦ ?_
  have hx : ![x 0, x 1] = x := by
    ext i
    fin_cases i <;> rfl
  have hz := congrFun hpq (x 0, x 1)
  simpa only [eval2Prod_def, hx] using hz

private lemma prod_fin2_pow {R : Type*} [CommSemiring R] (f : Fin 2 → MvPolynomial (Fin 2) R)
    (d : Fin 2 →₀ ℕ) :
    (∏ i ∈ d.support, f i ^ d i) = f 0 ^ d 0 * f 1 ^ d 1 := by
  have hsub : d.support ⊆ (Finset.univ : Finset (Fin 2)) := Finset.subset_univ _
  rw [Finset.prod_subset hsub (fun i _ hi ↦ by
    rw [Finsupp.notMem_support_iff.mp hi, pow_zero]), Fin.prod_univ_two]

private lemma bind₁_scale_vars_monomial {R : Type*} [CommRing R] (sx sy : R)
    (d : Fin 2 →₀ ℕ) (r : R) :
    bind₁ ![sx • X 0, sy • X 1] (monomial d r) =
      monomial d (r * sx ^ d 0 * sy ^ d 1) := by
  rw [bind₁_monomial, prod_fin2_pow]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_C_mul, mul_pow, ← C_pow]
  calc C r * (C (sx ^ d 0) * X 0 ^ d 0 * (C (sy ^ d 1) * X 1 ^ d 1))
      = C (r * sx ^ d 0 * sy ^ d 1) * (X 0 ^ d 0 * X 1 ^ d 1) := by
        simp only [map_mul]
        ring
    _ = monomial d (r * sx ^ d 0 * sy ^ d 1) := by
        rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul,
          C_mul_monomial, mul_one, ← fin2_exp_eq d]

private lemma coeff_bind₁_scale_vars {R : Type*} [CommRing R] (sx sy : R)
    (p : MvPolynomial (Fin 2) R) (s : Fin 2 →₀ ℕ) :
    (bind₁ ![sx • X 0, sy • X 1] p).coeff s = p.coeff s * sx ^ s 0 * sy ^ s 1 := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  rw [coeff_sum]
  simp_rw [bind₁_scale_vars_monomial, coeff_monomial]
  by_cases hs : s ∈ p.support
  · rw [Finset.sum_eq_single s (fun d _ hd ↦ by simp [hd]) (fun h ↦ absurd hs h)]
    simp
  · rw [Finset.sum_eq_zero fun d hd ↦ by simp [show d ≠ s from fun h ↦ hs (h ▸ hd)],
      notMem_support_iff.mp hs, zero_mul, zero_mul]

/-- Algebra endomorphism reflecting the first coordinate `(X₀, X₁) ↦ (-X₀, X₁)`. -/
def reflectXPoly {R : Type*} [CommRing R] :
    MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R :=
  bind₁ ![-X 0, X 1]

theorem reflectXPoly_def {R : Type*} [CommRing R] :
    (reflectXPoly : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R) = bind₁ ![-X 0, X 1] :=
  rfl

@[simp] theorem reflectXPoly_X_zero {R : Type*} [CommRing R] :
    reflectXPoly (X 0 : MvPolynomial (Fin 2) R) = -X 0 := by
  simp [reflectXPoly_def]

@[simp] theorem reflectXPoly_X_one {R : Type*} [CommRing R] :
    reflectXPoly (X 1 : MvPolynomial (Fin 2) R) = X 1 := by
  simp [reflectXPoly_def]

theorem reflectXPoly_C {R : Type*} [CommRing R] (a : R) :
    reflectXPoly (C a : MvPolynomial (Fin 2) R) = C a :=
  bind₁_C_right _ a

@[simp] theorem reflectXPoly_reflectXPoly {R : Type*} [CommRing R]
    (p : MvPolynomial (Fin 2) R) : reflectXPoly (reflectXPoly p) = p := by
  have hcomp : (reflectXPoly : MvPolynomial (Fin 2) R →ₐ[R] _).comp reflectXPoly =
      AlgHom.id R _ := by
    ext i
    fin_cases i <;> simp
  exact DFunLike.congr_fun hcomp p

/-- Coefficient formula for `reflectXPoly p`. -/
theorem coeff_reflectXPoly {R : Type*} [CommRing R] (p : MvPolynomial (Fin 2) R)
    (s : Fin 2 →₀ ℕ) : (reflectXPoly p).coeff s = (-1 : R) ^ s 0 * p.coeff s := by
  have hvec : (![-X 0, X 1] : Fin 2 → MvPolynomial (Fin 2) R) =
      ![(-1 : R) • X 0, (1 : R) • X 1] := by
    ext i
    fin_cases i <;> simp
  rw [reflectXPoly_def, hvec, coeff_bind₁_scale_vars, one_pow, mul_one, mul_comm]

@[simp, grind =] theorem eval2Prod_reflectXPoly (p : MvPolynomial (Fin 2) ℝ) (z : ℝ × ℝ) :
    eval2Prod (reflectXPoly p) z = eval2Prod p (-z.1, z.2) := by
  rw [reflectXPoly_def, eval2Prod_bind₁]
  exact eval2Prod_eq_eval (by simp) (by simp)

/-- Algebra endomorphism reflecting the second coordinate `(X₀, X₁) ↦ (X₀, -X₁)`. -/
def reflectYPoly {R : Type*} [CommRing R] :
    MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R :=
  bind₁ ![X 0, -X 1]

theorem reflectYPoly_def {R : Type*} [CommRing R] :
    (reflectYPoly : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R) = bind₁ ![X 0, -X 1] :=
  rfl

@[simp] theorem reflectYPoly_X_zero {R : Type*} [CommRing R] :
    reflectYPoly (X 0 : MvPolynomial (Fin 2) R) = X 0 := by
  simp [reflectYPoly_def]

@[simp] theorem reflectYPoly_X_one {R : Type*} [CommRing R] :
    reflectYPoly (X 1 : MvPolynomial (Fin 2) R) = -X 1 := by
  simp [reflectYPoly_def]

theorem reflectYPoly_C {R : Type*} [CommRing R] (a : R) :
    reflectYPoly (C a : MvPolynomial (Fin 2) R) = C a :=
  bind₁_C_right _ a

@[simp] theorem reflectYPoly_reflectYPoly {R : Type*} [CommRing R]
    (p : MvPolynomial (Fin 2) R) : reflectYPoly (reflectYPoly p) = p := by
  have hcomp : (reflectYPoly : MvPolynomial (Fin 2) R →ₐ[R] _).comp reflectYPoly =
      AlgHom.id R _ := by
    ext i
    fin_cases i <;> simp
  exact DFunLike.congr_fun hcomp p

/-- Coefficient formula for `reflectYPoly p`. -/
theorem coeff_reflectYPoly {R : Type*} [CommRing R] (p : MvPolynomial (Fin 2) R)
    (s : Fin 2 →₀ ℕ) : (reflectYPoly p).coeff s = (-1 : R) ^ s 1 * p.coeff s := by
  have hvec : (![X 0, -X 1] : Fin 2 → MvPolynomial (Fin 2) R) =
      ![(1 : R) • X 0, (-1 : R) • X 1] := by
    ext i
    fin_cases i <;> simp
  rw [reflectYPoly_def, hvec, coeff_bind₁_scale_vars, one_pow, mul_one, mul_comm]

@[simp, grind =] theorem eval2Prod_reflectYPoly (p : MvPolynomial (Fin 2) ℝ) (z : ℝ × ℝ) :
    eval2Prod (reflectYPoly p) z = eval2Prod p (z.1, -z.2) := by
  rw [reflectYPoly_def, eval2Prod_bind₁]
  exact eval2Prod_eq_eval (by simp) (by simp)

/-- Algebra endomorphism reflecting both coordinates `(X₀, X₁) ↦ (-X₀, -X₁)`. -/
def reflectXYPoly {R : Type*} [CommRing R] :
    MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R :=
  bind₁ ![-X 0, -X 1]

theorem reflectXYPoly_def {R : Type*} [CommRing R] :
    (reflectXYPoly : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R) = bind₁ ![-X 0, -X 1] :=
  rfl

@[simp] theorem reflectXYPoly_X_zero {R : Type*} [CommRing R] :
    reflectXYPoly (X 0 : MvPolynomial (Fin 2) R) = -X 0 := by
  simp [reflectXYPoly_def]

@[simp] theorem reflectXYPoly_X_one {R : Type*} [CommRing R] :
    reflectXYPoly (X 1 : MvPolynomial (Fin 2) R) = -X 1 := by
  simp [reflectXYPoly_def]

theorem reflectXYPoly_C {R : Type*} [CommRing R] (a : R) :
    reflectXYPoly (C a : MvPolynomial (Fin 2) R) = C a :=
  bind₁_C_right _ a

@[simp] theorem reflectXYPoly_reflectXYPoly {R : Type*} [CommRing R]
    (p : MvPolynomial (Fin 2) R) : reflectXYPoly (reflectXYPoly p) = p := by
  have hcomp : (reflectXYPoly : MvPolynomial (Fin 2) R →ₐ[R] _).comp reflectXYPoly =
      AlgHom.id R _ := by
    ext i
    fin_cases i <;> simp
  exact DFunLike.congr_fun hcomp p

/-- Coefficient formula for `reflectXYPoly p`. -/
theorem coeff_reflectXYPoly {R : Type*} [CommRing R] (p : MvPolynomial (Fin 2) R)
    (s : Fin 2 →₀ ℕ) : (reflectXYPoly p).coeff s = (-1 : R) ^ (s 0 + s 1) * p.coeff s := by
  have hvec : (![-X 0, -X 1] : Fin 2 → MvPolynomial (Fin 2) R) =
      ![(-1 : R) • X 0, (-1 : R) • X 1] := by
    ext i
    fin_cases i <;> simp
  rw [reflectXYPoly_def, hvec, coeff_bind₁_scale_vars, pow_add]
  ring

@[simp, grind =] theorem eval2Prod_reflectXYPoly (p : MvPolynomial (Fin 2) ℝ) (z : ℝ × ℝ) :
    eval2Prod (reflectXYPoly p) z = eval2Prod p (-z.1, -z.2) := by
  rw [reflectXYPoly_def, eval2Prod_bind₁]
  exact eval2Prod_eq_eval (by simp) (by simp)

/-- Composing `reflectXPoly` and `reflectYPoly` gives `reflectXYPoly`. -/
theorem reflectXPoly_reflectYPoly {R : Type*} [CommRing R] (p : MvPolynomial (Fin 2) R) :
    reflectXPoly (reflectYPoly p) = reflectXYPoly p := by
  have hcomp : (reflectXPoly : MvPolynomial (Fin 2) R →ₐ[R] _).comp reflectYPoly =
      reflectXYPoly := by
    ext i
    fin_cases i <;> simp
  exact DFunLike.congr_fun hcomp p

/-- Composing `reflectYPoly` and `reflectXPoly` gives `reflectXYPoly`. -/
theorem reflectYPoly_reflectXPoly {R : Type*} [CommRing R] (p : MvPolynomial (Fin 2) R) :
    reflectYPoly (reflectXPoly p) = reflectXYPoly p := by
  have hcomp : (reflectYPoly : MvPolynomial (Fin 2) R →ₐ[R] _).comp reflectXPoly =
      reflectXYPoly := by
    ext i
    fin_cases i <;> simp
  exact DFunLike.congr_fun hcomp p

end PolynomialReflections

/-! ### 2. Central, X-, and Y-Symmetries of Bivariate Polynomials -/

section PolynomialSymmetries

/-- A real bivariate polynomial `p` is **centrally symmetric** of parity order `n` if
`p (-x, -y) = (-1)^n * p (x, y)` for all `(x, y) : ℝ × ℝ`. -/
def IsCentrallySymmetricPoly (n : ℕ) (p : MvPolynomial (Fin 2) ℝ) : Prop :=
  ∀ z : ℝ × ℝ, eval2Prod p (-z.1, -z.2) = (-1 : ℝ) ^ n * eval2Prod p z

theorem isCentrallySymmetricPoly_def (n : ℕ) (p : MvPolynomial (Fin 2) ℝ) :
    IsCentrallySymmetricPoly n p =
      (∀ z : ℝ × ℝ, eval2Prod p (-z.1, -z.2) = (-1 : ℝ) ^ n * eval2Prod p z) := rfl

@[simp, grind =] theorem isCentrallySymmetricPoly_iff {n : ℕ} {p : MvPolynomial (Fin 2) ℝ} :
    IsCentrallySymmetricPoly n p ↔
      ∀ z : ℝ × ℝ, eval2Prod p (-z.1, -z.2) = (-1 : ℝ) ^ n * eval2Prod p z := Iff.rfl

/-- A real bivariate polynomial `p` is **`x`-symmetric** of parity order `h` if
`p (-x, y) = (-1)^h * p (x, y)` for all `(x, y) : ℝ × ℝ`. -/
def IsXSymmetricPoly (h : ℕ) (p : MvPolynomial (Fin 2) ℝ) : Prop :=
  ∀ z : ℝ × ℝ, eval2Prod p (-z.1, z.2) = (-1 : ℝ) ^ h * eval2Prod p z

theorem isXSymmetricPoly_def (h : ℕ) (p : MvPolynomial (Fin 2) ℝ) :
    IsXSymmetricPoly h p =
      (∀ z : ℝ × ℝ, eval2Prod p (-z.1, z.2) = (-1 : ℝ) ^ h * eval2Prod p z) := rfl

@[simp, grind =] theorem isXSymmetricPoly_iff {h : ℕ} {p : MvPolynomial (Fin 2) ℝ} :
    IsXSymmetricPoly h p ↔
      ∀ z : ℝ × ℝ, eval2Prod p (-z.1, z.2) = (-1 : ℝ) ^ h * eval2Prod p z := Iff.rfl

/-- A real bivariate polynomial `p` is **`y`-symmetric** of parity order `k` if
`p (x, -y) = (-1)^k * p (x, y)` for all `(x, y) : ℝ × ℝ`. -/
def IsYSymmetricPoly (k : ℕ) (p : MvPolynomial (Fin 2) ℝ) : Prop :=
  ∀ z : ℝ × ℝ, eval2Prod p (z.1, -z.2) = (-1 : ℝ) ^ k * eval2Prod p z

theorem isYSymmetricPoly_def (k : ℕ) (p : MvPolynomial (Fin 2) ℝ) :
    IsYSymmetricPoly k p =
      (∀ z : ℝ × ℝ, eval2Prod p (z.1, -z.2) = (-1 : ℝ) ^ k * eval2Prod p z) := rfl

@[simp, grind =] theorem isYSymmetricPoly_iff {k : ℕ} {p : MvPolynomial (Fin 2) ℝ} :
    IsYSymmetricPoly k p ↔
      ∀ z : ℝ × ℝ, eval2Prod p (z.1, -z.2) = (-1 : ℝ) ^ k * eval2Prod p z := Iff.rfl

private lemma neg_one_pow_real_eq_ite (m : ℕ) :
    (-1 : ℝ) ^ m = if m % 2 = 0 then 1 else -1 := by
  rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · have hm : (r + r) % 2 = 0 := by omega
    rw [hm, ← two_mul, pow_mul]; norm_num
  · have hm : (2 * r + 1) % 2 = 1 := by omega
    rw [hm, pow_add, pow_mul, pow_one]; norm_num

private lemma neg_one_pow_mul_eq_iff_coeff_zero {a b : ℕ} {c : ℝ}
    (h : (-1 : ℝ) ^ a * c = (-1 : ℝ) ^ b * c) : a % 2 ≠ b % 2 → c = 0 := by
  intro hne
  rw [neg_one_pow_real_eq_ite a, neg_one_pow_real_eq_ite b] at h
  have ha : a % 2 = 0 ∨ a % 2 = 1 := Nat.mod_two_eq_zero_or_one a
  have hb : b % 2 = 0 ∨ b % 2 = 1 := Nat.mod_two_eq_zero_or_one b
  rcases ha with ha0 | ha1 <;> rcases hb with hb0 | hb1
  · exact absurd (ha0.trans hb0.symm) hne
  · simp only [ha0, ↓reduceIte, hb1, one_ne_zero, one_mul, neg_one_mul] at h; linarith
  · simp only [ha1, one_ne_zero, ↓reduceIte, hb0, neg_one_mul, one_mul] at h; linarith
  · exact absurd (ha1.trans hb1.symm) hne

/-- Algebraic characterization of `IsCentrallySymmetricPoly` via `reflectXYPoly`. -/
theorem isCentrallySymmetricPoly_iff_reflectXYPoly {n : ℕ} {p : MvPolynomial (Fin 2) ℝ} :
    IsCentrallySymmetricPoly n p ↔ reflectXYPoly p = ((-1 : ℝ) ^ n) • p := by
  rw [isCentrallySymmetricPoly_iff]
  refine ⟨fun h ↦ eval2Prod_injective (_root_.funext fun z ↦ ?_), fun h z ↦ ?_⟩
  · simpa [eval2Prod_reflectXYPoly, eval2Prod_smul] using h z
  · simpa [eval2Prod_reflectXYPoly, eval2Prod_smul] using congrArg (fun q ↦ eval2Prod q z) h

/-- Algebraic characterization of `IsCentrallySymmetricPoly` via `bind₁`. -/
theorem isCentrallySymmetricPoly_iff_bind₁ {n : ℕ} {p : MvPolynomial (Fin 2) ℝ} :
    IsCentrallySymmetricPoly n p ↔ bind₁ ![-X 0, -X 1] p = ((-1 : ℝ) ^ n) • p :=
  isCentrallySymmetricPoly_iff_reflectXYPoly

/-- Coefficient parity characterization of `IsCentrallySymmetricPoly`: `p` is centrally symmetric
of parity `n` iff every monomial exponent `(s 0, s 1)` with `(s 0 + s 1) % 2 ≠ n % 2` has zero
coefficient in `p`. -/
theorem isCentrallySymmetricPoly_iff_coeff {n : ℕ} {p : MvPolynomial (Fin 2) ℝ} :
    IsCentrallySymmetricPoly n p ↔
      ∀ s : Fin 2 →₀ ℕ, (s 0 + s 1) % 2 ≠ n % 2 → p.coeff s = 0 := by
  rw [isCentrallySymmetricPoly_iff_reflectXYPoly, MvPolynomial.ext_iff]
  refine ⟨fun h s hne ↦ ?_, fun h s ↦ ?_⟩
  · have hs := h s
    rw [coeff_reflectXYPoly, coeff_smul, smul_eq_mul] at hs
    exact neg_one_pow_mul_eq_iff_coeff_zero hs hne
  · rw [coeff_reflectXYPoly, coeff_smul, smul_eq_mul]
    by_cases hpar : (s 0 + s 1) % 2 = n % 2
    · rw [neg_one_pow_real_eq_ite (s 0 + s 1), neg_one_pow_real_eq_ite n, hpar]
    · simp [h s hpar]

/-- If `p` is centrally symmetric of order `n`, then any coefficient with `(s 0 + s 1) % 2 ≠ n % 2`
vanishes. -/
theorem IsCentrallySymmetricPoly.coeff_eq_zero {n : ℕ} {p : MvPolynomial (Fin 2) ℝ}
    (hp : IsCentrallySymmetricPoly n p) {s : Fin 2 →₀ ℕ} (hs : (s 0 + s 1) % 2 ≠ n % 2) :
    p.coeff s = 0 :=
  isCentrallySymmetricPoly_iff_coeff.mp hp s hs

/-- Algebraic characterization of `IsXSymmetricPoly` via `reflectXPoly`. -/
theorem isXSymmetricPoly_iff_reflectXPoly {h : ℕ} {p : MvPolynomial (Fin 2) ℝ} :
    IsXSymmetricPoly h p ↔ reflectXPoly p = ((-1 : ℝ) ^ h) • p := by
  rw [isXSymmetricPoly_iff]
  refine ⟨fun hp ↦ eval2Prod_injective (_root_.funext fun z ↦ ?_), fun hp z ↦ ?_⟩
  · simpa [eval2Prod_reflectXPoly, eval2Prod_smul] using hp z
  · simpa [eval2Prod_reflectXPoly, eval2Prod_smul] using congrArg (fun q ↦ eval2Prod q z) hp

/-- Algebraic characterization of `IsXSymmetricPoly` via `bind₁`. -/
theorem isXSymmetricPoly_iff_bind₁ {h : ℕ} {p : MvPolynomial (Fin 2) ℝ} :
    IsXSymmetricPoly h p ↔ bind₁ ![-X 0, X 1] p = ((-1 : ℝ) ^ h) • p :=
  isXSymmetricPoly_iff_reflectXPoly

/-- Coefficient parity characterization of `IsXSymmetricPoly`: `p` is `x`-symmetric of parity `h`
iff every monomial exponent `(s 0, s 1)` with `s 0 % 2 ≠ h % 2` has zero coefficient in `p`. -/
theorem isXSymmetricPoly_iff_coeff {h : ℕ} {p : MvPolynomial (Fin 2) ℝ} :
    IsXSymmetricPoly h p ↔ ∀ s : Fin 2 →₀ ℕ, s 0 % 2 ≠ h % 2 → p.coeff s = 0 := by
  rw [isXSymmetricPoly_iff_reflectXPoly, MvPolynomial.ext_iff]
  refine ⟨fun hp s hne ↦ ?_, fun hp s ↦ ?_⟩
  · have hs := hp s
    rw [coeff_reflectXPoly, coeff_smul, smul_eq_mul] at hs
    exact neg_one_pow_mul_eq_iff_coeff_zero hs hne
  · rw [coeff_reflectXPoly, coeff_smul, smul_eq_mul]
    by_cases hpar : s 0 % 2 = h % 2
    · rw [neg_one_pow_real_eq_ite (s 0), neg_one_pow_real_eq_ite h, hpar]
    · simp [hp s hpar]

/-- If `p` is `x`-symmetric of order `h`, then any coefficient with `s 0 % 2 ≠ h % 2` vanishes. -/
theorem IsXSymmetricPoly.coeff_eq_zero {h : ℕ} {p : MvPolynomial (Fin 2) ℝ}
    (hp : IsXSymmetricPoly h p) {s : Fin 2 →₀ ℕ} (hs : s 0 % 2 ≠ h % 2) : p.coeff s = 0 :=
  isXSymmetricPoly_iff_coeff.mp hp s hs

/-- Algebraic characterization of `IsYSymmetricPoly` via `reflectYPoly`. -/
theorem isYSymmetricPoly_iff_reflectYPoly {k : ℕ} {p : MvPolynomial (Fin 2) ℝ} :
    IsYSymmetricPoly k p ↔ reflectYPoly p = ((-1 : ℝ) ^ k) • p := by
  rw [isYSymmetricPoly_iff]
  refine ⟨fun hp ↦ eval2Prod_injective (_root_.funext fun z ↦ ?_), fun hp z ↦ ?_⟩
  · simpa [eval2Prod_reflectYPoly, eval2Prod_smul] using hp z
  · simpa [eval2Prod_reflectYPoly, eval2Prod_smul] using congrArg (fun q ↦ eval2Prod q z) hp

/-- Algebraic characterization of `IsYSymmetricPoly` via `bind₁`. -/
theorem isYSymmetricPoly_iff_bind₁ {k : ℕ} {p : MvPolynomial (Fin 2) ℝ} :
    IsYSymmetricPoly k p ↔ bind₁ ![X 0, -X 1] p = ((-1 : ℝ) ^ k) • p :=
  isYSymmetricPoly_iff_reflectYPoly

/-- Coefficient parity characterization of `IsYSymmetricPoly`: `p` is `y`-symmetric of parity `k`
iff every monomial exponent `(s 0, s 1)` with `s 1 % 2 ≠ k % 2` has zero coefficient in `p`. -/
theorem isYSymmetricPoly_iff_coeff {k : ℕ} {p : MvPolynomial (Fin 2) ℝ} :
    IsYSymmetricPoly k p ↔ ∀ s : Fin 2 →₀ ℕ, s 1 % 2 ≠ k % 2 → p.coeff s = 0 := by
  rw [isYSymmetricPoly_iff_reflectYPoly, MvPolynomial.ext_iff]
  refine ⟨fun hp s hne ↦ ?_, fun hp s ↦ ?_⟩
  · have hs := hp s
    rw [coeff_reflectYPoly, coeff_smul, smul_eq_mul] at hs
    exact neg_one_pow_mul_eq_iff_coeff_zero hs hne
  · rw [coeff_reflectYPoly, coeff_smul, smul_eq_mul]
    by_cases hpar : s 1 % 2 = k % 2
    · rw [neg_one_pow_real_eq_ite (s 1), neg_one_pow_real_eq_ite k, hpar]
    · simp [hp s hpar]

/-- If `p` is `y`-symmetric of order `k`, then any coefficient with `s 1 % 2 ≠ k % 2` vanishes. -/
theorem IsYSymmetricPoly.coeff_eq_zero {k : ℕ} {p : MvPolynomial (Fin 2) ℝ}
    (hp : IsYSymmetricPoly k p) {s : Fin 2 →₀ ℕ} (hs : s 1 % 2 ≠ k % 2) : p.coeff s = 0 :=
  isYSymmetricPoly_iff_coeff.mp hp s hs

/-- A polynomial that is `x`-symmetric of order `h` and `y`-symmetric of order `k` is centrally
symmetric of order `h + k`. -/
theorem isCentrallySymmetricPoly_of_isXSymmetricPoly_of_isYSymmetricPoly {h k : ℕ}
    {p : MvPolynomial (Fin 2) ℝ} (hx : IsXSymmetricPoly h p) (hy : IsYSymmetricPoly k p) :
    IsCentrallySymmetricPoly (h + k) p := by
  intro z; rw [hy (-z.1, z.2), hx z, pow_add]; ring

/-- The zero polynomial is centrally symmetric of every parity order. -/
theorem isCentrallySymmetricPoly_zero (n : ℕ) :
    IsCentrallySymmetricPoly n (0 : MvPolynomial (Fin 2) ℝ) := fun z ↦ by simp

/-- Central symmetry depends only on `n % 2`. -/
theorem isCentrallySymmetricPoly_mod_two_iff {n₁ n₂ : ℕ} (hmod : n₁ % 2 = n₂ % 2)
    {p : MvPolynomial (Fin 2) ℝ} :
    IsCentrallySymmetricPoly n₁ p ↔ IsCentrallySymmetricPoly n₂ p := by
  simp only [isCentrallySymmetricPoly_iff, neg_one_pow_real_eq_ite, hmod]

/-- Central symmetry of parity `n` is closed under addition. -/
theorem IsCentrallySymmetricPoly.add {n : ℕ} {p q : MvPolynomial (Fin 2) ℝ}
    (hp : IsCentrallySymmetricPoly n p) (hq : IsCentrallySymmetricPoly n q) :
    IsCentrallySymmetricPoly n (p + q) := fun z ↦ by simp only [eval2Prod_add, hp z, hq z, mul_add]

/-- Central symmetry of parity `n` is closed under negation. -/
theorem IsCentrallySymmetricPoly.neg {n : ℕ} {p : MvPolynomial (Fin 2) ℝ}
    (hp : IsCentrallySymmetricPoly n p) : IsCentrallySymmetricPoly n (-p) := fun z ↦ by
  simp only [eval2Prod_neg, hp z, mul_neg]

/-- Central symmetry of parity `n` is closed under subtraction. -/
theorem IsCentrallySymmetricPoly.sub {n : ℕ} {p q : MvPolynomial (Fin 2) ℝ}
    (hp : IsCentrallySymmetricPoly n p) (hq : IsCentrallySymmetricPoly n q) :
    IsCentrallySymmetricPoly n (p - q) := fun z ↦ by simp only [eval2Prod_sub, hp z, hq z, mul_sub]

/-- Central symmetry of parity `n` is closed under scalar multiplication. -/
theorem IsCentrallySymmetricPoly.smul {n : ℕ} (a : ℝ) {p : MvPolynomial (Fin 2) ℝ}
    (hp : IsCentrallySymmetricPoly n p) : IsCentrallySymmetricPoly n (a • p) := fun z ↦ by
  simp only [eval2Prod_smul, hp z]; ring

/-- Central symmetry of parity `n` is closed under finite sums. -/
theorem IsCentrallySymmetricPoly.sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin 2) ℝ) (hf : ∀ i ∈ s, IsCentrallySymmetricPoly n (f i)) :
    IsCentrallySymmetricPoly n (∑ i ∈ s, f i) := fun z ↦ by
  simp only [eval2Prod_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun i hi ↦ hf i hi z

/-- Multiplying two centrally symmetric polynomials adds their parity orders. -/
theorem IsCentrallySymmetricPoly.mul {n₁ n₂ : ℕ} {p q : MvPolynomial (Fin 2) ℝ}
    (hp : IsCentrallySymmetricPoly n₁ p) (hq : IsCentrallySymmetricPoly n₂ q) :
    IsCentrallySymmetricPoly (n₁ + n₂) (p * q) := fun z ↦ by
  simp only [eval2Prod_mul, hp z, hq z, pow_add]; ring

/-- The zero polynomial is `x`-symmetric of every parity order. -/
theorem isXSymmetricPoly_zero (h : ℕ) :
    IsXSymmetricPoly h (0 : MvPolynomial (Fin 2) ℝ) := fun z ↦ by simp

/-- Constant polynomials are `x`-even (`IsXSymmetricPoly 0`). -/
theorem isXSymmetricPoly_C (a : ℝ) : IsXSymmetricPoly 0 (C a) := fun z ↦ by simp

/-- The coordinate polynomial `X 0` is `x`-odd (`IsXSymmetricPoly 1`). -/
theorem isXSymmetricPoly_X_zero : IsXSymmetricPoly 1 (X 0 : MvPolynomial (Fin 2) ℝ) :=
  fun z ↦ by simp

/-- The coordinate polynomial `X 1` is `x`-even (`IsXSymmetricPoly 0`). -/
theorem isXSymmetricPoly_X_one : IsXSymmetricPoly 0 (X 1 : MvPolynomial (Fin 2) ℝ) :=
  fun z ↦ by simp

/-- `x`-symmetry depends only on `h % 2`. -/
theorem isXSymmetricPoly_mod_two_iff {h₁ h₂ : ℕ} (hmod : h₁ % 2 = h₂ % 2)
    {p : MvPolynomial (Fin 2) ℝ} : IsXSymmetricPoly h₁ p ↔ IsXSymmetricPoly h₂ p := by
  simp only [isXSymmetricPoly_iff, neg_one_pow_real_eq_ite, hmod]

/-- `x`-symmetry of parity `h` is closed under addition. -/
theorem IsXSymmetricPoly.add {h : ℕ} {p q : MvPolynomial (Fin 2) ℝ}
    (hp : IsXSymmetricPoly h p) (hq : IsXSymmetricPoly h q) : IsXSymmetricPoly h (p + q) :=
  fun z ↦ by simp only [eval2Prod_add, hp z, hq z, mul_add]

/-- `x`-symmetry of parity `h` is closed under negation. -/
theorem IsXSymmetricPoly.neg {h : ℕ} {p : MvPolynomial (Fin 2) ℝ}
    (hp : IsXSymmetricPoly h p) : IsXSymmetricPoly h (-p) := fun z ↦ by
  simp only [eval2Prod_neg, hp z, mul_neg]

/-- `x`-symmetry of parity `h` is closed under subtraction. -/
theorem IsXSymmetricPoly.sub {h : ℕ} {p q : MvPolynomial (Fin 2) ℝ}
    (hp : IsXSymmetricPoly h p) (hq : IsXSymmetricPoly h q) : IsXSymmetricPoly h (p - q) :=
  fun z ↦ by simp only [eval2Prod_sub, hp z, hq z, mul_sub]

/-- `x`-symmetry of parity `h` is closed under scalar multiplication. -/
theorem IsXSymmetricPoly.smul {h : ℕ} (a : ℝ) {p : MvPolynomial (Fin 2) ℝ}
    (hp : IsXSymmetricPoly h p) : IsXSymmetricPoly h (a • p) := fun z ↦ by
  simp only [eval2Prod_smul, hp z]; ring

/-- `x`-symmetry of parity `h` is closed under finite sums. -/
theorem IsXSymmetricPoly.sum {h : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin 2) ℝ) (hf : ∀ i ∈ s, IsXSymmetricPoly h (f i)) :
    IsXSymmetricPoly h (∑ i ∈ s, f i) := fun z ↦ by
  simp only [eval2Prod_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun i hi ↦ hf i hi z

/-- Multiplying two `x`-symmetric polynomials adds their parity orders. -/
theorem IsXSymmetricPoly.mul {h₁ h₂ : ℕ} {p q : MvPolynomial (Fin 2) ℝ}
    (hp : IsXSymmetricPoly h₁ p) (hq : IsXSymmetricPoly h₂ q) :
    IsXSymmetricPoly (h₁ + h₂) (p * q) := fun z ↦ by
  simp only [eval2Prod_mul, hp z, hq z, pow_add]; ring

/-- The zero polynomial is `y`-symmetric of every parity order. -/
theorem isYSymmetricPoly_zero (k : ℕ) :
    IsYSymmetricPoly k (0 : MvPolynomial (Fin 2) ℝ) := fun z ↦ by simp

/-- Constant polynomials are `y`-even (`IsYSymmetricPoly 0`). -/
theorem isYSymmetricPoly_C (a : ℝ) : IsYSymmetricPoly 0 (C a) := fun z ↦ by simp

/-- The coordinate polynomial `X 0` is `y`-even (`IsYSymmetricPoly 0`). -/
theorem isYSymmetricPoly_X_zero : IsYSymmetricPoly 0 (X 0 : MvPolynomial (Fin 2) ℝ) :=
  fun z ↦ by simp

/-- The coordinate polynomial `X 1` is `y`-odd (`IsYSymmetricPoly 1`). -/
theorem isYSymmetricPoly_X_one : IsYSymmetricPoly 1 (X 1 : MvPolynomial (Fin 2) ℝ) :=
  fun z ↦ by simp

/-- `y`-symmetry depends only on `k % 2`. -/
theorem isYSymmetricPoly_mod_two_iff {k₁ k₂ : ℕ} (hmod : k₁ % 2 = k₂ % 2)
    {p : MvPolynomial (Fin 2) ℝ} : IsYSymmetricPoly k₁ p ↔ IsYSymmetricPoly k₂ p := by
  simp only [isYSymmetricPoly_iff, neg_one_pow_real_eq_ite, hmod]

/-- `y`-symmetry of parity `k` is closed under addition. -/
theorem IsYSymmetricPoly.add {k : ℕ} {p q : MvPolynomial (Fin 2) ℝ}
    (hp : IsYSymmetricPoly k p) (hq : IsYSymmetricPoly k q) : IsYSymmetricPoly k (p + q) :=
  fun z ↦ by simp only [eval2Prod_add, hp z, hq z, mul_add]

/-- `y`-symmetry of parity `k` is closed under negation. -/
theorem IsYSymmetricPoly.neg {k : ℕ} {p : MvPolynomial (Fin 2) ℝ}
    (hp : IsYSymmetricPoly k p) : IsYSymmetricPoly k (-p) := fun z ↦ by
  simp only [eval2Prod_neg, hp z, mul_neg]

/-- `y`-symmetry of parity `k` is closed under subtraction. -/
theorem IsYSymmetricPoly.sub {k : ℕ} {p q : MvPolynomial (Fin 2) ℝ}
    (hp : IsYSymmetricPoly k p) (hq : IsYSymmetricPoly k q) : IsYSymmetricPoly k (p - q) :=
  fun z ↦ by simp only [eval2Prod_sub, hp z, hq z, mul_sub]

/-- `y`-symmetry of parity `k` is closed under scalar multiplication. -/
theorem IsYSymmetricPoly.smul {k : ℕ} (a : ℝ) {p : MvPolynomial (Fin 2) ℝ}
    (hp : IsYSymmetricPoly k p) : IsYSymmetricPoly k (a • p) := fun z ↦ by
  simp only [eval2Prod_smul, hp z]; ring

/-- `y`-symmetry of parity `k` is closed under finite sums. -/
theorem IsYSymmetricPoly.sum {k : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin 2) ℝ) (hf : ∀ i ∈ s, IsYSymmetricPoly k (f i)) :
    IsYSymmetricPoly k (∑ i ∈ s, f i) := fun z ↦ by
  simp only [eval2Prod_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun i hi ↦ hf i hi z

/-- Multiplying two `y`-symmetric polynomials adds their parity orders. -/
theorem IsYSymmetricPoly.mul {k₁ k₂ : ℕ} {p q : MvPolynomial (Fin 2) ℝ}
    (hp : IsYSymmetricPoly k₁ p) (hq : IsYSymmetricPoly k₂ q) :
    IsYSymmetricPoly (k₁ + k₂) (p * q) := fun z ↦ by
  simp only [eval2Prod_mul, hp z, hq z, pow_add]; ring

/-- Each canonical monomial `bivariateXVec ℝ n k` is `x`-symmetric of order `n - k.1`. -/
theorem isXSymmetricPoly_bivariateXVec (n : ℕ) (k : Fin (n + 1)) :
    IsXSymmetricPoly (n - k.1) (bivariateXVec ℝ n k) := fun z ↦ by
  simp only [bivariateXVec_apply, eval2Prod_mul, eval2Prod_pow, eval2Prod_X_zero, eval2Prod_X_one]
  rw [neg_pow]
  ring

/-- Each canonical monomial `bivariateXVec ℝ n k` is `y`-symmetric of order `k.1`. -/
theorem isYSymmetricPoly_bivariateXVec (n : ℕ) (k : Fin (n + 1)) :
    IsYSymmetricPoly k.1 (bivariateXVec ℝ n k) := fun z ↦ by
  simp only [bivariateXVec_apply, eval2Prod_mul, eval2Prod_pow, eval2Prod_X_zero, eval2Prod_X_one]
  rw [neg_pow]
  ring

/-- Each canonical monomial `bivariateXVec ℝ n k` is centrally symmetric of order `n`. -/
theorem isCentrallySymmetricPoly_bivariateXVec (n : ℕ) (k : Fin (n + 1)) :
    IsCentrallySymmetricPoly n (bivariateXVec ℝ n k) := by
  have hk : n - k.1 + k.1 = n := by omega
  have hcomb := isCentrallySymmetricPoly_of_isXSymmetricPoly_of_isYSymmetricPoly
    (isXSymmetricPoly_bivariateXVec n k) (isYSymmetricPoly_bivariateXVec n k)
  simpa only [hk] using hcomb

end PolynomialSymmetries

/-! ### 3. Quadratic Substitution and Four-Component Parity Extraction -/

section QuadSubstAndParityExtraction

/-- Quadratic variable substitution `(X₀, X₁) ↦ (X₀², X₁²)`. -/
def quadSubst {R : Type*} [CommRing R] (p : MvPolynomial (Fin 2) R) :
    MvPolynomial (Fin 2) R :=
  bind₁ ![X 0 ^ 2, X 1 ^ 2] p

theorem quadSubst_def {R : Type*} [CommRing R] (p : MvPolynomial (Fin 2) R) :
    quadSubst p = bind₁ ![X 0 ^ 2, X 1 ^ 2] p := rfl

@[simp, grind =] theorem eval2Prod_quadSubst (p : MvPolynomial (Fin 2) ℝ) (z : ℝ × ℝ) :
    eval2Prod (quadSubst p) z = eval2Prod p (quadMap z) := by
  rw [quadSubst_def, eval2Prod_bind₁]
  exact eval2Prod_eq_eval (by simp) (by simp)

@[simp] theorem quadSubst_zero {R : Type*} [CommRing R] :
    quadSubst (0 : MvPolynomial (Fin 2) R) = 0 := by simp [quadSubst_def]

@[simp] theorem quadSubst_one {R : Type*} [CommRing R] :
    quadSubst (1 : MvPolynomial (Fin 2) R) = 1 := by simp [quadSubst_def]

@[simp] theorem quadSubst_C {R : Type*} [CommRing R] (a : R) :
    quadSubst (C a : MvPolynomial (Fin 2) R) = C a := by rw [quadSubst_def, bind₁_C_right]

@[simp] theorem quadSubst_X_zero {R : Type*} [CommRing R] :
    quadSubst (X 0 : MvPolynomial (Fin 2) R) = X 0 ^ 2 := by simp [quadSubst_def]

@[simp] theorem quadSubst_X_one {R : Type*} [CommRing R] :
    quadSubst (X 1 : MvPolynomial (Fin 2) R) = X 1 ^ 2 := by simp [quadSubst_def]

/-- Additivity of `quadSubst`. -/
theorem quadSubst_add {R : Type*} [CommRing R] (p q : MvPolynomial (Fin 2) R) :
    quadSubst (p + q) = quadSubst p + quadSubst q := by simp [quadSubst_def]

/-- Negation preservation for `quadSubst`. -/
theorem quadSubst_neg {R : Type*} [CommRing R] (p : MvPolynomial (Fin 2) R) :
    quadSubst (-p) = -quadSubst p := by simp [quadSubst_def]

/-- Subtraction preservation for `quadSubst`. -/
theorem quadSubst_sub {R : Type*} [CommRing R] (p q : MvPolynomial (Fin 2) R) :
    quadSubst (p - q) = quadSubst p - quadSubst q := by simp [quadSubst_def]

/-- Multiplicativity of `quadSubst`. -/
theorem quadSubst_mul {R : Type*} [CommRing R] (p q : MvPolynomial (Fin 2) R) :
    quadSubst (p * q) = quadSubst p * quadSubst q := by simp [quadSubst_def]

/-- Power preservation for `quadSubst`. -/
theorem quadSubst_pow {R : Type*} [CommRing R] (p : MvPolynomial (Fin 2) R) (n : ℕ) :
    quadSubst (p ^ n) = quadSubst p ^ n := by simp [quadSubst_def]

/-- Scalar multiplication preservation for `quadSubst`. -/
theorem quadSubst_smul {R : Type*} [CommRing R] (a : R) (p : MvPolynomial (Fin 2) R) :
    quadSubst (a • p) = a • quadSubst p := by simp [quadSubst_def]

/-- Finite-sum preservation for `quadSubst`. -/
theorem quadSubst_sum {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin 2) R) :
    quadSubst (∑ i ∈ s, f i) = ∑ i ∈ s, quadSubst (f i) := by simp [quadSubst_def]

/-- Action of `quadSubst` on a single monomial `monomial d r`. -/
theorem quadSubst_monomial {R : Type*} [CommRing R] (d : Fin 2 →₀ ℕ) (r : R) :
    quadSubst (monomial d r) = monomial (2 • d) r := by
  rw [quadSubst_def, bind₁_monomial, prod_fin2_pow]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← pow_mul]
  rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul,
    C_mul_monomial, mul_one]
  have hexp : Finsupp.single (0 : Fin 2) (2 * d 0) + Finsupp.single (1 : Fin 2) (2 * d 1) =
      2 • d := by
    ext i
    fin_cases i <;> simp
  rw [hexp]

private lemma two_smul_exp_injective : Function.Injective (fun d : Fin 2 →₀ ℕ ↦ 2 • d) := by
  intro d₁ d₂ h; ext i; have hi := congrArg (fun f : Fin 2 →₀ ℕ ↦ f i) h; dsimp at hi; omega

/-- Coefficient of `quadSubst p` at an even exponent `2 • s` equals `p.coeff s`. -/
@[simp] theorem coeff_quadSubst {R : Type*} [CommRing R] (p : MvPolynomial (Fin 2) R)
    (s : Fin 2 →₀ ℕ) : (quadSubst p).coeff (2 • s) = p.coeff s := by
  classical
  conv_lhs => rw [p.as_sum, quadSubst_sum]
  rw [coeff_sum]; simp_rw [quadSubst_monomial, coeff_monomial]
  by_cases hs : s ∈ p.support
  · rw [Finset.sum_eq_single s
      (fun d _ hd ↦ ite_eq_right fun h ↦ absurd (two_smul_exp_injective h) hd)
      (fun h ↦ absurd hs h)]
    simp
  · rw [Finset.sum_eq_zero fun d hd ↦ ite_eq_right fun h ↦ by
        exact hs ((two_smul_exp_injective h) ▸ hd),
      notMem_support_iff.mp hs]

/-- Coefficients of `quadSubst p` vanish at any exponent with an odd coordinate. -/
theorem coeff_quadSubst_of_odd {R : Type*} [CommRing R] (p : MvPolynomial (Fin 2) R)
    {s : Fin 2 →₀ ℕ} (hs : s 0 % 2 ≠ 0 ∨ s 1 % 2 ≠ 0) : (quadSubst p).coeff s = 0 := by
  classical
  conv_lhs => rw [p.as_sum, quadSubst_sum]
  rw [coeff_sum]; refine Finset.sum_eq_zero fun d _ ↦ ?_
  rw [quadSubst_monomial, coeff_monomial, ite_eq_right]
  intro h
  have h0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
  have h1 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h
  dsimp at h0 h1; omega

/-- Quadratic substitution `quadSubst` is injective over any commutative ring. -/
theorem quadSubst_injective {R : Type*} [CommRing R] :
    Function.Injective (quadSubst : MvPolynomial (Fin 2) R → MvPolynomial (Fin 2) R) := by
  intro p q hpq; ext s; rw [← coeff_quadSubst p s, hpq, coeff_quadSubst q s]

private lemma support_quadSubst {R : Type*} [CommRing R] (p : MvPolynomial (Fin 2) R) :
    (quadSubst p).support = p.support.image (2 • ·) := by
  classical
  ext s; rw [mem_support_iff, Finset.mem_image]; constructor
  · intro hs
    by_cases hev : s 0 % 2 = 0 ∧ s 1 % 2 = 0
    · refine ⟨Finsupp.single 0 (s 0 / 2) + Finsupp.single 1 (s 1 / 2), ?_, ?_⟩
      · have hs_eq : s = 2 • (Finsupp.single 0 (s 0 / 2) + Finsupp.single 1 (s 1 / 2)) := by
          ext i; fin_cases i <;> simp <;> omega
        rw [mem_support_iff, ← coeff_quadSubst p, ← hs_eq]; exact hs
      · ext i; fin_cases i <;> simp <;> omega
    · rw [not_and_or] at hev; exact absurd (coeff_quadSubst_of_odd p hev) hs
  · rintro ⟨d, hd, rfl⟩; rw [coeff_quadSubst]; exact mem_support_iff.mp hd

/-- Quadratic substitution doubles total degree: `(quadSubst p).totalDegree = 2 * p.totalDegree`. -/
theorem totalDegree_quadSubst_eq {R : Type*} [CommRing R] (p : MvPolynomial (Fin 2) R) :
    (quadSubst p).totalDegree = 2 * p.totalDegree := by
  classical
  rw [totalDegree, totalDegree, support_quadSubst, Finset.sup_image]
  have hsum : (fun s : Fin 2 →₀ ℕ ↦ s.sum fun _ e ↦ e) ∘ (fun d : Fin 2 →₀ ℕ ↦ 2 • d) =
      fun d : Fin 2 →₀ ℕ ↦ 2 * (d.sum fun _ e ↦ e) := by
    funext d; dsimp; rw [fin2_exp_sum, fin2_exp_sum]; dsimp; ring
  rw [hsum]
  induction p.support using Finset.induction with
  | empty => simp
  | insert d s hds ih =>
    simp only [Finset.sup_insert, ih]
    omega

/-- `quadSubst p` has total degree at most `2 * d` iff `p` has total degree at most `d`. -/
theorem quadSubst_mem_restrictTotalDegree_iff {R : Type*} [CommRing R] (d : ℕ)
    (p : MvPolynomial (Fin 2) R) :
    quadSubst p ∈ restrictTotalDegree (Fin 2) R (2 * d) ↔
      p ∈ restrictTotalDegree (Fin 2) R d := by
  simp only [mem_restrictTotalDegree_ps, totalDegree_quadSubst_eq]; omega

/-- Every polynomial of the form `quadSubst p` is `x`-even (`IsXSymmetricPoly 0`). -/
theorem isXSymmetricPoly_quadSubst (p : MvPolynomial (Fin 2) ℝ) :
    IsXSymmetricPoly 0 (quadSubst p) := fun z ↦ by simp [quadMap_apply]

/-- Every polynomial of the form `quadSubst p` is `y`-even (`IsYSymmetricPoly 0`). -/
theorem isYSymmetricPoly_quadSubst (p : MvPolynomial (Fin 2) ℝ) :
    IsYSymmetricPoly 0 (quadSubst p) := fun z ↦ by simp [quadMap_apply]

/-- Every polynomial of the form `quadSubst p` is centrally even (`IsCentrallySymmetricPoly 0`). -/
theorem isCentrallySymmetricPoly_quadSubst (p : MvPolynomial (Fin 2) ℝ) :
    IsCentrallySymmetricPoly 0 (quadSubst p) := fun z ↦ by simp [quadMap_apply]

private def halfExp (s : Fin 2 →₀ ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (s 0 / 2) + Finsupp.single 1 (s 1 / 2)

private def parityExp (i j : Fin 2) (t : Fin 2 →₀ ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (2 * t 0 + i.1) + Finsupp.single 1 (2 * t 1 + j.1)

private lemma halfExp_parityExp (i j : Fin 2) (t : Fin 2 →₀ ℕ) :
    halfExp (parityExp i j t) = t := by
  have hi : i.1 < 2 := i.2; have hj : j.1 < 2 := j.2
  ext k; fin_cases k <;> simp [halfExp, parityExp] <;> omega

private lemma parityExp_halfExp {i j : Fin 2} {s : Fin 2 →₀ ℕ}
    (hs0 : s 0 % 2 = i.1) (hs1 : s 1 % 2 = j.1) : parityExp i j (halfExp s) = s := by
  ext k; fin_cases k <;> simp [halfExp, parityExp] <;> omega

/-- Extract the `(i, j)` parity component of a bivariate polynomial `p` by mapping coefficients
at exponents `(2 * a + i.1, 2 * b + j.1)` to `monomial (single 0 a + single 1 b)`. -/
def extractParityPoly {R : Type*} [CommRing R] (i j : Fin 2) (p : MvPolynomial (Fin 2) R) :
    MvPolynomial (Fin 2) R :=
  ∑ s ∈ p.support,
    if s 0 % 2 = i.1 ∧ s 1 % 2 = j.1 then
      monomial (Finsupp.single 0 (s 0 / 2) + Finsupp.single 1 (s 1 / 2)) (p.coeff s)
    else 0

theorem extractParityPoly_def {R : Type*} [CommRing R] (i j : Fin 2)
    (p : MvPolynomial (Fin 2) R) :
    extractParityPoly i j p = ∑ s ∈ p.support,
      if s 0 % 2 = i.1 ∧ s 1 % 2 = j.1 then
        monomial (Finsupp.single 0 (s 0 / 2) + Finsupp.single 1 (s 1 / 2)) (p.coeff s)
      else 0 := rfl

/-- Coefficient characterization of `extractParityPoly`: the coefficient at `t` is the coefficient
of `p` at `(2 * t 0 + i.1, 2 * t 1 + j.1)`. -/
@[simp, grind =] theorem coeff_extractParityPoly {R : Type*} [CommRing R] (i j : Fin 2)
    (p : MvPolynomial (Fin 2) R) (t : Fin 2 →₀ ℕ) :
    (extractParityPoly i j p).coeff t =
      p.coeff (Finsupp.single 0 (2 * t 0 + i.1) + Finsupp.single 1 (2 * t 1 + j.1)) := by
  classical
  change (extractParityPoly i j p).coeff t = p.coeff (parityExp i j t)
  rw [extractParityPoly_def, coeff_sum]
  have heq : ∀ s : Fin 2 →₀ ℕ,
      (s 0 % 2 = i.1 ∧ s 1 % 2 = j.1 ∧ halfExp s = t) ↔ s = parityExp i j t := by
    intro s; refine ⟨fun ⟨h0, h1, ht⟩ ↦ by rw [← ht, parityExp_halfExp h0 h1], ?_⟩
    rintro rfl; have hi : i.1 < 2 := i.2; have hj : j.1 < 2 := j.2
    exact ⟨by simp [parityExp]; omega, by simp [parityExp]; omega, halfExp_parityExp i j t⟩
  have hterm (s : Fin 2 →₀ ℕ) :
      (if s 0 % 2 = i.1 ∧ s 1 % 2 = j.1 then monomial (halfExp s) (p.coeff s) else 0).coeff t =
        if s = parityExp i j t then p.coeff s else 0 := by
    split_ifs with h1 h2 h2
    · have hhalf : halfExp s = t := ((heq s).2 h2).2.2; simp [hhalf]
    · rw [coeff_monomial, ite_eq_right fun h3 ↦ h2 ((heq s).1 ⟨h1.1, h1.2, h3⟩)]
    · exact absurd ((heq s).2 h2) (fun ⟨h0, h1', _⟩ ↦ h1 ⟨h0, h1'⟩)
    · simp
  change (∑ s ∈ p.support,
    (if s 0 % 2 = i.1 ∧ s 1 % 2 = j.1 then monomial (halfExp s) (p.coeff s) else 0).coeff t) =
      p.coeff (parityExp i j t)
  simp_rw [hterm]
  by_cases hmem : parityExp i j t ∈ p.support
  · rw [Finset.sum_eq_single (parityExp i j t) (fun s _ hs ↦ ite_eq_right fun h ↦ absurd h hs)
      (fun h ↦ absurd hmem h)]; simp
  · rw [Finset.sum_eq_zero fun s hs ↦ ite_eq_right fun h ↦ by exact hmem (h ▸ hs),
      notMem_support_iff.mp hmem]

@[simp] theorem extractParityPoly_zero {R : Type*} [CommRing R] (i j : Fin 2) :
    extractParityPoly i j (0 : MvPolynomial (Fin 2) R) = 0 := by ext t; simp

/-- Action of `extractParityPoly` on a constant polynomial `C a`. -/
theorem extractParityPoly_C {R : Type*} [CommRing R] (i j : Fin 2) (a : R) :
    extractParityPoly i j (C a) = if i = 0 ∧ j = 0 then C a else 0 := by
  classical
  ext t; rw [coeff_extractParityPoly]
  fin_cases i <;> fin_cases j <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one,
    and_self, ↓reduceIte, Fin.reduceEq, and_false, false_and, coeff_C]
  · split_ifs with h1 h2 h2
    · simp
    · have ht0 : t 0 = 0 := by simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h1
      have ht1 : t 1 = 0 := by simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h1
      exact absurd (by ext k; fin_cases k <;> simp [ht0, ht1]) h2
    · subst h2; simp at h1
    · rfl
  · rw [ite_eq_right (fun h ↦ by simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h)]; rfl
  · rw [ite_eq_right (fun h ↦ by simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h)]; rfl
  · rw [ite_eq_right (fun h ↦ by simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h)]; rfl

/-- Additivity of `extractParityPoly`. -/
theorem extractParityPoly_add {R : Type*} [CommRing R] (i j : Fin 2)
    (p q : MvPolynomial (Fin 2) R) :
    extractParityPoly i j (p + q) = extractParityPoly i j p + extractParityPoly i j q := by
  ext t; simp only [coeff_extractParityPoly, coeff_add_ps]

/-- Negation preservation for `extractParityPoly`. -/
theorem extractParityPoly_neg {R : Type*} [CommRing R] (i j : Fin 2)
    (p : MvPolynomial (Fin 2) R) :
    extractParityPoly i j (-p) = -extractParityPoly i j p := by
  ext t; simp only [coeff_extractParityPoly, coeff_neg_ps]

/-- Subtraction preservation for `extractParityPoly`. -/
theorem extractParityPoly_sub {R : Type*} [CommRing R] (i j : Fin 2)
    (p q : MvPolynomial (Fin 2) R) :
    extractParityPoly i j (p - q) = extractParityPoly i j p - extractParityPoly i j q := by
  ext t; simp only [coeff_extractParityPoly, coeff_sub_ps]

/-- Scalar multiplication preservation for `extractParityPoly`. -/
theorem extractParityPoly_smul {R : Type*} [CommRing R] (i j : Fin 2) (a : R)
    (p : MvPolynomial (Fin 2) R) :
    extractParityPoly i j (a • p) = a • extractParityPoly i j p := by
  ext t; simp only [coeff_extractParityPoly, coeff_smul, smul_eq_mul]

/-- Finite-sum preservation for `extractParityPoly`. -/
theorem extractParityPoly_sum {R : Type*} [CommRing R] {ι : Type*} (i j : Fin 2) (s : Finset ι)
    (f : ι → MvPolynomial (Fin 2) R) :
    extractParityPoly i j (∑ k ∈ s, f k) = ∑ k ∈ s, extractParityPoly i j (f k) := by
  ext t; simp only [coeff_extractParityPoly, coeff_sum]

private lemma coeff_X_pow_mul_quadSubst {R : Type*} [CommRing R] (i j : Fin 2)
    (q : MvPolynomial (Fin 2) R) (s : Fin 2 →₀ ℕ) :
    (X 0 ^ i.1 * X 1 ^ j.1 * quadSubst q).coeff s =
      if s 0 % 2 = i.1 ∧ s 1 % 2 = j.1 then q.coeff (halfExp s) else 0 := by
  have hmon : (X 0 ^ i.1 * X 1 ^ j.1 : MvPolynomial (Fin 2) R) =
      monomial (Finsupp.single 0 i.1 + Finsupp.single 1 j.1) 1 := by
    rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
  rw [hmon]
  by_cases hpar : s 0 % 2 = i.1 ∧ s 1 % 2 = j.1
  · have hs_eq : Finsupp.single 0 i.1 + Finsupp.single 1 j.1 + 2 • halfExp s = s := by
      ext k; fin_cases k <;> simp [halfExp] <;> omega
    have hmul := coeff_monomial_mul (2 • halfExp s)
      (Finsupp.single 0 i.1 + Finsupp.single 1 j.1) (1 : R) (quadSubst q)
    rw [hs_eq, one_mul, coeff_quadSubst] at hmul; simpa [hpar] using hmul
  · rw [ite_eq_right fun h ↦ absurd h hpar]
    let d₀ : Fin 2 →₀ ℕ := Finsupp.single 0 i.1 + Finsupp.single 1 j.1
    change (monomial d₀ (1 : R) * quadSubst q).coeff s = 0
    rw [coeff_monomial_mul']
    split_ifs with hle
    · rw [one_mul]; refine coeff_quadSubst_of_odd q ?_
      have h0 : (s - d₀) 0 = s 0 - i.1 := by simp [d₀]
      have h1 : (s - d₀) 1 = s 1 - j.1 := by simp [d₀]
      have hs0 : i.1 ≤ s 0 := by simpa [d₀] using hle 0
      have hs1 : j.1 ≤ s 1 := by simpa [d₀] using hle 1
      have hi : i.1 < 2 := i.2; have hj : j.1 < 2 := j.2
      rw [h0, h1]; omega
    · rfl

/-- Applying `extractParityPoly i₀ j₀` to a single parity sector `X₀^i * X₁^j * quadSubst q`
recovers `q` when `(i₀, j₀) = (i, j)` and `0` otherwise. -/
@[simp] theorem extractParityPoly_X_pow_mul_quadSubst {R : Type*} [CommRing R] (i₀ j₀ i j : Fin 2)
    (q : MvPolynomial (Fin 2) R) :
    extractParityPoly i₀ j₀ (X 0 ^ i.1 * X 1 ^ j.1 * quadSubst q) =
      if i₀ = i ∧ j₀ = j then q else 0 := by
  ext t; rw [coeff_extractParityPoly]
  change (X 0 ^ i.1 * X 1 ^ j.1 * quadSubst q).coeff (parityExp i₀ j₀ t) = _
  rw [coeff_X_pow_mul_quadSubst]
  have hi₀ : i₀.1 < 2 := i₀.2; have hj₀ : j₀.1 < 2 := j₀.2
  have h0 : (parityExp i₀ j₀ t) 0 % 2 = i₀.1 := by simp [parityExp]; omega
  have h1 : (parityExp i₀ j₀ t) 1 % 2 = j₀.1 := by simp [parityExp]; omega
  rw [h0, h1, halfExp_parityExp]
  fin_cases i₀ <;> fin_cases j₀ <;> fin_cases i <;> fin_cases j <;> simp

/-- Extracting `(0, 0)` from `quadSubst q` recovers `q`; all other parities vanish. -/
@[simp] theorem extractParityPoly_quadSubst {R : Type*} [CommRing R] (i j : Fin 2)
    (q : MvPolynomial (Fin 2) R) :
    extractParityPoly i j (quadSubst q) = if i = 0 ∧ j = 0 then q else 0 := by
  simpa using extractParityPoly_X_pow_mul_quadSubst i j 0 0 q

/-- Four-component parity decomposition of any bivariate polynomial `p`:
`p = ∑ i, ∑ j, X₀^i * X₁^j * quadSubst (extractParityPoly i j p)`. -/
theorem eq_sum_extractParityPoly {R : Type*} [CommRing R] (p : MvPolynomial (Fin 2) R) :
    p = ∑ i : Fin 2, ∑ j : Fin 2, X 0 ^ i.1 * X 1 ^ j.1 * quadSubst (extractParityPoly i j p) := by
  ext s; rw [coeff_sum]; simp_rw [coeff_sum, coeff_X_pow_mul_quadSubst, coeff_extractParityPoly]
  let i₀ : Fin 2 := ⟨s 0 % 2, Nat.mod_lt _ (by norm_num)⟩
  let j₀ : Fin 2 := ⟨s 1 % 2, Nat.mod_lt _ (by norm_num)⟩
  rw [Finset.sum_eq_single i₀, Finset.sum_eq_single j₀]
  · simp only [i₀, j₀, ↓reduceIte, and_self]; congr 1
    exact (parityExp_halfExp (i := i₀) (j := j₀) rfl rfl).symm
  · intro j _ hj; rw [ite_eq_right fun h ↦ absurd (Fin.ext h.2.symm) hj]
  · simp
  · intro i _ hi; refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [ite_eq_right fun h ↦ absurd (Fin.ext h.1.symm) hi]
  · simp

/-- Uniqueness of the four-component parity decomposition: if
`p = ∑ i, ∑ j, X₀^i * X₁^j * quadSubst (q i j)`, then `q i j = extractParityPoly i j p`. -/
theorem extractParityPoly_unique {R : Type*} [CommRing R] {p : MvPolynomial (Fin 2) R}
    {q : Fin 2 → Fin 2 → MvPolynomial (Fin 2) R}
    (hp : p = ∑ i : Fin 2, ∑ j : Fin 2, X 0 ^ i.1 * X 1 ^ j.1 * quadSubst (q i j))
    (i₀ j₀ : Fin 2) : q i₀ j₀ = extractParityPoly i₀ j₀ p := by
  rw [hp, extractParityPoly_sum]
  simp_rw [extractParityPoly_sum, extractParityPoly_X_pow_mul_quadSubst]
  rw [Finset.sum_eq_single i₀, Finset.sum_eq_single j₀]
  · simp
  · intro j _ hj; simp [hj.symm]
  · simp
  · intro i _ hi; refine Finset.sum_eq_zero fun j _ ↦ ?_; simp [hi.symm]
  · simp

/-- If `p` is `x`-symmetric of order `h`, then `extractParityPoly i j p = 0` whenever
`i.1 ≠ h % 2`. -/
theorem extractParityPoly_eq_zero_of_isXSymmetric {h : ℕ} {p : MvPolynomial (Fin 2) ℝ}
    (hx : IsXSymmetricPoly h p) {i : Fin 2} (j : Fin 2) (hi : i.1 ≠ h % 2) :
    extractParityPoly i j p = 0 := by
  ext t; rw [coeff_extractParityPoly, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  refine hx.coeff_eq_zero ?_
  have hi2 : i.1 < 2 := i.2
  let s : Fin 2 →₀ ℕ := Finsupp.single 0 (2 * t 0 + i.1) + Finsupp.single 1 (2 * t 1 + j.1)
  have hs0 : s 0 = 2 * t 0 + i.1 := by simp [s]
  change s 0 % 2 ≠ h % 2; rw [hs0]; omega

/-- If `p` is `y`-symmetric of order `k`, then `extractParityPoly i j p = 0` whenever
`j.1 ≠ k % 2`. -/
theorem extractParityPoly_eq_zero_of_isYSymmetric {k : ℕ} {p : MvPolynomial (Fin 2) ℝ}
    (hy : IsYSymmetricPoly k p) (i : Fin 2) {j : Fin 2} (hj : j.1 ≠ k % 2) :
    extractParityPoly i j p = 0 := by
  ext t; rw [coeff_extractParityPoly, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  refine hy.coeff_eq_zero ?_
  have hj2 : j.1 < 2 := j.2
  let s : Fin 2 →₀ ℕ := Finsupp.single 0 (2 * t 0 + i.1) + Finsupp.single 1 (2 * t 1 + j.1)
  have hs1 : s 1 = 2 * t 1 + j.1 := by simp [s]
  change s 1 % 2 ≠ k % 2; rw [hs1]; omega

/-- If `p` is `x`-symmetric of order `h` and `y`-symmetric of order `k`, then
`extractParityPoly i j p = 0` whenever `i.1 ≠ h % 2 ∨ j.1 ≠ k % 2`. -/
theorem extractParityPoly_eq_zero_of_isXYSymmetric {h k : ℕ} {p : MvPolynomial (Fin 2) ℝ}
    (hx : IsXSymmetricPoly h p) (hy : IsYSymmetricPoly k p) {i j : Fin 2}
    (hij : i.1 ≠ h % 2 ∨ j.1 ≠ k % 2) : extractParityPoly i j p = 0 := by
  rcases hij with hi | hj
  · exact extractParityPoly_eq_zero_of_isXSymmetric hx j hi
  · exact extractParityPoly_eq_zero_of_isYSymmetric hy i hj

/-- Single-term representation of an `x`- and `y`-symmetric polynomial via `extractParityPoly`. -/
theorem eq_X_pow_mul_quadSubst_extractParityPoly_of_isXYSymmetric {h k : ℕ}
    {p : MvPolynomial (Fin 2) ℝ} (hx : IsXSymmetricPoly h p) (hy : IsYSymmetricPoly k p) :
    p = X 0 ^ (h % 2) * X 1 ^ (k % 2) *
      quadSubst (extractParityPoly ⟨h % 2, Nat.mod_lt h (by norm_num)⟩
        ⟨k % 2, Nat.mod_lt k (by norm_num)⟩ p) := by
  let i₀ : Fin 2 := ⟨h % 2, Nat.mod_lt h (by norm_num)⟩
  let j₀ : Fin 2 := ⟨k % 2, Nat.mod_lt k (by norm_num)⟩
  have hsum : ∑ i : Fin 2, ∑ j : Fin 2,
      X 0 ^ i.1 * X 1 ^ j.1 * quadSubst (extractParityPoly i j p) =
      X 0 ^ i₀.1 * X 1 ^ j₀.1 * quadSubst (extractParityPoly i₀ j₀ p) := by
    rw [Finset.sum_eq_single i₀]
    · rw [Finset.sum_eq_single j₀]
      · intro j _ hj; have hj' : j.1 ≠ k % 2 := fun heq ↦ hj (Fin.ext heq)
        rw [extractParityPoly_eq_zero_of_isXYSymmetric hx hy (Or.inr hj'), quadSubst_zero, mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ j₀) hnot
    · intro i _ hi; refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hi' : i.1 ≠ h % 2 := fun heq ↦ hi (Fin.ext heq)
      rw [extractParityPoly_eq_zero_of_isXYSymmetric hx hy (Or.inl hi'), quadSubst_zero, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
  exact (eq_sum_extractParityPoly p).trans hsum

/-- Total degree bound on `extractParityPoly`:
`(extractParityPoly i j p).totalDegree ≤ (p.totalDegree - (i.1 + j.1)) / 2`. -/
theorem totalDegree_extractParityPoly_le {R : Type*} [CommRing R] (i j : Fin 2)
    (p : MvPolynomial (Fin 2) R) :
    (extractParityPoly i j p).totalDegree ≤ (p.totalDegree - (i.1 + j.1)) / 2 := by
  rw [totalDegree, Finset.sup_le_iff]; intro t ht
  rw [mem_support_iff, coeff_extractParityPoly] at ht
  have hdeg : (parityExp i j t).sum (fun _ e ↦ e) ≤ p.totalDegree :=
    le_totalDegree (mem_support_iff.mpr ht)
  rw [fin2_exp_sum] at hdeg; rw [fin2_exp_sum]
  have hp0 : (parityExp i j t) 0 = 2 * t 0 + i.1 := by simp [parityExp]
  have hp1 : (parityExp i j t) 1 = 2 * t 1 + j.1 := by simp [parityExp]
  rw [hp0, hp1] at hdeg; omega

/-- If `p.totalDegree < i.1 + j.1`, then `extractParityPoly i j p = 0`. -/
theorem extractParityPoly_eq_zero_of_totalDegree_lt {R : Type*} [CommRing R] {i j : Fin 2}
    {p : MvPolynomial (Fin 2) R} (hp : p.totalDegree < i.1 + j.1) :
    extractParityPoly i j p = 0 := by
  ext t; rw [coeff_extractParityPoly, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  refine coeff_eq_zero_of_totalDegree_lt ?_
  have hsum : ∑ k ∈ (parityExp i j t).support, parityExp i j t k =
      2 * (t 0 + t 1) + i.1 + j.1 := by
    change ((parityExp i j t).sum fun _ e ↦ e) = _; rw [fin2_exp_sum]; simp [parityExp]; ring
  change p.totalDegree < ∑ k ∈ (parityExp i j t).support, parityExp i j t k; omega

/-- Preservation of `restrictTotalDegree` under parity extraction: if
`p ∈ restrictTotalDegree (Fin 2) R (2 * d + i.1 + j.1 + 1)`, then
`extractParityPoly i j p ∈ restrictTotalDegree (Fin 2) R d`. -/
theorem extractParityPoly_mem_restrictTotalDegree {R : Type*} [CommRing R] (i j : Fin 2)
    (d : ℕ) {p : MvPolynomial (Fin 2) R}
    (hp : p ∈ restrictTotalDegree (Fin 2) R (2 * d + i.1 + j.1 + 1)) :
    extractParityPoly i j p ∈ restrictTotalDegree (Fin 2) R d := by
  rw [mem_restrictTotalDegree_ps] at hp ⊢
  exact (totalDegree_extractParityPoly_le i j p).trans (by omega)

/-- Sharp `restrictTotalDegree` bound under parity extraction: if
`p ∈ restrictTotalDegree (Fin 2) R (2 * d + i.1 + j.1)`, then
`extractParityPoly i j p ∈ restrictTotalDegree (Fin 2) R d`. -/
theorem extractParityPoly_mem_restrictTotalDegree_of_le {R : Type*} [CommRing R] (i j : Fin 2)
    (d : ℕ) {p : MvPolynomial (Fin 2) R}
    (hp : p ∈ restrictTotalDegree (Fin 2) R (2 * d + i.1 + j.1)) :
    extractParityPoly i j p ∈ restrictTotalDegree (Fin 2) R d := by
  rw [mem_restrictTotalDegree_ps] at hp ⊢
  exact (totalDegree_extractParityPoly_le i j p).trans (by omega)

private lemma bivariateXVec_sector_eq {R : Type*} [CommRing R] (i j : Fin 2) (n : ℕ)
    (h : Fin (n + 1)) :
    bivariateXVec R (2 * n + i.1 + j.1) ⟨2 * h.1 + j.1, by omega⟩ =
      X 0 ^ i.1 * X 1 ^ j.1 * quadSubst (bivariateXVec R n h) := by
  have hh : h.1 ≤ n := Nat.lt_succ_iff.mp h.2
  rw [bivariateXVec_apply, bivariateXVec_apply, quadSubst_mul, quadSubst_pow, quadSubst_pow,
    quadSubst_X_zero, quadSubst_X_one, ← pow_mul, ← pow_mul]
  change X 0 ^ (2 * n + i.1 + j.1 - (2 * h.1 + j.1)) * X 1 ^ (2 * h.1 + j.1) = _
  rw [show 2 * n + i.1 + j.1 - (2 * h.1 + j.1) = i.1 + 2 * (n - h.1) by omega,
    show 2 * h.1 + j.1 = j.1 + 2 * h.1 by omega, pow_add, pow_add]
  ring

/-- Unified monic leading-term preservation under `extractParityPoly`: in sector `(i, j)`,
`extractParityPoly i j` maps `bivariateXVec R (2 * n + i.1 + j.1) ⟨2 * h.1 + j.1, _⟩` to
`bivariateXVec R n h`. -/
theorem extractParityPoly_bivariateXVec {R : Type*} [CommRing R] (i j : Fin 2) (n : ℕ)
    (h : Fin (n + 1)) :
    extractParityPoly i j (bivariateXVec R (2 * n + i.1 + j.1) ⟨2 * h.1 + j.1, by omega⟩) =
      bivariateXVec R n h := by
  rw [bivariateXVec_sector_eq, extractParityPoly_X_pow_mul_quadSubst]; simp

/-- Sector `(0, 0)` leading monomial extraction:
`extractParityPoly 0 0 (bivariateXVec R (2 * n) ⟨2 * h.1, _⟩) = bivariateXVec R n h`. -/
theorem extractParityPoly_bivariateXVec_even_even {R : Type*} [CommRing R] (n : ℕ)
    (h : Fin (n + 1)) :
    extractParityPoly 0 0 (bivariateXVec R (2 * n) ⟨2 * h.1, by omega⟩) =
      bivariateXVec R n h := by
  simpa using extractParityPoly_bivariateXVec 0 0 n h

/-- Sector `(1, 1)` leading monomial extraction:
`extractParityPoly 1 1 (bivariateXVec R (2 * n + 2) ⟨2 * h.1 + 1, _⟩) = bivariateXVec R n h`. -/
theorem extractParityPoly_bivariateXVec_odd_odd {R : Type*} [CommRing R] (n : ℕ)
    (h : Fin (n + 1)) :
    extractParityPoly 1 1 (bivariateXVec R (2 * n + 2) ⟨2 * h.1 + 1, by omega⟩) =
      bivariateXVec R n h := by
  simpa [add_assoc] using extractParityPoly_bivariateXVec 1 1 n h

/-- Sector `(1, 0)` leading monomial extraction:
`extractParityPoly 1 0 (bivariateXVec R (2 * n + 1) ⟨2 * h.1, _⟩) = bivariateXVec R n h`. -/
theorem extractParityPoly_bivariateXVec_odd_even {R : Type*} [CommRing R] (n : ℕ)
    (h : Fin (n + 1)) :
    extractParityPoly 1 0 (bivariateXVec R (2 * n + 1) ⟨2 * h.1, by omega⟩) =
      bivariateXVec R n h := by
  simpa using extractParityPoly_bivariateXVec 1 0 n h

/-- Sector `(0, 1)` leading monomial extraction:
`extractParityPoly 0 1 (bivariateXVec R (2 * n + 1) ⟨2 * h.1 + 1, _⟩) = bivariateXVec R n h`. -/
theorem extractParityPoly_bivariateXVec_even_odd {R : Type*} [CommRing R] (n : ℕ)
    (h : Fin (n + 1)) :
    extractParityPoly 0 1 (bivariateXVec R (2 * n + 1) ⟨2 * h.1 + 1, by omega⟩) =
      bivariateXVec R n h := by
  simpa using extractParityPoly_bivariateXVec 0 1 n h

/-- Monic remainder preservation in sector `(0, 0)`: if
`p - bivariateXVec R (2 * (m + 1)) ⟨2 * h.1, _⟩ ∈ restrictTotalDegree (Fin 2) R (2 * m + 1)`,
then `extractParityPoly 0 0 p - bivariateXVec R (m + 1) h ∈ restrictTotalDegree (Fin 2) R m`. -/
theorem sub_bivariateXVec_mem_restrictTotalDegree_of_even_even {R : Type*} [CommRing R] (m : ℕ)
    (h : Fin (m + 2)) {p : MvPolynomial (Fin 2) R}
    (hp : p - bivariateXVec R (2 * (m + 1)) ⟨2 * h.1, by omega⟩ ∈
      restrictTotalDegree (Fin 2) R (2 * m + 1)) :
    extractParityPoly 0 0 p - bivariateXVec R (m + 1) h ∈ restrictTotalDegree (Fin 2) R m := by
  rw [← extractParityPoly_bivariateXVec_even_even (m + 1) h, ← extractParityPoly_sub]
  exact extractParityPoly_mem_restrictTotalDegree 0 0 m (by simpa using hp)

/-- Monic remainder preservation in sector `(1, 1)`: if
`p - bivariateXVec R (2 * (m + 1) + 2) ⟨2 * h.1 + 1, _⟩` lies in
`restrictTotalDegree (Fin 2) R (2 * m + 3)`, then
`extractParityPoly 1 1 p - bivariateXVec R (m + 1) h ∈ restrictTotalDegree (Fin 2) R m`. -/
theorem sub_bivariateXVec_mem_restrictTotalDegree_of_odd_odd {R : Type*} [CommRing R] (m : ℕ)
    (h : Fin (m + 2)) {p : MvPolynomial (Fin 2) R}
    (hp : p - bivariateXVec R (2 * (m + 1) + 2) ⟨2 * h.1 + 1, by omega⟩ ∈
      restrictTotalDegree (Fin 2) R (2 * m + 3)) :
    extractParityPoly 1 1 p - bivariateXVec R (m + 1) h ∈ restrictTotalDegree (Fin 2) R m := by
  rw [← extractParityPoly_bivariateXVec_odd_odd (m + 1) h, ← extractParityPoly_sub]
  refine extractParityPoly_mem_restrictTotalDegree 1 1 m ?_
  simpa only [Fin.val_one, show 2 * m + 1 + 1 + 1 = 2 * m + 3 by omega] using hp

/-- Monic remainder preservation in sector `(1, 0)`: if
`p - bivariateXVec R (2 * (m + 1) + 1) ⟨2 * h.1, _⟩ ∈ restrictTotalDegree (Fin 2) R (2 * m + 2)`,
then `extractParityPoly 1 0 p - bivariateXVec R (m + 1) h ∈ restrictTotalDegree (Fin 2) R m`. -/
theorem sub_bivariateXVec_mem_restrictTotalDegree_of_odd_even {R : Type*} [CommRing R] (m : ℕ)
    (h : Fin (m + 2)) {p : MvPolynomial (Fin 2) R}
    (hp : p - bivariateXVec R (2 * (m + 1) + 1) ⟨2 * h.1, by omega⟩ ∈
      restrictTotalDegree (Fin 2) R (2 * m + 2)) :
    extractParityPoly 1 0 p - bivariateXVec R (m + 1) h ∈ restrictTotalDegree (Fin 2) R m := by
  rw [← extractParityPoly_bivariateXVec_odd_even (m + 1) h, ← extractParityPoly_sub]
  exact extractParityPoly_mem_restrictTotalDegree 1 0 m (by simpa using hp)

/-- Monic remainder preservation in sector `(0, 1)`: if
`p - bivariateXVec R (2 * (m + 1) + 1) ⟨2 * h.1 + 1, _⟩` lies in
`restrictTotalDegree (Fin 2) R (2 * m + 2)`, then
`extractParityPoly 0 1 p - bivariateXVec R (m + 1) h ∈ restrictTotalDegree (Fin 2) R m`. -/
theorem sub_bivariateXVec_mem_restrictTotalDegree_of_even_odd {R : Type*} [CommRing R] (m : ℕ)
    (h : Fin (m + 2)) {p : MvPolynomial (Fin 2) R}
    (hp : p - bivariateXVec R (2 * (m + 1) + 1) ⟨2 * h.1 + 1, by omega⟩ ∈
      restrictTotalDegree (Fin 2) R (2 * m + 2)) :
    extractParityPoly 0 1 p - bivariateXVec R (m + 1) h ∈ restrictTotalDegree (Fin 2) R m := by
  rw [← extractParityPoly_bivariateXVec_even_odd (m + 1) h, ← extractParityPoly_sub]
  exact extractParityPoly_mem_restrictTotalDegree 0 1 m (by simpa using hp)

/-- Degree-`0` base normalization in sector `(0, 0)`: `extractParityPoly 0 0 1 = 1`. -/
@[simp] theorem extractParityPoly_zero_zero_one {R : Type*} [CommRing R] :
    extractParityPoly 0 0 (1 : MvPolynomial (Fin 2) R) = 1 := by
  simpa using extractParityPoly_C (0 : Fin 2) (0 : Fin 2) (1 : R)

/-- Degree-`0` base normalization in sector `(1, 1)`: if
`p - bivariateXVec R 2 ⟨1, _⟩ ∈ restrictTotalDegree (Fin 2) R 1`, then
`extractParityPoly 1 1 p = 1`. -/
theorem extractParityPoly_odd_odd_eq_one_of_sub_mem {R : Type*} [CommRing R]
    {p : MvPolynomial (Fin 2) R}
    (hp : p - bivariateXVec R 2 ⟨1, by omega⟩ ∈ restrictTotalDegree (Fin 2) R 1) :
    extractParityPoly 1 1 p = 1 := by
  have hzero : extractParityPoly 1 1 (p - bivariateXVec R 2 ⟨1, by omega⟩) = 0 :=
    extractParityPoly_eq_zero_of_totalDegree_lt
      ((mem_restrictTotalDegree_ps.1 hp).trans_lt (by decide))
  rw [extractParityPoly_sub, sub_eq_zero] at hzero
  simpa [bivariateXVec_zero] using hzero.trans (extractParityPoly_bivariateXVec_odd_odd 0 0)

/-- Degree-`0` base normalization in sector `(1, 0)`: if
`p - bivariateXVec R 1 ⟨0, _⟩ ∈ restrictTotalDegree (Fin 2) R 0`, then
`extractParityPoly 1 0 p = 1`. -/
theorem extractParityPoly_odd_even_eq_one_of_sub_mem {R : Type*} [CommRing R]
    {p : MvPolynomial (Fin 2) R}
    (hp : p - bivariateXVec R 1 ⟨0, by omega⟩ ∈ restrictTotalDegree (Fin 2) R 0) :
    extractParityPoly 1 0 p = 1 := by
  have hzero : extractParityPoly 1 0 (p - bivariateXVec R 1 ⟨0, by omega⟩) = 0 :=
    extractParityPoly_eq_zero_of_totalDegree_lt
      ((mem_restrictTotalDegree_ps.1 hp).trans_lt (by decide))
  rw [extractParityPoly_sub, sub_eq_zero] at hzero
  simpa [bivariateXVec_zero] using hzero.trans (extractParityPoly_bivariateXVec_odd_even 0 0)

/-- Degree-`0` base normalization in sector `(0, 1)`: if
`p - bivariateXVec R 1 ⟨1, _⟩ ∈ restrictTotalDegree (Fin 2) R 0`, then
`extractParityPoly 0 1 p = 1`. -/
theorem extractParityPoly_even_odd_eq_one_of_sub_mem {R : Type*} [CommRing R]
    {p : MvPolynomial (Fin 2) R}
    (hp : p - bivariateXVec R 1 ⟨1, by omega⟩ ∈ restrictTotalDegree (Fin 2) R 0) :
    extractParityPoly 0 1 p = 1 := by
  have hzero : extractParityPoly 0 1 (p - bivariateXVec R 1 ⟨1, by omega⟩) = 0 :=
    extractParityPoly_eq_zero_of_totalDegree_lt
      ((mem_restrictTotalDegree_ps.1 hp).trans_lt (by decide))
  rw [extractParityPoly_sub, sub_eq_zero] at hzero
  simpa [bivariateXVec_zero] using hzero.trans (extractParityPoly_bivariateXVec_even_odd 0 0)

/-- Lifting a canonical monomial `bivariateXVec R n h` under `X₀^i * X₁^j * quadSubst (·)`
produces `bivariateXVec R (2 * n + i.1 + j.1) ⟨2 * h.1 + j.1, _⟩`. -/
theorem X_pow_mul_quadSubst_bivariateXVec {R : Type*} [CommRing R] (i j : Fin 2) (n : ℕ)
    (h : Fin (n + 1)) :
    X 0 ^ i.1 * X 1 ^ j.1 * quadSubst (bivariateXVec R n h) =
      bivariateXVec R (2 * n + i.1 + j.1) ⟨2 * h.1 + j.1, by omega⟩ :=
  (bivariateXVec_sector_eq i j n h).symm

/-- Converse monic remainder preservation under `X₀^i * X₁^j * quadSubst (·)`: if
`q - bivariateXVec R (m + 1) h ∈ restrictTotalDegree (Fin 2) R m`, then
`X₀^i * X₁^j * quadSubst q - bivariateXVec R (2 * (m + 1) + i.1 + j.1) ⟨2 * h.1 + j.1, _⟩`
lies in `restrictTotalDegree (Fin 2) R (2 * m + i.1 + j.1 + 1)`. -/
theorem X_pow_mul_quadSubst_sub_bivariateXVec_mem_restrictTotalDegree {R : Type*} [CommRing R]
    (i j : Fin 2) (m : ℕ) (h : Fin (m + 2)) {q : MvPolynomial (Fin 2) R}
    (hq : q - bivariateXVec R (m + 1) h ∈ restrictTotalDegree (Fin 2) R m) :
    X 0 ^ i.1 * X 1 ^ j.1 * quadSubst q -
        bivariateXVec R (2 * (m + 1) + i.1 + j.1) ⟨2 * h.1 + j.1, by omega⟩ ∈
      restrictTotalDegree (Fin 2) R (2 * m + i.1 + j.1 + 1) := by
  rw [← X_pow_mul_quadSubst_bivariateXVec i j (m + 1) h, ← mul_sub, ← quadSubst_sub,
    mem_restrictTotalDegree_ps]
  have hmul : (X 0 ^ i.1 * X 1 ^ j.1 *
      quadSubst (q - bivariateXVec R (m + 1) h)).totalDegree ≤
      (X 0 ^ i.1 * X 1 ^ j.1 : MvPolynomial (Fin 2) R).totalDegree +
        (quadSubst (q - bivariateXVec R (m + 1) h)).totalDegree :=
    totalDegree_mul _ _
  have hpow (k : Fin 2) (e : ℕ) : (X k ^ e : MvPolynomial (Fin 2) R).totalDegree ≤ e := by
    refine (totalDegree_pow _ _).trans ?_
    calc e * (X k : MvPolynomial (Fin 2) R).totalDegree
        ≤ e * 1 := Nat.mul_le_mul_left e (by
          rw [totalDegree, Finset.sup_le_iff]
          intro d hd
          have hsub : d ∈ ({Finsupp.single k 1} : Finset (Fin 2 →₀ ℕ)) := by
            have := support_monomial_subset (σ := Fin 2) (R := R) (s := Finsupp.single k 1) (a := 1)
            exact this hd
          rw [Finset.mem_singleton] at hsub
          subst hsub
          simp)
      _ = e := mul_one e
  have hlead : (X 0 ^ i.1 * X 1 ^ j.1 : MvPolynomial (Fin 2) R).totalDegree ≤ i.1 + j.1 :=
    (totalDegree_mul _ _).trans (add_le_add (hpow 0 i.1) (hpow 1 j.1))
  have hsub := mem_restrictTotalDegree_ps.1 hq
  rw [totalDegree_quadSubst_eq] at hmul; omega

end QuadSubstAndParityExtraction

/-! ### 4. Parity-Pair Cancellation and Matrix Helpers -/

section ParityCancellation

/-- Parity-pair cancellation in `x`: if `p₀, p₁, q₀, q₁` share uniform `x`-parity `h` and
`p₀ + X 0 * p₁ = q₀ + X 0 * q₁`, then `p₀ = q₀` and `p₁ = q₁`. -/
theorem parity_pair_eq_of_add_X_mul_eq_of_parity {h : ℕ}
    {p₀ p₁ q₀ q₁ : MvPolynomial (Fin 2) ℝ}
    (hp₀ : IsXSymmetricPoly h p₀) (hp₁ : IsXSymmetricPoly h p₁)
    (hq₀ : IsXSymmetricPoly h q₀) (hq₁ : IsXSymmetricPoly h q₁)
    (heq : p₀ + X 0 * p₁ = q₀ + X 0 * q₁) : p₀ = q₀ ∧ p₁ = q₁ := by
  have hr₀ : IsXSymmetricPoly h (p₀ - q₀) := hp₀.sub hq₀
  have hr₁ : IsXSymmetricPoly h (p₁ - q₁) := hp₁.sub hq₁
  have hsum : (p₀ - q₀) + X 0 * (p₁ - q₁) = 0 := by
    calc (p₀ - q₀) + X 0 * (p₁ - q₁) = (p₀ + X 0 * p₁) - (q₀ + X 0 * q₁) := by ring
      _ = 0 := sub_eq_zero.mpr heq
  have hdiff : (p₀ - q₀) - X 0 * (p₁ - q₁) = 0 := by
    have href := congrArg reflectXPoly hsum
    rw [map_zero, map_add, map_mul, reflectXPoly_X_zero,
      isXSymmetricPoly_iff_reflectXPoly.mp hr₀,
      isXSymmetricPoly_iff_reflectXPoly.mp hr₁] at href
    have hscaled : ((-1 : ℝ) ^ h) • ((p₀ - q₀) - X 0 * (p₁ - q₁)) = 0 := by
      calc ((-1 : ℝ) ^ h) • ((p₀ - q₀) - X 0 * (p₁ - q₁))
          = ((-1 : ℝ) ^ h) • (p₀ - q₀) + (-X 0) * (((-1 : ℝ) ^ h) • (p₁ - q₁)) := by
            simp only [smul_eq_C_mul]
            ring
        _ = 0 := href
    exact smul_eq_zero.mp hscaled |>.resolve_left (pow_ne_zero h (by norm_num))
  have hpq₀ : p₀ = q₀ := by
    have h2 : (2 : ℝ) • (p₀ - q₀) = 0 := by
      rw [two_smul]
      calc (p₀ - q₀) + (p₀ - q₀) =
          ((p₀ - q₀) + X 0 * (p₁ - q₁)) + ((p₀ - q₀) - X 0 * (p₁ - q₁)) := by ring
        _ = 0 := by rw [hsum, hdiff, add_zero]
    exact sub_eq_zero.mp (smul_eq_zero.mp h2 |>.resolve_left (by norm_num))
  have hpq₁ : p₁ = q₁ := by
    rw [hpq₀, sub_self, zero_add] at hsum
    exact sub_eq_zero.mp (X_mul_cancel_left_iff.mp (hsum.trans (mul_zero (X 0)).symm))
  exact ⟨hpq₀, hpq₁⟩

/-- Parity-pair cancellation in `x`: if `p₀, p₁, q₀, q₁` share uniform `x`-parity `σ : Bool`
(`IsXSymmetricPoly σ.toNat`) and `p₀ + X 0 * p₁ = q₀ + X 0 * q₁`, then `p₀ = q₀ ∧ p₁ = q₁`. -/
theorem parity_pair_eq_of_add_X_mul_eq (σ : Bool) {p₀ p₁ q₀ q₁ : MvPolynomial (Fin 2) ℝ}
    (hp₀ : IsXSymmetricPoly σ.toNat p₀) (hp₁ : IsXSymmetricPoly σ.toNat p₁)
    (hq₀ : IsXSymmetricPoly σ.toNat q₀) (hq₁ : IsXSymmetricPoly σ.toNat q₁)
    (heq : p₀ + X 0 * p₁ = q₀ + X 0 * q₁) : p₀ = q₀ ∧ p₁ = q₁ :=
  parity_pair_eq_of_add_X_mul_eq_of_parity hp₀ hp₁ hq₀ hq₁ heq

/-- Parity-pair cancellation in `y`: if `p₀, p₁, q₀, q₁` share uniform `y`-parity `k` and
`p₀ + X 1 * p₁ = q₀ + X 1 * q₁`, then `p₀ = q₀` and `p₁ = q₁`. -/
theorem parity_pair_eq_of_add_Y_mul_eq_of_parity {k : ℕ}
    {p₀ p₁ q₀ q₁ : MvPolynomial (Fin 2) ℝ}
    (hp₀ : IsYSymmetricPoly k p₀) (hp₁ : IsYSymmetricPoly k p₁)
    (hq₀ : IsYSymmetricPoly k q₀) (hq₁ : IsYSymmetricPoly k q₁)
    (heq : p₀ + X 1 * p₁ = q₀ + X 1 * q₁) : p₀ = q₀ ∧ p₁ = q₁ := by
  have hr₀ : IsYSymmetricPoly k (p₀ - q₀) := hp₀.sub hq₀
  have hr₁ : IsYSymmetricPoly k (p₁ - q₁) := hp₁.sub hq₁
  have hsum : (p₀ - q₀) + X 1 * (p₁ - q₁) = 0 := by
    calc (p₀ - q₀) + X 1 * (p₁ - q₁) = (p₀ + X 1 * p₁) - (q₀ + X 1 * q₁) := by ring
      _ = 0 := sub_eq_zero.mpr heq
  have hdiff : (p₀ - q₀) - X 1 * (p₁ - q₁) = 0 := by
    have href := congrArg reflectYPoly hsum
    rw [map_zero, map_add, map_mul, reflectYPoly_X_one,
      isYSymmetricPoly_iff_reflectYPoly.mp hr₀,
      isYSymmetricPoly_iff_reflectYPoly.mp hr₁] at href
    have hscaled : ((-1 : ℝ) ^ k) • ((p₀ - q₀) - X 1 * (p₁ - q₁)) = 0 := by
      calc ((-1 : ℝ) ^ k) • ((p₀ - q₀) - X 1 * (p₁ - q₁))
          = ((-1 : ℝ) ^ k) • (p₀ - q₀) + (-X 1) * (((-1 : ℝ) ^ k) • (p₁ - q₁)) := by
            simp only [smul_eq_C_mul]
            ring
        _ = 0 := href
    exact smul_eq_zero.mp hscaled |>.resolve_left (pow_ne_zero k (by norm_num))
  have hpq₀ : p₀ = q₀ := by
    have h2 : (2 : ℝ) • (p₀ - q₀) = 0 := by
      rw [two_smul]
      calc (p₀ - q₀) + (p₀ - q₀) =
          ((p₀ - q₀) + X 1 * (p₁ - q₁)) + ((p₀ - q₀) - X 1 * (p₁ - q₁)) := by ring
        _ = 0 := by rw [hsum, hdiff, add_zero]
    exact sub_eq_zero.mp (smul_eq_zero.mp h2 |>.resolve_left (by norm_num))
  have hpq₁ : p₁ = q₁ := by
    rw [hpq₀, sub_self, zero_add] at hsum
    exact sub_eq_zero.mp (X_mul_cancel_left_iff.mp (hsum.trans (mul_zero (X 1)).symm))
  exact ⟨hpq₀, hpq₁⟩

/-- Parity-pair cancellation in `y`: if `p₀, p₁, q₀, q₁` share uniform `y`-parity `σ : Bool`
(`IsYSymmetricPoly σ.toNat`) and `p₀ + X 1 * p₁ = q₀ + X 1 * q₁`, then `p₀ = q₀ ∧ p₁ = q₁`. -/
theorem parity_pair_eq_of_add_Y_mul_eq (σ : Bool) {p₀ p₁ q₀ q₁ : MvPolynomial (Fin 2) ℝ}
    (hp₀ : IsYSymmetricPoly σ.toNat p₀) (hp₁ : IsYSymmetricPoly σ.toNat p₁)
    (hq₀ : IsYSymmetricPoly σ.toNat q₀) (hq₁ : IsYSymmetricPoly σ.toNat q₁)
    (heq : p₀ + X 1 * p₁ = q₀ + X 1 * q₁) : p₀ = q₀ ∧ p₁ = q₁ :=
  parity_pair_eq_of_add_Y_mul_eq_of_parity hp₀ hp₁ hq₀ hq₁ heq

/-- Row-wise `x`-parity vector cancellation for `Fin r`-indexed polynomial vectors: if each row `i`
shares `x`-parity `h i` and `p₀ + (fun i ↦ X 0 * p₁ i) = q₀ + (fun i ↦ X 0 * q₁ i)`, then
`p₀ = q₀` and `p₁ = q₁`. -/
theorem parity_vec_eq_of_add_X_mul_eq {r : ℕ} {h : Fin r → ℕ}
    {p₀ p₁ q₀ q₁ : Fin r → MvPolynomial (Fin 2) ℝ}
    (hp₀ : ∀ i, IsXSymmetricPoly (h i) (p₀ i))
    (hp₁ : ∀ i, IsXSymmetricPoly (h i) (p₁ i))
    (hq₀ : ∀ i, IsXSymmetricPoly (h i) (q₀ i))
    (hq₁ : ∀ i, IsXSymmetricPoly (h i) (q₁ i))
    (heq : p₀ + (fun i ↦ X 0 * p₁ i) = q₀ + (fun i ↦ X 0 * q₁ i)) :
    p₀ = q₀ ∧ p₁ = q₁ := by
  have hrow (i : Fin r) : p₀ i = q₀ i ∧ p₁ i = q₁ i :=
    parity_pair_eq_of_add_X_mul_eq_of_parity (hp₀ i) (hp₁ i) (hq₀ i) (hq₁ i) (congrFun heq i)
  constructor
  · funext i; exact (hrow i).1
  · funext i; exact (hrow i).2

/-- Row-wise `y`-parity vector cancellation for `Fin r`-indexed polynomial vectors: if each row `i`
shares `y`-parity `k i` and `p₀ + (fun i ↦ X 1 * p₁ i) = q₀ + (fun i ↦ X 1 * q₁ i)`, then
`p₀ = q₀` and `p₁ = q₁`. -/
theorem parity_vec_eq_of_add_Y_mul_eq {r : ℕ} {k : Fin r → ℕ}
    {p₀ p₁ q₀ q₁ : Fin r → MvPolynomial (Fin 2) ℝ}
    (hp₀ : ∀ i, IsYSymmetricPoly (k i) (p₀ i))
    (hp₁ : ∀ i, IsYSymmetricPoly (k i) (p₁ i))
    (hq₀ : ∀ i, IsYSymmetricPoly (k i) (q₀ i))
    (hq₁ : ∀ i, IsYSymmetricPoly (k i) (q₁ i))
    (heq : p₀ + (fun i ↦ X 1 * p₁ i) = q₀ + (fun i ↦ X 1 * q₁ i)) :
    p₀ = q₀ ∧ p₁ = q₁ := by
  have hrow (i : Fin r) : p₀ i = q₀ i ∧ p₁ i = q₁ i :=
    parity_pair_eq_of_add_Y_mul_eq_of_parity (hp₀ i) (hp₁ i) (hq₀ i) (hq₁ i) (congrFun heq i)
  constructor
  · funext i; exact (hrow i).1
  · funext i; exact (hrow i).2

/-- Block `r × 2` matrix cancellation for `[1, X₀]ᵀ`: if every row `i : Fin r` of `P` and `Q`
shares `x`-parity `h i` and `P *ᵥ ![1, X 0] = Q *ᵥ ![1, X 0]`, then `P = Q`. -/
theorem parity_matrix_eq_of_mulVec_one_X {r : ℕ} {h : Fin r → ℕ}
    {P Q : Matrix (Fin r) (Fin 2) (MvPolynomial (Fin 2) ℝ)}
    (hP : ∀ i j, IsXSymmetricPoly (h i) (P i j))
    (hQ : ∀ i j, IsXSymmetricPoly (h i) (Q i j))
    (heq : P *ᵥ ![1, X 0] = Q *ᵥ ![1, X 0]) : P = Q := by
  have hcol : (fun i ↦ P i 0) = (fun i ↦ Q i 0) ∧ (fun i ↦ P i 1) = (fun i ↦ Q i 1) := by
    refine parity_vec_eq_of_add_X_mul_eq (fun i ↦ hP i 0) (fun i ↦ hP i 1)
      (fun i ↦ hQ i 0) (fun i ↦ hQ i 1) ?_
    funext i
    have hi := congrFun heq i
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using hi
  ext i j s
  fin_cases j
  · exact congrArg (fun p : MvPolynomial (Fin 2) ℝ ↦ p.coeff s) (congrFun hcol.1 i)
  · exact congrArg (fun p : MvPolynomial (Fin 2) ℝ ↦ p.coeff s) (congrFun hcol.2 i)

/-- Block `r × 2` matrix cancellation for `[1, X₁]ᵀ`: if every row `i : Fin r` of `P` and `Q`
shares `y`-parity `k i` and `P *ᵥ ![1, X 1] = Q *ᵥ ![1, X 1]`, then `P = Q`. -/
theorem parity_matrix_eq_of_mulVec_one_Y {r : ℕ} {k : Fin r → ℕ}
    {P Q : Matrix (Fin r) (Fin 2) (MvPolynomial (Fin 2) ℝ)}
    (hP : ∀ i j, IsYSymmetricPoly (k i) (P i j))
    (hQ : ∀ i j, IsYSymmetricPoly (k i) (Q i j))
    (heq : P *ᵥ ![1, X 1] = Q *ᵥ ![1, X 1]) : P = Q := by
  have hcol : (fun i ↦ P i 0) = (fun i ↦ Q i 0) ∧ (fun i ↦ P i 1) = (fun i ↦ Q i 1) := by
    refine parity_vec_eq_of_add_Y_mul_eq (fun i ↦ hP i 0) (fun i ↦ hP i 1)
      (fun i ↦ hQ i 0) (fun i ↦ hQ i 1) ?_
    funext i
    have hi := congrFun heq i
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using hi
  ext i j s
  fin_cases j
  · exact congrArg (fun p : MvPolynomial (Fin 2) ℝ ↦ p.coeff s) (congrFun hcol.1 i)
  · exact congrArg (fun p : MvPolynomial (Fin 2) ℝ ↦ p.coeff s) (congrFun hcol.2 i)

/-- `2 × 2` matrix cancellation for `[1, X₀]ᵀ`: if all entries of `P` and `Q` share uniform
`x`-parity `σ : Bool` (`IsXSymmetricPoly σ.toNat`) and `P *ᵥ ![1, X 0] = Q *ᵥ ![1, X 0]`, then
`P = Q`. -/
theorem parity_matrix2_eq_of_mulVec_one_X (σ : Bool)
    {P Q : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℝ)}
    (hP : ∀ i j, IsXSymmetricPoly σ.toNat (P i j))
    (hQ : ∀ i j, IsXSymmetricPoly σ.toNat (Q i j))
    (heq : P *ᵥ ![1, X 0] = Q *ᵥ ![1, X 0]) : P = Q :=
  parity_matrix_eq_of_mulVec_one_X hP hQ heq

/-- `2 × 2` matrix cancellation for `[1, X₁]ᵀ`: if all entries of `P` and `Q` share uniform
`y`-parity `σ : Bool` (`IsYSymmetricPoly σ.toNat`) and `P *ᵥ ![1, X 1] = Q *ᵥ ![1, X 1]`, then
`P = Q`. -/
theorem parity_matrix2_eq_of_mulVec_one_Y (σ : Bool)
    {P Q : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℝ)}
    (hP : ∀ i j, IsYSymmetricPoly σ.toNat (P i j))
    (hQ : ∀ i j, IsYSymmetricPoly σ.toNat (Q i j))
    (heq : P *ᵥ ![1, X 1] = Q *ᵥ ![1, X 1]) : P = Q :=
  parity_matrix_eq_of_mulVec_one_Y hP hQ heq

end ParityCancellation

end Papers.arxiv_2202_09575
