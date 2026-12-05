module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amílcar Branquinho, Ana Foulquié Moreno, Teresa E. Pérez, "Quadratic decomposition of bivariate
orthogonal polynomials", arXiv:2202.09575 (2022-02-19), https://arxiv.org/abs/2202.09575.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2202_09575.ParityMatrices
public import Papers.arxiv_2202_09575.PolySymmetry

import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Symmetric Monic Orthogonal Polynomial Sequences and Parity Decomposition

Formalization of Section 3 of Branquinho, Foulquié Moreno, and Pérez
(`arXiv:2202.09575`): central, `x`-, `y`-, and `xy`-symmetric weight functions, odd-moment
vanishing, reflection symmetry of monic orthogonal polynomial systems, and the
parity-zip representation (, `\eqref{S-P-R1}`, `\eqref{S-P-R2}`) into four
big polynomial vectors `bigPolyVec` and four small polynomial systems `smallPolySys`.

## Main declarations

* **Weight symmetries & odd-moment vanishing**: `IsCentrallySymmetricWeight`,
  `IsXSymmetricWeight`, `IsYSymmetricWeight`, `IsXYSymmetricWeight`,
  `isCentrallySymmetricWeight_of_isXYSymmetricWeight`,
  `integral_monomial_eq_zero_of_isCentrallySymmetricWeight`,
  `integral_monomial_eq_zero_of_isXYSymmetricWeight`.
* **Symmetric monic polynomial systems (Lemma )**: `IsXYSymmetricMonicPS`,
  `isXYSymmetricPoly_of_even_step_sum`, `isXYSymmetricMonicPS_of_even_step_sum`,
  `isXSymmetricPoly_of_isXSymmetricWeight`, `isYSymmetricPoly_of_isYSymmetricWeight`,
  `isCentrallySymmetricPoly_of_isCentrallySymmetricWeight`,
  `isXYSymmetricMonicPS_of_isXYSymmetricWeight`.
* **Small and big polynomial systems (Lemma )**: `smallPolySys`,
  `bigPolyVec`, `smallPolySys_eq_extractParityMat_mulVec`, `bigPolyVec_apply`,
  `isBivariateMonicPS_smallPolySys`, `symmMOPS_zero_eq_bigPolyVec`,
  `symmMOPS_even_succ_eq_bigPolyVec`, `symmMOPS_odd_eq_bigPolyVec`,
  `smallPolySys_unique_of_even_succ`, `smallPolySys_unique_of_odd`.

## Source correspondence

`Quad_22_02_04.tex` (`arXiv:2202.09575`), Section :
* Lines 344–370: Definition of `x`-, `y`-, `xy`-, and centrally symmetric weight functions and
  vanishing of odd moments.
* Lemma  (lines 381–398): even-step monomial expansions imply `xy`-symmetry and
  central symmetry of monic polynomial systems, and inheritance from `xy`-symmetric weights.
* Lemma  (, , lines 420–444): parity-zip
  decomposition of even and odd vector polynomials into four big families.
* Lemma (lines 451–457): extraction of small polynomial systems via `J_n^{(i,j)}` and verification
  that they form bivariate monic polynomial systems of exact degree `n`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2202_09575

open BivariateOrthogonal

open Finset MeasureTheory MvPolynomial
open scoped Matrix

/-! ### 1. Weight Function Symmetries and Vanishing of Odd Moments -/

section WeightSymmetries

/-- A weight function `W` on `Ω ⊆ ℝ × ℝ` is **centrally symmetric** if `Ω` is centrally
symmetric and `W (-x, -y) = W (x, y)` for all `(x, y) ∈ Ω`. -/
def IsCentrallySymmetricWeight (Ω : Set (ℝ × ℝ)) (W : ℝ × ℝ → ℝ) : Prop :=
  IsCentrallySymmetricDomain Ω ∧ ∀ x y : ℝ, (x, y) ∈ Ω → W (-x, -y) = W (x, y)

theorem isCentrallySymmetricWeight_def (Ω : Set (ℝ × ℝ)) (W : ℝ × ℝ → ℝ) :
    IsCentrallySymmetricWeight Ω W =
      (IsCentrallySymmetricDomain Ω ∧ ∀ x y : ℝ, (x, y) ∈ Ω → W (-x, -y) = W (x, y)) := rfl

@[simp, grind =] theorem isCentrallySymmetricWeight_iff {Ω : Set (ℝ × ℝ)} {W : ℝ × ℝ → ℝ} :
    IsCentrallySymmetricWeight Ω W ↔
      IsCentrallySymmetricDomain Ω ∧ ∀ x y : ℝ, (x, y) ∈ Ω → W (-x, -y) = W (x, y) := Iff.rfl

/-- A weight function `W` on `Ω ⊆ ℝ × ℝ` is **`x`-symmetric** if `Ω` is `x`-symmetric and
`W (-x, y) = W (x, y)` for all `(x, y) ∈ Ω`. -/
def IsXSymmetricWeight (Ω : Set (ℝ × ℝ)) (W : ℝ × ℝ → ℝ) : Prop :=
  IsXSymmetricDomain Ω ∧ ∀ x y : ℝ, (x, y) ∈ Ω → W (-x, y) = W (x, y)

theorem isXSymmetricWeight_def (Ω : Set (ℝ × ℝ)) (W : ℝ × ℝ → ℝ) :
    IsXSymmetricWeight Ω W =
      (IsXSymmetricDomain Ω ∧ ∀ x y : ℝ, (x, y) ∈ Ω → W (-x, y) = W (x, y)) := rfl

@[simp, grind =] theorem isXSymmetricWeight_iff {Ω : Set (ℝ × ℝ)} {W : ℝ × ℝ → ℝ} :
    IsXSymmetricWeight Ω W ↔
      IsXSymmetricDomain Ω ∧ ∀ x y : ℝ, (x, y) ∈ Ω → W (-x, y) = W (x, y) := Iff.rfl

/-- A weight function `W` on `Ω ⊆ ℝ × ℝ` is **`y`-symmetric** if `Ω` is `y`-symmetric and
`W (x, -y) = W (x, y)` for all `(x, y) ∈ Ω`. -/
def IsYSymmetricWeight (Ω : Set (ℝ × ℝ)) (W : ℝ × ℝ → ℝ) : Prop :=
  IsYSymmetricDomain Ω ∧ ∀ x y : ℝ, (x, y) ∈ Ω → W (x, -y) = W (x, y)

theorem isYSymmetricWeight_def (Ω : Set (ℝ × ℝ)) (W : ℝ × ℝ → ℝ) :
    IsYSymmetricWeight Ω W =
      (IsYSymmetricDomain Ω ∧ ∀ x y : ℝ, (x, y) ∈ Ω → W (x, -y) = W (x, y)) := rfl

@[simp, grind =] theorem isYSymmetricWeight_iff {Ω : Set (ℝ × ℝ)} {W : ℝ × ℝ → ℝ} :
    IsYSymmetricWeight Ω W ↔
      IsYSymmetricDomain Ω ∧ ∀ x y : ℝ, (x, y) ∈ Ω → W (x, -y) = W (x, y) := Iff.rfl

/-- A weight function `W` on `Ω ⊆ ℝ × ℝ` is **`xy`-symmetric** if it is both `x`-symmetric and
`y`-symmetric. -/
def IsXYSymmetricWeight (Ω : Set (ℝ × ℝ)) (W : ℝ × ℝ → ℝ) : Prop :=
  IsXSymmetricWeight Ω W ∧ IsYSymmetricWeight Ω W

theorem isXYSymmetricWeight_def (Ω : Set (ℝ × ℝ)) (W : ℝ × ℝ → ℝ) :
    IsXYSymmetricWeight Ω W = (IsXSymmetricWeight Ω W ∧ IsYSymmetricWeight Ω W) := rfl

@[simp, grind =] theorem isXYSymmetricWeight_iff {Ω : Set (ℝ × ℝ)} {W : ℝ × ℝ → ℝ} :
    IsXYSymmetricWeight Ω W ↔ IsXSymmetricWeight Ω W ∧ IsYSymmetricWeight Ω W := Iff.rfl

/-- Every `xy`-symmetric weight function is centrally symmetric. -/
theorem isCentrallySymmetricWeight_of_isXYSymmetricWeight {Ω : Set (ℝ × ℝ)} {W : ℝ × ℝ → ℝ}
    (hW : IsXYSymmetricWeight Ω W) : IsCentrallySymmetricWeight Ω W :=
  ⟨isCentrallySymmetricDomain_of_isXYSymmetricDomain ⟨hW.1.1, hW.2.1⟩,
    fun x y hxy ↦ (hW.2.2 (-x) y (hW.1.1 x y hxy)).trans (hW.1.2 x y hxy)⟩

private lemma neg_one_pow_eq_neg_one_of_odd {m : ℕ} (hm : m % 2 = 1) : (-1 : ℝ) ^ m = -1 := by
  rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
  · omega
  · rw [hr, pow_add, pow_mul, pow_one]; norm_num

/-- For a centrally symmetric weight `W` on a measurable domain `Ω`, every moment `μ_{h,k}` with
`h + k` odd vanishes. -/
theorem integral_monomial_eq_zero_of_isCentrallySymmetricWeight {Ω : Set (ℝ × ℝ)}
    (hΩ_meas : MeasurableSet Ω) {W : ℝ × ℝ → ℝ} (hW : IsCentrallySymmetricWeight Ω W)
    {h k : ℕ} (hhk : (h + k) % 2 = 1) :
    ∫ z in Ω, z.1 ^ h * z.2 ^ k * W z = 0 := by
  refine integral_eq_zero_of_neg_neg hΩ_meas hW.1 fun x y hxy ↦ ?_
  calc (-x) ^ h * (-y) ^ k * W (-x, -y)
      = ((-1 : ℝ) ^ (h + k)) * (x ^ h * y ^ k * W (x, y)) := by
        rw [neg_pow, neg_pow, hW.2 x y hxy, pow_add]; ring
    _ = -(x ^ h * y ^ k * W (x, y)) := by rw [neg_one_pow_eq_neg_one_of_odd hhk]; ring

/-- For an `xy`-symmetric weight `W` on a measurable domain `Ω`, every moment `μ_{h,k}` with `h` odd
or `k` odd vanishes. -/
theorem integral_monomial_eq_zero_of_isXYSymmetricWeight {Ω : Set (ℝ × ℝ)}
    (hΩ_meas : MeasurableSet Ω) {W : ℝ × ℝ → ℝ} (hW : IsXYSymmetricWeight Ω W)
    {h k : ℕ} (hhk : h % 2 = 1 ∨ k % 2 = 1) :
    ∫ z in Ω, z.1 ^ h * z.2 ^ k * W z = 0 := by
  rcases hhk with hh | hk
  · refine integral_eq_zero_of_neg_fst hΩ_meas hW.1.1 fun x y hxy ↦ ?_
    calc (-x) ^ h * y ^ k * W (-x, y)
        = ((-1 : ℝ) ^ h) * (x ^ h * y ^ k * W (x, y)) := by
          rw [neg_pow, hW.1.2 x y hxy]; ring
      _ = -(x ^ h * y ^ k * W (x, y)) := by rw [neg_one_pow_eq_neg_one_of_odd hh]; ring
  · refine integral_eq_zero_of_neg_snd hΩ_meas hW.2.1 fun x y hxy ↦ ?_
    calc x ^ h * (-y) ^ k * W (x, -y)
        = ((-1 : ℝ) ^ k) * (x ^ h * y ^ k * W (x, y)) := by
          rw [neg_pow, hW.2.2 x y hxy]; ring
      _ = -(x ^ h * y ^ k * W (x, y)) := by rw [neg_one_pow_eq_neg_one_of_odd hk]; ring

end WeightSymmetries

/-! ### 2. Symmetric Monic Polynomial Systems and Lemma `xy-sim` -/

section SymmetricMonicPS

/-- A bivariate polynomial system `S` is an **`xy`-symmetric monic polynomial system** if it is
a bivariate monic PS and each entry `S n k` is `x`-symmetric of parity `n - k` and `y`-symmetric of
parity `k`. -/
def IsXYSymmetricMonicPS (S : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ) : Prop :=
  IsBivariateMonicPS S ∧
    ∀ n : ℕ, ∀ k : Fin (n + 1), IsXSymmetricPoly (n - k.1) (S n k) ∧ IsYSymmetricPoly k.1 (S n k)

theorem isXYSymmetricMonicPS_def (S : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ) :
    IsXYSymmetricMonicPS S = (IsBivariateMonicPS S ∧
      ∀ n : ℕ, ∀ k : Fin (n + 1),
        IsXSymmetricPoly (n - k.1) (S n k) ∧ IsYSymmetricPoly k.1 (S n k)) := rfl

@[simp, grind =] theorem isXYSymmetricMonicPS_iff
    {S : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ} :
    IsXYSymmetricMonicPS S ↔ IsBivariateMonicPS S ∧
      ∀ n : ℕ, ∀ k : Fin (n + 1),
        IsXSymmetricPoly (n - k.1) (S n k) ∧ IsYSymmetricPoly k.1 (S n k) :=
  Iff.rfl

/-- Every entry `S n k` of an `xy`-symmetric monic PS is centrally symmetric of parity `n`. -/
theorem IsXYSymmetricMonicPS.isCentrallySymmetricPoly
    {S : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ} (hS : IsXYSymmetricMonicPS S)
    (n : ℕ) (k : Fin (n + 1)) : IsCentrallySymmetricPoly n (S n k) := by
  have hk : n - k.1 + k.1 = n := by omega
  simpa only [hk] using
    isCentrallySymmetricPoly_of_isXSymmetricPoly_of_isYSymmetricPoly (hS.2 n k).1 (hS.2 n k).2

private lemma isXSymmetricPoly_monomial_term (c : ℝ) (a b : ℕ) :
    IsXSymmetricPoly a ((C c : MvPolynomial (Fin 2) ℝ) * X 0 ^ a * X 1 ^ b) := fun z ↦ by
  simp only [eval2Prod_mul, eval2Prod_C, eval2Prod_pow, eval2Prod_X_zero, eval2Prod_X_one]
  rw [neg_pow]
  ring

private lemma isYSymmetricPoly_monomial_term (c : ℝ) (a b : ℕ) :
    IsYSymmetricPoly b ((C c : MvPolynomial (Fin 2) ℝ) * X 0 ^ a * X 1 ^ b) := fun z ↦ by
  simp only [eval2Prod_mul, eval2Prod_C, eval2Prod_pow, eval2Prod_X_zero, eval2Prod_X_one]
  rw [neg_pow]
  ring

/-- Lemma : any polynomial of the explicit even-step form
`∑_{i=0}^{⌊(n-k)/2⌋} ∑_{j=0}^{⌊k/2⌋} a_{i,j} x^{n-k-2i} y^{k-2j}` is `x`-symmetric of parity
`n - k`, `y`-symmetric of parity `k`, and centrally symmetric of parity `n`. -/
theorem isXYSymmetricPoly_of_even_step_sum (n : ℕ) (k : Fin (n + 1)) (a : ℕ → ℕ → ℝ) :
    let p : MvPolynomial (Fin 2) ℝ :=
      ∑ i ∈ range ((n - k.1) / 2 + 1), ∑ j ∈ range (k.1 / 2 + 1),
        C (a i j) * X 0 ^ (n - k.1 - 2 * i) * X 1 ^ (k.1 - 2 * j)
    IsXSymmetricPoly (n - k.1) p ∧ IsYSymmetricPoly k.1 p ∧ IsCentrallySymmetricPoly n p := by
  intro p
  have hx : IsXSymmetricPoly (n - k.1) p := by
    refine IsXSymmetricPoly.sum _ _ fun i hi ↦ IsXSymmetricPoly.sum _ _ fun j _ ↦ ?_
    have hi' : 2 * i ≤ n - k.1 := by have := Finset.mem_range.mp hi; omega
    have hpar : (n - k.1 - 2 * i) % 2 = (n - k.1) % 2 := by omega
    rw [isXSymmetricPoly_mod_two_iff hpar.symm]
    exact isXSymmetricPoly_monomial_term (a i j) (n - k.1 - 2 * i) (k.1 - 2 * j)
  have hy : IsYSymmetricPoly k.1 p := by
    refine IsYSymmetricPoly.sum _ _ fun i _ ↦ IsYSymmetricPoly.sum _ _ fun j hj ↦ ?_
    have hj' : 2 * j ≤ k.1 := by have := Finset.mem_range.mp hj; omega
    have hpar : (k.1 - 2 * j) % 2 = k.1 % 2 := by omega
    rw [isYSymmetricPoly_mod_two_iff hpar.symm]
    exact isYSymmetricPoly_monomial_term (a i j) (n - k.1 - 2 * i) (k.1 - 2 * j)
  have hk : n - k.1 + k.1 = n := by omega
  exact ⟨hx, hy, by simpa only [hk] using
    isCentrallySymmetricPoly_of_isXSymmetricPoly_of_isYSymmetricPoly hx hy⟩

/-- Any polynomial system given by the explicit even-step expansion of Lemma
with leading coefficients `a n k 0 0 = 1` is an `xy`-symmetric monic PS. -/
theorem isXYSymmetricMonicPS_of_even_step_sum (a : ∀ n : ℕ, Fin (n + 1) → ℕ → ℕ → ℝ)
    (ha : ∀ n : ℕ, ∀ k : Fin (n + 1), a n k 0 0 = 1) :
    IsXYSymmetricMonicPS (fun n k ↦
      ∑ i ∈ range ((n - k.1) / 2 + 1), ∑ j ∈ range (k.1 / 2 + 1),
        C (a n k i j) * X 0 ^ (n - k.1 - 2 * i) * X 1 ^ (k.1 - 2 * j)) := by
  refine ⟨⟨?_, ?_⟩, fun n k ↦ ⟨(isXYSymmetricPoly_of_even_step_sum n k (a n k)).1,
    (isXYSymmetricPoly_of_even_step_sum n k (a n k)).2.1⟩⟩
  · simp [ha 0 0]
  · intro m k
    rw [MvPolynomial.mem_restrictTotalDegree]
    have h00 : ∑ i ∈ range ((m + 1 - k.1) / 2 + 1), ∑ j ∈ range (k.1 / 2 + 1),
        (if i = 0 ∧ j = 0 then
          (C (a (m + 1) k i j) : MvPolynomial (Fin 2) ℝ) *
            X 0 ^ (m + 1 - k.1 - 2 * i) * X 1 ^ (k.1 - 2 * j)
        else 0) = bivariateXVec ℝ (m + 1) k := by
      rw [Finset.sum_eq_single 0, Finset.sum_eq_single 0]
      · simp [ha (m + 1) k, bivariateXVec_apply]
      · intro j _ hj; simp [hj]
      · simp
      · intro i _ hi; refine Finset.sum_eq_zero fun j _ ↦ ?_; simp [hi]
      · simp
    rw [← h00, ← Finset.sum_sub_distrib]
    refine totalDegree_finsetSum_le fun i hi ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine totalDegree_finsetSum_le fun j hj ↦ ?_
    split_ifs with hij
    · simp
    · rw [sub_zero]
      have hi' : 2 * i ≤ m + 1 - k.1 := by have := Finset.mem_range.mp hi; omega
      have hj' : 2 * j ≤ k.1 := by have := Finset.mem_range.mp hj; omega
      have h1 : ((C (a (m + 1) k i j) : MvPolynomial (Fin 2) ℝ) *
          X 0 ^ (m + 1 - k.1 - 2 * i) * X 1 ^ (k.1 - 2 * j)).totalDegree ≤
          (m + 1 - k.1 - 2 * i) + (k.1 - 2 * j) := by
        refine (totalDegree_mul _ _).trans (add_le_add ?_ ?_)
        · refine (totalDegree_mul _ _).trans (by
            rw [totalDegree_C, zero_add]
            exact (totalDegree_pow _ _).trans (by simp [totalDegree_X]))
        · exact (totalDegree_pow _ _).trans (by simp [totalDegree_X])
      have h2 : (m + 1 - k.1 - 2 * i) + (k.1 - 2 * j) ≤ m := by omega
      exact h1.trans h2

private def signReflectPoly (sx sy : Bool) :
    MvPolynomial (Fin 2) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
  bind₁ ![if sx then -X 0 else X 0, if sy then -X 1 else X 1]

private lemma signReflectPoly_involutive (sx sy : Bool) (p : MvPolynomial (Fin 2) ℝ) :
    signReflectPoly sx sy (signReflectPoly sx sy p) = p := by
  have hcomp : (signReflectPoly sx sy).comp (signReflectPoly sx sy) = AlgHom.id ℝ _ := by
    ext i; fin_cases i <;> cases sx <;> cases sy <;> simp [signReflectPoly]
  exact DFunLike.congr_fun hcomp p

private lemma eval2Prod_signReflectPoly (sx sy : Bool) (p : MvPolynomial (Fin 2) ℝ) (z : ℝ × ℝ) :
    eval2Prod (signReflectPoly sx sy p) z =
      eval2Prod p (if sx then -z.1 else z.1, if sy then -z.2 else z.2) := by
  rw [signReflectPoly, eval2Prod_def, eval]
  change (eval₂Hom (RingHom.id ℝ) ![z.1, z.2]) _ = _
  rw [eval₂Hom_bind₁, eval2Prod_def, eval]
  congr 1
  congr 1
  funext i
  fin_cases i <;> cases sx <;> cases sy <;> simp

private lemma totalDegree_signReflectPoly_le (sx sy : Bool) (p : MvPolynomial (Fin 2) ℝ) :
    (signReflectPoly sx sy p).totalDegree ≤ p.totalDegree := by
  rw [totalDegree, totalDegree, Finset.sup_le_iff]
  intro s hs
  refine le_totalDegree (mem_support_iff.mpr fun hc0 ↦ ?_)
  have hc : (signReflectPoly sx sy p).coeff s =
      (-1 : ℝ) ^ (if sx then s 0 else 0) * ((-1 : ℝ) ^ (if sy then s 1 else 0)) * p.coeff s := by
    cases sx <;> cases sy <;> simp only [signReflectPoly, ↓reduceIte, Bool.false_eq_true, pow_zero,
      one_mul]
    · have hid : bind₁ ![X (0 : Fin 2), X 1] = AlgHom.id ℝ (MvPolynomial (Fin 2) ℝ) := by
        ext i; fin_cases i <;> simp
      simp [hid]
    · simpa [reflectYPoly_def] using coeff_reflectYPoly p s
    · simpa [reflectXPoly_def] using coeff_reflectXPoly p s
    · rw [← pow_add]; simpa [reflectXYPoly_def] using coeff_reflectXYPoly p s
  rw [mem_support_iff, hc, hc0, mul_zero] at hs
  exact hs rfl

private lemma integrableOn_signReflect (sx sy : Bool) {Ω : Set (ℝ × ℝ)}
    (hΩ_meas : MeasurableSet Ω) {W : ℝ × ℝ → ℝ}
    (hpre : (fun z : ℝ × ℝ ↦ (if sx then -z.1 else z.1, if sy then -z.2 else z.2)) ⁻¹' Ω = Ω)
    (hW : ∀ z ∈ Ω, W (if sx then -z.1 else z.1, if sy then -z.2 else z.2) = W z)
    {f : ℝ × ℝ → ℝ} (hf : IntegrableOn (fun z ↦ f z * W z) Ω) :
    IntegrableOn (fun z ↦ f (if sx then -z.1 else z.1, if sy then -z.2 else z.2) * W z) Ω := by
  let e : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) := MeasurableEquiv.prodCongr
    (if sx then MeasurableEquiv.neg ℝ else MeasurableEquiv.refl ℝ)
    (if sy then MeasurableEquiv.neg ℝ else MeasurableEquiv.refl ℝ)
  have he_apply (z : ℝ × ℝ) :
      e z = (if sx then -z.1 else z.1, if sy then -z.2 else z.2) := by
    cases sx <;> cases sy <;> rfl
  have hmp : MeasurePreserving e volume volume := by
    rw [Measure.volume_eq_prod]; refine MeasurePreserving.prod ?_ ?_
    · cases sx <;> [exact MeasurePreserving.id volume; exact Measure.measurePreserving_neg volume]
    · cases sy <;> [exact MeasurePreserving.id volume; exact Measure.measurePreserving_neg volume]
  have he_pre : e ⁻¹' Ω = Ω := by ext z; simpa [he_apply] using (Set.ext_iff.mp hpre z)
  have hcomp : IntegrableOn (fun z ↦ f (e z) * W (e z)) Ω := by
    rw [← he_pre]
    exact (hmp.integrableOn_comp_preimage e.measurableEmbedding).mpr hf
  exact hcomp.congr_fun (fun z hz ↦ by dsimp only; rw [he_apply, hW z hz]) hΩ_meas

private lemma bivariateInner_signReflect_eq (sx sy : Bool) {Ω : Set (ℝ × ℝ)}
    (hΩ_meas : MeasurableSet Ω) {W : ℝ × ℝ → ℝ}
    (hpre : (fun z : ℝ × ℝ ↦ (if sx then -z.1 else z.1, if sy then -z.2 else z.2)) ⁻¹' Ω = Ω)
    (hW : ∀ z ∈ Ω, W (if sx then -z.1 else z.1, if sy then -z.2 else z.2) = W z)
    (p q : MvPolynomial (Fin 2) ℝ) :
    bivariateInner Ω W (signReflectPoly sx sy p) (signReflectPoly sx sy q) =
      bivariateInner Ω W p q := by
  let e : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) := MeasurableEquiv.prodCongr
    (if sx then MeasurableEquiv.neg ℝ else MeasurableEquiv.refl ℝ)
    (if sy then MeasurableEquiv.neg ℝ else MeasurableEquiv.refl ℝ)
  have he_apply (z : ℝ × ℝ) :
      e z = (if sx then -z.1 else z.1, if sy then -z.2 else z.2) := by
    cases sx <;> cases sy <;> rfl
  have hmp : MeasurePreserving e volume volume := by
    rw [Measure.volume_eq_prod]; refine MeasurePreserving.prod ?_ ?_
    · cases sx <;> [exact MeasurePreserving.id volume; exact Measure.measurePreserving_neg volume]
    · cases sy <;> [exact MeasurePreserving.id volume; exact Measure.measurePreserving_neg volume]
  have he_pre : e ⁻¹' Ω = Ω := by ext z; simpa [he_apply] using (Set.ext_iff.mp hpre z)
  have h1 : ∀ᵐ z ∂(volume.restrict Ω),
      eval2Prod (signReflectPoly sx sy p) z * eval2Prod (signReflectPoly sx sy q) z * W z =
        eval2Prod p (e z) * eval2Prod q (e z) * W (e z) := by
    filter_upwards [ae_restrict_mem hΩ_meas] with z hz
    rw [eval2Prod_signReflectPoly, eval2Prod_signReflectPoly, he_apply, hW z hz]
  rw [bivariateInner_def, integral_congr_ae h1, bivariateInner_def]
  have hpres := hmp.setIntegral_preimage_emb e.measurableEmbedding
    (fun z ↦ eval2Prod p z * eval2Prod q z * W z) Ω
  rwa [he_pre] at hpres

private lemma signReflectPoly_eq_of_mops {Ω : Set (ℝ × ℝ)} (hΩ_meas : MeasurableSet Ω)
    {W : ℝ × ℝ → ℝ} {S : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    {G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hS : IsBivariateMonicOPS Ω W S G) (sx sy : Bool) (deg : ∀ n : ℕ, Fin (n + 1) → ℕ)
    (hpre : (fun z : ℝ × ℝ ↦ (if sx then -z.1 else z.1, if sy then -z.2 else z.2)) ⁻¹' Ω = Ω)
    (hW : ∀ z ∈ Ω, W (if sx then -z.1 else z.1, if sy then -z.2 else z.2) = W z)
    (hdeg0 : deg 0 0 % 2 = 0)
    (hxb : ∀ m (j : Fin (m + 2)),
      signReflectPoly sx sy (bivariateXVec ℝ (m + 1) j) =
        ((-1 : ℝ) ^ (deg (m + 1) j)) • bivariateXVec ℝ (m + 1) j) :
    ∀ n (k : Fin (n + 1)), signReflectPoly sx sy (S n k) = ((-1 : ℝ) ^ (deg n k)) • S n k := by
  let S' : ∀ m : ℕ, Fin (m + 1) → MvPolynomial (Fin 2) ℝ :=
    fun m j ↦ ((-1 : ℝ) ^ (deg m j)) • signReflectPoly sx sy (S m j)
  let G' : ∀ m : ℕ, Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    fun m ↦ Matrix.of fun i j ↦ (-1 : ℝ) ^ (deg m i) * (-1 : ℝ) ^ (deg m j) * G m i j
  have hS'_monic : IsBivariateMonicPS S' := by
    refine ⟨?_, fun m j ↦ ?_⟩
    · have hp0 : (-1 : ℝ) ^ (deg 0 0) = 1 := by
        rcases Nat.even_or_odd (deg 0 0) with ⟨r, hr⟩ | ⟨r, hr⟩
        · rw [hr, ← two_mul, pow_mul]; norm_num
        · omega
      simp [S', isBivariateMonicPS_zero hS.monicPS, hp0]
    · rw [MvPolynomial.mem_restrictTotalDegree]
      have hsign : ((-1 : ℝ) ^ (deg (m + 1) j)) * ((-1 : ℝ) ^ (deg (m + 1) j)) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      have hdiff : S' (m + 1) j - bivariateXVec ℝ (m + 1) j =
          ((-1 : ℝ) ^ (deg (m + 1) j)) •
            signReflectPoly sx sy (S (m + 1) j - bivariateXVec ℝ (m + 1) j) := by
        simp only [S', map_sub, hxb m j, smul_sub, smul_smul, hsign, one_smul]
      rw [hdiff, smul_eq_C_mul]
      exact (totalDegree_mul _ _).trans (by
        rw [totalDegree_C, zero_add]
        exact (totalDegree_signReflectPoly_le sx sy _).trans
          ((MvPolynomial.mem_restrictTotalDegree (Fin 2) m _).1
            (hS.monicPS.sub_mem_restrictTotalDegree m j)))
  have hG'_posDef : ∀ m, (G' m).PosDef := by
    intro m
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (by
        ext i j
        simp only [G', Matrix.of_apply, Matrix.conjTranspose_apply, star_trivial]
        have hsym : G m j i = G m i j := by simpa using (hS.posDef m).isHermitian.apply i j
        rw [hsym]
        ring) ?_
    intro x hx
    let y : Fin (m + 1) → ℝ := fun i ↦ (-1 : ℝ) ^ (deg m i) * x i
    have hy : y ≠ 0 := by
      intro hy0
      apply hx
      funext i
      have hyi := congrFun hy0 i
      dsimp [y] at hyi
      exact (mul_eq_zero.mp hyi).resolve_left (pow_ne_zero _ (by norm_num))
    have hquad : star x ⬝ᵥ (G' m *ᵥ x) = star y ⬝ᵥ (G m *ᵥ y) := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, G', Matrix.of_apply, y, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hquad]
    exact (hS.posDef m).dotProduct_mulVec_pos hy
  have hS'_ops : IsBivariateMonicOPS Ω W S' G' := by
    refine ⟨hS'_monic, ?_, ?_, hG'_posDef, ⟨fun m ↦ ?_, fun m r hne ↦ ?_⟩⟩
    · intro m r i j
      have hbase := integrableOn_signReflect sx sy hΩ_meas hpre hW
        (f := fun z ↦ eval2Prod (S m i) z * eval2Prod (S r j) z) (hS.integrable m r i j)
      exact IntegrableOn.congr_fun
        (Integrable.const_mul (h := hbase) ((-1 : ℝ) ^ deg m i * (-1 : ℝ) ^ deg r j))
        (fun z _ ↦ by
          dsimp [S']
          rw [eval2Prod_smul, eval2Prod_smul, eval2Prod_signReflectPoly, eval2Prod_signReflectPoly]
          ring) hΩ_meas
    · intro m r c i j
      have hbase := integrableOn_signReflect sx sy hΩ_meas hpre hW
        (f := fun z ↦ eval2Prod (X c * S m i) z * eval2Prod (S r j) z)
        (hS.integrable_mul_x m r c i j)
      have hsignc : ∃ ε : ℝ, ε ^ 2 = 1 ∧ ∀ z : ℝ × ℝ,
          eval2Prod (X c) (if sx then -z.1 else z.1, if sy then -z.2 else z.2) =
            ε * eval2Prod (X c) z := by
        fin_cases c <;> cases sx <;> cases sy <;>
          [exact ⟨1, by norm_num, fun z ↦ by simp⟩; exact ⟨1, by norm_num, fun z ↦ by simp⟩;
           exact ⟨-1, by norm_num, fun z ↦ by simp⟩; exact ⟨-1, by norm_num, fun z ↦ by simp⟩;
           exact ⟨1, by norm_num, fun z ↦ by simp⟩; exact ⟨-1, by norm_num, fun z ↦ by simp⟩;
           exact ⟨1, by norm_num, fun z ↦ by simp⟩; exact ⟨-1, by norm_num, fun z ↦ by simp⟩]
      rcases hsignc with ⟨ε, hεsq, hε⟩
      exact IntegrableOn.congr_fun
        (Integrable.const_mul (h := hbase) (ε * (-1 : ℝ) ^ deg m i * (-1 : ℝ) ^ deg r j))
        (fun z _ ↦ by
          dsimp [S']
          rw [eval2Prod_mul, eval2Prod_mul, eval2Prod_smul, eval2Prod_smul,
            eval2Prod_signReflectPoly, eval2Prod_signReflectPoly, hε z]
          calc
            ε * (-1) ^ deg m i * (-1) ^ deg r j *
                (ε * eval2Prod (X c) z *
                  eval2Prod (S m i) (if sx then -z.1 else z.1, if sy then -z.2 else z.2) *
                  eval2Prod (S r j) (if sx then -z.1 else z.1, if sy then -z.2 else z.2) * W z) =
              ε ^ 2 * (eval2Prod (X c) z *
                ((-1) ^ deg m i *
                  eval2Prod (S m i)
                    (if sx then -z.1 else z.1, if sy then -z.2 else z.2)) *
                ((-1) ^ deg r j *
                  eval2Prod (S r j)
                    (if sx then -z.1 else z.1, if sy then -z.2 else z.2)) * W z) := by
              ring
            _ = eval2Prod (X c) z *
                ((-1) ^ deg m i *
                  eval2Prod (S m i)
                    (if sx then -z.1 else z.1, if sy then -z.2 else z.2)) *
                ((-1) ^ deg r j *
                  eval2Prod (S r j)
                    (if sx then -z.1 else z.1, if sy then -z.2 else z.2)) * W z := by
              rw [hεsq, one_mul]) hΩ_meas
    · ext i j
      have h0 := congrFun (congrFun (hS.bivariateGram_eq m) i) j
      simp only [bivariateGram_apply, S', G', Matrix.of_apply, bivariateInner_smul_left,
        bivariateInner_smul_right, bivariateInner_signReflect_eq sx sy hΩ_meas hpre hW] at h0 ⊢
      rw [h0]
      ring
    · ext i j
      have h0 := congrFun (congrFun (hS.bivariateGram_ne hne) i) j
      simp only [bivariateGram_apply, S', bivariateInner_smul_left, bivariateInner_smul_right,
        bivariateInner_signReflect_eq sx sy hΩ_meas hpre hW, Matrix.zero_apply] at h0 ⊢
      simp [h0]
  have heq := (hS.eq_of_isBivariateMonicOPS hS'_ops).1
  intro n k
  have hnk := congrFun (congrFun heq n) k
  dsimp [S'] at hnk
  have href := congrArg (signReflectPoly sx sy) hnk
  rw [map_smul, signReflectPoly_involutive] at href
  exact href

/-- For an `x`-symmetric weight `W` on a measurable domain `Ω`, every entry `S n k` of a bivariate
MOPS is `x`-symmetric of parity `n - k`. -/
theorem isXSymmetricPoly_of_isXSymmetricWeight {Ω : Set (ℝ × ℝ)} {W : ℝ × ℝ → ℝ}
    {S : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    {G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hS : IsBivariateMonicOPS Ω W S G) (hΩ_meas : MeasurableSet Ω)
    (hW : IsXSymmetricWeight Ω W) (n : ℕ) (k : Fin (n + 1)) :
    IsXSymmetricPoly (n - k.1) (S n k) := by
  rw [isXSymmetricPoly_iff_reflectXPoly]
  exact signReflectPoly_eq_of_mops hΩ_meas hS true false (fun m j ↦ m - j.1)
    (by ext ⟨x, y⟩; exact ⟨fun h ↦ by simpa using hW.1 (-x) y h, fun h ↦ hW.1 x y h⟩)
    (fun ⟨x, y⟩ hxy ↦ hW.2 x y hxy) rfl
    (fun m j ↦ isXSymmetricPoly_iff_reflectXPoly.mp (isXSymmetricPoly_bivariateXVec (m + 1) j)) n k

/-- For a `y`-symmetric weight `W` on a measurable domain `Ω`, every entry `S n k` of a bivariate
MOPS is `y`-symmetric of parity `k`. -/
theorem isYSymmetricPoly_of_isYSymmetricWeight {Ω : Set (ℝ × ℝ)} {W : ℝ × ℝ → ℝ}
    {S : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    {G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hS : IsBivariateMonicOPS Ω W S G) (hΩ_meas : MeasurableSet Ω)
    (hW : IsYSymmetricWeight Ω W) (n : ℕ) (k : Fin (n + 1)) :
    IsYSymmetricPoly k.1 (S n k) := by
  rw [isYSymmetricPoly_iff_reflectYPoly]
  exact signReflectPoly_eq_of_mops hΩ_meas hS false true (fun _ j ↦ j.1)
    (by ext ⟨x, y⟩; exact ⟨fun h ↦ by simpa using hW.1 x (-y) h, fun h ↦ hW.1 x y h⟩)
    (fun ⟨x, y⟩ hxy ↦ hW.2 x y hxy) rfl
    (fun m j ↦ isYSymmetricPoly_iff_reflectYPoly.mp (isYSymmetricPoly_bivariateXVec (m + 1) j)) n k

/-- For a centrally symmetric weight `W` on a measurable domain `Ω`, every entry `S n k` of a
bivariate MOPS is centrally symmetric of parity `n`. -/
theorem isCentrallySymmetricPoly_of_isCentrallySymmetricWeight {Ω : Set (ℝ × ℝ)} {W : ℝ × ℝ → ℝ}
    {S : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    {G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hS : IsBivariateMonicOPS Ω W S G) (hΩ_meas : MeasurableSet Ω)
    (hW : IsCentrallySymmetricWeight Ω W) (n : ℕ) (k : Fin (n + 1)) :
    IsCentrallySymmetricPoly n (S n k) := by
  rw [isCentrallySymmetricPoly_iff_reflectXYPoly]
  exact signReflectPoly_eq_of_mops hΩ_meas hS true true (fun m _ ↦ m)
    (by ext ⟨x, y⟩; exact ⟨fun h ↦ by simpa using hW.1 (-x) (-y) h, fun h ↦ hW.1 x y h⟩)
    (fun ⟨x, y⟩ hxy ↦ hW.2 x y hxy) rfl
    (fun m j ↦ isCentrallySymmetricPoly_iff_reflectXYPoly.mp
      (isCentrallySymmetricPoly_bivariateXVec (m + 1) j)) n k

/-- Any bivariate MOPS associated with an `xy`-symmetric weight `W` on a measurable domain `Ω`
is an `xy`-symmetric monic PS. -/
theorem isXYSymmetricMonicPS_of_isXYSymmetricWeight {Ω : Set (ℝ × ℝ)} {W : ℝ × ℝ → ℝ}
    {S : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    {G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hS : IsBivariateMonicOPS Ω W S G) (hΩ_meas : MeasurableSet Ω)
    (hW : IsXYSymmetricWeight Ω W) : IsXYSymmetricMonicPS S :=
  ⟨hS.monicPS, fun n k ↦ ⟨isXSymmetricPoly_of_isXSymmetricWeight hS hΩ_meas hW.1 n k,
    isYSymmetricPoly_of_isYSymmetricWeight hS hΩ_meas hW.2 n k⟩⟩

end SymmetricMonicPS

/-! ### 3. Small and Big Polynomial Systems and Lemma `representation` -/

section BigAndSmallSystems

/-- The four **small** `(n + 1)`-component polynomial systems `\widehat{\mathbb{P}}_n^{(i,j)}`
extracted from a bivariate polynomial sequence `S`:
`smallPolySys S i j n h = extractParityPoly i j (S (2 * n + i + j) (2 * h + j))`. -/
def smallPolySys (S : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ)
    (i j : Fin 2) (n : ℕ) : Fin (n + 1) → MvPolynomial (Fin 2) ℝ :=
  fun h ↦ extractParityPoly i j (S (2 * n + i.1 + j.1) ⟨2 * h.1 + j.1, by omega⟩)

theorem smallPolySys_def (S : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ)
    (i j : Fin 2) (n : ℕ) :
    smallPolySys S i j n =
      fun h ↦ extractParityPoly i j (S (2 * n + i.1 + j.1) ⟨2 * h.1 + j.1, by omega⟩) := rfl

@[simp, grind =] theorem smallPolySys_apply
    (S : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ)
    (i j : Fin 2) (n : ℕ) (h : Fin (n + 1)) :
    smallPolySys S i j n h =
      extractParityPoly i j (S (2 * n + i.1 + j.1) ⟨2 * h.1 + j.1, by omega⟩) := rfl

/-- The four **big** `(2 * n + 1 + i + j)`-component polynomial vectors `\mathbb{P}_n^{(i,j)}`
obtained by embedding `smallPolySys S i j n` with zeros via `(J_n^{(i,j)})ᵀ`. -/
def bigPolyVec (S : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ)
    (i j : Fin 2) (n : ℕ) : Fin (2 * n + 1 + i.1 + j.1) → MvPolynomial (Fin 2) ℝ :=
  ((extractParityMat ℝ i j n).map C)ᵀ *ᵥ smallPolySys S i j n

theorem bigPolyVec_def (S : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ)
    (i j : Fin 2) (n : ℕ) :
    bigPolyVec S i j n = ((extractParityMat ℝ i j n).map C)ᵀ *ᵥ smallPolySys S i j n := rfl

/-- Entrywise formula for `bigPolyVec S i j n`: at `r % 2 = j` it equals
`smallPolySys S i j n (r / 2)`, and at opposite parity it equals `0`. -/
theorem bigPolyVec_apply (S : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ)
    (i j : Fin 2) (n : ℕ) (r : Fin (2 * n + 1 + i.1 + j.1)) :
    bigPolyVec S i j n r =
      if hr : r.1 % 2 = j.1 then smallPolySys S i j n ⟨r.1 / 2, by omega⟩ else 0 := by
  have htr : ((extractParityMat ℝ i j n).map (C (σ := Fin 2)))ᵀ =
      (extractParityMat (MvPolynomial (Fin 2) ℝ) i j n)ᵀ := by
    ext a b; simp
  rw [bigPolyVec_def, htr, transpose_extractParityMat_mulVec_apply]

/-- At index `2 * h + j`, `bigPolyVec S i j n` equals `smallPolySys S i j n h`. -/
@[simp] theorem bigPolyVec_apply_two_mul_add
    (S : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ)
    (i j : Fin 2) (n : ℕ) (h : Fin (n + 1)) :
    bigPolyVec S i j n ⟨2 * h.1 + j.1, by omega⟩ = smallPolySys S i j n h := by
  have hj : j.1 < 2 := j.2
  have hmod : (2 * h.1 + j.1) % 2 = j.1 := by omega
  rw [bigPolyVec_apply]
  split_ifs with hcond
  · congr 1; ext; dsimp; omega
  · exact absurd hmod hcond

/-- At any index `r` with `r.1 % 2 ≠ j.1`, `bigPolyVec S i j n r = 0`. -/
theorem bigPolyVec_apply_of_mod_ne
    (S : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ)
    (i j : Fin 2) (n : ℕ) {r : Fin (2 * n + 1 + i.1 + j.1)} (hr : r.1 % 2 ≠ j.1) :
    bigPolyVec S i j n r = 0 := by
  rw [bigPolyVec_apply]
  split_ifs with hcond
  · exact absurd hcond hr
  · rfl

/-- Section 3 Lemma (line 454): left multiplication by `J_n^{(i,j)}` extracts
`smallPolySys S i j n` from `bigPolyVec S i j n`. -/
theorem smallPolySys_eq_extractParityMat_mulVec
    (S : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ) (i j : Fin 2) (n : ℕ) :
    smallPolySys S i j n = ((extractParityMat ℝ i j n).map C) *ᵥ bigPolyVec S i j n := by
  have hm : ((extractParityMat ℝ i j n).map (C (σ := Fin 2))) =
      extractParityMat (MvPolynomial (Fin 2) ℝ) i j n := by simp
  rw [bigPolyVec_def, Matrix.mulVec_mulVec, hm, extractParityMat_mul_transpose, Matrix.one_mulVec]

private lemma mops_sub_mem {S : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    (hS : IsBivariateMonicPS S) {d N : ℕ} (hd : d + 1 = N) (r : Fin (N + 1)) :
    S N r - bivariateXVec ℝ N r ∈ restrictTotalDegree (Fin 2) ℝ d := by
  subst hd
  exact hS.sub_mem_restrictTotalDegree d r

/-- Section 3 Lemma (lines 451–457): for every `i, j : Fin 2`, `smallPolySys S i j` is a
bivariate monic polynomial system whenever `S` is a bivariate monic PS. -/
theorem isBivariateMonicPS_smallPolySys
    {S : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ} (hS : IsBivariateMonicPS S)
    (i j : Fin 2) : IsBivariateMonicPS (smallPolySys S i j) := by
  refine ⟨?_, fun m h ↦ ?_⟩
  · fin_cases i <;> fin_cases j
    · simp [smallPolySys_apply, isBivariateMonicPS_zero hS]
    · exact extractParityPoly_even_odd_eq_one_of_sub_mem
        (by simpa using hS.sub_mem_restrictTotalDegree 0 ⟨1, by omega⟩)
    · exact extractParityPoly_odd_even_eq_one_of_sub_mem
        (by simpa using hS.sub_mem_restrictTotalDegree 0 ⟨0, by omega⟩)
    · exact extractParityPoly_odd_odd_eq_one_of_sub_mem
        (by simpa using hS.sub_mem_restrictTotalDegree 1 ⟨1, by omega⟩)
  · fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one]
    · exact sub_bivariateXVec_mem_restrictTotalDegree_of_even_even m h
        (mops_sub_mem hS (by omega) ⟨2 * h.1, by omega⟩)
    · exact sub_bivariateXVec_mem_restrictTotalDegree_of_even_odd m h
        (mops_sub_mem hS (by omega) ⟨2 * h.1 + 1, by omega⟩)
    · exact sub_bivariateXVec_mem_restrictTotalDegree_of_odd_even m h
        (mops_sub_mem hS (by omega) ⟨2 * h.1, by omega⟩)
    · exact sub_bivariateXVec_mem_restrictTotalDegree_of_odd_odd m h
        (mops_sub_mem hS (by omega) ⟨2 * h.1 + 1, by omega⟩)

/-- Degree-`0` case of Lemma  (`\eqref{S-P-R1}` at `n = 0`):
`S 0 = quadSubst (P_0^{(0,0)})`. -/
theorem symmMOPS_zero_eq_bigPolyVec
    {S : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ} (hS : IsXYSymmetricMonicPS S) :
    S 0 = fun r ↦ quadSubst (bigPolyVec S 0 0 0 r) := by
  funext r
  rw [Fin.eq_zero r, isBivariateMonicPS_zero hS.1]
  have hb : bigPolyVec S 0 0 0 0 = smallPolySys S 0 0 0 0 := by
    simpa using bigPolyVec_apply_two_mul_add S 0 0 0 0
  rw [hb, smallPolySys_apply]
  simp [isBivariateMonicPS_zero hS.1]

/-- Even-degree case of Lemma  (`\eqref{S-P-R1}` at `n = m + 1`):
`S_{2(m+1)}(x, y) = P_{m+1}^{(0,0)}(x^2, y^2) + x y P_m^{(1,1)}(x^2, y^2)`. -/
theorem symmMOPS_even_succ_eq_bigPolyVec
    {S : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ} (hS : IsXYSymmetricMonicPS S)
    (m : ℕ) :
    S (2 * (m + 1)) =
      (fun r ↦ quadSubst (bigPolyVec S 0 0 (m + 1) r)) +
        (fun r ↦ X 0 * X 1 * quadSubst (bigPolyVec S 1 1 m r)) := by
  funext r
  rw [Pi.add_apply]
  have hxy := eq_X_pow_mul_quadSubst_extractParityPoly_of_isXYSymmetric
    (hS.2 (2 * (m + 1)) r).1 (hS.2 (2 * (m + 1)) r).2
  rcases Nat.mod_two_eq_zero_or_one r.1 with hpar | hpar
  · have hsub_par : (2 * (m + 1) - r.1) % 2 = 0 := by omega
    have hbig0 : bigPolyVec S 0 0 (m + 1) r =
        extractParityPoly 0 0 (S (2 * (m + 1)) r) := by
      rw [bigPolyVec_apply]; split_ifs with hcond
      · rw [smallPolySys_apply]; congr 2; ext; dsimp; omega
      · exact absurd (by simpa using hpar) hcond
    have hbig1 : bigPolyVec S 1 1 m r = 0 :=
      bigPolyVec_apply_of_mod_ne S 1 1 m (by simp; omega)
    rw [hbig0, hbig1, quadSubst_zero, mul_zero, add_zero]
    simpa [hsub_par, hpar] using hxy
  · have hsub_par : (2 * (m + 1) - r.1) % 2 = 1 := by omega
    have hbig0 : bigPolyVec S 0 0 (m + 1) r = 0 :=
      bigPolyVec_apply_of_mod_ne S 0 0 (m + 1) (by simp; omega)
    have hbig1 : bigPolyVec S 1 1 m r =
        extractParityPoly 1 1 (S (2 * (m + 1)) r) := by
      rw [bigPolyVec_apply]; split_ifs with hcond
      · rw [smallPolySys_apply]
        have heq1 : 2 * m + (1 : Fin 2).1 + (1 : Fin 2).1 = 2 * (m + 1) := by simp; omega
        have heq2 : (⟨2 * (r.1 / 2) + (1 : Fin 2).1, by omega⟩ :
            Fin (2 * m + (1 : Fin 2).1 + (1 : Fin 2).1 + 1)) =
            r.cast (by omega) := by ext; dsimp; omega
        rw [heq2]; congr 1
      · exact absurd (by simpa using hpar) hcond
    rw [hbig0, hbig1, quadSubst_zero, zero_add]
    simpa [hsub_par, hpar] using hxy

/-- Odd-degree case of Lemma  (`\eqref{S-P-R2}` at `n`):
`S_{2n+1}(x, y) = x P_n^{(1,0)}(x^2, y^2) + y P_n^{(0,1)}(x^2, y^2)`. -/
theorem symmMOPS_odd_eq_bigPolyVec
    {S : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ} (hS : IsXYSymmetricMonicPS S)
    (n : ℕ) :
    S (2 * n + 1) =
      (fun r ↦ X 0 * quadSubst (bigPolyVec S 1 0 n r)) +
        (fun r ↦ X 1 * quadSubst (bigPolyVec S 0 1 n r)) := by
  funext r
  rw [Pi.add_apply]
  have hxy := eq_X_pow_mul_quadSubst_extractParityPoly_of_isXYSymmetric
    (hS.2 (2 * n + 1) r).1 (hS.2 (2 * n + 1) r).2
  rcases Nat.mod_two_eq_zero_or_one r.1 with hpar | hpar
  · have hsub_par : (2 * n + 1 - r.1) % 2 = 1 := by omega
    have hbig10 : bigPolyVec S 1 0 n r =
        extractParityPoly 1 0 (S (2 * n + 1) r) := by
      rw [bigPolyVec_apply]; split_ifs with hcond
      · rw [smallPolySys_apply]; congr 2; ext; dsimp; omega
      · exact absurd (by simpa using hpar) hcond
    have hbig01 : bigPolyVec S 0 1 n r = 0 :=
      bigPolyVec_apply_of_mod_ne S 0 1 n (by simp; omega)
    rw [hbig10, hbig01, quadSubst_zero, mul_zero, add_zero]
    simpa [hsub_par, hpar] using hxy
  · have hsub_par : (2 * n + 1 - r.1) % 2 = 0 := by omega
    have hbig10 : bigPolyVec S 1 0 n r = 0 :=
      bigPolyVec_apply_of_mod_ne S 1 0 n (by simp; omega)
    have hbig01 : bigPolyVec S 0 1 n r =
        extractParityPoly 0 1 (S (2 * n + 1) r) := by
      rw [bigPolyVec_apply]; split_ifs with hcond
      · rw [smallPolySys_apply]; congr 2; ext; dsimp; omega
      · exact absurd (by simpa using hpar) hcond
    rw [hbig10, hbig01, quadSubst_zero, mul_zero, zero_add]
    simpa [hsub_par, hpar] using hxy

/-- Uniqueness of the even-degree decomposition `\eqref{S-P-R1}`: any two systems `Q00, Q11`
satisfying `S_{2(m+1)} = Q00(x^2, y^2) + x y Q11(x^2, y^2)` must equal
`smallPolySys S 0 0 (m + 1)` and `smallPolySys S 1 1 m`. -/
theorem smallPolySys_unique_of_even_succ
    (S : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ) (m : ℕ)
    (Q00 : Fin (m + 2) → MvPolynomial (Fin 2) ℝ)
    (Q11 : Fin (m + 1) → MvPolynomial (Fin 2) ℝ)
    (heq : S (2 * (m + 1)) =
      (fun r ↦ quadSubst ((((extractParityMat ℝ 0 0 (m + 1)).map C)ᵀ *ᵥ Q00) r)) +
        (fun r ↦ X 0 * X 1 * quadSubst ((((extractParityMat ℝ 1 1 m).map C)ᵀ *ᵥ Q11) r))) :
    Q00 = smallPolySys S 0 0 (m + 1) ∧ Q11 = smallPolySys S 1 1 m := by
  have htr00 : ((extractParityMat ℝ 0 0 (m + 1)).map (C (σ := Fin 2)))ᵀ =
      (extractParityMat (MvPolynomial (Fin 2) ℝ) 0 0 (m + 1))ᵀ := by ext a b; simp
  have htr11 : ((extractParityMat ℝ 1 1 m).map (C (σ := Fin 2)))ᵀ =
      (extractParityMat (MvPolynomial (Fin 2) ℝ) 1 1 m)ᵀ := by ext a b; simp
  refine ⟨funext fun h ↦ ?_, funext fun h ↦ ?_⟩
  · have hr := congrFun heq ⟨2 * h.1, by omega⟩
    rw [Pi.add_apply, htr00, transpose_extractParityMat_mulVec_apply,
      htr11, transpose_extractParityMat_mulVec_apply] at hr
    dsimp at hr
    split_ifs at hr with h1 h2
    · omega
    · have hex := congrArg (extractParityPoly 0 0) hr
      simpa [smallPolySys_apply] using hex.symm
    · omega
    · omega
  · have hr := congrFun heq ⟨2 * h.1 + 1, by omega⟩
    rw [Pi.add_apply, htr00, transpose_extractParityMat_mulVec_apply,
      htr11, transpose_extractParityMat_mulVec_apply] at hr
    dsimp at hr
    split_ifs at hr
    · omega
    · omega
    · have hex := congrArg (extractParityPoly 1 1) hr
      have hfin_h : (⟨(2 * h.1 + 1) / 2, by omega⟩ : Fin (m + 1)) = h := by ext; dsimp; omega
      rw [hfin_h] at hex
      have h00 : extractParityPoly 1 1
          (quadSubst (0 : MvPolynomial (Fin 2) ℝ) + X 0 * X 1 * quadSubst (Q11 h)) = Q11 h := by
        rw [quadSubst_zero, zero_add]
        simpa using extractParityPoly_X_pow_mul_quadSubst 1 1 1 1 (Q11 h)
      rw [h00] at hex
      have heq1 : 2 * m + (1 : Fin 2).1 + (1 : Fin 2).1 = 2 * (m + 1) := by simp; omega
      have hrhs : extractParityPoly 1 1 (S (2 * (m + 1)) ⟨2 * h.1 + 1, by omega⟩) =
          smallPolySys S 1 1 m h := by
        rw [smallPolySys_apply]
        have hfin : (⟨2 * h.1 + 1, by omega⟩ : Fin (2 * (m + 1) + 1)) =
            (⟨2 * h.1 + (1 : Fin 2).1, by omega⟩ :
              Fin (2 * m + (1 : Fin 2).1 + (1 : Fin 2).1 + 1)).cast (by omega) := by ext; simp
        rw [hfin]; congr 1
      exact hex.symm.trans hrhs
    · omega

/-- Uniqueness of the odd-degree decomposition `\eqref{S-P-R2}`: any two systems `Q10, Q01`
satisfying `S_{2n+1} = x Q10(x^2, y^2) + y Q01(x^2, y^2)` must equal
`smallPolySys S 1 0 n` and `smallPolySys S 0 1 n`. -/
theorem smallPolySys_unique_of_odd
    (S : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ) (n : ℕ)
    (Q10 : Fin (n + 1) → MvPolynomial (Fin 2) ℝ)
    (Q01 : Fin (n + 1) → MvPolynomial (Fin 2) ℝ)
    (heq : S (2 * n + 1) =
      (fun r ↦ X 0 * quadSubst ((((extractParityMat ℝ 1 0 n).map C)ᵀ *ᵥ Q10) r)) +
        (fun r ↦ X 1 * quadSubst ((((extractParityMat ℝ 0 1 n).map C)ᵀ *ᵥ Q01) r))) :
    Q10 = smallPolySys S 1 0 n ∧ Q01 = smallPolySys S 0 1 n := by
  have htr10 : ((extractParityMat ℝ 1 0 n).map (C (σ := Fin 2)))ᵀ =
      (extractParityMat (MvPolynomial (Fin 2) ℝ) 1 0 n)ᵀ := by ext a b; simp
  have htr01 : ((extractParityMat ℝ 0 1 n).map (C (σ := Fin 2)))ᵀ =
      (extractParityMat (MvPolynomial (Fin 2) ℝ) 0 1 n)ᵀ := by ext a b; simp
  refine ⟨funext fun h ↦ ?_, funext fun h ↦ ?_⟩
  · have hr := congrFun heq ⟨2 * h.1, by omega⟩
    rw [Pi.add_apply, htr10, transpose_extractParityMat_mulVec_apply,
      htr01, transpose_extractParityMat_mulVec_apply] at hr
    dsimp at hr
    split_ifs at hr with h1 h2
    · omega
    · have hex := congrArg (extractParityPoly 1 0) hr
      have hfin_h : (⟨(2 * h.1) / 2, by omega⟩ : Fin (n + 1)) = h := by ext; dsimp; omega
      rw [hfin_h] at hex
      have h10 : extractParityPoly 1 0
          (X 0 * quadSubst (Q10 h) + X 1 * quadSubst (0 : MvPolynomial (Fin 2) ℝ)) = Q10 h := by
        rw [quadSubst_zero, mul_zero, add_zero]
        simpa using extractParityPoly_X_pow_mul_quadSubst 1 0 1 0 (Q10 h)
      rw [h10] at hex
      simpa [smallPolySys_apply] using hex.symm
    · omega
    · omega
  · have hr := congrFun heq ⟨2 * h.1 + 1, by omega⟩
    rw [Pi.add_apply, htr10, transpose_extractParityMat_mulVec_apply,
      htr01, transpose_extractParityMat_mulVec_apply] at hr
    dsimp at hr
    split_ifs at hr
    · omega
    · omega
    · have hex := congrArg (extractParityPoly 0 1) hr
      have hfin_h : (⟨(2 * h.1 + 1) / 2, by omega⟩ : Fin (n + 1)) = h := by ext; dsimp; omega
      rw [hfin_h] at hex
      have h01 : extractParityPoly 0 1
          (X 0 * quadSubst (0 : MvPolynomial (Fin 2) ℝ) + X 1 * quadSubst (Q01 h)) = Q01 h := by
        rw [quadSubst_zero, mul_zero, zero_add]
        simpa using extractParityPoly_X_pow_mul_quadSubst 0 1 0 1 (Q01 h)
      rw [h01] at hex
      simpa [smallPolySys_apply] using hex.symm
    · omega

end BigAndSmallSystems

end Papers.arxiv_2202_09575
