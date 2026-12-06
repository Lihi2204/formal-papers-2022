module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: W. T. Gowers, Thomas Karam,
   "Equidistribution of high-rank polynomials with variables restricted to subsets of
   $\mathbb{F}_p$", arXiv:2209.04932, https://arxiv.org/abs/2209.04932. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_04932.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.ZMod.Basic

/-!
# Box-Norm, Fourier, and Multi-Coordinate Decoupling Inequalities

One-coordinate box-norm decoupling, discrete Fourier reduction from arbitrary combinations $f_0 +
F \circ (f_1, \dots, f_k)$ to linear combinations $f_0 + \sum_i a_i f_i$, and $d$-coordinate
decoupling for arbitrary functions $f : \prod_{i=1}^d W_i \to \mathbb{Z}/p\mathbb{Z}$ for Gowers
and Karam, *Equidistribution of high-rank polynomials with variables restricted to subsets of
$\mathbb{F}_p$* (`arXiv:2209.04932`).

## Main declarations

- One-coordinate box-norm decoupling: `norm_expect_pow_four_le_boxNormFourth`,
  `norm_expect_le_boxNorm`.
- Fourier reduction to linear combinations: `norm_biasPMF_add_comp_le_sum`,
  `norm_biasPMF_add_comp_le_of_ne_zero`, `norm_biasPMF_add_comp_le`,
  `exists_linearComb_biasPMF_ge`, `norm_biasSet_add_comp_le`, `exists_linearComb_biasSet_ge`.
- Multi-coordinate decoupling for arbitrary functions: `signCount`, `im_decouple_charOf_eq_zero`,
  `re_decouple_charOf_nonneg`, `norm_expect_charOf_pow_le_decouple`.

## Source correspondence

Source file: `main.tex` (`arXiv:2209.04932`):
- Lemma `\label{Decoupling for one coordinate}`: `norm_expect_pow_four_le_boxNormFourth`,
  `norm_expect_le_boxNorm`.
- Lemma `\label{Reduction to one function}`: `norm_biasPMF_add_comp_le`,
  `exists_linearComb_biasPMF_ge`, `exists_linearComb_biasSet_ge`.
- Proposition `\label{Decoupling for an arbitrary function}`: `signCount`,
  `norm_expect_charOf_pow_le_decouple`.

## Formalization notes

None.
-/

public section

open scoped BigOperators ENNReal Pointwise

namespace Papers.arxiv_2209_04932

/-! ### Weighted Cauchy–Schwarz and one-coordinate decoupling -/

section OneCoordDecoupling

private lemma sq_sum_mul_le {α : Type*} [Fintype α] {w : α → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hsum : ∑ x : α, w x = 1) (a : α → ℝ) :
    (∑ x : α, w x * a x) ^ 2 ≤ ∑ x : α, w x * a x ^ 2 := by
  let μ : ℝ := ∑ x : α, w x * a x
  have hnonneg : 0 ≤ ∑ x : α, w x * (a x - μ) ^ 2 :=
    Finset.sum_nonneg fun x _ ↦ mul_nonneg (hw x) (sq_nonneg _)
  have hexpand : ∑ x : α, w x * (a x - μ) ^ 2 = (∑ x : α, w x * a x ^ 2) - μ ^ 2 := by
    have hpt : ∀ x : α, w x * (a x - μ) ^ 2 =
        w x * a x ^ 2 - 2 * μ * (w x * a x) + μ ^ 2 * w x := fun x ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsum]
    change (∑ x : α, w x * a x ^ 2) - 2 * μ * μ + μ ^ 2 * 1 = (∑ x : α, w x * a x ^ 2) - μ ^ 2
    ring
  linarith

lemma pow_two_pow_sum_mul_le {α : Type*} [Fintype α] {w : α → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hsum : ∑ x : α, w x = 1) {a : α → ℝ} (ha : ∀ x, 0 ≤ a x) (k : ℕ) :
    (∑ x : α, w x * a x) ^ (2 ^ k) ≤ ∑ x : α, w x * a x ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hnonneg : 0 ≤ ∑ x : α, w x * a x :=
      Finset.sum_nonneg fun x _ ↦ mul_nonneg (hw x) (ha x)
    rw [pow_succ, pow_mul]
    exact ((pow_le_pow_left₀ (pow_nonneg hnonneg _) ih 2).trans (sq_sum_mul_le hw hsum _)).trans_eq
      (Finset.sum_congr rfl fun x _ ↦ by rw [← pow_mul])

private lemma norm_sq_sum_mul_le_sum_normSq {α : Type*} [Fintype α] {w : α → ℝ}
    (hw : ∀ x, 0 ≤ w x) (hsum : ∑ x : α, w x = 1) (g : α → ℂ) :
    ‖∑ x : α, (w x : ℂ) * g x‖ ^ 2 ≤ ∑ x : α, w x * Complex.normSq (g x) := by
  have htri : ‖∑ x : α, (w x : ℂ) * g x‖ ≤ ∑ x : α, w x * ‖g x‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun x _ ↦ ?_))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw x)]
  exact ((pow_le_pow_left₀ (norm_nonneg _) htri 2).trans (sq_sum_mul_le hw hsum _)).trans_eq
    (Finset.sum_congr rfl fun x _ ↦ by rw [Complex.normSq_eq_norm_sq])

/-- Fourth-power form of one-coordinate decoupling: the fourth power of the modulus of a product
expectation is bounded above by `(boxNormFourth D₁ D₂ f).re`. -/
theorem norm_expect_pow_four_le_boxNormFourth {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    (D₁ : PMF W₁) (D₂ : PMF W₂) (f : W₁ × W₂ → ℂ) :
    ‖∑ x₁ : W₁, ∑ x₂ : W₂,
        ((D₁ x₁).toReal : ℂ) * ((D₂ x₂).toReal : ℂ) * f (x₁, x₂)‖ ^ 4 ≤
      (boxNormFourth D₁ D₂ f).re := by
  let E : ℂ := ∑ x₁ : W₁, ∑ x₂ : W₂,
    ((D₁ x₁).toReal : ℂ) * ((D₂ x₂).toReal : ℂ) * f (x₁, x₂)
  have hcs1 : ‖E‖ ^ 2 ≤ ∑ x₁ : W₁, (D₁ x₁).toReal *
      Complex.normSq (∑ x₂ : W₂, ((D₂ x₂).toReal : ℂ) * f (x₁, x₂)) := by
    have hE : E = ∑ x₁ : W₁, ((D₁ x₁).toReal : ℂ) *
        (∑ x₂ : W₂, ((D₂ x₂).toReal : ℂ) * f (x₁, x₂)) := by
      dsimp only [E]; simp_rw [Finset.mul_sum, mul_assoc]
    rw [hE]
    exact norm_sq_sum_mul_le_sum_normSq (fun _ ↦ ENNReal.toReal_nonneg)
      (sum_pmf_toReal_eq_one D₁) _
  let M : ℂ := ∑ p : W₂ × W₂, (((D₂ p.1).toReal * (D₂ p.2).toReal : ℝ) : ℂ) *
    (∑ x₁ : W₁, ((D₁ x₁).toReal : ℂ) * (f (x₁, p.1) * starRingEnd ℂ (f (x₁, p.2))))
  have hre : ∑ x₁ : W₁, (D₁ x₁).toReal *
      Complex.normSq (∑ x₂ : W₂, ((D₂ x₂).toReal : ℂ) * f (x₁, x₂)) = M.re := by
    have hZ : (∑ x₁ : W₁, (((D₁ x₁).toReal *
        Complex.normSq (∑ x₂ : W₂, ((D₂ x₂).toReal : ℂ) * f (x₁, x₂)) : ℝ) : ℂ)) = M := by
      dsimp only [M]; rw [Fintype.sum_prod_type]
      calc
        (∑ x₁ : W₁, (((D₁ x₁).toReal *
            Complex.normSq (∑ x₂ : W₂, ((D₂ x₂).toReal : ℂ) * f (x₁, x₂)) : ℝ) : ℂ))
          = ∑ x₁ : W₁, ∑ x₂ : W₂, ∑ x₂' : W₂,
              ((D₁ x₁).toReal : ℂ) * ((D₂ x₂).toReal : ℂ) * ((D₂ x₂').toReal : ℂ) *
                (f (x₁, x₂) * starRingEnd ℂ (f (x₁, x₂'))) := by
            refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
            rw [Complex.ofReal_mul, ← Complex.mul_conj, map_sum, Finset.sum_mul]
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x₂ _ ↦ Finset.sum_congr rfl fun x₂' _ ↦ ?_
            simp only [map_mul, Complex.conj_ofReal]; ring
        _ = _ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x₂' _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun x₁ _ ↦ by rw [Complex.ofReal_mul]; ring
    simpa only [Complex.re_sum, Complex.ofReal_re] using congrArg Complex.re hZ
  have hleM : ‖E‖ ^ 2 ≤ ‖M‖ := (hcs1.trans_eq hre).trans (Complex.re_le_norm M)
  have hw2 : ∀ p : W₂ × W₂, 0 ≤ (D₂ p.1).toReal * (D₂ p.2).toReal :=
    fun _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hsum2 : ∑ p : W₂ × W₂, (D₂ p.1).toReal * (D₂ p.2).toReal = 1 := by
    rw [Fintype.sum_prod_type]
    dsimp only
    rw [← Finset.sum_mul_sum, sum_pmf_toReal_eq_one, one_mul]
  calc
    ‖E‖ ^ 4 = (‖E‖ ^ 2) ^ 2 := by ring
    _ ≤ ‖M‖ ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hleM 2
    _ ≤ ∑ p : W₂ × W₂, (D₂ p.1).toReal * (D₂ p.2).toReal *
          Complex.normSq (∑ x₁ : W₁, ((D₁ x₁).toReal : ℂ) *
            (f (x₁, p.1) * starRingEnd ℂ (f (x₁, p.2)))) :=
        norm_sq_sum_mul_le_sum_normSq hw2 hsum2 _
    _ = (boxNormFourth D₁ D₂ f).re := by
        rw [Fintype.sum_prod_type, boxNormFourth_eq_sum_normSq]
        simp only [Complex.re_sum, Complex.ofReal_re]

/-- One-coordinate decoupling inequality: $|\mathbb{E}_{U_1, U_2} f(U_1, U_2)| \le \|f\|_\square$.
-/
theorem norm_expect_le_boxNorm {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    (D₁ : PMF W₁) (D₂ : PMF W₂) (f : W₁ × W₂ → ℂ) :
    ‖∑ x₁ : W₁, ∑ x₂ : W₂,
        ((D₁ x₁).toReal : ℂ) * ((D₂ x₂).toReal : ℂ) * f (x₁, x₂)‖ ≤
      boxNorm D₁ D₂ f := by
  refine le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (boxNorm_nonneg D₁ D₂ f) ?_
  rw [boxNorm_pow_four]
  exact norm_expect_pow_four_le_boxNormFourth D₁ D₂ f

end OneCoordDecoupling

/-! ### Fourier reduction to linear combinations -/

section ReductionToOneFunction

private lemma sum_charOf_sub_pi_eq_ite {p k : ℕ} [Fact p.Prime] {t : ZMod p} (ht : t ≠ 0)
    (u v : Fin k → ZMod p) :
    ∑ a : Fin k → ZMod p, charOf p t (∑ i : Fin k, a i * (u i - v i)) =
      if u = v then (p : ℂ) ^ k else 0 := by
  simp_rw [charOf_sum]
  rw [(Fintype.prod_sum fun (i : Fin k) (c : ZMod p) ↦ charOf p t (c * (u i - v i))).symm]
  have hcoord : ∀ i : Fin k, (∑ c : ZMod p, charOf p t (c * (u i - v i))) =
      if u i = v i then (p : ℂ) else 0 := fun i ↦ by
    simp_rw [mul_comm _ (u i - v i), sum_charOf_mul_eq_ite]
    have hiff : t * (u i - v i) = 0 ↔ u i = v i := by
      rw [mul_eq_zero, or_iff_right ht, sub_eq_zero]
    simp [hiff]
  simp_rw [hcoord]
  by_cases huv : u = v
  · subst huv; simp
  · rw [ite_eq_right huv]
    obtain ⟨i, hi⟩ : ∃ i : Fin k, u i ≠ v i := by
      by_contra hall; push Not at hall; exact huv (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

private lemma norm_sum_charOf_add_comp_le {p k : ℕ} [Fact p.Prime] {Ω : Type*}
    (A : Finset Ω) (w : Ω → ℂ) {t : ZMod p} (ht : t ≠ 0)
    (f₀ : Ω → ZMod p) (f : Fin k → Ω → ZMod p) (F : (Fin k → ZMod p) → ZMod p) :
    ‖∑ x ∈ A, w x * charOf p t (f₀ x + F (fun i ↦ f i x))‖ ≤
      ∑ a : Fin k → ZMod p, ‖∑ x ∈ A, w x * charOf p t (f₀ x + ∑ i, a i * f i x)‖ := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hpk0 : ((p : ℂ) ^ k) ≠ 0 := pow_ne_zero k hp0
  let φhat : (Fin k → ZMod p) → ℂ := fun a ↦
    ((p : ℂ) ^ k)⁻¹ * ∑ v : Fin k → ZMod p,
      charOf p t (F v) * charOf p t (-∑ i : Fin k, a i * v i)
  have hinv : ∀ u : Fin k → ZMod p,
      charOf p t (F u) = ∑ a : Fin k → ZMod p, φhat a * charOf p t (∑ i : Fin k, a i * u i) := by
    intro u
    have hsum : ∑ a : Fin k → ZMod p, φhat a * charOf p t (∑ i : Fin k, a i * u i) =
        ((p : ℂ) ^ k)⁻¹ * ∑ v : Fin k → ZMod p, ∑ a : Fin k → ZMod p,
          charOf p t (F v) *
            (charOf p t (-∑ i : Fin k, a i * v i) * charOf p t (∑ i : Fin k, a i * u i)) := by
      dsimp only [φhat]
      simp_rw [mul_assoc, ← Finset.mul_sum]
      congr 1
      simp_rw [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hsum]
    have hinner : ∀ v : Fin k → ZMod p,
        (∑ a : Fin k → ZMod p, charOf p t (F v) *
          (charOf p t (-∑ i : Fin k, a i * v i) * charOf p t (∑ i : Fin k, a i * u i))) =
        charOf p t (F v) * if u = v then (p : ℂ) ^ k else 0 := fun v ↦ by
      rw [← Finset.mul_sum]; congr 1
      refine (Finset.sum_congr rfl fun a _ ↦ ?_).trans (sum_charOf_sub_pi_eq_ite ht u v)
      rw [← AddChar.map_add_eq_mul]; congr 1
      rw [← sub_eq_neg_add, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    simp_rw [hinner]
    rw [Finset.mul_sum, Finset.sum_eq_single u]
    · simp only [↓reduceIte]
      rw [mul_left_comm, inv_mul_cancel₀ hpk0, mul_one]
    · intro v _ hvu
      simp [ite_eq_right (Ne.symm hvu)]
    · intro hu; exact False.elim (hu (Finset.mem_univ u))
  have hnorm_hat : ∀ a : Fin k → ZMod p, ‖φhat a‖ ≤ 1 := fun a ↦ by
    dsimp only [φhat]; rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
    calc
      ((p : ℝ) ^ k)⁻¹ * ‖∑ v : Fin k → ZMod p,
          charOf p t (F v) * charOf p t (-∑ i : Fin k, a i * v i)‖
        ≤ ((p : ℝ) ^ k)⁻¹ * ∑ v : Fin k → ZMod p,
            ‖charOf p t (F v) * charOf p t (-∑ i : Fin k, a i * v i)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _)
            (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg p) k))
      _ = ((p : ℝ) ^ k)⁻¹ * ((p : ℝ) ^ k) := by
          congr 1; simp_rw [norm_mul, norm_charOf, mul_one]; simp [ZMod.card]
      _ = 1 := inv_mul_cancel₀ (pow_ne_zero k (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))
  have hdecomp : (∑ x ∈ A, w x * charOf p t (f₀ x + F (fun i ↦ f i x))) =
      ∑ a : Fin k → ZMod p, φhat a * (∑ x ∈ A, w x * charOf p t (f₀ x + ∑ i, a i * f i x)) := by
    calc
      ∑ x ∈ A, w x * charOf p t (f₀ x + F (fun i ↦ f i x))
        = ∑ x ∈ A, ∑ a : Fin k → ZMod p,
            φhat a * (w x * charOf p t (f₀ x + ∑ i, a i * f i x)) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [AddChar.map_add_eq_mul, hinv (fun i ↦ f i x), Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ ↦ by rw [AddChar.map_add_eq_mul]; ring
      _ = _ := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hdecomp]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hnorm_hat a)

private lemma sum_const_inv_pow_mul {p k : ℕ} [Fact p.Prime] (ε : ℝ) :
    (∑ _a : Fin k → ZMod p, ((p : ℝ) ^ k)⁻¹ * ε) = ε := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow]
  rw [← mul_assoc, mul_inv_cancel₀
    (pow_ne_zero k (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)), one_mul]

/-- Discrete Fourier bound on `biasPMF` for $f_0 + F \circ (f_1, \dots, f_k)$ in terms of linear
combinations $f_0 + \sum_i a_i f_i$ at a fixed nonzero frequency $t$. -/
theorem norm_biasPMF_add_comp_le_sum {p n k : ℕ} [Fact p.Prime] (D : PMF (ZMod p))
    (f₀ : (Fin n → ZMod p) → ZMod p) (f : Fin k → (Fin n → ZMod p) → ZMod p)
    (F : (Fin k → ZMod p) → ZMod p) {t : ZMod p} (ht : t ≠ 0) :
    ‖biasPMF t D (fun x ↦ f₀ x + F (fun i ↦ f i x))‖ ≤
      ∑ a : Fin k → ZMod p, ‖biasPMF t D (fun x ↦ f₀ x + ∑ i, a i * f i x)‖ := by
  rw [biasPMF_def]
  refine (norm_sum_charOf_add_comp_le _ _ ht f₀ f F).trans_eq ?_
  exact Finset.sum_congr rfl fun a _ ↦ (congrArg Norm.norm (biasPMF_def t D _)).symm

/-- Pointwise-in-$t$ form of Fourier reduction to one function for `biasPMF`. -/
theorem norm_biasPMF_add_comp_le_of_ne_zero {p n k : ℕ} [Fact p.Prime] (D : PMF (ZMod p))
    (f₀ : (Fin n → ZMod p) → ZMod p) (f : Fin k → (Fin n → ZMod p) → ZMod p)
    (F : (Fin k → ZMod p) → ZMod p) {t : ZMod p} (ht : t ≠ 0) {ε : ℝ}
    (h : ∀ a : Fin k → ZMod p,
      ‖biasPMF t D (fun x ↦ f₀ x + ∑ i, a i * f i x)‖ ≤ ((p : ℝ) ^ k)⁻¹ * ε) :
    ‖biasPMF t D (fun x ↦ f₀ x + F (fun i ↦ f i x))‖ ≤ ε :=
  (norm_biasPMF_add_comp_le_sum D f₀ f F ht).trans
    ((Finset.sum_le_sum fun a _ ↦ h a).trans_eq (sum_const_inv_pow_mul ε))

/-- Reduction to one function: if every linear combination $f_0 + \sum_{i=1}^k a_i f_i$ has
$t$-bias under $D^n$ of modulus at most $p^{-k} \varepsilon$ for all nonzero $t$, then
$f_0 + F \circ (f_1, \dots, f_k)$ has $t$-bias of modulus at most $\varepsilon$ for all nonzero
$t$. -/
theorem norm_biasPMF_add_comp_le {p n k : ℕ} [Fact p.Prime] (D : PMF (ZMod p))
    (f₀ : (Fin n → ZMod p) → ZMod p) (f : Fin k → (Fin n → ZMod p) → ZMod p)
    (F : (Fin k → ZMod p) → ZMod p) {ε : ℝ}
    (h : ∀ t : ZMod p, t ≠ 0 → ∀ a : Fin k → ZMod p,
      ‖biasPMF t D (fun x ↦ f₀ x + ∑ i, a i * f i x)‖ ≤ ((p : ℝ) ^ k)⁻¹ * ε) :
    ∀ t : ZMod p, t ≠ 0 → ‖biasPMF t D (fun x ↦ f₀ x + F (fun i ↦ f i x))‖ ≤ ε :=
  fun t ht ↦ norm_biasPMF_add_comp_le_of_ne_zero D f₀ f F ht (h t ht)

/-- Contrapositive form of Fourier reduction for `biasPMF`: if $f_0 + F \circ (f_1, \dots, f_k)$
has $t$-bias of modulus at least $\varepsilon$ for $t \ne 0$, then some linear combination
$f_0 + \sum_i a_i f_i$ has $t$-bias of modulus at least $p^{-k} \varepsilon$. -/
theorem exists_linearComb_biasPMF_ge {p n k : ℕ} [Fact p.Prime] (D : PMF (ZMod p))
    (f₀ : (Fin n → ZMod p) → ZMod p) (f : Fin k → (Fin n → ZMod p) → ZMod p)
    (F : (Fin k → ZMod p) → ZMod p) {t : ZMod p} (ht : t ≠ 0) {ε : ℝ}
    (hε : ε ≤ ‖biasPMF t D (fun x ↦ f₀ x + F (fun i ↦ f i x))‖) :
    ∃ a : Fin k → ZMod p,
      ((p : ℝ) ^ k)⁻¹ * ε ≤ ‖biasPMF t D (fun x ↦ f₀ x + ∑ i, a i * f i x)‖ := by
  by_contra hlt; push Not at hlt
  have hsum_lt := (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun a _ ↦ hlt a).trans_eq
    (sum_const_inv_pow_mul (p := p) (k := k) ε)
  linarith [norm_biasPMF_add_comp_le_sum D f₀ f F ht]

private lemma norm_biasSet_add_comp_le_sum {p n k : ℕ} [Fact p.Prime] (S : Finset (ZMod p))
    (f₀ : (Fin n → ZMod p) → ZMod p) (f : Fin k → (Fin n → ZMod p) → ZMod p)
    (F : (Fin k → ZMod p) → ZMod p) {t : ZMod p} (ht : t ≠ 0) :
    ‖biasSet t S (fun x ↦ f₀ x + F (fun i ↦ f i x))‖ ≤
      ∑ a : Fin k → ZMod p, ‖biasSet t S (fun x ↦ f₀ x + ∑ i, a i * f i x)‖ := by
  rw [biasSet_def, Finset.mul_sum]
  refine (norm_sum_charOf_add_comp_le _ _ ht f₀ f F).trans_eq ?_
  exact Finset.sum_congr rfl fun a _ ↦ by rw [biasSet_def, Finset.mul_sum]

/-- Subset-bias form of Fourier reduction to one function. -/
theorem norm_biasSet_add_comp_le {p n k : ℕ} [Fact p.Prime] (S : Finset (ZMod p))
    (f₀ : (Fin n → ZMod p) → ZMod p) (f : Fin k → (Fin n → ZMod p) → ZMod p)
    (F : (Fin k → ZMod p) → ZMod p) {t : ZMod p} (ht : t ≠ 0) {ε : ℝ}
    (h : ∀ a : Fin k → ZMod p,
      ‖biasSet t S (fun x ↦ f₀ x + ∑ i, a i * f i x)‖ ≤ ((p : ℝ) ^ k)⁻¹ * ε) :
    ‖biasSet t S (fun x ↦ f₀ x + F (fun i ↦ f i x))‖ ≤ ε :=
  (norm_biasSet_add_comp_le_sum S f₀ f F ht).trans
    ((Finset.sum_le_sum fun a _ ↦ h a).trans_eq (sum_const_inv_pow_mul ε))

/-- Contrapositive form of Fourier reduction for `biasSet`: if $f_0 + F \circ (f_1, \dots, f_k)$
has $t$-bias on $S^n$ of modulus at least $\varepsilon$ for $t \ne 0$, then some linear combination
$f_0 + \sum_i a_i f_i$ has $t$-bias on $S^n$ of modulus at least $p^{-k} \varepsilon$. -/
theorem exists_linearComb_biasSet_ge {p n k : ℕ} [Fact p.Prime] (S : Finset (ZMod p))
    (f₀ : (Fin n → ZMod p) → ZMod p) (f : Fin k → (Fin n → ZMod p) → ZMod p)
    (F : (Fin k → ZMod p) → ZMod p) {t : ZMod p} (ht : t ≠ 0) {ε : ℝ}
    (hε : ε ≤ ‖biasSet t S (fun x ↦ f₀ x + F (fun i ↦ f i x))‖) :
    ∃ a : Fin k → ZMod p,
      ((p : ℝ) ^ k)⁻¹ * ε ≤ ‖biasSet t S (fun x ↦ f₀ x + ∑ i, a i * f i x)‖ := by
  by_contra hlt; push Not at hlt
  have hsum_lt := (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun a _ ↦ hlt a).trans_eq
    (sum_const_inv_pow_mul (p := p) (k := k) ε)
  linarith [norm_biasSet_add_comp_le_sum S f₀ f F ht]

end ReductionToOneFunction

/-! ### Multi-coordinate decoupling for arbitrary functions -/

section ArbitraryDecoupling

/-- Number of `true` coordinates in $\varepsilon \in \{0, 1\}^d$, corresponding to $N(\varepsilon)$
for $\varepsilon \in \{-1, 1\}^d$. -/
def signCount {d : ℕ} (ε : Fin d → Bool) : ℕ :=
  (Finset.univ.filter (fun i ↦ ε i = true)).card

lemma signCount_def {d : ℕ} (ε : Fin d → Bool) :
    signCount ε = (Finset.univ.filter (fun i ↦ ε i = true)).card := by rfl

@[simp] lemma signCount_const_false (d : ℕ) : signCount (fun _ : Fin d ↦ false) = 0 := by
  simp [signCount]

@[simp] lemma signCount_const_true (d : ℕ) : signCount (fun _ : Fin d ↦ true) = d := by
  simp [signCount]

@[simp] lemma signCount_cons_false {d : ℕ} (ε : Fin d → Bool) :
    signCount (Fin.cons false ε) = signCount ε := by
  rw [signCount, signCount, Fin.univ_succ, Finset.cons_eq_insert, Finset.filter_insert]
  simp [Finset.filter_map]

@[simp] lemma signCount_cons_true {d : ℕ} (ε : Fin d → Bool) :
    signCount (Fin.cons true ε) = signCount ε + 1 := by
  rw [signCount, signCount, Fin.univ_succ, Finset.cons_eq_insert, Finset.filter_insert]
  simp [Finset.filter_map, add_comm]

lemma neg_one_pow_signCount_eq_prod {R : Type*} [CommRing R] {d : ℕ} (ε : Fin d → Bool) :
    (-1 : R) ^ signCount ε = ∏ i : Fin d, (if ε i then (-1 : R) else 1) := by
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin d ↦ ε i = true)]
  have h1 : (∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ ε i = true),
      (if ε i then (-1 : R) else 1)) = (-1 : R) ^ signCount ε := by
    rw [Finset.prod_congr rfl fun i hi ↦ ite_eq_left (Finset.mem_filter.mp hi).2,
      Finset.prod_const, signCount]
  have h2 : (∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ ¬ ε i = true),
      (if ε i then (-1 : R) else 1)) = 1 := by
    rw [Finset.prod_congr rfl fun i hi ↦ ite_eq_right (Finset.mem_filter.mp hi).2,
      Finset.prod_const_one]
  rw [h1, h2, mul_one]

private lemma decouple_succ_eq_sum_normSq {p d : ℕ} [NeZero p] {W : Fin (d + 1) → Type*}
    [∀ i, Fintype (W i)] (D : ∀ i, PMF (W i)) (f : (∀ i, W i) → ZMod p) (t : ZMod p) :
    (∑ u₀ : ∀ i, W i, ∑ u₁ : ∀ i, W i,
        (∏ i, ((D i (u₀ i)).toReal : ℂ) * ((D i (u₁ i)).toReal : ℂ)) *
          charOf p t (∑ ε : Fin (d + 1) → Bool,
            (-1 : ZMod p) ^ signCount ε * f (fun i ↦ if ε i then u₁ i else u₀ i))) =
      ∑ v₀ : ∀ j : Fin d, W j.succ, ∑ v₁ : ∀ j : Fin d, W j.succ,
        ((((∏ j : Fin d, (D j.succ (v₀ j)).toReal * (D j.succ (v₁ j)).toReal) *
          Complex.normSq (∑ x : W 0, ((D 0 x).toReal : ℂ) *
            charOf p t (∑ ε' : Fin d → Bool, (-1 : ZMod p) ^ signCount ε' *
              f (Fin.cons x (fun j ↦ if ε' j then v₁ j else v₀ j))))) : ℝ) : ℂ) := by
  let H : W 0 → (∀ j : Fin d, W j.succ) → (∀ j : Fin d, W j.succ) → ZMod p :=
    fun x v₀ v₁ ↦ ∑ ε' : Fin d → Bool, (-1 : ZMod p) ^ signCount ε' *
      f (Fin.cons x (fun j ↦ if ε' j then v₁ j else v₀ j))
  have hexp : ∀ (x₀ x₁ : W 0) (v₀ v₁ : ∀ j : Fin d, W j.succ),
      (∑ ε : Fin (d + 1) → Bool, (-1 : ZMod p) ^ signCount ε *
        f (fun i ↦ if ε i then Fin.cons x₁ v₁ i else Fin.cons x₀ v₀ i)) =
      H x₀ v₀ v₁ - H x₁ v₀ v₁ := by
    intro x₀ x₁ v₀ v₁
    rw [← (Fin.consEquiv (fun _ : Fin (d + 1) ↦ Bool)).sum_comp, Fintype.sum_prod_type,
      Fintype.sum_bool]
    have hsel : ∀ (b : Bool) (ε' : Fin d → Bool),
        f (fun i ↦ if (Fin.consEquiv (fun _ : Fin (d + 1) ↦ Bool) (b, ε') i) = true
          then Fin.cons x₁ v₁ i else Fin.cons x₀ v₀ i) =
        f (Fin.cons (if b = true then x₁ else x₀) (fun j ↦ if ε' j then v₁ j else v₀ j)) := by
      intro b ε'; congr 1; ext i; refine Fin.cases ?_ ?_ i <;> simp
    simp_rw [hsel]
    simp only [Fin.consEquiv_apply, ↓reduceIte, signCount_cons_true, signCount_cons_false,
      pow_succ, mul_neg, mul_one, neg_mul, Finset.sum_neg_distrib]
    change -H x₁ v₀ v₁ + H x₀ v₀ v₁ = H x₀ v₀ v₁ - H x₁ v₀ v₁
    ring
  rw [← (Fin.consEquiv W).sum_comp, Fintype.sum_prod_type]
  simp_rw [← (Fin.consEquiv W).sum_comp, Fintype.sum_prod_type, Fin.consEquiv_apply,
    Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, hexp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v₀ _ ↦ ?_
  conv_lhs => arg 2; ext x₀; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v₁ _ ↦ ?_
  rw [Complex.ofReal_mul, Complex.ofReal_prod, ← Complex.mul_conj, map_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x₀ _ ↦ Finset.sum_congr rfl fun x₁ _ ↦ ?_
  have hchar : charOf p t (H x₀ v₀ v₁ - H x₁ v₀ v₁) =
      charOf p t (H x₀ v₀ v₁) * starRingEnd ℂ (charOf p t (H x₁ v₀ v₁)) := by
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul, star_charOf]
  rw [hchar]
  have hp : (∏ j : Fin d, (((D j.succ (v₀ j)).toReal * (D j.succ (v₁ j)).toReal : ℝ) : ℂ)) =
      ∏ j : Fin d, ((D j.succ (v₀ j)).toReal : ℂ) * ((D j.succ (v₁ j)).toReal : ℂ) :=
    Finset.prod_congr rfl fun _ _ ↦ Complex.ofReal_mul _ _
  rw [hp]; simp only [map_mul, Complex.conj_ofReal]; ring

/-- For $d \ge 1$, the multi-coordinate decoupling expectation has vanishing imaginary part. -/
theorem im_decouple_charOf_eq_zero {p d : ℕ} [NeZero p] (hd : 1 ≤ d) {W : Fin d → Type*}
    [∀ i, Fintype (W i)] (D : ∀ i, PMF (W i)) (f : (∀ i, W i) → ZMod p) (t : ZMod p) :
    (∑ u₀ : ∀ i, W i, ∑ u₁ : ∀ i, W i,
        (∏ i, ((D i (u₀ i)).toReal : ℂ) * ((D i (u₁ i)).toReal : ℂ)) *
          charOf p t (∑ ε : Fin d → Bool,
            (-1 : ZMod p) ^ signCount ε * f (fun i ↦ if ε i then u₁ i else u₀ i))).im = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [decouple_succ_eq_sum_normSq]
  simp only [Complex.im_sum, Complex.ofReal_im, Finset.sum_const_zero]

/-- For $d \ge 1$, the multi-coordinate decoupling expectation has nonnegative real part. -/
theorem re_decouple_charOf_nonneg {p d : ℕ} [NeZero p] (hd : 1 ≤ d) {W : Fin d → Type*}
    [∀ i, Fintype (W i)] (D : ∀ i, PMF (W i)) (f : (∀ i, W i) → ZMod p) (t : ZMod p) :
    0 ≤ (∑ u₀ : ∀ i, W i, ∑ u₁ : ∀ i, W i,
        (∏ i, ((D i (u₀ i)).toReal : ℂ) * ((D i (u₁ i)).toReal : ℂ)) *
          charOf p t (∑ ε : Fin d → Bool,
            (-1 : ZMod p) ^ signCount ε * f (fun i ↦ if ε i then u₁ i else u₀ i))).re := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [decouple_succ_eq_sum_normSq]; simp only [Complex.re_sum, Complex.ofReal_re]
  refine Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg ?_
    (Complex.normSq_nonneg _)
  exact Finset.prod_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

private lemma norm_expect_charOf_pow_le_decouple_succ {p m : ℕ} [NeZero p] :
    ∀ {W : Fin (m + 1) → Type*} [∀ i, Fintype (W i)] (D : ∀ i, PMF (W i))
      (f : (∀ i, W i) → ZMod p) (t : ZMod p),
      ‖∑ u : ∀ i, W i, (∏ i, ((D i (u i)).toReal : ℂ)) * charOf p t (f u)‖ ^ (2 ^ (m + 1)) ≤
        (∑ u₀ : ∀ i, W i, ∑ u₁ : ∀ i, W i,
          (∏ i, ((D i (u₀ i)).toReal : ℂ) * ((D i (u₁ i)).toReal : ℂ)) *
            charOf p t (∑ ε : Fin (m + 1) → Bool,
              (-1 : ZMod p) ^ signCount ε * f (fun i ↦ if ε i then u₁ i else u₀ i))).re := by
  induction m with
  | zero =>
    intro W _ D f t
    rw [decouple_succ_eq_sum_normSq]
    have hV : (Finset.univ : Finset (∀ j : Fin 0, W j.succ)) = {fun j ↦ j.elim0} := by
      ext v
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim _ _
    have hB : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext g
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim _ _
    rw [hV]
    simp only [Finset.sum_singleton, Finset.univ_eq_empty, Finset.prod_empty, one_mul,
      Complex.ofReal_re]
    have hlhs : (∑ u : ∀ i : Fin 1, W i, (∏ i, ((D i (u i)).toReal : ℂ)) * charOf p t (f u)) =
        ∑ x : W 0, ((D 0 x).toReal : ℂ) *
          charOf p t (∑ ε' : Fin 0 → Bool, (-1 : ZMod p) ^ signCount ε' *
            f (Fin.cons x (fun j ↦ if ε' j then j.elim0 else j.elim0))) := by
      rw [← (Fin.consEquiv W).sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [hV, Finset.sum_singleton, hB, Finset.sum_singleton]
      have hsc : signCount (Fin.elim0 : Fin 0 → Bool) = 0 := by simp [signCount]
      have hf0 : f (Fin.consEquiv W (x, fun j : Fin 0 ↦ j.elim0)) =
          f (Fin.cons x (fun j : Fin 0 ↦
            if ((Fin.elim0 : Fin 0 → Bool) j) then j.elim0 else j.elim0)) := by
        congr 1; ext i; refine Fin.cases rfl (fun j ↦ j.elim0) i
      rw [hsc, pow_zero, one_mul, Fin.prod_univ_one, ← hf0]; rfl
    rw [hlhs, pow_one, Complex.normSq_eq_norm_sq]
  | succ m ih =>
    intro W _ D f t
    let d' := m + 1
    let G : W 0 → ℂ := fun x ↦ ∑ v : ∀ j : Fin d', W j.succ,
      (∏ j : Fin d', ((D j.succ (v j)).toReal : ℂ)) * charOf p t (f (Fin.cons x v))
    have hlhs : (∑ u : ∀ i : Fin (d' + 1), W i,
        (∏ i, ((D i (u i)).toReal : ℂ)) * charOf p t (f u)) =
        ∑ x : W 0, ((D 0 x).toReal : ℂ) * G x := by
      rw [← (Fin.consEquiv W).sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      dsimp only [Fin.consEquiv_apply, G]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, mul_assoc]
      rfl
    have htri : ‖∑ x : W 0, ((D 0 x).toReal : ℂ) * G x‖ ≤ ∑ x : W 0, (D 0 x).toReal * ‖G x‖ := by
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun x _ ↦ ?_))
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    have hjen : ‖∑ x : W 0, ((D 0 x).toReal : ℂ) * G x‖ ^ (2 ^ d') ≤
        ∑ x : W 0, (D 0 x).toReal * ‖G x‖ ^ (2 ^ d') :=
      (pow_le_pow_left₀ (norm_nonneg _) htri (2 ^ d')).trans
        (pow_two_pow_sum_mul_le (fun _ ↦ ENNReal.toReal_nonneg) (sum_pmf_toReal_eq_one (D 0))
          (fun _ ↦ norm_nonneg _) d')
    let H : W 0 → (∀ j : Fin d', W j.succ) → (∀ j : Fin d', W j.succ) → ZMod p :=
      fun x v₀ v₁ ↦ ∑ ε' : Fin d' → Bool, (-1 : ZMod p) ^ signCount ε' *
        f (Fin.cons x (fun j ↦ if ε' j then v₁ j else v₀ j))
    have hstep1 : ∑ x : W 0, (D 0 x).toReal * ‖G x‖ ^ (2 ^ d') ≤
        ∑ x : W 0, (D 0 x).toReal *
          (∑ v₀ : ∀ j : Fin d', W j.succ, ∑ v₁ : ∀ j : Fin d', W j.succ,
            (∏ j : Fin d', ((D j.succ (v₀ j)).toReal : ℂ) * ((D j.succ (v₁ j)).toReal : ℂ)) *
              charOf p t (H x v₀ v₁)).re :=
      Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left
        (ih (fun j ↦ D j.succ) (fun v ↦ f (Fin.cons x v)) t) ENNReal.toReal_nonneg
    let Pair := (∀ j : Fin d', W j.succ) × (∀ j : Fin d', W j.succ)
    let wP : Pair → ℝ := fun q ↦ ∏ j : Fin d', (D j.succ (q.1 j)).toReal * (D j.succ (q.2 j)).toReal
    let M : ℂ := ∑ q : Pair, (wP q : ℂ) *
      (∑ x : W 0, ((D 0 x).toReal : ℂ) * charOf p t (H x q.1 q.2))
    have hreM : ∑ x : W 0, (D 0 x).toReal *
        (∑ v₀ : ∀ j : Fin d', W j.succ, ∑ v₁ : ∀ j : Fin d', W j.succ,
          (∏ j : Fin d', ((D j.succ (v₀ j)).toReal : ℂ) * ((D j.succ (v₁ j)).toReal : ℂ)) *
            charOf p t (H x v₀ v₁)).re = M.re := by
      have hZ : (∑ x : W 0, ((D 0 x).toReal : ℂ) *
          (∑ v₀ : ∀ j : Fin d', W j.succ, ∑ v₁ : ∀ j : Fin d', W j.succ,
            (∏ j : Fin d', ((D j.succ (v₀ j)).toReal : ℂ) * ((D j.succ (v₁ j)).toReal : ℂ)) *
              charOf p t (H x v₀ v₁))) = M := by
        dsimp only [M]; rw [Fintype.sum_prod_type]
        conv_lhs => arg 2; ext x; rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v₀ _ ↦ ?_
        conv_lhs => arg 2; ext x; rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v₁ _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        dsimp only [wP]; rw [Complex.ofReal_prod]
        have hp : (∏ j : Fin d', (((D j.succ (v₀ j)).toReal * (D j.succ (v₁ j)).toReal : ℝ) : ℂ)) =
            ∏ j : Fin d', ((D j.succ (v₀ j)).toReal : ℂ) * ((D j.succ (v₁ j)).toReal : ℂ) :=
          Finset.prod_congr rfl fun _ _ ↦ Complex.ofReal_mul _ _
        rw [hp]; ring
      simpa [Complex.re_sum] using congrArg Complex.re hZ
    have hwP : ∀ q : Pair, 0 ≤ wP q := fun _ ↦
      Finset.prod_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    have hsum1 : ∑ v : ∀ j : Fin d', W j.succ, ∏ j : Fin d', (D j.succ (v j)).toReal = 1 := by
      simpa only [pmfPi_toReal] using sum_pmf_toReal_eq_one (pmfPi fun j : Fin d' ↦ D j.succ)
    have hsumP : ∑ q : Pair, wP q = 1 := by
      rw [Fintype.sum_prod_type]; dsimp only [wP]
      simp_rw [Finset.prod_mul_distrib]
      rw [← Finset.sum_mul_sum, hsum1, one_mul]
    have hleM : ‖∑ x : W 0, ((D 0 x).toReal : ℂ) * G x‖ ^ (2 ^ d') ≤ ‖M‖ :=
      (hjen.trans (hstep1.trans_eq hreM)).trans (Complex.re_le_norm M)
    rw [hlhs, show 2 ^ (m + 1 + 1) = 2 ^ d' * 2 from pow_succ 2 d', pow_mul]
    calc
      (‖∑ x : W 0, ((D 0 x).toReal : ℂ) * G x‖ ^ (2 ^ d')) ^ 2
        ≤ ‖M‖ ^ 2 := pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _) hleM 2
      _ ≤ ∑ q : Pair, wP q *
            Complex.normSq (∑ x : W 0, ((D 0 x).toReal : ℂ) * charOf p t (H x q.1 q.2)) :=
          norm_sq_sum_mul_le_sum_normSq hwP hsumP _
      _ = (∑ u₀ : ∀ i, W i, ∑ u₁ : ∀ i, W i,
            (∏ i, ((D i (u₀ i)).toReal : ℂ) * ((D i (u₁ i)).toReal : ℂ)) *
              charOf p t (∑ ε : Fin (d' + 1) → Bool,
                (-1 : ZMod p) ^ signCount ε * f (fun i ↦ if ε i then u₁ i else u₀ i))).re := by
          rw [Fintype.sum_prod_type, decouple_succ_eq_sum_normSq]
          dsimp only [wP, H, d']
          simp only [Complex.re_sum, Complex.ofReal_re]

/-- Multi-coordinate decoupling inequality for an arbitrary function $f : \prod_{i=1}^d W_i \to
\mathbb{Z}/p\mathbb{Z}$ under independent coordinate distributions ($d \ge 1$). -/
theorem norm_expect_charOf_pow_le_decouple {p d : ℕ} [NeZero p] (hd : 1 ≤ d) {W : Fin d → Type*}
    [∀ i, Fintype (W i)] (D : ∀ i, PMF (W i)) (f : (∀ i, W i) → ZMod p) (t : ZMod p) :
    ‖∑ u : ∀ i, W i, (∏ i, ((D i (u i)).toReal : ℂ)) * charOf p t (f u)‖ ^ (2 ^ d) ≤
      (∑ u₀ : ∀ i, W i, ∑ u₁ : ∀ i, W i,
        (∏ i, ((D i (u₀ i)).toReal : ℂ) * ((D i (u₁ i)).toReal : ℂ)) *
          charOf p t (∑ ε : Fin d → Bool,
            (-1 : ZMod p) ^ signCount ε * f (fun i ↦ if ε i then u₁ i else u₀ i))).re := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  exact norm_expect_charOf_pow_le_decouple_succ D f t

end ArbitraryDecoupling

end Papers.arxiv_2209_04932
