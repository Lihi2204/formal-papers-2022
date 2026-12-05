module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Dougherty-Bliss, "Gosper's algorithm
   and Bell numbers", arXiv:2210.13520 (v1), https://arxiv.org/abs/2210.13520v1. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_13520.GosperSummability

/-!
# Polynomial Normal Form and Gosper's Algorithm

This module formalizes Section 1 of
"Gosper's algorithm and Bell numbers" (`arXiv:2210.13520v1`) by Robert Dougherty-Bliss:

1. **Polynomial normal form** (`IsPolyNormalForm`): characterization via
   `RatFunc.IsGosperDecomposition` (`isPolyNormalForm_iff_isGosperDecomposition`) and existence
   for every rational function (`exists_polyNormalForm`).
2. **Multiplicative representation**: factoring a hypergeometric sequence with polynomial normal
   form `(a, b, c)` into its polynomial shell `c(k)` and hypergeometric kernel product
   (`hypergeometric_eq_const_mul_shell_mul_prod`,
   `hypergeometric_eq_const_mul_shell_mul_prod_range`).
3. **Gosper's theorem in polynomial normal form**: explicit hypergeometric antidifference formula
   (`gosper_antidifference_of_polyNormalForm`) and bidirectional summability criterion
   (`gosper_theorem_of_polyNormalForm_iff`).
4. **Section 1 examples**: polynomial normal forms for `1 / k!` and `(k - 1) / k!`, together with
   the explicit antidifference `-(k / k!) = -1 / (k - 1)!` (`isPolyNormalForm_inv_factorial`,
   `isPolyNormalForm_sub_one_div_factorial`, `gosper_sub_one_div_factorial_antidifference`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2210.13520v1`),
Section 1.
-/

@[expose] public section

namespace Papers.arxiv_2210_13520

open PaperLib
open scoped Nat Polynomial RatFunc

/-! ### 1. Polynomial normal form and existence -/

section PolyNormalForm

/-- A triple `(a, b, c)` of polynomials over `K` is a *polynomial normal form* of a rational
function `R : K⟮X⟯` if `b ≠ 0`, `c ≠ 0`, `R = (a / b) * (c(X + 1) / c)`, and `a, b` are
shift-coprime (`gcd(a(X), b(X + i)) = 1` for all `i : ℕ`). -/
def IsPolyNormalForm {K : Type*} [Field K] (R : K⟮X⟯) (a b c : K[X]) : Prop :=
  b ≠ 0 ∧ c ≠ 0 ∧
    R = (algebraMap K[X] K⟮X⟯ a / algebraMap K[X] K⟮X⟯ b) *
      (algebraMap K[X] K⟮X⟯ (c.comp (Polynomial.X + 1)) / algebraMap K[X] K⟮X⟯ c) ∧
    Polynomial.IsShiftCoprime a b

/-- Definitional formula for `IsPolyNormalForm`. -/
theorem isPolyNormalForm_def {K : Type*} [Field K] (R : K⟮X⟯) (a b c : K[X]) :
    IsPolyNormalForm R a b c =
      (b ≠ 0 ∧ c ≠ 0 ∧
        R = (algebraMap K[X] K⟮X⟯ a / algebraMap K[X] K⟮X⟯ b) *
          (algebraMap K[X] K⟮X⟯ (c.comp (Polynomial.X + 1)) / algebraMap K[X] K⟮X⟯ c) ∧
        Polynomial.IsShiftCoprime a b) :=
  rfl

/-- Equivalence characterization of `IsPolyNormalForm`. -/
@[simp]
theorem isPolyNormalForm_iff {K : Type*} [Field K] (R : K⟮X⟯) (a b c : K[X]) :
    IsPolyNormalForm R a b c ↔
      b ≠ 0 ∧ c ≠ 0 ∧
        R = (algebraMap K[X] K⟮X⟯ a / algebraMap K[X] K⟮X⟯ b) *
          (algebraMap K[X] K⟮X⟯ (c.comp (Polynomial.X + 1)) / algebraMap K[X] K⟮X⟯ c) ∧
        Polynomial.IsShiftCoprime a b :=
  Iff.rfl

private lemma comp_X_add_one_ne_zero {K : Type*} [Field K] {g : K[X]} (hg : g ≠ 0) :
    g.comp (Polynomial.X + 1) ≠ 0 := by
  intro h0
  have hcomp := congrArg (·.comp (Polynomial.X - 1)) h0
  rw [Polynomial.comp_assoc] at hcomp
  exact hg (by simpa using hcomp)

private lemma comp_X_sub_one_ne_zero {K : Type*} [Field K] {g : K[X]} (hg : g ≠ 0) :
    g.comp (Polynomial.X - 1) ≠ 0 := by
  intro h0
  have hcomp := congrArg (·.comp (Polynomial.X + 1)) h0
  rw [Polynomial.comp_assoc] at hcomp
  exact hg (by simpa using hcomp)

/-- Equivalence between polynomial normal form `(a, b, c)` of `R` and the Gosper decomposition
`RatFunc.IsGosperDecomposition R (c(X + 1)) a b`. -/
theorem isPolyNormalForm_iff_isGosperDecomposition {K : Type*} [Field K]
    (R : K⟮X⟯) (a b c : K[X]) :
    IsPolyNormalForm R a b c ↔
      RatFunc.IsGosperDecomposition R (c.comp (Polynomial.X + 1)) a b := by
  rw [isPolyNormalForm_iff, RatFunc.isGosperDecomposition_iff]
  have hcomp : (c.comp (Polynomial.X + 1)).comp (Polynomial.X - 1) = c := by
    rw [Polynomial.comp_assoc]; simp
  have hdiv :
      (algebraMap K[X] K⟮X⟯ a / algebraMap K[X] K⟮X⟯ b) *
          (algebraMap K[X] K⟮X⟯ (c.comp (Polynomial.X + 1)) / algebraMap K[X] K⟮X⟯ c) =
        algebraMap K[X] K⟮X⟯ (c.comp (Polynomial.X + 1) * a) /
          algebraMap K[X] K⟮X⟯ ((c.comp (Polynomial.X + 1)).comp (Polynomial.X - 1) * b) := by
    rw [hcomp, div_mul_div_comm, ← map_mul, ← map_mul, mul_comm a, mul_comm b]
  rw [hdiv]
  refine ⟨fun ⟨hb, hc, hR, hcop⟩ ↦ ⟨comp_X_add_one_ne_zero hc, hb, hR, hcop⟩, ?_⟩
  rintro ⟨hc1, hb, hR, hcop⟩
  exact ⟨hb, fun hc0 ↦ hc1 (by simp [hc0]), hR, hcop⟩

/-- Every rational function `R : K⟮X⟯` admits a polynomial normal form `(a, b, c)`. -/
theorem exists_polyNormalForm {K : Type*} [Field K] (R : K⟮X⟯) :
    ∃ a b c : K[X], IsPolyNormalForm R a b c := by
  obtain ⟨p, q, r, h⟩ := RatFunc.exists_gosperDecomposition R
  refine ⟨q, r, p.comp (Polynomial.X - 1), ?_⟩
  rw [isPolyNormalForm_iff_isGosperDecomposition, Polynomial.comp_assoc]
  simpa using h

end PolyNormalForm

/-! ### 2. Multiplicative representation -/

section MultiplicativeRepresentation

private lemma hasRationalRatioFrom_polyNormalForm_rec {K : Type*} [Field K] {f : ℕ → K} {k₀ : ℕ}
    {R : K⟮X⟯} (hf : Seq.HasRationalRatioFrom f k₀ R) {a b c : K[X]}
    (hpnf : IsPolyNormalForm R a b c) {k : ℕ} (hk : k₀ ≤ k) :
    b.eval (k : K) * c.eval (k : K) * f (k + 1) =
      a.eval (k : K) * c.eval ((k : K) + 1) * f k := by
  rw [Seq.hasRationalRatioFrom_iff] at hf
  obtain ⟨p, q, hq, hR, hrec⟩ := hf
  obtain ⟨hb, hc, hRpnf, _⟩ := (isPolyNormalForm_iff R a b c).mp hpnf
  have hcross : p * (b * c) = a * c.comp (Polynomial.X + 1) * q := by
    refine RatFunc.algebraMap_injective K ?_
    have hq_rf : algebraMap K[X] K⟮X⟯ q ≠ 0 := RatFunc.algebraMap_ne_zero hq
    have hbc_rf : algebraMap K[X] K⟮X⟯ (b * c) ≠ 0 :=
      RatFunc.algebraMap_ne_zero (mul_ne_zero hb hc)
    have heq : algebraMap K[X] K⟮X⟯ p / algebraMap K[X] K⟮X⟯ q =
        algebraMap K[X] K⟮X⟯ (a * c.comp (Polynomial.X + 1)) /
          algebraMap K[X] K⟮X⟯ (b * c) := by
      rw [← hR, hRpnf, div_mul_div_comm, ← map_mul, ← map_mul]
    have hmul := congrArg (· * (algebraMap K[X] K⟮X⟯ q * algebraMap K[X] K⟮X⟯ (b * c))) heq
    field_simp [hq_rf, hbc_rf] at hmul
    simp only [map_mul] at hmul ⊢
    linear_combination hmul
  have heval := congrArg (Polynomial.eval (k : K)) hcross
  simp only [Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one] at heval
  obtain ⟨hfk, hqk, hratio⟩ := hrec k hk
  have hfq : f (k + 1) * q.eval (k : K) = p.eval (k : K) * f k := by
    have hdiv := congrArg (· * (f k * q.eval (k : K))) hratio
    field_simp [hfk, hqk] at hdiv
    linear_combination hdiv
  refine mul_right_cancel₀ hqk ?_
  calc b.eval (k : K) * c.eval (k : K) * f (k + 1) * q.eval (k : K)
      = b.eval (k : K) * c.eval (k : K) * (f (k + 1) * q.eval (k : K)) := by ring
    _ = b.eval (k : K) * c.eval (k : K) * (p.eval (k : K) * f k) := by rw [hfq]
    _ = p.eval (k : K) * (b.eval (k : K) * c.eval (k : K)) * f k := by ring
    _ = a.eval (k : K) * c.eval ((k : K) + 1) * f k * q.eval (k : K) := by rw [heval]; ring

/-- Multiplicative representation of a hypergeometric sequence `f` in terms of a polynomial normal
form `(a, b, c)` of its term ratio, from any threshold `k₁ ≥ k₀` on which `b(k) ≠ 0` and
`c(k) ≠ 0`. -/
theorem hypergeometric_eq_const_mul_shell_mul_prod {K : Type*} [Field K] {f : ℕ → K} {k₀ : ℕ}
    {R : K⟮X⟯} (hf : Seq.HasRationalRatioFrom f k₀ R) {a b c : K[X]}
    (hpnf : IsPolyNormalForm R a b c) {k₁ : ℕ} (hk₀ : k₀ ≤ k₁)
    (hb : ∀ k : ℕ, k₁ ≤ k → b.eval (k : K) ≠ 0) (hc : ∀ k : ℕ, k₁ ≤ k → c.eval (k : K) ≠ 0) :
    ∃ z : K, z ≠ 0 ∧
      ∀ k : ℕ, k₁ ≤ k →
        f k = z * c.eval (k : K) * ∏ j ∈ Finset.Ico k₁ k, a.eval (j : K) / b.eval (j : K) := by
  refine ⟨f k₁ / c.eval (k₁ : K), div_ne_zero (hf.ne_zero_of_le hk₀) (hc k₁ le_rfl), ?_⟩
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    rw [Finset.Ico_self, Finset.prod_empty, mul_one, div_mul_cancel₀ _ (hc k₁ le_rfl)]
  | succ k hk ih =>
    have hrec := hasRationalRatioFrom_polyNormalForm_rec hf hpnf (hk₀.trans hk)
    have hbk : b.eval (k : K) ≠ 0 := hb k hk
    have hck : c.eval (k : K) ≠ 0 := hc k hk
    have hfk1 : f (k + 1) =
        (a.eval (k : K) * c.eval ((k : K) + 1) * f k) / (b.eval (k : K) * c.eval (k : K)) := by
      rw [eq_div_iff (mul_ne_zero hbk hck)]; linear_combination hrec
    rw [hfk1, ih, Finset.prod_Ico_succ_top hk, Nat.cast_add, Nat.cast_one]
    field_simp [hbk, hck]

/-- Global multiplicative representation when `k₀ = 0` and `b(k) ≠ 0`, `c(k) ≠ 0` for all
`k : ℕ`. -/
theorem hypergeometric_eq_const_mul_shell_mul_prod_range {K : Type*} [Field K] {f : ℕ → K}
    {R : K⟮X⟯} (hf : Seq.HasRationalRatioFrom f 0 R) {a b c : K[X]}
    (hpnf : IsPolyNormalForm R a b c) (hb : ∀ k : ℕ, b.eval (k : K) ≠ 0)
    (hc : ∀ k : ℕ, c.eval (k : K) ≠ 0) :
    ∃ z : K, z ≠ 0 ∧
      ∀ k : ℕ, f k =
        z * c.eval (k : K) * ∏ j ∈ Finset.range k, a.eval (j : K) / b.eval (j : K) := by
  obtain ⟨z, hz, hrep⟩ :=
    hypergeometric_eq_const_mul_shell_mul_prod hf hpnf le_rfl (fun k _ ↦ hb k) (fun k _ ↦ hc k)
  exact ⟨z, hz, fun k ↦ by simpa [Nat.Ico_zero_eq_range] using hrep k (Nat.zero_le k)⟩

end MultiplicativeRepresentation

/-! ### 3. Gosper's theorem in polynomial normal form -/

section GosperAlgorithm

private lemma exists_nat_eval_ne_zero {K : Type*} [Field K] [CharZero K]
    {g : K[X]} (hg : g ≠ 0) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → g.eval (n : K) ≠ 0 := by
  have hfin : {m : ℕ | g.IsRoot (m : K)}.Finite :=
    (Polynomial.finite_setOfPred_isRoot hg).preimage Nat.cast_injective.injOn
  obtain ⟨M, hM⟩ := hfin.bddAbove
  exact ⟨M + 1, fun n hn hr ↦ absurd (hM hr) (Nat.not_le_of_gt (by omega))⟩

private lemma isHypergeometric_poly_div {K : Type*} [Field K] [CharZero K]
    {p q : K[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    Seq.IsHypergeometric (fun k : ℕ ↦ p.eval (k : K) / q.eval (k : K)) := by
  obtain ⟨Np, hNp⟩ := exists_nat_eval_ne_zero hp
  obtain ⟨Nq, hNq⟩ := exists_nat_eval_ne_zero hq
  let k₀ := max Np Nq
  let P : K[X] := p.comp (Polynomial.X + 1) * q
  let Q : K[X] := p * q.comp (Polynomial.X + 1)
  have hQ : ∀ n : ℕ, k₀ ≤ n → Q.eval (n : K) ≠ 0 := fun n hn ↦ by
    have hnk1 : (n : K) + 1 = ((n + 1 : ℕ) : K) := by push_cast; rfl
    simp only [Q, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one, hnk1]
    exact mul_ne_zero (hNp n ((le_max_left Np Nq).trans hn))
      (hNq (n + 1) ((le_max_right Np Nq).trans (hn.trans (Nat.le_succ n))))
  have hP : ∀ n : ℕ, k₀ ≤ n → P.eval (n : K) ≠ 0 := fun n hn ↦ by
    have hnk1 : (n : K) + 1 = ((n + 1 : ℕ) : K) := by push_cast; rfl
    simp only [P, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one, hnk1]
    exact mul_ne_zero (hNp (n + 1) ((le_max_left Np Nq).trans (hn.trans (Nat.le_succ n))))
      (hNq n ((le_max_right Np Nq).trans hn))
  refine (Seq.hasRationalRatioFrom_of_rec_init (p := P) (q := Q) (k₀ := k₀)
    (div_ne_zero (hNp k₀ (le_max_left Np Nq)) (hNq k₀ (le_max_right Np Nq)))
    hP hQ fun n hn ↦ ?_).isHypergeometric
  have hqn : q.eval (n : K) ≠ 0 := hNq n ((le_max_right Np Nq).trans hn)
  have hqn1 : q.eval ((n : K) + 1) ≠ 0 := by
    simpa [Nat.cast_add, Nat.cast_one] using
      hNq (n + 1) ((le_max_right Np Nq).trans (hn.trans (Nat.le_succ n)))
  simp only [P, Q, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one, Nat.cast_add, Nat.cast_one]
  field_simp [hqn, hqn1]

private lemma isGosperDecomposition_shift_of_polyNormalForm {K : Type*} [Field K]
    {R : K⟮X⟯} {a b c : K[X]} (hpnf : IsPolyNormalForm R a b c) :
    RatFunc.IsGosperDecomposition (RatFunc.translationAut (-1 : K) R)
      c (a.comp (Polynomial.X - 1)) (b.comp (Polynomial.X - 1)) := by
  obtain ⟨hb, hc, hR, hcop⟩ := (isPolyNormalForm_iff R a b c).mp hpnf
  rw [RatFunc.isGosperDecomposition_iff]
  refine ⟨hc, comp_X_sub_one_ne_zero hb, ?_, ?_⟩
  · have hR' : R = algebraMap K[X] K⟮X⟯ (c.comp (Polynomial.X + 1) * a) /
        algebraMap K[X] K⟮X⟯ (c * b) := by
      rw [hR, div_mul_div_comm, ← map_mul, ← map_mul, mul_comm a, mul_comm b]
    have hsub : Polynomial.X + Polynomial.C (-1 : K) = Polynomial.X - 1 := by simp [sub_eq_add_neg]
    have hcomp : (c.comp (Polynomial.X + 1)).comp (Polynomial.X - 1) = c := by
      rw [Polynomial.comp_assoc]; simp
    rw [hR', map_div₀, RatFunc.translationAut_algebraMap, RatFunc.translationAut_algebraMap,
      Polynomial.mul_comp, Polynomial.mul_comp, hsub, hcomp]
  · rw [Polynomial.isShiftCoprime_iff]
    intro j
    have hshift : (b.comp (Polynomial.X - 1)).comp (Polynomial.X + Polynomial.C (j : K)) =
        (b.comp (Polynomial.X + Polynomial.C (j : K))).comp (Polynomial.X - 1) := by
      simp only [Polynomial.comp_assoc, Polynomial.sub_comp, Polynomial.add_comp,
        Polynomial.X_comp, Polynomial.C_comp, Polynomial.one_comp]
      ring_nf
    rw [hshift]
    have hj := (Polynomial.isShiftCoprime_iff a b).mp hcop j
    simpa [Polynomial.algEquivAevalXAddC_apply, ← Polynomial.comp_eq_aeval, sub_eq_add_neg]
      using hj.map (Polynomial.algEquivAevalXAddC (-1 : K)).toRingHom

/-- **Explicit antidifference formula in polynomial normal form**: if `f` has polynomial normal
form `(a, b, c)` and `x : K[X]` solves `x(X + 1) * a(X) - x(X) * b(X - 1) = c(X)`, then
`s(k) = (x(k) * b(k - 1) / c(k)) * f(k)` is hypergeometric and satisfies
`s(k + 1) - s(k) = f(k)` for all sufficiently large `k : ℕ`. -/
theorem gosper_antidifference_of_polyNormalForm {K : Type*} [Field K] [CharZero K]
    {f : ℕ → K} {k₀ : ℕ} {R : K⟮X⟯} (hf : Seq.HasRationalRatioFrom f k₀ R)
    {a b c : K[X]} (hpnf : IsPolyNormalForm R a b c) {x : K[X]}
    (hx : x.comp (Polynomial.X + 1) * a - x * b.comp (Polynomial.X - 1) = c) :
    let s : ℕ → K := fun k ↦ (x.eval (k : K) * b.eval ((k : K) - 1) / c.eval (k : K)) * f k
    Seq.IsHypergeometric s ∧ ∃ N : ℕ, ∀ k : ℕ, N ≤ k → s (k + 1) - s k = f k := by
  intro s
  obtain ⟨hb, hc, _, _⟩ := (isPolyNormalForm_iff R a b c).mp hpnf
  have hx_ne : x ≠ 0 := fun hx0 ↦ hc (by rw [← hx, hx0]; simp)
  have hs_hyp : Seq.IsHypergeometric s := by
    have hrat := isHypergeometric_poly_div (mul_ne_zero hx_ne (comp_X_sub_one_ne_zero hb)) hc
    simpa [s, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_one] using hrat.mul hf.isHypergeometric
  obtain ⟨Nb, hNb⟩ := exists_nat_eval_ne_zero hb
  obtain ⟨Nc, hNc⟩ := exists_nat_eval_ne_zero hc
  refine ⟨hs_hyp, max k₀ (max Nb Nc), fun k hk ↦ ?_⟩
  have hbk : b.eval (k : K) ≠ 0 := hNb k ((le_max_left _ _).trans ((le_max_right _ _).trans hk))
  have hck : c.eval (k : K) ≠ 0 := hNc k ((le_max_right _ _).trans ((le_max_right _ _).trans hk))
  have hck1 : c.eval ((k : K) + 1) ≠ 0 := by
    simpa [Nat.cast_add, Nat.cast_one] using
      hNc (k + 1) (((le_max_right _ _).trans ((le_max_right _ _).trans hk)).trans (Nat.le_succ k))
  have hrec := hasRationalRatioFrom_polyNormalForm_rec hf hpnf ((le_max_left _ _).trans hk)
  have hev := congrArg (Polynomial.eval (k : K)) hx
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_comp,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one] at hev
  dsimp only [s]
  rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  have hfk1 : f (k + 1) =
      (a.eval (k : K) * c.eval ((k : K) + 1) * f k) / (b.eval (k : K) * c.eval (k : K)) := by
    rw [eq_div_iff (mul_ne_zero hbk hck)]; linear_combination hrec
  rw [hfk1]
  field_simp [hbk, hck, hck1]
  linear_combination f k * hev

/-- **Gosper's Theorem (Polynomial Normal Form)**: a hypergeometric sequence `f` with polynomial
normal form `(a, b, c)` is Gosper summable if and only if there exists a polynomial `x : K[X]`
solving `x(X + 1) * a(X) - x(X) * b(X - 1) = c(X)`. -/
theorem gosper_theorem_of_polyNormalForm_iff {K : Type*} [Field K] [CharZero K]
    {f : ℕ → K} {k₀ : ℕ} {R : K⟮X⟯} (hf : Seq.HasRationalRatioFrom f k₀ R)
    {a b c : K[X]} (hpnf : IsPolyNormalForm R a b c) :
    IsGosperSummable f ↔
      ∃ x : K[X], x.comp (Polynomial.X + 1) * a - x * b.comp (Polynomial.X - 1) = c := by
  constructor
  · intro hf_sum
    obtain ⟨s, hs, N, hN⟩ := (isGosperSummable_iff_backward f).mp hf_sum
    obtain ⟨fPoly, hfPoly⟩ := Seq.exists_gosperPoly_of_hypergeometric_antidifference hf hs ⟨N, hN⟩
      (isGosperDecomposition_shift_of_polyNormalForm hpnf)
    rw [Polynomial.isGosperPolySolution_iff] at hfPoly
    have ha_shift : (a.comp (Polynomial.X - 1)).comp (Polynomial.X + 1) = a := by
      rw [Polynomial.comp_assoc]; simp
    have hf_shift : (fPoly.comp (Polynomial.X - 1)).comp (Polynomial.X + 1) = fPoly := by
      rw [Polynomial.comp_assoc]; simp
    rw [ha_shift] at hfPoly
    refine ⟨fPoly.comp (Polynomial.X - 1), ?_⟩
    rw [hf_shift, mul_comm fPoly a, mul_comm (fPoly.comp (Polynomial.X - 1)) _]
    exact hfPoly
  · rintro ⟨x, hx⟩
    obtain ⟨hs, N, hN⟩ := gosper_antidifference_of_polyNormalForm hf hpnf hx
    exact (isGosperSummable_iff f).mpr ⟨_, hs, N, hN⟩

end GosperAlgorithm

/-! ### 4. Concrete Section 1 examples -/

section SectionOneExamples

private lemma nat_cast_sub_one_ne_zero {K : Type*} [Field K] [CharZero K]
    {k : ℕ} (hk : 2 ≤ k) : (k : K) - 1 ≠ 0 := by
  intro h0
  have heq : (k : K) = (1 : ℕ) := by simpa using sub_eq_zero.mp h0
  have hk_eq : k = 1 := Nat.cast_injective heq
  omega

/-- The rational function `1 / (X + 1)` (term ratio of `1 / k!`) has polynomial normal form
`(1, X + 1, 1)`. -/
theorem isPolyNormalForm_inv_factorial {K : Type*} [Field K] :
    IsPolyNormalForm (1 / (RatFunc.X + 1) : K⟮X⟯) 1 (Polynomial.X + 1) 1 := by
  rw [isPolyNormalForm_iff]
  refine ⟨Polynomial.X_add_C_ne_zero 1, one_ne_zero, ?_, Polynomial.isShiftCoprime_one_left _⟩
  simp [RatFunc.algebraMap_X]

/-- The rational function `(1 / (X + 1)) * (X / (X - 1))` (term ratio of `(k - 1) / k!`) has
polynomial normal form `(1, X + 1, X - 1)`. -/
theorem isPolyNormalForm_sub_one_div_factorial {K : Type*} [Field K] :
    IsPolyNormalForm ((1 / (RatFunc.X + 1)) * (RatFunc.X / (RatFunc.X - 1)) : K⟮X⟯)
      1 (Polynomial.X + 1) (Polynomial.X - 1) := by
  rw [isPolyNormalForm_iff]
  refine ⟨Polynomial.X_add_C_ne_zero 1, Polynomial.X_sub_C_ne_zero 1, ?_,
    Polynomial.isShiftCoprime_one_left _⟩
  simp [RatFunc.algebraMap_X]

/-- Concrete Section 1 witness and antidifference formula for `g(k) = (k - 1) / k!`:
it has rational ratio `(1 / (X + 1)) * (X / (X - 1))` from `k₀ = 2` with polynomial normal form
`(1, X + 1, X - 1)`, polynomial solution `x = -1`, Gosper summability, and explicit
antidifference `-k / k! = -1 / (k - 1)!` for `2 ≤ k`. -/
theorem gosper_sub_one_div_factorial_antidifference {K : Type*} [Field K] [CharZero K] :
    let g : ℕ → K := fun k ↦ ((k : K) - 1) / (k ! : K)
    let R : K⟮X⟯ := (1 / (RatFunc.X + 1)) * (RatFunc.X / (RatFunc.X - 1))
    Seq.HasRationalRatioFrom g 2 R ∧
      IsPolyNormalForm R 1 (Polynomial.X + 1) (Polynomial.X - 1) ∧
      ((-1 : K[X]).comp (Polynomial.X + 1) * (1 : K[X]) -
        (-1 : K[X]) * (Polynomial.X + 1).comp (Polynomial.X - 1) = Polynomial.X - 1) ∧
      IsGosperSummable g ∧
      ∀ k : ℕ, 2 ≤ k →
        ((-1 : K[X]).eval (k : K) * (Polynomial.X + 1).eval ((k : K) - 1) /
          (Polynomial.X - 1 : K[X]).eval (k : K)) * g k = -(k : K) / (k ! : K) ∧
        -(k : K) / (k ! : K) = -1 / (((k - 1)! : ℕ) : K) := by
  intro g R
  let P : K[X] := Polynomial.X
  let Q : K[X] := (Polynomial.X + 1) * (Polynomial.X - 1)
  have hg : Seq.HasRationalRatioFrom g 2 R := by
    have hR : R = algebraMap K[X] K⟮X⟯ P / algebraMap K[X] K⟮X⟯ Q := by
      dsimp only [R, P, Q]
      rw [div_mul_div_comm, one_mul, map_mul, map_add, map_sub, map_one, RatFunc.algebraMap_X]
    rw [hR]
    refine Seq.hasRationalRatioFrom_of_rec (p := P) (q := Q) (t := g) (k₀ := 2)
      (fun k hk ↦ div_ne_zero (nat_cast_sub_one_ne_zero hk)
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)))
      (fun k hk ↦ by
        have hk1 : (k : K) + 1 ≠ 0 := by
          simpa [Nat.cast_add, Nat.cast_one] using Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        simpa [Q] using mul_ne_zero hk1 (nat_cast_sub_one_ne_zero hk))
      (fun k _ ↦ ?_)
    have hk_fac : (k ! : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk1 : (k : K) + 1 ≠ 0 := by
      simpa [Nat.cast_add, Nat.cast_one] using Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    dsimp only [g, P, Q]
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_one]
    field_simp [hk_fac, hk1]; ring
  have hpnf : IsPolyNormalForm R 1 (Polynomial.X + 1) (Polynomial.X - 1) :=
    isPolyNormalForm_sub_one_div_factorial
  have hx : (-1 : K[X]).comp (Polynomial.X + 1) * (1 : K[X]) -
      (-1 : K[X]) * (Polynomial.X + 1).comp (Polynomial.X - 1) = Polynomial.X - 1 := by
    simp only [Polynomial.neg_comp, Polynomial.one_comp, Polynomial.add_comp, Polynomial.X_comp]
    ring
  refine ⟨hg, hpnf, hx, (gosper_theorem_of_polyNormalForm_iff hg hpnf).mpr ⟨-1, hx⟩, fun k hk ↦ ?_⟩
  have hk_sub : (k : K) - 1 ≠ 0 := nat_cast_sub_one_ne_zero hk
  have hk_fac : (k ! : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hkm1_fac : (((k - 1)! : ℕ) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - 1))
  have hk_ne : (k : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac : (k ! : K) = (k : K) * (((k - 1)! : ℕ) : K) := by
    have hsucc : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hsucc, Nat.factorial_succ, Nat.cast_mul]
    rw [← hsucc]
  constructor
  · dsimp only [g]
    simp only [Polynomial.eval_neg, Polynomial.eval_one, Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_X]
    field_simp [hk_sub, hk_fac]; ring
  · rw [hfac]
    field_simp [hk_ne, hkm1_fac]

end SectionOneExamples

end Papers.arxiv_2210_13520
