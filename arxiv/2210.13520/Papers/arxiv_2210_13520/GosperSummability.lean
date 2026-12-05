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

public import PaperLib.Algebra.LinearRecurrence.GosperSummation.Algorithm
public import PaperLib.Algebra.LinearRecurrence.GosperSummation.Decomposition
public import PaperLib.Algebra.LinearRecurrence.GosperSummation.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Gosper Summability and Rising-Factorial Difference Operators

This module formalizes the foundational hypergeometric summability theory from
"Gosper's algorithm and Bell numbers" (`arXiv:2210.13520v1`) by Robert Dougherty-Bliss, building
on `PaperLib.Algebra.GosperSummation`:

1. **Forward-difference Gosper summability** (`IsGosperSummable`): definition, unfolding/simp API,
   closure under zero, scalar multiplication, negation, and eventual agreement, and equivalence with
   backward-difference hypergeometric antidifferentiation (`isGosperSummable_iff_backward`).
2. **Gosper's theorem and telescoping sums**: explicit forward-difference step (`gosper_poly_step`),
   finite-range telescoping identity (`sum_range_eq_of_gosper_poly`), hypergeometricity and
   summability from polynomial solutions (`isHypergeometric_gosper_antidifference`,
   `isGosperSummable_of_gosper_poly`), the bidirectional Gosper decision theorem in kernel-shell
   form (`gosper_theorem_iff`), and the factorial sum evaluation
   `∑ k ∈ Finset.range (n + 1), ((k : K) - 1) / (k ! : K) = -1 / (n ! : K)`
   (`gosper_example_sub_one_div_factorial`).
3. **Rising-factorial difference operators and degree rigidity**: the polynomial difference
   operators `gosperOpInvPoch` and `gosperOpPoch` associated with `z ^ k / a^{\overline{k}}` and
   `z ^ k * a^{\overline{k}}`, exact `natDegree` shift formulas (`natDegree_gosperOpInvPoch`,
   `natDegree_gosperOpPoch`), constant-image rigidity (`gosperOpInvPoch_eq_C_iff`,
   `gosperOpPoch_eq_C_iff`), and existence and uniqueness of the constant term `β` in
   `X ^ d - C β` (`unique_const_gosperOpInvPoch`, `unique_const_gosperOpPoch`,
   `existsUnique_const_gosperOpInvPoch`, `existsUnique_const_gosperOpPoch`).
4. **Rising-factorial summability characterizations**: reduction of Gosper summability for
   `((k : K) ^ d - β) * z ^ k / (ascPochhammer K k).eval a` and
   `((k : K) ^ d - β) * z ^ k * (ascPochhammer K k).eval a` to polynomial solvability of
   `gosperOpInvPoch` and `gosperOpPoch` (`gosperSummable_invPoch_iff_exists_poly`,
   `gosperSummable_poch_iff_exists_poly`), together with factorial specializations and
   non-summability of `(k ! : K)⁻¹` (`not_isGosperSummable_inv_factorial`).

## Main declarations

- `IsGosperSummable`, `isGosperSummable_def`, `isGosperSummable_iff`, `isGosperSummable_zero`,
  `IsGosperSummable.const_mul`, `IsGosperSummable.neg`, `IsGosperSummable.congr_eventually`,
  `isGosperSummable_iff_congr_eventually`, `isGosperSummable_iff_backward`
- `gosper_poly_step`, `sum_range_eq_of_gosper_poly`, `isHypergeometric_gosper_antidifference`,
  `isGosperSummable_of_gosper_poly`, `gosper_theorem_iff`,
  `gosper_example_sub_one_div_factorial`, `isGosperSummable_sub_one_div_factorial`
  (see `Papers.arxiv_2210_13520.PolyNormalForm` for `IsPolyNormalForm`, `exists_polyNormalForm`,
  `gosper_antidifference_of_polyNormalForm`, and `gosper_theorem_of_polyNormalForm_iff`)
- `gosperOpInvPoch`, `gosperOpInvPoch_def`, `gosperOpInvPoch_apply`, `gosperOpInvPoch_zero`,
  `gosperOpInvPoch_add`, `gosperOpInvPoch_sub`, `gosperOpInvPoch_neg`, `gosperOpInvPoch_C_mul`
- `gosperOpPoch`, `gosperOpPoch_def`, `gosperOpPoch_apply`, `gosperOpPoch_zero`,
  `gosperOpPoch_add`, `gosperOpPoch_sub`, `gosperOpPoch_neg`, `gosperOpPoch_C_mul`
- `natDegree_gosperOpInvPoch`, `natDegree_gosperOpPoch`, `gosperOpInvPoch_eq_C_iff`,
  `gosperOpPoch_eq_C_iff`, `unique_const_gosperOpInvPoch`, `unique_const_gosperOpPoch`,
  `exists_const_gosperOpInvPoch`, `existsUnique_const_gosperOpInvPoch`,
  `exists_const_gosperOpPoch`, `existsUnique_const_gosperOpPoch`
- `ascPochhammer_eval_ne_zero`, `gosperSummable_invPoch_iff_exists_poly`,
  `gosperSummable_poch_iff_exists_poly`, `isGosperSummable_div_factorial_iff`,
  `not_isGosperSummable_inv_factorial`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2210.13520v1`):
- Introduction and `\label{sec:gosper}`: `IsGosperSummable`, `isGosperSummable_iff_backward`,
  `gosper_poly_step`, `sum_range_eq_of_gosper_poly`, `isGosperSummable_of_gosper_poly`,
  `gosper_theorem_iff`, `gosper_example_sub_one_div_factorial`,
  `isGosperSummable_sub_one_div_factorial`, `not_isGosperSummable_inv_factorial` (with
  `IsPolyNormalForm`, `exists_polyNormalForm`, `gosper_antidifference_of_polyNormalForm`, and
  `gosper_theorem_of_polyNormalForm_iff` in `Papers.arxiv_2210_13520.PolyNormalForm`).
- `\label{sec:summability}`: `gosperOpInvPoch`, `gosperOpPoch`, `natDegree_gosperOpInvPoch`,
  `natDegree_gosperOpPoch`, `gosperOpInvPoch_eq_C_iff`, `gosperOpPoch_eq_C_iff`,
  `unique_const_gosperOpInvPoch`, `unique_const_gosperOpPoch`,
  `existsUnique_const_gosperOpInvPoch`, `existsUnique_const_gosperOpPoch`,
  `gosperSummable_invPoch_iff_exists_poly`, `gosperSummable_poch_iff_exists_poly`,
  `isGosperSummable_div_factorial_iff`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_13520

open PaperLib
open scoped Nat Polynomial RatFunc

/-! ### 1. Forward-difference Gosper summability -/

section GosperSummable

variable {K : Type*} [Field K]

/-- A sequence `t : ℕ → K` is *Gosper summable* if there exists a hypergeometric sequence
`s : ℕ → K` such that `s (k + 1) - s k = t k` for all sufficiently large `k : ℕ`. -/
def IsGosperSummable (t : ℕ → K) : Prop :=
  ∃ s : ℕ → K, Seq.IsHypergeometric s ∧ ∃ N : ℕ, ∀ k : ℕ, N ≤ k → s (k + 1) - s k = t k

/-- Definitional formula for `IsGosperSummable`. -/
theorem isGosperSummable_def (t : ℕ → K) :
    IsGosperSummable t =
      (∃ s : ℕ → K, Seq.IsHypergeometric s ∧ ∃ N : ℕ, ∀ k : ℕ, N ≤ k → s (k + 1) - s k = t k) :=
  rfl

/-- Equivalence characterization of `IsGosperSummable`. -/
@[simp, grind =]
theorem isGosperSummable_iff (t : ℕ → K) :
    IsGosperSummable t ↔
      ∃ s : ℕ → K, Seq.IsHypergeometric s ∧ ∃ N : ℕ, ∀ k : ℕ, N ≤ k → s (k + 1) - s k = t k :=
  Iff.rfl

/-- The identically zero sequence is Gosper summable, witnessed by the constant sequence `1`. -/
theorem isGosperSummable_zero : IsGosperSummable (0 : ℕ → K) := by
  rw [isGosperSummable_iff]
  refine ⟨fun _ ↦ 1, Seq.IsHypergeometric.const one_ne_zero, 0, fun k _ ↦ ?_⟩
  simp

/-- Scaling a Gosper summable sequence by any scalar `c : K` preserves Gosper summability. -/
theorem IsGosperSummable.const_mul {t : ℕ → K} (ht : IsGosperSummable t) (c : K) :
    IsGosperSummable (fun k ↦ c * t k) := by
  by_cases hc : c = 0
  · simpa [hc] using (isGosperSummable_zero (K := K))
  · rw [isGosperSummable_iff] at ht ⊢
    obtain ⟨s, hs, N, hN⟩ := ht
    refine ⟨fun k ↦ c * s k, hs.const_mul hc, N, fun k hk ↦ ?_⟩
    rw [← mul_sub, hN k hk]

/-- Negating a Gosper summable sequence preserves Gosper summability. -/
theorem IsGosperSummable.neg {t : ℕ → K} (ht : IsGosperSummable t) :
    IsGosperSummable (fun k ↦ -t k) := by
  have hneg : (fun k ↦ -t k) = fun k ↦ (-1 : K) * t k := by
    ext k
    rw [neg_one_mul]
  rw [hneg]
  exact ht.const_mul (-1)

/-- Any sequence eventually equal to a Gosper summable sequence is Gosper summable. -/
theorem IsGosperSummable.congr_eventually {t₁ t₂ : ℕ → K} (ht : IsGosperSummable t₁)
    (heq : ∃ N : ℕ, ∀ k : ℕ, N ≤ k → t₁ k = t₂ k) :
    IsGosperSummable t₂ := by
  rw [isGosperSummable_iff] at ht ⊢
  obtain ⟨s, hs, N₁, hN₁⟩ := ht
  obtain ⟨N₂, hN₂⟩ := heq
  refine ⟨s, hs, max N₁ N₂, fun k hk ↦ ?_⟩
  rw [hN₁ k ((le_max_left N₁ N₂).trans hk), hN₂ k ((le_max_right N₁ N₂).trans hk)]

/-- Two eventually equal sequences are simultaneously Gosper summable. -/
theorem isGosperSummable_iff_congr_eventually {t₁ t₂ : ℕ → K}
    (heq : ∃ N : ℕ, ∀ k : ℕ, N ≤ k → t₁ k = t₂ k) :
    IsGosperSummable t₁ ↔ IsGosperSummable t₂ :=
  ⟨fun h ↦ h.congr_eventually heq,
    fun h ↦ h.congr_eventually (heq.imp fun _ hN k hk ↦ (hN k hk).symm)⟩

/-- Forward-difference Gosper summability `s (k + 1) - s k = t k` is equivalent to
backward-difference hypergeometric antidifferentiation `s n - s (n - 1) = t n`. -/
theorem isGosperSummable_iff_backward (t : ℕ → K) :
    IsGosperSummable t ↔
      ∃ s : ℕ → K, Seq.IsHypergeometric s ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → s n - s (n - 1) = t n := by
  rw [isGosperSummable_iff]
  constructor
  · rintro ⟨s', hs', N, hN⟩
    refine ⟨fun n ↦ s' (n + 1), hs'.shift 1, max N 1, fun n hn ↦ ?_⟩
    dsimp only; rw [Nat.sub_add_cancel ((le_max_right N 1).trans hn)]
    exact hN n ((le_max_left N 1).trans hn)
  · rintro ⟨s, hs, N, hN⟩
    rw [Seq.isHypergeometric_iff] at hs
    obtain ⟨k₀, r, hr⟩ := hs
    let s' : ℕ → K := fun k ↦ if k = 0 then 1 else s (k - 1)
    refine ⟨s', ?_, max N 1, fun k hk ↦ ?_⟩
    · rw [Seq.isHypergeometric_iff]
      refine ⟨k₀ + 1, RatFunc.translationAut (-1 : K) r, ?_⟩
      rw [Seq.hasRationalRatioFrom_iff] at hr ⊢
      obtain ⟨p, q, _, rfl, h⟩ := hr
      refine ⟨p.comp (Polynomial.X - 1), q.comp (Polynomial.X - 1), ?_, ?_, fun k hk ↦ ?_⟩
      · intro hcomp0
        have hev := congrArg (Polynomial.eval ((k₀ + 1 : ℕ) : K)) hcomp0
        have hcast : (((k₀ + 1 : ℕ) : K) - 1) = (k₀ : K) := by simp [Nat.cast_add, Nat.cast_one]
        simp only [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_one, hcast, Polynomial.eval_zero] at hev
        exact (h k₀ le_rfl).2.1 hev
      · rw [map_div₀, RatFunc.translationAut_algebraMap, RatFunc.translationAut_algebraMap]
        simp [sub_eq_add_neg]
      · have hk1 : 1 ≤ k := by omega
        have hk0 : k ≠ 0 := by omega
        obtain ⟨hs_prev, hq_prev, heq_prev⟩ := h (k - 1) (by omega)
        have hcast : ((k : K) - 1) = ((k - 1 : ℕ) : K) := by rw [Nat.cast_sub hk1, Nat.cast_one]
        refine ⟨by simp [s', hk0, hs_prev],
          by simpa [Polynomial.eval_comp, hcast] using hq_prev, ?_⟩
        have hs1 : s' (k + 1) = s ((k - 1) + 1) := by rw [Nat.sub_add_cancel hk1]; simp [s']
        rw [hs1, show s' k = s (k - 1) from by simp [s', hk0], heq_prev]
        simp [Polynomial.eval_comp, hcast]
    · have hk0 : k ≠ 0 := by omega
      rw [show s' (k + 1) = s k from by simp [s'], show s' k = s (k - 1) from by simp [s', hk0]]
      exact hN k ((le_max_left N 1).trans hk)

end GosperSummable

/-! ### 2. Gosper's equation, telescoping sums, and the decision equivalence -/

section GosperTheorem

private lemma exists_nat_eval_ne_zero {K : Type*} [Field K] [CharZero K]
    {g : K[X]} (hg : g ≠ 0) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → g.eval (n : K) ≠ 0 := by
  have hfin : {m : ℕ | g.IsRoot (m : K)}.Finite :=
    (Polynomial.finite_setOfPred_isRoot hg).preimage Nat.cast_injective.injOn
  obtain ⟨M, hM⟩ := hfin.bddAbove
  exact ⟨M + 1, fun n hn hr ↦ absurd (hM hr) (Nat.not_le_of_gt (by omega))⟩

private lemma comp_X_sub_one_ne_zero {K : Type*} [Field K] {g : K[X]} (hg : g ≠ 0) :
    g.comp (Polynomial.X - 1) ≠ 0 := by
  intro h0
  apply hg
  have hcomp := congrArg (fun f : K[X] ↦ f.comp (Polynomial.X + 1)) h0
  rw [Polynomial.comp_assoc] at hcomp
  simpa using hcomp

private lemma inv_factorial_rec {K : Type*} [Field K] [CharZero K] (k : ℕ) :
    (Polynomial.X + 1).eval (k : K) * (((k + 1)! : ℕ) : K)⁻¹ =
      (1 : K[X]).eval (k : K) * ((k ! : ℕ) : K)⁻¹ := by
  have hk_fac : (k ! : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1 : (k : K) + 1 ≠ 0 := by
    simpa [Nat.cast_add, Nat.cast_one] using Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  field_simp [hk_fac, hk1]

/-- Forward-difference step for Gosper's equation: if `b(k) * u(k + 1) = a(k) * u(k)` and
`x(X + 1) * a(X) - x(X) * b(X - 1) = c(X)`, then `s(k) = x(k) * b(k - 1) * u(k)` satisfies
`s(k + 1) - s(k) = c(k) * u(k)` for every `k : ℕ`. -/
theorem gosper_poly_step {K : Type*} [Field K] {a b c x : K[X]} {u : ℕ → K}
    (hurec : ∀ k : ℕ, b.eval (k : K) * u (k + 1) = a.eval (k : K) * u k)
    (hx : x.comp (Polynomial.X + 1) * a - x * b.comp (Polynomial.X - 1) = c) (k : ℕ) :
    let s : ℕ → K := fun m ↦ x.eval (m : K) * b.eval ((m : K) - 1) * u m
    s (k + 1) - s k = c.eval (k : K) * u k := by
  intro s
  have hev := congrArg (Polynomial.eval (k : K)) hx
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_comp,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one] at hev
  dsimp only [s]
  rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  calc x.eval ((k : K) + 1) * b.eval (k : K) * u (k + 1) -
        x.eval (k : K) * b.eval ((k : K) - 1) * u k
      = x.eval ((k : K) + 1) * (b.eval (k : K) * u (k + 1)) -
          x.eval (k : K) * b.eval ((k : K) - 1) * u k := by ring
    _ = (x.eval ((k : K) + 1) * a.eval (k : K) -
          x.eval (k : K) * b.eval ((k : K) - 1)) * u k := by rw [hurec k]; ring
    _ = c.eval (k : K) * u k := by rw [hev]

/-- Finite-range telescoping sum for a polynomial solution `x` of Gosper's equation:
`∑ k ∈ Finset.range n, c(k) * u(k) = x(n) * b(n - 1) * u(n) - x(0) * b(-1) * u(0)`. -/
theorem sum_range_eq_of_gosper_poly {K : Type*} [Field K] {a b c x : K[X]} {u : ℕ → K}
    (hurec : ∀ k : ℕ, b.eval (k : K) * u (k + 1) = a.eval (k : K) * u k)
    (hx : x.comp (Polynomial.X + 1) * a - x * b.comp (Polynomial.X - 1) = c) (n : ℕ) :
    ∑ k ∈ Finset.range n, c.eval (k : K) * u k =
      x.eval (n : K) * b.eval ((n : K) - 1) * u n - x.eval 0 * b.eval (-1) * u 0 := by
  let s : ℕ → K := fun m ↦ x.eval (m : K) * b.eval ((m : K) - 1) * u m
  rw [Finset.sum_congr rfl fun k _ ↦ (gosper_poly_step hurec hx k).symm, Finset.sum_range_sub s n]
  simp [s]

/-- Over a characteristic-zero field, if `a ≠ 0`, `x ≠ 0`, `b(k) ≠ 0`, `u(k) ≠ 0`, and
`b(k) * u(k + 1) = a(k) * u(k)` for all `k : ℕ`, then `s(k) = x(k) * b(k - 1) * u(k)` is
hypergeometric. -/
theorem isHypergeometric_gosper_antidifference {K : Type*} [Field K] [CharZero K]
    {a b x : K[X]} (ha : a ≠ 0) (hb : ∀ k : ℕ, b.eval (k : K) ≠ 0) (hx : x ≠ 0)
    {u : ℕ → K} (hu0 : ∀ k : ℕ, u k ≠ 0)
    (hurec : ∀ k : ℕ, b.eval (k : K) * u (k + 1) = a.eval (k : K) * u k) :
    Seq.IsHypergeometric (fun k : ℕ ↦ x.eval (k : K) * b.eval ((k : K) - 1) * u k) := by
  obtain ⟨Nx, hNx⟩ := exists_nat_eval_ne_zero hx
  obtain ⟨Na, hNa⟩ := exists_nat_eval_ne_zero ha
  let k₀ := max (max Nx Na) 1
  let P : K[X] := x.comp (Polynomial.X + 1) * a
  let Q : K[X] := x * b.comp (Polynomial.X - 1)
  have hQ_eval : ∀ k : ℕ, k₀ ≤ k → Q.eval (k : K) ≠ 0 := by
    intro k hk
    have hk1 : 1 ≤ k := (le_max_right _ 1).trans hk
    have hkx : Nx ≤ k := (le_max_left Nx Na).trans ((le_max_left _ 1).trans hk)
    have hcast : ((k : K) - 1) = ((k - 1 : ℕ) : K) := by rw [Nat.cast_sub hk1, Nat.cast_one]
    simp only [Q, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_one, hcast]
    exact mul_ne_zero (hNx k hkx) (hb (k - 1))
  have hs0 : x.eval (k₀ : K) * b.eval ((k₀ : K) - 1) * u k₀ ≠ 0 := by
    have hQ := hQ_eval k₀ le_rfl
    simp only [Q, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_one] at hQ
    exact mul_ne_zero hQ (hu0 k₀)
  refine (Seq.hasRationalRatioFrom_of_rec_init (p := P) (q := Q) (k₀ := k₀)
    hs0 (fun k hk ↦ ?_) hQ_eval (fun k _ ↦ ?_)).isHypergeometric
  · have hkx1 : Nx ≤ k + 1 :=
      (le_max_left Nx Na).trans ((le_max_left _ 1).trans (hk.trans (Nat.le_succ k)))
    have hka : Na ≤ k := (le_max_right Nx Na).trans ((le_max_left _ 1).trans hk)
    dsimp only [P]
    rw [Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one, ← Nat.cast_one, ← Nat.cast_add]
    exact mul_ne_zero (hNx (k + 1) hkx1) (hNa k hka)
  · simp only [P, Q, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, Nat.cast_add, Nat.cast_one,
      add_sub_cancel_right]
    calc (x.eval (k : K) * b.eval ((k : K) - 1)) *
          (x.eval ((k : K) + 1) * b.eval (k : K) * u (k + 1))
        = (x.eval (k : K) * b.eval ((k : K) - 1)) *
            (x.eval ((k : K) + 1) * (b.eval (k : K) * u (k + 1))) := by ring
      _ = (x.eval ((k : K) + 1) * a.eval (k : K)) *
            (x.eval (k : K) * b.eval ((k : K) - 1) * u k) := by rw [hurec k]; ring

/-- Over a characteristic-zero field, if `x : K[X]` solves
`x(X + 1) * a(X) - x(X) * b(X - 1) = c(X)`, then `c(k) * u(k)` is Gosper summable. -/
theorem isGosperSummable_of_gosper_poly {K : Type*} [Field K] [CharZero K]
    {a b c x : K[X]} (ha : a ≠ 0) (hb : ∀ k : ℕ, b.eval (k : K) ≠ 0)
    {u : ℕ → K} (hu0 : ∀ k : ℕ, u k ≠ 0)
    (hurec : ∀ k : ℕ, b.eval (k : K) * u (k + 1) = a.eval (k : K) * u k)
    (hx : x.comp (Polynomial.X + 1) * a - x * b.comp (Polynomial.X - 1) = c) :
    IsGosperSummable (fun k ↦ c.eval (k : K) * u k) := by
  by_cases hc : c = 0
  · have ht0 : (fun k : ℕ ↦ c.eval (k : K) * u k) = 0 := by ext k; simp [hc]
    rw [ht0]
    exact isGosperSummable_zero
  · have hx_ne : x ≠ 0 := fun hx0 ↦ hc (by rw [← hx, hx0]; simp)
    rw [isGosperSummable_iff]
    exact ⟨fun k ↦ x.eval (k : K) * b.eval ((k : K) - 1) * u k,
      isHypergeometric_gosper_antidifference ha hb hx_ne hu0 hurec, 0,
      fun k _ ↦ gosper_poly_step hurec hx k⟩

/-- **Gosper's Theorem (Kernel-Shell Decision Equivalence)**: over a characteristic-zero field
`K`, let `u : ℕ → K` satisfy `u(k) ≠ 0` and `b(k) * u(k + 1) = a(k) * u(k)` for all `k : ℕ`,
where `a ≠ 0`, `b(k) ≠ 0` for all `k : ℕ`, and `a, b` are shift-coprime. Then `c(k) * u(k)` is
Gosper summable if and only if there exists a polynomial `x : K[X]` solving
`x(X + 1) * a(X) - x(X) * b(X - 1) = c(X)`. -/
theorem gosper_theorem_iff {K : Type*} [Field K] [CharZero K]
    {a b c : K[X]} (ha : a ≠ 0) (hb : ∀ k : ℕ, b.eval (k : K) ≠ 0)
    (hcop : Polynomial.IsShiftCoprime a b) {u : ℕ → K} (hu0 : ∀ k : ℕ, u k ≠ 0)
    (hurec : ∀ k : ℕ, b.eval (k : K) * u (k + 1) = a.eval (k : K) * u k) :
    IsGosperSummable (fun k ↦ c.eval (k : K) * u k) ↔
      ∃ x : K[X], x.comp (Polynomial.X + 1) * a - x * b.comp (Polynomial.X - 1) = c := by
  refine ⟨fun ht_sum ↦ ?_, fun ⟨x, hx⟩ ↦ isGosperSummable_of_gosper_poly ha hb hu0 hurec hx⟩
  by_cases hc : c = 0
  · exact ⟨0, by simp [hc]⟩
  · obtain ⟨s, hs, N, hN⟩ := (isGosperSummable_iff_backward _).mp ht_sum
    obtain ⟨k₀, hk₀⟩ := exists_nat_eval_ne_zero hc
    let P : K[X] := c.comp (Polynomial.X + 1) * a
    let Q : K[X] := c * b
    let z : K⟮X⟯ := algebraMap K[X] K⟮X⟯ P / algebraMap K[X] K⟮X⟯ Q
    have ht_cert : Seq.HasRationalRatioFrom (fun k ↦ c.eval (k : K) * u k) k₀ z := by
      refine Seq.hasRationalRatioFrom_of_rec (fun k hk ↦ mul_ne_zero (hk₀ k hk) (hu0 k))
        (fun k hk ↦ by simp only [Q, Polynomial.eval_mul]; exact mul_ne_zero (hk₀ k hk) (hb k))
        (fun k _ ↦ ?_)
      simp only [P, Q, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_one, Nat.cast_add, Nat.cast_one]
      calc c.eval (k : K) * b.eval (k : K) * (c.eval ((k : K) + 1) * u (k + 1))
          = c.eval (k : K) * c.eval ((k : K) + 1) * (b.eval (k : K) * u (k + 1)) := by ring
        _ = c.eval ((k : K) + 1) * a.eval (k : K) * (c.eval (k : K) * u k) := by
            rw [hurec k]; ring
    have hb_ne : b ≠ 0 := fun hb0 ↦ hb 0 (by simp [hb0])
    have hdecomp : RatFunc.IsGosperDecomposition (RatFunc.translationAut (-1 : K) z)
        c (a.comp (Polynomial.X - 1)) (b.comp (Polynomial.X - 1)) := by
      rw [RatFunc.isGosperDecomposition_iff]
      refine ⟨hc, comp_X_sub_one_ne_zero hb_ne, ?_, ?_⟩
      · dsimp only [z, P, Q]
        rw [map_div₀, RatFunc.translationAut_algebraMap, RatFunc.translationAut_algebraMap,
          Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.comp_assoc]
        simp [sub_eq_add_neg]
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
    obtain ⟨fPoly, hfPoly⟩ :=
      Seq.exists_gosperPoly_of_hypergeometric_antidifference ht_cert hs ⟨N, hN⟩ hdecomp
    rw [Polynomial.isGosperPolySolution_iff] at hfPoly
    refine ⟨fPoly.comp (Polynomial.X - 1), ?_⟩
    have hf_shift : (fPoly.comp (Polynomial.X - 1)).comp (Polynomial.X + 1) = fPoly := by
      simp [Polynomial.comp_assoc]
    have ha_shift : (a.comp (Polynomial.X - 1)).comp (Polynomial.X + 1) = a := by
      simp [Polynomial.comp_assoc]
    rw [ha_shift] at hfPoly
    rw [hf_shift, mul_comm fPoly a, mul_comm (fPoly.comp (Polynomial.X - 1)) _]
    exact hfPoly

/-- Concrete factorial example: `x = -1` solves the Gosper equation
`x(X + 1) * 1 - x(X) * (X + 1 - 1) = X - 1`, and for all `n : ℕ`,
`∑ k ∈ Finset.range (n + 1), ((k : K) - 1) / (k ! : K) = -1 / (n ! : K)`. -/
theorem gosper_example_sub_one_div_factorial {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    ((-1 : K[X]).comp (Polynomial.X + 1) * (1 : K[X]) -
      (-1 : K[X]) * (Polynomial.X + 1).comp (Polynomial.X - 1) = Polynomial.X - 1) ∧
    (∑ k ∈ Finset.range (n + 1), ((k : K) - 1) / (k ! : K) = -1 / (n ! : K)) := by
  have hx : (-1 : K[X]).comp (Polynomial.X + 1) * (1 : K[X]) -
      (-1 : K[X]) * (Polynomial.X + 1).comp (Polynomial.X - 1) = Polynomial.X - 1 := by
    simp only [Polynomial.neg_comp, Polynomial.one_comp, Polynomial.add_comp, Polynomial.X_comp]
    ring
  refine ⟨hx, ?_⟩
  let u : ℕ → K := fun k ↦ (k ! : K)⁻¹
  have hsum := sum_range_eq_of_gosper_poly (u := u) (inv_factorial_rec (K := K)) hx (n + 1)
  have hsum_lhs : ∑ k ∈ Finset.range (n + 1), (Polynomial.X - 1 : K[X]).eval (k : K) * u k =
      ∑ k ∈ Finset.range (n + 1), ((k : K) - 1) / (k ! : K) :=
    Finset.sum_congr rfl fun k _ ↦ by simp [u, div_eq_mul_inv]
  rw [hsum_lhs] at hsum
  rw [hsum]
  have hn_fac : (n ! : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn1 : (n : K) + 1 ≠ 0 := by
    simpa [Nat.cast_add, Nat.cast_one] using Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  dsimp only [u]
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  simp only [Polynomial.eval_neg, Polynomial.eval_one, Polynomial.eval_add, Polynomial.eval_X]
  field_simp [hn_fac, hn1]; ring

/-- The sequence `k ↦ ((k : K) - 1) / (k ! : K)` is Gosper summable over any characteristic-zero
field `K`. -/
theorem isGosperSummable_sub_one_div_factorial {K : Type*} [Field K] [CharZero K] :
    IsGosperSummable (fun k : ℕ ↦ ((k : K) - 1) / (k ! : K)) := by
  have hgs := isGosperSummable_of_gosper_poly (one_ne_zero (α := K[X]))
    (fun k ↦ by simpa [Nat.cast_add, Nat.cast_one] using
      Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k) : ∀ k : ℕ, (Polynomial.X + 1).eval (k : K) ≠ 0)
    (fun k ↦ inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)))
    (inv_factorial_rec (K := K)) (gosper_example_sub_one_div_factorial (K := K) 0).1
  simpa [div_eq_mul_inv] using hgs

end GosperTheorem

/-! ### 3. Rising-factorial difference operators and degree rigidity -/

section DifferenceOperators

variable {K : Type*} [Field K]

/-- Linear polynomial difference operator associated with `z ^ k / a^{\overline{k}}`:
`gosperOpInvPoch a z x = C z * x(X + 1) - (X + C (a - 1)) * x(X)`. -/
noncomputable def gosperOpInvPoch (a z : K) (x : K[X]) : K[X] :=
  Polynomial.C z * x.comp (Polynomial.X + 1) - (Polynomial.X + Polynomial.C (a - 1)) * x

/-- Definitional formula for `gosperOpInvPoch`. -/
theorem gosperOpInvPoch_def (a z : K) (x : K[X]) :
    gosperOpInvPoch a z x =
      Polynomial.C z * x.comp (Polynomial.X + 1) - (Polynomial.X + Polynomial.C (a - 1)) * x :=
  rfl

/-- Evaluation characterization of `gosperOpInvPoch`. -/
@[simp, grind =]
theorem gosperOpInvPoch_apply (a z : K) (x : K[X]) :
    gosperOpInvPoch a z x =
      Polynomial.C z * x.comp (Polynomial.X + 1) - (Polynomial.X + Polynomial.C (a - 1)) * x :=
  rfl

/-- `gosperOpInvPoch a z` maps `0` to `0`. -/
theorem gosperOpInvPoch_zero (a z : K) : gosperOpInvPoch a z 0 = 0 := by simp

/-- `gosperOpInvPoch a z` is additive. -/
theorem gosperOpInvPoch_add (a z : K) (x₁ x₂ : K[X]) :
    gosperOpInvPoch a z (x₁ + x₂) = gosperOpInvPoch a z x₁ + gosperOpInvPoch a z x₂ := by
  simp only [gosperOpInvPoch_apply, Polynomial.add_comp]; ring

/-- `gosperOpInvPoch a z` preserves subtraction. -/
theorem gosperOpInvPoch_sub (a z : K) (x₁ x₂ : K[X]) :
    gosperOpInvPoch a z (x₁ - x₂) = gosperOpInvPoch a z x₁ - gosperOpInvPoch a z x₂ := by
  simp only [gosperOpInvPoch_apply, Polynomial.sub_comp]; ring

/-- `gosperOpInvPoch a z` preserves negation. -/
theorem gosperOpInvPoch_neg (a z : K) (x : K[X]) :
    gosperOpInvPoch a z (-x) = -gosperOpInvPoch a z x := by
  simp only [gosperOpInvPoch_apply, Polynomial.neg_comp]; ring

/-- `gosperOpInvPoch a z` commutes with constant polynomial multiplication. -/
theorem gosperOpInvPoch_C_mul (a z c : K) (x : K[X]) :
    gosperOpInvPoch a z (Polynomial.C c * x) = Polynomial.C c * gosperOpInvPoch a z x := by
  simp only [gosperOpInvPoch_apply, Polynomial.mul_comp, Polynomial.C_comp]; ring

/-- Linear polynomial difference operator associated with `z ^ k * a^{\overline{k}}`:
`gosperOpPoch a z x = C z * (X + C a) * x(X + 1) - x(X)`. -/
noncomputable def gosperOpPoch (a z : K) (x : K[X]) : K[X] :=
  Polynomial.C z * (Polynomial.X + Polynomial.C a) * x.comp (Polynomial.X + 1) - x

/-- Definitional formula for `gosperOpPoch`. -/
theorem gosperOpPoch_def (a z : K) (x : K[X]) :
    gosperOpPoch a z x =
      Polynomial.C z * (Polynomial.X + Polynomial.C a) * x.comp (Polynomial.X + 1) - x :=
  rfl

/-- Evaluation characterization of `gosperOpPoch`. -/
@[simp, grind =]
theorem gosperOpPoch_apply (a z : K) (x : K[X]) :
    gosperOpPoch a z x =
      Polynomial.C z * (Polynomial.X + Polynomial.C a) * x.comp (Polynomial.X + 1) - x :=
  rfl

/-- `gosperOpPoch a z` maps `0` to `0`. -/
theorem gosperOpPoch_zero (a z : K) : gosperOpPoch a z 0 = 0 := by simp

/-- `gosperOpPoch a z` is additive. -/
theorem gosperOpPoch_add (a z : K) (x₁ x₂ : K[X]) :
    gosperOpPoch a z (x₁ + x₂) = gosperOpPoch a z x₁ + gosperOpPoch a z x₂ := by
  simp only [gosperOpPoch_apply, Polynomial.add_comp]; ring

/-- `gosperOpPoch a z` preserves subtraction. -/
theorem gosperOpPoch_sub (a z : K) (x₁ x₂ : K[X]) :
    gosperOpPoch a z (x₁ - x₂) = gosperOpPoch a z x₁ - gosperOpPoch a z x₂ := by
  simp only [gosperOpPoch_apply, Polynomial.sub_comp]; ring

/-- `gosperOpPoch a z` preserves negation. -/
theorem gosperOpPoch_neg (a z : K) (x : K[X]) :
    gosperOpPoch a z (-x) = -gosperOpPoch a z x := by
  simp only [gosperOpPoch_apply, Polynomial.neg_comp]; ring

/-- `gosperOpPoch a z` commutes with constant polynomial multiplication. -/
theorem gosperOpPoch_C_mul (a z c : K) (x : K[X]) :
    gosperOpPoch a z (Polynomial.C c * x) = Polynomial.C c * gosperOpPoch a z x := by
  simp only [gosperOpPoch_apply, Polynomial.mul_comp, Polynomial.C_comp]; ring

private lemma natDegree_comp_X_add_one (x : K[X]) :
    (x.comp (Polynomial.X + 1)).natDegree = x.natDegree := by
  rw [Polynomial.natDegree_comp, ← Polynomial.C_1, Polynomial.natDegree_X_add_C, mul_one]

private lemma natDegree_C_mul_X_pow_le (c : K) (k : ℕ) :
    (Polynomial.C c * Polynomial.X ^ k).natDegree ≤ k :=
  (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le k)

/-- Degree-shift rigidity for `gosperOpInvPoch`: for `z ≠ 0` and `x ≠ 0`,
`(gosperOpInvPoch a z x).natDegree = x.natDegree + 1`. -/
theorem natDegree_gosperOpInvPoch {a z : K} (hz : z ≠ 0) {x : K[X]} (hx : x ≠ 0) :
    (gosperOpInvPoch a z x).natDegree = x.natDegree + 1 := by
  rw [gosperOpInvPoch_def]
  have hdeg1 : (Polynomial.C z * x.comp (Polynomial.X + 1)).natDegree = x.natDegree := by
    rw [Polynomial.natDegree_C_mul hz, natDegree_comp_X_add_one]
  have hdeg2 : ((Polynomial.X + Polynomial.C (a - 1)) * x).natDegree = x.natDegree + 1 := by
    rw [Polynomial.natDegree_mul (Polynomial.X_add_C_ne_zero (a - 1)) hx,
      Polynomial.natDegree_X_add_C, add_comm]
  rw [Polynomial.natDegree_sub_eq_right_of_natDegree_lt (by omega)]
  exact hdeg2

/-- Degree-shift rigidity for `gosperOpPoch`: for `z ≠ 0` and `x ≠ 0`,
`(gosperOpPoch a z x).natDegree = x.natDegree + 1`. -/
theorem natDegree_gosperOpPoch {a z : K} (hz : z ≠ 0) {x : K[X]} (hx : x ≠ 0) :
    (gosperOpPoch a z x).natDegree = x.natDegree + 1 := by
  rw [gosperOpPoch_def]
  have hcz_ne : Polynomial.C z * (Polynomial.X + Polynomial.C a) ≠ 0 :=
    mul_ne_zero (Polynomial.C_ne_zero.mpr hz) (Polynomial.X_add_C_ne_zero a)
  have hcomp_ne : x.comp (Polynomial.X + 1) ≠ 0 := by
    intro h0
    apply hx
    have hcomp := congrArg (fun f : K[X] ↦ f.comp (Polynomial.X - 1)) h0
    rw [Polynomial.comp_assoc] at hcomp
    simpa using hcomp
  have hdeg1 :
      (Polynomial.C z * (Polynomial.X + Polynomial.C a) * x.comp (Polynomial.X + 1)).natDegree =
        x.natDegree + 1 := by
    rw [Polynomial.natDegree_mul hcz_ne hcomp_ne, Polynomial.natDegree_C_mul hz,
      Polynomial.natDegree_X_add_C, natDegree_comp_X_add_one, add_comm]
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by omega)]
  exact hdeg1

/-- For `z ≠ 0`, `gosperOpInvPoch a z x = C β` if and only if `x = 0` and `β = 0`. -/
theorem gosperOpInvPoch_eq_C_iff {a z : K} (hz : z ≠ 0) (x : K[X]) (β : K) :
    gosperOpInvPoch a z x = Polynomial.C β ↔ x = 0 ∧ β = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hx0 : x = 0 := by
      by_contra hx
      have hdeg := natDegree_gosperOpInvPoch (a := a) hz hx
      rw [h, Polynomial.natDegree_C] at hdeg
      omega
    refine ⟨hx0, ?_⟩
    rw [hx0, gosperOpInvPoch_zero] at h
    exact Polynomial.C_eq_zero.mp h.symm
  · rintro ⟨rfl, rfl⟩
    simp

/-- For `z ≠ 0`, `gosperOpPoch a z x = C β` if and only if `x = 0` and `β = 0`. -/
theorem gosperOpPoch_eq_C_iff {a z : K} (hz : z ≠ 0) (x : K[X]) (β : K) :
    gosperOpPoch a z x = Polynomial.C β ↔ x = 0 ∧ β = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hx0 : x = 0 := by
      by_contra hx
      have hdeg := natDegree_gosperOpPoch (a := a) hz hx
      rw [h, Polynomial.natDegree_C] at hdeg
      omega
    refine ⟨hx0, ?_⟩
    rw [hx0, gosperOpPoch_zero] at h
    exact Polynomial.C_eq_zero.mp h.symm
  · rintro ⟨rfl, rfl⟩
    simp

/-- Uniqueness of the constant term `β : K` such that `X ^ d - C β` lies in the image of
`gosperOpInvPoch a z` (for `z ≠ 0`). -/
theorem unique_const_gosperOpInvPoch {a z : K} (hz : z ≠ 0) (d : ℕ) {β₁ β₂ : K}
    (h₁ : ∃ x₁ : K[X], gosperOpInvPoch a z x₁ = Polynomial.X ^ d - Polynomial.C β₁)
    (h₂ : ∃ x₂ : K[X], gosperOpInvPoch a z x₂ = Polynomial.X ^ d - Polynomial.C β₂) :
    β₁ = β₂ := by
  obtain ⟨x₁, hx₁⟩ := h₁
  obtain ⟨x₂, hx₂⟩ := h₂
  have hsub : gosperOpInvPoch a z (x₁ - x₂) = Polynomial.C (β₂ - β₁) := by
    rw [gosperOpInvPoch_sub, hx₁, hx₂, map_sub]; ring
  exact (sub_eq_zero.mp ((gosperOpInvPoch_eq_C_iff hz (x₁ - x₂) (β₂ - β₁)).mp hsub).2).symm

/-- Uniqueness of the constant term `β : K` such that `X ^ d - C β` lies in the image of
`gosperOpPoch a z` (for `z ≠ 0`). -/
theorem unique_const_gosperOpPoch {a z : K} (hz : z ≠ 0) (d : ℕ) {β₁ β₂ : K}
    (h₁ : ∃ x₁ : K[X], gosperOpPoch a z x₁ = Polynomial.X ^ d - Polynomial.C β₁)
    (h₂ : ∃ x₂ : K[X], gosperOpPoch a z x₂ = Polynomial.X ^ d - Polynomial.C β₂) :
    β₁ = β₂ := by
  obtain ⟨x₁, hx₁⟩ := h₁
  obtain ⟨x₂, hx₂⟩ := h₂
  have hsub : gosperOpPoch a z (x₁ - x₂) = Polynomial.C (β₂ - β₁) := by
    rw [gosperOpPoch_sub, hx₁, hx₂, map_sub]; ring
  exact (sub_eq_zero.mp ((gosperOpPoch_eq_C_iff hz (x₁ - x₂) (β₂ - β₁)).mp hsub).2).symm

private lemma exists_add_C_of_step (L : K[X] → K[X])
    (hadd : ∀ x y : K[X], L (x + y) = L x + L y)
    (hstep : ∀ k : ℕ, ∀ c : K, ∃ y : K[X],
      (Polynomial.C c * Polynomial.X ^ (k + 1) - L y).natDegree ≤ k) :
    ∀ m : ℕ, ∀ q : K[X], q.natDegree ≤ m →
      ∃ y : K[X], ∃ α : K, q = L y + Polynomial.C α := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro q hqm
    by_cases hq0 : q.natDegree = 0
    · obtain ⟨α, hα⟩ := Polynomial.natDegree_eq_zero.mp hq0
      have hL0 : L 0 = 0 := add_left_cancel (a := L 0) (by simpa using (hadd 0 0).symm)
      exact ⟨0, α, by rw [hL0, zero_add, hα]⟩
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hq0
      obtain ⟨y₀, hy₀⟩ := hstep k q.leadingCoeff
      let q' : K[X] := q - L y₀
      have hdecomp : q' = q.eraseLead +
          (Polynomial.C q.leadingCoeff * Polynomial.X ^ (k + 1) - L y₀) := by
        have hq : q = q.eraseLead + Polynomial.C q.leadingCoeff * Polynomial.X ^ (k + 1) := by
          simpa [hk] using (Polynomial.eraseLead_add_C_mul_X_pow q).symm
        dsimp only [q']
        conv_lhs => rw [hq]
        ring
      have hdeg_erase : q.eraseLead.natDegree ≤ k := by
        have := Polynomial.eraseLead_natDegree_le q
        omega
      have hdeg_q' : q'.natDegree ≤ k := by
        rw [hdecomp]
        exact (Polynomial.natDegree_add_le _ _).trans (max_le hdeg_erase hy₀)
      obtain ⟨y₁, α, hy₁⟩ := ih k (by omega) q' hdeg_q'
      refine ⟨y₀ + y₁, α, ?_⟩
      rw [hadd, show q = q' + L y₀ from by dsimp only [q']; ring, hy₁]
      ring

/-- Existence of a constant term `β : K` and polynomial `x : K[X]` solving
`gosperOpInvPoch a z x = X ^ d - C β`. -/
theorem exists_const_gosperOpInvPoch (a z : K) (d : ℕ) :
    ∃ β : K, ∃ x : K[X], gosperOpInvPoch a z x = Polynomial.X ^ d - Polynomial.C β := by
  have hstep : ∀ k : ℕ, ∀ c : K, ∃ y : K[X],
      (Polynomial.C c * Polynomial.X ^ (k + 1) - gosperOpInvPoch a z y).natDegree ≤ k := by
    intro k c
    refine ⟨-(Polynomial.C c * Polynomial.X ^ k), ?_⟩
    have heq : Polynomial.C c * Polynomial.X ^ (k + 1) -
        gosperOpInvPoch a z (-(Polynomial.C c * Polynomial.X ^ k)) =
        Polynomial.C (c * z) * (Polynomial.X + 1) ^ k -
          Polynomial.C (c * (a - 1)) * Polynomial.X ^ k := by
      rw [gosperOpInvPoch_apply, Polynomial.neg_comp, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp]
      simp only [Polynomial.C_mul]
      ring
    have hdeg1 : (Polynomial.C (c * z) * (Polynomial.X + 1 : K[X]) ^ k).natDegree ≤ k := by
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      rw [Polynomial.natDegree_pow, ← Polynomial.C_1, Polynomial.natDegree_X_add_C, mul_one]
    rw [heq]
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le hdeg1 (natDegree_C_mul_X_pow_le _ k))
  obtain ⟨x, β, hx⟩ := exists_add_C_of_step (gosperOpInvPoch a z) (gosperOpInvPoch_add a z)
    hstep d (Polynomial.X ^ d) (Polynomial.natDegree_X_pow_le d)
  exact ⟨β, x, eq_sub_of_add_eq hx.symm⟩

/-- Unique existence of the constant term `β : K` such that `X ^ d - C β` lies in the image of
`gosperOpInvPoch a z` (for `z ≠ 0`). -/
theorem existsUnique_const_gosperOpInvPoch {a z : K} (hz : z ≠ 0) (d : ℕ) :
    ∃! β : K, ∃ x : K[X], gosperOpInvPoch a z x = Polynomial.X ^ d - Polynomial.C β := by
  obtain ⟨β, hβ⟩ := exists_const_gosperOpInvPoch a z d
  exact ⟨β, hβ, fun β' hβ' ↦ unique_const_gosperOpInvPoch hz d hβ' hβ⟩

/-- Existence of a constant term `β : K` and polynomial `x : K[X]` solving
`gosperOpPoch a z x = X ^ d - C β` (for `z ≠ 0`). -/
theorem exists_const_gosperOpPoch {a z : K} (hz : z ≠ 0) (d : ℕ) :
    ∃ β : K, ∃ x : K[X], gosperOpPoch a z x = Polynomial.X ^ d - Polynomial.C β := by
  have hstep : ∀ k : ℕ, ∀ c : K, ∃ y : K[X],
      (Polynomial.C c * Polynomial.X ^ (k + 1) - gosperOpPoch a z y).natDegree ≤ k := by
    intro k c
    let u : K[X] := (Polynomial.X + 1) ^ k
    have hu_deg : u.natDegree = k := by
      dsimp only [u]
      rw [Polynomial.natDegree_pow, ← Polynomial.C_1, Polynomial.natDegree_X_add_C, mul_one]
    have hu_decomp : u = u.eraseLead + Polynomial.X ^ k := by
      have hm1 : u.Monic := (Polynomial.monic_X_add_C 1).pow k
      simpa [hm1.leadingCoeff, hu_deg] using (Polynomial.eraseLead_add_C_mul_X_pow u).symm
    refine ⟨Polynomial.C (c * z⁻¹) * Polynomial.X ^ k, ?_⟩
    have hcz : Polynomial.C z * Polynomial.C (c * z⁻¹) = Polynomial.C c := by
      rw [← Polynomial.C_mul, mul_left_comm, mul_inv_cancel₀ hz, mul_one]
    have heq : Polynomial.C c * Polynomial.X ^ (k + 1) -
        gosperOpPoch a z (Polynomial.C (c * z⁻¹) * Polynomial.X ^ k) =
        -Polynomial.C c * (Polynomial.X + Polynomial.C a) * u.eraseLead -
          Polynomial.C (c * a) * Polynomial.X ^ k + Polynomial.C (c * z⁻¹) * Polynomial.X ^ k := by
      rw [gosperOpPoch_apply, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp]
      change Polynomial.C c * Polynomial.X ^ (k + 1) -
          (Polynomial.C z * (Polynomial.X + Polynomial.C a) * (Polynomial.C (c * z⁻¹) * u) -
            Polynomial.C (c * z⁻¹) * Polynomial.X ^ k) = _
      conv_lhs => rw [hu_decomp]
      conv_rhs => rw [Polynomial.C_mul]
      calc _ = Polynomial.C c * Polynomial.X ^ (k + 1) -
            ((Polynomial.C z * Polynomial.C (c * z⁻¹)) * (Polynomial.X + Polynomial.C a) *
              (u.eraseLead + Polynomial.X ^ k) - Polynomial.C (c * z⁻¹) * Polynomial.X ^ k) := by
            ring
        _ = _ := by rw [hcz]; ring
    have hdeg1 :
        (-Polynomial.C c * (Polynomial.X + Polynomial.C a) * u.eraseLead).natDegree ≤ k := by
      rw [neg_mul, neg_mul, Polynomial.natDegree_neg, mul_assoc]
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      rcases eq_or_ne k 0 with rfl | hk0
      · simp only [u, pow_zero, ← Polynomial.C_1, Polynomial.eraseLead_C, mul_zero,
          Polynomial.natDegree_zero, le_refl]
      · have hu_er := Polynomial.eraseLead_natDegree_le u
        rw [hu_deg] at hu_er
        refine Polynomial.natDegree_mul_le.trans ?_
        rw [Polynomial.natDegree_X_add_C]; omega
    rw [heq]
    exact (Polynomial.natDegree_add_le _ _).trans (max_le
      ((Polynomial.natDegree_sub_le _ _).trans (max_le hdeg1 (natDegree_C_mul_X_pow_le _ k)))
      (natDegree_C_mul_X_pow_le _ k))
  obtain ⟨x, β, hx⟩ := exists_add_C_of_step (gosperOpPoch a z) (gosperOpPoch_add a z)
    hstep d (Polynomial.X ^ d) (Polynomial.natDegree_X_pow_le d)
  exact ⟨β, x, eq_sub_of_add_eq hx.symm⟩

/-- Unique existence of the constant term `β : K` such that `X ^ d - C β` lies in the image of
`gosperOpPoch a z` (for `z ≠ 0`). -/
theorem existsUnique_const_gosperOpPoch {a z : K} (hz : z ≠ 0) (d : ℕ) :
    ∃! β : K, ∃ x : K[X], gosperOpPoch a z x = Polynomial.X ^ d - Polynomial.C β := by
  obtain ⟨β, hβ⟩ := exists_const_gosperOpPoch hz d
  exact ⟨β, hβ, fun β' hβ' ↦ unique_const_gosperOpPoch hz d hβ' hβ⟩

end DifferenceOperators

/-! ### 4. Rising-factorial summability characterizations and witnesses -/

section RisingFactorialSummability

/-- When `a` is not a nonpositive integer (`∀ m : ℕ, a ≠ -(m : K)`), the rising factorial
`(ascPochhammer K k).eval a` never vanishes for `k : ℕ`. -/
theorem ascPochhammer_eval_ne_zero {K : Type*} [Field K] {a : K}
    (ha : ∀ m : ℕ, a ≠ -(m : K)) (k : ℕ) :
    (ascPochhammer K k).eval a ≠ 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_ne_zero ih fun h0 ↦ ha k (eq_neg_of_add_eq_zero_left h0)

/-- Characterization of Gosper summability for `((k : K) ^ d - β) * z ^ k / a^{\overline{k}}`
in terms of the polynomial difference operator `gosperOpInvPoch a z`. -/
theorem gosperSummable_invPoch_iff_exists_poly {K : Type*} [Field K] [CharZero K]
    {a z β : K} (hz : z ≠ 0) (ha : ∀ m : ℕ, a ≠ -(m : K)) (d : ℕ) :
    IsGosperSummable (fun k : ℕ ↦ ((k : K) ^ d - β) * z ^ k / (ascPochhammer K k).eval a) ↔
      ∃ x : K[X], gosperOpInvPoch a z x = Polynomial.X ^ d - Polynomial.C β := by
  let aKer : K[X] := Polynomial.C z
  let bKer : K[X] := Polynomial.X + Polynomial.C a
  let cShell : K[X] := Polynomial.X ^ d - Polynomial.C β
  let u : ℕ → K := fun k ↦ z ^ k / (ascPochhammer K k).eval a
  have haKer : aKer ≠ 0 := Polynomial.C_ne_zero.mpr hz
  have hbKer : ∀ k : ℕ, bKer.eval (k : K) ≠ 0 := fun k h0 ↦ ha k (by
    simp only [bKer, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at h0
    exact eq_neg_of_add_eq_zero_right h0)
  have hcop : Polynomial.IsShiftCoprime aKer bKer := by
    rw [Polynomial.isShiftCoprime_iff]
    intro j
    exact ⟨Polynomial.C z⁻¹, 0, by
      rw [← Polynomial.C_mul, inv_mul_cancel₀ hz, Polynomial.C_1, zero_mul, add_zero]⟩
  have hu0 : ∀ k : ℕ, u k ≠ 0 :=
    fun k ↦ div_ne_zero (pow_ne_zero k hz) (ascPochhammer_eval_ne_zero ha k)
  have hurec : ∀ k : ℕ, bKer.eval (k : K) * u (k + 1) = aKer.eval (k : K) * u k := by
    intro k
    have hpoch : (ascPochhammer K k).eval a ≠ 0 := ascPochhammer_eval_ne_zero ha k
    have hak : a + (k : K) ≠ 0 := fun h0 ↦ ha k (eq_neg_of_add_eq_zero_left h0)
    dsimp only [u, aKer, bKer]; rw [ascPochhammer_succ_eval, pow_succ]
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    field_simp [hpoch, hak]; ring
  have hterm : (fun k : ℕ ↦ ((k : K) ^ d - β) * z ^ k / (ascPochhammer K k).eval a) =
      fun k : ℕ ↦ cShell.eval (k : K) * u k := by ext k; simp [cShell, u, mul_div_assoc']
  rw [hterm, gosper_theorem_iff haKer hbKer hcop hu0 hurec]
  refine exists_congr fun x ↦ ?_
  have hb_shift : bKer.comp (Polynomial.X - 1) = Polynomial.X + Polynomial.C (a - 1) := by
    simp only [bKer, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, map_sub, map_one]
    ring
  rw [gosperOpInvPoch_def, hb_shift]; dsimp only [aKer, cShell]; ring_nf

/-- Characterization of Gosper summability for `((k : K) ^ d - β) * z ^ k * a^{\overline{k}}`
in terms of the polynomial difference operator `gosperOpPoch a z`. -/
theorem gosperSummable_poch_iff_exists_poly {K : Type*} [Field K] [CharZero K]
    {a z β : K} (hz : z ≠ 0) (ha : ∀ m : ℕ, a ≠ -(m : K)) (d : ℕ) :
    IsGosperSummable (fun k : ℕ ↦ ((k : K) ^ d - β) * z ^ k * (ascPochhammer K k).eval a) ↔
      ∃ x : K[X], gosperOpPoch a z x = Polynomial.X ^ d - Polynomial.C β := by
  let aKer : K[X] := Polynomial.C z * (Polynomial.X + Polynomial.C a)
  let bKer : K[X] := 1
  let cShell : K[X] := Polynomial.X ^ d - Polynomial.C β
  let u : ℕ → K := fun k ↦ z ^ k * (ascPochhammer K k).eval a
  have haKer : aKer ≠ 0 := mul_ne_zero (Polynomial.C_ne_zero.mpr hz) (Polynomial.X_add_C_ne_zero a)
  have hbKer : ∀ k : ℕ, bKer.eval (k : K) ≠ 0 := fun k ↦ by simp [bKer]
  have hcop : Polynomial.IsShiftCoprime aKer bKer := Polynomial.isShiftCoprime_one_right aKer
  have hu0 : ∀ k : ℕ, u k ≠ 0 :=
    fun k ↦ mul_ne_zero (pow_ne_zero k hz) (ascPochhammer_eval_ne_zero ha k)
  have hurec : ∀ k : ℕ, bKer.eval (k : K) * u (k + 1) = aKer.eval (k : K) * u k := fun k ↦ by
    dsimp only [u, aKer, bKer]; rw [ascPochhammer_succ_eval, pow_succ]
    simp only [Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
      Polynomial.eval_X]; ring
  have hterm : (fun k : ℕ ↦ ((k : K) ^ d - β) * z ^ k * (ascPochhammer K k).eval a) =
      fun k : ℕ ↦ cShell.eval (k : K) * u k := by ext k; simp [cShell, u, mul_assoc]
  rw [hterm, gosper_theorem_iff haKer hbKer hcop hu0 hurec]
  refine exists_congr fun x ↦ ?_
  rw [gosperOpPoch_def]; dsimp only [aKer, bKer, cShell]
  simp only [Polynomial.one_comp, mul_one]; ring_nf

/-- Specialization of `gosperSummable_invPoch_iff_exists_poly` to `a = 1, z = 1`:
`((k : K) ^ d - β) / (k ! : K)` is Gosper summable if and only if
`x(X + 1) - X * x(X) = X ^ d - C β` has a polynomial solution `x : K[X]`. -/
theorem isGosperSummable_div_factorial_iff {K : Type*} [Field K] [CharZero K]
    (d : ℕ) (β : K) :
    IsGosperSummable (fun k : ℕ ↦ ((k : K) ^ d - β) / (k ! : K)) ↔
      ∃ x : K[X], x.comp (Polynomial.X + 1) - Polynomial.X * x =
        Polynomial.X ^ d - Polynomial.C β := by
  have ha1 : ∀ m : ℕ, (1 : K) ≠ -(m : K) := fun m hm ↦ Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    (by rw [Nat.cast_add, Nat.cast_one, hm, add_neg_cancel] : ((m + 1 : ℕ) : K) = 0)
  have hiff := gosperSummable_invPoch_iff_exists_poly (K := K) (a := 1) (z := 1)
    (β := β) one_ne_zero ha1 d
  rw [show (fun k : ℕ ↦ ((k : K) ^ d - β) * (1 : K) ^ k / (ascPochhammer K k).eval 1) =
    fun k : ℕ ↦ ((k : K) ^ d - β) / (k ! : K) from by ext k; simp] at hiff
  refine hiff.trans (exists_congr fun x ↦ ?_); simp

/-- Negative witness from the paper introduction: over any characteristic-zero field `K`, the
reciprocal factorial sequence `k ↦ (k ! : K)⁻¹` is not Gosper summable. -/
theorem not_isGosperSummable_inv_factorial {K : Type*} [Field K] [CharZero K] :
    ¬ IsGosperSummable (fun k : ℕ ↦ (k ! : K)⁻¹) := by
  have hterm : (fun k : ℕ ↦ (k ! : K)⁻¹) = fun k : ℕ ↦ ((k : K) ^ 0 - 0) / (k ! : K) := by
    ext k; simp
  rw [hterm, isGosperSummable_div_factorial_iff]
  rintro ⟨x, hx⟩
  have hx' : gosperOpInvPoch (1 : K) 1 x = Polynomial.C (1 : K) := by
    simpa [gosperOpInvPoch_def] using hx
  exact one_ne_zero ((gosperOpInvPoch_eq_C_iff (one_ne_zero (α := K)) x 1).mp hx').2

end RisingFactorialSummability

end Papers.arxiv_2210_13520
