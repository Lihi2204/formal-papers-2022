module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhihan Jin, István Tomon, "Ramsey numbers
   of semi-algebraic and semi-linear hypergraphs", arXiv:2208.01010,
   https://arxiv.org/abs/2208.01010, DOI: https://doi.org/10.1016/j.jctb.2023.07.002. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_01010.CupCap
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exponential Sequences and Subsampling of Cup–Cap Matrices

This module formalizes the `Δ`-exponential sequence definitions, the cup/cap subsampling lemma
(`main.tex`, lines 422–453), and the quantitative cup–cap to `Δ`-exponential submatrix extraction
in `namespace Papers.arxiv_2208_01010` under standard Lean axioms:

1. **Sign-and-monotonicity types and `Δ`-exponential sequences** (`ExpType`, `IsDeltaExpWith`,
   `IsDeltaExp`): API lemmas, constant sign, strict monotonicity / anti-monotonicity, multi-step
   geometric growth/decay (`abs_mul_pow_le`, `abs_mul_pow_lt`, `abs_lt_mul_abs`), closure under
   order embeddings, strict monotonicity of integer base-`Δ` log floors
   (`strictMono_floor_log_abs`), and interval cardinality bounds (`card_mem_Icc_le`).
2. **Stride subsampling of monotone cup/cap sequences** (`expSubseqEmb`, `expSubseq`):
   - Explicit endpoint-shift forms whenever `Δ < 2 ^ z`, including `z = ⌊log₂ Δ⌋₊ + 1` for all
     `Δ > 2` and `z = ⌈log₂ Δ⌉₊` when `Δ < 2 ^ ⌈log₂ Δ⌉₊`;
   - Unconditional `z = ⌈log₂ Δ⌉₊` forms for all `Δ > 2` (including powers of `2`, where the raw
     endpoint shift can hit equality on sequences such as `![0, 4, 6, 7, 8]` at `Δ = 4`, while
     a slightly perturbed shift achieves strict inequalities).
3. **Combined cup–cap and exponential submatrix extraction**
   (`IsCupCapMatrix.exists_deltaExp_shifts`, `exists_deltaExp_submatrix`,
   `exists_deltaExp_submatrix_large`): extracting shifted `Δ`-exponential submatrices of size
   `≥ c * (log N)^(1/q) - 1` (and `≥ c' * (log N)^(1/q)` for large `N`) from arbitrary
   row-injective real matrices.
-/

public section

namespace Papers.arxiv_2208_01010

open Finset

/-! ### 1. `Δ`-Exponential Sequences and Structural Properties -/

section DeltaExpDefs

/-- The four sign-and-growth types `{+, -} × {↗, ↘}` for `Δ`-exponential sequences. -/
inductive ExpType : Type
  | posInc
  | posDec
  | negInc
  | negDec
  deriving DecidableEq, Repr

/-- Flip the sign component of an `ExpType`, preserving growth/decay of absolute values. -/
@[expose] def ExpType.neg : ExpType → ExpType
  | .posInc => .negInc
  | .posDec => .negDec
  | .negInc => .posInc
  | .negDec => .posDec

@[simp, grind =] theorem ExpType.neg_posInc : ExpType.posInc.neg = .negInc := rfl
@[simp, grind =] theorem ExpType.neg_posDec : ExpType.posDec.neg = .negDec := rfl
@[simp, grind =] theorem ExpType.neg_negInc : ExpType.negInc.neg = .posInc := rfl
@[simp, grind =] theorem ExpType.neg_negDec : ExpType.negDec.neg = .posDec := rfl

@[simp, grind =]
theorem ExpType.neg_neg (τ : ExpType) : τ.neg.neg = τ := by
  cases τ <;> rfl

/-- A sequence `x : Fin N → ℝ` is `(Δ, τ)`-exponential if consecutive terms satisfy the strict
positivity and factor-`Δ` growth or decay inequalities specified by `τ`. -/
def IsDeltaExpWith {N : ℕ} (Δ : ℝ) (τ : ExpType) (x : Fin N → ℝ) : Prop :=
  match τ with
  | .posInc =>
      ∀ (i : Fin N) (hi : i.1 + 1 < N), 0 < Δ * x i ∧ Δ * x i < x ⟨i.1 + 1, hi⟩
  | .posDec =>
      ∀ (i : Fin N) (hi : i.1 + 1 < N),
        0 < Δ * x ⟨i.1 + 1, hi⟩ ∧ Δ * x ⟨i.1 + 1, hi⟩ < x i
  | .negInc =>
      ∀ (i : Fin N) (hi : i.1 + 1 < N), 0 < Δ * (-x i) ∧ Δ * (-x i) < -x ⟨i.1 + 1, hi⟩
  | .negDec =>
      ∀ (i : Fin N) (hi : i.1 + 1 < N),
        0 < Δ * (-x ⟨i.1 + 1, hi⟩) ∧ Δ * (-x ⟨i.1 + 1, hi⟩) < -x i

theorem isDeltaExpWith_def {N : ℕ} (Δ : ℝ) (τ : ExpType) (x : Fin N → ℝ) :
    IsDeltaExpWith Δ τ x =
      match τ with
      | .posInc =>
          ∀ (i : Fin N) (hi : i.1 + 1 < N), 0 < Δ * x i ∧ Δ * x i < x ⟨i.1 + 1, hi⟩
      | .posDec =>
          ∀ (i : Fin N) (hi : i.1 + 1 < N),
            0 < Δ * x ⟨i.1 + 1, hi⟩ ∧ Δ * x ⟨i.1 + 1, hi⟩ < x i
      | .negInc =>
          ∀ (i : Fin N) (hi : i.1 + 1 < N), 0 < Δ * (-x i) ∧ Δ * (-x i) < -x ⟨i.1 + 1, hi⟩
      | .negDec =>
          ∀ (i : Fin N) (hi : i.1 + 1 < N),
            0 < Δ * (-x ⟨i.1 + 1, hi⟩) ∧ Δ * (-x ⟨i.1 + 1, hi⟩) < -x i := by rfl

@[simp, grind =]
theorem isDeltaExpWith_posInc_iff {N : ℕ} {Δ : ℝ} {x : Fin N → ℝ} :
    IsDeltaExpWith Δ .posInc x ↔
      ∀ (i : Fin N) (hi : i.1 + 1 < N), 0 < Δ * x i ∧ Δ * x i < x ⟨i.1 + 1, hi⟩ :=
  Iff.rfl

@[simp, grind =]
theorem isDeltaExpWith_posDec_iff {N : ℕ} {Δ : ℝ} {x : Fin N → ℝ} :
    IsDeltaExpWith Δ .posDec x ↔
      ∀ (i : Fin N) (hi : i.1 + 1 < N),
        0 < Δ * x ⟨i.1 + 1, hi⟩ ∧ Δ * x ⟨i.1 + 1, hi⟩ < x i :=
  Iff.rfl

@[simp, grind =]
theorem isDeltaExpWith_negInc_iff {N : ℕ} {Δ : ℝ} {x : Fin N → ℝ} :
    IsDeltaExpWith Δ .negInc x ↔
      ∀ (i : Fin N) (hi : i.1 + 1 < N), 0 < Δ * (-x i) ∧ Δ * (-x i) < -x ⟨i.1 + 1, hi⟩ :=
  Iff.rfl

@[simp, grind =]
theorem isDeltaExpWith_negDec_iff {N : ℕ} {Δ : ℝ} {x : Fin N → ℝ} :
    IsDeltaExpWith Δ .negDec x ↔
      ∀ (i : Fin N) (hi : i.1 + 1 < N),
        0 < Δ * (-x ⟨i.1 + 1, hi⟩) ∧ Δ * (-x ⟨i.1 + 1, hi⟩) < -x i :=
  Iff.rfl

/-- A sequence `x : Fin N → ℝ` is `Δ`-exponential if it is `(Δ, τ)`-exponential for some
`τ : ExpType`. -/
def IsDeltaExp {N : ℕ} (Δ : ℝ) (x : Fin N → ℝ) : Prop :=
  ∃ τ : ExpType, IsDeltaExpWith Δ τ x

theorem isDeltaExp_def {N : ℕ} (Δ : ℝ) (x : Fin N → ℝ) :
    IsDeltaExp Δ x = ∃ τ : ExpType, IsDeltaExpWith Δ τ x := by rfl

@[simp, grind =]
theorem isDeltaExp_iff {N : ℕ} {Δ : ℝ} {x : Fin N → ℝ} :
    IsDeltaExp Δ x ↔ ∃ τ : ExpType, IsDeltaExpWith Δ τ x :=
  Iff.rfl

theorem isDeltaExpWith_neg_iff {N : ℕ} {Δ : ℝ} {τ : ExpType} {x : Fin N → ℝ} :
    IsDeltaExpWith Δ τ.neg (fun j ↦ -x j) ↔ IsDeltaExpWith Δ τ x := by
  cases τ <;> simp

theorem IsDeltaExpWith.neg {N : ℕ} {Δ : ℝ} {τ : ExpType} {x : Fin N → ℝ}
    (hx : IsDeltaExpWith Δ τ x) : IsDeltaExpWith Δ τ.neg (fun j ↦ -x j) :=
  isDeltaExpWith_neg_iff.mpr hx

theorem isDeltaExp_neg_iff {N : ℕ} {Δ : ℝ} {x : Fin N → ℝ} :
    IsDeltaExp Δ (fun j ↦ -x j) ↔ IsDeltaExp Δ x := by
  constructor
  · rintro ⟨τ, hτ⟩
    refine ⟨τ.neg, ?_⟩
    have h := hτ.neg
    simpa using h
  · rintro ⟨τ, hτ⟩
    exact ⟨τ.neg, hτ.neg⟩

/-- Constant sign of a `(Δ, τ)`-exponential sequence of length `N ≥ 2` for `Δ > 0`. -/
theorem IsDeltaExpWith.const_sign {N : ℕ} (hN : 2 ≤ N) {Δ : ℝ} (hΔ : 0 < Δ) {τ : ExpType}
    {x : Fin N → ℝ} (hx : IsDeltaExpWith Δ τ x) :
    match τ with
    | .posInc | .posDec => ∀ i : Fin N, 0 < x i
    | .negInc | .negDec => ∀ i : Fin N, x i < 0 := by
  cases τ with
  | posInc =>
    intro i
    by_cases hi : i.1 + 1 < N
    · exact (mul_pos_iff_of_pos_left hΔ).mp (hx i hi).1
    · have hi1 : 1 ≤ i.1 := by omega
      have hlt : i.1 - 1 + 1 < N := by omega
      have hprev := hx ⟨i.1 - 1, by omega⟩ hlt
      have heq : (⟨i.1 - 1 + 1, hlt⟩ : Fin N) = i := Fin.ext (by dsimp; omega)
      rw [heq] at hprev
      exact hprev.1.trans hprev.2
  | posDec =>
    intro i
    by_cases hi : i.1 + 1 < N
    · exact (hx i hi).1.trans (hx i hi).2
    · have hi1 : 1 ≤ i.1 := by omega
      have hlt : i.1 - 1 + 1 < N := by omega
      have hprev := hx ⟨i.1 - 1, by omega⟩ hlt
      have heq : (⟨i.1 - 1 + 1, hlt⟩ : Fin N) = i := Fin.ext (by dsimp; omega)
      rw [heq] at hprev
      exact (mul_pos_iff_of_pos_left hΔ).mp hprev.1
  | negInc =>
    intro i
    by_cases hi : i.1 + 1 < N
    · have h0 : 0 < -x i := (mul_pos_iff_of_pos_left hΔ).mp (hx i hi).1
      linarith
    · have hi1 : 1 ≤ i.1 := by omega
      have hlt : i.1 - 1 + 1 < N := by omega
      have hprev := hx ⟨i.1 - 1, by omega⟩ hlt
      have heq : (⟨i.1 - 1 + 1, hlt⟩ : Fin N) = i := Fin.ext (by dsimp; omega)
      rw [heq] at hprev
      have h0 : 0 < -x i := hprev.1.trans hprev.2
      linarith
  | negDec =>
    intro i
    by_cases hi : i.1 + 1 < N
    · have h0 : 0 < -x i := (hx i hi).1.trans (hx i hi).2
      linarith
    · have hi1 : 1 ≤ i.1 := by omega
      have hlt : i.1 - 1 + 1 < N := by omega
      have hprev := hx ⟨i.1 - 1, by omega⟩ hlt
      have heq : (⟨i.1 - 1 + 1, hlt⟩ : Fin N) = i := Fin.ext (by dsimp; omega)
      rw [heq] at hprev
      have h0 : 0 < -x i := (mul_pos_iff_of_pos_left hΔ).mp hprev.1
      linarith

/-- Constant sign of a `Δ`-exponential sequence of length `N ≥ 2` for `Δ > 0`. -/
theorem IsDeltaExp.const_sign {N : ℕ} (hN : 2 ≤ N) {Δ : ℝ} (hΔ : 0 < Δ) {x : Fin N → ℝ}
    (hx : IsDeltaExp Δ x) : (∀ i : Fin N, 0 < x i) ∨ (∀ i : Fin N, x i < 0) := by
  rcases hx with ⟨τ, hτ⟩
  have hs := hτ.const_sign hN hΔ
  cases τ
  · exact Or.inl hs
  · exact Or.inl hs
  · exact Or.inr hs
  · exact Or.inr hs

/-- Every entry of a `(Δ, τ)`-exponential sequence of length `N ≥ 2` has strictly positive
absolute value. -/
theorem IsDeltaExpWith.abs_pos {N : ℕ} (hN : 2 ≤ N) {Δ : ℝ} (hΔ : 0 < Δ) {τ : ExpType}
    {x : Fin N → ℝ} (hx : IsDeltaExpWith Δ τ x) (i : Fin N) : 0 < |x i| := by
  have hs := hx.const_sign hN hΔ
  cases τ with
  | posInc | posDec => exact _root_.abs_pos.mpr (hs i).ne'
  | negInc | negDec => exact _root_.abs_pos.mpr (hs i).ne

private lemma abs_step_inc {N : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) {τ : ExpType}
    (hτ : τ = .posInc ∨ τ = .negInc) {x : Fin N → ℝ} (hx : IsDeltaExpWith Δ τ x)
    (i : Fin N) (hi : i.1 + 1 < N) : Δ * |x i| < |x ⟨i.1 + 1, hi⟩| := by
  rcases hτ with rfl | rfl
  · have hstep := hx i hi
    have hxi : 0 < x i := (mul_pos_iff_of_pos_left hΔ).mp hstep.1
    have hxi1 : 0 < x ⟨i.1 + 1, hi⟩ := hstep.1.trans hstep.2
    rw [abs_of_pos hxi, abs_of_pos hxi1]
    exact hstep.2
  · have hstep := hx i hi
    have hxi : 0 < -x i := (mul_pos_iff_of_pos_left hΔ).mp hstep.1
    have hxi1 : 0 < -x ⟨i.1 + 1, hi⟩ := hstep.1.trans hstep.2
    rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]
    exact hstep.2

private lemma abs_step_dec {N : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) {τ : ExpType}
    (hτ : τ = .posDec ∨ τ = .negDec) {x : Fin N → ℝ} (hx : IsDeltaExpWith Δ τ x)
    (i : Fin N) (hi : i.1 + 1 < N) : Δ * |x ⟨i.1 + 1, hi⟩| < |x i| := by
  rcases hτ with rfl | rfl
  · have hstep := hx i hi
    have hxi1 : 0 < x ⟨i.1 + 1, hi⟩ := (mul_pos_iff_of_pos_left hΔ).mp hstep.1
    have hxi : 0 < x i := hstep.1.trans hstep.2
    rw [abs_of_pos hxi, abs_of_pos hxi1]
    exact hstep.2
  · have hstep := hx i hi
    have hxi1 : 0 < -x ⟨i.1 + 1, hi⟩ := (mul_pos_iff_of_pos_left hΔ).mp hstep.1
    have hxi : 0 < -x i := hstep.1.trans hstep.2
    rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]
    exact hstep.2

private lemma abs_mul_pow_lt_inc {N : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) {τ : ExpType}
    (hτ : τ = .posInc ∨ τ = .negInc) {x : Fin N → ℝ} (hx : IsDeltaExpWith Δ τ x) :
    ∀ (k : ℕ) (i : Fin N) (hik : i.1 + k < N), 1 ≤ k →
      Δ ^ k * |x i| < |x ⟨i.1 + k, hik⟩| := by
  intro k
  induction k with
  | zero => intro _ _ hk; omega
  | succ k ih =>
    intro i hik _
    rcases k with _ | k
    · simpa [pow_one] using abs_step_inc hΔ hτ hx i hik
    · have hk1 : 1 ≤ k + 1 := by omega
      have hprev := ih i (by omega) hk1
      have hstep := abs_step_inc hΔ hτ hx ⟨i.1 + (k + 1), by omega⟩
        (show i.1 + (k + 1) + 1 < N by omega)
      have heq : (⟨i.1 + (k + 1) + 1, show i.1 + (k + 1) + 1 < N by omega⟩ : Fin N) =
          ⟨i.1 + (k + 1 + 1), hik⟩ :=
        Fin.ext (by dsimp; omega)
      rw [heq] at hstep
      calc Δ ^ (k + 1 + 1) * |x i|
          = Δ * (Δ ^ (k + 1) * |x i|) := by rw [pow_succ']; ring
        _ < Δ * |x ⟨i.1 + (k + 1), by omega⟩| := mul_lt_mul_of_pos_left hprev hΔ
        _ < |x ⟨i.1 + (k + 1 + 1), hik⟩| := hstep

private lemma abs_mul_pow_lt_dec {N : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) {τ : ExpType}
    (hτ : τ = .posDec ∨ τ = .negDec) {x : Fin N → ℝ} (hx : IsDeltaExpWith Δ τ x) :
    ∀ (k : ℕ) (i : Fin N) (hik : i.1 + k < N), 1 ≤ k →
      Δ ^ k * |x ⟨i.1 + k, hik⟩| < |x i| := by
  intro k
  induction k with
  | zero => intro _ _ hk; omega
  | succ k ih =>
    intro i hik _
    rcases k with _ | k
    · simpa [pow_one] using abs_step_dec hΔ hτ hx i hik
    · have hk1 : 1 ≤ k + 1 := by omega
      have hprev := ih i (by omega) hk1
      have hstep := abs_step_dec hΔ hτ hx ⟨i.1 + (k + 1), by omega⟩
        (show i.1 + (k + 1) + 1 < N by omega)
      have heq : (⟨i.1 + (k + 1) + 1, show i.1 + (k + 1) + 1 < N by omega⟩ : Fin N) =
          ⟨i.1 + (k + 1 + 1), hik⟩ :=
        Fin.ext (by dsimp; omega)
      rw [heq] at hstep
      calc Δ ^ (k + 1 + 1) * |x ⟨i.1 + (k + 1 + 1), hik⟩|
          = Δ ^ (k + 1) * (Δ * |x ⟨i.1 + (k + 1 + 1), hik⟩|) := by rw [pow_succ]; ring
        _ < Δ ^ (k + 1) * |x ⟨i.1 + (k + 1), by omega⟩| :=
            mul_lt_mul_of_pos_left hstep (pow_pos hΔ _)
        _ < |x i| := hprev

/-- Strict multi-step geometric growth/decay for a `(Δ, τ)`-exponential sequence (`i < j`). -/
theorem IsDeltaExpWith.abs_mul_pow_lt {N : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) {τ : ExpType}
    {x : Fin N → ℝ} (hx : IsDeltaExpWith Δ τ x) {i j : Fin N} (hij : i < j) :
    match τ with
    | .posInc | .negInc => Δ ^ (j.1 - i.1) * |x i| < |x j|
    | .posDec | .negDec => Δ ^ (j.1 - i.1) * |x j| < |x i| := by
  have hlt : i.1 < j.1 := hij
  have heq : (⟨i.1 + (j.1 - i.1), by omega⟩ : Fin N) = j := Fin.ext (by dsimp; omega)
  cases τ with
  | posInc =>
    have h := abs_mul_pow_lt_inc hΔ (Or.inl rfl) hx (j.1 - i.1) i (by omega) (by omega)
    simpa [heq] using h
  | negInc =>
    have h := abs_mul_pow_lt_inc hΔ (Or.inr rfl) hx (j.1 - i.1) i (by omega) (by omega)
    simpa [heq] using h
  | posDec =>
    have h := abs_mul_pow_lt_dec hΔ (Or.inl rfl) hx (j.1 - i.1) i (by omega) (by omega)
    simpa [heq] using h
  | negDec =>
    have h := abs_mul_pow_lt_dec hΔ (Or.inr rfl) hx (j.1 - i.1) i (by omega) (by omega)
    simpa [heq] using h

/-- Multi-step geometric growth/decay bound for a `(Δ, τ)`-exponential sequence (`i ≤ j`). -/
theorem IsDeltaExpWith.abs_mul_pow_le {N : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) {τ : ExpType}
    {x : Fin N → ℝ} (hx : IsDeltaExpWith Δ τ x) {i j : Fin N} (hij : i ≤ j) :
    match τ with
    | .posInc | .negInc => Δ ^ (j.1 - i.1) * |x i| ≤ |x j|
    | .posDec | .negDec => Δ ^ (j.1 - i.1) * |x j| ≤ |x i| := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · cases τ <;> simp
  · have h := hx.abs_mul_pow_lt hΔ hlt
    cases τ <;> exact h.le

/-- Strict single-factor separation for any pair `i < j` in a `(Δ, τ)`-exponential sequence
with `1 ≤ Δ`. -/
theorem IsDeltaExpWith.abs_lt_mul_abs {N : ℕ} {Δ : ℝ} (hΔ : 1 ≤ Δ) {τ : ExpType}
    {x : Fin N → ℝ} (hx : IsDeltaExpWith Δ τ x) {i j : Fin N} (hij : i < j) :
    match τ with
    | .posInc | .negInc => Δ * |x i| < |x j|
    | .posDec | .negDec => Δ * |x j| < |x i| := by
  have hΔ0 : 0 < Δ := by linarith
  have hpow : Δ ≤ Δ ^ (j.1 - i.1) := by
    have h1 : 1 ≤ j.1 - i.1 := Nat.sub_pos_of_lt hij
    simpa [pow_one] using pow_le_pow_right₀ hΔ h1
  have hlt := hx.abs_mul_pow_lt hΔ0 hij
  cases τ with
  | posInc | negInc =>
    exact (mul_le_mul_of_nonneg_right hpow (abs_nonneg _)).trans_lt hlt
  | posDec | negDec =>
    exact (mul_le_mul_of_nonneg_right hpow (abs_nonneg _)).trans_lt hlt

/-- Exact monotonicity direction determined by `τ` for a `(Δ, τ)`-exponential sequence with
`1 ≤ Δ`: `posInc` and `negDec` are strictly increasing; `posDec` and `negInc` are strictly
decreasing. -/
theorem IsDeltaExpWith.monotone_type {N : ℕ} {Δ : ℝ} (hΔ : 1 ≤ Δ) {τ : ExpType}
    {x : Fin N → ℝ} (hx : IsDeltaExpWith Δ τ x) :
    match τ with
    | .posInc | .negDec => StrictMono x
    | .posDec | .negInc => StrictAnti x := by
  have hΔ0 : 0 < Δ := by linarith
  cases τ with
  | posInc =>
    intro i j hij
    have hN : 2 ≤ N := by omega
    have hs := hx.const_sign hN hΔ0
    have hlt := hx.abs_lt_mul_abs hΔ hij
    rw [abs_of_pos (hs i), abs_of_pos (hs j)] at hlt
    nlinarith [hs i]
  | negDec =>
    intro i j hij
    have hN : 2 ≤ N := by omega
    have hs := hx.const_sign hN hΔ0
    have hlt := hx.abs_lt_mul_abs hΔ hij
    rw [abs_of_neg (hs i), abs_of_neg (hs j)] at hlt
    nlinarith [hs j]
  | posDec =>
    intro i j hij
    have hN : 2 ≤ N := by omega
    have hs := hx.const_sign hN hΔ0
    have hlt := hx.abs_lt_mul_abs hΔ hij
    rw [abs_of_pos (hs i), abs_of_pos (hs j)] at hlt
    nlinarith [hs j]
  | negInc =>
    intro i j hij
    have hN : 2 ≤ N := by omega
    have hs := hx.const_sign hN hΔ0
    have hlt := hx.abs_lt_mul_abs hΔ hij
    rw [abs_of_neg (hs i), abs_of_neg (hs j)] at hlt
    nlinarith [hs i]

/-- Every `(Δ, τ)`-exponential sequence with `1 ≤ Δ` is either strictly increasing or strictly
decreasing. -/
theorem IsDeltaExpWith.strictMono_or_strictAnti {N : ℕ} {Δ : ℝ} (hΔ : 1 ≤ Δ) {τ : ExpType}
    {x : Fin N → ℝ} (hx : IsDeltaExpWith Δ τ x) : StrictMono x ∨ StrictAnti x := by
  have hm := hx.monotone_type hΔ
  cases τ
  · exact Or.inl hm
  · exact Or.inr hm
  · exact Or.inr hm
  · exact Or.inl hm

/-- Every `Δ`-exponential sequence with `1 ≤ Δ` is either strictly increasing or strictly
decreasing. -/
theorem IsDeltaExp.strictMono_or_strictAnti {N : ℕ} {Δ : ℝ} (hΔ : 1 ≤ Δ) {x : Fin N → ℝ}
    (hx : IsDeltaExp Δ x) : StrictMono x ∨ StrictAnti x := by
  rcases hx with ⟨τ, hτ⟩
  exact hτ.strictMono_or_strictAnti hΔ

/-- Passing to a strictly increasing subsequence preserves `(Δ, τ)`-exponentiality for `1 ≤ Δ`. -/
theorem IsDeltaExpWith.comp_strictMono {M N : ℕ} {Δ : ℝ} (hΔ : 1 ≤ Δ) {τ : ExpType}
    {x : Fin N → ℝ} (hx : IsDeltaExpWith Δ τ x) {ι : Fin M → Fin N} (hι : StrictMono ι) :
    IsDeltaExpWith Δ τ (x ∘ ι) := by
  have hΔ0 : 0 < Δ := by linarith
  cases τ with
  | posInc =>
    intro i hi
    have hlt : ι i < ι ⟨i.1 + 1, hi⟩ := hι (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1))
    have hN : 2 ≤ N := by omega
    have hs := hx.const_sign hN hΔ0
    have hsep := hx.abs_lt_mul_abs hΔ hlt
    rw [abs_of_pos (hs (ι i)), abs_of_pos (hs (ι ⟨i.1 + 1, hi⟩))] at hsep
    exact ⟨mul_pos hΔ0 (hs (ι i)), hsep⟩
  | posDec =>
    intro i hi
    have hlt : ι i < ι ⟨i.1 + 1, hi⟩ := hι (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1))
    have hN : 2 ≤ N := by omega
    have hs := hx.const_sign hN hΔ0
    have hsep := hx.abs_lt_mul_abs hΔ hlt
    rw [abs_of_pos (hs (ι i)), abs_of_pos (hs (ι ⟨i.1 + 1, hi⟩))] at hsep
    exact ⟨mul_pos hΔ0 (hs (ι ⟨i.1 + 1, hi⟩)), hsep⟩
  | negInc =>
    intro i hi
    have hlt : ι i < ι ⟨i.1 + 1, hi⟩ := hι (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1))
    have hN : 2 ≤ N := by omega
    have hs := hx.const_sign hN hΔ0
    have hsep := hx.abs_lt_mul_abs hΔ hlt
    rw [abs_of_neg (hs (ι i)), abs_of_neg (hs (ι ⟨i.1 + 1, hi⟩))] at hsep
    exact ⟨mul_pos hΔ0 (neg_pos.mpr (hs (ι i))), hsep⟩
  | negDec =>
    intro i hi
    have hlt : ι i < ι ⟨i.1 + 1, hi⟩ := hι (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1))
    have hN : 2 ≤ N := by omega
    have hs := hx.const_sign hN hΔ0
    have hsep := hx.abs_lt_mul_abs hΔ hlt
    rw [abs_of_neg (hs (ι i)), abs_of_neg (hs (ι ⟨i.1 + 1, hi⟩))] at hsep
    exact ⟨mul_pos hΔ0 (neg_pos.mpr (hs (ι ⟨i.1 + 1, hi⟩))), hsep⟩

/-- Passing to a strictly increasing subsequence preserves `Δ`-exponentiality for `1 ≤ Δ`. -/
theorem IsDeltaExp.comp_strictMono {M N : ℕ} {Δ : ℝ} (hΔ : 1 ≤ Δ) {x : Fin N → ℝ}
    (hx : IsDeltaExp Δ x) {ι : Fin M → Fin N} (hι : StrictMono ι) :
    IsDeltaExp Δ (x ∘ ι) := by
  rcases hx with ⟨τ, hτ⟩
  exact ⟨τ, hτ.comp_strictMono hΔ hι⟩

/-- Lower integer-power bracket `Δ ^ ⌊log a / log Δ⌋ ≤ a` for `Δ > 1` and `a > 0`. -/
theorem zpow_floor_log_le {Δ a : ℝ} (hΔ : 1 < Δ) (ha : 0 < a) :
    Δ ^ ⌊Real.log a / Real.log Δ⌋ ≤ a := by
  have hΔ0 : 0 < Δ := by linarith
  have hlogΔ : 0 < Real.log Δ := Real.log_pos hΔ
  have hle : (⌊Real.log a / Real.log Δ⌋ : ℝ) * Real.log Δ ≤ Real.log a :=
    (le_div_iff₀ hlogΔ).mp (Int.floor_le _)
  have hexp : Real.exp ((⌊Real.log a / Real.log Δ⌋ : ℝ) * Real.log Δ) ≤ Real.exp (Real.log a) :=
    Real.exp_le_exp.mpr hle
  rw [Real.exp_log ha] at hexp
  have hrpow : Δ ^ ⌊Real.log a / Real.log Δ⌋ =
      Real.exp ((⌊Real.log a / Real.log Δ⌋ : ℝ) * Real.log Δ) := by
    rw [← Real.rpow_intCast, Real.rpow_def_of_pos hΔ0, mul_comm]
  rw [hrpow]
  exact hexp

/-- Upper integer-power bracket `a < Δ ^ (⌊log a / log Δ⌋ + 1)` for `Δ > 1` and `a > 0`. -/
theorem lt_zpow_floor_log_add_one {Δ a : ℝ} (hΔ : 1 < Δ) (ha : 0 < a) :
    a < Δ ^ (⌊Real.log a / Real.log Δ⌋ + 1) := by
  have hΔ0 : 0 < Δ := by linarith
  have hlogΔ : 0 < Real.log Δ := Real.log_pos hΔ
  have hlt : Real.log a < ((⌊Real.log a / Real.log Δ⌋ : ℝ) + 1) * Real.log Δ :=
    (div_lt_iff₀ hlogΔ).mp (Int.lt_floor_add_one _)
  have hexp : Real.exp (Real.log a) <
      Real.exp (((⌊Real.log a / Real.log Δ⌋ : ℝ) + 1) * Real.log Δ) :=
    Real.exp_lt_exp.mpr hlt
  rw [Real.exp_log ha] at hexp
  have hrpow : Δ ^ (⌊Real.log a / Real.log Δ⌋ + 1) =
      Real.exp (((⌊Real.log a / Real.log Δ⌋ : ℝ) + 1) * Real.log Δ) := by
    rw [← Real.rpow_intCast, Real.rpow_def_of_pos hΔ0, mul_comm]
    push_cast
    rfl
  rw [hrpow]
  exact hexp

private lemma floor_log_div_lt_of_mul_lt {Δ a b : ℝ} (hΔ : 1 < Δ) (ha : 0 < a) (h : Δ * a < b) :
    ⌊Real.log a / Real.log Δ⌋ < ⌊Real.log b / Real.log Δ⌋ := by
  have hΔ0 : 0 < Δ := by linarith
  have hlogΔ : 0 < Real.log Δ := Real.log_pos hΔ
  have hlog : Real.log Δ + Real.log a < Real.log b := by
    rw [← Real.log_mul hΔ0.ne' ha.ne']
    exact Real.log_lt_log (mul_pos hΔ0 ha) h
  have hdiv : Real.log a / Real.log Δ + 1 < Real.log b / Real.log Δ := by
    have h1 : Real.log a / Real.log Δ + 1 = (Real.log Δ + Real.log a) / Real.log Δ := by
      field_simp [hlogΔ.ne']
      ring
    rw [h1]
    exact div_lt_div_of_pos_right hlog hlogΔ
  have hle : ⌊Real.log a / Real.log Δ⌋ + 1 ≤ ⌊Real.log b / Real.log Δ⌋ := by
    rw [← Int.floor_add_one]
    exact Int.floor_mono hdiv.le
  omega

/-- For `Δ > 1`, the integer base-`Δ` log-magnitude sequence `j ↦ ⌊log |x j| / log Δ⌋` of a
`(Δ, τ)`-exponential sequence is strictly increasing for `posInc`/`negInc` and strictly
decreasing for `posDec`/`negDec`. -/
theorem IsDeltaExpWith.strictMono_floor_log_abs {N : ℕ} {Δ : ℝ} (hΔ : 1 < Δ) {τ : ExpType}
    {x : Fin N → ℝ} (hx : IsDeltaExpWith Δ τ x) :
    match τ with
    | .posInc | .negInc => StrictMono (fun j : Fin N ↦ ⌊Real.log |x j| / Real.log Δ⌋)
    | .posDec | .negDec => StrictAnti (fun j : Fin N ↦ ⌊Real.log |x j| / Real.log Δ⌋) := by
  have hΔ0 : 0 < Δ := by linarith
  cases τ with
  | posInc | negInc =>
    intro i j hij
    have hN : 2 ≤ N := by omega
    exact floor_log_div_lt_of_mul_lt hΔ (hx.abs_pos hN hΔ0 i) (hx.abs_lt_mul_abs hΔ.le hij)
  | posDec | negDec =>
    intro i j hij
    have hN : 2 ≤ N := by omega
    exact floor_log_div_lt_of_mul_lt hΔ (hx.abs_pos hN hΔ0 j) (hx.abs_lt_mul_abs hΔ.le hij)

/-- For `Δ > 1`, the integer base-`Δ` log-magnitude sequence `j ↦ ⌊log |x j| / log Δ⌋` of a
`Δ`-exponential sequence is strictly monotone or strictly anti-monotone. -/
theorem IsDeltaExp.strictMono_or_strictAnti_floor_log_abs {N : ℕ} {Δ : ℝ} (hΔ : 1 < Δ)
    {x : Fin N → ℝ} (hx : IsDeltaExp Δ x) :
    StrictMono (fun j : Fin N ↦ ⌊Real.log |x j| / Real.log Δ⌋) ∨
      StrictAnti (fun j : Fin N ↦ ⌊Real.log |x j| / Real.log Δ⌋) := by
  rcases hx with ⟨τ, hτ⟩
  have hm := hτ.strictMono_floor_log_abs hΔ
  cases τ
  · exact Or.inl hm
  · exact Or.inr hm
  · exact Or.inl hm
  · exact Or.inr hm

/-- Cardinality bound on entries of a `(Δ, τ)`-exponential sequence whose absolute value lies in
`[A, B]` (`0 < A ≤ B`, `1 < Δ`). -/
theorem IsDeltaExpWith.card_mem_Icc_le {N : ℕ} {Δ A B : ℝ} (hΔ : 1 < Δ) (hA : 0 < A)
    (_hAB : A ≤ B) {τ : ExpType} {x : Fin N → ℝ} (hx : IsDeltaExpWith Δ τ x)
    {S : Finset (Fin N)} (hS : ∀ j ∈ S, A ≤ |x j| ∧ |x j| ≤ B) :
    S.card ≤ ⌊Real.log (B / A) / Real.log Δ⌋₊ + 1 := by
  by_cases hcard : S.card ≤ 1
  · omega
  · have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    let i : Fin N := S.min' hne
    let j : Fin N := S.max' hne
    have hiS : i ∈ S := S.min'_mem hne
    have hjS : j ∈ S := S.max'_mem hne
    have hij : i ≤ j := S.min'_le j hjS
    have hsub : S ⊆ Finset.Icc i j :=
      fun u hu ↦ Finset.mem_Icc.mpr ⟨S.min'_le u hu, S.le_max' u hu⟩
    have hcard_Icc : S.card ≤ j.1 - i.1 + 1 := by
      have h1 : S.card ≤ (Finset.Icc i j).card := Finset.card_le_card hsub
      have h2 : (Finset.Icc i j).card = j.1 + 1 - i.1 := by
        rw [Fin.card_Icc]
      have hle : i.1 ≤ j.1 := hij
      omega
    have hgap : S.card - 1 ≤ j.1 - i.1 := by omega
    have hΔ0 : 0 < Δ := by linarith
    have hpow_le : Δ ^ (S.card - 1) ≤ Δ ^ (j.1 - i.1) :=
      pow_le_pow_right₀ hΔ.le hgap
    have hpow_BA : Δ ^ (S.card - 1) * A ≤ B := by
      have hmul := hx.abs_mul_pow_le hΔ0 hij
      cases τ with
      | posInc | negInc =>
        calc Δ ^ (S.card - 1) * A
            ≤ Δ ^ (j.1 - i.1) * |x i| :=
              mul_le_mul hpow_le (hS i hiS).1 hA.le (pow_nonneg hΔ0.le _)
          _ ≤ |x j| := hmul
          _ ≤ B := (hS j hjS).2
      | posDec | negDec =>
        calc Δ ^ (S.card - 1) * A
            ≤ Δ ^ (j.1 - i.1) * |x j| :=
              mul_le_mul hpow_le (hS j hjS).1 hA.le (pow_nonneg hΔ0.le _)
          _ ≤ |x i| := hmul
          _ ≤ B := (hS i hiS).2
    have hpow_div : Δ ^ (S.card - 1) ≤ B / A := (le_div_iff₀ hA).mpr hpow_BA
    have hlogΔ : 0 < Real.log Δ := Real.log_pos hΔ
    have hlog_le : ((S.card - 1 : ℕ) : ℝ) * Real.log Δ ≤ Real.log (B / A) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (pow_pos hΔ0 _) hpow_div
    have hdiv_le : ((S.card - 1 : ℕ) : ℝ) ≤ Real.log (B / A) / Real.log Δ :=
      (le_div_iff₀ hlogΔ).mpr hlog_le
    have hnat : S.card - 1 ≤ ⌊Real.log (B / A) / Real.log Δ⌋₊ :=
      Nat.le_floor hdiv_le
    omega

/-- Cardinality bound on entries of a `Δ`-exponential sequence with `|x j| ∈ [A, B]`. -/
theorem IsDeltaExp.card_mem_Icc_le {N : ℕ} {Δ A B : ℝ} (hΔ : 1 < Δ) (hA : 0 < A)
    (hAB : A ≤ B) {x : Fin N → ℝ} (hx : IsDeltaExp Δ x)
    {S : Finset (Fin N)} (hS : ∀ j ∈ S, A ≤ |x j| ∧ |x j| ≤ B) :
    S.card ≤ ⌊Real.log (B / A) / Real.log Δ⌋₊ + 1 := by
  rcases hx with ⟨τ, hτ⟩
  exact hτ.card_mem_Icc_le hΔ hA hAB hS

end DeltaExpDefs

/-! ### 2. Stride Subsampling of Monotone Cup and Cap Sequences -/

section ExpSubsampling

/-- The stride-`z` order embedding `i ↦ (i + 1) * z - 1` from `Fin ((N - 1) / z)` into `Fin N`,
selecting 1-indexed positions `z, 2z, …, ⌊(N - 1) / z⌋ · z`. -/
def expSubseqEmb (N z : ℕ) (hz : 1 ≤ z) : Fin ((N - 1) / z) ↪o Fin N :=
  OrderEmbedding.ofStrictMono
    (fun i ↦ ⟨(i.1 + 1) * z - 1, by
      have hi : (i.1 + 1) * z ≤ N - 1 := by
        calc (i.1 + 1) * z ≤ ((N - 1) / z) * z :=
              Nat.mul_le_mul_right z (Nat.succ_le_of_lt i.isLt)
          _ ≤ N - 1 := Nat.div_mul_le_self (N - 1) z
      have hpos : 1 ≤ (i.1 + 1) * z := Nat.mul_le_mul (Nat.succ_pos _) hz
      omega⟩)
    (fun a b hab ↦ by
      change (a.1 + 1) * z - 1 < (b.1 + 1) * z - 1
      have ha : 1 ≤ (a.1 + 1) * z := Nat.mul_le_mul (Nat.succ_pos _) hz
      have hlt : (a.1 + 1) * z < (b.1 + 1) * z :=
        Nat.mul_lt_mul_of_pos_right (Nat.succ_lt_succ hab) hz
      omega)

@[simp, grind =]
theorem expSubseqEmb_val (N z : ℕ) (hz : 1 ≤ z) (i : Fin ((N - 1) / z)) :
    (expSubseqEmb N z hz i).1 = (i.1 + 1) * z - 1 := by rfl

theorem expSubseqEmb_pos {N z : ℕ} (hz : 2 ≤ z) (i : Fin ((N - 1) / z)) :
    0 < (expSubseqEmb N z (by omega) i).1 := by
  simp only [expSubseqEmb_val]
  have h2 : 2 ≤ (i.1 + 1) * z := by nlinarith
  omega

theorem expSubseqEmb_lt_pred {N z : ℕ} (hz : 1 ≤ z) (i : Fin ((N - 1) / z)) :
    (expSubseqEmb N z hz i).1 < N - 1 := by
  simp only [expSubseqEmb_val]
  have hi : (i.1 + 1) * z ≤ N - 1 := by
    calc (i.1 + 1) * z ≤ ((N - 1) / z) * z :=
          Nat.mul_le_mul_right z (Nat.succ_le_of_lt i.isLt)
      _ ≤ N - 1 := Nat.div_mul_le_self (N - 1) z
  have hpos : 1 ≤ (i.1 + 1) * z := Nat.mul_le_mul (Nat.succ_pos _) hz
  omega

/-- The stride-`z` subsequence `i ↦ x ((i + 1) * z - 1)` of `x : Fin N → ℝ`. -/
def expSubseq {N : ℕ} (x : Fin N → ℝ) (z : ℕ) (hz : 1 ≤ z) : Fin ((N - 1) / z) → ℝ :=
  x ∘ expSubseqEmb N z hz

theorem expSubseq_def {N : ℕ} (x : Fin N → ℝ) (z : ℕ) (hz : 1 ≤ z) :
    expSubseq x z hz = x ∘ expSubseqEmb N z hz := by rfl

@[simp, grind =]
theorem expSubseq_apply {N : ℕ} (x : Fin N → ℝ) (z : ℕ) (hz : 1 ≤ z) (i : Fin ((N - 1) / z)) :
    expSubseq x z hz i = x (expSubseqEmb N z hz i) := by rfl

private lemma cup_doubling {N : ℕ} {x : Fin N → ℝ} (hcup : IsCup x) :
    ∀ (k j : ℕ) (hj : 1 ≤ j) (hjk : j + k < N),
      (2 : ℝ) ^ k * (x ⟨j, by omega⟩ - x ⟨0, by omega⟩) ≤
        x ⟨j + k, hjk⟩ - x ⟨0, by omega⟩ := by
  intro k
  induction k with
  | zero => intro j _ _; simp
  | succ k ih =>
    intro j hj hjk
    have hprev := ih j hj (by omega)
    have h3 := isCup_iff.mp hcup
      (show (⟨0, by omega⟩ : Fin N) < ⟨j + k, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
      (show (⟨j + k, by omega⟩ : Fin N) < ⟨j + (k + 1), hjk⟩ from Fin.mk_lt_mk.mpr (by omega))
    have hstep : 2 * (x ⟨j + k, by omega⟩ - x ⟨0, by omega⟩) ≤
        x ⟨j + (k + 1), hjk⟩ - x ⟨0, by omega⟩ := by linarith
    calc (2 : ℝ) ^ (k + 1) * (x ⟨j, by omega⟩ - x ⟨0, by omega⟩)
        = 2 * ((2 : ℝ) ^ k * (x ⟨j, by omega⟩ - x ⟨0, by omega⟩)) := by rw [pow_succ']; ring
      _ ≤ 2 * (x ⟨j + k, by omega⟩ - x ⟨0, by omega⟩) := by linarith
      _ ≤ x ⟨j + (k + 1), hjk⟩ - x ⟨0, by omega⟩ := hstep

private lemma cap_doubling {N : ℕ} {x : Fin N → ℝ} (hcap : IsCap x) :
    ∀ (k j : ℕ) (hjk : j + k + 1 < N),
      (2 : ℝ) ^ k * (x ⟨N - 1, by omega⟩ - x ⟨j + k, by omega⟩) ≤
        x ⟨N - 1, by omega⟩ - x ⟨j, by omega⟩ := by
  intro k
  induction k with
  | zero => intro j _; simp
  | succ k ih =>
    intro j hjk
    have hprev := ih j (by omega)
    have h3 := isCap_iff.mp hcap
      (show (⟨j + k, by omega⟩ : Fin N) < ⟨j + (k + 1), by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
      (show (⟨j + (k + 1), by omega⟩ : Fin N) < ⟨N - 1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
    have hstep : 2 * (x ⟨N - 1, by omega⟩ - x ⟨j + (k + 1), by omega⟩) ≤
        x ⟨N - 1, by omega⟩ - x ⟨j + k, by omega⟩ := by linarith
    calc (2 : ℝ) ^ (k + 1) * (x ⟨N - 1, by omega⟩ - x ⟨j + (k + 1), by omega⟩)
        = (2 : ℝ) ^ k * (2 * (x ⟨N - 1, by omega⟩ - x ⟨j + (k + 1), by omega⟩)) := by
            rw [pow_succ]; ring
      _ ≤ (2 : ℝ) ^ k * (x ⟨N - 1, by omega⟩ - x ⟨j + k, by omega⟩) :=
            mul_le_mul_of_nonneg_left hstep (pow_nonneg (by norm_num) _)
      _ ≤ x ⟨N - 1, by omega⟩ - x ⟨j, by omega⟩ := hprev

theorem two_le_ceil_log_div_log_two {Δ : ℝ} (hΔ : 2 < Δ) :
    2 ≤ ⌈Real.log Δ / Real.log 2⌉₊ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hgt : 1 < Real.log Δ / Real.log 2 :=
    (one_lt_div hlog2).mpr (Real.log_lt_log (by norm_num) hΔ)
  have hlt_ceil : (1 : ℝ) < (⌈Real.log Δ / Real.log 2⌉₊ : ℝ) :=
    hgt.trans_le (Nat.le_ceil _)
  have hnat : 1 < ⌈Real.log Δ / Real.log 2⌉₊ := by exact_mod_cast hlt_ceil
  omega

theorem le_two_pow_ceil_log_div_log_two {Δ : ℝ} (hΔ : 2 < Δ) :
    Δ ≤ (2 : ℝ) ^ ⌈Real.log Δ / Real.log 2⌉₊ := by
  have hΔ0 : 0 < Δ := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hle : Real.log Δ ≤ (⌈Real.log Δ / Real.log 2⌉₊ : ℝ) * Real.log 2 :=
    (div_le_iff₀ hlog2).mp (Nat.le_ceil _)
  rw [← Real.log_pow] at hle
  exact (Real.log_le_log_iff hΔ0 (pow_pos (by norm_num) _)).mp hle

theorem two_le_floor_log_div_log_two_add_one {Δ : ℝ} (hΔ : 2 < Δ) :
    2 ≤ ⌊Real.log Δ / Real.log 2⌋₊ + 1 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hgt : 1 ≤ Real.log Δ / Real.log 2 :=
    (one_le_div hlog2).mpr (Real.log_le_log (by norm_num) hΔ.le)
  have h1 : 1 ≤ ⌊Real.log Δ / Real.log 2⌋₊ := Nat.le_floor (by simpa using hgt)
  omega

theorem lt_two_pow_floor_log_div_log_two_add_one {Δ : ℝ} (hΔ : 2 < Δ) :
    Δ < (2 : ℝ) ^ (⌊Real.log Δ / Real.log 2⌋₊ + 1) := by
  have hΔ0 : 0 < Δ := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlt : Real.log Δ < ((⌊Real.log Δ / Real.log 2⌋₊ + 1 : ℕ) : ℝ) * Real.log 2 := by
    push_cast
    exact (div_lt_iff₀ hlog2).mp (Nat.lt_floor_add_one _)
  rw [← Real.log_pow] at hlt
  exact (Real.log_lt_log_iff hΔ0 (pow_pos (by norm_num) _)).mp hlt

/-! #### Explicit endpoint-shift subsampling whenever `Δ < 2 ^ z` -/

/-- Part (a) with explicit shift `-x 0` whenever `0 < Δ < 2 ^ z` and `2 ≤ z`. -/
theorem isDeltaExpWith_posInc_of_lt_two_pow {N z : ℕ} (hN : 1 ≤ N) (hz : 2 ≤ z) {Δ : ℝ}
    (hΔ0 : 0 < Δ) (hΔlt : Δ < (2 : ℝ) ^ z) {x : Fin N → ℝ}
    (hmono : StrictMono x) (hcup : IsCup x) :
    IsDeltaExpWith Δ .posInc (fun i ↦ expSubseq x z (by omega) i - x ⟨0, hN⟩) ∧
      ∀ i, 0 < expSubseq x z (by omega) i - x ⟨0, hN⟩ := by
  have hpos : ∀ i : Fin ((N - 1) / z), 0 < expSubseq x z (by omega) i - x ⟨0, hN⟩ := by
    intro i
    have hlt : (⟨0, hN⟩ : Fin N) < expSubseqEmb N z (by omega) i :=
      Fin.mk_lt_mk.mpr (expSubseqEmb_pos hz i)
    exact sub_pos.mpr (hmono hlt)
  refine ⟨fun i hi ↦ ?_, hpos⟩
  have hxi : 0 < expSubseq x z (by omega) i - x ⟨0, hN⟩ := hpos i
  refine ⟨mul_pos hΔ0 hxi, ?_⟩
  let j : ℕ := (i.1 + 1) * z - 1
  have hj1 : 1 ≤ j := by
    have : 2 ≤ (i.1 + 1) * z := by nlinarith
    omega
  have hjz : j + z = (i.1 + 1 + 1) * z - 1 := by
    have : 1 ≤ (i.1 + 1) * z := by nlinarith
    have : (i.1 + 1 + 1) * z = (i.1 + 1) * z + z := by ring
    omega
  have hjz_lt : j + z < N := by
    have h1 := (expSubseqEmb N z (by omega) ⟨i.1 + 1, hi⟩).isLt
    simpa [expSubseqEmb_val, ← hjz] using h1
  have hdub := cup_doubling hcup z j hj1 hjz_lt
  have hfi : (⟨j, by omega⟩ : Fin N) = expSubseqEmb N z (by omega) i := Fin.ext rfl
  have hfi1 : (⟨j + z, hjz_lt⟩ : Fin N) = expSubseqEmb N z (by omega) ⟨i.1 + 1, hi⟩ :=
    Fin.ext hjz
  rw [hfi, hfi1] at hdub
  calc Δ * (expSubseq x z (by omega) i - x ⟨0, hN⟩)
      < (2 : ℝ) ^ z * (expSubseq x z (by omega) i - x ⟨0, hN⟩) :=
        mul_lt_mul_of_pos_right hΔlt hxi
    _ ≤ expSubseq x z (by omega) ⟨i.1 + 1, hi⟩ - x ⟨0, hN⟩ := hdub

/-- Part (b) with explicit shift `-x (N - 1)` whenever `0 < Δ < 2 ^ z` and `2 ≤ z`. -/
theorem isDeltaExpWith_negDec_of_lt_two_pow {N z : ℕ} (hN : 1 ≤ N) (hz : 2 ≤ z) {Δ : ℝ}
    (hΔ0 : 0 < Δ) (hΔlt : Δ < (2 : ℝ) ^ z) {x : Fin N → ℝ}
    (hmono : StrictMono x) (hcap : IsCap x) :
    IsDeltaExpWith Δ .negDec (fun i ↦ expSubseq x z (by omega) i - x ⟨N - 1, by omega⟩) ∧
      ∀ i, expSubseq x z (by omega) i - x ⟨N - 1, by omega⟩ < 0 := by
  have hneg : ∀ i : Fin ((N - 1) / z),
      expSubseq x z (by omega) i - x ⟨N - 1, by omega⟩ < 0 := by
    intro i
    have hlt : expSubseqEmb N z (by omega) i < ⟨N - 1, by omega⟩ :=
      Fin.mk_lt_mk.mpr (expSubseqEmb_lt_pred (by omega) i)
    exact sub_neg.mpr (hmono hlt)
  refine ⟨fun i hi ↦ ?_, hneg⟩
  have hxi1 : 0 < -(expSubseq x z (by omega) ⟨i.1 + 1, hi⟩ - x ⟨N - 1, by omega⟩) :=
    neg_pos.mpr (hneg ⟨i.1 + 1, hi⟩)
  refine ⟨mul_pos hΔ0 hxi1, ?_⟩
  let j : ℕ := (i.1 + 1) * z - 1
  have hjz : j + z = (i.1 + 1 + 1) * z - 1 := by
    have : 1 ≤ (i.1 + 1) * z := by nlinarith
    have : (i.1 + 1 + 1) * z = (i.1 + 1) * z + z := by ring
    omega
  have hjz_lt : j + z + 1 < N := by
    have h1 := expSubseqEmb_lt_pred (N := N) (z := z) (by omega) ⟨i.1 + 1, hi⟩
    simp only [expSubseqEmb_val] at h1
    omega
  have hdub := cap_doubling hcap z j hjz_lt
  have hfi : (⟨j, by omega⟩ : Fin N) = expSubseqEmb N z (by omega) i := Fin.ext rfl
  have hfi1 : (⟨j + z, by omega⟩ : Fin N) = expSubseqEmb N z (by omega) ⟨i.1 + 1, hi⟩ :=
    Fin.ext hjz
  rw [hfi, hfi1] at hdub
  have hsub1 : -(expSubseq x z (by omega) ⟨i.1 + 1, hi⟩ - x ⟨N - 1, by omega⟩) =
      x ⟨N - 1, by omega⟩ - expSubseq x z (by omega) ⟨i.1 + 1, hi⟩ := by ring
  have hsub0 : -(expSubseq x z (by omega) i - x ⟨N - 1, by omega⟩) =
      x ⟨N - 1, by omega⟩ - expSubseq x z (by omega) i := by ring
  rw [hsub1, hsub0]
  rw [hsub1] at hxi1
  calc Δ * (x ⟨N - 1, by omega⟩ - expSubseq x z (by omega) ⟨i.1 + 1, hi⟩)
      < (2 : ℝ) ^ z * (x ⟨N - 1, by omega⟩ - expSubseq x z (by omega) ⟨i.1 + 1, hi⟩) :=
        mul_lt_mul_of_pos_right hΔlt hxi1
    _ ≤ x ⟨N - 1, by omega⟩ - expSubseq x z (by omega) i := hdub

/-- Part (c) with explicit shift `-x (N - 1)` whenever `0 < Δ < 2 ^ z` and `2 ≤ z`. -/
theorem isDeltaExpWith_posDec_of_lt_two_pow {N z : ℕ} (hN : 1 ≤ N) (hz : 2 ≤ z) {Δ : ℝ}
    (hΔ0 : 0 < Δ) (hΔlt : Δ < (2 : ℝ) ^ z) {x : Fin N → ℝ}
    (hanti : StrictAnti x) (hcup : IsCup x) :
    IsDeltaExpWith Δ .posDec (fun i ↦ expSubseq x z (by omega) i - x ⟨N - 1, by omega⟩) ∧
      ∀ i, 0 < expSubseq x z (by omega) i - x ⟨N - 1, by omega⟩ := by
  have h := isDeltaExpWith_negDec_of_lt_two_pow hN hz hΔ0 hΔlt hanti.neg hcup.neg
  refine ⟨?_, fun i ↦ by have hi := h.2 i; simp only [expSubseq_apply] at hi ⊢; linarith⟩
  have hneg := h.1.neg
  simpa [expSubseq_apply, sub_eq_add_neg, add_comm] using hneg

/-- Part (d) with explicit shift `-x 0` whenever `0 < Δ < 2 ^ z` and `2 ≤ z`. -/
theorem isDeltaExpWith_negInc_of_lt_two_pow {N z : ℕ} (hN : 1 ≤ N) (hz : 2 ≤ z) {Δ : ℝ}
    (hΔ0 : 0 < Δ) (hΔlt : Δ < (2 : ℝ) ^ z) {x : Fin N → ℝ}
    (hanti : StrictAnti x) (hcap : IsCap x) :
    IsDeltaExpWith Δ .negInc (fun i ↦ expSubseq x z (by omega) i - x ⟨0, hN⟩) ∧
      ∀ i, expSubseq x z (by omega) i - x ⟨0, hN⟩ < 0 := by
  have h := isDeltaExpWith_posInc_of_lt_two_pow hN hz hΔ0 hΔlt hanti.neg hcap.neg
  refine ⟨?_, fun i ↦ by have hi := h.2 i; simp only [expSubseq_apply] at hi ⊢; linarith⟩
  have hneg := h.1.neg
  simpa [expSubseq_apply, sub_eq_add_neg, add_comm] using hneg

/-- Unconditional explicit-shift subsampling using `z = ⌊log Δ / log 2⌋₊ + 1` for all `Δ > 2`:
parts (a)–(d) hold strictly with exact endpoint shifts `-x 0` or `-x (N - 1)`. -/
theorem expSubseq_floor_succ_posInc {N : ℕ} (hN : 1 ≤ N) {Δ : ℝ} (hΔ : 2 < Δ)
    {x : Fin N → ℝ} (hmono : StrictMono x) (hcup : IsCup x) :
    let z := ⌊Real.log Δ / Real.log 2⌋₊ + 1
    IsDeltaExpWith Δ .posInc
      (fun i ↦ expSubseq x z (by omega) i - x ⟨0, hN⟩) :=
  (isDeltaExpWith_posInc_of_lt_two_pow hN (two_le_floor_log_div_log_two_add_one hΔ)
    (by linarith) (lt_two_pow_floor_log_div_log_two_add_one hΔ) hmono hcup).1

theorem expSubseq_floor_succ_negDec {N : ℕ} (hN : 1 ≤ N) {Δ : ℝ} (hΔ : 2 < Δ)
    {x : Fin N → ℝ} (hmono : StrictMono x) (hcap : IsCap x) :
    let z := ⌊Real.log Δ / Real.log 2⌋₊ + 1
    IsDeltaExpWith Δ .negDec
      (fun i ↦ expSubseq x z (by omega) i - x ⟨N - 1, by omega⟩) :=
  (isDeltaExpWith_negDec_of_lt_two_pow hN (two_le_floor_log_div_log_two_add_one hΔ)
    (by linarith) (lt_two_pow_floor_log_div_log_two_add_one hΔ) hmono hcap).1

theorem expSubseq_floor_succ_posDec {N : ℕ} (hN : 1 ≤ N) {Δ : ℝ} (hΔ : 2 < Δ)
    {x : Fin N → ℝ} (hanti : StrictAnti x) (hcup : IsCup x) :
    let z := ⌊Real.log Δ / Real.log 2⌋₊ + 1
    IsDeltaExpWith Δ .posDec
      (fun i ↦ expSubseq x z (by omega) i - x ⟨N - 1, by omega⟩) :=
  (isDeltaExpWith_posDec_of_lt_two_pow hN (two_le_floor_log_div_log_two_add_one hΔ)
    (by linarith) (lt_two_pow_floor_log_div_log_two_add_one hΔ) hanti hcup).1

theorem expSubseq_floor_succ_negInc {N : ℕ} (hN : 1 ≤ N) {Δ : ℝ} (hΔ : 2 < Δ)
    {x : Fin N → ℝ} (hanti : StrictAnti x) (hcap : IsCap x) :
    let z := ⌊Real.log Δ / Real.log 2⌋₊ + 1
    IsDeltaExpWith Δ .negInc
      (fun i ↦ expSubseq x z (by omega) i - x ⟨0, hN⟩) :=
  (isDeltaExpWith_negInc_of_lt_two_pow hN (two_le_floor_log_div_log_two_add_one hΔ)
    (by linarith) (lt_two_pow_floor_log_div_log_two_add_one hΔ) hanti hcap).1

/-- Explicit endpoint-shift version with `z = ⌈log Δ / log 2⌉₊` whenever `Δ` is not a power of
`2` (i.e. `Δ < 2 ^ ⌈log Δ / log 2⌉₊`). -/
theorem expSubseq_ceil_endpoint_of_lt {N : ℕ} (hN : 1 ≤ N) {Δ : ℝ} (hΔ : 2 < Δ)
    (hΔlt : Δ < (2 : ℝ) ^ ⌈Real.log Δ / Real.log 2⌉₊) {x : Fin N → ℝ} :
    let z := ⌈Real.log Δ / Real.log 2⌉₊
    let hz : 1 ≤ z := le_trans (by decide) (two_le_ceil_log_div_log_two hΔ)
    (StrictMono x → IsCup x → IsDeltaExpWith Δ .posInc (fun i ↦ expSubseq x z hz i - x ⟨0, hN⟩)) ∧
    (StrictMono x → IsCap x →
      IsDeltaExpWith Δ .negDec (fun i ↦ expSubseq x z hz i - x ⟨N - 1, by omega⟩)) ∧
    (StrictAnti x → IsCup x →
      IsDeltaExpWith Δ .posDec (fun i ↦ expSubseq x z hz i - x ⟨N - 1, by omega⟩)) ∧
    (StrictAnti x → IsCap x →
      IsDeltaExpWith Δ .negInc (fun i ↦ expSubseq x z hz i - x ⟨0, hN⟩)) := by
  have hz2 : 2 ≤ ⌈Real.log Δ / Real.log 2⌉₊ := two_le_ceil_log_div_log_two hΔ
  exact
    ⟨fun hm hc ↦ (isDeltaExpWith_posInc_of_lt_two_pow hN hz2 (by linarith) hΔlt hm hc).1,
     fun hm hc ↦ (isDeltaExpWith_negDec_of_lt_two_pow hN hz2 (by linarith) hΔlt hm hc).1,
     fun ha hc ↦ (isDeltaExpWith_posDec_of_lt_two_pow hN hz2 (by linarith) hΔlt ha hc).1,
     fun ha hc ↦ (isDeltaExpWith_negInc_of_lt_two_pow hN hz2 (by linarith) hΔlt ha hc).1⟩

/-! #### Unconditional subsampling for `Δ ≤ 2 ^ z`
(including exact `z = ⌈log₂ Δ⌉₊` at powers of 2) -/

/-- General `(a)`: for any `1 < Δ ≤ 2 ^ z` and `2 ≤ z`, an increasing cup admits a shift making
the stride-`z` subsequence `(Δ, posInc)`-exponential with all shifted entries strictly positive. -/
theorem exists_shift_posInc_of_le_two_pow {N z : ℕ} (hz : 2 ≤ z) {Δ : ℝ}
    (hΔ : 1 < Δ) (hΔle : Δ ≤ (2 : ℝ) ^ z) {x : Fin N → ℝ}
    (hmono : StrictMono x) (hcup : IsCup x) :
    ∃ s : ℝ, IsDeltaExpWith Δ .posInc (fun i ↦ expSubseq x z (by omega) i + s) ∧
      ∀ i, 0 < expSubseq x z (by omega) i + s := by
  by_cases hm : (N - 1) / z = 0
  · refine ⟨0, fun i ↦ absurd i.isLt (by omega), fun i ↦ absurd i.isLt (by omega)⟩
  · have hm_pos : 0 < (N - 1) / z := Nat.pos_of_ne_zero hm
    let j₀ : Fin N := expSubseqEmb N z (by omega) ⟨0, hm_pos⟩
    have hj₀_pos : 0 < j₀.1 := expSubseqEmb_pos hz ⟨0, hm_pos⟩
    have hN : 1 ≤ N := by have := j₀.isLt; omega
    let ε : ℝ := (x j₀ - x ⟨0, hN⟩) / 2
    have hε : 0 < ε := by
      have hlt : (⟨0, hN⟩ : Fin N) < j₀ := Fin.mk_lt_mk.mpr hj₀_pos
      have : 0 < x j₀ - x ⟨0, hN⟩ := sub_pos.mpr (hmono hlt)
      dsimp only [ε]
      linarith
    let s : ℝ := -(x ⟨0, hN⟩ + ε)
    have hpos : ∀ i : Fin ((N - 1) / z), 0 < expSubseq x z (by omega) i + s := by
      intro i
      have hle : j₀ ≤ expSubseqEmb N z (by omega) i :=
        (expSubseqEmb N z (by omega)).monotone (Fin.mk_le_mk.mpr (Nat.zero_le i.1))
      have hxle : x j₀ ≤ expSubseq x z (by omega) i := hmono.monotone hle
      dsimp only [s]
      linarith [hε, show ε = (x j₀ - x ⟨0, hN⟩) / 2 from rfl]
    refine ⟨s, fun i hi ↦ ?_, hpos⟩
    refine ⟨mul_pos (by linarith) (hpos i), ?_⟩
    let j : ℕ := (i.1 + 1) * z - 1
    have hj1 : 1 ≤ j := by
      have : 2 ≤ (i.1 + 1) * z := by nlinarith
      omega
    have hjz : j + z = (i.1 + 1 + 1) * z - 1 := by
      have : 1 ≤ (i.1 + 1) * z := by nlinarith
      have : (i.1 + 1 + 1) * z = (i.1 + 1) * z + z := by ring
      omega
    have hjz_lt : j + z < N := by
      have h1 := (expSubseqEmb N z (by omega) ⟨i.1 + 1, hi⟩).isLt
      simpa [expSubseqEmb_val, ← hjz] using h1
    have hdub := cup_doubling hcup z j hj1 hjz_lt
    have hfi : (⟨j, by omega⟩ : Fin N) = expSubseqEmb N z (by omega) i := Fin.ext rfl
    have hfi1 : (⟨j + z, hjz_lt⟩ : Fin N) = expSubseqEmb N z (by omega) ⟨i.1 + 1, hi⟩ :=
      Fin.ext hjz
    rw [hfi, hfi1] at hdub
    have hdiff_pos : 0 < expSubseq x z (by omega) i - x ⟨0, hN⟩ := by
      have hlt : (⟨0, hN⟩ : Fin N) < expSubseqEmb N z (by omega) i :=
        Fin.mk_lt_mk.mpr (expSubseqEmb_pos hz i)
      exact sub_pos.mpr (hmono hlt)
    have hmul : Δ * (expSubseq x z (by omega) i - x ⟨0, hN⟩) ≤
        expSubseq x z (by omega) ⟨i.1 + 1, hi⟩ - x ⟨0, hN⟩ :=
      (mul_le_mul_of_nonneg_right hΔle hdiff_pos.le).trans hdub
    have hε_lt : ε < Δ * ε := by nlinarith
    dsimp only [s]
    linarith

/-- General `(b)`: for any `1 < Δ ≤ 2 ^ z` and `2 ≤ z`, an increasing cap admits a shift making
the stride-`z` subsequence `(Δ, negDec)`-exponential with all shifted entries strictly negative. -/
theorem exists_shift_negDec_of_le_two_pow {N z : ℕ} (hz : 2 ≤ z) {Δ : ℝ}
    (hΔ : 1 < Δ) (hΔle : Δ ≤ (2 : ℝ) ^ z) {x : Fin N → ℝ}
    (hmono : StrictMono x) (hcap : IsCap x) :
    ∃ s : ℝ, IsDeltaExpWith Δ .negDec (fun i ↦ expSubseq x z (by omega) i + s) ∧
      ∀ i, expSubseq x z (by omega) i + s < 0 := by
  by_cases hm : (N - 1) / z = 0
  · refine ⟨0, fun i ↦ absurd i.isLt (by omega), fun i ↦ absurd i.isLt (by omega)⟩
  · have hm_pos : 0 < (N - 1) / z := Nat.pos_of_ne_zero hm
    let j₁ : Fin N := expSubseqEmb N z (by omega) ⟨(N - 1) / z - 1, by omega⟩
    have hj₁_lt : j₁.1 < N - 1 := expSubseqEmb_lt_pred (by omega) ⟨(N - 1) / z - 1, by omega⟩
    have hN : 1 ≤ N := by have := j₁.isLt; omega
    let ε : ℝ := (x ⟨N - 1, by omega⟩ - x j₁) / 2
    have hε : 0 < ε := by
      have hlt : j₁ < ⟨N - 1, by omega⟩ := Fin.mk_lt_mk.mpr hj₁_lt
      have : 0 < x ⟨N - 1, by omega⟩ - x j₁ := sub_pos.mpr (hmono hlt)
      dsimp only [ε]
      linarith
    let s : ℝ := -(x ⟨N - 1, by omega⟩ - ε)
    have hneg : ∀ i : Fin ((N - 1) / z), expSubseq x z (by omega) i + s < 0 := by
      intro i
      have hle : expSubseqEmb N z (by omega) i ≤ j₁ :=
        (expSubseqEmb N z (by omega)).monotone (Fin.mk_le_mk.mpr (by omega))
      have hxle : expSubseq x z (by omega) i ≤ x j₁ := hmono.monotone hle
      dsimp only [s]
      linarith [hε, show ε = (x ⟨N - 1, by omega⟩ - x j₁) / 2 from rfl]
    refine ⟨s, fun i hi ↦ ?_, hneg⟩
    refine ⟨mul_pos (by linarith) (neg_pos.mpr (hneg ⟨i.1 + 1, hi⟩)), ?_⟩
    let j : ℕ := (i.1 + 1) * z - 1
    have hjz : j + z = (i.1 + 1 + 1) * z - 1 := by
      have : 1 ≤ (i.1 + 1) * z := by nlinarith
      have : (i.1 + 1 + 1) * z = (i.1 + 1) * z + z := by ring
      omega
    have hjz_lt : j + z + 1 < N := by
      have h1 := expSubseqEmb_lt_pred (N := N) (z := z) (by omega) ⟨i.1 + 1, hi⟩
      simp only [expSubseqEmb_val] at h1
      omega
    have hdub := cap_doubling hcap z j hjz_lt
    have hfi : (⟨j, by omega⟩ : Fin N) = expSubseqEmb N z (by omega) i := Fin.ext rfl
    have hfi1 : (⟨j + z, by omega⟩ : Fin N) = expSubseqEmb N z (by omega) ⟨i.1 + 1, hi⟩ :=
      Fin.ext hjz
    rw [hfi, hfi1] at hdub
    have hdiff_pos : 0 < x ⟨N - 1, by omega⟩ - expSubseq x z (by omega) ⟨i.1 + 1, hi⟩ := by
      have hlt : expSubseqEmb N z (by omega) ⟨i.1 + 1, hi⟩ < ⟨N - 1, by omega⟩ :=
        Fin.mk_lt_mk.mpr (expSubseqEmb_lt_pred (by omega) ⟨i.1 + 1, hi⟩)
      exact sub_pos.mpr (hmono hlt)
    have hmul : Δ * (x ⟨N - 1, by omega⟩ - expSubseq x z (by omega) ⟨i.1 + 1, hi⟩) ≤
        x ⟨N - 1, by omega⟩ - expSubseq x z (by omega) i :=
      (mul_le_mul_of_nonneg_right hΔle hdiff_pos.le).trans hdub
    have hε_lt : ε < Δ * ε := by nlinarith
    dsimp only [s]
    linarith

/-- General `(c)`: for any `1 < Δ ≤ 2 ^ z` and `2 ≤ z`, a decreasing cup admits a shift making
the stride-`z` subsequence `(Δ, posDec)`-exponential with all shifted entries strictly positive. -/
theorem exists_shift_posDec_of_le_two_pow {N z : ℕ} (hz : 2 ≤ z) {Δ : ℝ}
    (hΔ : 1 < Δ) (hΔle : Δ ≤ (2 : ℝ) ^ z) {x : Fin N → ℝ}
    (hanti : StrictAnti x) (hcup : IsCup x) :
    ∃ s : ℝ, IsDeltaExpWith Δ .posDec (fun i ↦ expSubseq x z (by omega) i + s) ∧
      ∀ i, 0 < expSubseq x z (by omega) i + s := by
  obtain ⟨s, hs_exp, hs_neg⟩ :=
    exists_shift_negDec_of_le_two_pow hz hΔ hΔle hanti.neg hcup.neg
  refine ⟨-s, ?_, fun i ↦ by have hi := hs_neg i; simp only [expSubseq_apply] at hi ⊢; linarith⟩
  have hneg := hs_exp.neg
  have hfun : (fun i ↦ -(expSubseq (fun j ↦ -x j) z (by omega) i + s)) =
      (fun i ↦ expSubseq x z (by omega) i + -s) := by
    ext i; simp [expSubseq_apply]; ring
  rw [hfun] at hneg
  exact hneg

/-- General `(d)`: for any `1 < Δ ≤ 2 ^ z` and `2 ≤ z`, a decreasing cap admits a shift making
the stride-`z` subsequence `(Δ, negInc)`-exponential with all shifted entries strictly negative. -/
theorem exists_shift_negInc_of_le_two_pow {N z : ℕ} (hz : 2 ≤ z) {Δ : ℝ}
    (hΔ : 1 < Δ) (hΔle : Δ ≤ (2 : ℝ) ^ z) {x : Fin N → ℝ}
    (hanti : StrictAnti x) (hcap : IsCap x) :
    ∃ s : ℝ, IsDeltaExpWith Δ .negInc (fun i ↦ expSubseq x z (by omega) i + s) ∧
      ∀ i, expSubseq x z (by omega) i + s < 0 := by
  obtain ⟨s, hs_exp, hs_pos⟩ :=
    exists_shift_posInc_of_le_two_pow hz hΔ hΔle hanti.neg hcap.neg
  refine ⟨-s, ?_, fun i ↦ by have hi := hs_pos i; simp only [expSubseq_apply] at hi ⊢; linarith⟩
  have hneg := hs_exp.neg
  have hfun : (fun i ↦ -(expSubseq (fun j ↦ -x j) z (by omega) i + s)) =
      (fun i ↦ expSubseq x z (by omega) i + -s) := by
    ext i; simp [expSubseq_apply]; ring
  rw [hfun] at hneg
  exact hneg

/-- **Exponential subsampling of monotone cup/cap sequences (exact `z = ⌈log₂ Δ⌉₊`, all `Δ > 2`)**:
all four cases `(a)`–`(d)` hold unconditionally, including when `Δ` is a power of `2`. -/
theorem expSubseq_ceil_of_cup_cap {N : ℕ} {Δ : ℝ} (hΔ : 2 < Δ) (x : Fin N → ℝ) :
    let z := ⌈Real.log Δ / Real.log 2⌉₊
    let hz : 1 ≤ z := le_trans (by decide) (two_le_ceil_log_div_log_two hΔ)
    (StrictMono x → IsCup x →
      ∃ s : ℝ, IsDeltaExpWith Δ .posInc (fun i ↦ expSubseq x z hz i + s)) ∧
    (StrictMono x → IsCap x →
      ∃ s : ℝ, IsDeltaExpWith Δ .negDec (fun i ↦ expSubseq x z hz i + s)) ∧
    (StrictAnti x → IsCup x →
      ∃ s : ℝ, IsDeltaExpWith Δ .posDec (fun i ↦ expSubseq x z hz i + s)) ∧
    (StrictAnti x → IsCap x →
      ∃ s : ℝ, IsDeltaExpWith Δ .negInc (fun i ↦ expSubseq x z hz i + s)) := by
  have hz2 : 2 ≤ ⌈Real.log Δ / Real.log 2⌉₊ := two_le_ceil_log_div_log_two hΔ
  have hΔle : Δ ≤ (2 : ℝ) ^ ⌈Real.log Δ / Real.log 2⌉₊ := le_two_pow_ceil_log_div_log_two hΔ
  refine
    ⟨fun hm hc ↦ (exists_shift_posInc_of_le_two_pow hz2 (by linarith) hΔle hm hc).imp fun _ h ↦ h.1,
     fun hm hc ↦ (exists_shift_negDec_of_le_two_pow hz2 (by linarith) hΔle hm hc).imp fun _ h ↦ h.1,
     fun ha hc ↦ (exists_shift_posDec_of_le_two_pow hz2 (by linarith) hΔle ha hc).imp fun _ h ↦ h.1,
     fun ha hc ↦ (exists_shift_negInc_of_le_two_pow hz2 (by linarith) hΔle ha hc).imp fun _ h ↦ h.1⟩

/-- Concrete power-of-`2` boundary witness at `Δ = 4, z = 2`: on the increasing cap
`x = ![0, 4, 6, 7, 8]`, the raw endpoint shift `-x 4 = -8` hits exact equality
`4 * (-(7 - 8)) = -(4 - 8)` (not strict), whereas the perturbed shift `-15 / 2` yields a strictly
`(4, negDec)`-exponential subsequence. -/
theorem pow_two_endpoint_shift_sharpness :
    let x : Fin 5 → ℝ := ![0, 4, 6, 7, 8]
    StrictMono x ∧ IsCap x ∧
      ¬ IsDeltaExpWith 4 .negDec (fun i ↦ expSubseq x 2 (by decide) i - x 4) ∧
      IsDeltaExpWith 4 .negDec (fun i ↦ expSubseq x 2 (by decide) i + (-15 / 2)) := by
  have he0 : expSubseqEmb 5 2 (by decide) 0 = 1 :=
    Fin.ext (by rw [expSubseqEmb_val]; decide)
  have he1 : expSubseqEmb 5 2 (by decide) 1 = 3 :=
    Fin.ext (by rw [expSubseqEmb_val]; decide)
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b hab
    fin_cases a <;> fin_cases b <;> revert hab <;> norm_num
  · rw [isCap_iff]
    intro a b c hab hbc
    fin_cases a <;> fin_cases b <;> fin_cases c <;> revert hab hbc <;> norm_num
  · intro h
    have h0 := h 0 (by decide)
    have h01 : (⟨(0 : Fin ((5 - 1) / 2)).1 + 1, by decide⟩ : Fin ((5 - 1) / 2)) = 1 :=
      Fin.ext (by decide)
    simp only [expSubseq_apply] at h0
    rw [h01, he0, he1] at h0
    norm_num at h0
  · intro i hi
    have hlt : i.1 + 1 < 2 := hi
    have hi0 : i = 0 := Fin.ext (by change i.1 = 0; omega)
    subst hi0
    have h01 : (⟨(0 : Fin ((5 - 1) / 2)).1 + 1, hi⟩ : Fin ((5 - 1) / 2)) = 1 :=
      Fin.ext rfl
    simp only [expSubseq_apply]
    rw [h01, he0, he1]
    norm_num

end ExpSubsampling

/-! ### 3. Quantitative Cup–Cap to `Δ`-Exponential Submatrix Extraction -/

section MatrixExtraction

/-- Any cup–cap matrix `M : Matrix I (Fin N) ℝ` admits row shifts making the stride-`z`
submatrix row-wise `Δ`-exponential with constant nonzero sign on every row, for any `1 < Δ ≤ 2^z`
and `2 ≤ z`. -/
theorem IsCupCapMatrix.exists_deltaExp_shifts_of_le_two_pow {I : Type*} {N z : ℕ} (hz : 2 ≤ z)
    {Δ : ℝ} (hΔ : 1 < Δ) (hΔle : Δ ≤ (2 : ℝ) ^ z) {M : Matrix I (Fin N) ℝ}
    (hM : IsCupCapMatrix M) :
    ∃ s : I → ℝ,
      (∀ i : I, IsDeltaExp Δ (fun j ↦ M i (expSubseqEmb N z (by omega) j) + s i)) ∧
      (∀ i : I, (∀ j, 0 < M i (expSubseqEmb N z (by omega) j) + s i) ∨
        (∀ j, M i (expSubseqEmb N z (by omega) j) + s i < 0)) := by
  classical
  rw [isCupCapMatrix_iff] at hM
  have hrow : ∀ i : I, ∃ si : ℝ,
      IsDeltaExp Δ (fun j ↦ M i (expSubseqEmb N z (by omega) j) + si) ∧
      ((∀ j, 0 < M i (expSubseqEmb N z (by omega) j) + si) ∨
        (∀ j, M i (expSubseqEmb N z (by omega) j) + si < 0)) := by
    intro i
    rcases hM.1 i with hm | ha
    · rcases hM.2 i with hcup | hcap
      · obtain ⟨si, hexp, hpos⟩ := exists_shift_posInc_of_le_two_pow hz hΔ hΔle hm hcup
        exact ⟨si, ⟨.posInc, hexp⟩, Or.inl hpos⟩
      · obtain ⟨si, hexp, hneg⟩ := exists_shift_negDec_of_le_two_pow hz hΔ hΔle hm hcap
        exact ⟨si, ⟨.negDec, hexp⟩, Or.inr hneg⟩
    · rcases hM.2 i with hcup | hcap
      · obtain ⟨si, hexp, hpos⟩ := exists_shift_posDec_of_le_two_pow hz hΔ hΔle ha hcup
        exact ⟨si, ⟨.posDec, hexp⟩, Or.inl hpos⟩
      · obtain ⟨si, hexp, hneg⟩ := exists_shift_negInc_of_le_two_pow hz hΔ hΔle ha hcap
        exact ⟨si, ⟨.negInc, hexp⟩, Or.inr hneg⟩
  exact ⟨fun i ↦ (hrow i).choose, fun i ↦ (hrow i).choose_spec.1, fun i ↦ (hrow i).choose_spec.2⟩

/-- Row-wise `Δ`-exponential subsampling of a cup–cap matrix with exact stride
`z = ⌈log Δ / log 2⌉₊` for any `Δ > 2`. -/
theorem IsCupCapMatrix.exists_deltaExp_shifts {I : Type*} {N : ℕ} {Δ : ℝ} (hΔ : 2 < Δ)
    {M : Matrix I (Fin N) ℝ} (hM : IsCupCapMatrix M) :
    let z := ⌈Real.log Δ / Real.log 2⌉₊
    let hz : 1 ≤ z := le_trans (by decide) (two_le_ceil_log_div_log_two hΔ)
    ∃ s : I → ℝ,
      (∀ i : I, IsDeltaExp Δ (fun j ↦ M i (expSubseqEmb N z hz j) + s i)) ∧
      (∀ i : I, (∀ j, 0 < M i (expSubseqEmb N z hz j) + s i) ∨
        (∀ j, M i (expSubseqEmb N z hz j) + s i < 0)) :=
  hM.exists_deltaExp_shifts_of_le_two_pow (two_le_ceil_log_div_log_two hΔ) (by linarith)
    (le_two_pow_ceil_log_div_log_two hΔ)

private lemma nat_div_pred_ge (n z : ℕ) (hz : 1 ≤ z) :
    (n : ℝ) / (z : ℝ) - 1 ≤ (((n - 1) / z : ℕ) : ℝ) := by
  have hzR : (0 : ℝ) < (z : ℝ) := by exact_mod_cast hz
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hmod : (n - 1) % z ≤ z - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt (n - 1) hz)
    have hdiv := Nat.div_add_mod (n - 1) z
    have hmul : z * ((n - 1) / z) + z = ((n - 1) / z + 1) * z := by ring
    have hnat : n ≤ ((n - 1) / z + 1) * z := by omega
    have hR : (n : ℝ) ≤ ((((n - 1) / z : ℕ) : ℝ) + 1) * (z : ℝ) := by
      exact_mod_cast hnat
    have hdivR : (n : ℝ) / (z : ℝ) ≤ (((n - 1) / z : ℕ) : ℝ) + 1 :=
      (div_le_iff₀ hzR).mpr hR
    linarith

/-- **Combined cup–cap and `Δ`-exponential submatrix extraction**: for every `1 ≤ q` and `2 < Δ`,
there exists `c > 0` such that every `q × N` (`1 ≤ N`) real matrix with injective rows contains
a `q × N₁` column submatrix with `c * (log N)^(1/q) - 1 ≤ N₁` whose shifted rows are all
`Δ`-exponential (with constant nonzero sign on every row). -/
theorem exists_deltaExp_submatrix (q : ℕ) (hq : 1 ≤ q) {Δ : ℝ} (hΔ : 2 < Δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ), 1 ≤ N → ∀ M : Matrix (Fin q) (Fin N) ℝ,
      (∀ i : Fin q, Function.Injective (M i)) →
      ∃ (N₁ : ℕ) (ι : Fin N₁ ↪o Fin N) (s : Fin q → ℝ),
        c * (Real.log (N : ℝ)) ^ ((1 : ℝ) / (q : ℝ)) - 1 ≤ (N₁ : ℝ) ∧
          (∀ i : Fin q, IsDeltaExp Δ (fun j ↦ M i (ι j) + s i)) ∧
          (∀ i : Fin q, (∀ j, 0 < M i (ι j) + s i) ∨ (∀ j, M i (ι j) + s i < 0)) := by
  obtain ⟨c₀, hc₀, hcc⟩ := exists_cupCap_submatrix q hq
  let z : ℕ := ⌈Real.log Δ / Real.log 2⌉₊
  have hz2 : 2 ≤ z := two_le_ceil_log_div_log_two hΔ
  have hzR : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
  refine ⟨c₀ / (z : ℝ), div_pos hc₀ hzR, fun N hN M hinj ↦ ?_⟩
  obtain ⟨N₀, ι₀, hN₀, hM₀⟩ := hcc N hN M hinj
  obtain ⟨s, hs_exp, hs_sign⟩ :=
    hM₀.exists_deltaExp_shifts_of_le_two_pow hz2 (by linarith) (le_two_pow_ceil_log_div_log_two hΔ)
  let N₁ : ℕ := (N₀ - 1) / z
  let ι : Fin N₁ ↪o Fin N := (expSubseqEmb N₀ z (by omega)).trans ι₀
  refine ⟨N₁, ι, s, ?_, ?_, ?_⟩
  · calc (c₀ / (z : ℝ)) * (Real.log (N : ℝ)) ^ ((1 : ℝ) / (q : ℝ)) - 1
        = (c₀ * (Real.log (N : ℝ)) ^ ((1 : ℝ) / (q : ℝ))) / (z : ℝ) - 1 := by ring
      _ ≤ (N₀ : ℝ) / (z : ℝ) - 1 := by linarith [div_le_div_of_nonneg_right hN₀ hzR.le]
      _ ≤ (N₁ : ℝ) := nat_div_pred_ge N₀ z (by omega)
  · intro i
    simpa [ι, Matrix.submatrix_apply] using hs_exp i
  · intro i
    simpa [ι, Matrix.submatrix_apply] using hs_sign i

/-- **Asymptotic `Δ`-exponential submatrix extraction for large `N`**: for every `1 ≤ q` and
`2 < Δ`, there exist `c' > 0` and `N₀ : ℕ` such that for all `N ≥ N₀`, every `q × N` real matrix
with injective rows contains a `q × N₁` shifted `Δ`-exponential submatrix with
`c' * (log N)^(1/q) ≤ N₁` and `2 ≤ N₁`. -/
theorem exists_deltaExp_submatrix_large (q : ℕ) (hq : 1 ≤ q) {Δ : ℝ} (hΔ : 2 < Δ) :
    ∃ c' : ℝ, 0 < c' ∧ ∃ N₀ : ℕ, ∀ (N : ℕ), N₀ ≤ N → ∀ M : Matrix (Fin q) (Fin N) ℝ,
      (∀ i : Fin q, Function.Injective (M i)) →
      ∃ (N₁ : ℕ) (ι : Fin N₁ ↪o Fin N) (s : Fin q → ℝ),
        c' * (Real.log (N : ℝ)) ^ ((1 : ℝ) / (q : ℝ)) ≤ (N₁ : ℝ) ∧
          2 ≤ N₁ ∧
          ∀ i : Fin q, IsDeltaExp Δ (fun j ↦ M i (ι j) + s i) := by
  obtain ⟨c, hc, hbase⟩ := exists_deltaExp_submatrix q hq hΔ
  let N₀ : ℕ := ⌈Real.exp ((4 / c) ^ q)⌉₊ + 2
  refine ⟨c / 2, by positivity, N₀, fun N hN M hinj ↦ ?_⟩
  have hN1 : 1 ≤ N := by omega
  obtain ⟨N₁, ι, s, hN₁_ge, hexp, _⟩ := hbase N hN1 M hinj
  have hlog_ge : (4 / c) ^ q ≤ Real.log (N : ℝ) := by
    have hexp_le : Real.exp ((4 / c) ^ q) ≤ (N : ℝ) := by
      have h1 : Real.exp ((4 / c) ^ q) ≤ (⌈Real.exp ((4 / c) ^ q)⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈Real.exp ((4 / c) ^ q)⌉₊ : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (by omega : ⌈Real.exp ((4 / c) ^ q)⌉₊ ≤ N)
      exact h1.trans h2
    calc (4 / c) ^ q = Real.log (Real.exp ((4 / c) ^ q)) := (Real.log_exp _).symm
      _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos _) hexp_le
  have hrpow_ge : 4 / c ≤ (Real.log (N : ℝ)) ^ ((1 : ℝ) / (q : ℝ)) := by
    have hq_ne : q ≠ 0 := by omega
    have hpos : (0 : ℝ) ≤ 4 / c := by positivity
    calc 4 / c = (((4 / c) ^ q : ℝ) ^ ((1 : ℝ) / (q : ℝ))) := by
          rw [one_div]
          exact (Real.pow_rpow_inv_natCast hpos hq_ne).symm
      _ ≤ (Real.log (N : ℝ)) ^ ((1 : ℝ) / (q : ℝ)) :=
          Real.rpow_le_rpow (by positivity) hlog_ge (by positivity)
  have hc_ge : 4 ≤ c * (Real.log (N : ℝ)) ^ ((1 : ℝ) / (q : ℝ)) := by
    have h := mul_le_mul_of_nonneg_left hrpow_ge hc.le
    have heq : c * (4 / c) = 4 := by field_simp [hc.ne']
    linarith
  have hN₁_half : (c / 2) * (Real.log (N : ℝ)) ^ ((1 : ℝ) / (q : ℝ)) ≤ (N₁ : ℝ) := by
    linarith
  have hN₁_two : 2 ≤ N₁ := by
    have h3 : (2 : ℝ) ≤ (N₁ : ℝ) := by linarith
    exact_mod_cast h3
  exact ⟨N₁, ι, s, hN₁_half, hN₁_two, hexp⟩

end MatrixExtraction

end Papers.arxiv_2208_01010
