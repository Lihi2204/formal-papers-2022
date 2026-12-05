module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit, "Intertwining of
   Complementary Thue-Morse Factors", arXiv:2203.02917 (v1), https://arxiv.org/abs/2203.02917.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.AutomaticSequence.LinearRepresentation
public import Papers.arxiv_2203_02917.FactorCounts

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Linear Representations and Minimizations for Thue-Morse Factor Counts

Most-significant-digit-first binary linear representations `(v₁, γ₁, w₁)` through `(v₄, γ₄, w₄)`
for `f(n + 1)`, `A006165(n)`, `g(n + 1)`, and `A060973(n)`, together with the rank-`1` and rank-`0`
minimized difference representations establishing `f(n + 1) = 2 * A006165(n)` (`1 ≤ n`) and
`g(n + 1) = A060973(n)` (`0 ≤ n`), from Section 4 of Jeffrey Shallit, *Intertwining of
Complementary Thue-Morse Factors* (`arXiv:2203.02917v1`).

## Main declarations

- `Papers.«arxiv-2203.02917».decodeFin2MSB`, `Papers.«arxiv-2203.02917».msbDigits`,
  `Papers.«arxiv-2203.02917».decodeFin2MSB_msbDigits`,
  `Papers.«arxiv-2203.02917».eval_eq_eval_msbDigits_of_stepVec_zero`: MSB-first base-`2` digit
  decoding, canonical expansion over `Fin 2`, and leading-zero invariance.
- `Papers.«arxiv-2203.02917».linRepF`, `Papers.«arxiv-2203.02917».evalVec_linRepF_msbDigits`,
  `Papers.«arxiv-2203.02917».eval_linRepF`: rank-`4` representation `(v₁, γ₁, w₁)` for `f(n + 1)`.
- `Papers.«arxiv-2203.02917».linRepA006165`,
  `Papers.«arxiv-2203.02917».evalVec_linRepA006165_msbDigits`,
  `Papers.«arxiv-2203.02917».eval_linRepA006165`: rank-`4` representation `(v₂, γ₂, w₂)` for
  `oeisA006165`.
- `Papers.«arxiv-2203.02917».linRepG`, `Papers.«arxiv-2203.02917».evalVec_linRepG_msbDigits`,
  `Papers.«arxiv-2203.02917».eval_linRepG`: rank-`6` representation `(v₃, γ₃, w₃)` for `g(n + 1)`.
- `Papers.«arxiv-2203.02917».linRepA060973`,
  `Papers.«arxiv-2203.02917».evalVec_linRepA060973_msbDigits`,
  `Papers.«arxiv-2203.02917».eval_linRepA060973`: rank-`4` representation `(v₄, γ₄, w₄)` for
  `oeisA060973`.
- `Papers.«arxiv-2203.02917».linRepDiffF`, `Papers.«arxiv-2203.02917».linRepDiffFMin`,
  `Papers.«arxiv-2203.02917».eval_linRepDiffF_eq_eval_linRepDiffFMin`,
  `Papers.«arxiv-2203.02917».one_le_rank_of_eval_eq_linRepDiffF`,
  `Papers.«arxiv-2203.02917».linRepDiffG`, `Papers.«arxiv-2203.02917».linRepDiffGMin`,
  `Papers.«arxiv-2203.02917».eval_linRepDiffG_eq_eval_linRepDiffGMin`: difference representations
  and rank-`1` / rank-`0` minimizations.

## Source correspondence

- `int-arxiv.tex`, lines 446–516: `decodeFin2MSB`, `msbDigits`,
  `linRepF`, `evalVec_linRepF_msbDigits`, `eval_linRepF`, `linRepA006165`,
  `evalVec_linRepA006165_msbDigits`, `eval_linRepA006165`.
- `int-arxiv.tex`, lines 517–523: `linRepDiffF`, `linRepDiffFMin`,
  `eval_linRepDiffF_eq_eval_linRepDiffFMin`, `one_le_rank_of_eval_eq_linRepDiffF`,
  `fCount_succ_eq_two_mul_oeisA006165_of_linRep`.
- `int-arxiv.tex`, lines 524–603: `linRepG`,
  `evalVec_linRepG_msbDigits`, `eval_linRepG`, `linRepA060973`,
  `evalVec_linRepA060973_msbDigits`, `eval_linRepA060973`, `linRepDiffG`, `linRepDiffGMin`,
  `eval_linRepDiffG_eq_eval_linRepDiffGMin`, `gCount_succ_eq_oeisA060973_of_linRep`.
-/

public section

namespace Papers.arxiv_2203_02917

open TauCeti
open scoped Matrix

/-! ### 1. MSB-First Base-`2` Digit Decoding and Canonical Expansion over `Fin 2` -/

/-- Most-significant-digit-first binary decoding of a word over `Fin 2` into `ℕ`. -/
def decodeFin2MSB (w : List (Fin 2)) : ℕ := w.foldl (fun acc d ↦ 2 * acc + d.val) 0
/-- Definitional unfolding of `decodeFin2MSB`. -/
theorem decodeFin2MSB_def (w : List (Fin 2)) :
    decodeFin2MSB w = w.foldl (fun acc d ↦ 2 * acc + d.val) 0 := by rfl
/-- The empty binary word decodes to `0`. -/
@[simp] theorem decodeFin2MSB_nil : decodeFin2MSB [] = 0 := by rfl

private lemma foldl_decodeFin2MSB (w : List (Fin 2)) (acc : ℕ) :
    w.foldl (fun (a : ℕ) (d : Fin 2) ↦ 2 * a + d.val) acc =
      2 ^ w.length * acc + decodeFin2MSB w := by
  induction w generalizing acc with
  | nil => simp [decodeFin2MSB_def]
  | cons d w ih =>
    rw [decodeFin2MSB_def, List.foldl_cons, List.foldl_cons, List.length_cons, Nat.pow_succ,
      ih (2 * acc + d.val), ih (2 * 0 + d.val), Nat.mul_add, Nat.add_assoc, Nat.mul_assoc]; simp

/-- Prepending a most-significant digit `d` adds `2 ^ w.length * d.val`. -/
@[simp] theorem decodeFin2MSB_cons (d : Fin 2) (w : List (Fin 2)) :
    decodeFin2MSB (d :: w) = 2 ^ w.length * d.val + decodeFin2MSB w := by
  rw [decodeFin2MSB_def, List.foldl_cons, foldl_decodeFin2MSB]; simp
/-- Appending a least-significant digit `d` maps `decodeFin2MSB w` to `2 * decodeFin2MSB w + d`. -/
@[simp] theorem decodeFin2MSB_append_singleton (w : List (Fin 2)) (d : Fin 2) :
    decodeFin2MSB (w ++ [d]) = 2 * decodeFin2MSB w + d.val := by simp [decodeFin2MSB_def]
/-- Leading `0` digits leave `decodeFin2MSB` unchanged. -/
theorem decodeFin2MSB_zero_cons (w : List (Fin 2)) : decodeFin2MSB (0 :: w) = decodeFin2MSB w := by
  simp
/-- Agreement between `decodeFin2MSB` and reversed `Nat.ofDigits 2`. -/
theorem decodeFin2MSB_eq_ofDigits (w : List (Fin 2)) :
    decodeFin2MSB w = Nat.ofDigits 2 (w.map Fin.val).reverse := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w d ih => simp [ih, Nat.ofDigits_cons, Nat.add_comm]

/-- Canonical most-significant-digit-first binary expansion of `n : ℕ` over `Fin 2` (`0 ↦ []`). -/
def msbDigits (n : ℕ) : List (Fin 2) := ((Nat.digits 2 n).map (Fin.ofNat 2)).reverse
/-- Definitional unfolding of `msbDigits`. -/
theorem msbDigits_def (n : ℕ) :
    msbDigits n = ((Nat.digits 2 n).map (Fin.ofNat 2)).reverse := by rfl
/-- Canonical MSB binary expansion of `0` is the empty word `[]`. -/
@[simp] theorem msbDigits_zero : msbDigits 0 = [] := by simp [msbDigits_def]
/-- Canonical MSB binary expansion of `1` is `[1]`. -/
@[simp] theorem msbDigits_one : msbDigits 1 = [1] := by simp [msbDigits_def]

/-- For nonzero `n`, `msbDigits (2 * n)` appends `0` to `msbDigits n`. -/
theorem msbDigits_two_mul {n : ℕ} (hn : n ≠ 0) : msbDigits (2 * n) = msbDigits n ++ [0] := by
  rw [msbDigits_def, msbDigits_def, Nat.digits_def' (by decide) (by omega)]
  simp [show 2 * n % 2 = 0 by omega, show 2 * n / 2 = n by omega]
/-- For every `n : ℕ`, `msbDigits (2 * n + 1)` appends `1` to `msbDigits n`. -/
theorem msbDigits_two_mul_add_one (n : ℕ) : msbDigits (2 * n + 1) = msbDigits n ++ [1] := by
  rw [msbDigits_def, msbDigits_def, Nat.digits_def' (by decide) (by omega)]
  simp [show (2 * n + 1) % 2 = 1 by omega, show (2 * n + 1) / 2 = n by omega]

private lemma msbDigits_two : msbDigits 2 = [1, 0] := by
  simpa using msbDigits_two_mul (n := 1) (by decide)
private lemma msbDigits_three : msbDigits 3 = [1, 1] := by simpa using msbDigits_two_mul_add_one 1

/-- Decoding `msbDigits n` recovers `n` for every `n : ℕ`. -/
@[simp] theorem decodeFin2MSB_msbDigits (n : ℕ) : decodeFin2MSB (msbDigits n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
      · rw [msbDigits_two_mul (by omega), decodeFin2MSB_append_singleton, ih k (by omega)]; simp
      · rw [msbDigits_two_mul_add_one, decodeFin2MSB_append_singleton, ih k (by omega)]; simp

/-- If `ρ.init` is fixed by digit `0`, `ρ.evalVec w` depends only on `decodeFin2MSB w`. -/
theorem evalVec_eq_evalVec_msbDigits_of_stepVec_zero {ι : Type*} {R : Type*} [Fintype ι]
    [NonUnitalNonAssocSemiring R] (ρ : LinearRepresentation (Fin 2) ι R)
    (h0 : ρ.stepVec ρ.init 0 = ρ.init) (w : List (Fin 2)) :
    ρ.evalVec w = ρ.evalVec (msbDigits (decodeFin2MSB w)) := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w d ih =>
    rw [LinearRepresentation.evalVec_append_singleton, ih,
      ← LinearRepresentation.evalVec_append_singleton, decodeFin2MSB_append_singleton]
    fin_cases d
    · simp only [Fin.zero_eta, Nat.add_zero]
      rcases eq_or_ne (decodeFin2MSB w) 0 with hn | hn
      · simp [hn, h0]
      · rw [msbDigits_two_mul hn]
    · simp only [Fin.mk_one, msbDigits_two_mul_add_one]

/-- If `ρ.init` is fixed by digit `0`, `ρ.eval w` agrees with `ρ.eval (msbDigits (decodeFin2MSB w))`
on every word `w : List (Fin 2)`. -/
theorem eval_eq_eval_msbDigits_of_stepVec_zero {ι : Type*} {R : Type*} [Fintype ι]
    [NonUnitalNonAssocSemiring R] (ρ : LinearRepresentation (Fin 2) ι R)
    (h0 : ρ.stepVec ρ.init 0 = ρ.init) (w : List (Fin 2)) :
    ρ.eval w = ρ.eval (msbDigits (decodeFin2MSB w)) := by
  rw [LinearRepresentation.eval_def, LinearRepresentation.eval_def,
    evalVec_eq_evalVec_msbDigits_of_stepVec_zero ρ h0 w]

/-! ### 2. Linear Representation `(v₁, γ₁, w₁)` for `f(n + 1)` -/

/-- Rank-`4` integer linear representation `(v₁, γ₁, w₁)` over `Fin 2` computing `fCount (n + 1)`
most significant digit first. -/
def linRepF : LinearRepresentation (Fin 2) (Fin 4) ℤ where
  init := ![1, 0, 0, 0]
  transition d :=
    if d = 0 then Matrix.of ![![1, 0, 0, 0], ![0, 2, 0, 0], ![0, 0, 0, 2], ![0, 0, 0, 1]]
    else Matrix.of ![![0, 1, 1, 0], ![0, 2, 0, 0], ![0, 2, 0, 0], ![0, 1, 0, 1]]
  final := ![0, 1, 1, 0]
@[simp] theorem linRepF_init : linRepF.init = ![1, 0, 0, 0] := by rfl
@[simp] theorem linRepF_transition_zero : linRepF.transition 0 =
    Matrix.of ![![1, 0, 0, 0], ![0, 2, 0, 0], ![0, 0, 0, 2], ![0, 0, 0, 1]] := by rfl
@[simp] theorem linRepF_transition_one : linRepF.transition 1 =
    Matrix.of ![![0, 1, 1, 0], ![0, 2, 0, 0], ![0, 2, 0, 0], ![0, 1, 0, 1]] := by rfl
@[simp] theorem linRepF_final : linRepF.final = ![0, 1, 1, 0] := by rfl
/-- Rank of `linRepF` is `4`. -/
@[simp] theorem rank_linRepF : linRepF.rank = 4 := Fintype.card_fin 4

private lemma stepVec_linRepF_zero (a b c d : ℤ) :
    linRepF.stepVec ![a, b, c, d] 0 = ![a, 2 * b, 0, 2 * c + d] := by
  ext j; fin_cases j <;>
    simp [LinearRepresentation.stepVec_apply, dotProduct, Fin.sum_univ_four, mul_comm]
private lemma stepVec_linRepF_one (a b c d : ℤ) :
    linRepF.stepVec ![a, b, c, d] 1 = ![0, a + 2 * b + 2 * c + d, a, d] := by
  ext j; fin_cases j <;>
    simp [LinearRepresentation.stepVec_apply, dotProduct, Fin.sum_univ_four, mul_comm]

/-- Leading-zero invariance of `linRepF.init` under transition `0`. -/
theorem stepVec_linRepF_init_zero : linRepF.stepVec linRepF.init 0 = linRepF.init := by
  simpa using stepVec_linRepF_zero 1 0 0 0

/-- Closed-form reachable state vector of `linRepF` on `msbDigits n` for `2 ≤ n`. -/
theorem evalVec_linRepF_msbDigits {n : ℕ} (hn : 2 ≤ n) :
    linRepF.evalVec (msbDigits n) =
      ![0, (fCount (n + 1) : ℤ), 0, (fCount (n + 2) : ℤ) - (fCount (n + 1) : ℤ)] := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn4 : n < 4
    · obtain ⟨_, _, h3, h4, h5, _⟩ := fCount_table_values
      interval_cases n
      · rw [msbDigits_two]; change linRepF.stepVec (linRepF.stepVec linRepF.init 1) 0 = _
        rw [linRepF_init, stepVec_linRepF_one, stepVec_linRepF_zero, h3, h4]; ext j
        fin_cases j <;> simp
      · rw [msbDigits_three]; change linRepF.stepVec (linRepF.stepVec linRepF.init 1) 1 = _
        rw [linRepF_init, stepVec_linRepF_one, stepVec_linRepF_one, h4, h5]; ext j
        fin_cases j <;> simp
    · rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · have hm : 2 ≤ m := by omega
        rw [msbDigits_two_mul (by omega), LinearRepresentation.evalVec_append_singleton,
          ih m (by omega) hm, stepVec_linRepF_zero, fCount_two_mul_add_one hm,
          show 2 * m + 2 = 2 * (m + 1) by omega, fCount_two_mul (by omega)]
        ext j; (fin_cases j <;> simp); ring
      · have hm : 2 ≤ m := by omega
        rw [msbDigits_two_mul_add_one, LinearRepresentation.evalVec_append_singleton,
          ih m (by omega) hm, stepVec_linRepF_one, show 2 * m + 1 + 1 = 2 * (m + 1) by omega,
          show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by omega, fCount_two_mul (by omega),
          fCount_two_mul_add_one (by omega)]
        ext j; (fin_cases j <;> simp) <;> ring

/-- Evaluating `linRepF` on `msbDigits n` yields `(fCount (n + 1) : ℤ)` for all `n : ℕ`. -/
theorem eval_linRepF_msbDigits (n : ℕ) : linRepF.eval (msbDigits n) = (fCount (n + 1) : ℤ) := by
  by_cases hn : n < 2
  · interval_cases n <;> simp [LinearRepresentation.eval_nil, LinearRepresentation.eval_singleton,
      dotProduct, Fin.sum_univ_four]
  · rw [LinearRepresentation.eval_def, evalVec_linRepF_msbDigits (by omega), linRepF_final]
    simp [dotProduct, Fin.sum_univ_four]

/-- Evaluating `linRepF` on any binary word `w` yields `(fCount (decodeFin2MSB w + 1) : ℤ)`. -/
@[simp] theorem eval_linRepF (w : List (Fin 2)) :
    linRepF.eval w = (fCount (decodeFin2MSB w + 1) : ℤ) := by
  rw [eval_eq_eval_msbDigits_of_stepVec_zero linRepF stepVec_linRepF_init_zero w,
    eval_linRepF_msbDigits]

/-! ### 3. Linear Representation `(v₂, γ₂, w₂)` for `oeisA006165` -/

/-- Rank-`4` integer linear representation `(v₂, γ₂, w₂)` over `Fin 2` computing `oeisA006165 n`
most significant digit first. -/
def linRepA006165 : LinearRepresentation (Fin 2) (Fin 4) ℤ where
  init := ![1, 1, 1, 0]
  transition d :=
    if d = 0 then Matrix.of ![![2, 1, 0, 0], ![0, 1, 0, 0], ![-1, -1, 1, 0], ![-1, 0, 0, 0]]
    else Matrix.of ![![1, 0, 0, 0], ![1, 2, 0, 0], ![-1, -1, 0, 1], ![0, 0, 0, 0]]
  final := ![1, 0, 0, 0]
@[simp] theorem linRepA006165_init : linRepA006165.init = ![1, 1, 1, 0] := by rfl
@[simp] theorem linRepA006165_transition_zero : linRepA006165.transition 0 =
    Matrix.of ![![2, 1, 0, 0], ![0, 1, 0, 0], ![-1, -1, 1, 0], ![-1, 0, 0, 0]] := by rfl
@[simp] theorem linRepA006165_transition_one : linRepA006165.transition 1 =
    Matrix.of ![![1, 0, 0, 0], ![1, 2, 0, 0], ![-1, -1, 0, 1], ![0, 0, 0, 0]] := by rfl
@[simp] theorem linRepA006165_final : linRepA006165.final = ![1, 0, 0, 0] := by rfl
/-- Rank of `linRepA006165` is `4`. -/
@[simp] theorem rank_linRepA006165 : linRepA006165.rank = 4 := Fintype.card_fin 4

private lemma stepVec_linRepA006165_zero (a b c d : ℤ) :
    linRepA006165.stepVec ![a, b, c, d] 0 = ![2 * a - c - d, a + b - c, c, 0] := by
  ext j; (fin_cases j <;> simp [LinearRepresentation.stepVec_apply, dotProduct, Fin.sum_univ_four])
    <;> ring
private lemma stepVec_linRepA006165_one (a b c d : ℤ) :
    linRepA006165.stepVec ![a, b, c, d] 1 = ![a + b - c, 2 * b - c, 0, c] := by
  ext j; (fin_cases j <;> simp [LinearRepresentation.stepVec_apply, dotProduct, Fin.sum_univ_four])
    <;> ring

/-- Leading-zero invariance of `linRepA006165.init` under transition `0`. -/
theorem stepVec_linRepA006165_init_zero :
    linRepA006165.stepVec linRepA006165.init 0 = linRepA006165.init := by
  rw [linRepA006165_init, stepVec_linRepA006165_zero]; ext j; fin_cases j <;> simp

/-- Closed-form reachable state vector of `linRepA006165` on `msbDigits n` for `2 ≤ n`. -/
theorem evalVec_linRepA006165_msbDigits {n : ℕ} (hn : 2 ≤ n) :
    linRepA006165.evalVec (msbDigits n) =
      ![(oeisA006165 n : ℤ), (oeisA006165 (n + 1) : ℤ), 0, 0] := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn4 : n < 4
    · have h3 : oeisA006165 3 = 2 := by simpa using oeisA006165_two_mul_add_one 1
      have h4 : oeisA006165 4 = 2 := by simpa using oeisA006165_two_mul 2
      interval_cases n
      · rw [msbDigits_two]; change linRepA006165.stepVec (linRepA006165.stepVec _ 1) 0 = _
        rw [linRepA006165_init, stepVec_linRepA006165_one, stepVec_linRepA006165_zero,
          oeisA006165_two, h3]; ext j; fin_cases j <;> simp
      · rw [msbDigits_three]; change linRepA006165.stepVec (linRepA006165.stepVec _ 1) 1 = _
        rw [linRepA006165_init, stepVec_linRepA006165_one, stepVec_linRepA006165_one, h3, h4]
        ext j; fin_cases j <;> simp
    · rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · have hm : 2 ≤ m := by omega
        rw [msbDigits_two_mul (by omega), LinearRepresentation.evalVec_append_singleton,
          ih m (by omega) hm, stepVec_linRepA006165_zero, oeisA006165_two_mul_int m,
          oeisA006165_two_mul_add_one_int m]
        simp only [show m ≠ 0 by omega, show m ≠ 1 by omega, ↓reduceIte]
        ext j; (fin_cases j <;> simp); ring
      · have hm : 2 ≤ m := by omega
        rw [msbDigits_two_mul_add_one, LinearRepresentation.evalVec_append_singleton,
          ih m (by omega) hm, stepVec_linRepA006165_one, oeisA006165_two_mul_add_one_int m,
          show 2 * m + 1 + 1 = 2 * (m + 1) by omega, oeisA006165_two_mul_int (m + 1)]
        simp only [show m ≠ 0 by omega, show m + 1 ≠ 0 by omega, show m + 1 ≠ 1 by omega,
          ↓reduceIte]
        ext j; (fin_cases j <;> simp); ring

/-- Evaluating `linRepA006165` on `msbDigits n` yields `(oeisA006165 n : ℤ)` for all `n : ℕ`. -/
theorem eval_linRepA006165_msbDigits (n : ℕ) :
    linRepA006165.eval (msbDigits n) = (oeisA006165 n : ℤ) := by
  by_cases hn : n < 2
  · interval_cases n <;> simp [LinearRepresentation.eval_nil, LinearRepresentation.eval_singleton,
      dotProduct, Fin.sum_univ_four]
  · rw [LinearRepresentation.eval_def, evalVec_linRepA006165_msbDigits (by omega),
      linRepA006165_final]; simp [dotProduct, Fin.sum_univ_four]

/-- Evaluating `linRepA006165` on any binary word `w` yields `(oeisA006165 (decodeFin2MSB w) : ℤ)`.
-/
@[simp] theorem eval_linRepA006165 (w : List (Fin 2)) :
    linRepA006165.eval w = (oeisA006165 (decodeFin2MSB w) : ℤ) := by
  rw [eval_eq_eval_msbDigits_of_stepVec_zero linRepA006165 stepVec_linRepA006165_init_zero w,
    eval_linRepA006165_msbDigits]

/-! ### 4. Linear Representation `(v₃, γ₃, w₃)` for `g(n + 1)` -/

/-- Rank-`6` integer linear representation `(v₃, γ₃, w₃)` over `Fin 2` computing `gCount (n + 1)`
most significant digit first. -/
def linRepG : LinearRepresentation (Fin 2) (Fin 6) ℤ where
  init := ![1, 1, 0, 0, 0, 0]
  transition d :=
    if d = 0 then
      Matrix.of ![![1, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0],
        ![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 1, 1], ![0, 0, 0, 0, 0, 2]]
    else
      Matrix.of ![![0, 0, 1, 0, 0, 0], ![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0],
        ![0, 0, 0, 1, 0, 1], ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 2]]
  final := ![0, 0, 0, 0, 1, 1]
@[simp] theorem linRepG_init : linRepG.init = ![1, 1, 0, 0, 0, 0] := by rfl
@[simp] theorem linRepG_transition_zero : linRepG.transition 0 =
    Matrix.of ![![1, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0],
      ![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 1, 1], ![0, 0, 0, 0, 0, 2]] := by rfl
@[simp] theorem linRepG_transition_one : linRepG.transition 1 =
    Matrix.of ![![0, 0, 1, 0, 0, 0], ![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 1, 0, 1], ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 2]] := by rfl
@[simp] theorem linRepG_final : linRepG.final = ![0, 0, 0, 0, 1, 1] := by rfl
/-- Rank of `linRepG` is `6`. -/
@[simp] theorem rank_linRepG : linRepG.rank = 6 := Fintype.card_fin 6

private lemma stepVec_linRepG_zero (s₀ s₁ s₂ s₃ s₄ s₅ : ℤ) :
    linRepG.stepVec ![s₀, s₁, s₂, s₃, s₄, s₅] 0 = ![s₀, s₀, 0, s₃, s₂ + s₄, s₄ + 2 * s₅] := by
  ext j; fin_cases j <;>
    simp [LinearRepresentation.stepVec_apply, dotProduct, Fin.sum_univ_six, mul_comm]
private lemma stepVec_linRepG_one (s₀ s₁ s₂ s₃ s₄ s₅ : ℤ) :
    linRepG.stepVec ![s₀, s₁, s₂, s₃, s₄, s₅] 1 = ![0, 0, s₀, s₁ + s₃, s₄, s₃ + 2 * s₅] := by
  ext j; fin_cases j <;>
    simp [LinearRepresentation.stepVec_apply, dotProduct, Fin.sum_univ_six, mul_comm]

/-- Leading-zero invariance of `linRepG.init` under transition `0`. -/
theorem stepVec_linRepG_init_zero : linRepG.stepVec linRepG.init 0 = linRepG.init := by
  simpa using stepVec_linRepG_zero 1 1 0 0 0 0

/-- Closed-form reachable state vector of `linRepG` on `msbDigits n` for `2 ≤ n`. -/
theorem evalVec_linRepG_msbDigits {n : ℕ} (hn : 2 ≤ n) :
    linRepG.evalVec (msbDigits n) =
      ![0, 0, 0, 1, (gCount (n + 1) : ℤ) + 1 - (gCount (n + 2) : ℤ), (gCount (n + 2) : ℤ) - 1] := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn4 : n < 4
    · obtain ⟨_, _, h3, h4, h5, _⟩ := gCount_table_values
      interval_cases n
      · rw [msbDigits_two]; change linRepG.stepVec (linRepG.stepVec linRepG.init 1) 0 = _
        rw [linRepG_init, stepVec_linRepG_one, stepVec_linRepG_zero, h3, h4]; ext j
        fin_cases j <;> simp
      · rw [msbDigits_three]; change linRepG.stepVec (linRepG.stepVec linRepG.init 1) 1 = _
        rw [linRepG_init, stepVec_linRepG_one, stepVec_linRepG_one, h4, h5]; ext j
        fin_cases j <;> simp
    · rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · have hm : 2 ≤ m := by omega
        rw [msbDigits_two_mul (by omega), LinearRepresentation.evalVec_append_singleton,
          ih m (by omega) hm, stepVec_linRepG_zero, gCount_two_mul_add_one hm,
          show 2 * m + 2 = 2 * (m + 1) by omega, gCount_two_mul (by omega)]
        ext j; (fin_cases j <;> simp) <;> ring
      · have hm : 2 ≤ m := by omega
        rw [msbDigits_two_mul_add_one, LinearRepresentation.evalVec_append_singleton,
          ih m (by omega) hm, stepVec_linRepG_one, show 2 * m + 1 + 1 = 2 * (m + 1) by omega,
          show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by omega, gCount_two_mul (by omega),
          gCount_two_mul_add_one (by omega)]
        ext j; (fin_cases j <;> simp) <;> ring

/-- Evaluating `linRepG` on `msbDigits n` yields `(gCount (n + 1) : ℤ)` for all `n : ℕ`. -/
theorem eval_linRepG_msbDigits (n : ℕ) : linRepG.eval (msbDigits n) = (gCount (n + 1) : ℤ) := by
  by_cases hn : n < 2
  · interval_cases n <;> simp [LinearRepresentation.eval_nil, LinearRepresentation.eval_singleton,
      dotProduct, Fin.sum_univ_six]
  · rw [LinearRepresentation.eval_def, evalVec_linRepG_msbDigits (by omega), linRepG_final]
    simp [dotProduct, Fin.sum_univ_six]

/-- Evaluating `linRepG` on any binary word `w` yields `(gCount (decodeFin2MSB w + 1) : ℤ)`. -/
@[simp] theorem eval_linRepG (w : List (Fin 2)) :
    linRepG.eval w = (gCount (decodeFin2MSB w + 1) : ℤ) := by
  rw [eval_eq_eval_msbDigits_of_stepVec_zero linRepG stepVec_linRepG_init_zero w,
    eval_linRepG_msbDigits]

/-! ### 5. Linear Representation `(v₄, γ₄, w₄)` for `oeisA060973` -/

/-- Rank-`4` integer linear representation `(v₄, γ₄, w₄)` over `Fin 2` computing `oeisA060973 n`
most significant digit first. -/
def linRepA060973 : LinearRepresentation (Fin 2) (Fin 4) ℤ where
  init := ![0, 0, 1, 0]
  transition d :=
    if d = 0 then Matrix.of ![![2, 1, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![1, 0, 0, 0]]
    else Matrix.of ![![1, 0, 0, 0], ![1, 2, 0, 0], ![0, 1, 0, 1], ![0, 0, 0, 0]]
  final := ![1, 0, 0, 0]
@[simp] theorem linRepA060973_init : linRepA060973.init = ![0, 0, 1, 0] := by rfl
@[simp] theorem linRepA060973_transition_zero : linRepA060973.transition 0 =
    Matrix.of ![![2, 1, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![1, 0, 0, 0]] := by rfl
@[simp] theorem linRepA060973_transition_one : linRepA060973.transition 1 =
    Matrix.of ![![1, 0, 0, 0], ![1, 2, 0, 0], ![0, 1, 0, 1], ![0, 0, 0, 0]] := by rfl
@[simp] theorem linRepA060973_final : linRepA060973.final = ![1, 0, 0, 0] := by rfl
/-- Rank of `linRepA060973` is `4`. -/
@[simp] theorem rank_linRepA060973 : linRepA060973.rank = 4 := Fintype.card_fin 4

private lemma stepVec_linRepA060973_zero (a b c d : ℤ) :
    linRepA060973.stepVec ![a, b, c, d] 0 = ![2 * a + d, a + b, c, 0] := by
  ext j; fin_cases j <;>
    simp [LinearRepresentation.stepVec_apply, dotProduct, Fin.sum_univ_four, mul_comm]
private lemma stepVec_linRepA060973_one (a b c d : ℤ) :
    linRepA060973.stepVec ![a, b, c, d] 1 = ![a + b, 2 * b + c, 0, c] := by
  ext j; fin_cases j <;>
    simp [LinearRepresentation.stepVec_apply, dotProduct, Fin.sum_univ_four, mul_comm]

/-- Leading-zero invariance of `linRepA060973.init` under transition `0`. -/
theorem stepVec_linRepA060973_init_zero :
    linRepA060973.stepVec linRepA060973.init 0 = linRepA060973.init := by
  simpa using stepVec_linRepA060973_zero 0 0 1 0

/-- Closed-form reachable state vector of `linRepA060973` on `msbDigits n` for `2 ≤ n`. -/
theorem evalVec_linRepA060973_msbDigits {n : ℕ} (hn : 2 ≤ n) :
    linRepA060973.evalVec (msbDigits n) =
      ![(oeisA060973 n : ℤ), (oeisA060973 (n + 1) : ℤ), 0, 0] := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn4 : n < 4
    · have h3 : oeisA060973 3 = 1 := by simpa using oeisA060973_two_mul_add_one 1
      have h4 : oeisA060973 4 = 2 := by simpa using oeisA060973_two_mul 2
      interval_cases n
      · rw [msbDigits_two]; change linRepA060973.stepVec (linRepA060973.stepVec _ 1) 0 = _
        rw [linRepA060973_init, stepVec_linRepA060973_one, stepVec_linRepA060973_zero,
          oeisA060973_two, h3]; ext j; fin_cases j <;> simp
      · rw [msbDigits_three]; change linRepA060973.stepVec (linRepA060973.stepVec _ 1) 1 = _
        rw [linRepA060973_init, stepVec_linRepA060973_one, stepVec_linRepA060973_one, h3, h4]
        ext j; fin_cases j <;> simp
    · rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · have hm : 2 ≤ m := by omega
        rw [msbDigits_two_mul (by omega), LinearRepresentation.evalVec_append_singleton,
          ih m (by omega) hm, stepVec_linRepA060973_zero, oeisA060973_two_mul_int m,
          oeisA060973_two_mul_add_one_int m]
        simp only [show m ≠ 1 by omega, ↓reduceIte]; ext j; (fin_cases j <;> simp); ring
      · have hm : 2 ≤ m := by omega
        rw [msbDigits_two_mul_add_one, LinearRepresentation.evalVec_append_singleton,
          ih m (by omega) hm, stepVec_linRepA060973_one, oeisA060973_two_mul_add_one_int m,
          show 2 * m + 1 + 1 = 2 * (m + 1) by omega, oeisA060973_two_mul_int (m + 1)]
        simp only [show m + 1 ≠ 1 by omega, ↓reduceIte]; ext j; (fin_cases j <;> simp); ring

/-- Evaluating `linRepA060973` on `msbDigits n` yields `(oeisA060973 n : ℤ)` for all `n : ℕ`. -/
theorem eval_linRepA060973_msbDigits (n : ℕ) :
    linRepA060973.eval (msbDigits n) = (oeisA060973 n : ℤ) := by
  by_cases hn : n < 2
  · interval_cases n <;> simp [LinearRepresentation.eval_nil, LinearRepresentation.eval_singleton,
      dotProduct, Fin.sum_univ_four]
  · rw [LinearRepresentation.eval_def, evalVec_linRepA060973_msbDigits (by omega),
      linRepA060973_final]; simp [dotProduct, Fin.sum_univ_four]

/-- Evaluating `linRepA060973` on any binary word `w` yields `(oeisA060973 (decodeFin2MSB w) : ℤ)`.
-/
@[simp] theorem eval_linRepA060973 (w : List (Fin 2)) :
    linRepA060973.eval w = (oeisA060973 (decodeFin2MSB w) : ℤ) := by
  rw [eval_eq_eval_msbDigits_of_stepVec_zero linRepA060973 stepVec_linRepA060973_init_zero w,
    eval_linRepA060973_msbDigits]

/-! ### 6. Difference Representations and Rank-`1` / Rank-`0` Minimizations -/

/-- Direct-sum difference representation `linRepF.sub (linRepA006165.smul 2)` of rank `8` for
`fCount (n + 1) - 2 * oeisA006165 n`. -/
def linRepDiffF : LinearRepresentation (Fin 2) (Fin 4 ⊕ Fin 4) ℤ :=
  linRepF.sub (linRepA006165.smul 2)
/-- Definitional unfolding of `linRepDiffF`. -/
theorem linRepDiffF_def : linRepDiffF = linRepF.sub (linRepA006165.smul 2) := by rfl
/-- Rank of `linRepDiffF` is `8`. -/
@[simp] theorem rank_linRepDiffF : linRepDiffF.rank = 8 := by
  rw [linRepDiffF_def, LinearRepresentation.rank_sub, LinearRepresentation.rank_smul, rank_linRepF,
    rank_linRepA006165]

/-- Minimized rank-`1` linear representation over `Fin 2` computing `-2 * [n = 0]`. -/
def linRepDiffFMin : LinearRepresentation (Fin 2) (Fin 1) ℤ where
  init := ![1]
  transition d := if d = 0 then Matrix.of ![![1]] else Matrix.of ![![0]]
  final := ![-2]
@[simp] theorem linRepDiffFMin_init : linRepDiffFMin.init = ![1] := by rfl
@[simp] theorem linRepDiffFMin_transition_zero :
    linRepDiffFMin.transition 0 = Matrix.of ![![1]] := by rfl
@[simp] theorem linRepDiffFMin_transition_one :
    linRepDiffFMin.transition 1 = Matrix.of ![![0]] := by rfl
@[simp] theorem linRepDiffFMin_final : linRepDiffFMin.final = ![-2] := by rfl
/-- Rank of `linRepDiffFMin` is `1`. -/
@[simp] theorem rank_linRepDiffFMin : linRepDiffFMin.rank = 1 := Fintype.card_fin 1

private lemma stepVec_linRepDiffFMin (c : ℤ) (d : Fin 2) :
    linRepDiffFMin.stepVec ![c] d = if d = 0 then ![c] else ![0] := by
  fin_cases d <;> · ext j; fin_cases j; simp [LinearRepresentation.stepVec_apply, dotProduct]

private lemma evalVec_linRepDiffFMin_msbDigits (n : ℕ) :
    linRepDiffFMin.evalVec (msbDigits n) = if n = 0 then ![1] else ![0] := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · have hm : m ≠ 0 := by omega
        rw [msbDigits_two_mul hm, LinearRepresentation.evalVec_append_singleton, ih m (by omega)]
        simp [hm, stepVec_linRepDiffFMin]
      · rw [msbDigits_two_mul_add_one, LinearRepresentation.evalVec_append_singleton,
          ih m (by omega)]
        rcases eq_or_ne m 0 with rfl | hm <;> simp [stepVec_linRepDiffFMin, *]

/-- Evaluating `linRepDiffFMin` on any word `w` computes `if decodeFin2MSB w = 0 then -2 else 0`. -/
@[simp] theorem eval_linRepDiffFMin (w : List (Fin 2)) :
    linRepDiffFMin.eval w = if decodeFin2MSB w = 0 then -2 else 0 := by
  have h0 : linRepDiffFMin.stepVec linRepDiffFMin.init 0 = linRepDiffFMin.init := by
    simpa using stepVec_linRepDiffFMin 1 0
  rw [eval_eq_eval_msbDigits_of_stepVec_zero linRepDiffFMin h0 w, LinearRepresentation.eval_def,
    evalVec_linRepDiffFMin_msbDigits, linRepDiffFMin_final]; split_ifs <;> simp [dotProduct]

private lemma evalVec_linRepDiffF_subspace (w : List (Fin 2)) :
    ∃ x₀ x₁ x₂ x₃ : ℤ,
      linRepDiffF.evalVec w = Sum.elim ![x₀, x₁, x₂, x₃]
        ![-2 * x₀ - x₁ - x₂, -2 * x₀ - x₁ - x₂ - x₃, -2 * x₀, -2 * x₂] ∧
      linRepDiffFMin.evalVec w = ![x₀] := by
  induction w using List.reverseRecOn with
  | nil =>
    refine ⟨1, 0, 0, 0, ?_, rfl⟩
    rw [LinearRepresentation.evalVec_nil, linRepDiffF_def, LinearRepresentation.sub_init,
      LinearRepresentation.smul_init, linRepF_init, linRepA006165_init]
    ext i; rcases i with i | i <;> fin_cases i <;> simp
  | append_singleton w d ih =>
    obtain ⟨x₀, x₁, x₂, x₃, hs, hu⟩ := ih
    rw [LinearRepresentation.evalVec_append_singleton,
      LinearRepresentation.evalVec_append_singleton, hs, hu, linRepDiffF_def,
      LinearRepresentation.sub_def, LinearRepresentation.stepVec_add,
      LinearRepresentation.stepVec_neg, LinearRepresentation.stepVec_smul]
    fin_cases d
    · refine ⟨x₀, 2 * x₁, 0, 2 * x₂ + x₃, ?_, by simp [stepVec_linRepDiffFMin]⟩
      simp only [Fin.zero_eta, stepVec_linRepF_zero, stepVec_linRepA006165_zero]
      ext i; rcases i with i | i <;> (fin_cases i <;> simp) <;> ring
    · refine ⟨0, x₀ + 2 * x₁ + 2 * x₂ + x₃, x₀, x₃, ?_, by simp [stepVec_linRepDiffFMin]⟩
      simp only [Fin.mk_one, stepVec_linRepF_one, stepVec_linRepA006165_one]
      ext i; rcases i with i | i <;> (fin_cases i <;> simp) <;> ring

/-- Exact word-evaluation agreement between `linRepDiffF` and its rank-`1` minimization
`linRepDiffFMin`. -/
theorem eval_linRepDiffF_eq_eval_linRepDiffFMin (w : List (Fin 2)) :
    linRepDiffF.eval w = linRepDiffFMin.eval w := by
  obtain ⟨x₀, x₁, x₂, x₃, hs, hu⟩ := evalVec_linRepDiffF_subspace w
  rw [LinearRepresentation.eval_def, LinearRepresentation.eval_def, hs, hu, linRepDiffF_def,
    LinearRepresentation.sub_final, LinearRepresentation.smul_final, linRepF_final,
    linRepA006165_final, linRepDiffFMin_final]
  simp [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_four]; ring

/-- Evaluating `linRepDiffF` on `w` computes `if decodeFin2MSB w = 0 then -2 else 0`. -/
@[simp] theorem eval_linRepDiffF (w : List (Fin 2)) :
    linRepDiffF.eval w = if decodeFin2MSB w = 0 then -2 else 0 := by
  rw [eval_linRepDiffF_eq_eval_linRepDiffFMin, eval_linRepDiffFMin]

/-- Rank-`1` minimality of `linRepDiffFMin`: every finite-rank integer linear representation over
`Fin 2` agreeing with `linRepDiffF` on all words has rank at least `1`. -/
theorem one_le_rank_of_eval_eq_linRepDiffF {ι : Type*} [Fintype ι]
    (ρ : LinearRepresentation (Fin 2) ι ℤ) (h : ∀ w, ρ.eval w = linRepDiffF.eval w) :
    1 ≤ ρ.rank := by
  by_contra hlt
  have : IsEmpty ι := Fintype.card_eq_zero_iff.mp (by rw [← LinearRepresentation.rank_def ρ]; omega)
  have hnil := h []; rw [eval_linRepDiffF] at hnil
  simp [LinearRepresentation.eval_nil, dotProduct] at hnil

/-- Linear-representation proof that `fCount (n + 1) = 2 * oeisA006165 n` for all `1 ≤ n`. -/
theorem fCount_succ_eq_two_mul_oeisA006165_of_linRep {n : ℕ} (hn : 1 ≤ n) :
    fCount (n + 1) = 2 * oeisA006165 n := by
  have h := eval_linRepDiffF_eq_eval_linRepDiffFMin (msbDigits n)
  rw [linRepDiffF_def, LinearRepresentation.eval_sub, LinearRepresentation.eval_smul,
    eval_linRepF_msbDigits, eval_linRepA006165_msbDigits, eval_linRepDiffFMin,
    decodeFin2MSB_msbDigits] at h
  simp only [Nat.ne_of_gt hn, ↓reduceIte] at h; omega

/-- Direct-sum difference representation `linRepG.sub linRepA060973` of rank `10` for
`gCount (n + 1) - oeisA060973 n`. -/
def linRepDiffG : LinearRepresentation (Fin 2) (Fin 6 ⊕ Fin 4) ℤ := linRepG.sub linRepA060973
/-- Definitional unfolding of `linRepDiffG`. -/
theorem linRepDiffG_def : linRepDiffG = linRepG.sub linRepA060973 := by rfl
/-- Rank of `linRepDiffG` is `10`. -/
@[simp] theorem rank_linRepDiffG : linRepDiffG.rank = 10 := by
  rw [linRepDiffG_def, LinearRepresentation.rank_sub, rank_linRepG, rank_linRepA060973]

/-- Minimized rank-`0` linear representation over `Fin 2` computing the constant `0` sequence. -/
def linRepDiffGMin : LinearRepresentation (Fin 2) (Fin 0) ℤ where
  init := Fin.elim0
  transition _ := Matrix.of Fin.elim0
  final := Fin.elim0
@[simp] theorem linRepDiffGMin_init : linRepDiffGMin.init = Fin.elim0 := by rfl
@[simp] theorem linRepDiffGMin_transition (d : Fin 2) :
    linRepDiffGMin.transition d = Matrix.of Fin.elim0 := by rfl
@[simp] theorem linRepDiffGMin_final : linRepDiffGMin.final = Fin.elim0 := by rfl
/-- Rank of `linRepDiffGMin` is `0`. -/
@[simp] theorem rank_linRepDiffGMin : linRepDiffGMin.rank = 0 := Fintype.card_fin 0
/-- Evaluating `linRepDiffGMin` on any word `w` returns `0`. -/
@[simp] theorem eval_linRepDiffGMin (w : List (Fin 2)) : linRepDiffGMin.eval w = 0 := by
  simp [LinearRepresentation.eval_def, dotProduct]

private lemma evalVec_linRepDiffG_subspace (w : List (Fin 2)) :
    ∃ x₀ x₂ x₃ x₄ x₅ : ℤ, linRepDiffG.evalVec w =
      Sum.elim ![x₀, x₀, x₂, x₃, x₄, x₅] ![-(x₄ + x₅), -(x₃ + x₅), -x₀, -x₂] := by
  induction w using List.reverseRecOn with
  | nil =>
    refine ⟨1, 0, 0, 0, 0, ?_⟩
    rw [LinearRepresentation.evalVec_nil, linRepDiffG_def, LinearRepresentation.sub_init,
      linRepG_init, linRepA060973_init]; ext i; rcases i with i | i <;> fin_cases i <;> simp
  | append_singleton w d ih =>
    obtain ⟨x₀, x₂, x₃, x₄, x₅, hs⟩ := ih
    rw [LinearRepresentation.evalVec_append_singleton, hs, linRepDiffG_def,
      LinearRepresentation.sub_def, LinearRepresentation.stepVec_add,
      LinearRepresentation.stepVec_neg]
    fin_cases d
    · refine ⟨x₀, 0, x₃, x₂ + x₄, x₄ + 2 * x₅, ?_⟩
      simp only [Fin.zero_eta, stepVec_linRepG_zero, stepVec_linRepA060973_zero]
      ext i; rcases i with i | i <;> (fin_cases i <;> simp) <;> ring
    · refine ⟨0, x₀, x₀ + x₃, x₄, x₃ + 2 * x₅, ?_⟩
      simp only [Fin.mk_one, stepVec_linRepG_one, stepVec_linRepA060973_one]
      ext i; rcases i with i | i <;> (fin_cases i <;> simp) <;> ring

/-- Exact word-evaluation agreement between `linRepDiffG` and its rank-`0` minimization
`linRepDiffGMin`. -/
theorem eval_linRepDiffG_eq_eval_linRepDiffGMin (w : List (Fin 2)) :
    linRepDiffG.eval w = linRepDiffGMin.eval w := by
  obtain ⟨x₀, x₂, x₃, x₄, x₅, hs⟩ := evalVec_linRepDiffG_subspace w
  rw [eval_linRepDiffGMin, LinearRepresentation.eval_def, hs, linRepDiffG_def,
    LinearRepresentation.sub_final, linRepG_final, linRepA060973_final]
  simp [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_six, Fin.sum_univ_four]

/-- Evaluating `linRepDiffG` on any binary word `w` returns `0`. -/
@[simp] theorem eval_linRepDiffG (w : List (Fin 2)) : linRepDiffG.eval w = 0 := by
  rw [eval_linRepDiffG_eq_eval_linRepDiffGMin, eval_linRepDiffGMin]

/-- Linear-representation proof that `gCount (n + 1) = oeisA060973 n` for all `n : ℕ`. -/
theorem gCount_succ_eq_oeisA060973_of_linRep (n : ℕ) : gCount (n + 1) = oeisA060973 n := by
  have h := eval_linRepDiffG_eq_eval_linRepDiffGMin (msbDigits n)
  rw [linRepDiffG_def, LinearRepresentation.eval_sub, eval_linRepG_msbDigits,
    eval_linRepA060973_msbDigits, eval_linRepDiffGMin] at h; omega

end Papers.arxiv_2203_02917
