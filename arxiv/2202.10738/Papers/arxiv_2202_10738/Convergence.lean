module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Duverney, Iekata Shiokawa,
   "Irrationality exponents of semi-regular continued fractions", arXiv:2202.10738,
   https://arxiv.org/abs/2202.10738. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_10738.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Convergence and Irrationality of Infinite Semi-Regular Continued Fractions

Formalizes Section 2 of Duverney and Shiokawa (*"Irrationality exponents of semi-regular
continued fractions"*, `arXiv:2202.10738`):

1. Denominator positivity and monotonicity inequalities (`Proposition \ref{Lem1}`), together with
   the sharp boundary repair and `n = 0` counterexamples when `b₁ = 1`.
2. Full proof of Tietze's Theorem (`Proposition \ref{ThDef}`): `q_n → +∞` and absolute
   convergence of `∑ (-1)^k (∏ a_j) / (q_k q_{k+1})`, hence convergence of `(srcfGCF b₀ a b).convs`
   and `(srcfGCF b₀ a b).convs'` to `srcfVal b₀ a b` for every `IsSRCFBase a b`.
3. Tail continued fractions `srcfTail a b n` (`(\ref{xn2})`), bounds `0 < x_n ≤ 1` vs.
   `-1 ≤ x_n < 0` (`Proposition \ref{Lem-x-n,k}`), Möbius remainder formula, and irrationality
   (`Proposition \ref{ThIrrat}`), plus `(\ref{Omega})` (`Remark \ref{RemIrrat}`).

## Main declarations

- `Papers.arxiv_2202_10738.srcfPredDen`, `Papers.arxiv_2202_10738.srcfAdj`:
  shifted previous denominator `q_{n-1}` and Offer's invariant `d_n = q_n + a_{n+1} q_{n-1}`.
- `Papers.arxiv_2202_10738.one_le_srcfDen`, `Papers.arxiv_2202_10738.one_le_srcfAdj`,
  `Papers.arxiv_2202_10738.srcfDen_lt_succ_of_two_le`,
  `Papers.arxiv_2202_10738.srcfDen_lt_succ_of_pos`,
  `Papers.arxiv_2202_10738.srcfDen_add_two_gt_and_lt`: `Proposition \ref{Lem1}` (sharp form).
- `Papers.arxiv_2202_10738.not_lem1_strict_at_zero`: boundary counterexample at `n = 0`.
- `Papers.arxiv_2202_10738.tendsto_srcfDen_atTop`, `Papers.arxiv_2202_10738.srcfVal`,
  `Papers.arxiv_2202_10738.tendsto_srcfGCF_convs`,
  `Papers.arxiv_2202_10738.srcfGCF_convs'_eq_convs`: Tietze's Theorem (`Proposition \ref{ThDef}`).
- `Papers.arxiv_2202_10738.srcfTail`, `Papers.arxiv_2202_10738.srcfTail_pos_le_one`,
  `Papers.arxiv_2202_10738.srcfTail_neg_ge_neg_one`: `Proposition \ref{Lem-x-n,k}`.
- `Papers.arxiv_2202_10738.srcfVal_eq_mobius_tail`,
  `Papers.arxiv_2202_10738.abs_srcfVal_sub_convergent`,
  `Papers.arxiv_2202_10738.irrational_srcfVal`: `Proposition \ref{ThIrrat}` and `(\ref{Ksi2})`.
- `Papers.arxiv_2202_10738.omegaCF_eq_one`: `Remark \ref{RemIrrat}` (`(\ref{Omega})`).

## Source correspondence

- `main.tex`, Section 2: `\ref{Lem1}`,
  `\ref{ThDef}`, `\ref{Lem-x-n,k}`, `\ref{ThIrrat}`, and `\ref{RemIrrat}`.

## Formalization Notes

- `Proposition \ref{Lem1}` (`main.tex:292-301`) asserts `q_{n+1} > q_n` when `a_{n+1} = 1` and
  `q_n > q_{n+1}` when `b_{n+1} = 1, a_{n+1} = -1` for all `n ≥ 0`, whereas at `n = 0` (`q_0 = 1,
  q_1 = b_1`) equality `q_1 = q_0` holds whenever `b_1 = 1` (witnessed by
  `not_lem1_strict_at_zero`). The inequalities hold for all `n ≥ 1` (and for `n = 0` when
  `b_1 ≥ 2`), with `q_1 ≥ q_0` at `n = 0`.
-/

public section

namespace Papers.arxiv_2202_10738

open Filter
open scoped Topology

/-! ### Proposition `Lem1`: Denominator bounds and Offer's invariant `d_n` -/

/-- Shifted previous continuant denominator: `srcfPredDen a b 0 = 0` (`q_{-1}`) and
`srcfPredDen a b (n + 1) = srcfDen a b n` (`q_n`). -/
def srcfPredDen (a : ℕ → ℤ) (b : ℕ → ℕ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => srcfDen a b n

@[simp, grind =]
theorem srcfPredDen_zero (a : ℕ → ℤ) (b : ℕ → ℕ) : srcfPredDen a b 0 = 0 := by
  rfl

@[simp, grind =]
theorem srcfPredDen_succ (a : ℕ → ℤ) (b : ℕ → ℕ) (n : ℕ) :
    srcfPredDen a b (n + 1) = srcfDen a b n := by
  rfl

/-- Unified recurrence `q_{n+1} = b_n q_n + a_n q_{n-1}` valid for all `n ≥ 0`. -/
theorem srcfDen_succ_eq (a : ℕ → ℤ) (b : ℕ → ℕ) (n : ℕ) :
    srcfDen a b (n + 1) =
      (b n : ℤ) * srcfDen a b n + a n * srcfPredDen a b n := by
  cases n with
  | zero => simp
  | succ k => rw [srcfDen_add_two, srcfPredDen_succ]

/-- Offer's auxiliary sequence `d_n := q_n + a_{n+1} q_{n-1}` (`(\ref{Lemm2})`), where `0`-indexed
`a n` encodes `a_{n+1}` and `srcfPredDen a b n` encodes `q_{n-1}`. -/
def srcfAdj (a : ℕ → ℤ) (b : ℕ → ℕ) (n : ℕ) : ℤ :=
  srcfDen a b n + a n * srcfPredDen a b n

/-- Definitional formula for `srcfAdj`. -/
theorem srcfAdj_def (a : ℕ → ℤ) (b : ℕ → ℕ) (n : ℕ) :
    srcfAdj a b n = srcfDen a b n + a n * srcfPredDen a b n := by
  rfl

@[simp, grind =]
theorem srcfAdj_zero (a : ℕ → ℤ) (b : ℕ → ℕ) : srcfAdj a b 0 = 1 := by
  simp [srcfAdj_def]

@[simp, grind =]
theorem srcfAdj_succ (a : ℕ → ℤ) (b : ℕ → ℕ) (n : ℕ) :
    srcfAdj a b (n + 1) = srcfDen a b (n + 1) + a (n + 1) * srcfDen a b n := by
  simp [srcfAdj_def]

/-- Step identity for `srcfAdj`:
`d_{n+1} = (b_n + a_{n+1} - 1) * q_n + d_n`. -/
theorem srcfAdj_succ_eq (a : ℕ → ℤ) (b : ℕ → ℕ) (n : ℕ) :
    srcfAdj a b (n + 1) =
      ((b n : ℤ) + a (n + 1) - 1) * srcfDen a b n + srcfAdj a b n := by
  rw [srcfAdj_def, srcfAdj_def, srcfDen_succ_eq, srcfPredDen_succ]
  ring

/-- Step identity relating `q_{n+1}` and `d_n`:
`q_{n+1} = (b_n - 1) * q_n + d_n`. -/
theorem srcfDen_succ_eq_sub_add_srcfAdj (a : ℕ → ℤ) (b : ℕ → ℕ) (n : ℕ) :
    srcfDen a b (n + 1) = ((b n : ℤ) - 1) * srcfDen a b n + srcfAdj a b n := by
  rw [srcfDen_succ_eq, srcfAdj_def]
  ring

section BaseBounds

variable {a : ℕ → ℤ} {b : ℕ → ℕ} (h : IsSRCFBase a b)
include h

private lemma one_le_srcfDen_and_adj (n : ℕ) :
    1 ≤ srcfDen a b n ∧ 1 ≤ srcfAdj a b n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hk := (isSRCFBase_def a b).mp h k
    have hb1 : (0 : ℤ) ≤ (b k : ℤ) - 1 := by omega
    have hba : (0 : ℤ) ≤ (b k : ℤ) + a (k + 1) - 1 := by omega
    have hq_succ : 1 ≤ srcfDen a b (k + 1) := by
      rw [srcfDen_succ_eq_sub_add_srcfAdj]
      nlinarith [ih.1, ih.2]
    refine ⟨hq_succ, ?_⟩
    rw [srcfAdj_succ_eq]
    nlinarith [ih.1, ih.2]

/-- First inequality of `Proposition \ref{Lem1}`: `q_n ≥ 1` for all `n ≥ 0`. -/
theorem one_le_srcfDen (n : ℕ) : 1 ≤ srcfDen a b n :=
  (one_le_srcfDen_and_adj h n).1

/-- Strict positivity `0 < q_n` for all `n ≥ 0`. -/
theorem srcfDen_pos (n : ℕ) : 0 < srcfDen a b n :=
  lt_of_lt_of_le zero_lt_one (one_le_srcfDen h n)

/-- Nonvanishing `q_n ≠ 0` for all `n ≥ 0`. -/
theorem srcfDen_ne_zero (n : ℕ) : srcfDen a b n ≠ 0 :=
  (srcfDen_pos h n).ne'

/-- Second inequality of `Proposition \ref{Lem1}`: `q_n + a_{n+1} q_{n-1} ≥ 1` for all `n ≥ 0`.
-/
theorem one_le_srcfAdj (n : ℕ) : 1 ≤ srcfAdj a b n :=
  (one_le_srcfDen_and_adj h n).2

/-- Monotonicity of `srcfAdj`: `d_n ≤ d_{n+1}` for all `n ≥ 0`. -/
theorem srcfAdj_le_succ (n : ℕ) : srcfAdj a b n ≤ srcfAdj a b (n + 1) := by
  have hk := (isSRCFBase_def a b).mp h n
  have hba : (0 : ℤ) ≤ (b n : ℤ) + a (n + 1) - 1 := by omega
  have hq := one_le_srcfDen h n
  rw [srcfAdj_succ_eq]
  nlinarith

/-- Monotonicity of `srcfAdj` over `m ≤ n`. -/
theorem monotone_srcfAdj : Monotone (srcfAdj a b) :=
  monotone_nat_of_le_succ (srcfAdj_le_succ h)

/-- Universal lower bound `d_n ≤ q_{n+1}` for all `n ≥ 0`. -/
theorem srcfAdj_le_srcfDen_succ (n : ℕ) : srcfAdj a b n ≤ srcfDen a b (n + 1) := by
  have hk := (isSRCFBase_def a b).mp h n
  have hb : (0 : ℤ) ≤ (b n : ℤ) - 1 := by omega
  have hq := one_le_srcfDen h n
  rw [srcfDen_succ_eq_sub_add_srcfAdj]
  nlinarith

/-- Lower bound `q_n ≤ q_{n+1}` whenever `b_{n+1} ≥ 2` or `a_{n+1} = 1` (all `n ≥ 0`). -/
theorem srcfDen_le_succ (n : ℕ) (hcond : 2 ≤ b n ∨ a n = 1) :
    srcfDen a b n ≤ srcfDen a b (n + 1) := by
  rcases hcond with hb2 | ha1
  · have hq := one_le_srcfDen h n
    have ha := one_le_srcfAdj h n
    rw [srcfDen_succ_eq_sub_add_srcfAdj]
    nlinarith [show (1 : ℤ) ≤ (b n : ℤ) - 1 by omega]
  · cases n with
    | zero =>
      simp only [Nat.zero_add, srcfDen_zero, srcfDen_one]
      exact_mod_cast h.one_le 0
    | succ k =>
      rw [srcfDen_add_two, ha1, one_mul]
      have hq := one_le_srcfDen h (k + 1)
      have hqk := one_le_srcfDen h k
      have hb1 : (1 : ℤ) ≤ (b (k + 1) : ℤ) := by exact_mod_cast h.one_le (k + 1)
      nlinarith

/-- Strict growth `q_n < q_{n+1}` whenever `b_{n+1} ≥ 2` (for all `n ≥ 0`). -/
theorem srcfDen_lt_succ_of_two_le (n : ℕ) (hb2 : 2 ≤ b n) :
    srcfDen a b n < srcfDen a b (n + 1) := by
  have hq := one_le_srcfDen h n
  have ha := one_le_srcfAdj h n
  rw [srcfDen_succ_eq_sub_add_srcfAdj]
  nlinarith [show (1 : ℤ) ≤ (b n : ℤ) - 1 by omega]

/-- Third inequality of `Proposition \ref{Lem1}` for `n ≥ 1`: if `b_{n+1} ≥ 2` or `a_{n+1} = 1`,
then `q_n < q_{n+1}`. -/
theorem srcfDen_lt_succ_of_pos {n : ℕ} (hn : 1 ≤ n) (hcond : 2 ≤ b n ∨ a n = 1) :
    srcfDen a b n < srcfDen a b (n + 1) := by
  rcases hcond with hb2 | ha1
  · exact srcfDen_lt_succ_of_two_le h n hb2
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [srcfDen_add_two, ha1, one_mul]
    have hq1 := one_le_srcfDen h (k + 1)
    have hq0 := one_le_srcfDen h k
    have hb1 : (1 : ℤ) ≤ (b (k + 1) : ℤ) := by exact_mod_cast h.one_le (k + 1)
    nlinarith

/-- Fourth inequality of `Proposition \ref{Lem1}` for `n ≥ 1`: if `b_{n+1} = 1` and
`a_{n+1} = -1`, then `q_{n+1} < q_n < q_{n+2}`. -/
theorem srcfDen_add_two_gt_and_lt {n : ℕ} (hn : 1 ≤ n) (hb1 : b n = 1) (ha1 : a n = -1) :
    srcfDen a b (n + 1) < srcfDen a b n ∧ srcfDen a b n < srcfDen a b (n + 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hba := h.one_le_add (k + 1)
  have ha2 : a (k + 2) = 1 := by
    rcases h.pm (k + 2) with hneg | hpos
    · exfalso; rw [hb1, hneg] at hba; omega
    · exact hpos
  have hqk := one_le_srcfDen h k
  have hq1 : srcfDen a b (k + 2) = srcfDen a b (k + 1) - srcfDen a b k := by
    rw [srcfDen_add_two, hb1, ha1]
    ring
  have hq_succ := one_le_srcfDen h (k + 2)
  have hq2 : srcfDen a b (k + 3) =
      (b (k + 2) : ℤ) * srcfDen a b (k + 2) + srcfDen a b (k + 1) := by
    rw [srcfDen_add_two, ha2, one_mul]
  have hb2 : (1 : ℤ) ≤ (b (k + 2) : ℤ) := by exact_mod_cast h.one_le (k + 2)
  refine ⟨by rw [hq1]; linarith, by rw [hq2]; nlinarith⟩

/-- At `n = 0`, if `b_1 = 1` and `a_1 = -1`, we have `q_1 = q_0 = 1` and `q_0 < q_2`. -/
theorem srcfDen_two_gt_zero_of_one_neg (hb1 : b 0 = 1) :
    srcfDen a b 1 = srcfDen a b 0 ∧ srcfDen a b 0 < srcfDen a b 2 := by
  have hba := h.one_le_add 0
  have ha1 : a 1 = 1 := by
    rcases h.pm 1 with hneg | hpos
    · exfalso; rw [hb1, hneg] at hba; omega
    · exact hpos
  have hb2 : (1 : ℤ) ≤ (b 1 : ℤ) := by exact_mod_cast h.one_le 1
  refine ⟨by simp [hb1], ?_⟩
  rw [srcfDen_zero, srcfDen_add_two, srcfDen_zero, srcfDen_one, hb1, Nat.zero_add, ha1]
  simp only [Nat.cast_one, mul_one]
  linarith

end BaseBounds

/-- Counterexample showing `Proposition \ref{Lem1}` cannot assert strict inequality at `n = 0`
when `b_1 = 1`: for the golden-ratio SRCF (`a_n = 1`, `b_n = 1`), `IsSRCF` holds yet
`q_1 = q_0 = 1` (not `q_1 > q_0`). Similarly, when `b_1 = 1, a_1 = -1` and `b_k = 1, a_k = 1`
for `k ≥ 2`, `IsSRCF` holds yet `q_0 = q_1 = 1` (not `q_0 > q_1`). -/
theorem not_lem1_strict_at_zero :
    (let a : ℕ → ℤ := fun _ ↦ 1
     let b : ℕ → ℕ := fun _ ↦ 1
     IsSRCF a b ∧ a 0 = 1 ∧ ¬ (srcfDen a b 0 < srcfDen a b 1)) ∧
    (let a : ℕ → ℤ := fun | 0 => -1 | _ + 1 => 1
     let b : ℕ → ℕ := fun _ ↦ 1
     IsSRCF a b ∧ b 0 = 1 ∧ a 0 = -1 ∧ ¬ (srcfDen a b 1 < srcfDen a b 0)) := by
  refine ⟨⟨?_, rfl, by simp⟩, ⟨?_, rfl, rfl, by simp⟩⟩
  · exact IsRCF.isSRCF ((isRCF_def _ _).mpr ⟨fun _ ↦ rfl, fun _ ↦ le_rfl⟩)
  · refine (isSRCF_def _ _).mpr ⟨(isSRCFBase_def _ _).mpr fun k ↦ ?_, fun N ↦ ⟨N, le_rfl, by simp⟩⟩
    cases k <;> simp

/-! ### Tietze's Theorem (`Proposition \ref{ThDef}`): `q_n → ∞` and convergence -/

private def jumpCount (a : ℕ → ℤ) (b : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => jumpCount a b n + if (2 : ℤ) ≤ (b n : ℤ) + a (n + 1) then 1 else 0

private lemma jumpCount_succ_eq (a : ℕ → ℤ) (b : ℕ → ℕ) (n : ℕ) :
    jumpCount a b (n + 1) =
      jumpCount a b n + if (2 : ℤ) ≤ (b n : ℤ) + a (n + 1) then 1 else 0 := by
  rfl

private lemma jumpCount_le_self (a : ℕ → ℤ) (b : ℕ → ℕ) (n : ℕ) : jumpCount a b n ≤ n := by
  induction n with
  | zero => simp [jumpCount]
  | succ n ih =>
    rw [jumpCount_succ_eq]
    split_ifs <;> omega

private lemma jumpCount_mono {a : ℕ → ℤ} {b : ℕ → ℕ} : Monotone (jumpCount a b) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rw [jumpCount_succ_eq]
  split_ifs <;> omega

private lemma jumpCount_lt_of_jump {a : ℕ → ℤ} {b : ℕ → ℕ} {x y : ℕ}
    (hx : (2 : ℤ) ≤ (b x : ℤ) + a (x + 1)) (hxy : x < y) :
    jumpCount a b x < jumpCount a b y := by
  have h1 : jumpCount a b (x + 1) = jumpCount a b x + 1 := by
    rw [jumpCount_succ_eq]
    simp [hx]
  have h2 := jumpCount_mono (a := a) (b := b) (show x + 1 ≤ y by omega)
  omega

private lemma exists_jump_with_jumpCount {a : ℕ → ℤ} {b : ℕ → ℕ} :
    ∀ {n c : ℕ}, c < jumpCount a b n →
      ∃ j < n, (2 : ℤ) ≤ (b j : ℤ) + a (j + 1) ∧ jumpCount a b j = c
  | 0, _, hc => by simp [jumpCount] at hc
  | n + 1, c, hc => by
    rw [jumpCount_succ_eq] at hc
    split_ifs at hc with hj
    · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hc) with hlt | rfl
      · obtain ⟨j, hjn, hj', hcj⟩ := exists_jump_with_jumpCount hlt
        exact ⟨j, by omega, hj', hcj⟩
      · exact ⟨n, Nat.lt_succ_self n, hj, rfl⟩
    · obtain ⟨j, hjn, hj', hcj⟩ := exists_jump_with_jumpCount (by omega : c < jumpCount a b n)
      exact ⟨j, by omega, hj', hcj⟩

section Tietze

variable {a : ℕ → ℤ} {b : ℕ → ℕ} (h : IsSRCFBase a b)
include h

omit h in
private lemma srcfDen_eq_add_adj_of_flat {n : ℕ} (hb : b n = 2) :
    srcfDen a b (n + 1) = srcfDen a b n + srcfAdj a b n := by
  rw [srcfDen_succ_eq_sub_add_srcfAdj, hb]
  ring

private lemma srcfAdj_eq_of_no_jump {u v : ℕ} (huv : u ≤ v)
    (hno : ∀ k, u ≤ k → k < v → (b k : ℤ) + a (k + 1) < 2) :
    srcfAdj a b v = srcfAdj a b u := by
  induction v with
  | zero =>
    obtain rfl : u = 0 := by omega
    rfl
  | succ m ih =>
    rcases eq_or_lt_of_le huv with rfl | hlt
    · rfl
    · have hba1 : (b m : ℤ) + a (m + 1) = 1 := by
        have := h.one_le_add m
        have := hno m (by omega) (Nat.lt_succ_self m)
        omega
      rw [srcfAdj_succ_eq, hba1, sub_self, zero_mul, zero_add]
      exact ih (by omega) fun k hk1 hk2 ↦ hno k hk1 (Nat.lt_succ_of_lt hk2)

private lemma srcfDen_eq_of_no_jump {u v : ℕ} (huv : u ≤ v)
    (hno : ∀ k, u ≤ k → k < v → (b k : ℤ) + a (k + 1) < 2) :
    srcfDen a b v = srcfDen a b u + ((v - u : ℕ) : ℤ) * srcfAdj a b u := by
  induction v with
  | zero =>
    obtain rfl : u = 0 := by omega
    simp
  | succ m ih =>
    rcases eq_or_lt_of_le huv with rfl | hlt
    · simp
    · have hba1 : (b m : ℤ) + a (m + 1) = 1 := by
        have := h.one_le_add m
        have := hno m (by omega) (Nat.lt_succ_self m)
        omega
      have ha_m1 : a (m + 1) = -1 ∨ a (m + 1) = 1 := h.pm (m + 1)
      have hbm : b m = 2 := by
        rcases ha_m1 with hm | hm
        · omega
        · have := h.one_le m; omega
      have hdm : srcfAdj a b m = srcfAdj a b u :=
        srcfAdj_eq_of_no_jump h (by omega) fun k hk1 hk2 ↦ hno k hk1 (Nat.lt_succ_of_lt hk2)
      have hih := ih (by omega) fun k hk1 hk2 ↦ hno k hk1 (Nat.lt_succ_of_lt hk2)
      rw [srcfDen_eq_add_adj_of_flat hbm, hdm, hih]
      have hsub : m + 1 - u = (m - u) + 1 := by omega
      rw [hsub, Nat.cast_add, Nat.cast_one]
      ring

private lemma sum_Ico_rec_le_of_no_jump {u v : ℕ} (huv : u ≤ v)
    (hno : ∀ k, u ≤ k → k < v → (b k : ℤ) + a (k + 1) < 2) :
    ∑ k ∈ Finset.Ico u v,
        (1 : ℝ) / ((srcfDen a b k : ℝ) * (srcfDen a b (k + 1) : ℝ)) =
      1 / ((srcfAdj a b u : ℝ) * (srcfDen a b u : ℝ)) -
        1 / ((srcfAdj a b v : ℝ) * (srcfDen a b v : ℝ)) := by
  induction v with
  | zero =>
    obtain rfl : u = 0 := by omega
    simp
  | succ m ih =>
    rcases eq_or_lt_of_le huv with rfl | hlt
    · simp
    · have hle : u ≤ m := by omega
      have hno' : ∀ k, u ≤ k → k < m → (b k : ℤ) + a (k + 1) < 2 :=
        fun k hk1 hk2 ↦ hno k hk1 (Nat.lt_succ_of_lt hk2)
      rw [Finset.sum_Ico_succ_top hle, ih hle hno']
      have hba1 : (b m : ℤ) + a (m + 1) = 1 := by
        have := h.one_le_add m
        have := hno m hle (Nat.lt_succ_self m)
        omega
      have hbm : b m = 2 := by
        rcases h.pm (m + 1) with hm | hm
        · omega
        · have := h.one_le m; omega
      have hd_m : srcfAdj a b m = srcfAdj a b u := srcfAdj_eq_of_no_jump h hle hno'
      have hd_m1 : srcfAdj a b (m + 1) = srcfAdj a b u :=
        srcfAdj_eq_of_no_jump h (Nat.le_succ_of_le hle) hno
      have hq_m1 : (srcfDen a b (m + 1) : ℝ) = (srcfDen a b m : ℝ) + (srcfAdj a b m : ℝ) := by
        exact_mod_cast srcfDen_eq_add_adj_of_flat hbm
      have hd_pos : (srcfAdj a b u : ℝ) ≠ 0 :=
        (Int.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (one_le_srcfAdj h u))).ne'
      have hqm_pos : (srcfDen a b m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (srcfDen_ne_zero h m)
      have hqm1_pos : (srcfDen a b (m + 1) : ℝ) ≠ 0 :=
        Int.cast_ne_zero.mpr (srcfDen_ne_zero h (m + 1))
      rw [hd_m, hd_m1]
      rw [hd_m] at hq_m1
      have hsum_ne : (srcfDen a b m : ℝ) + (srcfAdj a b u : ℝ) ≠ 0 := hq_m1 ▸ hqm1_pos
      rw [hq_m1]
      field_simp [hd_pos, hqm_pos, hsum_ne]
      ring

private lemma jump_one_step_growth {n j : ℕ} (hnj : n ≤ j)
    (hj : (2 : ℤ) ≤ (b j : ℤ) + a (j + 1)) :
    srcfAdj a b n + srcfDen a b n ≤ srcfAdj a b (j + 1) ∧
      srcfAdj a b n ≤ srcfDen a b (j + 1) := by
  classical
  let J := (Finset.Icc n j).filter fun k ↦ (2 : ℤ) ≤ (b k : ℤ) + a (k + 1)
  have hj_mem : j ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hnj, le_rfl⟩, hj⟩
  let k := J.min' ⟨j, hj_mem⟩
  have hk_mem := Finset.mem_filter.mp (J.min'_mem ⟨j, hj_mem⟩)
  have hnk : n ≤ k := (Finset.mem_Icc.mp hk_mem.1).1
  have hkj : k ≤ j := (Finset.mem_Icc.mp hk_mem.1).2
  have hk_jump : (2 : ℤ) ≤ (b k : ℤ) + a (k + 1) := hk_mem.2
  have hno : ∀ r, n ≤ r → r < k → (b r : ℤ) + a (r + 1) < 2 := by
    intro r hnr hrk
    by_contra! hjump
    have hr_mem : r ∈ J :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hnr, by omega⟩, hjump⟩
    exact absurd (J.min'_le r hr_mem) (not_le_of_gt hrk)
  have hd_eq : srcfAdj a b k = srcfAdj a b n := srcfAdj_eq_of_no_jump h hnk hno
  have hq_ge : srcfDen a b n ≤ srcfDen a b k := by
    rw [srcfDen_eq_of_no_jump h hnk hno]
    have hd_pos := one_le_srcfAdj h n
    have hdiff : (0 : ℤ) ≤ ((k - n : ℕ) : ℤ) := by positivity
    nlinarith
  have hd_k1 : srcfAdj a b n + srcfDen a b n ≤ srcfAdj a b (k + 1) := by
    rw [srcfAdj_succ_eq, hd_eq]
    have hq_pos := one_le_srcfDen h k
    have hba : (1 : ℤ) ≤ (b k : ℤ) + a (k + 1) - 1 := by omega
    nlinarith
  have hd_j1 : srcfAdj a b (k + 1) ≤ srcfAdj a b (j + 1) :=
    monotone_srcfAdj h (by omega)
  have hq_j1 : srcfAdj a b n ≤ srcfDen a b (j + 1) :=
    (monotone_srcfAdj h hnj).trans (srcfAdj_le_srcfDen_succ h j)
  exact ⟨hd_k1.trans hd_j1, hq_j1⟩

private lemma jump_two_step_growth {n j₂ j₃ : ℕ} (hn2 : n ≤ j₂) (h23 : j₂ < j₃)
    (hj2 : (2 : ℤ) ≤ (b j₂ : ℤ) + a (j₂ + 1))
    (hj3 : (2 : ℤ) ≤ (b j₃ : ℤ) + a (j₃ + 1)) :
    2 * srcfAdj a b n + srcfDen a b n ≤ srcfAdj a b (j₃ + 1) ∧
      srcfAdj a b n + srcfDen a b n ≤ srcfDen a b (j₃ + 1) := by
  have h1 := jump_one_step_growth h hn2 hj2
  have h2 := jump_one_step_growth h (show j₂ + 1 ≤ j₃ by omega) hj3
  exact ⟨by omega, h1.1.trans h2.2⟩

private lemma two_pow_jumpCount_le_prod (j : ℕ)
    (hj : (2 : ℤ) ≤ (b j : ℤ) + a (j + 1)) :
    (2 : ℤ) ^ jumpCount a b j ≤ srcfAdj a b (j + 1) * srcfDen a b (j + 1) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rcases Nat.lt_trichotomy (jumpCount a b j) 1 with h0 | h1 | hge
    · have h0' : jumpCount a b j = 0 := by omega
      rw [h0', pow_zero]
      have hd := one_le_srcfAdj h (j + 1)
      have hq := one_le_srcfDen h (j + 1)
      nlinarith
    · rw [h1, pow_one]
      have hd : 2 ≤ srcfAdj a b (j + 1) := by
        rw [srcfAdj_succ_eq]
        have hd0 := one_le_srcfAdj h j
        have hq0 := one_le_srcfDen h j
        have hba : (1 : ℤ) ≤ (b j : ℤ) + a (j + 1) - 1 := by omega
        nlinarith
      have hq := one_le_srcfDen h (j + 1)
      nlinarith
    · obtain ⟨j₂, hj₂_lt, hj₂, hc₂⟩ :=
        exists_jump_with_jumpCount (a := a) (b := b) (n := j) (c := jumpCount a b j - 1)
          (by omega)
      obtain ⟨j₁, hj₁_lt, hj₁, hc₁⟩ :=
        exists_jump_with_jumpCount (a := a) (b := b) (n := j) (c := jumpCount a b j - 2)
          (by omega)
      have h12 : j₁ < j₂ := by
        by_contra! hle
        have hmono := jumpCount_mono (a := a) (b := b) hle
        omega
      have h2j : j₂ < j := hj₂_lt
      have hih := ih j₁ hj₁_lt hj₁
      have htwo := jump_two_step_growth h (show j₁ + 1 ≤ j₂ by omega) h2j hj₂ hj
      have hd1 := one_le_srcfAdj h (j₁ + 1)
      have hq1 := one_le_srcfDen h (j₁ + 1)
      have hprod_4 :
          4 * (srcfAdj a b (j₁ + 1) * srcfDen a b (j₁ + 1)) ≤
            srcfAdj a b (j + 1) * srcfDen a b (j + 1) := by
        have hmul :
            (2 * srcfAdj a b (j₁ + 1) + srcfDen a b (j₁ + 1)) *
                (srcfAdj a b (j₁ + 1) + srcfDen a b (j₁ + 1)) ≤
              srcfAdj a b (j + 1) * srcfDen a b (j + 1) :=
          mul_le_mul htwo.1 htwo.2 (by omega) (by
            have := one_le_srcfAdj h (j + 1); omega)
        have hsq :
            4 * (srcfAdj a b (j₁ + 1) * srcfDen a b (j₁ + 1)) ≤
              (2 * srcfAdj a b (j₁ + 1) + srcfDen a b (j₁ + 1)) *
                (srcfAdj a b (j₁ + 1) + srcfDen a b (j₁ + 1)) := by
          have hs : 0 ≤ (srcfAdj a b (j₁ + 1) - srcfDen a b (j₁ + 1)) ^ 2 := sq_nonneg _
          nlinarith
        exact hsq.trans hmul
      have hexp : jumpCount a b j = jumpCount a b j₁ + 2 := by omega
      rw [hexp, pow_add, show (2 : ℤ) ^ 2 = 4 by norm_num]
      linarith

private lemma two_pow_half_jumpCount_le_adj (j : ℕ)
    (hj : (2 : ℤ) ≤ (b j : ℤ) + a (j + 1)) :
    (2 : ℤ) ^ (jumpCount a b j / 2) ≤ srcfAdj a b (j + 1) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rcases lt_or_ge (jumpCount a b j) 2 with hlt | hge
    · have hdiv : jumpCount a b j / 2 = 0 := Nat.div_eq_of_lt hlt
      rw [hdiv, pow_zero]
      exact one_le_srcfAdj h (j + 1)
    · obtain ⟨j₂, hj₂_lt, hj₂, hc₂⟩ :=
        exists_jump_with_jumpCount (a := a) (b := b) (n := j) (c := jumpCount a b j - 1)
          (by omega)
      obtain ⟨j₁, hj₁_lt, hj₁, hc₁⟩ :=
        exists_jump_with_jumpCount (a := a) (b := b) (n := j) (c := jumpCount a b j - 2)
          (by omega)
      have h12 : j₁ < j₂ := by
        by_contra! hle
        have hmono := jumpCount_mono (a := a) (b := b) hle
        omega
      have hih := ih j₁ hj₁_lt hj₁
      have htwo := jump_two_step_growth h (show j₁ + 1 ≤ j₂ by omega) hj₂_lt hj₂ hj
      have hdiv : jumpCount a b j / 2 = jumpCount a b j₁ / 2 + 1 := by omega
      have hq1 := one_le_srcfDen h (j₁ + 1)
      rw [hdiv, pow_succ']
      linarith

/-- **Tietze's growth theorem** (`Proposition \ref{ThDef}`): for every `IsSRCFBase a b`,
`srcfDen a b n → +∞` as `n → ∞`. -/
theorem tendsto_srcfDen_atTop :
    Tendsto (fun n ↦ srcfDen a b n) atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun M ↦ ?_
  by_cases hinf : ∀ K : ℕ, ∃ j ≥ K, (2 : ℤ) ≤ (b j : ℤ) + a (j + 1)
  · have exists_count : ∀ c : ℕ, ∃ j : ℕ, (2 : ℤ) ≤ (b j : ℤ) + a (j + 1) ∧
        c ≤ jumpCount a b j := by
      intro c
      induction c with
      | zero =>
        obtain ⟨j, _, hj⟩ := hinf 0
        exact ⟨j, hj, Nat.zero_le _⟩
      | succ c ih =>
        obtain ⟨j₀, hj₀, hcj₀⟩ := ih
        obtain ⟨j₁, hj₁_ge, hj₁⟩ := hinf (j₀ + 1)
        have hlt := jumpCount_lt_of_jump (a := a) (b := b) hj₀ (show j₀ < j₁ by omega)
        exact ⟨j₁, hj₁, by omega⟩
    let kNat : ℕ := M.toNat
    obtain ⟨j, hj, hc⟩ := exists_count (2 * kNat)
    refine ⟨j + 2, fun n hn ↦ ?_⟩
    have hpow := two_pow_half_jumpCount_le_adj h j hj
    have hdiv : kNat ≤ jumpCount a b j / 2 := by omega
    have hpow2 : (kNat : ℤ) ≤ (2 : ℤ) ^ (jumpCount a b j / 2) := by
      have hnat : kNat ≤ 2 ^ (jumpCount a b j / 2) :=
        (Nat.lt_pow_self (a := 2) (n := kNat) (by decide)).le.trans
          (Nat.pow_le_pow_right (by decide) hdiv)
      exact_mod_cast hnat
    have hd_mono : srcfAdj a b (j + 1) ≤ srcfAdj a b (n - 1) :=
      monotone_srcfAdj h (by omega)
    have hq_ge : srcfAdj a b (n - 1) ≤ srcfDen a b n := by
      simpa [show n - 1 + 1 = n by omega] using srcfAdj_le_srcfDen_succ h (n - 1)
    have hM : M ≤ (kNat : ℤ) := Int.self_le_toNat M
    omega
  · push Not at hinf
    obtain ⟨K, hK⟩ := hinf
    let kNat : ℕ := M.toNat
    refine ⟨K + kNat, fun n hn ↦ ?_⟩
    have hflat : ∀ k, K ≤ k → k < n → (b k : ℤ) + a (k + 1) < 2 :=
      fun k hk _ ↦ hK k hk
    have hq := srcfDen_eq_of_no_jump h (show K ≤ n by omega) hflat
    have hqK := one_le_srcfDen h K
    have hdK := one_le_srcfAdj h K
    have hdiff : (kNat : ℤ) ≤ ((n - K : ℕ) : ℤ) := by
      exact_mod_cast (show kNat ≤ n - K by omega)
    have hM : M ≤ (kNat : ℤ) := Int.self_le_toNat M
    nlinarith

private lemma sum_Ico_rec_bound (N : ℕ) :
    ∀ u ≤ N,
      ∑ k ∈ Finset.Ico u N,
          (1 : ℝ) / ((srcfDen a b k : ℝ) * (srcfDen a b (k + 1) : ℝ)) ≤
        1 / ((srcfAdj a b u : ℝ) * (srcfDen a b u : ℝ)) +
          ∑ j ∈ (Finset.Ico u N).filter (fun k ↦ (2 : ℤ) ≤ (b k : ℤ) + a (k + 1)),
            (1 / 2 : ℝ) ^ jumpCount a b j := by
  let f : ℕ → ℝ := fun k ↦ 1 / ((srcfDen a b k : ℝ) * (srcfDen a b (k + 1) : ℝ))
  let g : ℕ → ℝ := fun j ↦ (1 / 2 : ℝ) ^ jumpCount a b j
  let isJump : ℕ → Prop := fun k ↦ (2 : ℤ) ≤ (b k : ℤ) + a (k + 1)
  suffices H : ∀ c u : ℕ, u ≤ N → ((Finset.Ico u N).filter isJump).card = c →
      ∑ k ∈ Finset.Ico u N, f k ≤
        1 / ((srcfAdj a b u : ℝ) * (srcfDen a b u : ℝ)) +
          ∑ j ∈ (Finset.Ico u N).filter isJump, g j by
    intro u hu
    exact H _ u hu rfl
  intro c
  induction c using Nat.strong_induction_on with
  | ind c ih =>
    intro u hu hc
    by_cases hJ : ((Finset.Ico u N).filter isJump).Nonempty
    · let J := (Finset.Ico u N).filter isJump
      let j := J.min' hJ
      have hj_mem := Finset.mem_filter.mp (J.min'_mem hJ)
      have huj : u ≤ j := (Finset.mem_Ico.mp hj_mem.1).1
      have hjN : j < N := (Finset.mem_Ico.mp hj_mem.1).2
      have hj_jump : isJump j := hj_mem.2
      have hno : ∀ k, u ≤ k → k < j → (b k : ℤ) + a (k + 1) < 2 := by
        intro k huk hkj
        by_contra! hk_jump
        have hk_mem : k ∈ J :=
          Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨huk, by omega⟩, hk_jump⟩
        exact absurd (J.min'_le k hk_mem) (not_le_of_gt hkj)
      have hsplit : Finset.Ico u N = Finset.Ico u j ∪ (insert j (Finset.Ico (j + 1) N)) := by
        ext k
        simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_insert]
        omega
      have hdisj1 : Disjoint (Finset.Ico u j) (insert j (Finset.Ico (j + 1) N)) := by
        rw [Finset.disjoint_left]
        intro k hk
        simp only [Finset.mem_Ico, Finset.mem_insert] at hk ⊢
        omega
      have hj_notin : j ∉ Finset.Ico (j + 1) N := by
        simp only [Finset.mem_Ico]
        omega
      have hsum_eq :
          ∑ k ∈ Finset.Ico u N, f k =
            (∑ k ∈ Finset.Ico u j, f k) + f j + ∑ k ∈ Finset.Ico (j + 1) N, f k := by
        rw [hsplit, Finset.sum_union hdisj1, Finset.sum_insert hj_notin]
        ring
      have hno_sum := sum_Ico_rec_le_of_no_jump h huj hno
      have hd_j_pos : (0 : ℝ) < (srcfAdj a b j : ℝ) :=
        Int.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (one_le_srcfAdj h j))
      have hq_j_pos : (0 : ℝ) < (srcfDen a b j : ℝ) := Int.cast_pos.mpr (srcfDen_pos h j)
      have hq_j1_pos : (0 : ℝ) < (srcfDen a b (j + 1) : ℝ) :=
        Int.cast_pos.mpr (srcfDen_pos h (j + 1))
      have hd_le_q1 : (srcfAdj a b j : ℝ) ≤ (srcfDen a b (j + 1) : ℝ) := by
        exact_mod_cast srcfAdj_le_srcfDen_succ h j
      have hfj_le : f j ≤ 1 / ((srcfAdj a b j : ℝ) * (srcfDen a b j : ℝ)) := by
        dsimp only [f]
        refine one_div_le_one_div_of_le (mul_pos hd_j_pos hq_j_pos) ?_
        rw [mul_comm (srcfDen a b j : ℝ) (srcfDen a b (j + 1) : ℝ)]
        exact mul_le_mul_of_nonneg_right hd_le_q1 hq_j_pos.le
      have hcancel : (∑ k ∈ Finset.Ico u j, f k) + f j ≤
          1 / ((srcfAdj a b u : ℝ) * (srcfDen a b u : ℝ)) := by
        dsimp only [f] at hno_sum ⊢
        linarith
      let J' := (Finset.Ico (j + 1) N).filter isJump
      have hJ_split : J = insert j J' := by
        ext k
        simp only [J, J', Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert]
        constructor
        · rintro ⟨⟨huk, hkN⟩, hkj⟩
          by_cases hkeq : k = j
          · exact Or.inl hkeq
          · right
            have hj_le : j ≤ k :=
              J.min'_le k (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨huk, hkN⟩, hkj⟩)
            exact ⟨⟨by omega, hkN⟩, hkj⟩
        · rintro (rfl | ⟨⟨hjk, hkN⟩, hkj⟩)
          · exact ⟨⟨huj, hjN⟩, hj_jump⟩
          · exact ⟨⟨by omega, hkN⟩, hkj⟩
      have hj_notin_J' : j ∉ J' := by
        simp only [J', Finset.mem_filter, Finset.mem_Ico]
        omega
      have hcJ : J.card = c := hc
      have hcard_lt : J'.card < c := by
        rw [← hcJ, hJ_split, Finset.card_insert_of_notMem hj_notin_J']
        exact Nat.lt_succ_self _
      have htail := ih J'.card hcard_lt (j + 1) (by omega) rfl
      have h2pow : 1 / ((srcfAdj a b (j + 1) : ℝ) * (srcfDen a b (j + 1) : ℝ)) ≤ g j := by
        have hpowZ := two_pow_jumpCount_le_prod h j hj_jump
        have hpowR : (2 : ℝ) ^ jumpCount a b j ≤
            (srcfAdj a b (j + 1) : ℝ) * (srcfDen a b (j + 1) : ℝ) := by
          exact_mod_cast hpowZ
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ jumpCount a b j := by positivity
        simpa only [g, one_div, inv_pow] using one_div_le_one_div_of_le h2pos hpowR
      have hsum_J : ∑ r ∈ J, g r = g j + ∑ r ∈ J', g r := by
        rw [hJ_split, Finset.sum_insert hj_notin_J']
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hJ
      have hno : ∀ k, u ≤ k → k < N → (b k : ℤ) + a (k + 1) < 2 := by
        intro k huk hkN
        by_contra! hkj
        have hk_mem : k ∈ (Finset.Ico u N).filter isJump :=
          Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨huk, hkN⟩, hkj⟩
        rw [hJ] at hk_mem
        exact Finset.notMem_empty k hk_mem
      have hno_sum := sum_Ico_rec_le_of_no_jump h hu hno
      have hd_N_pos : (0 : ℝ) < (srcfAdj a b N : ℝ) :=
        Int.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (one_le_srcfAdj h N))
      have hq_N_pos : (0 : ℝ) < (srcfDen a b N : ℝ) := Int.cast_pos.mpr (srcfDen_pos h N)
      have htail_pos : 0 ≤ 1 / ((srcfAdj a b N : ℝ) * (srcfDen a b N : ℝ)) := by positivity
      rw [hJ, Finset.sum_empty, add_zero]
      dsimp only [f] at hno_sum ⊢
      linarith

/-- Absolute convergence of the convergent differences `∑ 1 / (q_k q_{k+1})` for every
`IsSRCFBase a b` (`Proposition \ref{ThDef}`). -/
theorem summable_one_div_srcfDen_mul_succ :
    Summable fun k : ℕ ↦ (1 : ℝ) / ((srcfDen a b k : ℝ) * (srcfDen a b (k + 1) : ℝ)) := by
  refine summable_of_sum_range_le (fun k ↦ by
    have h1 := one_le_srcfDen h k
    have h2 := one_le_srcfDen h (k + 1)
    positivity) (c := 3) fun N ↦ ?_
  have hbound := sum_Ico_rec_bound h N 0 (Nat.zero_le N)
  rw [Nat.Ico_zero_eq_range] at hbound
  have h0 : (1 : ℝ) / ((srcfAdj a b 0 : ℝ) * (srcfDen a b 0 : ℝ)) = 1 := by simp
  let J := (Finset.range N).filter fun k ↦ (2 : ℤ) ≤ (b k : ℤ) + a (k + 1)
  have hinj : Set.InjOn (jumpCount a b) (J : Set ℕ) := by
    intro x hx y hy hxy
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · exact absurd hxy (jumpCount_lt_of_jump (Finset.mem_filter.mp hx).2 hlt).ne
    · rfl
    · exact absurd hxy.symm (jumpCount_lt_of_jump (Finset.mem_filter.mp hy).2 hgt).ne
  have himg : Finset.image (jumpCount a b) J ⊆ Finset.range N := by
    intro c hc
    rw [Finset.mem_image] at hc
    obtain ⟨j, hj, rfl⟩ := hc
    have hj_lt : j < N := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    exact Finset.mem_range.mpr (lt_of_le_of_lt (jumpCount_le_self a b j) hj_lt)
  have hsum_le :
      ∑ j ∈ J, (1 / 2 : ℝ) ^ jumpCount a b j ≤
        ∑ r ∈ Finset.range N, (1 / 2 : ℝ) ^ r := by
    calc ∑ j ∈ J, (1 / 2 : ℝ) ^ jumpCount a b j
        = ∑ c ∈ J.image (jumpCount a b), (1 / 2 : ℝ) ^ c := by
          rw [Finset.sum_image (fun x hx y hy hxy ↦ hinj hx hy hxy)]
      _ ≤ ∑ r ∈ Finset.range N, (1 / 2 : ℝ) ^ r :=
          Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ ↦ by positivity
  have hexact : ∀ m : ℕ, ∑ r ∈ Finset.range m, (1 / 2 : ℝ) ^ r = 2 - 2 * (1 / 2 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih => rw [Finset.sum_range_succ, ih]; ring
  have hgeom : ∑ r ∈ Finset.range N, (1 / 2 : ℝ) ^ r ≤ 2 := by
    have hpow_nn : 0 ≤ (1 / 2 : ℝ) ^ N := by positivity
    linarith [hexact N]
  linarith

/-- For any `b₀ : ℤ` and `IsSRCFBase a b`, the convergent sequence `(srcfGCF b₀ a b).convs` is
Cauchy in `ℝ` (`Proposition \ref{ThDef}`). -/
theorem cauchySeq_srcfGCF_convs (b₀ : ℤ) : CauchySeq (srcfGCF b₀ a b).convs := by
  refine cauchySeq_of_summable_dist ?_
  refine (summable_one_div_srcfDen_mul_succ h).of_nonneg_of_le (fun _ ↦ dist_nonneg) fun k ↦ ?_
  rw [Real.dist_eq, abs_sub_comm,
    srcfGCF_convs_succ_sub b₀ a b (srcfDen_ne_zero h k) (srcfDen_ne_zero h (k + 1)),
    abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hprod : (|∏ j : Fin (k + 1), (a j : ℝ)|) = 1 := by
    rw [Finset.abs_prod]
    refine Finset.prod_eq_one fun j _ ↦ ?_
    rcases h.pm j with hj | hj <;> simp [hj]
  have hden : 0 < (srcfDen a b k : ℝ) * (srcfDen a b (k + 1) : ℝ) := by
    have h1 := srcfDen_pos h k
    have h2 := srcfDen_pos h (k + 1)
    positivity
  rw [hprod, abs_of_pos hden]

end Tietze

/-- The realized real value of the infinite semi-regular continued fraction `(srcfGCF b₀ a b)`. -/
noncomputable def srcfVal (b₀ : ℤ) (a : ℕ → ℤ) (b : ℕ → ℕ) : ℝ :=
  limUnder atTop (srcfGCF b₀ a b).convs

/-- Definitional formula for `srcfVal`. -/
theorem srcfVal_def (b₀ : ℤ) (a : ℕ → ℤ) (b : ℕ → ℕ) :
    srcfVal b₀ a b = limUnder atTop (srcfGCF b₀ a b).convs := by
  rfl

/-- **Tietze's Convergence Theorem** (`Proposition \ref{ThDef}`): under `IsSRCFBase a b`, the
convergents `(srcfGCF b₀ a b).convs` converge to `srcfVal b₀ a b`. -/
theorem tendsto_srcfGCF_convs (b₀ : ℤ) {a : ℕ → ℤ} {b : ℕ → ℕ} (h : IsSRCFBase a b) :
    Tendsto (srcfGCF b₀ a b).convs atTop (𝓝 (srcfVal b₀ a b)) :=
  (cauchySeq_srcfGCF_convs h b₀).tendsto_limUnder

/-- When `∀ k, a k = 1` and `∀ k, 1 ≤ b k`, `srcfVal b₀ a b` coincides with
`Real.ofContFract b₀ b`. -/
theorem srcfVal_eq_ofContFract (b₀ : ℤ) {a : ℕ → ℤ} {b : ℕ → ℕ} (ha : ∀ k, a k = 1) :
    srcfVal b₀ a b = Real.ofContFract b₀ b := by
  rw [srcfVal_def, Real.ofContFract_def, srcfGCF_eq_ofSeq ha]

/-- Additive head splitting `srcfVal b₀ a b = (b₀ : ℝ) + srcfVal 0 a b`. -/
theorem srcfVal_eq_add (b₀ : ℤ) {a : ℕ → ℤ} {b : ℕ → ℕ} (h : IsSRCFBase a b) :
    srcfVal b₀ a b = (b₀ : ℝ) + srcfVal 0 a b := by
  have ht1 := tendsto_srcfGCF_convs b₀ h
  have ht2 := (tendsto_srcfGCF_convs 0 h).const_add (b₀ : ℝ)
  refine tendsto_nhds_unique ht1 (ht2.congr fun n ↦ ?_)
  have hq : (srcfDen a b n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (srcfDen_ne_zero h n)
  rw [srcfGCF_convs, srcfGCF_convs, srcfNum_eq_add b₀ a b n]
  push_cast
  field_simp

private lemma srcfGCF_convs'_eq_add (b₀ : ℤ) (a : ℕ → ℤ) (b : ℕ → ℕ) (k : ℕ) :
    (srcfGCF b₀ a b).convs' k = (b₀ : ℝ) + (srcfGCF 0 a b).convs' k := by
  have hs : (srcfGCF b₀ a b).s = (srcfGCF 0 a b).s :=
    Stream'.Seq.ext fun i ↦ by simp [srcfGCF_s_get?]
  rw [GenContFract.convs', GenContFract.convs', srcfGCF_h, srcfGCF_h, Int.cast_zero, zero_add,
    hs]

private lemma srcfGCF_convs'_succ (b₀ : ℤ) (a : ℕ → ℤ) (b : ℕ → ℕ) (k : ℕ) :
    (srcfGCF b₀ a b).convs' (k + 1) =
      (b₀ : ℝ) + (a 0 : ℝ) /
        (srcfGCF (b 0 : ℤ) (fun i ↦ a (i + 1)) (fun i ↦ b (i + 1))).convs' k := by
  have hs : (srcfGCF b₀ a b).s.head = some ⟨(a 0 : ℝ), (b 0 : ℝ)⟩ :=
    srcfGCF_s_get? b₀ a b 0
  rw [GenContFract.convs', GenContFract.convs'Aux_succ_some hs, srcfGCF_h,
    srcfGCF_s_tail b₀ (b 0 : ℤ) a b]
  dsimp only
  conv_rhs => rw [GenContFract.convs', srcfGCF_h, Int.cast_natCast]

/-- Exact agreement between direct evaluation `.convs' k` and recurrence convergents `.convs k`
for every `IsSRCFBase a b` (`(\ref{Int6})`). -/
theorem srcfGCF_convs'_eq_convs :
    ∀ (k : ℕ) (b₀ : ℤ) (a : ℕ → ℤ) (b : ℕ → ℕ),
      IsSRCFBase a b → (srcfGCF b₀ a b).convs' k = (srcfGCF b₀ a b).convs k
  | 0, b₀, a, b, _ => by simp
  | k + 1, b₀, a, b, h => by
    have hshift : IsSRCFBase (fun i ↦ a (i + 1)) (fun i ↦ b (i + 1)) := h.shift 1
    have ih := srcfGCF_convs'_eq_convs k (b 0 : ℤ) (fun i ↦ a (i + 1)) (fun i ↦ b (i + 1)) hshift
    rw [srcfGCF_convs'_succ, ih, srcfGCF_convs_eq_add_inv_tail b₀ a b k
      (srcfDen_ne_zero h (k + 1)) (srcfDen_ne_zero hshift k)]

/-- Convergence of the direct fractions `(srcfGCF b₀ a b).convs'` to `srcfVal b₀ a b`. -/
theorem tendsto_srcfGCF_convs' (b₀ : ℤ) {a : ℕ → ℤ} {b : ℕ → ℕ} (h : IsSRCFBase a b) :
    Tendsto (srcfGCF b₀ a b).convs' atTop (𝓝 (srcfVal b₀ a b)) :=
  (tendsto_srcfGCF_convs b₀ h).congr fun k ↦ (srcfGCF_convs'_eq_convs k b₀ a b h).symm

/-! ### Proposition `Lem-x-n,k`: Tail continued fractions `x_n` and bounds -/

/-- The `n`-th tail continued fraction `x_n` (`(\ref{xn2})`) evaluated at index `n ≥ 0`, where
`0`-indexed `x_n` begins with `a_{n+1} / (b_{n+1} + ...)`. -/
noncomputable def srcfTail (a : ℕ → ℤ) (b : ℕ → ℕ) (n : ℕ) : ℝ :=
  srcfVal 0 (fun k ↦ a (k + n)) (fun k ↦ b (k + n))

/-- Definitional equality for `srcfTail`. -/
theorem srcfTail_def (a : ℕ → ℤ) (b : ℕ → ℕ) (n : ℕ) :
    srcfTail a b n = srcfVal 0 (fun k ↦ a (k + n)) (fun k ↦ b (k + n)) := by
  rfl

private lemma convs'_tail_bounds :
    ∀ (k : ℕ) (a : ℕ → ℤ) (b : ℕ → ℕ),
      IsSRCFBase a b →
        (a 0 = 1 → 0 < (srcfGCF 0 a b).convs' (k + 1) ∧ (srcfGCF 0 a b).convs' (k + 1) ≤ 1) ∧
        (a 0 = -1 → -1 ≤ (srcfGCF 0 a b).convs' (k + 1) ∧ (srcfGCF 0 a b).convs' (k + 1) < 0)
  | 0, a, b, h => by
    have hs : (srcfGCF 0 a b).s.head = some ⟨(a 0 : ℝ), (b 0 : ℝ)⟩ :=
      srcfGCF_s_get? 0 a b 0
    have hval : (srcfGCF 0 a b).convs' 1 = (a 0 : ℝ) / (b 0 : ℝ) := by
      rw [GenContFract.convs', GenContFract.convs'Aux_succ_some hs]
      simp
    have hb1 : (1 : ℝ) ≤ (b 0 : ℝ) := by exact_mod_cast h.one_le 0
    rw [hval]
    refine ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩
    · rw [ha, Int.cast_one]
      exact ⟨div_pos one_pos (by linarith), div_le_one_of_le₀ hb1 (by linarith)⟩
    · rw [ha, Int.cast_neg, Int.cast_one, neg_div]
      refine ⟨neg_le_neg (div_le_one_of_le₀ hb1 (by linarith)),
        neg_lt_zero.mpr (div_pos one_pos (by linarith))⟩
  | k + 1, a, b, h => by
    have hshift : IsSRCFBase (fun i ↦ a (i + 1)) (fun i ↦ b (i + 1)) := h.shift 1
    have ih := convs'_tail_bounds k (fun i ↦ a (i + 1)) (fun i ↦ b (i + 1)) hshift
    have hstep :
        (srcfGCF 0 a b).convs' (k + 2) =
          (a 0 : ℝ) /
            ((b 0 : ℝ) +
              (srcfGCF 0 (fun i ↦ a (i + 1)) (fun i ↦ b (i + 1))).convs' (k + 1)) := by
      rw [srcfGCF_convs'_succ, Int.cast_zero, zero_add, srcfGCF_convs'_eq_add, Int.cast_natCast]
    have hden_ge :
        1 ≤ (b 0 : ℝ) +
          (srcfGCF 0 (fun i ↦ a (i + 1)) (fun i ↦ b (i + 1))).convs' (k + 1) := by
      rcases h.pm 1 with ha1 | ha1
      · have hba : (2 : ℕ) ≤ b 0 := by
          have := h.one_le_add 0
          rw [Nat.zero_add] at this
          omega
        have hih := (ih.2 ha1).1
        have hb2 : (2 : ℝ) ≤ (b 0 : ℝ) := by exact_mod_cast hba
        linarith
      · have hih := (ih.1 ha1).1
        have hb1 : (1 : ℝ) ≤ (b 0 : ℝ) := by exact_mod_cast h.one_le 0
        linarith
    rw [hstep]
    refine ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩
    · rw [ha, Int.cast_one]
      exact ⟨div_pos one_pos (by linarith), div_le_one_of_le₀ hden_ge (by linarith)⟩
    · rw [ha, Int.cast_neg, Int.cast_one, neg_div]
      refine ⟨neg_le_neg (div_le_one_of_le₀ hden_ge (by linarith)),
        neg_lt_zero.mpr (div_pos one_pos (by linarith))⟩

section TailBounds

variable {a : ℕ → ℤ} {b : ℕ → ℕ} (h : IsSRCFBase a b)
include h

/-- Closed interval bounds for `srcfTail` before strict-sign refinement. -/
private lemma srcfTail_closed_bounds (n : ℕ) :
    (a n = 1 → 0 ≤ srcfTail a b n ∧ srcfTail a b n ≤ 1) ∧
    (a n = -1 → -1 ≤ srcfTail a b n ∧ srcfTail a b n ≤ 0) := by
  have hs : IsSRCFBase (fun k ↦ a (k + n)) (fun k ↦ b (k + n)) := h.shift n
  have ht := (tendsto_srcfGCF_convs' 0 hs).comp (tendsto_add_atTop_nat 1)
  refine ⟨fun ha ↦ ⟨?_, ?_⟩, fun ha ↦ ⟨?_, ?_⟩⟩
  · exact ge_of_tendsto ht (Eventually.of_forall fun k ↦
      (convs'_tail_bounds k _ _ hs |>.1 (by simpa using ha)).1.le)
  · exact le_of_tendsto ht (Eventually.of_forall fun k ↦
      (convs'_tail_bounds k _ _ hs |>.1 (by simpa using ha)).2)
  · exact ge_of_tendsto ht (Eventually.of_forall fun k ↦
      (convs'_tail_bounds k _ _ hs |>.2 (by simpa using ha)).1)
  · exact le_of_tendsto ht (Eventually.of_forall fun k ↦
      (convs'_tail_bounds k _ _ hs |>.2 (by simpa using ha)).2.le)

/-- Lower bound `1 ≤ (b n : ℝ) + srcfTail a b (n + 1)` for every `n ≥ 0` under `IsSRCFBase a b`.
-/
theorem one_le_add_srcfTail (n : ℕ) :
    1 ≤ (b n : ℝ) + srcfTail a b (n + 1) := by
  have hcl := srcfTail_closed_bounds h (n + 1)
  rcases h.pm (n + 1) with ha1 | ha1
  · have hba : (2 : ℕ) ≤ b n := by
      have := h.one_le_add n
      omega
    have hb2 : (2 : ℝ) ≤ (b n : ℝ) := by exact_mod_cast hba
    linarith [(hcl.2 ha1).1]
  · have hb1 : (1 : ℝ) ≤ (b n : ℝ) := by exact_mod_cast h.one_le n
    linarith [(hcl.1 ha1).1]

/-- Shift recurrence for `srcfTail`:
`x_n = a_{n+1} / (b_{n+1} + x_{n+1})`. -/
theorem srcfTail_eq_div (n : ℕ) :
    srcfTail a b n = (a n : ℝ) / ((b n : ℝ) + srcfTail a b (n + 1)) := by
  have hsn := h.shift n
  have hsn1 := h.shift (n + 1)
  have ht1 : Tendsto (fun k ↦ (srcfGCF 0 (fun i ↦ a (i + n)) (fun i ↦ b (i + n))).convs' (k + 1))
      atTop (𝓝 (srcfTail a b n)) :=
    (tendsto_srcfGCF_convs' 0 hsn).comp (tendsto_add_atTop_nat 1)
  have ht_shift :
      Tendsto (fun k ↦ (srcfGCF 0 (fun i ↦ a (i + (n + 1))) (fun i ↦ b (i + (n + 1)))).convs' k)
        atTop (𝓝 (srcfTail a b (n + 1))) :=
    tendsto_srcfGCF_convs' 0 hsn1
  have hden_ne : (b n : ℝ) + srcfTail a b (n + 1) ≠ 0 := by
    linarith [one_le_add_srcfTail h n]
  have ht_rhs :
      Tendsto (fun k ↦ (a n : ℝ) / ((b n : ℝ) +
        (srcfGCF 0 (fun i ↦ a (i + (n + 1))) (fun i ↦ b (i + (n + 1)))).convs' k))
        atTop (𝓝 ((a n : ℝ) / ((b n : ℝ) + srcfTail a b (n + 1)))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.add ht_shift) hden_ne
  refine tendsto_nhds_unique ht1 (ht_rhs.congr fun k ↦ ?_)
  symm
  rw [srcfGCF_convs'_succ, Int.cast_zero, zero_add, Nat.zero_add, srcfGCF_convs'_eq_add,
    Int.cast_natCast]
  simp only [Nat.add_assoc, Nat.add_comm 1 n]

/-- First part of `Proposition \ref{Lem-x-n,k}`: if `a_{n+1} = 1`, then `0 < x_n ≤ 1`. -/
theorem srcfTail_pos_le_one {n : ℕ} (ha : a n = 1) :
    0 < srcfTail a b n ∧ srcfTail a b n ≤ 1 := by
  have hden := one_le_add_srcfTail h n
  rw [srcfTail_eq_div h n, ha, Int.cast_one]
  exact ⟨div_pos one_pos (by linarith), div_le_one_of_le₀ hden (by linarith)⟩

/-- Second part of `Proposition \ref{Lem-x-n,k}`: if `a_{n+1} = -1`, then `-1 ≤ x_n < 0`. -/
theorem srcfTail_neg_ge_neg_one {n : ℕ} (ha : a n = -1) :
    -1 ≤ srcfTail a b n ∧ srcfTail a b n < 0 := by
  have hden := one_le_add_srcfTail h n
  rw [srcfTail_eq_div h n, ha, Int.cast_neg, Int.cast_one, neg_div]
  exact ⟨neg_le_neg (div_le_one_of_le₀ hden (by linarith)),
    neg_lt_zero.mpr (div_pos one_pos (by linarith))⟩

/-- Shift recurrence for `srcfVal`:
`srcfVal b₀ a b = b₀ + a₀ / srcfVal b₁ (shift a) (shift b)`. -/
theorem srcfVal_eq_add_div (b₀ : ℤ) :
    srcfVal b₀ a b =
      (b₀ : ℝ) + (a 0 : ℝ) / srcfVal (b 0 : ℤ) (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)) := by
  have h1 : srcfVal b₀ a b = (b₀ : ℝ) + srcfTail a b 0 := srcfVal_eq_add b₀ h
  have h2 : srcfVal (b 0 : ℤ) (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)) =
      (b 0 : ℝ) + srcfTail a b 1 := by
    have hs := srcfVal_eq_add (b 0 : ℤ) (h.shift 1)
    simpa [srcfTail_def] using hs
  rw [h1, h2, srcfTail_eq_div h 0]

/-- Tail numerator-denominator formula `ξ_{n+1} := q_{n+1} + x_{n+1} q_n > 0` for all `n ≥ 0`. -/
theorem srcfDen_add_mul_srcfTail_pos (n : ℕ) :
    0 < (srcfDen a b (n + 1) : ℝ) + srcfTail a b (n + 1) * (srcfDen a b n : ℝ) := by
  have hq1 : (0 : ℝ) < (srcfDen a b (n + 1) : ℝ) := Int.cast_pos.mpr (srcfDen_pos h (n + 1))
  have hq0 : (0 : ℝ) < (srcfDen a b n : ℝ) := Int.cast_pos.mpr (srcfDen_pos h n)
  rcases h.pm (n + 1) with ha | ha
  · have hb2 : 2 ≤ b n := by
      have := h.one_le_add n
      omega
    have hgt := srcfDen_lt_succ_of_two_le h n hb2
    have hgtR : (srcfDen a b n : ℝ) < (srcfDen a b (n + 1) : ℝ) := by exact_mod_cast hgt
    have hx := (srcfTail_neg_ge_neg_one h ha).1
    nlinarith
  · have hx := (srcfTail_pos_le_one h ha).1
    nlinarith

/-- **Möbius tail representation** (`main.tex:445`): for all `n ≥ 0`,
`α = (p_{n+1} + x_{n+1} p_n) / (q_{n+1} + x_{n+1} q_n)`. -/
theorem srcfVal_eq_mobius_tail (b₀ : ℤ) (n : ℕ) :
    srcfVal b₀ a b =
      ((srcfNum b₀ a b (n + 1) : ℝ) + srcfTail a b (n + 1) * (srcfNum b₀ a b n : ℝ)) /
        ((srcfDen a b (n + 1) : ℝ) + srcfTail a b (n + 1) * (srcfDen a b n : ℝ)) := by
  induction n with
  | zero =>
    have hadd : srcfVal b₀ a b = (b₀ : ℝ) + srcfTail a b 0 := srcfVal_eq_add b₀ h
    have htail : srcfTail a b 0 = (a 0 : ℝ) / ((b 0 : ℝ) + srcfTail a b 1) := srcfTail_eq_div h 0
    have hden_ne : (b 0 : ℝ) + srcfTail a b 1 ≠ 0 := by linarith [one_le_add_srcfTail h 0]
    rw [hadd, htail]
    simp only [Nat.zero_add, srcfNum_one, srcfNum_zero, srcfDen_one, srcfDen_zero,
      Int.cast_one, mul_one]
    push_cast
    field_simp [hden_ne]
    ring
  | succ k ih =>
    have htail :
        srcfTail a b (k + 1) =
          (a (k + 1) : ℝ) / ((b (k + 1) : ℝ) + srcfTail a b (k + 2)) :=
      srcfTail_eq_div h (k + 1)
    have hden_k1 : (srcfDen a b (k + 1) : ℝ) + srcfTail a b (k + 1) * (srcfDen a b k : ℝ) ≠ 0 :=
      (srcfDen_add_mul_srcfTail_pos h k).ne'
    have hden_k2 :
        (srcfDen a b (k + 2) : ℝ) + srcfTail a b (k + 2) * (srcfDen a b (k + 1) : ℝ) ≠ 0 :=
      (srcfDen_add_mul_srcfTail_pos h (k + 1)).ne'
    have hb_ne : (b (k + 1) : ℝ) + srcfTail a b (k + 2) ≠ 0 := by
      linarith [one_le_add_srcfTail h (k + 1)]
    rw [ih, htail]
    rw [srcfNum_add_two, srcfDen_add_two]
    push_cast
    field_simp [hb_ne, hden_k2]
    ring

/-- **Exact approximation error formula** `(\ref{Ksi2})`:
`|α - p_n / q_n| = 1 / (q_n * |q_{n+1} + x_{n+1} q_n|)`. -/
theorem abs_srcfVal_sub_convergent (b₀ : ℤ) (n : ℕ) :
    |srcfVal b₀ a b - (srcfNum b₀ a b n : ℝ) / (srcfDen a b n : ℝ)| =
      1 / ((srcfDen a b n : ℝ) *
        |(srcfDen a b (n + 1) : ℝ) + srcfTail a b (n + 1) * (srcfDen a b n : ℝ)|) := by
  have hqn_pos : (0 : ℝ) < (srcfDen a b n : ℝ) := Int.cast_pos.mpr (srcfDen_pos h n)
  have hxi_pos :
      0 < (srcfDen a b (n + 1) : ℝ) + srcfTail a b (n + 1) * (srcfDen a b n : ℝ) :=
    srcfDen_add_mul_srcfTail_pos h n
  have hdet :
      |(srcfNum b₀ a b (n + 1) : ℝ) * (srcfDen a b n : ℝ) -
        (srcfNum b₀ a b n : ℝ) * (srcfDen a b (n + 1) : ℝ)| = 1 := by
    have hz := srcfNum_succ_mul_srcfDen_sub b₀ a b n
    have hzR :
        (srcfNum b₀ a b (n + 1) : ℝ) * (srcfDen a b n : ℝ) -
          (srcfNum b₀ a b n : ℝ) * (srcfDen a b (n + 1) : ℝ) =
          (-1 : ℝ) ^ n * ∏ k : Fin (n + 1), (a k : ℝ) := by
      exact_mod_cast hz
    rw [hzR, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Finset.abs_prod]
    refine Finset.prod_eq_one fun k _ ↦ ?_
    rcases h.pm k with hk | hk <;> simp [hk]
  rw [srcfVal_eq_mobius_tail h b₀ n]
  have hdiff :
      ((srcfNum b₀ a b (n + 1) : ℝ) + srcfTail a b (n + 1) * (srcfNum b₀ a b n : ℝ)) /
          ((srcfDen a b (n + 1) : ℝ) + srcfTail a b (n + 1) * (srcfDen a b n : ℝ)) -
        (srcfNum b₀ a b n : ℝ) / (srcfDen a b n : ℝ) =
      ((srcfNum b₀ a b (n + 1) : ℝ) * (srcfDen a b n : ℝ) -
        (srcfNum b₀ a b n : ℝ) * (srcfDen a b (n + 1) : ℝ)) /
          ((srcfDen a b n : ℝ) *
            ((srcfDen a b (n + 1) : ℝ) + srcfTail a b (n + 1) * (srcfDen a b n : ℝ))) := by
    field_simp [hqn_pos.ne', hxi_pos.ne']
    ring
  rw [hdiff, abs_div, hdet, abs_mul, abs_of_pos hqn_pos]

end TailBounds

/-! ### Proposition `ThIrrat`: Irrationality of infinite SRCF and Remark `RemIrrat` -/

/-- **Irrationality of infinite SRCFs** (`Proposition \ref{ThIrrat}`): for any `b₀ : ℤ` and
`(a, b)` satisfying `IsSRCF a b` (`(\ref{Int2})` and `(\ref{Cond1})`), `srcfVal b₀ a b` is
irrational. -/
theorem irrational_srcfVal (b₀ : ℤ) {a : ℕ → ℤ} {b : ℕ → ℕ} (h : IsSRCF a b) :
    Irrational (srcfVal b₀ a b) := by
  have hbase := h.base
  have hbound :
      ∀ N : ℕ, ∃ n ≥ N,
        0 < |srcfVal b₀ a b - (srcfNum b₀ a b n : ℝ) / (srcfDen a b n : ℝ)| ∧
        |srcfVal b₀ a b - (srcfNum b₀ a b n : ℝ) / (srcfDen a b n : ℝ)| ≤
          2 / ((srcfDen a b n : ℝ) * (srcfDen a b (n + 1) : ℝ)) := by
    intro N
    by_cases hinf1 : ∀ M : ℕ, ∃ k ≥ M, a k = 1
    · obtain ⟨k, hk, hak⟩ := hinf1 (N + 1)
      let n := k - 1
      have hn1 : n + 1 = k := Nat.sub_add_cancel (by omega)
      have hqn_pos : (0 : ℝ) < (srcfDen a b n : ℝ) := Int.cast_pos.mpr (srcfDen_pos hbase n)
      have hqn1_pos : (0 : ℝ) < (srcfDen a b (n + 1) : ℝ) :=
        Int.cast_pos.mpr (srcfDen_pos hbase (n + 1))
      have hx : 0 < srcfTail a b (n + 1) := (srcfTail_pos_le_one hbase (hn1 ▸ hak)).1
      have hxi :
          (srcfDen a b (n + 1) : ℝ) <
            (srcfDen a b (n + 1) : ℝ) + srcfTail a b (n + 1) * (srcfDen a b n : ℝ) := by
        nlinarith
      refine ⟨n, by omega, ?_, ?_⟩
      · rw [abs_srcfVal_sub_convergent hbase b₀ n]
        exact one_div_pos.mpr (mul_pos hqn_pos (abs_pos.mpr (by linarith)))
      · rw [abs_srcfVal_sub_convergent hbase b₀ n, abs_of_pos (by linarith)]
        have h1 :
            1 / ((srcfDen a b n : ℝ) *
              ((srcfDen a b (n + 1) : ℝ) + srcfTail a b (n + 1) * (srcfDen a b n : ℝ))) ≤
              1 / ((srcfDen a b n : ℝ) * (srcfDen a b (n + 1) : ℝ)) :=
          one_div_le_one_div_of_le (mul_pos hqn_pos hqn1_pos) (by gcongr)
        have h2 :
            1 / ((srcfDen a b n : ℝ) * (srcfDen a b (n + 1) : ℝ)) ≤
              2 / ((srcfDen a b n : ℝ) * (srcfDen a b (n + 1) : ℝ)) :=
          div_le_div_of_nonneg_right (by norm_num) (mul_pos hqn_pos hqn1_pos).le
        exact h1.trans h2
    · push Not at hinf1
      obtain ⟨M, hM⟩ := hinf1
      have hneg : ∀ k ≥ M, a k = -1 := fun k hk ↦
        (hbase.pm k).resolve_right (hM k hk)
      have h3 := (isSRCF_iff_tail_neg_inf_three hbase).mp h ⟨M, hneg⟩ (N + M + 1)
      obtain ⟨k, hk, hb3⟩ := h3
      have hk_ge : 1 ≤ k := by omega
      have ha_k : a k = -1 := hneg k (by omega)
      have ha_k1 : a (k + 1) = -1 := hneg (k + 1) (by omega)
      have hba := hbase.one_le_add (k - 1)
      have hsk : k - 1 + 1 = k := Nat.sub_add_cancel hk_ge
      have hbn : 2 ≤ b (k - 1) := by
        rw [hsk, ha_k] at hba
        omega
      have hq_lt : srcfDen a b (k - 1) < srcfDen a b k := by
        simpa [hsk] using srcfDen_lt_succ_of_two_le hbase (k - 1) hbn
      have hq_succ_gt : 2 * srcfDen a b k < srcfDen a b (k + 1) := by
        rw [show k + 1 = (k - 1) + 2 by omega, srcfDen_add_two, hsk, ha_k]
        have hqk := one_le_srcfDen hbase k
        have hb3Z : (3 : ℤ) ≤ (b k : ℤ) := by exact_mod_cast hb3
        nlinarith
      have hqk_pos : (0 : ℝ) < (srcfDen a b k : ℝ) := Int.cast_pos.mpr (srcfDen_pos hbase k)
      have hqk1_pos : (0 : ℝ) < (srcfDen a b (k + 1) : ℝ) :=
        Int.cast_pos.mpr (srcfDen_pos hbase (k + 1))
      have hx := (srcfTail_neg_ge_neg_one hbase ha_k1).1
      have hq_succ_gtR : 2 * (srcfDen a b k : ℝ) < (srcfDen a b (k + 1) : ℝ) := by
        exact_mod_cast hq_succ_gt
      have hxi_ge :
          (1 / 2 : ℝ) * (srcfDen a b (k + 1) : ℝ) ≤
            (srcfDen a b (k + 1) : ℝ) + srcfTail a b (k + 1) * (srcfDen a b k : ℝ) := by
        have hmul : srcfTail a b (k + 1) * (srcfDen a b k : ℝ) ≥ -(srcfDen a b k : ℝ) := by
          nlinarith
        linarith
      refine ⟨k, by omega, ?_, ?_⟩
      · rw [abs_srcfVal_sub_convergent hbase b₀ k]
        exact one_div_pos.mpr (mul_pos hqk_pos (abs_pos.mpr (by linarith)))
      · rw [abs_srcfVal_sub_convergent hbase b₀ k, abs_of_pos (by linarith)]
        have hdiv :
            1 / ((srcfDen a b k : ℝ) *
              ((srcfDen a b (k + 1) : ℝ) + srcfTail a b (k + 1) * (srcfDen a b k : ℝ))) ≤
              1 / ((srcfDen a b k : ℝ) * ((1 / 2 : ℝ) * (srcfDen a b (k + 1) : ℝ))) :=
          one_div_le_one_div_of_le (mul_pos hqk_pos (by positivity)) (by gcongr)
        calc 1 / ((srcfDen a b k : ℝ) *
              ((srcfDen a b (k + 1) : ℝ) + srcfTail a b (k + 1) * (srcfDen a b k : ℝ)))
            ≤ 1 / ((srcfDen a b k : ℝ) * ((1 / 2 : ℝ) * (srcfDen a b (k + 1) : ℝ))) := hdiv
          _ = 2 / ((srcfDen a b k : ℝ) * (srcfDen a b (k + 1) : ℝ)) := by ring
  rintro ⟨r, hr⟩
  have hden_tend := (tendsto_srcfDen_atTop hbase).comp (tendsto_add_atTop_nat 1)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hden_tend.eventually_gt_atTop (2 * (r.den : ℤ)))
  obtain ⟨n, hn, hpos, hle⟩ := hbound N
  have hqn_pos : (0 : ℝ) < (srcfDen a b n : ℝ) := Int.cast_pos.mpr (srcfDen_pos hbase n)
  have hqn1_pos : (0 : ℝ) < (srcfDen a b (n + 1) : ℝ) :=
    Int.cast_pos.mpr (srcfDen_pos hbase (n + 1))
  have hr_pos : (0 : ℝ) < (r.den : ℝ) := Nat.cast_pos.mpr r.pos
  have hneZ : r.num * srcfDen a b n - (r.den : ℤ) * srcfNum b₀ a b n ≠ 0 := by
    intro heq
    have heqR : (r.num : ℝ) * (srcfDen a b n : ℝ) - (r.den : ℝ) * (srcfNum b₀ a b n : ℝ) = 0 := by
      exact_mod_cast heq
    have hr_eq : (r : ℝ) = (srcfNum b₀ a b n : ℝ) / (srcfDen a b n : ℝ) := by
      rw [Rat.cast_def]
      field_simp [hr_pos.ne', hqn_pos.ne']
      linarith
    rw [← hr, hr_eq, sub_self, abs_zero] at hpos
    exact lt_irrefl 0 hpos
  have hge1 :
      (1 : ℝ) ≤ |((r.num : ℝ) * (srcfDen a b n : ℝ) - (r.den : ℝ) * (srcfNum b₀ a b n : ℝ))| := by
    have hz : (1 : ℤ) ≤ |r.num * srcfDen a b n - (r.den : ℤ) * srcfNum b₀ a b n| :=
      Int.one_le_abs hneZ
    exact_mod_cast hz
  have hmul_eq :
      |((r.num : ℝ) * (srcfDen a b n : ℝ) - (r.den : ℝ) * (srcfNum b₀ a b n : ℝ))| =
        (r.den : ℝ) * (srcfDen a b n : ℝ) *
          |srcfVal b₀ a b - (srcfNum b₀ a b n : ℝ) / (srcfDen a b n : ℝ)| := by
    rw [← hr, Rat.cast_def, ← abs_of_pos (mul_pos hr_pos hqn_pos), ← abs_mul]
    congr 1
    field_simp [hr_pos.ne', hqn_pos.ne']
  have hgt : (2 * (r.den : ℝ)) < (srcfDen a b (n + 1) : ℝ) := by exact_mod_cast hN n hn
  have hcontra : (1 : ℝ) ≤ 2 * (r.den : ℝ) / (srcfDen a b (n + 1) : ℝ) := by
    calc (1 : ℝ) ≤ (r.den : ℝ) * (srcfDen a b n : ℝ) *
          |srcfVal b₀ a b - (srcfNum b₀ a b n : ℝ) / (srcfDen a b n : ℝ)| := hmul_eq ▸ hge1
      _ ≤ (r.den : ℝ) * (srcfDen a b n : ℝ) *
          (2 / ((srcfDen a b n : ℝ) * (srcfDen a b (n + 1) : ℝ))) :=
          mul_le_mul_of_nonneg_left hle (mul_pos hr_pos hqn_pos).le
      _ = 2 * (r.den : ℝ) / (srcfDen a b (n + 1) : ℝ) := by
          field_simp [hqn_pos.ne', hqn1_pos.ne']
  have hlt1 : 2 * (r.den : ℝ) / (srcfDen a b (n + 1) : ℝ) < 1 := (div_lt_one hqn1_pos).mpr hgt
  linarith

/-- **Remark \ref{RemIrrat} (`(\ref{Omega})`)**: the boundary continued fraction
`ω := 1/2 - 1/2 - 1/2 - ⋯` satisfies `IsSRCFBase`, converges to `ω = 1 / (2 - ω) = 1`,
showing why `(\ref{Cond1})` is necessary for irrationality (`Proposition \ref{ThIrrat}`). -/
theorem omegaCF_eq_one :
    let a : ℕ → ℤ := fun _ ↦ -1
    let b : ℕ → ℕ := fun _ ↦ 2
    IsSRCFBase a b ∧ ¬ IsSRCF a b ∧
      -srcfVal 0 a b = 1 ∧ -srcfVal 0 a b = 1 / (2 - (-srcfVal 0 a b)) := by
  let a : ℕ → ℤ := fun _ ↦ -1
  let b : ℕ → ℕ := fun _ ↦ 2
  have hbase : IsSRCFBase a b :=
    (isSRCFBase_def a b).mpr fun k ↦ ⟨Or.inl rfl, by decide, by simp [a, b]⟩
  have hnot : ¬ IsSRCF a b := by
    intro hsrcf
    obtain ⟨n, _, hn⟩ := hsrcf.inf_two 0
    simp [a, b] at hn
  have hden : ∀ n : ℕ, srcfDen a b n = (n : ℤ) + 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | _ | k
      · simp
      · simp [b]
      · rw [srcfDen_add_two, ih (k + 1) (by omega), ih k (by omega)]
        simp only [a, b]
        push_cast
        ring
  have hnum : ∀ n : ℕ, srcfNum 0 a b n = -(n : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | _ | k
      · simp
      · simp [a]
      · rw [srcfNum_add_two, ih (k + 1) (by omega), ih k (by omega)]
        simp only [a, b]
        push_cast
        ring
  have hconv_tend : Tendsto (srcfGCF 0 a b).convs atTop (𝓝 (-1 : ℝ)) := by
    have hform : ∀ n : ℕ, (srcfGCF 0 a b).convs n = -1 + 1 / ((n : ℝ) + 1) := by
      intro n
      rw [srcfGCF_convs, hden n, hnum n]
      push_cast
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hn1]
      ring
    have ht : Tendsto (fun n : ℕ ↦ (-1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (-1 + 0)) :=
      tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat)
    rw [add_zero] at ht
    exact ht.congr fun n ↦ (hform n).symm
  have hval : srcfVal 0 a b = -1 := tendsto_nhds_unique (tendsto_srcfGCF_convs 0 hbase) hconv_tend
  have hω : -srcfVal 0 a b = 1 := by rw [hval]; norm_num
  exact ⟨hbase, hnot, hω, by rw [hω]; norm_num⟩

end Papers.arxiv_2202_10738
