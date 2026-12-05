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

public import PaperLib.NumberTheory.DiophantineApproximation.ContinuedFractionLimit
public import Mathlib.Algebra.ContinuedFractions.Basic
public import TauCeti.NumberTheory.DiophantineApproximation.Exponent

import Mathlib.Algebra.ContinuedFractions.ContinuantsRecurrence
import Mathlib.Algebra.ContinuedFractions.TerminatedStable
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination

/-!
# Semi-Regular Continued Fractions: Basic Definitions and Continuants

Formalizes Section 1 of Daniel Duverney and Iekata Shiokawa, *"Irrationality exponents of
semi-regular continued fractions"* (`arXiv:2202.10738`), using `0`-indexed parameter sequences
`a : ℕ → ℤ` and `b : ℕ → ℕ` (where `(a k, b k)` corresponds to `(a_{k+1}, b_{k+1})` in the
paper) together with an integer head `b₀ : ℤ`.

## Main declarations

- `Papers.arxiv_2202_10738.srcfGCF`: infinite semi-regular continued fraction as a
  `GenContFract ℝ`.
- `Papers.arxiv_2202_10738.IsSRCFBase`, `Papers.arxiv_2202_10738.IsSRCF`,
  `Papers.arxiv_2202_10738.isSRCF_iff_tail_neg_inf_three`: admissibility predicates `(\ref{Int2})`
  and `(\ref{Cond1})` and the remark characterizing `(\ref{Cond1})` via tail negative continued
  fractions.
- `Papers.arxiv_2202_10738.IsRCF`, `Papers.arxiv_2202_10738.IsNCF`,
  `Papers.arxiv_2202_10738.IsNICF`, `Papers.arxiv_2202_10738.IsSCF`,
  `Papers.arxiv_2202_10738.IsLCF`: the five special SRCF classes `(i)`–`(v)`.
- `Papers.arxiv_2202_10738.srcfNum`, `Papers.arxiv_2202_10738.srcfDen`: integer continuant
  recurrences `(\ref{Int5})`, bridge to `GenContFract.nums`/`dens`/`convs`, Euler–Cassini
  determinant identity `(\ref{Int7})`, telescoping convergent sum `(\ref{Int8})`, and coprimality.

## Source correspondence

- `main.tex`, Section 1 (`Introduction`): `(\ref{Int1})`,
  `(\ref{Int2})`, `(\ref{Cond1})`, classes `(i)`–`(v)`, tail-NCF remark, and `(\ref{Int5})`–
  `(\ref{Int8})`.

## Formalization Notes

None in Section 1.
-/

public section

namespace Papers.arxiv_2202_10738

open Finset

/-! ### Generalized continued fraction encoding and SRCF predicates -/

/-- The infinite generalized continued fraction `b₀ + a₀ / (b₀' + a₁ / (b₁' + …))` in
`GenContFract ℝ`, where `(a k, b k)` encodes `(a_{k+1}, b_{k+1})` from `(\ref{Int1})`. -/
def srcfGCF (b₀ : ℤ) (a : ℕ → ℤ) (b : ℕ → ℕ) : GenContFract ℝ :=
  ⟨(b₀ : ℝ), Stream'.Seq.ofStream fun k ↦ ⟨(a k : ℝ), (b k : ℝ)⟩⟩

/-- Definitional equality for `srcfGCF`. -/
theorem srcfGCF_def (b₀ : ℤ) (a : ℕ → ℤ) (b : ℕ → ℕ) :
    srcfGCF b₀ a b = ⟨(b₀ : ℝ), Stream'.Seq.ofStream fun k ↦ ⟨(a k : ℝ), (b k : ℝ)⟩⟩ := by
  rfl

/-- The head term of `srcfGCF b₀ a b` is `(b₀ : ℝ)`. -/
@[simp, grind =]
theorem srcfGCF_h (b₀ : ℤ) (a : ℕ → ℤ) (b : ℕ → ℕ) : (srcfGCF b₀ a b).h = (b₀ : ℝ) := by
  rfl

/-- The `k`-th partial pair of `srcfGCF b₀ a b` is `some ⟨(a k : ℝ), (b k : ℝ)⟩`. -/
@[simp, grind =]
theorem srcfGCF_s_get? (b₀ : ℤ) (a : ℕ → ℤ) (b : ℕ → ℕ) (k : ℕ) :
    (srcfGCF b₀ a b).s.get? k = some ⟨(a k : ℝ), (b k : ℝ)⟩ := by
  rfl

/-- The `k`-th partial numerator of `srcfGCF b₀ a b` is `some (a k : ℝ)`. -/
@[simp, grind =]
theorem srcfGCF_partNums_get? (b₀ : ℤ) (a : ℕ → ℤ) (b : ℕ → ℕ) (k : ℕ) :
    (srcfGCF b₀ a b).partNums.get? k = some (a k : ℝ) := by
  rfl

/-- The `k`-th partial denominator of `srcfGCF b₀ a b` is `some (b k : ℝ)`. -/
@[simp, grind =]
theorem srcfGCF_partDens_get? (b₀ : ℤ) (a : ℕ → ℤ) (b : ℕ → ℕ) (k : ℕ) :
    (srcfGCF b₀ a b).partDens.get? k = some (b k : ℝ) := by
  rfl

/-- `srcfGCF b₀ a b` never terminates at any index `k : ℕ`. -/
@[simp]
theorem not_terminatedAt_srcfGCF (b₀ : ℤ) (a : ℕ → ℤ) (b : ℕ → ℕ) (k : ℕ) :
    ¬ (srcfGCF b₀ a b).TerminatedAt k := by
  rw [GenContFract.terminatedAt_iff_s_none, srcfGCF_s_get?]
  exact Option.some_ne_none _

/-- Tail sequence identity for `srcfGCF b₀ a b`. -/
theorem srcfGCF_s_tail (b₀ b₁ : ℤ) (a : ℕ → ℤ) (b : ℕ → ℕ) :
    (srcfGCF b₀ a b).s.tail =
      (srcfGCF b₁ (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1))).s :=
  Stream'.Seq.ext fun _ ↦ by rfl

/-- When `∀ k, a k = 1`, `srcfGCF b₀ a b` coincides with `GenContFract.ofSeq b₀ b`. -/
theorem srcfGCF_eq_ofSeq {b₀ : ℤ} {a : ℕ → ℤ} {b : ℕ → ℕ} (ha : ∀ k, a k = 1) :
    srcfGCF b₀ a b = GenContFract.ofSeq b₀ b := by
  apply GenContFract.ext
  · rw [srcfGCF_h, GenContFract.ofSeq_h]
  · exact Stream'.Seq.ext fun k ↦ by
      rw [srcfGCF_s_get?, GenContFract.ofSeq_s_get?, ha k, Int.cast_one]

/-- Base semi-regular admissibility `(\ref{Int2})`: `a k ∈ {-1, 1}`, `b k ≥ 1`, and
`b k + a (k + 1) ≥ 1` for all `k`. -/
def IsSRCFBase (a : ℕ → ℤ) (b : ℕ → ℕ) : Prop :=
  ∀ k : ℕ, (a k = -1 ∨ a k = 1) ∧ 1 ≤ b k ∧ (1 : ℤ) ≤ (b k : ℤ) + a (k + 1)

/-- Definitional characterization of `IsSRCFBase`. -/
theorem isSRCFBase_def (a : ℕ → ℤ) (b : ℕ → ℕ) :
    IsSRCFBase a b ↔
      ∀ k : ℕ, (a k = -1 ∨ a k = 1) ∧ 1 ≤ b k ∧ (1 : ℤ) ≤ (b k : ℤ) + a (k + 1) :=
  Iff.rfl

/-- Each partial numerator of an `IsSRCFBase` is `-1` or `1`. -/
theorem IsSRCFBase.pm {a : ℕ → ℤ} {b : ℕ → ℕ} (h : IsSRCFBase a b) (k : ℕ) :
    a k = -1 ∨ a k = 1 := (h k).1

/-- Each partial denominator of an `IsSRCFBase` satisfies `1 ≤ b k`. -/
theorem IsSRCFBase.one_le {a : ℕ → ℤ} {b : ℕ → ℕ} (h : IsSRCFBase a b) (k : ℕ) :
    1 ≤ b k := (h k).2.1

/-- Each step of an `IsSRCFBase` satisfies `1 ≤ b k + a (k + 1)`. -/
theorem IsSRCFBase.one_le_add {a : ℕ → ℤ} {b : ℕ → ℕ} (h : IsSRCFBase a b) (k : ℕ) :
    (1 : ℤ) ≤ (b k : ℤ) + a (k + 1) := (h k).2.2

/-- `IsSRCFBase` is preserved under index shifts `k ↦ k + m`. -/
theorem IsSRCFBase.shift {a : ℕ → ℤ} {b : ℕ → ℕ} (h : IsSRCFBase a b) (m : ℕ) :
    IsSRCFBase (fun k ↦ a (k + m)) (fun k ↦ b (k + m)) := fun k ↦ by
  have hk := h (k + m)
  refine ⟨hk.1, hk.2.1, ?_⟩
  dsimp only
  rw [show k + 1 + m = k + m + 1 by omega]
  exact hk.2.2

/-- Full semi-regular continued fraction admissibility: `(\ref{Int2})` together with
`(\ref{Cond1})`, i.e., `b k + a (k + 1) ≥ 2` infinitely often. -/
def IsSRCF (a : ℕ → ℤ) (b : ℕ → ℕ) : Prop :=
  IsSRCFBase a b ∧ ∀ N : ℕ, ∃ n ≥ N, (2 : ℤ) ≤ (b n : ℤ) + a (n + 1)

/-- Definitional characterization of `IsSRCF`. -/
theorem isSRCF_def (a : ℕ → ℤ) (b : ℕ → ℕ) :
    IsSRCF a b ↔
      IsSRCFBase a b ∧ ∀ N : ℕ, ∃ n ≥ N, (2 : ℤ) ≤ (b n : ℤ) + a (n + 1) :=
  Iff.rfl

/-- Underlying `IsSRCFBase` admissibility of an `IsSRCF`. -/
theorem IsSRCF.base {a : ℕ → ℤ} {b : ℕ → ℕ} (h : IsSRCF a b) : IsSRCFBase a b := h.1

/-- Infinite occurrence of `b n + a (n + 1) ≥ 2` in an `IsSRCF`. -/
theorem IsSRCF.inf_two {a : ℕ → ℤ} {b : ℕ → ℕ} (h : IsSRCF a b) (N : ℕ) :
    ∃ n ≥ N, (2 : ℤ) ≤ (b n : ℤ) + a (n + 1) := h.2 N

/-- `IsSRCF` is preserved under index shifts `k ↦ k + m`. -/
theorem IsSRCF.shift {a : ℕ → ℤ} {b : ℕ → ℕ} (h : IsSRCF a b) (m : ℕ) :
    IsSRCF (fun k ↦ a (k + m)) (fun k ↦ b (k + m)) := by
  refine ⟨h.1.shift m, fun N ↦ ?_⟩
  obtain ⟨n, hn, h2⟩ := h.2 (N + m)
  refine ⟨n - m, by omega, ?_⟩
  have hnm : n - m + m = n := Nat.sub_add_cancel (by omega)
  have hnm1 : n - m + 1 + m = n + 1 := by omega
  simpa [hnm, hnm1] using h2

/-- Alternative characterization of `(\ref{Cond1})` from Section 1: under `IsSRCFBase a b`,
`(\ref{Cond1})` holds if and only if whenever `a n = -1` for all sufficiently large `n`, we have
`b n ≥ 3` infinitely often. -/
theorem isSRCF_iff_tail_neg_inf_three {a : ℕ → ℤ} {b : ℕ → ℕ} (h : IsSRCFBase a b) :
    IsSRCF a b ↔
      ((∃ N : ℕ, ∀ n ≥ N, a n = -1) → ∀ M : ℕ, ∃ n ≥ M, 3 ≤ b n) := by
  refine ⟨fun hsrcf ⟨N, hN⟩ M ↦ ?_, fun hcond ↦ ⟨h, fun N ↦ ?_⟩⟩
  · obtain ⟨n, hn, h2⟩ := hsrcf.2 (max N M)
    have ha : a (n + 1) = -1 := hN (n + 1) (by omega)
    refine ⟨n, by omega, by omega⟩
  · by_cases hneg : ∃ K : ℕ, ∀ n ≥ K, a n = -1
    · obtain ⟨n, hn, hb3⟩ := hcond hneg (N + 1)
      rcases (h (n + 1)).1 with ha1 | ha1
      · refine ⟨n, by omega, by omega⟩
      · refine ⟨n, by omega, by omega⟩
    · simp only [not_exists, not_forall] at hneg
      obtain ⟨n, hn, hne⟩ := hneg (N + 1)
      have ha1 : a n = 1 := ((h n).1).resolve_left hne
      have hb1 : 1 ≤ b (n - 1) := (h (n - 1)).2.1
      have hsucc : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
      refine ⟨n - 1, by omega, ?_⟩
      rw [hsucc, ha1]
      omega

/-! ### Special SRCF classes `(i)`–`(v)` -/

/-- `(i)` Regular continued fractions (RCF): `a k = 1` and `b k ≥ 1` for all `k`. -/
def IsRCF (a : ℕ → ℤ) (b : ℕ → ℕ) : Prop :=
  (∀ k : ℕ, a k = 1) ∧ (∀ k : ℕ, 1 ≤ b k)

/-- Definitional characterization of `IsRCF`. -/
theorem isRCF_def (a : ℕ → ℤ) (b : ℕ → ℕ) :
    IsRCF a b ↔ (∀ k : ℕ, a k = 1) ∧ (∀ k : ℕ, 1 ≤ b k) :=
  Iff.rfl

/-- Every RCF satisfies `IsSRCF`. -/
theorem IsRCF.isSRCF {a : ℕ → ℤ} {b : ℕ → ℕ} (h : IsRCF a b) : IsSRCF a b := by
  refine ⟨fun k ↦ ⟨Or.inr (h.1 k), h.2 k, ?_⟩, fun N ↦ ⟨N, le_rfl, ?_⟩⟩
  · rw [h.1 (k + 1)]
    have := h.2 k
    omega
  · rw [h.1 (N + 1)]
    have := h.2 N
    omega

/-- `(ii)` Negative (backward) continued fractions (NCF): `a k = -1`, `b k ≥ 2` for all `k`,
and `b k ≥ 3` infinitely often. -/
def IsNCF (a : ℕ → ℤ) (b : ℕ → ℕ) : Prop :=
  (∀ k : ℕ, a k = -1) ∧ (∀ k : ℕ, 2 ≤ b k) ∧ (∀ N : ℕ, ∃ n ≥ N, 3 ≤ b n)

/-- Definitional characterization of `IsNCF`. -/
theorem isNCF_def (a : ℕ → ℤ) (b : ℕ → ℕ) :
    IsNCF a b ↔ (∀ k : ℕ, a k = -1) ∧ (∀ k : ℕ, 2 ≤ b k) ∧ (∀ N : ℕ, ∃ n ≥ N, 3 ≤ b n) :=
  Iff.rfl

/-- Every NCF satisfies `IsSRCF`. -/
theorem IsNCF.isSRCF {a : ℕ → ℤ} {b : ℕ → ℕ} (h : IsNCF a b) : IsSRCF a b := by
  refine ⟨fun k ↦ ⟨Or.inl (h.1 k), by have := h.2.1 k; omega, ?_⟩, fun N ↦ ?_⟩
  · rw [h.1 (k + 1)]; have := h.2.1 k; omega
  · obtain ⟨n, hn, h3⟩ := h.2.2 N
    exact ⟨n, hn, by rw [h.1 (n + 1)]; omega⟩

/-- `(iii)` Nearest integer continued fractions (NICF): `IsSRCFBase a b` with `b k ≥ 2` and
`b k + a (k + 1) ≥ 2` for all `k`. -/
def IsNICF (a : ℕ → ℤ) (b : ℕ → ℕ) : Prop :=
  IsSRCFBase a b ∧ ∀ k : ℕ, 2 ≤ b k ∧ (2 : ℤ) ≤ (b k : ℤ) + a (k + 1)

/-- Definitional characterization of `IsNICF`. -/
theorem isNICF_def (a : ℕ → ℤ) (b : ℕ → ℕ) :
    IsNICF a b ↔ IsSRCFBase a b ∧ ∀ k : ℕ, 2 ≤ b k ∧ (2 : ℤ) ≤ (b k : ℤ) + a (k + 1) :=
  Iff.rfl

/-- Every NICF satisfies `IsSRCF`. -/
theorem IsNICF.isSRCF {a : ℕ → ℤ} {b : ℕ → ℕ} (h : IsNICF a b) : IsSRCF a b :=
  ⟨h.1, fun N ↦ ⟨N, le_rfl, (h.2 N).2⟩⟩

/-- `(iv)` Singular continued fractions (SCF): `IsSRCFBase a b` with `b k ≥ 2` and
`b k + a k ≥ 2` for all `k`. -/
def IsSCF (a : ℕ → ℤ) (b : ℕ → ℕ) : Prop :=
  IsSRCFBase a b ∧ ∀ k : ℕ, 2 ≤ b k ∧ (2 : ℤ) ≤ (b k : ℤ) + a k

/-- Definitional characterization of `IsSCF`. -/
theorem isSCF_def (a : ℕ → ℤ) (b : ℕ → ℕ) :
    IsSCF a b ↔ IsSRCFBase a b ∧ ∀ k : ℕ, 2 ≤ b k ∧ (2 : ℤ) ≤ (b k : ℤ) + a k :=
  Iff.rfl

/-- Every SCF satisfies `IsSRCF`. -/
theorem IsSCF.isSRCF {a : ℕ → ℤ} {b : ℕ → ℕ} (h : IsSCF a b) : IsSRCF a b := by
  refine (isSRCF_iff_tail_neg_inf_three h.1).2 fun ⟨N, hN⟩ M ↦ ⟨max N M, le_max_right N M, ?_⟩
  have h1 := (h.2 (max N M)).2
  have h2 := hN (max N M) (le_max_left N M)
  omega

/-- `(v)` Lehner continued fractions (LCF): `(b₀, a₀) ∈ {(1, 1), (2, -1)}`,
`(b k, a (k + 1)) ∈ {(1, 1), (2, -1)}` for all `k`, and `(b k, a (k + 1)) = (1, 1)` i.o. -/
def IsLCF (b₀ : ℤ) (a : ℕ → ℤ) (b : ℕ → ℕ) : Prop :=
  ((b₀ = 1 ∧ a 0 = 1) ∨ (b₀ = 2 ∧ a 0 = -1)) ∧
    (∀ k : ℕ, (b k = 1 ∧ a (k + 1) = 1) ∨ (b k = 2 ∧ a (k + 1) = -1)) ∧
    (∀ N : ℕ, ∃ n ≥ N, b n = 1)

/-- Definitional characterization of `IsLCF`. -/
theorem isLCF_def (b₀ : ℤ) (a : ℕ → ℤ) (b : ℕ → ℕ) :
    IsLCF b₀ a b ↔
      ((b₀ = 1 ∧ a 0 = 1) ∨ (b₀ = 2 ∧ a 0 = -1)) ∧
        (∀ k : ℕ, (b k = 1 ∧ a (k + 1) = 1) ∨ (b k = 2 ∧ a (k + 1) = -1)) ∧
        (∀ N : ℕ, ∃ n ≥ N, b n = 1) :=
  Iff.rfl

/-- Every LCF satisfies `IsSRCF`. -/
theorem IsLCF.isSRCF {b₀ : ℤ} {a : ℕ → ℤ} {b : ℕ → ℕ} (h : IsLCF b₀ a b) : IsSRCF a b := by
  have hbase : IsSRCFBase a b := by
    intro k
    have ha : a k = -1 ∨ a k = 1 := by
      cases k with
      | zero => rcases h.1 with ⟨_, h0⟩ | ⟨_, h0⟩ <;> simp [h0]
      | succ j => rcases h.2.1 j with ⟨_, hj⟩ | ⟨_, hj⟩ <;> simp [hj]
    rcases h.2.1 k with ⟨hb1, ha1⟩ | ⟨hb2, ha2⟩
    · exact ⟨ha, by omega, by omega⟩
    · exact ⟨ha, by omega, by omega⟩
  refine ⟨hbase, fun N ↦ ?_⟩
  obtain ⟨n, hn, hb1⟩ := h.2.2 N
  rcases h.2.1 n with ⟨_, ha1⟩ | ⟨hb2, _⟩
  · exact ⟨n, hn, by omega⟩
  · omega

/-! ### Continuant sequences `(\ref{Int5})` and identities `(\ref{Int6})`–`(\ref{Int8})` -/

/-- The `n`-th continuant denominator `q_n` defined in `(\ref{Int5})`:
`q_0 = 1`, `q_1 = b 0`, and `q_{n+2} = b (n + 1) * q_{n+1} + a (n + 1) * q_n`. -/
def srcfDen (a : ℕ → ℤ) (b : ℕ → ℕ) : ℕ → ℤ
  | 0 => 1
  | 1 => (b 0 : ℤ)
  | n + 2 => (b (n + 1) : ℤ) * srcfDen a b (n + 1) + a (n + 1) * srcfDen a b n

/-- Definitional recurrence for `srcfDen`. -/
theorem srcfDen_def (a : ℕ → ℤ) (b : ℕ → ℕ) (n : ℕ) :
    srcfDen a b n =
      match n with
      | 0 => 1
      | 1 => (b 0 : ℤ)
      | k + 2 => (b (k + 1) : ℤ) * srcfDen a b (k + 1) + a (k + 1) * srcfDen a b k := by
  cases n with
  | zero => rfl
  | succ k => cases k <;> rfl

/-- Base value `srcfDen a b 0 = 1`. -/
@[simp, grind =]
theorem srcfDen_zero (a : ℕ → ℤ) (b : ℕ → ℕ) : srcfDen a b 0 = 1 := by
  rfl

/-- Base value `srcfDen a b 1 = (b 0 : ℤ)`. -/
@[simp, grind =]
theorem srcfDen_one (a : ℕ → ℤ) (b : ℕ → ℕ) : srcfDen a b 1 = (b 0 : ℤ) := by
  rfl

/-- Two-step recurrence for `srcfDen`. -/
@[simp, grind =]
theorem srcfDen_add_two (a : ℕ → ℤ) (b : ℕ → ℕ) (n : ℕ) :
    srcfDen a b (n + 2) =
      (b (n + 1) : ℤ) * srcfDen a b (n + 1) + a (n + 1) * srcfDen a b n := by
  rfl

/-- The `n`-th continuant numerator `p_n` defined in `(\ref{Int5})`:
`p_0 = b₀`, `p_1 = b 0 * b₀ + a 0`, and
`p_{n+2} = b (n + 1) * p_{n+1} + a (n + 1) * p_n`. -/
def srcfNum (b₀ : ℤ) (a : ℕ → ℤ) (b : ℕ → ℕ) : ℕ → ℤ
  | 0 => b₀
  | 1 => (b 0 : ℤ) * b₀ + a 0
  | n + 2 => (b (n + 1) : ℤ) * srcfNum b₀ a b (n + 1) + a (n + 1) * srcfNum b₀ a b n

/-- Definitional recurrence for `srcfNum`. -/
theorem srcfNum_def (b₀ : ℤ) (a : ℕ → ℤ) (b : ℕ → ℕ) (n : ℕ) :
    srcfNum b₀ a b n =
      match n with
      | 0 => b₀
      | 1 => (b 0 : ℤ) * b₀ + a 0
      | k + 2 => (b (k + 1) : ℤ) * srcfNum b₀ a b (k + 1) + a (k + 1) * srcfNum b₀ a b k := by
  cases n with
  | zero => rfl
  | succ k => cases k <;> rfl

/-- Base value `srcfNum b₀ a b 0 = b₀`. -/
@[simp, grind =]
theorem srcfNum_zero (b₀ : ℤ) (a : ℕ → ℤ) (b : ℕ → ℕ) : srcfNum b₀ a b 0 = b₀ := by
  rfl

/-- Base value `srcfNum b₀ a b 1 = (b 0 : ℤ) * b₀ + a 0`. -/
@[simp, grind =]
theorem srcfNum_one (b₀ : ℤ) (a : ℕ → ℤ) (b : ℕ → ℕ) :
    srcfNum b₀ a b 1 = (b 0 : ℤ) * b₀ + a 0 := by
  rfl

/-- Two-step recurrence for `srcfNum`. -/
@[simp, grind =]
theorem srcfNum_add_two (b₀ : ℤ) (a : ℕ → ℤ) (b : ℕ → ℕ) (n : ℕ) :
    srcfNum b₀ a b (n + 2) =
      (b (n + 1) : ℤ) * srcfNum b₀ a b (n + 1) + a (n + 1) * srcfNum b₀ a b n := by
  rfl

/-- `srcfDen a b n` depends only on `a j` (`1 ≤ j < n`) and `b j` (`j < n`). -/
theorem srcfDen_congr {a a' : ℕ → ℤ} {b b' : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j < n → a j = a' j) (hb : ∀ j < n, b j = b' j) :
    srcfDen a b n = srcfDen a' b' n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · rfl
    · simp [hb 0 Nat.zero_lt_one]
    · rw [srcfDen_add_two, srcfDen_add_two, hb (k + 1) (by omega),
        ha (k + 1) (by omega) (by omega),
        ih (k + 1) (by omega) (fun j hj1 hj2 ↦ ha j hj1 (by omega))
          (fun j hj ↦ hb j (by omega)),
        ih k (by omega) (fun j hj1 hj2 ↦ ha j hj1 (by omega))
          (fun j hj ↦ hb j (by omega))]

/-- `srcfNum b₀ a b n` depends only on `a j` (`j < n`) and `b j` (`j < n`). -/
theorem srcfNum_congr (b₀ : ℤ) {a a' : ℕ → ℤ} {b b' : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j < n, a j = a' j) (hb : ∀ j < n, b j = b' j) :
    srcfNum b₀ a b n = srcfNum b₀ a' b' n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · rfl
    · simp [ha 0 Nat.zero_lt_one, hb 0 Nat.zero_lt_one]
    · rw [srcfNum_add_two, srcfNum_add_two, hb (k + 1) (by omega),
        ha (k + 1) (by omega),
        ih (k + 1) (by omega) (fun j hj ↦ ha j (by omega)) (fun j hj ↦ hb j (by omega)),
        ih k (by omega) (fun j hj ↦ ha j (by omega)) (fun j hj ↦ hb j (by omega))]

/-- When `∀ k, a k = 1`, `srcfDen a b n` equals `(Real.contDen b n : ℤ)`. -/
theorem srcfDen_eq_contDen {a : ℕ → ℤ} {b : ℕ → ℕ} (ha : ∀ k, a k = 1) (n : ℕ) :
    srcfDen a b n = (Real.contDen b n : ℤ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · simp
    · simp
    · rw [srcfDen_add_two, Real.contDen_add_two, ha (k + 1), one_mul,
        ih (k + 1) (by omega), ih k (by omega)]
      push_cast
      rfl

/-- When `∀ k, a k = 1`, `srcfNum b₀ a b n` equals `Real.contNum b₀ b n`. -/
theorem srcfNum_eq_contNum {b₀ : ℤ} {a : ℕ → ℤ} {b : ℕ → ℕ} (ha : ∀ k, a k = 1) (n : ℕ) :
    srcfNum b₀ a b n = Real.contNum b₀ b n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · simp
    · simp [ha 0]; ring
    · rw [srcfNum_add_two, Real.contNum_add_two, ha (k + 1), one_mul,
        ih (k + 1) (by omega), ih k (by omega)]

/-- Shift identity:
`srcfNum 0 a b (n + 1) = a 0 * srcfDen (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)) n`. -/
theorem srcfNum_zero_succ (a : ℕ → ℤ) (b : ℕ → ℕ) (n : ℕ) :
    srcfNum 0 a b (n + 1) =
      a 0 * srcfDen (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · simp
    · simp; ring
    · rw [srcfNum_add_two, srcfDen_add_two, ih (k + 1) (by omega), ih k (by omega)]
      ring

/-- Tail numerator shift identity:
`srcfNum (b 0 : ℤ) (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)) n = srcfDen a b (n + 1)`. -/
theorem srcfNum_shift_eq_srcfDen (a : ℕ → ℤ) (b : ℕ → ℕ) (n : ℕ) :
    srcfNum (b 0 : ℤ) (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)) n = srcfDen a b (n + 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · simp
    · simp [srcfDen_add_two]
    · rw [srcfNum_add_two, srcfDen_add_two, ih (k + 1) (by omega), ih k (by omega)]

/-- Head-splitting identity `srcfNum b₀ a b n = b₀ * srcfDen a b n + srcfNum 0 a b n`. -/
theorem srcfNum_eq_add (b₀ : ℤ) (a : ℕ → ℤ) (b : ℕ → ℕ) (n : ℕ) :
    srcfNum b₀ a b n = b₀ * srcfDen a b n + srcfNum 0 a b n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · simp
    · simp; ring
    · rw [srcfNum_add_two, srcfNum_add_two, srcfDen_add_two,
        ih (k + 1) (by omega), ih k (by omega)]
      ring

/-- Identification of `(srcfGCF b₀ a b).contsAux (n + 1)` with `(srcfNum b₀ a b n, srcfDen a b n)`.
-/
theorem srcfGCF_contsAux_succ (b₀ : ℤ) (a : ℕ → ℤ) (b : ℕ → ℕ) (n : ℕ) :
    (srcfGCF b₀ a b).contsAux (n + 1) =
      ⟨(srcfNum b₀ a b n : ℝ), (srcfDen a b n : ℝ)⟩ := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · simp
    · have hs : (srcfGCF b₀ a b).s.get? 0 = some ⟨(a 0 : ℝ), (b 0 : ℝ)⟩ :=
        srcfGCF_s_get? b₀ a b 0
      rw [GenContFract.contsAux_recurrence hs GenContFract.zeroth_contAux_eq_one_zero
        GenContFract.first_contAux_eq_h_one]
      simp [srcfNum_one, srcfDen_one]
    · have hs : (srcfGCF b₀ a b).s.get? (k + 1) =
          some ⟨(a (k + 1) : ℝ), (b (k + 1) : ℝ)⟩ :=
        srcfGCF_s_get? b₀ a b (k + 1)
      rw [GenContFract.contsAux_recurrence hs (ih k (by omega)) (ih (k + 1) (by omega))]
      simp only [srcfNum_add_two, srcfDen_add_two]
      push_cast
      rfl

/-- Exact identification `(srcfGCF b₀ a b).nums n = (srcfNum b₀ a b n : ℝ)`. -/
theorem srcfGCF_nums (b₀ : ℤ) (a : ℕ → ℤ) (b : ℕ → ℕ) (n : ℕ) :
    (srcfGCF b₀ a b).nums n = (srcfNum b₀ a b n : ℝ) := by
  rw [GenContFract.num_eq_conts_a, GenContFract.nth_cont_eq_succ_nth_contAux,
    srcfGCF_contsAux_succ]

/-- Exact identification `(srcfGCF b₀ a b).dens n = (srcfDen a b n : ℝ)`. -/
theorem srcfGCF_dens (b₀ : ℤ) (a : ℕ → ℤ) (b : ℕ → ℕ) (n : ℕ) :
    (srcfGCF b₀ a b).dens n = (srcfDen a b n : ℝ) := by
  rw [GenContFract.den_eq_conts_b, GenContFract.nth_cont_eq_succ_nth_contAux,
    srcfGCF_contsAux_succ]

/-- Exact convergent ratio `(srcfGCF b₀ a b).convs n = (srcfNum b₀ a b n : ℝ) / srcfDen a b n`. -/
theorem srcfGCF_convs (b₀ : ℤ) (a : ℕ → ℤ) (b : ℕ → ℕ) (n : ℕ) :
    (srcfGCF b₀ a b).convs n = (srcfNum b₀ a b n : ℝ) / (srcfDen a b n : ℝ) := by
  rw [GenContFract.conv_eq_num_div_den, srcfGCF_nums, srcfGCF_dens]

/-- **Generalized Euler–Cassini determinant identity** `(\ref{Int7})`:
`p_{n+1} q_n - p_n q_{n+1} = (-1)^n ∏_{k < n + 1} a k` (using `0`-indexed `a`). -/
theorem srcfNum_succ_mul_srcfDen_sub (b₀ : ℤ) (a : ℕ → ℤ) (b : ℕ → ℕ) (n : ℕ) :
    srcfNum b₀ a b (n + 1) * srcfDen a b n - srcfNum b₀ a b n * srcfDen a b (n + 1) =
      (-1 : ℤ) ^ n * ∏ k : Fin (n + 1), a k := by
  induction n with
  | zero => simp; ring
  | succ k ih =>
    rw [srcfNum_add_two, srcfDen_add_two, pow_succ, Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    linear_combination -a (k + 1) * ih

/-- **Determinant identity (`1 ≤ n` form of `(\ref{Int7})`)**:
`p_n q_{n-1} - p_{n-1} q_n = (-1)^{n-1} ∏_{k < n} a k`. -/
theorem srcfNum_mul_srcfDen_pred_sub (b₀ : ℤ) (a : ℕ → ℤ) (b : ℕ → ℕ) {n : ℕ}
    (hn : 1 ≤ n) :
    srcfNum b₀ a b n * srcfDen a b (n - 1) - srcfNum b₀ a b (n - 1) * srcfDen a b n =
      (-1 : ℤ) ^ (n - 1) * ∏ k : Fin n, a k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa using srcfNum_succ_mul_srcfDen_sub b₀ a b m

/-- Coprimality of `p_n` and `q_n` whenever `a k = -1 ∨ a k = 1` for all `k`. -/
theorem isCoprime_srcfNum_srcfDen (b₀ : ℤ) {a : ℕ → ℤ} (ha : ∀ k, a k = -1 ∨ a k = 1)
    (b : ℕ → ℕ) (n : ℕ) :
    IsCoprime (srcfNum b₀ a b n) (srcfDen a b n) := by
  cases n with
  | zero =>
    simp [isCoprime_one_right]
  | succ m =>
    have hdet := srcfNum_succ_mul_srcfDen_sub b₀ a b m
    set u : ℤ := (-1 : ℤ) ^ m * ∏ k : Fin (m + 1), a k
    have hprod : (∏ k : Fin (m + 1), a k) ^ 2 = 1 := by
      rw [← Finset.prod_pow]
      refine Finset.prod_eq_one fun k _ ↦ ?_
      rcases ha k with hk | hk <;> simp [hk]
    have hu : u * u = 1 := by
      calc u * u = ((-1 : ℤ) ^ m * (-1 : ℤ) ^ m) * (∏ k : Fin (m + 1), a k) ^ 2 := by
            dsimp only [u]; ring
        _ = (-1 : ℤ) ^ (2 * m) * 1 := by rw [← pow_add, ← two_mul, hprod]
        _ = ((-1 : ℤ) ^ 2) ^ m * 1 := by rw [pow_mul]
        _ = 1 := by norm_num
    exact ⟨u * srcfDen a b m, -u * srcfNum b₀ a b m, by linear_combination u * hdet + hu⟩

/-- One-step convergent difference for `srcfGCF`:
`convs (k + 1) - convs k = (-1)^k * (∏_{j < k + 1} a j) / (q_k * q_{k+1})`. -/
theorem srcfGCF_convs_succ_sub (b₀ : ℤ) (a : ℕ → ℤ) (b : ℕ → ℕ) {k : ℕ}
    (hk0 : srcfDen a b k ≠ 0) (hk1 : srcfDen a b (k + 1) ≠ 0) :
    (srcfGCF b₀ a b).convs (k + 1) - (srcfGCF b₀ a b).convs k =
      (-1 : ℝ) ^ k * (∏ j : Fin (k + 1), (a j : ℝ)) /
        ((srcfDen a b k : ℝ) * (srcfDen a b (k + 1) : ℝ)) := by
  have hk0' : (srcfDen a b k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk0
  have hk1' : (srcfDen a b (k + 1) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk1
  have hdet : (srcfNum b₀ a b (k + 1) : ℝ) * (srcfDen a b k : ℝ) -
      (srcfNum b₀ a b k : ℝ) * (srcfDen a b (k + 1) : ℝ) =
      (-1 : ℝ) ^ k * (∏ j : Fin (k + 1), (a j : ℝ)) := by
    have hz := srcfNum_succ_mul_srcfDen_sub b₀ a b k
    exact_mod_cast hz
  rw [srcfGCF_convs, srcfGCF_convs, div_sub_div _ _ hk1' hk0']
  congr 1
  · linear_combination hdet
  · ring

/-- **Telescoping convergent series identity** `(\ref{Int8})`:
`p_n / q_n = b₀ + ∑_{k < n} ((-1)^k * ∏_{j < k + 1} a j) / (q_k * q_{k+1})`. -/
theorem srcfGCF_convs_eq_sum (b₀ : ℤ) (a : ℕ → ℤ) (b : ℕ → ℕ) (n : ℕ)
    (hq : ∀ k ≤ n, srcfDen a b k ≠ 0) :
    (srcfGCF b₀ a b).convs n =
      (b₀ : ℝ) + ∑ k ∈ Finset.range n,
        (-1 : ℝ) ^ k * (∏ j : Fin (k + 1), (a j : ℝ)) /
          ((srcfDen a b k : ℝ) * (srcfDen a b (k + 1) : ℝ)) := by
  induction n with
  | zero =>
    rw [srcfGCF_convs]
    simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih (fun k hk ↦ hq k (by omega)),
      ← srcfGCF_convs_succ_sub b₀ a b (hq m (by omega)) (hq (m + 1) le_rfl)]
    ring

/-- Finite convergent tail shift recurrence:
`(srcfGCF b₀ a b).convs (n + 1) = b₀ + a 0 / (srcfGCF (b 0 : ℤ) (shift a) (shift b)).convs n`. -/
theorem srcfGCF_convs_eq_add_inv_tail (b₀ : ℤ) (a : ℕ → ℤ) (b : ℕ → ℕ) (n : ℕ)
    (hq1 : srcfDen a b (n + 1) ≠ 0)
    (hq_tail : srcfDen (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)) n ≠ 0) :
    (srcfGCF b₀ a b).convs (n + 1) =
      (b₀ : ℝ) + (a 0 : ℝ) /
        (srcfGCF (b 0 : ℤ) (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1))).convs n := by
  have h1 : (srcfDen a b (n + 1) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hq1
  have h2 : (srcfDen (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)) n : ℝ) ≠ 0 :=
    Int.cast_ne_zero.mpr hq_tail
  rw [srcfGCF_convs, srcfGCF_convs, srcfNum_shift_eq_srcfDen, srcfNum_eq_add b₀ a b (n + 1),
    srcfNum_zero_succ a b n]
  push_cast
  field_simp

end Papers.arxiv_2202_10738
