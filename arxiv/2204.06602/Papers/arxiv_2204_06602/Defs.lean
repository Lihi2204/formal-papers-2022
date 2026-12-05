module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasiliki Bitsouni, Nikolaos Gialelis,
   Dan-Stefan Marinescu, "An inequality for completely monotone functions", arXiv:2204.06602,
   https://arxiv.org/abs/2204.06602. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.HermiteGenocchi.DividedDifference
public import Mathlib.Data.EReal.Basic
public import TauCeti.Analysis.CompletelyMonotone.Basic
public import TauCeti.Analysis.CompletelyMonotone.Bernstein.Basic

import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Definitions and Canonical Bridges for Complete Monotonicity on `(0, ∞)`

This module formalizes Definition 1 of Bitsouni, Gialelis, and Marinescu (`arXiv:2204.06602v1`),
defining completely increasing, completely decreasing, and completely monotone functions (together
with their strict variants) on `(0, ∞)`, bridging them to `TauCeti.IsCompletelyMonotoneOnIoi` and
`TauCeti.IsBernsteinFunction`, introducing the alternating-sign divided-difference sum
`altDividedDiffSum` and its relation to `Lagrange.dividedDiff`, and defining extended-real
(`EReal`) endpoint limits at `0` and `∞`.

## Main declarations

* `Papers.arxiv_2204_06602.IsCompletelyIncreasingOnIoi`,
  `Papers.arxiv_2204_06602.IsStrictlyCompletelyIncreasingOnIoi`: completely increasing and
  strictly completely increasing functions on `(0, ∞)`.
* `Papers.arxiv_2204_06602.IsCompletelyDecreasingOnIoi`,
  `Papers.arxiv_2204_06602.IsStrictlyCompletelyDecreasingOnIoi`: completely decreasing and
  strictly completely decreasing functions on `(0, ∞)`.
* `Papers.arxiv_2204_06602.IsCompletelyMonotonePaper`,
  `Papers.arxiv_2204_06602.IsStrictlyCompletelyMonotonePaper`: unified complete monotonicity
  predicates from Definition 1(2).
* `Papers.arxiv_2204_06602.isCompletelyDecreasingOnIoi_iff_tauCeti`: equivalence with
  `TauCeti.IsCompletelyMonotoneOnIoi`.
* `Papers.arxiv_2204_06602.altDividedDiffSum`,
  `Papers.arxiv_2204_06602.altDividedDiffSum_eq_neg_one_pow_mul_dividedDiff`: the divided
  difference sum with denominators `∏ j ≠ i, (x j - x i)` and its sign-factor identity with
  `Lagrange.dividedDiff`.
* `Papers.arxiv_2204_06602.derivZeroLim`, `Papers.arxiv_2204_06602.derivTopLim`,
  `Papers.arxiv_2204_06602.derivExtVal`: extended-real endpoint limits `f^{(k)}(0)` and
  `f^{(k)}(∞)` in `EReal`.

## Source correspondence

* `BG2022_arXiv.tex` (Section 2, *Preliminaries*):
  - Definition 1(1)–(2): `IsCompletelyIncreasingOnIoi`,
    `IsStrictlyCompletelyIncreasingOnIoi`, `IsCompletelyDecreasingOnIoi`,
    `IsStrictlyCompletelyDecreasingOnIoi`, `IsCompletelyMonotonePaper`,
    `IsStrictlyCompletelyMonotonePaper`.
  - Eq. (2) endpoint notation: `derivZeroLim`, `derivTopLim`, `derivExtVal`.
  - Eq. (3) sum notation: `altDividedDiffSum`.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace Papers.arxiv_2204_06602

/-! ### Complete monotonicity definitions -/

/-- A function `f : ℝ → ℝ` is **completely increasing** on `(0, ∞)` (Definition 1(1), )
if it is `C^∞` and nonnegative on `(0, ∞)` and satisfies `(-1)^n f^{(n)}(x) ≤ 0` for all `n ≥ 1`
and `x > 0`. -/
@[expose] def IsCompletelyIncreasingOnIoi (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ f (Ioi 0) ∧ (∀ x ∈ Ioi (0 : ℝ), 0 ≤ f x) ∧
    ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Ioi (0 : ℝ), (-1 : ℝ) ^ n * iteratedDeriv n f x ≤ 0

/-- Definitional unfolding of `IsCompletelyIncreasingOnIoi`. -/
@[simp, grind =]
theorem isCompletelyIncreasingOnIoi_iff {f : ℝ → ℝ} :
    IsCompletelyIncreasingOnIoi f ↔
      ContDiffOn ℝ ∞ f (Ioi 0) ∧ (∀ x ∈ Ioi (0 : ℝ), 0 ≤ f x) ∧
        ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Ioi (0 : ℝ), (-1 : ℝ) ^ n * iteratedDeriv n f x ≤ 0 :=
  Iff.rfl

/-- A function `f : ℝ → ℝ` is **strictly completely increasing** on `(0, ∞)` (Definition 1(1),
) if it is `C^∞` and nonnegative on `(0, ∞)` and satisfies
`(-1)^n f^{(n)}(x) < 0` for all `n ≥ 1` and `x > 0`. -/
@[expose] def IsStrictlyCompletelyIncreasingOnIoi (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ f (Ioi 0) ∧ (∀ x ∈ Ioi (0 : ℝ), 0 ≤ f x) ∧
    ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Ioi (0 : ℝ), (-1 : ℝ) ^ n * iteratedDeriv n f x < 0

/-- Definitional unfolding of `IsStrictlyCompletelyIncreasingOnIoi`. -/
@[simp, grind =]
theorem isStrictlyCompletelyIncreasingOnIoi_iff {f : ℝ → ℝ} :
    IsStrictlyCompletelyIncreasingOnIoi f ↔
      ContDiffOn ℝ ∞ f (Ioi 0) ∧ (∀ x ∈ Ioi (0 : ℝ), 0 ≤ f x) ∧
        ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Ioi (0 : ℝ), (-1 : ℝ) ^ n * iteratedDeriv n f x < 0 :=
  Iff.rfl

/-- Every strictly completely increasing function is completely increasing. -/
theorem IsStrictlyCompletelyIncreasingOnIoi.isCompletelyIncreasingOnIoi {f : ℝ → ℝ}
    (hf : IsStrictlyCompletelyIncreasingOnIoi f) : IsCompletelyIncreasingOnIoi f :=
  ⟨hf.1, hf.2.1, fun n hn x hx ↦ (hf.2.2 n hn x hx).le⟩

/-- A function `f : ℝ → ℝ` is **completely decreasing** on `(0, ∞)` (Definition 1(1), )
if it is `C^∞` and nonnegative on `(0, ∞)` and satisfies `0 ≤ (-1)^n f^{(n)}(x)` for all `n ≥ 1`
and `x > 0`. -/
@[expose] def IsCompletelyDecreasingOnIoi (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ f (Ioi 0) ∧ (∀ x ∈ Ioi (0 : ℝ), 0 ≤ f x) ∧
    ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Ioi (0 : ℝ), 0 ≤ (-1 : ℝ) ^ n * iteratedDeriv n f x

/-- Definitional unfolding of `IsCompletelyDecreasingOnIoi`. -/
@[simp, grind =]
theorem isCompletelyDecreasingOnIoi_iff {f : ℝ → ℝ} :
    IsCompletelyDecreasingOnIoi f ↔
      ContDiffOn ℝ ∞ f (Ioi 0) ∧ (∀ x ∈ Ioi (0 : ℝ), 0 ≤ f x) ∧
        ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Ioi (0 : ℝ), 0 ≤ (-1 : ℝ) ^ n * iteratedDeriv n f x :=
  Iff.rfl

/-- A function `f : ℝ → ℝ` is **strictly completely decreasing** on `(0, ∞)` (Definition 1(1),
) if it is `C^∞` and nonnegative on `(0, ∞)` and satisfies
`0 < (-1)^n f^{(n)}(x)` for all `n ≥ 1` and `x > 0`. -/
@[expose] def IsStrictlyCompletelyDecreasingOnIoi (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ f (Ioi 0) ∧ (∀ x ∈ Ioi (0 : ℝ), 0 ≤ f x) ∧
    ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Ioi (0 : ℝ), 0 < (-1 : ℝ) ^ n * iteratedDeriv n f x

/-- Definitional unfolding of `IsStrictlyCompletelyDecreasingOnIoi`. -/
@[simp, grind =]
theorem isStrictlyCompletelyDecreasingOnIoi_iff {f : ℝ → ℝ} :
    IsStrictlyCompletelyDecreasingOnIoi f ↔
      ContDiffOn ℝ ∞ f (Ioi 0) ∧ (∀ x ∈ Ioi (0 : ℝ), 0 ≤ f x) ∧
        ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Ioi (0 : ℝ), 0 < (-1 : ℝ) ^ n * iteratedDeriv n f x :=
  Iff.rfl

/-- Every strictly completely decreasing function is completely decreasing. -/
theorem IsStrictlyCompletelyDecreasingOnIoi.isCompletelyDecreasingOnIoi {f : ℝ → ℝ}
    (hf : IsStrictlyCompletelyDecreasingOnIoi f) : IsCompletelyDecreasingOnIoi f :=
  ⟨hf.1, hf.2.1, fun n hn x hx ↦ (hf.2.2 n hn x hx).le⟩

/-- A function `f : ℝ → ℝ` is **completely monotone** in the sense of Definition 1(2) if it is
either completely increasing or completely decreasing on `(0, ∞)`. -/
@[expose] def IsCompletelyMonotonePaper (f : ℝ → ℝ) : Prop :=
  IsCompletelyIncreasingOnIoi f ∨ IsCompletelyDecreasingOnIoi f

/-- Definitional unfolding of `IsCompletelyMonotonePaper`. -/
@[simp, grind =]
theorem isCompletelyMonotonePaper_iff {f : ℝ → ℝ} :
    IsCompletelyMonotonePaper f ↔
      IsCompletelyIncreasingOnIoi f ∨ IsCompletelyDecreasingOnIoi f :=
  Iff.rfl

/-- A function `f : ℝ → ℝ` is **strictly completely monotone** in the sense of Definition 1(2)
if it is either strictly completely increasing or strictly completely decreasing
on `(0, ∞)`. -/
@[expose] def IsStrictlyCompletelyMonotonePaper (f : ℝ → ℝ) : Prop :=
  IsStrictlyCompletelyIncreasingOnIoi f ∨ IsStrictlyCompletelyDecreasingOnIoi f

/-- Definitional unfolding of `IsStrictlyCompletelyMonotonePaper`. -/
@[simp, grind =]
theorem isStrictlyCompletelyMonotonePaper_iff {f : ℝ → ℝ} :
    IsStrictlyCompletelyMonotonePaper f ↔
      IsStrictlyCompletelyIncreasingOnIoi f ∨
        IsStrictlyCompletelyDecreasingOnIoi f :=
  Iff.rfl

/-- Every strictly completely monotone function is completely monotone. -/
theorem IsStrictlyCompletelyMonotonePaper.isCompletelyMonotonePaper {f : ℝ → ℝ}
    (hf : IsStrictlyCompletelyMonotonePaper f) : IsCompletelyMonotonePaper f :=
  hf.imp (fun h ↦ h.isCompletelyIncreasingOnIoi) (fun h ↦ h.isCompletelyDecreasingOnIoi)

/-! ### Bridges to canonical `TauCeti` predicates -/

/-- Completely decreasing functions on `(0, ∞)` coincide with
`TauCeti.IsCompletelyMonotoneOnIoi`. -/
theorem isCompletelyDecreasingOnIoi_iff_tauCeti {f : ℝ → ℝ} :
    IsCompletelyDecreasingOnIoi f ↔ TauCeti.IsCompletelyMonotoneOnIoi f := by
  rw [isCompletelyDecreasingOnIoi_iff]
  constructor
  · rintro ⟨hcd, h0, hpos⟩
    refine ⟨hcd, fun n t ht ↦ ?_⟩
    rcases n with _ | n
    · simpa using h0 t ht
    · exact hpos (n + 1) (Nat.succ_pos n) t ht
  · intro hf
    exact ⟨hf.contDiffOn, fun t ht ↦ hf.nonneg ht,
      fun n _ t ht ↦ hf.neg_one_pow_mul_iteratedDeriv_nonneg n ht⟩

/-- A Bernstein function (`TauCeti.IsBernsteinFunction`) is completely increasing on `(0, ∞)`. -/
theorem isCompletelyIncreasingOnIoi_of_isBernsteinFunction {f : ℝ → ℝ}
    (hf : TauCeti.IsBernsteinFunction f) : IsCompletelyIncreasingOnIoi f := by
  refine ⟨hf.contDiffOn, fun x hx ↦ hf.nonneg hx.le, fun n hn x hx ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have hderiv := hf.deriv_isCompletelyMonotoneOnIoi.neg_one_pow_mul_iteratedDeriv_nonneg m hx
  rw [iteratedDeriv_succ', pow_succ', mul_assoc]
  linarith

/-! ### Alternating-sign divided difference sum -/

/-- The divided-difference sum with reversed difference denominators
`∑ i : Fin n, f (x i) / ∏ j ∈ Finset.univ.erase i, (x j - x i)` in eq.. -/
@[expose] noncomputable def altDividedDiffSum {n : ℕ} (x : Fin n → ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑ i : Fin n, f (x i) / ∏ j ∈ Finset.univ.erase i, (x j - x i)

/-- Unapplied definitional unfolding of `altDividedDiffSum`. -/
theorem altDividedDiffSum_def {n : ℕ} :
    altDividedDiffSum (n := n) =
      fun x f ↦ ∑ i : Fin n, f (x i) / ∏ j ∈ Finset.univ.erase i, (x j - x i) :=
  rfl

/-- Pointwise evaluation of `altDividedDiffSum`. -/
@[simp, grind =]
theorem altDividedDiffSum_apply {n : ℕ} (x : Fin n → ℝ) (f : ℝ → ℝ) :
    altDividedDiffSum x f = ∑ i : Fin n, f (x i) / ∏ j ∈ Finset.univ.erase i, (x j - x i) :=
  rfl

/-- Bridge relating `altDividedDiffSum` to canonical `Lagrange.dividedDiff`:
`altDividedDiffSum x f = (-1)^(n - 1) * Lagrange.dividedDiff x f`. -/
theorem altDividedDiffSum_eq_neg_one_pow_mul_dividedDiff {n : ℕ}
    (x : Fin n → ℝ) (f : ℝ → ℝ) :
    altDividedDiffSum x f = (-1 : ℝ) ^ (n - 1) * Lagrange.dividedDiff x f := by
  rw [altDividedDiffSum_apply, Lagrange.dividedDiff_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcard : (Finset.univ.erase i : Finset (Fin n)).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have hprod : ∏ j ∈ Finset.univ.erase i, (x j - x i) =
      (-1 : ℝ) ^ (n - 1) * ∏ j ∈ Finset.univ.erase i, (x i - x j) := by
    calc ∏ j ∈ Finset.univ.erase i, (x j - x i)
        = ∏ j ∈ Finset.univ.erase i, (-1 : ℝ) * (x i - x j) :=
          Finset.prod_congr rfl fun j _ ↦ by ring
      _ = (∏ _ ∈ Finset.univ.erase i, (-1 : ℝ)) * ∏ j ∈ Finset.univ.erase i, (x i - x j) :=
          Finset.prod_mul_distrib
      _ = (-1 : ℝ) ^ (n - 1) * ∏ j ∈ Finset.univ.erase i, (x i - x j) := by
          rw [Finset.prod_const, hcard]
  have hsign_sq : (-1 : ℝ) ^ (n - 1) * (-1 : ℝ) ^ (n - 1) = 1 := by
    rw [← mul_pow]; norm_num
  have hsign_ne : (-1 : ℝ) ^ (n - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hinv : ((-1 : ℝ) ^ (n - 1))⁻¹ = (-1 : ℝ) ^ (n - 1) := by
    calc ((-1 : ℝ) ^ (n - 1))⁻¹
        = ((-1 : ℝ) ^ (n - 1))⁻¹ * ((-1 : ℝ) ^ (n - 1) * (-1 : ℝ) ^ (n - 1)) := by
          rw [hsign_sq, mul_one]
      _ = (-1 : ℝ) ^ (n - 1) := by
          rw [← mul_assoc, inv_mul_cancel₀ hsign_ne, one_mul]
  rw [hprod, div_eq_mul_inv, mul_inv, hinv, Finset.prod_inv_distrib]
  ring

/-! ### Extended-real endpoint limits at `0` and `∞` -/

/-- The right-hand limit `f^{(k)}(0) := lim_{x → 0^+} f^{(k)}(x)` in `EReal`
(`\overline{\mathbb{R}}`). -/
@[expose] noncomputable def derivZeroLim (k : ℕ) (f : ℝ → ℝ) : EReal :=
  limUnder (𝓝[>] (0 : ℝ)) (fun x ↦ Real.toEReal (iteratedDeriv k f x))

/-- Unapplied definitional unfolding of `derivZeroLim`. -/
theorem derivZeroLim_def (k : ℕ) :
    derivZeroLim k =
      fun f ↦ limUnder (𝓝[>] (0 : ℝ)) (fun x ↦ Real.toEReal (iteratedDeriv k f x)) :=
  rfl

/-- The limit at infinity `f^{(k)}(∞) := lim_{x → ∞} f^{(k)}(x)` in `EReal`
(`\overline{\mathbb{R}}`). -/
@[expose] noncomputable def derivTopLim (k : ℕ) (f : ℝ → ℝ) : EReal :=
  limUnder atTop (fun x ↦ Real.toEReal (iteratedDeriv k f x))

/-- Unapplied definitional unfolding of `derivTopLim`. -/
theorem derivTopLim_def (k : ℕ) :
    derivTopLim k = fun f ↦ limUnder atTop (fun x ↦ Real.toEReal (iteratedDeriv k f x)) :=
  rfl

/-- Evaluation of `f^{(k)}` on `[0, ∞]` in `EReal`: equals `derivZeroLim k f` at `0`,
`Real.toEReal (iteratedDeriv k f t.toReal)` on `(0, ∞)`, and `derivTopLim k f` at `⊤`. -/
@[expose] noncomputable def derivExtVal (k : ℕ) (f : ℝ → ℝ) (t : EReal) : EReal :=
  if t ≤ 0 then derivZeroLim k f
  else if t = ⊤ then derivTopLim k f
  else Real.toEReal (iteratedDeriv k f t.toReal)

/-- At `t = 0`, `derivExtVal k f 0 = derivZeroLim k f`. -/
@[simp]
theorem derivExtVal_zero (k : ℕ) (f : ℝ → ℝ) : derivExtVal k f 0 = derivZeroLim k f := by
  simp [derivExtVal]

/-- At `t = ⊤`, `derivExtVal k f ⊤ = derivTopLim k f`. -/
@[simp]
theorem derivExtVal_top (k : ℕ) (f : ℝ → ℝ) : derivExtVal k f ⊤ = derivTopLim k f := by
  simp [derivExtVal]

/-- For positive `r > 0`, `derivExtVal k f (r : EReal) = Real.toEReal (iteratedDeriv k f r)`. -/
@[simp]
theorem derivExtVal_coe_of_pos (k : ℕ) (f : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    derivExtVal k f (r : EReal) = Real.toEReal (iteratedDeriv k f r) := by
  have h0 : ¬ ((r : EReal) ≤ 0) := not_le.mpr (EReal.coe_pos.mpr hr)
  have htop : (r : EReal) ≠ ⊤ := EReal.coe_ne_top r
  simp [derivExtVal, h0, htop]

end Papers.arxiv_2204_06602
