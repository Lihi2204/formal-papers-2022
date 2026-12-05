module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauricio Achigar, "Abstract entropy and
   expansiveness", arXiv:2203.10394, https://arxiv.org/abs/2203.10394, DOI:
   https://doi.org/10.1016/j.bulsci.2026.103933. Original paper copyright (c) 2027 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog

import Mathlib.Analysis.Subadditive
import Mathlib.Order.Filter.ENNReal
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Extended Nonnegative Arithmetic and Subadditive Limits

Extended arithmetic on `[0, ∞]` (`ℝ≥0∞`) and `[0, ∞]`-valued cardinalities (`ℕ∞`), Fekete
subadditive convergence, `extLogSumExp` comparison estimates, and `Filter.limsup`/`Filter.liminf`
scaling, shift, and subsequence helpers.

## Main declarations

All declarations live in `namespace Papers.arxiv_2203_10394`:

- Extended multiplication (`0 · ⊤ = ⊤`): `extMul`, `extMul_def`, `extMul_top`, `top_extMul`,
  `zero_extMul`, `zero_extMul_of_ne_top`, `zero_extMul_top`, `extMul_zero`,
  `extMul_zero_of_ne_top`, `extMul_of_ne_top`, `extMul_of_ne_zero`, `extMul_comm`,
  `extMul_assoc`, `extMul_one`, `one_extMul`, `mul_le_extMul`, `extMul_mono`, `extMul_add`,
  `add_extMul`, `natCast_extMul`, `extMul_natCast`, `natCast_extMul_natCast`,
  `extMul_eq_top_iff`, `extMul_zero_of_two_mul_eq`.
- Extended logarithm (`extLog 0 = 0`, `extLog ⊤ = ⊤`): `extLog`, `extLog_def`, `extLog_zero`,
  `extLog_one`, `extLog_top`, `extLog_coe_nat`, `extLog_monotone`, `extLog_le_extLog`,
  `extLog_pos_iff`, `extLog_eq_zero_iff`, `extLog_eq_top_iff`, `extLog_lt_top_iff`,
  `extLog_mul_le`, `extLog_mul_eq_add`, `extLog_pow`, `coe_extLog_of_one_le`.
- Log-sum-exp coupling: `extLogSumExp`, `extLogSumExp_def`, `extLogSumExp_top_left`,
  `extLogSumExp_top_right`, `extLogSumExp_of_ne_top`, `extLogSumExp_comm`,
  `extLogSumExp_eq_top_iff`, `extLogSumExp_monotone`, `extLogSumExp_subadditive`,
  `max_le_extLogSumExp`, `extLogSumExp_le_max_add_log_two`, `extLog_add_le_extLogSumExp`,
  `tendsto_div_extLogSumExp`.
- Fekete convergence and `Filter.limsup`/`liminf` helpers:
  `tendsto_div_of_subadditive_of_monotone`,
  `limsup_div_nat_eq_iInf_of_subadditive_of_monotone`,
  `liminf_div_nat_eq_limsup_of_subadditive_of_monotone`,
  `tendsto_div_eq_limsup_of_subadditive_of_monotone`, `limsup_add_le`, `limsup_finset_sum_le`,
  `limsup_div_nat_mul_le`, `limsup_div_nat_mul_right_le`, `le_liminf_div_nat_mul`,
  `tendsto_div_nat_mul`, `tendsto_div_nat_mul_right`, `limsup_div_nat_add`,
  `limsup_div_nat_add_right`, `liminf_div_nat_add`, `tendsto_div_two_mul_add_one`.

## Source correspondence

Formalizes Achigar, *Abstract entropy and expansiveness* (`arXiv:2203.10394`):
 (L305–306), , ,
, , ,
, , .

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function
open scoped ENNReal Topology

namespace Papers.arxiv_2203_10394

section ExtMul

/-- Extended nonnegative multiplication on `ℝ≥0∞` with `a · ⊤ = ⊤` (in particular `0 · ⊤ = ⊤`). -/
noncomputable def extMul (a b : ℝ≥0∞) : ℝ≥0∞ := if a = ⊤ ∨ b = ⊤ then ⊤ else a * b

/-- Definitional unfolding of `extMul`. -/
theorem extMul_def (a b : ℝ≥0∞) : extMul a b = if a = ⊤ ∨ b = ⊤ then ⊤ else a * b := rfl

@[simp, grind =] theorem extMul_top (a : ℝ≥0∞) : extMul a ⊤ = ⊤ := by simp [extMul]
@[simp, grind =] theorem top_extMul (a : ℝ≥0∞) : extMul ⊤ a = ⊤ := by simp [extMul]

/-- Evaluating `extMul` with left factor `0`. -/
theorem zero_extMul (b : ℝ≥0∞) : extMul 0 b = if b = ⊤ then ⊤ else 0 := by
  by_cases hb : b = ⊤ <;> simp [extMul, hb]

@[simp, grind =] theorem zero_extMul_of_ne_top {b : ℝ≥0∞} (hb : b ≠ ⊤) : extMul 0 b = 0 := by
  simp [extMul, hb]
/-- The extended product `0 · ⊤` evaluates to `⊤`. -/
theorem zero_extMul_top : extMul 0 ⊤ = ⊤ := extMul_top 0
/-- Evaluating `extMul` with right factor `0`. -/
theorem extMul_zero (a : ℝ≥0∞) : extMul a 0 = if a = ⊤ then ⊤ else 0 := by
  by_cases ha : a = ⊤ <;> simp [extMul, ha]
@[simp, grind =] theorem extMul_zero_of_ne_top {a : ℝ≥0∞} (ha : a ≠ ⊤) : extMul a 0 = 0 := by
  simp [extMul, ha]
/-- For finite operands, `extMul` coincides with standard multiplication on `ℝ≥0∞`. -/
theorem extMul_of_ne_top {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) : extMul a b = a * b :=
  ite_eq_right (not_or.mpr ⟨ha, hb⟩)
/-- For nonzero operands, `extMul` coincides with standard multiplication on `ℝ≥0∞`. -/
theorem extMul_of_ne_zero {a b : ℝ≥0∞} (ha : a ≠ 0) (hb : b ≠ 0) : extMul a b = a * b := by
  rcases eq_or_ne a ⊤ with rfl | ha_top; · simp [hb]
  rcases eq_or_ne b ⊤ with rfl | hb_top; · simp [ha]
  exact extMul_of_ne_top ha_top hb_top
/-- Commutativity of `extMul`. -/
theorem extMul_comm (a b : ℝ≥0∞) : extMul a b = extMul b a := by
  simp only [extMul, or_comm, mul_comm]
/-- Associativity of `extMul`. -/
theorem extMul_assoc (a b c : ℝ≥0∞) : extMul (extMul a b) c = extMul a (extMul b c) := by
  rcases eq_or_ne a ⊤ with rfl | ha; · simp
  rcases eq_or_ne b ⊤ with rfl | hb; · simp
  rcases eq_or_ne c ⊤ with rfl | hc; · simp
  simp [extMul_of_ne_top, ha, hb, hc, ENNReal.mul_ne_top, mul_assoc]
@[simp, grind =] theorem extMul_one (a : ℝ≥0∞) : extMul a 1 = a := by
  rcases eq_or_ne a ⊤ with rfl | ha <;> [simp; simp [extMul_of_ne_top, ha]]
@[simp, grind =] theorem one_extMul (a : ℝ≥0∞) : extMul 1 a = a := by rw [extMul_comm, extMul_one]
/-- Standard multiplication on `ℝ≥0∞` is bounded above by `extMul`. -/
theorem mul_le_extMul (a b : ℝ≥0∞) : a * b ≤ extMul a b := by
  by_cases h : a = ⊤ ∨ b = ⊤ <;> simp [extMul, h]
/-- Monotonicity of `extMul` in both arguments. -/
@[gcongr] theorem extMul_mono {a₁ a₂ b₁ b₂ : ℝ≥0∞} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    extMul a₁ b₁ ≤ extMul a₂ b₂ := by
  rcases eq_or_ne a₂ ⊤ with rfl | ha₂; · simp
  rcases eq_or_ne b₂ ⊤ with rfl | hb₂; · simp
  simpa [extMul_of_ne_top, ne_top_of_le_ne_top ha₂ ha, ne_top_of_le_ne_top hb₂ hb, ha₂, hb₂]
    using mul_le_mul' ha hb
/-- Left distributivity of `extMul` over addition. -/
theorem extMul_add (a b c : ℝ≥0∞) : extMul a (b + c) = extMul a b + extMul a c := by
  rcases eq_or_ne a ⊤ with rfl | ha; · simp
  rcases eq_or_ne b ⊤ with rfl | hb; · simp
  rcases eq_or_ne c ⊤ with rfl | hc; · simp
  simp [extMul_of_ne_top, ha, hb, hc, ENNReal.add_ne_top.mpr ⟨hb, hc⟩, mul_add]
/-- Right distributivity of `extMul` over addition. -/
theorem add_extMul (a b c : ℝ≥0∞) : extMul (a + b) c = extMul a c + extMul b c := by
  simp only [extMul_comm _ c, extMul_add]
/-- Multiplication on the left by a positive natural number agrees with `extMul`. -/
theorem natCast_extMul {n : ℕ} (hn : n ≠ 0) (a : ℝ≥0∞) : extMul (n : ℝ≥0∞) a = n * a := by
  rcases eq_or_ne a ⊤ with rfl | ha
  · simp [Nat.cast_ne_zero.mpr hn]
  · exact extMul_of_ne_top (ENNReal.natCast_ne_top n) ha
/-- Multiplication on the right by a positive natural number agrees with `extMul`. -/
theorem extMul_natCast {n : ℕ} (hn : n ≠ 0) (a : ℝ≥0∞) : extMul a (n : ℝ≥0∞) = a * n := by
  rw [extMul_comm, natCast_extMul hn, mul_comm]
/-- On natural numbers, `extMul` agrees with cast multiplication. -/
theorem natCast_extMul_natCast (m n : ℕ) :
    extMul (m : ℝ≥0∞) (n : ℝ≥0∞) = ((m * n : ℕ) : ℝ≥0∞) := by
  rw [extMul_of_ne_top (ENNReal.natCast_ne_top m) (ENNReal.natCast_ne_top n), Nat.cast_mul]
@[simp, grind =] theorem extMul_eq_top_iff {a b : ℝ≥0∞} : extMul a b = ⊤ ↔ a = ⊤ ∨ b = ⊤ := by
  by_cases h : a = ⊤ ∨ b = ⊤ <;> [simp [extMul, h]; skip]
  have ha : a ≠ ⊤ := fun ha ↦ h (Or.inl ha)
  have hb : b ≠ ⊤ := fun hb ↦ h (Or.inr hb)
  simp [extMul_of_ne_top ha hb, ENNReal.mul_ne_top ha hb, ha, hb]
/-- If `2 * a = a` in `ℝ≥0∞`, then `a = 0` or `a = ⊤`, so `extMul 0 a = a`. -/
theorem extMul_zero_of_two_mul_eq {a : ℝ≥0∞} (h : 2 * a = a) : extMul 0 a = a := by
  rcases eq_or_ne a ⊤ with rfl | ha; · simp
  have ha0 : a = 0 := (ENNReal.add_left_inj ha).mp (by simpa [two_mul] using h)
  subst ha0; simp

end ExtMul

section ExtLog

/-- Extended natural logarithm `ℕ∞ → ℝ≥0∞` with `extLog 0 = 0`, `extLog 1 = 0`, `extLog ⊤ = ⊤`. -/
noncomputable def extLog (n : ℕ∞) : ℝ≥0∞ := (ENNReal.log n.toENNReal).toENNReal

/-- Definitional unfolding of `extLog`. -/
theorem extLog_def (n : ℕ∞) : extLog n = (ENNReal.log n.toENNReal).toENNReal := rfl

@[simp, grind =] theorem extLog_zero : extLog 0 = 0 := by simp [extLog]
@[simp, grind =] theorem extLog_one : extLog 1 = 0 := by simp [extLog]
@[simp, grind =] theorem extLog_top : extLog ⊤ = ⊤ := by simp [extLog]

/-- On finite natural numbers, `extLog (n : ℕ∞)` equals `ENNReal.ofReal (Real.log n)`. -/
theorem extLog_coe_nat (n : ℕ) : extLog (n : ℕ∞) = ENNReal.ofReal (Real.log n) := by
  rcases eq_or_ne n 0 with rfl | hn; · simp
  rw [extLog, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast,
    ENNReal.log_ofReal_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)), EReal.real_coe_toENNReal]

/-- Monotonicity of `extLog`. -/
theorem extLog_monotone : Monotone extLog :=
  fun _ _ h ↦ EReal.toENNReal_le_toENNReal (ENNReal.log_monotone (ENat.toENNReal_mono h))
/-- Monotonicity of `extLog` in `gcongr`-friendly form. -/
@[gcongr] theorem extLog_le_extLog {m n : ℕ∞} (h : m ≤ n) : extLog m ≤ extLog n := extLog_monotone h
/-- Characterization of positivity of `extLog n`. -/
theorem extLog_pos_iff {n : ℕ∞} : 0 < extLog n ↔ 2 ≤ n := by
  rw [extLog, EReal.toENNReal_pos_iff, ENNReal.zero_lt_log_iff, ← ENat.toENNReal_one,
    ENat.toENNReal_lt]
  cases n <;> [simp; norm_cast]
@[simp, grind =] theorem extLog_eq_zero_iff {n : ℕ∞} : extLog n = 0 ↔ n ≤ 1 := by
  rw [← not_iff_not, ← ne_eq, ← pos_iff_ne_zero, extLog_pos_iff]
  cases n <;> [simp; (norm_cast; omega)]
@[simp, grind =] theorem extLog_eq_top_iff {n : ℕ∞} : extLog n = ⊤ ↔ n = ⊤ := by simp [extLog]
/-- Finiteness characterization for `extLog n`. -/
theorem extLog_lt_top_iff {n : ℕ∞} : extLog n < ⊤ ↔ n < ⊤ := by simp [lt_top_iff_ne_top]
/-- Additivity of `extLog` on factors `m ≥ 1` and `n ≥ 1`. -/
theorem extLog_mul_eq_add {m n : ℕ∞} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    extLog (m * n) = extLog m + extLog n := by
  have hm0 : m ≠ 0 := (zero_lt_one.trans_le hm).ne'
  have hn0 : n ≠ 0 := (zero_lt_one.trans_le hn).ne'
  cases m with
  | top => simp [ENat.top_mul hn0]
  | coe a => cases n with
    | top => simp [ENat.mul_top hm0]
    | coe b =>
      have ha1 : 1 ≤ a := by exact_mod_cast hm
      have hb1 : 1 ≤ b := by exact_mod_cast hn
      rw [← ENat.natCast_mul, extLog_coe_nat, extLog_coe_nat, extLog_coe_nat, Nat.cast_mul,
        Real.log_mul (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega)),
        ENNReal.ofReal_add (Real.log_nonneg (by exact_mod_cast ha1))
          (Real.log_nonneg (by exact_mod_cast hb1))]
/-- Subadditivity of `extLog` under multiplication on all of `ℕ∞`. -/
theorem extLog_mul_le (m n : ℕ∞) : extLog (m * n) ≤ extLog m + extLog n := by
  rcases eq_or_ne m 0 with rfl | hm; · simp
  rcases eq_or_ne n 0 with rfl | hn; · simp
  exact (extLog_mul_eq_add (Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hm))
    (Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hn))).le
/-- Power rule for `extLog`. -/
theorem extLog_pow (m : ℕ∞) (k : ℕ) : extLog (m ^ k) = (k : ℝ≥0∞) * extLog m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases eq_or_ne m 0 with rfl | hm; · simp
    have hm1 : 1 ≤ m := Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hm)
    rw [pow_succ, extLog_mul_eq_add (one_le_pow₀ hm1) hm1, ih, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul]
/-- Embedding `extLog n` into `EReal` recovers `ENNReal.log n.toENNReal` when `1 ≤ n`. -/
theorem coe_extLog_of_one_le {n : ℕ∞} (hn : 1 ≤ n) :
    (extLog n : EReal) = ENNReal.log n.toENNReal :=
  EReal.coe_toENNReal (ENNReal.zero_le_log_iff.mpr (by exact_mod_cast hn))

end ExtLog

section ExtLogSumExp

/-- Extended log-sum-exp pairing `extLogSumExp a b = log (exp a + exp b)` on `ℝ≥0∞`. -/
noncomputable def extLogSumExp (a b : ℝ≥0∞) : ℝ≥0∞ :=
  if a = ⊤ ∨ b = ⊤ then ⊤ else ENNReal.ofReal (Real.log (Real.exp a.toReal + Real.exp b.toReal))

/-- Definitional unfolding of `extLogSumExp`. -/
theorem extLogSumExp_def (a b : ℝ≥0∞) : extLogSumExp a b = if a = ⊤ ∨ b = ⊤ then ⊤
    else ENNReal.ofReal (Real.log (Real.exp a.toReal + Real.exp b.toReal)) := rfl

@[simp, grind =]
theorem extLogSumExp_top_left (b : ℝ≥0∞) : extLogSumExp ⊤ b = ⊤ := by simp [extLogSumExp]

@[simp, grind =]
theorem extLogSumExp_top_right (a : ℝ≥0∞) : extLogSumExp a ⊤ = ⊤ := by simp [extLogSumExp]

/-- Formula for `extLogSumExp` on finite operands. -/
theorem extLogSumExp_of_ne_top {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) :
    extLogSumExp a b = ENNReal.ofReal (Real.log (Real.exp a.toReal + Real.exp b.toReal)) :=
  ite_eq_right (not_or.mpr ⟨ha, hb⟩)

/-- Symmetry of `extLogSumExp`. -/
theorem extLogSumExp_comm (a b : ℝ≥0∞) : extLogSumExp a b = extLogSumExp b a := by
  simp only [extLogSumExp, or_comm, add_comm]

@[simp, grind =]
theorem extLogSumExp_eq_top_iff {a b : ℝ≥0∞} : extLogSumExp a b = ⊤ ↔ a = ⊤ ∨ b = ⊤ := by
  by_cases h : a = ⊤ ∨ b = ⊤ <;> [simp [extLogSumExp, h]; skip]
  have ha : a ≠ ⊤ := fun ha ↦ h (Or.inl ha)
  have hb : b ≠ ⊤ := fun hb ↦ h (Or.inr hb)
  simp [extLogSumExp_of_ne_top ha hb, ENNReal.ofReal_ne_top, ha, hb]

private lemma log_exp_add_exp_nonneg {x y : ℝ} (hx : 0 ≤ x) :
    0 ≤ Real.log (Real.exp x + Real.exp y) :=
  Real.log_nonneg (by linarith [Real.one_le_exp hx, Real.exp_pos y])

/-- Monotonicity of `extLogSumExp` in both arguments. -/
@[gcongr] theorem extLogSumExp_monotone {a₁ a₂ b₁ b₂ : ℝ≥0∞} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    extLogSumExp a₁ b₁ ≤ extLogSumExp a₂ b₂ := by
  rcases eq_or_ne a₂ ⊤ with rfl | ha₂; · simp
  rcases eq_or_ne b₂ ⊤ with rfl | hb₂; · simp
  rw [extLogSumExp_of_ne_top (ne_top_of_le_ne_top ha₂ ha) (ne_top_of_le_ne_top hb₂ hb),
    extLogSumExp_of_ne_top ha₂ hb₂]
  refine ENNReal.ofReal_le_ofReal (Real.log_le_log (by positivity) ?_)
  linarith [Real.exp_le_exp.mpr (ENNReal.toReal_mono ha₂ ha),
    Real.exp_le_exp.mpr (ENNReal.toReal_mono hb₂ hb)]

/-- Subadditivity of `extLogSumExp`. -/
theorem extLogSumExp_subadditive (a₁ a₂ b₁ b₂ : ℝ≥0∞) :
    extLogSumExp (a₁ + b₁) (a₂ + b₂) ≤ extLogSumExp a₁ a₂ + extLogSumExp b₁ b₂ := by
  rcases eq_or_ne a₁ ⊤ with rfl | ha₁; · simp
  rcases eq_or_ne a₂ ⊤ with rfl | ha₂; · simp
  rcases eq_or_ne b₁ ⊤ with rfl | hb₁; · simp
  rcases eq_or_ne b₂ ⊤ with rfl | hb₂; · simp
  rw [extLogSumExp_of_ne_top (ENNReal.add_ne_top.mpr ⟨ha₁, hb₁⟩)
      (ENNReal.add_ne_top.mpr ⟨ha₂, hb₂⟩),
    extLogSumExp_of_ne_top ha₁ ha₂, extLogSumExp_of_ne_top hb₁ hb₂,
    ← ENNReal.ofReal_add (log_exp_add_exp_nonneg ENNReal.toReal_nonneg)
      (log_exp_add_exp_nonneg ENNReal.toReal_nonneg)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hpos₁ : Real.exp a₁.toReal + Real.exp a₂.toReal ≠ 0 := by positivity
  have hpos₂ : Real.exp b₁.toReal + Real.exp b₂.toReal ≠ 0 := by positivity
  rw [ENNReal.toReal_add ha₁ hb₁, ENNReal.toReal_add ha₂ hb₂, Real.exp_add, Real.exp_add,
    ← Real.log_mul hpos₁ hpos₂]
  refine Real.log_le_log (by positivity) ?_
  nlinarith [Real.exp_pos a₁.toReal, Real.exp_pos a₂.toReal,
    Real.exp_pos b₁.toReal, Real.exp_pos b₂.toReal]

private lemma left_le_extLogSumExp (a b : ℝ≥0∞) : a ≤ extLogSumExp a b := by
  rcases eq_or_ne a ⊤ with rfl | ha; · simp
  rcases eq_or_ne b ⊤ with rfl | hb; · simp
  rw [extLogSumExp_of_ne_top ha hb]; nth_rw 1 [← ENNReal.ofReal_toReal ha]
  refine ENNReal.ofReal_le_ofReal ?_
  calc a.toReal = Real.log (Real.exp a.toReal) := (Real.log_exp a.toReal).symm
    _ ≤ Real.log (Real.exp a.toReal + Real.exp b.toReal) :=
      Real.log_le_log (Real.exp_pos _) (by linarith [Real.exp_pos b.toReal])

/-- Lower bound `max a b ≤ extLogSumExp a b`. -/
theorem max_le_extLogSumExp (a b : ℝ≥0∞) : max a b ≤ extLogSumExp a b :=
  max_le (left_le_extLogSumExp a b) (by rw [extLogSumExp_comm]; exact left_le_extLogSumExp b a)

/-- Upper bound `extLogSumExp a b ≤ max a b + ENNReal.ofReal (Real.log 2)`. -/
theorem extLogSumExp_le_max_add_log_two (a b : ℝ≥0∞) :
    extLogSumExp a b ≤ max a b + ENNReal.ofReal (Real.log 2) := by
  rcases eq_or_ne a ⊤ with rfl | ha; · simp
  rcases eq_or_ne b ⊤ with rfl | hb; · simp
  rw [extLogSumExp_of_ne_top ha hb]; nth_rw 1 [← ENNReal.ofReal_toReal (max_ne_top ha hb)]
  rw [ENNReal.toReal_max ha hb, ← ENNReal.ofReal_add (le_max_of_le_left ENNReal.toReal_nonneg)
    (Real.log_nonneg one_le_two)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hbound : Real.exp a.toReal + Real.exp b.toReal ≤ 2 * Real.exp (max a.toReal b.toReal) := by
    linarith [Real.exp_le_exp.mpr (le_max_left a.toReal b.toReal),
      Real.exp_le_exp.mpr (le_max_right a.toReal b.toReal)]
  calc Real.log (Real.exp a.toReal + Real.exp b.toReal)
      ≤ Real.log (2 * Real.exp (max a.toReal b.toReal)) := Real.log_le_log (by positivity) hbound
    _ = max a.toReal b.toReal + Real.log 2 := by
      rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp, add_comm]

/-- Coupling `extLog (m + n)` with `extLogSumExp (extLog m) (extLog n)` on `ℕ∞`. -/
theorem extLog_add_le_extLogSumExp (m n : ℕ∞) :
    extLog (m + n) ≤ extLogSumExp (extLog m) (extLog n) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simpa using (max_le_extLogSumExp 0 (extLog n)).trans' (le_max_right _ _)
  rcases eq_or_ne n 0 with rfl | hn
  · simpa using (max_le_extLogSumExp (extLog m) 0).trans' (le_max_left _ _)
  cases m with
  | top => simp
  | coe a => cases n with
    | top => simp
    | coe b =>
      have ha1 : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hm)
      have hb1 : 1 ≤ b := Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hn)
      rw [← Nat.cast_add, extLog_coe_nat, extLog_coe_nat, extLog_coe_nat,
        extLogSumExp_of_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (Real.log_nonneg (by exact_mod_cast ha1)),
        ENNReal.toReal_ofReal (Real.log_nonneg (by exact_mod_cast hb1)),
        Real.exp_log (by exact_mod_cast ha1), Real.exp_log (by exact_mod_cast hb1), Nat.cast_add]

/-- The `AKM65, p. 312` max limit: if `a n / n → L₁` and `b n / n → L₂` in `ℝ≥0∞`, then
`extLogSumExp (a n) (b n) / n → max L₁ L₂`, including when `L₁ = ⊤` or `L₂ = ⊤`. -/
theorem tendsto_div_extLogSumExp {a b : ℕ → ℝ≥0∞} {L₁ L₂ : ℝ≥0∞}
    (ha : Tendsto (fun n : ℕ ↦ a n / (n : ℝ≥0∞)) atTop (𝓝 L₁))
    (hb : Tendsto (fun n : ℕ ↦ b n / (n : ℝ≥0∞)) atTop (𝓝 L₂)) :
    Tendsto (fun n : ℕ ↦ extLogSumExp (a n) (b n) / (n : ℝ≥0∞)) atTop (𝓝 (max L₁ L₂)) := by
  let c : ℝ≥0∞ := ENNReal.ofReal (Real.log 2)
  have hmax := ha.max hb
  have hc : Tendsto (fun n : ℕ ↦ c / (n : ℝ≥0∞)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero (Or.inr ENNReal.ofReal_ne_top)
  have hupper : Tendsto (fun n ↦ max (a n / (n : ℝ≥0∞)) (b n / (n : ℝ≥0∞)) + c / (n : ℝ≥0∞))
      atTop (𝓝 (max L₁ L₂)) := by simpa using hmax.add hc
  have hdiv_max (n : ℕ) :
      max (a n) (b n) / (n : ℝ≥0∞) = max (a n / (n : ℝ≥0∞)) (b n / (n : ℝ≥0∞)) :=
    Monotone.map_max (f := fun x : ℝ≥0∞ ↦ x / (n : ℝ≥0∞)) fun _ _ h ↦
      ENNReal.div_le_div_right h _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hmax hupper (fun n ↦ ?_) (fun n ↦ ?_)
  · dsimp only; rw [← hdiv_max n]
    exact ENNReal.div_le_div_right (max_le_extLogSumExp (a n) (b n)) _
  · dsimp only
    calc extLogSumExp (a n) (b n) / (n : ℝ≥0∞)
        ≤ (max (a n) (b n) + c) / (n : ℝ≥0∞) :=
          ENNReal.div_le_div_right (extLogSumExp_le_max_add_log_two (a n) (b n)) _
      _ = max (a n / (n : ℝ≥0∞)) (b n / (n : ℝ≥0∞)) + c / (n : ℝ≥0∞) := by
          rw [ENNReal.add_div, hdiv_max n]

end ExtLogSumExp

section FeketeAndLiminfLimsup

/-- Fekete's lemma for monotone subadditive sequences in `ℝ≥0∞`: if `a : ℕ → ℝ≥0∞` is
subadditive on `m, n ≥ 1` and monotone on `n ≥ 1`, then `a n / n` converges to
`⨅ n : {n : ℕ // 1 ≤ n}, a n.1 / n.1` (including the infinite case `a 1 = ⊤`). -/
theorem tendsto_div_of_subadditive_of_monotone {a : ℕ → ℝ≥0∞}
    (hsub : ∀ m n, 1 ≤ m → 1 ≤ n → a (m + n) ≤ a m + a n)
    (hmono : ∀ n, 1 ≤ n → a n ≤ a (n + 1)) :
    Tendsto (fun n : ℕ ↦ a n / (n : ℝ≥0∞)) atTop
      (𝓝 (⨅ n : {n : ℕ // 1 ≤ n}, a n.1 / (n.1 : ℝ≥0∞))) := by
  by_cases ha1 : a 1 = ⊤
  · have ha_top : ∀ n : ℕ, 1 ≤ n → a n = ⊤ := fun n hn ↦ by
      induction n, hn using Nat.le_induction with
      | base => exact ha1
      | succ k hk ih => exact top_unique (ih ▸ hmono k hk)
    rw [iInf_eq_top.mpr fun ⟨n, hn⟩ ↦ by
      rw [ha_top n hn, ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top n)]]
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    dsimp only; rw [ha_top n hn, ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top n)]
  have ha_ne_top : ∀ n : ℕ, 1 ≤ n → a n ≠ ⊤ := fun n hn ↦ by
    induction n, hn using Nat.le_induction with
    | base => exact ha1
    | succ k hk ih =>
      exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ih, ha1⟩) (hsub k 1 hk le_rfl)
  let u : ℕ → ℝ := fun n ↦ if n = 0 then 0 else (a n).toReal
  have hu_nonneg (n : ℕ) : 0 ≤ u n := by by_cases hn : n = 0 <;> simp [u, hn]
  have hu_sub : Subadditive u := fun m n ↦ by
    rcases eq_or_ne m 0 with rfl | hm; · simp [u]
    rcases eq_or_ne n 0 with rfl | hn; · simp [u]
    have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
    have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    simp only [u, hm, hn, show m + n ≠ 0 by omega, ↓reduceIte]
    exact ENNReal.toReal_le_add (hsub m n hm1 hn1) (ha_ne_top m hm1) (ha_ne_top n hn1)
  have hu_bdd : BddBelow (Set.range fun n : ℕ ↦ u n / (n : ℝ)) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact div_nonneg (hu_nonneg n) (Nat.cast_nonneg n)⟩
  have h_ofReal (n : ℕ) (hn : 1 ≤ n) : ENNReal.ofReal (u n / (n : ℝ)) = a n / (n : ℝ≥0∞) := by
    simp only [u, show n ≠ 0 by omega, ↓reduceIte, div_eq_mul_inv]
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (ha_ne_top n hn),
      ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hn), ENNReal.ofReal_natCast]
  have hlim_eq : ENNReal.ofReal hu_sub.lim = ⨅ n : {n : ℕ // 1 ≤ n}, a n.1 / (n.1 : ℝ≥0∞) := by
    refine le_antisymm (le_iInf fun ⟨n, hn⟩ ↦ (ENNReal.ofReal_le_ofReal
      (hu_sub.lim_le_div hu_bdd (by omega))).trans_eq (h_ofReal n hn)) ?_
    refine le_of_forall_gt fun c hc ↦ ?_
    rcases eq_or_ne c ⊤ with rfl | hc_top
    · exact (iInf_le (fun k : {k : ℕ // 1 ≤ k} ↦ a k.1 / (k.1 : ℝ≥0∞))
        ⟨1, le_rfl⟩).trans_lt (by simpa using lt_top_iff_ne_top.mpr ha1)
    have hc_lt : hu_sub.lim < c.toReal := by
      have hlt := ENNReal.toReal_strict_mono hc_top hc
      by_cases hlim0 : 0 ≤ hu_sub.lim
      · rwa [ENNReal.toReal_ofReal hlim0] at hlt
      · exact (lt_of_not_ge hlim0).trans (ENNReal.toReal_pos (bot_le.trans_lt hc).ne' hc_top)
    rw [Subadditive.lim] at hc_lt
    obtain ⟨_, ⟨n, hn, rfl⟩, hnr⟩ := exists_lt_of_csInf_lt
      (s := (fun n : ℕ ↦ u n / (n : ℝ)) '' Set.Ici 1)
      ⟨u 1 / ((1 : ℕ) : ℝ), 1, Set.mem_Ici.mpr le_rfl, rfl⟩ hc_lt
    refine (iInf_le (fun k : {k : ℕ // 1 ≤ k} ↦ a k.1 / (k.1 : ℝ≥0∞)) ⟨n, hn⟩).trans_lt ?_
    rw [← h_ofReal n hn]
    exact (ENNReal.ofReal_lt_iff_lt_toReal
      (div_nonneg (hu_nonneg n) (Nat.cast_nonneg n)) hc_top).mpr hnr
  rw [← hlim_eq]
  exact (ENNReal.tendsto_ofReal (hu_sub.tendsto_lim hu_bdd)).congr'
    (eventually_atTop.mpr ⟨1, fun n hn ↦ h_ofReal n hn⟩)

/-- The `Filter.limsup` of `a n / n` equals `⨅ n ≥ 1, a n / n` when `a` is subadditive and
monotone on `n ≥ 1`. -/
theorem limsup_div_nat_eq_iInf_of_subadditive_of_monotone {a : ℕ → ℝ≥0∞}
    (hsub : ∀ m n, 1 ≤ m → 1 ≤ n → a (m + n) ≤ a m + a n)
    (hmono : ∀ n, 1 ≤ n → a n ≤ a (n + 1)) :
    Filter.limsup (fun n : ℕ ↦ a n / (n : ℝ≥0∞)) atTop =
      ⨅ n : {n : ℕ // 1 ≤ n}, a n.1 / (n.1 : ℝ≥0∞) :=
  (tendsto_div_of_subadditive_of_monotone hsub hmono).limsup_eq

/-- For subadditive `a : ℕ → ℝ≥0∞` monotone on `n ≥ 1`, `liminf` and `limsup` of `a n / n`
coincide. -/
theorem liminf_div_nat_eq_limsup_of_subadditive_of_monotone {a : ℕ → ℝ≥0∞}
    (hsub : ∀ m n, 1 ≤ m → 1 ≤ n → a (m + n) ≤ a m + a n)
    (hmono : ∀ n, 1 ≤ n → a n ≤ a (n + 1)) :
    Filter.liminf (fun n : ℕ ↦ a n / (n : ℝ≥0∞)) atTop =
      Filter.limsup (fun n : ℕ ↦ a n / (n : ℝ≥0∞)) atTop :=
  (tendsto_div_of_subadditive_of_monotone hsub hmono).liminf_eq.trans
    (tendsto_div_of_subadditive_of_monotone hsub hmono).limsup_eq.symm

/-- Convergence of `a n / n` to its `limsup` for a monotone subadditive `ℝ≥0∞`-sequence. -/
theorem tendsto_div_eq_limsup_of_subadditive_of_monotone {a : ℕ → ℝ≥0∞}
    (hsub : ∀ m n, 1 ≤ m → 1 ≤ n → a (m + n) ≤ a m + a n)
    (hmono : ∀ n, 1 ≤ n → a n ≤ a (n + 1)) :
    Tendsto (fun n : ℕ ↦ a n / (n : ℝ≥0∞)) atTop
      (𝓝 (Filter.limsup (fun n : ℕ ↦ a n / (n : ℝ≥0∞)) atTop)) := by
  rw [limsup_div_nat_eq_iInf_of_subadditive_of_monotone hsub hmono]
  exact tendsto_div_of_subadditive_of_monotone hsub hmono

/-- Unconditional subadditivity of `Filter.limsup` in `ℝ≥0∞` along any filter `f`. -/
theorem limsup_add_le {α : Type*} (f : Filter α) (u v : α → ℝ≥0∞) :
    Filter.limsup (fun x ↦ u x + v x) f ≤ Filter.limsup u f + Filter.limsup v f := by
  refine le_of_forall_gt fun c hc ↦ ?_
  obtain ⟨a, ha, b, hb, hab⟩ := ENNReal.exists_add_lt_of_add_lt hc
  refine (Filter.limsup_le_of_le (by isBoundedDefault) ?_).trans_lt hab
  filter_upwards [Filter.eventually_lt_of_limsup_lt ha,
    Filter.eventually_lt_of_limsup_lt hb] with x hux hvx using (ENNReal.add_lt_add hux hvx).le
/-- Subadditivity of `Filter.limsup` for finite sums in `ℝ≥0∞`. -/
theorem limsup_finset_sum_le {α ι : Type*} (f : Filter α) (s : Finset ι) (u : ι → α → ℝ≥0∞) :
    Filter.limsup (fun x ↦ ∑ i ∈ s, u i x) f ≤ ∑ i ∈ s, Filter.limsup (u i) f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, ← ENNReal.bot_eq_zero]; exact Filter.limsup_const_bot.le
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (limsup_add_le f (u i) (fun x ↦ ∑ j ∈ s, u j x)).trans (add_le_add_right ih _)
private lemma div_nat_eq_mul_div_mul (a : ℕ → ℝ≥0∞) {m n : ℕ} (hm : 1 ≤ m) :
    a (m * n) / (n : ℝ≥0∞) = (m : ℝ≥0∞) * (a (m * n) / ((m * n : ℕ) : ℝ≥0∞)) := by
  have hm0 : (m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm_top : (m : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top m
  rw [Nat.cast_mul, div_eq_mul_inv, div_eq_mul_inv, ENNReal.mul_inv (Or.inl hm0) (Or.inl hm_top),
    mul_left_comm (m : ℝ≥0∞), ← mul_assoc (m : ℝ≥0∞), ENNReal.mul_inv_cancel hm0 hm_top, one_mul]
private lemma tendsto_mul_atTop {m : ℕ} (hm : 1 ≤ m) : Tendsto (fun n : ℕ ↦ m * n) atTop atTop :=
  tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun n hn ↦ by nlinarith⟩
/-- Scaling bound on `Filter.limsup` along multiples `m * n` for `m ≥ 1`. -/
theorem limsup_div_nat_mul_le (a : ℕ → ℝ≥0∞) {m : ℕ} (hm : 1 ≤ m) :
    Filter.limsup (fun n : ℕ ↦ a (m * n) / (n : ℝ≥0∞)) atTop ≤
      (m : ℝ≥0∞) * Filter.limsup (fun k : ℕ ↦ a k / (k : ℝ≥0∞)) atTop := by
  rw [Filter.limsup_congr (Eventually.of_forall fun _ ↦ div_nat_eq_mul_div_mul a hm :
      (fun n : ℕ ↦ a (m * n) / (n : ℝ≥0∞)) =ᶠ[atTop]
        fun n ↦ (m : ℝ≥0∞) * (a (m * n) / ((m * n : ℕ) : ℝ≥0∞))),
    ENNReal.limsup_const_mul_of_ne_top (ENNReal.natCast_ne_top m)]
  exact mul_le_mul_right ((tendsto_mul_atTop hm).limsup_comp_le_limsup
    (u := fun k : ℕ ↦ a k / (k : ℝ≥0∞))) _
/-- Right-multiplication variant of `limsup_div_nat_mul_le`. -/
theorem limsup_div_nat_mul_right_le (a : ℕ → ℝ≥0∞) {m : ℕ} (hm : 1 ≤ m) :
    Filter.limsup (fun n : ℕ ↦ a (n * m) / (n : ℝ≥0∞)) atTop ≤
      (m : ℝ≥0∞) * Filter.limsup (fun k : ℕ ↦ a k / (k : ℝ≥0∞)) atTop := by
  simpa only [mul_comm _ m] using limsup_div_nat_mul_le a hm
/-- Scaling lower bound on `Filter.liminf` along multiples `m * n` for `m ≥ 1`. -/
theorem le_liminf_div_nat_mul (a : ℕ → ℝ≥0∞) {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ≥0∞) * Filter.liminf (fun k : ℕ ↦ a k / (k : ℝ≥0∞)) atTop ≤
      Filter.liminf (fun n : ℕ ↦ a (m * n) / (n : ℝ≥0∞)) atTop := by
  rw [Filter.liminf_congr (Eventually.of_forall fun _ ↦ div_nat_eq_mul_div_mul a hm :
      (fun n : ℕ ↦ a (m * n) / (n : ℝ≥0∞)) =ᶠ[atTop]
        fun n ↦ (m : ℝ≥0∞) * (a (m * n) / ((m * n : ℕ) : ℝ≥0∞))),
    ENNReal.liminf_const_mul_of_ne_top (ENNReal.natCast_ne_top m)]
  exact mul_le_mul_right ((tendsto_mul_atTop hm).liminf_le_liminf_comp
    (u := fun k : ℕ ↦ a k / (k : ℝ≥0∞))) _
/-- Scaling limit along multiples `m * n` for `m ≥ 1` when `a k / k → L`. -/
theorem tendsto_div_nat_mul {a : ℕ → ℝ≥0∞} {L : ℝ≥0∞}
    (ha : Tendsto (fun k : ℕ ↦ a k / (k : ℝ≥0∞)) atTop (𝓝 L)) {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun n : ℕ ↦ a (m * n) / (n : ℝ≥0∞)) atTop (𝓝 ((m : ℝ≥0∞) * L)) :=
  (ENNReal.Tendsto.const_mul (ha.comp (tendsto_mul_atTop hm))
    (Or.inr (ENNReal.natCast_ne_top m))).congr (fun _ ↦ (div_nat_eq_mul_div_mul a hm).symm)
/-- Right-multiplication variant of `tendsto_div_nat_mul`. -/
theorem tendsto_div_nat_mul_right {a : ℕ → ℝ≥0∞} {L : ℝ≥0∞}
    (ha : Tendsto (fun k : ℕ ↦ a k / (k : ℝ≥0∞)) atTop (𝓝 L)) {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun n : ℕ ↦ a (n * m) / (n : ℝ≥0∞)) atTop (𝓝 ((m : ℝ≥0∞) * L)) := by
  simpa only [mul_comm _ m] using tendsto_div_nat_mul ha hm
private lemma tendsto_nat_add_div_self (m : ℕ) :
    Tendsto (fun n : ℕ ↦ ((m + n : ℕ) : ℝ≥0∞) / (n : ℝ≥0∞)) atTop (𝓝 1) := by
  have h0 := (ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero
    (Or.inr (ENNReal.natCast_ne_top m))).add (tendsto_const_nhds (x := (1 : ℝ≥0∞)))
  have h1 : Tendsto (fun n : ℕ ↦ (m : ℝ≥0∞) / (n : ℝ≥0∞) + 1) atTop (𝓝 1) := by
    simpa [div_eq_mul_inv] using h0
  refine h1.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩); dsimp only
  rw [Nat.cast_add, ENNReal.add_div, ENNReal.div_self (Nat.cast_ne_zero.mpr (by omega))
    (ENNReal.natCast_ne_top n)]
private lemma div_nat_add_eq_mul (a : ℕ → ℝ≥0∞) {m n : ℕ} (hn : 1 ≤ n) :
    a (m + n) / (n : ℝ≥0∞) =
      (a (m + n) / ((m + n : ℕ) : ℝ≥0∞)) * (((m + n : ℕ) : ℝ≥0∞) / (n : ℝ≥0∞)) :=
  (ENNReal.div_mul_div_cancel (Nat.cast_ne_zero.mpr (by omega))
    (ENNReal.natCast_ne_top (m + n))).symm
/-- Index-shift invariance of `Filter.limsup (fun n ↦ a n / n) atTop` in `ℝ≥0∞`. -/
theorem limsup_div_nat_add (a : ℕ → ℝ≥0∞) (m : ℕ) :
    Filter.limsup (fun n : ℕ ↦ a (m + n) / (n : ℝ≥0∞)) atTop =
      Filter.limsup (fun k : ℕ ↦ a k / (k : ℝ≥0∞)) atTop := by
  let u : ℕ → ℝ≥0∞ := fun n ↦ a (m + n) / ((m + n : ℕ) : ℝ≥0∞)
  let w : ℕ → ℝ≥0∞ := fun n ↦ ((m + n : ℕ) : ℝ≥0∞) / (n : ℝ≥0∞)
  have hu : Filter.limsup u atTop = Filter.limsup (fun k : ℕ ↦ a k / (k : ℝ≥0∞)) atTop := by
    simpa only [u, add_comm m] using Filter.limsup_nat_add (fun k : ℕ ↦ a k / (k : ℝ≥0∞)) m
  have hw_sup : Filter.limsup w atTop = 1 := (tendsto_nat_add_div_self m).limsup_eq
  have hw_inf : Filter.liminf w atTop = 1 := (tendsto_nat_add_div_self m).liminf_eq
  rw [Filter.limsup_congr (eventually_atTop.mpr ⟨1, fun n hn ↦ div_nat_add_eq_mul a hn⟩ :
    (fun n : ℕ ↦ a (m + n) / (n : ℝ≥0∞)) =ᶠ[atTop] u * w)]
  refine le_antisymm ?_ ?_
  · have hmul := ENNReal.limsup_mul_le' (u := u) (v := w)
      (Or.inr (hw_sup ▸ ENNReal.one_lt_top.ne)) (Or.inr (hw_sup ▸ one_ne_zero))
    simpa [hw_sup, hu] using hmul
  · simpa [hw_inf, hu] using ENNReal.le_limsup_mul (u := u) (v := w) (f := atTop)
/-- Right-addition variant of `limsup_div_nat_add`. -/
theorem limsup_div_nat_add_right (a : ℕ → ℝ≥0∞) (m : ℕ) :
    Filter.limsup (fun n : ℕ ↦ a (n + m) / (n : ℝ≥0∞)) atTop =
      Filter.limsup (fun k : ℕ ↦ a k / (k : ℝ≥0∞)) atTop := by
  simpa only [add_comm _ m] using limsup_div_nat_add a m
/-- Index-shift invariance of `Filter.liminf (fun n ↦ a n / n) atTop` in `ℝ≥0∞`. -/
theorem liminf_div_nat_add (a : ℕ → ℝ≥0∞) (m : ℕ) :
    Filter.liminf (fun n : ℕ ↦ a (m + n) / (n : ℝ≥0∞)) atTop =
      Filter.liminf (fun k : ℕ ↦ a k / (k : ℝ≥0∞)) atTop := by
  let u : ℕ → ℝ≥0∞ := fun n ↦ a (m + n) / ((m + n : ℕ) : ℝ≥0∞)
  let w : ℕ → ℝ≥0∞ := fun n ↦ ((m + n : ℕ) : ℝ≥0∞) / (n : ℝ≥0∞)
  have hu : Filter.liminf u atTop = Filter.liminf (fun k : ℕ ↦ a k / (k : ℝ≥0∞)) atTop := by
    simpa only [u, add_comm m] using Filter.liminf_nat_add (fun k : ℕ ↦ a k / (k : ℝ≥0∞)) m
  have hw_sup : Filter.limsup w atTop = 1 := (tendsto_nat_add_div_self m).limsup_eq
  have hw_inf : Filter.liminf w atTop = 1 := (tendsto_nat_add_div_self m).liminf_eq
  rw [Filter.liminf_congr (eventually_atTop.mpr ⟨1, fun n hn ↦ by
    dsimp only [u, w, Pi.mul_apply]; rw [mul_comm]; exact div_nat_add_eq_mul a hn⟩ :
    (fun n : ℕ ↦ a (m + n) / (n : ℝ≥0∞)) =ᶠ[atTop] w * u)]
  refine le_antisymm ?_ ?_
  · have hmul := ENNReal.liminf_mul_le (u := w) (v := u)
      (Or.inl (hw_sup ▸ one_ne_zero)) (Or.inl (hw_sup ▸ ENNReal.one_lt_top.ne))
    simpa [hw_sup, hu] using hmul
  · simpa [hw_inf, hu] using ENNReal.le_liminf_mul (u := w) (v := u) (f := atTop)
/-- Bilateral odd-index subsequence convergence for `lem:h_isomorfismo`. -/
theorem tendsto_div_two_mul_add_one {a : ℕ → ℝ≥0∞} {L : ℝ≥0∞}
    (ha : Tendsto (fun k : ℕ ↦ a k / (k : ℝ≥0∞)) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ a (2 * n + 1) / ((2 * n + 1 : ℕ) : ℝ≥0∞)) atTop (𝓝 L) :=
  ha.comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun n hn ↦ by omega⟩)
end FeketeAndLiminfLimsup
end Papers.arxiv_2203_10394
