module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Zhang, Qin Huang, "Derivative
   Descendants and Ascendants of Binary Cyclic Codes, and Derivative Decoding", arXiv:2209.09051
   (v1), https://arxiv.org/abs/2209.09051. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_09051.Defs
public import Papers.arxiv_2209_09051.MinimalDescendants
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Derivative Decoding Algorithms and Complexity Analysis

Formalization of Sections 4.1–4.3 and 5.2–5.3 of `arXiv:2209.09051v2` (*"Derivative Descendants
of Cyclic Codes and Derivative Decoding"*, Bin Zhang and Qin Huang), strictly inside
`namespace Papers.«arxiv-2209.09051»`.

## Main results

1. **BMS channel LLRs**: `bmsLLR`, sign characterizations, and output-negation symmetry.
2. **Derivative LLRs & soft voting**: `derivativeLLR`, `abs_tanh_mul_tanh_lt_one`,
   `tanh_half_derivativeLLR`, half-space symmetry (`derivativeLLR_add_self`), `remark_1`,
   `getVote`, and directional-derivative sign cancellation.
3. **Algorithms 1 & 2 and shift equivalence**: `hardDecision`, `ddStep`, `ddAlg`, `mddStep`,
   `mddAlg`, `extCyclicShift_symm_pow_derivativeLLR`, `extCyclicShift_pow_getVote`,
   `mddStep_eq_ddStep`, and `mddAlg_eq_ddAlg`.
4. **Complexity analysis**: `ddIterationFlops`, `ddIterationFlops_eq`,
   `ebch64_45_complexity_checks`, `osd1Flops`, `ddOsd1IterationFlops`, and
   `ebch256_79_complexity_checks`.
-/

public section

namespace Papers.arxiv_2209_09051

open Finset
open scoped Matrix

/-! ### 1. BMS channel log-likelihood ratios -/

section BmsLLR

/-- Log-likelihood ratio `log (W(y_i | 0) / W(y_i | 1))` for a binary-input memoryless symmetric
channel `W` and received extended vector `y`. -/
noncomputable def bmsLLR {Y : Type*} {n : ℕ} (W : Y → ZMod 2 → ℝ) (y : Option (Fin n) → Y)
    (i : Option (Fin n)) : ℝ :=
  Real.log (W (y i) 0 / W (y i) 1)

theorem bmsLLR_def {Y : Type*} {n : ℕ} (W : Y → ZMod 2 → ℝ) (y : Option (Fin n) → Y) :
    bmsLLR W y = fun i ↦ Real.log (W (y i) 0 / W (y i) 1) := (rfl)

@[simp]
theorem bmsLLR_apply {Y : Type*} {n : ℕ} (W : Y → ZMod 2 → ℝ) (y : Option (Fin n) → Y)
    (i : Option (Fin n)) :
    bmsLLR W y i = Real.log (W (y i) 0 / W (y i) 1) := (rfl)

theorem bmsLLR_eq_log_sub_log {Y : Type*} {n : ℕ} (W : Y → ZMod 2 → ℝ)
    (y : Option (Fin n) → Y) (i : Option (Fin n))
    (h0 : 0 < W (y i) 0) (h1 : 0 < W (y i) 1) :
    bmsLLR W y i = Real.log (W (y i) 0) - Real.log (W (y i) 1) := by
  rw [bmsLLR_apply, Real.log_div h0.ne' h1.ne']

theorem bmsLLR_pos_iff {Y : Type*} {n : ℕ} (W : Y → ZMod 2 → ℝ) (y : Option (Fin n) → Y)
    (i : Option (Fin n)) (h0 : 0 < W (y i) 0) (h1 : 0 < W (y i) 1) :
    0 < bmsLLR W y i ↔ W (y i) 1 < W (y i) 0 := by
  rw [bmsLLR_apply, Real.log_pos_iff (div_pos h0 h1).le, one_lt_div h1]

theorem bmsLLR_neg_iff {Y : Type*} {n : ℕ} (W : Y → ZMod 2 → ℝ) (y : Option (Fin n) → Y)
    (i : Option (Fin n)) (h0 : 0 < W (y i) 0) (h1 : 0 < W (y i) 1) :
    bmsLLR W y i < 0 ↔ W (y i) 0 < W (y i) 1 := by
  rw [bmsLLR_apply, Real.log_neg_iff (div_pos h0 h1), div_lt_one h1]

theorem bmsLLR_nonneg_iff {Y : Type*} {n : ℕ} (W : Y → ZMod 2 → ℝ) (y : Option (Fin n) → Y)
    (i : Option (Fin n)) (h0 : 0 < W (y i) 0) (h1 : 0 < W (y i) 1) :
    0 ≤ bmsLLR W y i ↔ W (y i) 1 ≤ W (y i) 0 := by
  rw [← not_lt, bmsLLR_neg_iff W y i h0 h1, not_lt]

theorem bmsLLR_eq_zero_iff {Y : Type*} {n : ℕ} (W : Y → ZMod 2 → ℝ) (y : Option (Fin n) → Y)
    (i : Option (Fin n)) (h0 : 0 < W (y i) 0) (h1 : 0 < W (y i) 1) :
    bmsLLR W y i = 0 ↔ W (y i) 0 = W (y i) 1 := by
  rw [bmsLLR_apply, Real.log_eq_zero]
  have hpos : 0 < W (y i) 0 / W (y i) 1 := div_pos h0 h1
  refine ⟨fun h ↦ ?_, fun heq ↦ Or.inr (Or.inl ((div_eq_one_iff_eq h1.ne').mpr heq))⟩
  rcases h with h | h | h <;> first | linarith | exact (div_eq_one_iff_eq h1.ne').mp h

/-- Output symmetry of a BMS channel negates the channel LLR. -/
theorem bmsLLR_neg {Y : Type*} [InvolutiveNeg Y] {n : ℕ} (W : Y → ZMod 2 → ℝ)
    (y : Option (Fin n) → Y) (i : Option (Fin n)) (h0 : 0 < W (y i) 0) (h1 : 0 < W (y i) 1)
    (hsym : ∀ u : Y, W (-u) 1 = W u 0) :
    bmsLLR W (-y) i = -bmsLLR W y i := by
  have hsym0 : W (-(y i)) 0 = W (y i) 1 := by
    simpa only [neg_neg] using (hsym (-(y i))).symm
  rw [bmsLLR_eq_log_sub_log W (-y) i (by rw [Pi.neg_apply, hsym0]; exact h1)
      (by rw [Pi.neg_apply, hsym]; exact h0),
    bmsLLR_eq_log_sub_log W y i h0 h1]
  simp only [Pi.neg_apply, hsym0, hsym]
  ring

end BmsLLR

/-! ### 2. Derivative LLR, soft voting, and Remarks 1 and 4 -/

section DerivativeLLRAndVote

private lemma add_self_eq_zero {K : Type*} [Field K] [Algebra (ZMod 2) K] (β : K) :
    β + β = 0 := by
  have h2 : (2 : K) = 0 := by
    rw [← Nat.cast_two, ← map_natCast (algebraMap (ZMod 2) K) 2,
      show ((2 : ℕ) : ZMod 2) = 0 by decide, map_zero]
  calc β + β = (2 : K) * β := by ring
    _ = 0 := by rw [h2, zero_mul]

/-- Derivative LLR vector `L^β = derivativeLLR(L, β)` associated with `Δ_β`. -/
noncomputable def derivativeLLR {K : Type*} [Field K] [Fintype K] {n : ℕ} [NeZero n]
    (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n)
    (L : Option (Fin n) → ℝ) (β : K) : Option (Fin n) → ℝ :=
  fun i ↦ 2 * Real.artanh (Real.tanh (L i / 2) *
    Real.tanh (L ((coordEquiv hcard hα).symm (coordEquiv hcard hα i + β)) / 2))

theorem derivativeLLR_def {K : Type*} [Field K] [Fintype K] {n : ℕ} [NeZero n]
    (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n)
    (L : Option (Fin n) → ℝ) (β : K) :
    derivativeLLR hcard hα L β = fun i ↦ 2 * Real.artanh (Real.tanh (L i / 2) *
      Real.tanh (L ((coordEquiv hcard hα).symm (coordEquiv hcard hα i + β)) / 2)) := (rfl)

@[simp]
theorem derivativeLLR_apply {K : Type*} [Field K] [Fintype K] {n : ℕ} [NeZero n]
    (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n)
    (L : Option (Fin n) → ℝ) (β : K) (i : Option (Fin n)) :
    derivativeLLR hcard hα L β i = 2 * Real.artanh (Real.tanh (L i / 2) *
      Real.tanh (L ((coordEquiv hcard hα).symm (coordEquiv hcard hα i + β)) / 2)) := (rfl)

/-- Every product `tanh(x / 2) * tanh(y / 2)` lies strictly inside `(-1, 1)`. -/
theorem abs_tanh_mul_tanh_lt_one (x y : ℝ) :
    |Real.tanh (x / 2) * Real.tanh (y / 2)| < 1 := by
  have hx := Real.abs_tanh_lt_one (x / 2)
  have hy := Real.abs_tanh_lt_one (y / 2)
  rw [abs_mul]
  calc |Real.tanh (x / 2)| * |Real.tanh (y / 2)| ≤ 1 * |Real.tanh (y / 2)| :=
        mul_le_mul_of_nonneg_right hx.le (abs_nonneg _)
    _ < 1 := by linarith

/-- Hyperbolic-tangent product identity: `tanh(L^β_i / 2) = tanh(L_i / 2) * tanh(L_j / 2)`. -/
theorem tanh_half_derivativeLLR {K : Type*} [Field K] [Fintype K] {n : ℕ} [NeZero n]
    (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n)
    (L : Option (Fin n) → ℝ) (β : K) (i : Option (Fin n)) :
    Real.tanh (derivativeLLR hcard hα L β i / 2) = Real.tanh (L i / 2) *
      Real.tanh (L ((coordEquiv hcard hα).symm (coordEquiv hcard hα i + β)) / 2) := by
  rw [derivativeLLR_apply, mul_div_cancel_left₀ _ two_ne_zero]
  exact Real.tanh_artanh (abs_lt.mp (abs_tanh_mul_tanh_lt_one _ _))

/-- Half-space symmetry of derivative LLRs (Remark 4): translating by `β` leaves
`derivativeLLR hcard hα L β` invariant. -/
theorem derivativeLLR_add_self {K : Type*} [Field K] [Fintype K] [Algebra (ZMod 2) K] {n : ℕ}
    [NeZero n] (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n)
    (L : Option (Fin n) → ℝ) (β : K) (i : Option (Fin n)) :
    derivativeLLR hcard hα L β ((coordEquiv hcard hα).symm (coordEquiv hcard hα i + β)) =
      derivativeLLR hcard hα L β i := by
  simp only [derivativeLLR_apply, Equiv.apply_symm_apply, add_assoc, add_self_eq_zero, add_zero,
    Equiv.symm_apply_apply]
  rw [mul_comm (Real.tanh _)]

/-- Remark 1 (`remark_1`): setting `L none = 0` zeroes `derivativeLLR` at both `none` and
`(coordEquiv hcard hα).symm β`. -/
theorem remark_1 {K : Type*} [Field K] [Fintype K] [Algebra (ZMod 2) K] {n : ℕ} [NeZero n]
    (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n)
    (L : Option (Fin n) → ℝ) (β : K) (hnone : L none = 0) :
    derivativeLLR hcard hα L β none = 0 ∧
      derivativeLLR hcard hα L β ((coordEquiv hcard hα).symm β) = 0 :=
  ⟨by simp [derivativeLLR_apply, hnone],
    by simp [derivativeLLR_apply, add_self_eq_zero, hnone]⟩

/-- Soft vote `L̃^β = getVote(L, â^β, β)` from a descendant estimate `â` to `L`. -/
noncomputable def getVote {K : Type*} [Field K] [Fintype K] {n : ℕ} [NeZero n]
    (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n)
    (L : Option (Fin n) → ℝ) (ahat : Option (Fin n) → ZMod 2) (β : K) :
    Option (Fin n) → ℝ :=
  fun i ↦ ((1 : ℝ) - 2 * ((ahat i).val : ℝ)) *
    L ((coordEquiv hcard hα).symm (coordEquiv hcard hα i + β))

theorem getVote_def {K : Type*} [Field K] [Fintype K] {n : ℕ} [NeZero n]
    (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n)
    (L : Option (Fin n) → ℝ) (ahat : Option (Fin n) → ZMod 2) (β : K) :
    getVote hcard hα L ahat β = fun i ↦ ((1 : ℝ) - 2 * ((ahat i).val : ℝ)) *
      L ((coordEquiv hcard hα).symm (coordEquiv hcard hα i + β)) := (rfl)

@[simp]
theorem getVote_apply {K : Type*} [Field K] [Fintype K] {n : ℕ} [NeZero n]
    (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n)
    (L : Option (Fin n) → ℝ) (ahat : Option (Fin n) → ZMod 2) (β : K) (i : Option (Fin n)) :
    getVote hcard hα L ahat β i = ((1 : ℝ) - 2 * ((ahat i).val : ℝ)) *
      L ((coordEquiv hcard hα).symm (coordEquiv hcard hα i + β)) := (rfl)

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 :=
  (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) x

theorem one_sub_two_mul_zmod_val_eq_ite (x : ZMod 2) :
    (1 : ℝ) - 2 * (x.val : ℝ) = if x = 0 then 1 else -1 := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;> norm_num [ZMod.val_zero, ZMod.val_one]

theorem getVote_eq_ite {K : Type*} [Field K] [Fintype K] {n : ℕ} [NeZero n]
    (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n)
    (L : Option (Fin n) → ℝ) (ahat : Option (Fin n) → ZMod 2) (β : K) (i : Option (Fin n)) :
    getVote hcard hα L ahat β i = (if ahat i = 0 then (1 : ℝ) else -1) *
      L ((coordEquiv hcard hα).symm (coordEquiv hcard hα i + β)) := by
  rw [getVote_apply, one_sub_two_mul_zmod_val_eq_ite]

private lemma zmod_sign_mul (x y : ZMod 2) :
    ((1 : ℝ) - 2 * (x.val : ℝ)) * ((1 : ℝ) - 2 * (y.val : ℝ)) =
      (1 : ℝ) - 2 * ((x + y).val : ℝ) := by
  have h11 : ((1 : ZMod 2) + 1).val = 0 := by decide
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one y with rfl | rfl
  · norm_num [ZMod.val_zero]
  · norm_num [ZMod.val_zero, ZMod.val_one]
  · norm_num [ZMod.val_zero, ZMod.val_one]
  · simp only [h11, ZMod.val_one, Nat.cast_zero, Nat.cast_one]; norm_num

private lemma zmod_sign_sq (x : ZMod 2) :
    ((1 : ℝ) - 2 * (x.val : ℝ)) * ((1 : ℝ) - 2 * (x.val : ℝ)) = 1 := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;> norm_num [ZMod.val_zero, ZMod.val_one]

/-- Exact sign cancellation when `â = Δ_β a`: `(1 - 2 a_i) * getVote L (Δ_β a) β i` equals
`(1 - 2 a_j) * L_j`. -/
theorem mul_getVote_directionalDeriv {K : Type*} [Field K] [Fintype K] {n : ℕ} [NeZero n]
    (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n)
    (L : Option (Fin n) → ℝ) (a : Option (Fin n) → ZMod 2) (β : K) (i : Option (Fin n)) :
    ((1 : ℝ) - 2 * ((a i).val : ℝ)) *
        getVote hcard hα L (directionalDeriv hcard hα β a) β i =
      ((1 : ℝ) - 2 * ((a ((coordEquiv hcard hα).symm (coordEquiv hcard hα i + β))).val : ℝ)) *
        L ((coordEquiv hcard hα).symm (coordEquiv hcard hα i + β)) := by
  rw [getVote_apply, directionalDeriv_apply, ← mul_assoc, zmod_sign_mul]
  have hsum : a i + (a ((coordEquiv hcard hα).symm (coordEquiv hcard hα i + β)) - a i) =
      a ((coordEquiv hcard hα).symm (coordEquiv hcard hα i + β)) := by ring
  rw [hsum]

/-- When `L x = (1 - 2 a_x) r_x`, soft voting with `Δ_β a` yields `(1 - 2 a_i) r_j`. -/
theorem getVote_directionalDeriv_eq_of_signed {K : Type*} [Field K] [Fintype K] {n : ℕ}
    [NeZero n] (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n)
    (L r : Option (Fin n) → ℝ) (a : Option (Fin n) → ZMod 2) (β : K)
    (hL : ∀ x, L x = ((1 : ℝ) - 2 * ((a x).val : ℝ)) * r x) (i : Option (Fin n)) :
    getVote hcard hα L (directionalDeriv hcard hα β a) β i = ((1 : ℝ) - 2 * ((a i).val : ℝ)) *
      r ((coordEquiv hcard hα).symm (coordEquiv hcard hα i + β)) := by
  let j := (coordEquiv hcard hα).symm (coordEquiv hcard hα i + β)
  have h1 := mul_getVote_directionalDeriv hcard hα L a β i
  change ((1 : ℝ) - 2 * ((a i).val : ℝ)) *
      getVote hcard hα L (directionalDeriv hcard hα β a) β i =
    ((1 : ℝ) - 2 * ((a j).val : ℝ)) * L j at h1
  have hL' : ((1 : ℝ) - 2 * ((a j).val : ℝ)) * L j = r j := by
    rw [hL j, ← mul_assoc, zmod_sign_sq, one_mul]
  have hmul : ((1 : ℝ) - 2 * ((a i).val : ℝ)) * (((1 : ℝ) - 2 * ((a i).val : ℝ)) *
      getVote hcard hα L (directionalDeriv hcard hα β a) β i) =
      ((1 : ℝ) - 2 * ((a i).val : ℝ)) * r j := by rw [h1, hL']
  rwa [← mul_assoc, zmod_sign_sq, one_mul] at hmul

end DerivativeLLRAndVote

/-! ### 3. Algorithms 1 and 2 and shift equivalence -/

section AlgorithmsAndShiftEquivalence

/-- Bitwise hard decision `â_i = 1[L_i < 0]` (Algorithms 1 and 2). -/
noncomputable def hardDecision {n : ℕ} (L : Option (Fin n) → ℝ) : Option (Fin n) → ZMod 2 :=
  fun i ↦ if L i < 0 then 1 else 0

theorem hardDecision_def {n : ℕ} (L : Option (Fin n) → ℝ) :
    hardDecision L = fun i ↦ if L i < 0 then 1 else 0 := (rfl)

@[simp]
theorem hardDecision_apply {n : ℕ} (L : Option (Fin n) → ℝ) (i : Option (Fin n)) :
    hardDecision L i = if L i < 0 then 1 else 0 := (rfl)

theorem hardDecision_eq_one_iff {n : ℕ} (L : Option (Fin n) → ℝ) (i : Option (Fin n)) :
    hardDecision L i = 1 ↔ L i < 0 := by
  rw [hardDecision_apply]; split_ifs with h <;> simp [h]

theorem hardDecision_eq_zero_iff {n : ℕ} (L : Option (Fin n) → ℝ) (i : Option (Fin n)) :
    hardDecision L i = 0 ↔ 0 ≤ L i := by
  rw [hardDecision_apply]; split_ifs with h <;> simp [h, not_lt.mp]

@[simp]
theorem hardDecision_zero (n : ℕ) : hardDecision (0 : Option (Fin n) → ℝ) = 0 := by
  ext i; simp [hardDecision_apply]

theorem hardDecision_bmsLLR_eq_one_iff {Y : Type*} {n : ℕ} (W : Y → ZMod 2 → ℝ)
    (y : Option (Fin n) → Y) (i : Option (Fin n)) (h0 : 0 < W (y i) 0) (h1 : 0 < W (y i) 1) :
    hardDecision (bmsLLR W y) i = 1 ↔ W (y i) 0 < W (y i) 1 := by
  rw [hardDecision_eq_one_iff, bmsLLR_neg_iff W y i h0 h1]

private lemma hardDecision_eq_of_pos_mul {n : ℕ} {L : Option (Fin n) → ℝ}
    {a : Option (Fin n) → ZMod 2} {i : Option (Fin n)}
    (hpos : 0 < ((1 : ℝ) - 2 * ((a i).val : ℝ)) * L i) :
    hardDecision L i = a i := by
  rcases zmod2_eq_zero_or_one (a i) with ha | ha <;> rw [ha] at hpos ⊢
  · norm_num [ZMod.val_zero] at hpos; exact (hardDecision_eq_zero_iff L i).mpr hpos.le
  · norm_num [ZMod.val_one] at hpos; exact (hardDecision_eq_one_iff L i).mpr hpos

/-- One iteration of Algorithm 1 (`alg:DD`), averaging soft votes over directions `B`. -/
noncomputable def ddStep {K : Type*} [Field K] [Fintype K] {n : ℕ} [NeZero n]
    (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n)
    (B : Finset K) (decoderDD : K → (Option (Fin n) → ℝ) → (Option (Fin n) → ZMod 2))
    (L : Option (Fin n) → ℝ) : Option (Fin n) → ℝ :=
  (1 / (#B : ℝ)) • ∑ β ∈ B, getVote hcard hα L (decoderDD β (derivativeLLR hcard hα L β)) β

theorem ddStep_def {K : Type*} [Field K] [Fintype K] {n : ℕ} [NeZero n]
    (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n)
    (B : Finset K) (decoderDD : K → (Option (Fin n) → ℝ) → (Option (Fin n) → ZMod 2))
    (L : Option (Fin n) → ℝ) :
    ddStep hcard hα B decoderDD L = (1 / (#B : ℝ)) •
      ∑ β ∈ B, getVote hcard hα L (decoderDD β (derivativeLLR hcard hα L β)) β := (rfl)

theorem ddStep_apply {K : Type*} [Field K] [Fintype K] {n : ℕ} [NeZero n]
    (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n)
    (B : Finset K) (decoderDD : K → (Option (Fin n) → ℝ) → (Option (Fin n) → ZMod 2))
    (L : Option (Fin n) → ℝ) (i : Option (Fin n)) :
    ddStep hcard hα B decoderDD L i = (1 / (#B : ℝ)) *
      ∑ β ∈ B, getVote hcard hα L (decoderDD β (derivativeLLR hcard hα L β)) β i := by
  rw [ddStep_def, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]

theorem ddStep_eq_of_forall_eq {K : Type*} [Field K] [Fintype K] {n : ℕ} [NeZero n]
    (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n) {B : Finset K}
    (hB_ne : B.Nonempty) (decoderDD : K → (Option (Fin n) → ℝ) → (Option (Fin n) → ZMod 2))
    (L v : Option (Fin n) → ℝ)
    (hv : ∀ β ∈ B, getVote hcard hα L (decoderDD β (derivativeLLR hcard hα L β)) β = v) :
    ddStep hcard hα B decoderDD L = v := by
  have hB_pos : (0 : ℝ) < (#B : ℝ) := Nat.cast_pos.mpr hB_ne.card_pos
  ext i
  rw [ddStep_apply]
  have hsum : ∑ β ∈ B, getVote hcard hα L (decoderDD β (derivativeLLR hcard hα L β)) β i =
      (#B : ℝ) * v i := by
    calc ∑ β ∈ B, getVote hcard hα L (decoderDD β (derivativeLLR hcard hα L β)) β i
        = ∑ _β ∈ B, v i := Finset.sum_congr rfl fun β hβ ↦ congrFun (hv β hβ) i
      _ = (#B : ℝ) * v i := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [hsum, one_div, inv_mul_cancel_left₀ hB_pos.ne']

/-- Algorithm 1 (`alg:DD`): iterative derivative decoding up to `Nmax` iterations, stopping as
soon as `H *ᵥ hardDecision L = 0`. -/
noncomputable def ddAlg {K ρ : Type*} [Field K] [Fintype K] [Fintype ρ] {n : ℕ} [NeZero n]
    (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n)
    (H : Matrix ρ (Option (Fin n)) (ZMod 2)) (B : Finset K)
    (decoderDD : K → (Option (Fin n) → ℝ) → (Option (Fin n) → ZMod 2)) :
    ℕ → (Option (Fin n) → ℝ) → (Option (Fin n) → ZMod 2)
  | 0, L => hardDecision L
  | N + 1, L =>
      let L' := ddStep hcard hα B decoderDD L
      let ahat := hardDecision L'
      if H *ᵥ ahat = 0 then ahat else ddAlg hcard hα H B decoderDD N L'

@[simp]
theorem ddAlg_zero {K ρ : Type*} [Field K] [Fintype K] [Fintype ρ] {n : ℕ} [NeZero n]
    (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n)
    (H : Matrix ρ (Option (Fin n)) (ZMod 2)) (B : Finset K)
    (decoderDD : K → (Option (Fin n) → ℝ) → (Option (Fin n) → ZMod 2))
    (L : Option (Fin n) → ℝ) :
    ddAlg hcard hα H B decoderDD 0 L = hardDecision L := (rfl)

theorem ddAlg_succ {K ρ : Type*} [Field K] [Fintype K] [Fintype ρ] {n : ℕ} [NeZero n]
    (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n)
    (H : Matrix ρ (Option (Fin n)) (ZMod 2)) (B : Finset K)
    (decoderDD : K → (Option (Fin n) → ℝ) → (Option (Fin n) → ZMod 2))
    (N : ℕ) (L : Option (Fin n) → ℝ) :
    ddAlg hcard hα H B decoderDD (N + 1) L =
      let L' := ddStep hcard hα B decoderDD L
      let ahat := hardDecision L'
      if H *ᵥ ahat = 0 then ahat else ddAlg hcard hα H B decoderDD N L' := (rfl)

/-- If every bit LLR agrees in sign with a codeword `a` (`H *ᵥ a = 0`) and each descendant
decoder recovers `Δ_β a`, Algorithm 1 returns `a` in a single iteration. -/
theorem ddAlg_one_step_of_exact {K ρ : Type*} [Field K] [Fintype K] [Fintype ρ] {n : ℕ} [NeZero n]
    (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n)
    (H : Matrix ρ (Option (Fin n)) (ZMod 2)) {B : Finset K} (hB_ne : B.Nonempty)
    (decoderDD : K → (Option (Fin n) → ℝ) → (Option (Fin n) → ZMod 2))
    {a : Option (Fin n) → ZMod 2} (ha : H *ᵥ a = 0) {L : Option (Fin n) → ℝ}
    (hsign : ∀ x, 0 < ((1 : ℝ) - 2 * ((a x).val : ℝ)) * L x)
    (hdec : ∀ β ∈ B, decoderDD β (derivativeLLR hcard hα L β) = directionalDeriv hcard hα β a)
    {Nmax : ℕ} (hN : 1 ≤ Nmax) :
    ddAlg hcard hα H B decoderDD Nmax L = a := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hN)
  have hB_pos : (0 : ℝ) < (#B : ℝ) := Nat.cast_pos.mpr hB_ne.card_pos
  have hhard : hardDecision (ddStep hcard hα B decoderDD L) = a := by
    ext i
    refine hardDecision_eq_of_pos_mul ?_
    rw [ddStep_apply, mul_comm (1 / (#B : ℝ)), ← mul_assoc, Finset.mul_sum]
    refine mul_pos ?_ (one_div_pos.mpr hB_pos)
    refine Finset.sum_pos (fun β hβ ↦ ?_) hB_ne
    rw [hdec β hβ, mul_getVote_directionalDeriv]
    exact hsign _
  rw [ddAlg_succ]
  dsimp only
  rw [hhard, ite_eq_left_iff]
  exact fun hne ↦ absurd ha hne

/-- One iteration of Algorithm 2 (`alg:DD2`), using a single direction-`1` decoder
`decoderDD1` and cyclic shifts. -/
noncomputable def mddStep {K : Type*} [Field K] [Fintype K] [DecidableEq K] {n : ℕ} [NeZero n]
    (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n)
    (B : Finset K) (decoderDD1 : (Option (Fin n) → ℝ) → (Option (Fin n) → ZMod 2))
    (L : Option (Fin n) → ℝ) : Option (Fin n) → ℝ :=
  (1 / (#B : ℝ)) • ∑ b : Fin n,
    if α ^ (b : ℕ) ∈ B then
      let Lb := ((extCyclicShift ℝ n).symm ^ (b : ℕ)) L
      (extCyclicShift ℝ n ^ (b : ℕ))
        (getVote hcard hα Lb (decoderDD1 (derivativeLLR hcard hα Lb 1)) 1)
    else 0

theorem mddStep_def {K : Type*} [Field K] [Fintype K] [DecidableEq K] {n : ℕ} [NeZero n]
    (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n)
    (B : Finset K) (decoderDD1 : (Option (Fin n) → ℝ) → (Option (Fin n) → ZMod 2))
    (L : Option (Fin n) → ℝ) :
    mddStep hcard hα B decoderDD1 L = (1 / (#B : ℝ)) • ∑ b : Fin n,
      if α ^ (b : ℕ) ∈ B then
        (extCyclicShift ℝ n ^ (b : ℕ)) (getVote hcard hα
          (((extCyclicShift ℝ n).symm ^ (b : ℕ)) L)
          (decoderDD1 (derivativeLLR hcard hα (((extCyclicShift ℝ n).symm ^ (b : ℕ)) L) 1)) 1)
      else 0 := (rfl)

theorem mddStep_apply {K : Type*} [Field K] [Fintype K] [DecidableEq K] {n : ℕ} [NeZero n]
    (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n)
    (B : Finset K) (decoderDD1 : (Option (Fin n) → ℝ) → (Option (Fin n) → ZMod 2))
    (L : Option (Fin n) → ℝ) (i : Option (Fin n)) :
    mddStep hcard hα B decoderDD1 L i = (1 / (#B : ℝ)) * ∑ b : Fin n,
      (if α ^ (b : ℕ) ∈ B then
        (extCyclicShift ℝ n ^ (b : ℕ)) (getVote hcard hα
          (((extCyclicShift ℝ n).symm ^ (b : ℕ)) L)
          (decoderDD1 (derivativeLLR hcard hα (((extCyclicShift ℝ n).symm ^ (b : ℕ)) L) 1)) 1)
      else 0) i := by
  rw [mddStep_def, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]

/-- Algorithm 2 (`alg:DD2`): iterative derivative decoding based on minimal derivative
descendants and cyclic shifts. -/
noncomputable def mddAlg {K ρ : Type*} [Field K] [Fintype K] [DecidableEq K] [Fintype ρ]
    {n : ℕ} [NeZero n] (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n)
    (H : Matrix ρ (Option (Fin n)) (ZMod 2)) (B : Finset K)
    (decoderDD1 : (Option (Fin n) → ℝ) → (Option (Fin n) → ZMod 2)) :
    ℕ → (Option (Fin n) → ℝ) → (Option (Fin n) → ZMod 2)
  | 0, L => hardDecision L
  | N + 1, L =>
      let L' := mddStep hcard hα B decoderDD1 L
      let ahat := hardDecision L'
      if H *ᵥ ahat = 0 then ahat else mddAlg hcard hα H B decoderDD1 N L'

@[simp]
theorem mddAlg_zero {K ρ : Type*} [Field K] [Fintype K] [DecidableEq K] [Fintype ρ]
    {n : ℕ} [NeZero n] (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n)
    (H : Matrix ρ (Option (Fin n)) (ZMod 2)) (B : Finset K)
    (decoderDD1 : (Option (Fin n) → ℝ) → (Option (Fin n) → ZMod 2))
    (L : Option (Fin n) → ℝ) :
    mddAlg hcard hα H B decoderDD1 0 L = hardDecision L := (rfl)

theorem mddAlg_succ {K ρ : Type*} [Field K] [Fintype K] [DecidableEq K] [Fintype ρ]
    {n : ℕ} [NeZero n] (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n)
    (H : Matrix ρ (Option (Fin n)) (ZMod 2)) (B : Finset K)
    (decoderDD1 : (Option (Fin n) → ℝ) → (Option (Fin n) → ZMod 2))
    (N : ℕ) (L : Option (Fin n) → ℝ) :
    mddAlg hcard hα H B decoderDD1 (N + 1) L =
      let L' := mddStep hcard hα B decoderDD1 L
      let ahat := hardDecision L'
      if H *ᵥ ahat = 0 then ahat else mddAlg hcard hα H B decoderDD1 N L' := (rfl)

private lemma extCyclicShift_pow_apply {F : Type*} [Semiring F] (n b : ℕ)
    (v : Option (Fin n) → F) (x : Option (Fin n)) :
    ((extCyclicShift F n) ^ b) v x = v (((extCyclicShiftPerm n).symm ^ b) x) := by
  induction b generalizing v with
  | zero => simp
  | succ b ih =>
    rw [pow_succ, mul_apply_eq_comp, ih, extCyclicShift_apply, pow_succ', Equiv.Perm.mul_apply]

private lemma extCyclicShift_symm_pow_pow {F : Type*} [Semiring F] (n b : ℕ)
    (v : Option (Fin n) → F) :
    ((extCyclicShift F n).symm ^ b) (((extCyclicShift F n) ^ b) v) = v := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ, pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
      LinearEquiv.symm_apply_apply, ih]

private lemma extCyclicShiftPerm_pow_symm_pow (n b : ℕ) (x : Option (Fin n)) :
    (extCyclicShiftPerm n ^ b) (((extCyclicShiftPerm n).symm ^ b) x) = x := by
  induction b generalizing x with
  | zero => simp
  | succ b ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, pow_succ, Equiv.Perm.mul_apply, ih,
      Equiv.apply_symm_apply]

private lemma coordEquiv_symm_pow_mul {K : Type*} [Field K] [Fintype K] {n : ℕ} [NeZero n]
    (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n) (b : ℕ) (y : K) :
    (coordEquiv hcard hα).symm (α ^ b * y) =
      (extCyclicShiftPerm n ^ b) ((coordEquiv hcard hα).symm y) :=
  (coordEquiv hcard hα).injective (by
    rw [Equiv.apply_symm_apply, coordEquiv_extCyclicShiftPerm_pow hcard hα,
      Equiv.apply_symm_apply])

/-- Shift equivariance for derivative LLRs: shifting `L^{α^b}` left by `b` equals
`derivativeLLR` of the `b`-shifted LLR vector in direction `1`. -/
theorem extCyclicShift_symm_pow_derivativeLLR {K : Type*} [Field K] [Fintype K] {n : ℕ} [NeZero n]
    (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n) (b : ℕ)
    (L : Option (Fin n) → ℝ) :
    ((extCyclicShift ℝ n).symm ^ b) (derivativeLLR hcard hα L (α ^ b)) =
      derivativeLLR hcard hα (((extCyclicShift ℝ n).symm ^ b) L) 1 := by
  ext x
  rw [extCyclicShift_symm_pow_apply, derivativeLLR_apply, derivativeLLR_apply,
    extCyclicShift_symm_pow_apply, extCyclicShift_symm_pow_apply,
    coordEquiv_extCyclicShiftPerm_pow hcard hα]
  have hmul : α ^ b * coordEquiv hcard hα x + α ^ b = α ^ b * (coordEquiv hcard hα x + 1) := by
    ring
  rw [hmul, coordEquiv_symm_pow_mul hcard hα]

/-- Shift equivariance for soft voting: right-shifting the direction-`1` vote by `b` recovers
the direction-`α^b` soft vote. -/
theorem extCyclicShift_pow_getVote {K : Type*} [Field K] [Fintype K] {n : ℕ} [NeZero n]
    (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n) (b : ℕ)
    (L : Option (Fin n) → ℝ) (ahat : Option (Fin n) → ZMod 2) :
    (extCyclicShift ℝ n ^ b) (getVote hcard hα (((extCyclicShift ℝ n).symm ^ b) L)
        (((extCyclicShift (ZMod 2) n).symm ^ b) ahat) 1) =
      getVote hcard hα L ahat (α ^ b) := by
  ext x
  rw [extCyclicShift_pow_apply, getVote_apply, getVote_apply, extCyclicShift_symm_pow_apply,
    extCyclicShiftPerm_pow_symm_pow, extCyclicShift_symm_pow_apply]
  have hcoord : (extCyclicShiftPerm n ^ b)
      ((coordEquiv hcard hα).symm
        (coordEquiv hcard hα (((extCyclicShiftPerm n).symm ^ b) x) + 1)) =
      (coordEquiv hcard hα).symm (coordEquiv hcard hα x + α ^ b) := by
    apply (coordEquiv hcard hα).injective
    rw [coordEquiv_extCyclicShiftPerm_pow hcard hα, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, mul_add, mul_one, ← coordEquiv_extCyclicShiftPerm_pow hcard hα,
      extCyclicShiftPerm_pow_symm_pow]
  rw [hcoord]

/-- Single-iteration equivalence of Algorithm 2 and Algorithm 1 whenever `B ⊆ Kˣ` and
`decoderDD (α ^ b)` is the `b`-right-shifted `decoderDD1` on `b`-left-shifted LLRs. -/
theorem mddStep_eq_ddStep {K : Type*} [Field K] [Fintype K] [DecidableEq K] {n : ℕ} [NeZero n]
    (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n)
    {B : Finset K} (hB_nz : ∀ β ∈ B, β ≠ 0)
    (decoderDD : K → (Option (Fin n) → ℝ) → (Option (Fin n) → ZMod 2))
    (decoderDD1 : (Option (Fin n) → ℝ) → (Option (Fin n) → ZMod 2))
    (hdec : ∀ (b : Fin n) (L' : Option (Fin n) → ℝ), α ^ (b : ℕ) ∈ B →
      decoderDD (α ^ (b : ℕ)) L' = (extCyclicShift (ZMod 2) n ^ (b : ℕ))
        (decoderDD1 (((extCyclicShift ℝ n).symm ^ (b : ℕ)) L')))
    (L : Option (Fin n) → ℝ) :
    mddStep hcard hα B decoderDD1 L = ddStep hcard hα B decoderDD L := by
  rw [mddStep_def, ddStep_def]
  congr 1
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun b _ ↦ α ^ (b : ℕ)) (fun b hb ↦ (Finset.mem_filter.mp hb).2)
    (fun b₁ _ b₂ _ h12 ↦ Fin.ext (hα.pow_inj b₁.2 b₂.2 h12))
    (fun β hβ ↦ ?_) (fun b hb ↦ ?_)
  · obtain ⟨k, hk, rfl⟩ := exists_pow_eq_of_ne_zero hcard hα (hB_nz β hβ)
    exact ⟨⟨k, hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hβ⟩, rfl⟩
  · have hbB : α ^ (b : ℕ) ∈ B := (Finset.mem_filter.mp hb).2
    have hshiftL : derivativeLLR hcard hα (((extCyclicShift ℝ n).symm ^ (b : ℕ)) L) 1 =
        ((extCyclicShift ℝ n).symm ^ (b : ℕ)) (derivativeLLR hcard hα L (α ^ (b : ℕ))) :=
      (extCyclicShift_symm_pow_derivativeLLR hcard hα b L).symm
    have hdec_eq := hdec b (derivativeLLR hcard hα L (α ^ (b : ℕ))) hbB
    have hab : decoderDD1 (derivativeLLR hcard hα (((extCyclicShift ℝ n).symm ^ (b : ℕ)) L) 1) =
        ((extCyclicShift (ZMod 2) n).symm ^ (b : ℕ))
          (decoderDD (α ^ (b : ℕ)) (derivativeLLR hcard hα L (α ^ (b : ℕ)))) := by
      rw [hshiftL, hdec_eq, extCyclicShift_symm_pow_pow]
    rw [hab, extCyclicShift_pow_getVote]

/-- Full algorithm equivalence `mddAlg = ddAlg` across `Nmax` iterations. -/
theorem mddAlg_eq_ddAlg {K ρ : Type*} [Field K] [Fintype K] [DecidableEq K] [Fintype ρ]
    {n : ℕ} [NeZero n] (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n)
    (H : Matrix ρ (Option (Fin n)) (ZMod 2)) {B : Finset K} (hB_nz : ∀ β ∈ B, β ≠ 0)
    (decoderDD : K → (Option (Fin n) → ℝ) → (Option (Fin n) → ZMod 2))
    (decoderDD1 : (Option (Fin n) → ℝ) → (Option (Fin n) → ZMod 2))
    (hdec : ∀ (b : Fin n) (L' : Option (Fin n) → ℝ), α ^ (b : ℕ) ∈ B →
      decoderDD (α ^ (b : ℕ)) L' = (extCyclicShift (ZMod 2) n ^ (b : ℕ))
        (decoderDD1 (((extCyclicShift ℝ n).symm ^ (b : ℕ)) L')))
    (Nmax : ℕ) (L : Option (Fin n) → ℝ) :
    mddAlg hcard hα H B decoderDD1 Nmax L = ddAlg hcard hα H B decoderDD Nmax L := by
  induction Nmax generalizing L with
  | zero => rfl
  | succ N ih =>
    rw [mddAlg_succ, ddAlg_succ]
    dsimp only
    rw [mddStep_eq_ddStep hcard hα hB_nz decoderDD decoderDD1 hdec L]
    split_ifs
    · rfl
    · exact ih _

end AlgorithmsAndShiftEquivalence

/-! ### 4. Computational complexity (Proposition 6 and Section 5.3 OSD(1)) -/

section Complexity

/-- Floating-point operations consumed by one iteration of derivative decoding
(Proposition 6, `prop:complexity`): `5 * |B| * len + |B| * Ω`. -/
def ddIterationFlops (cardB len Ω : ℕ) : ℕ :=
  5 * cardB * len + cardB * Ω

theorem ddIterationFlops_def (cardB len Ω : ℕ) :
    ddIterationFlops cardB len Ω = 5 * cardB * len + cardB * Ω := (rfl)

/-- Derivation of Proposition 6 (`prop:complexity`): `cardB * (4 * len + Ω) + cardB * len` equals
`5 * cardB * len + cardB * Ω`. -/
theorem ddIterationFlops_eq (cardB len Ω : ℕ) :
    cardB * (4 * len + Ω) + cardB * len = ddIterationFlops cardB len Ω := by
  rw [ddIterationFlops_def]; ring

/-- Concrete complexity checks for the `(64, 45)` eBCH code with DD(63)-SPA and DD(16)-SPA
(Section 4.3). -/
theorem ebch64_45_complexity_checks (nSPA omegaSPA : ℕ) (omegaReal : ℝ) :
    ddIterationFlops 63 64 (nSPA * omegaSPA) = 320 * 63 + 63 * nSPA * omegaSPA ∧
      ddIterationFlops 63 64 (nSPA * omegaSPA) = 20160 + 63 * nSPA * omegaSPA ∧
      ddIterationFlops 16 64 (nSPA * omegaSPA) = 320 * 16 + 16 * nSPA * omegaSPA ∧
      ddIterationFlops 16 64 (nSPA * omegaSPA) = 5120 + 16 * nSPA * omegaSPA ∧
      (1.00 : ℝ) * (320 * 63 + 63 * 1.16 * omegaReal) = 20160 + 73.08 * omegaReal ∧
      |(63 : ℝ) * 1.16 - 73| < 1 / 2 ∧
      (1.00 : ℝ) * (320 * 16 + 16 * 1.16 * omegaReal) = 5120 + 18.56 * omegaReal ∧
      |(16 : ℝ) * 1.16 - 19| < 1 / 2 := by
  refine ⟨?_, ?_, ?_, ?_, by norm_num, by norm_num, by norm_num, by norm_num⟩ <;>
    · rw [ddIterationFlops_def]; ring

/-- Floating-point operations for decoding an `(nD, kD1)` minimal derivative descendant via
OSD(1) (Section 5.3). -/
noncomputable def osd1Flops (nD kD1 : ℕ) : ℝ :=
  (nD : ℝ) * Real.logb 2 nD + (kD1 : ℝ) * ((nD : ℝ) - kD1)

theorem osd1Flops_def (nD kD1 : ℕ) :
    osd1Flops nD kD1 = (nD : ℝ) * Real.logb 2 nD + (kD1 : ℝ) * ((nD : ℝ) - kD1) := (rfl)

theorem osd1Flops_nonneg {nD kD1 : ℕ} (hnD : 1 ≤ nD) (hk : kD1 ≤ nD) :
    0 ≤ osd1Flops nD kD1 := by
  rw [osd1Flops_def]
  have hlog : 0 ≤ Real.logb 2 (nD : ℝ) := Real.logb_nonneg one_lt_two (Nat.one_le_cast.mpr hnD)
  have hsub : 0 ≤ (nD : ℝ) - kD1 := sub_nonneg.mpr (Nat.cast_le.mpr hk)
  positivity

theorem osd1Flops_pow_two (m kD1 : ℕ) :
    osd1Flops (2 ^ m) kD1 = (2 ^ m : ℝ) * m + (kD1 : ℝ) * ((2 ^ m : ℝ) - kD1) := by
  rw [osd1Flops_def, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
    Real.logb_self_eq_one one_lt_two, mul_one]

/-- Floating-point operations per iteration of DD(`cardB`)-OSD(1) on a length-`n` code with
descendant parameters `(lenD, kD1)` (Section 5.3). -/
noncomputable def ddOsd1IterationFlops (cardB n lenD kD1 : ℕ) : ℝ :=
  (cardB : ℝ) * (5 * (n : ℝ)) + (cardB : ℝ) * osd1Flops lenD kD1

theorem ddOsd1IterationFlops_def (cardB n lenD kD1 : ℕ) :
    ddOsd1IterationFlops cardB n lenD kD1 =
      (cardB : ℝ) * (5 * (n : ℝ)) + (cardB : ℝ) * osd1Flops lenD kD1 := (rfl)

theorem ddOsd1IterationFlops_eq (cardB n lenD kD1 : ℕ) :
    (ddIterationFlops cardB n 0 : ℝ) + (cardB : ℝ) * osd1Flops lenD kD1 =
      ddOsd1IterationFlops cardB n lenD kD1 := by
  rw [ddIterationFlops_def, ddOsd1IterationFlops_def]
  push_cast
  ring

theorem ddOsd1IterationFlops_nonneg {cardB n lenD kD1 : ℕ} (hD : 1 ≤ lenD) (hk : kD1 ≤ lenD) :
    0 ≤ ddOsd1IterationFlops cardB n lenD kD1 := by
  rw [ddOsd1IterationFlops_def]
  have h1 := osd1Flops_nonneg hD hk
  positivity

/-- Concrete complexity checks for the `(256, 79)` eBCH code comparing DD(255)-OSD(1),
DD(32)-OSD(1), and OSD(3) (Section 5.3). -/
theorem ebch256_79_complexity_checks :
    (Nat.choose 79 3 + Nat.choose 79 2 + Nat.choose 79 1) * 176 + 256 * 8 = 14476112 ∧
      (1.02 : ℝ) * 255 * 1280 + 1.02 * (255 * 8 + 255 * 176 * 79) = 3951439.2 ∧
      (1.03 : ℝ) * 32 * 1280 + 1.03 * (32 * 8 + 32 * 176 * 79) = 500728.32 ∧
      ddOsd1IterationFlops 255 256 256 31 = 2627265 ∧
      ddOsd1IterationFlops 32 256 256 31 = 329696 ∧
      ddOsd1IterationFlops 255 256 128 31 = 1321665 ∧
      ddOsd1IterationFlops 32 256 128 31 = 165856 ∧
      (1.02 : ℝ) * ddOsd1IterationFlops 255 256 256 31 < 14476112 ∧
      (1.03 : ℝ) * ddOsd1IterationFlops 32 256 256 31 < 14476112 := by
  have hc3 : Nat.choose 79 3 = 79079 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]; decide
  have hc2 : Nat.choose 79 2 = 3081 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]; decide
  have hc1 : Nat.choose 79 1 = 79 := Nat.choose_one_right 79
  have hosd256 : osd1Flops 256 31 = 9023 := by
    rw [show (256 : ℕ) = 2 ^ 8 by norm_num, osd1Flops_pow_two]; norm_num
  have hosd128 : osd1Flops 128 31 = 3903 := by
    rw [show (128 : ℕ) = 2 ^ 7 by norm_num, osd1Flops_pow_two]; norm_num
  simp only [ddOsd1IterationFlops_def, hosd256, hosd128, hc3, hc2, hc1]
  norm_num

end Complexity

end Papers.arxiv_2209_09051
