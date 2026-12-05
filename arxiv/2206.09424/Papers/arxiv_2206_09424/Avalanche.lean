module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Fahad Khan, Khalid Saleem,
   Mohammed Alotaibi, Mohammad Mazyad Hazzazi, Eid Rehman, Aaqif Afzaal Abbasi, Muhammad Asif
   Gondal, "Construction and Optimization of TRNG Based Substitution Boxes for Block Encryption
   Algorithms", arXiv:2206.09424, https://arxiv.org/abs/2206.09424, DOI:
   https://doi.org/10.32604/cmc.2022.027655. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_09424.Defs
public import CslibFrontier.Foundations.BooleanAnalysis.Influence
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strict Avalanche and Bit Independence Criteria (`arXiv:2206.09424`, §§4.2–4.3)

This module formalizes the Strict Avalanche Criterion (Section 4.2, Eqs. (3)–(4)) and the Bit
Independence Criterion (Section 4.3, Eqs. (5)–(6)) of Khan et al. (`arXiv:2206.09424`), proving
an exact bridge between the SAC dependence matrix `Q_{r,w}(S)` and Boolean coordinate influence
`Cslib.BitString.influence` from `CslibFrontier.Foundations.BooleanAnalysis.Influence`.

## Main definitions

* `Papers.arxiv_2206_09424.sacCount`, `Papers.arxiv_2206_09424.sacEntry`: SAC dependence matrix
  `Q_{r,w}(S) = 2^(-n) ∑_x (S(x)_w ⊕ S(x ⊕ e_r)_w)`.
* `Papers.arxiv_2206_09424.sacMean`, `Papers.arxiv_2206_09424.sacOffset`: mean dependence entry
  and mean absolute offset `S(g) = (1 / n²) ∑_{r, w} |1/2 - Q_{r,w}(g)|` (Eq. (3)).
* `Papers.arxiv_2206_09424.avalancheVar`, `Papers.arxiv_2206_09424.boolCentered`,
  `Papers.arxiv_2206_09424.boolCorr`: avalanche variables and Pearson sample correlation.
* `Papers.arxiv_2206_09424.bicPair`, `Papers.arxiv_2206_09424.bicScore`,
  `Papers.arxiv_2206_09424.bicSacCount`, `Papers.arxiv_2206_09424.bicSacMean`: BIC correlation
  metrics (Eqs. (5)–(6)) and average BIC-SAC score (Section 4.3, `paper.md:266`).

## Main results

* `Papers.arxiv_2206_09424.sacEntry_eq_influence`: `Q_{r,w}(S)` equals `Cslib.BitString.influence`
  of input coordinate `r` on output coordinate `S · w`.
* `Papers.arxiv_2206_09424.sacEntry_eq_sum_fourierCoeff_sq`: spectral formula for `Q_{r,w}(S)`.
* `Papers.arxiv_2206_09424.sacOffset_eq_zero_iff` and
  `Papers.arxiv_2206_09424.abs_half_sub_sacMean_le_sacOffset`: exact SAC characterization and
  mean-vs-offset inequality.
* `Papers.arxiv_2206_09424.abs_boolCorr_le_one`: Cauchy–Schwarz bound `|corr(u, v)| ≤ 1`.
* `Papers.arxiv_2206_09424.boolCorr_self_eq_one_of_nonconst`: self-correlation equals `1` on any
  non-constant Boolean function, demonstrating why `j ≠ k` is necessary in Eq. (6).
-/

public section

namespace Papers.arxiv_2206_09424

open Cslib Cslib.BitString Finset

/-! ### Strict Avalanche Criterion — SAC (Section 4.2, Eqs. (3)–(4)) -/

/-- Exact integer avalanche count `∑_{x ∈ 𝔽₂ⁿ} (S(x)_w ⊕ S(x ⊕ e_r)_w)` for input bit `r` and
output bit `w`. -/
def sacCount {n m : ℕ} (S : SBox n m) (r : Fin n) (w : Fin m) : ℕ :=
  #(Finset.univ.filter fun x : BitString n ↦ (S x w ^^ S (x + unitVec r) w) = true)

/-- Cardinality formula for `sacCount`. -/
theorem sacCount_eq_card {n m : ℕ} (S : SBox n m) (r : Fin n) (w : Fin m) :
    sacCount S r w =
      #(Finset.univ.filter fun x : BitString n ↦ (S x w ^^ S (x + unitVec r) w) = true) := by
  rfl

/-- Entry `Q_{r,w}(S)` of the SAC dependence matrix (Section 4.2, `paper.md:243`):
`Q_{r,w}(S) = 2^(-n) ∑_{x ∈ 𝔽₂ⁿ} (S(x)_w ⊕ S(x ⊕ e_r)_w)`. -/
noncomputable def sacEntry {n m : ℕ} (S : SBox n m) (r : Fin n) (w : Fin m) : ℝ :=
  (sacCount S r w : ℝ) / (2 : ℝ) ^ n

/-- Evaluation formula for `sacEntry`. -/
theorem sacEntry_eq_div {n m : ℕ} (S : SBox n m) (r : Fin n) (w : Fin m) :
    sacEntry S r w = (sacCount S r w : ℝ) / (2 : ℝ) ^ n := by
  rfl

/-- **SAC–Influence Bridge**: entry `Q_{r,w}(S)` of the SAC dependence matrix is identically the
Boolean coordinate influence `Cslib.BitString.influence r (fun x ↦ signVal (S x w))`. -/
theorem sacEntry_eq_influence {n m : ℕ} (S : SBox n m) (r : Fin n) (w : Fin m) :
    sacEntry S r w = BitString.influence r (fun x ↦ signVal (S x w)) := by
  rw [BitString.influence_signVal, Finset.expect_eq_sum_div_card, Finset.card_univ,
    BitString.card, Nat.cast_pow, Nat.cast_ofNat, sacEntry, sacCount]
  congr 1
  rw [← Finset.sum_boole]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [add_unitVec_eq_update]
  cases S x w <;> cases S (Function.update x r (!x r)) w <;> simp

/-- **Spectral formula for the SAC dependence matrix**: `Q_{r,w}(S)` equals the Fourier weight
of `signVal ∘ (S · w)` on subsets containing `r`. -/
theorem sacEntry_eq_sum_fourierCoeff_sq {n m : ℕ} (S : SBox n m) (r : Fin n) (w : Fin m) :
    sacEntry S r w =
      ∑ T : Finset (Fin n) with r ∈ T, BitString.fourierCoeff (fun x ↦ signVal (S x w)) T ^ 2 := by
  rw [sacEntry_eq_influence, BitString.influence_eq_sum_fourierCoeff_sq]

/-- Every SAC dependence entry is nonnegative. -/
theorem sacEntry_nonneg {n m : ℕ} (S : SBox n m) (r : Fin n) (w : Fin m) :
    0 ≤ sacEntry S r w := by
  rw [sacEntry_eq_influence]
  exact BitString.influence_nonneg r _

/-- Every SAC dependence entry is at most `1`. -/
theorem sacEntry_le_one {n m : ℕ} (S : SBox n m) (r : Fin n) (w : Fin m) :
    sacEntry S r w ≤ 1 := by
  rw [sacEntry_eq_influence]
  exact BitString.influence_signVal_le_one (fun x ↦ S x w) r

/-- Mean entry of the SAC dependence matrix `(1 / (n * m)) ∑_{r, w} Q_{r,w}(S)` (reported as
`0.501465` for Optimized Sbox-3 in Section 4.2, `paper.md:237`). -/
noncomputable def sacMean {n m : ℕ} (S : SBox n m) : ℝ :=
  (∑ r : Fin n, ∑ w : Fin m, sacEntry S r w) / ((n : ℝ) * (m : ℝ))

/-- Evaluation formula for `sacMean` directly in terms of integer counts `sacCount`. -/
theorem sacMean_eq_sum_sacCount {n m : ℕ} (S : SBox n m) :
    sacMean S =
      ((∑ r : Fin n, ∑ w : Fin m, sacCount S r w : ℕ) : ℝ) /
        ((2 : ℝ) ^ n * ((n : ℝ) * (m : ℝ))) := by
  unfold sacMean sacEntry
  simp only [← Finset.sum_div, div_div, Nat.cast_sum]

/-- Mean absolute SAC offset `S(g) = (1 / n²) ∑_{r, w} |1/2 - Q_{r,w}(g)|` (Section 4.2, Eq. (3),
`paper.md:240`). -/
noncomputable def sacOffset {n : ℕ} (S : SBox n n) : ℝ :=
  (∑ r : Fin n, ∑ w : Fin n, |(1 / 2 : ℝ) - sacEntry S r w|) / ((n : ℝ) ^ 2)

/-- Evaluation formula for `sacOffset` in terms of integer counts `sacCount` (for `1 ≤ n`). -/
theorem sacOffset_eq_sum_sacCount {n : ℕ} (hn : 1 ≤ n) (S : SBox n n) :
    sacOffset S =
      ((∑ r : Fin n, ∑ w : Fin n, ((2 ^ (n - 1) : ℤ) - (sacCount S r w : ℤ)).natAbs : ℕ) : ℝ) /
        ((2 : ℝ) ^ n * (n : ℝ) ^ 2) := by
  unfold sacOffset sacEntry
  have hpow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hterm (r w : Fin n) :
      |(1 / 2 : ℝ) - (sacCount S r w : ℝ) / (2 : ℝ) ^ n| =
        (((2 ^ (n - 1) : ℤ) - (sacCount S r w : ℤ)).natAbs : ℝ) / (2 : ℝ) ^ n := by
    have hsub :
        (1 / 2 : ℝ) - (sacCount S r w : ℝ) / (2 : ℝ) ^ n =
          (((2 ^ (n - 1) : ℤ) - (sacCount S r w : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ n := by
      push_cast
      rw [hpow]
      have hne : ((2 : ℝ) ^ (n - 1)) ≠ 0 := pow_ne_zero _ two_ne_zero
      field_simp [hne]
    rw [hsub, abs_div, abs_of_pos hpos, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  simp_rw [hterm, ← Finset.sum_div, div_div, Nat.cast_sum]

/-- The SAC offset is always nonnegative. -/
theorem sacOffset_nonneg {n : ℕ} (S : SBox n n) : 0 ≤ sacOffset S := by
  unfold sacOffset
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (sq_nonneg _)

/-- The SAC offset is at most `1 / 2` (for `1 ≤ n`). -/
theorem sacOffset_le_half {n : ℕ} (hn : 1 ≤ n) (S : SBox n n) : sacOffset S ≤ 1 / 2 := by
  unfold sacOffset
  have hnpos : (0 : ℝ) < (n : ℝ) ^ 2 := by
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    positivity
  rw [div_le_iff₀ hnpos]
  calc
    ∑ r : Fin n, ∑ w : Fin n, |(1 / 2 : ℝ) - sacEntry S r w|
      ≤ ∑ _r : Fin n, ∑ _w : Fin n, (1 / 2 : ℝ) := by
        refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun w _ ↦ ?_
        rw [abs_le]
        constructor <;> linarith [sacEntry_nonneg S r w, sacEntry_le_one S r w]
    _ = 1 / 2 * (n : ℝ) ^ 2 := by
        simp [sq]
        ring

/-- For `1 ≤ n`, `sacOffset S = 0` iff every dependence entry equals the ideal value `1 / 2`. -/
theorem sacOffset_eq_zero_iff {n : ℕ} (hn : 1 ≤ n) (S : SBox n n) :
    sacOffset S = 0 ↔ ∀ r w : Fin n, sacEntry S r w = 1 / 2 := by
  have hnpos : ((n : ℝ) ^ 2) ≠ 0 := by
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    positivity
  unfold sacOffset
  rw [div_eq_zero_iff, or_iff_left hnpos,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _]
  constructor
  · intro h r w
    have hr := h r (Finset.mem_univ r)
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _] at hr
    have hw := hr w (Finset.mem_univ w)
    rw [abs_eq_zero, sub_eq_zero] at hw
    exact hw.symm
  · intro h r _
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    rw [h r w, sub_self, abs_zero]

/-- **Mean-vs-offset triangle inequality**: `|1/2 - sacMean S| ≤ sacOffset S` (for `1 ≤ n`). -/
theorem abs_half_sub_sacMean_le_sacOffset {n : ℕ} (hn : 1 ≤ n) (S : SBox n n) :
    |(1 / 2 : ℝ) - sacMean S| ≤ sacOffset S := by
  have hnpos : (0 : ℝ) < (n : ℝ) ^ 2 := by
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    positivity
  have hne : ((n : ℝ) ^ 2) ≠ 0 := hnpos.ne'
  have hrew :
      (1 / 2 : ℝ) - sacMean S =
        (∑ r : Fin n, ∑ w : Fin n, ((1 / 2 : ℝ) - sacEntry S r w)) / (n : ℝ) ^ 2 := by
    unfold sacMean
    have hconst : (∑ _r : Fin n, ∑ _w : Fin n, (1 / 2 : ℝ)) = (1 / 2 : ℝ) * (n : ℝ) ^ 2 := by
      simp [sq]
      ring
    simp only [Finset.sum_sub_distrib, hconst, sub_div]
    rw [mul_div_cancel_right₀ _ hne, sq]
  rw [hrew, abs_div, abs_of_pos hnpos]
  unfold sacOffset
  refine div_le_div_of_nonneg_right ?_ hnpos.le
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun r _ ↦ Finset.abs_sum_le_sum_abs _ _)

/-! ### Bit Independence Criterion — BIC (Section 4.3, Eqs. (5)–(6)) -/

/-- The avalanche variable `b_j^{e_i}(x) = S(x)_j ⊕ S(x ⊕ e_i)_j` (Section 4.3, `paper.md:252`). -/
def avalancheVar {n m : ℕ} (S : SBox n m) (i : Fin n) (j : Fin m) : BooleanFunction n :=
  fun x ↦ S x j ^^ S (x + unitVec i) j

/-- Pointwise evaluation of `avalancheVar`. -/
theorem avalancheVar_apply {n m : ℕ} (S : SBox n m) (i : Fin n) (j : Fin m) (x : BitString n) :
    avalancheVar S i j x = (S x j ^^ S (x + unitVec i) j) := by
  rfl

/-- Centered real value of a Boolean function `u`: `u(x) - 𝔼[u]`. -/
noncomputable def boolCentered {n : ℕ} (u : BooleanFunction n) (x : BitString n) : ℝ :=
  bitVal ℝ (u x) - (∑ y : BitString n, bitVal ℝ (u y)) / (2 : ℝ) ^ n

/-- Pearson sample correlation coefficient `corr(u, v)` between two Boolean functions on `𝔽₂ⁿ`,
defined as `0` when either function has zero variance (is constant). -/
noncomputable def boolCorr {n : ℕ} (u v : BooleanFunction n) : ℝ :=
  let num := ∑ x : BitString n, boolCentered u x * boolCentered v x
  let du := Real.sqrt (∑ x : BitString n, boolCentered u x ^ 2)
  let dv := Real.sqrt (∑ x : BitString n, boolCentered v x ^ 2)
  if du * dv = 0 then 0 else num / (du * dv)

/-- Pearson correlation is symmetric in its two Boolean arguments. -/
theorem boolCorr_symm {n : ℕ} (u v : BooleanFunction n) :
    boolCorr u v = boolCorr v u := by
  unfold boolCorr
  have hnum :
      (∑ x : BitString n, boolCentered u x * boolCentered v x) =
        ∑ x : BitString n, boolCentered v x * boolCentered u x :=
    Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
  simp only [hnum, mul_comm (Real.sqrt (∑ x : BitString n, boolCentered u x ^ 2))]

/-- **Cauchy–Schwarz correlation bound**: `|boolCorr u v| ≤ 1` for all Boolean functions `u, v`. -/
theorem abs_boolCorr_le_one {n : ℕ} (u v : BooleanFunction n) :
    |boolCorr u v| ≤ 1 := by
  unfold boolCorr
  dsimp only
  set num := ∑ x : BitString n, boolCentered u x * boolCentered v x
  set su := ∑ x : BitString n, boolCentered u x ^ 2
  set sv := ∑ x : BitString n, boolCentered v x ^ 2
  set du := Real.sqrt su
  set dv := Real.sqrt sv
  split_ifs with hzero
  · simp
  · have hsu : 0 ≤ su := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsv : 0 ≤ sv := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hden_nn : 0 ≤ du * dv := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hden_pos : 0 < du * dv := lt_of_le_of_ne hden_nn (Ne.symm hzero)
    rw [abs_div, abs_of_pos hden_pos, div_le_one hden_pos]
    have hcs : num ^ 2 ≤ su * sv :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (boolCentered u) (boolCentered v)
    have hden_sq : (du * dv) ^ 2 = su * sv := by
      rw [mul_pow, Real.sq_sqrt hsu, Real.sq_sqrt hsv]
    rw [← hden_sq] at hcs
    have hsq : |num| ^ 2 ≤ (du * dv) ^ 2 := by
      rwa [sq_abs]
    nlinarith [abs_nonneg num, hden_nn]

/-- **Self-correlation of a non-constant Boolean function equals `1`**: if `u` attains both `false`
and `true`, then `boolCorr u u = 1`. This shows why Eq. (6) of Section 4.3 requires `j ≠ k`
(taking `j = k` yields `BIC(h) = 1` whenever any avalanche variable is non-constant). -/
theorem boolCorr_self_eq_one_of_nonconst {n : ℕ} {u : BooleanFunction n}
    (hnc : ∃ x y : BitString n, u x ≠ u y) :
    boolCorr u u = 1 := by
  obtain ⟨x₀, y₀, hxy⟩ := hnc
  set su := ∑ x : BitString n, boolCentered u x ^ 2
  have hsu_pos : 0 < su := by
    have hnn : ∀ x ∈ (Finset.univ : Finset (BitString n)), 0 ≤ boolCentered u x ^ 2 :=
      fun _ _ ↦ sq_nonneg _
    by_contra hle
    have hzero : su = 0 := le_antisymm (not_lt.mp hle) (Finset.sum_nonneg hnn)
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hzero
    have hx := sq_eq_zero_iff.mp (hall x₀ (Finset.mem_univ x₀))
    have hy := sq_eq_zero_iff.mp (hall y₀ (Finset.mem_univ y₀))
    have heq : bitVal ℝ (u x₀) = bitVal ℝ (u y₀) := by
      unfold boolCentered at hx hy
      linarith
    cases h1 : u x₀ <;> cases h2 : u y₀ <;> simp_all
  unfold boolCorr
  dsimp only
  have hnum : (∑ x : BitString n, boolCentered u x * boolCentered u x) = su := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    ring
  have hden : Real.sqrt su * Real.sqrt su = su := Real.mul_self_sqrt hsu_pos.le
  rw [hnum, show (∑ x : BitString n, boolCentered u x ^ 2) = su from rfl, hden]
  simp only [hsu_pos.ne', ↓reduceIte]
  exact div_self hsu_pos.ne'

/-- Pairwise Bit Independence Criterion `BIC(b_j, b_k) = max_i |corr(b_j^{e_i}, b_k^{e_i})|`
(Section 4.3, Eq. (5), `paper.md:255`, correcting the printed second index `b_j^{e_i'}` to
`b_k^{e_i}`). -/
noncomputable def bicPair {n m : ℕ} (S : SBox n m) (j k : Fin m) : ℝ :=
  Finset.univ.fold max (0 : ℝ) fun i : Fin n ↦
    |boolCorr (avalancheVar S i j) (avalancheVar S i k)|

private theorem fold_max_nonneg {α : Type*} (s : Finset α) (f : α → ℝ) :
    0 ≤ s.fold max (0 : ℝ) f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    exact le_max_of_le_right ih

private theorem fold_max_le {α : Type*} (s : Finset α) (f : α → ℝ) {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ a ∈ s, f a ≤ c) :
    s.fold max (0 : ℝ) f ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    exact max_le (hf a (Finset.mem_insert_self a s))
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private theorem le_fold_max {α : Type*} (s : Finset α) (f : α → ℝ) {a : α} (ha : a ∈ s) :
    f a ≤ s.fold max (0 : ℝ) f := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd ha (Finset.notMem_empty a)
  | insert b s hb ih =>
    rw [Finset.fold_insert hb]
    rcases Finset.mem_insert.mp ha with rfl | hmem
    · exact le_max_left _ _
    · exact le_max_of_le_right (ih hmem)

/-- `bicPair` is always nonnegative. -/
theorem bicPair_nonneg {n m : ℕ} (S : SBox n m) (j k : Fin m) : 0 ≤ bicPair S j k :=
  fold_max_nonneg _ _

/-- `bicPair` is always at most `1`. -/
theorem bicPair_le_one {n m : ℕ} (S : SBox n m) (j k : Fin m) : bicPair S j k ≤ 1 :=
  fold_max_le _ _ zero_le_one fun _ _ ↦ abs_boolCorr_le_one _ _

/-- `bicPair` is symmetric in the two output bit indices `j` and `k`. -/
theorem bicPair_symm {n m : ℕ} (S : SBox n m) (j k : Fin m) :
    bicPair S j k = bicPair S k j := by
  unfold bicPair
  have hfun :
      (fun i : Fin n ↦ |boolCorr (avalancheVar S i j) (avalancheVar S i k)|) =
        fun i : Fin n ↦ |boolCorr (avalancheVar S i k) (avalancheVar S i j)| :=
    funext fun i ↦ congrArg abs (boolCorr_symm _ _)
  rw [hfun]

/-- If output bit `j` has at least one non-constant avalanche variable, then `bicPair S j j = 1`
(demonstrating why the diagonal `j = k` must be excluded from Eq. (6)). -/
theorem bicPair_self_eq_one_of_nonconst {n m : ℕ} (S : SBox n m) (j : Fin m)
    (h : ∃ i : Fin n, ∃ x y : BitString n, avalancheVar S i j x ≠ avalancheVar S i j y) :
    bicPair S j j = 1 := by
  apply le_antisymm (bicPair_le_one S j j)
  obtain ⟨i, hnc⟩ := h
  have h1 : |boolCorr (avalancheVar S i j) (avalancheVar S i j)| = 1 := by
    rw [boolCorr_self_eq_one_of_nonconst hnc, abs_one]
  rw [← h1]
  exact le_fold_max Finset.univ
    (fun r : Fin n ↦ |boolCorr (avalancheVar S r j) (avalancheVar S r j)|) (Finset.mem_univ i)

/-- Overall S-box BIC parameter `BIC(S) = max_{j ≠ k} BIC(b_j, b_k)` (Section 4.3, Eq. (6),
`paper.md:262`, with the necessary distinct-output-bit restriction `j ≠ k`). -/
noncomputable def bicScore {n m : ℕ} (S : SBox n m) : ℝ :=
  (Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 ≠ p.2).fold max (0 : ℝ)
    fun p ↦ bicPair S p.1 p.2

/-- `bicScore` is always nonnegative. -/
theorem bicScore_nonneg {n m : ℕ} (S : SBox n m) : 0 ≤ bicScore S :=
  fold_max_nonneg _ _

/-- `bicScore` is always at most `1`. -/
theorem bicScore_le_one {n m : ℕ} (S : SBox n m) : bicScore S ≤ 1 :=
  fold_max_le _ _ zero_le_one fun p _ ↦ bicPair_le_one S p.1 p.2

/-- Exact integer BIC-SAC count for output bit pair `(j, k)` and input bit `r`: number of `x` where
flipping input bit `r` flips `(S(x)_j ⊕ S(x)_k)`. -/
def bicSacCount {n m : ℕ} (S : SBox n m) (r : Fin n) (j k : Fin m) : ℕ :=
  #(Finset.univ.filter fun x : BitString n ↦
    ((S x j ^^ S x k) ^^ (S (x + unitVec r) j ^^ S (x + unitVec r) k)) = true)

/-- Cardinality formula for `bicSacCount`. -/
theorem bicSacCount_eq_card {n m : ℕ} (S : SBox n m) (r : Fin n) (j k : Fin m) :
    bicSacCount S r j k =
      #(Finset.univ.filter fun x : BitString n ↦
        ((S x j ^^ S x k) ^^ (S (x + unitVec r) j ^^ S (x + unitVec r) k)) = true) := by
  rfl

/-- Average BIC-SAC score over all unordered distinct output pairs `j < k` and all input bits `r`
(reported as `0.49937` for Optimized Sbox-3 in Section 4.3, `paper.md:266`). -/
noncomputable def bicSacMean {n m : ℕ} (S : SBox n m) : ℝ :=
  let pairs := Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 < p.2
  (∑ p ∈ pairs, ∑ r : Fin n, (bicSacCount S r p.1 p.2 : ℝ) / (2 : ℝ) ^ n) /
    ((pairs.card : ℝ) * (n : ℝ))

/-- Evaluation formula for `bicSacMean` directly in terms of integer counts `bicSacCount`. -/
theorem bicSacMean_eq_sum_bicSacCount {n m : ℕ} (S : SBox n m) :
    bicSacMean S =
      ((∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 < p.2),
          ∑ r : Fin n, bicSacCount S r p.1 p.2 : ℕ) : ℝ) /
        ((2 : ℝ) ^ n *
          ((#(Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 < p.2) : ℝ) * (n : ℝ))) := by
  unfold bicSacMean
  simp only [← Finset.sum_div, div_div, Nat.cast_sum]

end Papers.arxiv_2206_09424
