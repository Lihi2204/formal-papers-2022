module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zengjing Chen, Huaijin Liang, Wei Wang,
   Xiaodong Yan, "Long bet will lose: demystifying seemingly fair gambling via two-armed
   Futurity bandit", arXiv:2212.11766 (v1), https://arxiv.org/abs/2212.11766. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_11766.PatternReduction
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Periodic Recurrence and Closed-Form Casino Profit Formula

This module solves the periodic first-order recurrence governing the $J = 2$ Futurity award
probabilities along any periodic strategy, reduces the block-boundary differences for alternating
run-length strategies $D(\boldsymbol{a}(h, r, s))$ to a $2h$-periodic signed-power recurrence, and
proves the closed-form casino profit expectation $R_D = 2 Q S$ together with its two-block
specialization $R_{D_1}$ and the sign comparison for the reversed difference formula. All results
are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_11766.blockPolyY`, `Papers.arxiv_2212_11766.blockPeriodProd`,
  `Papers.arxiv_2212_11766.blockPolyY_periodic`, `Papers.arxiv_2212_11766.blockPolyY_step`,
  `Papers.arxiv_2212_11766.blockPeriodProd_blockTerm`,
  `Papers.arxiv_2212_11766.one_sub_signed_period_ne_zero`,
  `Papers.arxiv_2212_11766.structureFactorQ_eq_sum_blockPolyY`: $2h$-periodic block polynomial
  solution $Y_m$ and full-period signed product $P$ expressing $Q = \sum_{m=1}^{2h} Y_m - h(1 - P)$.
* `Papers.arxiv_2212_11766.patternCasinoProfit_alternatingPattern`,
  `Papers.arxiv_2212_11766.patternCasinoProfit_twoBlock`: closed-form casino profit expectation
  $R_D = 2 Q S$ for general alternating strategies and $R_{D_1}$ for two-block strategies $A^r B^s$.
* `Papers.arxiv_2212_11766.literalPeriodicProfitFormula_eq_neg`,
  `Papers.arxiv_2212_11766.literalPeriodicProfitFormula_counterexample`: verification that the
  reversed difference $2(p^\circ_D - \frac{r}{r+s} p^\circ_A - \frac{s}{r+s} p^\circ_B)$ equals
  $-R_D$ and evaluates to $-25/126 < 0$ at $W = [A, B]$, $p_A = 4/5$, $p_B = 1/5$.

## Source correspondence

* `arXiv:2212.11766v1`, Section "Results" (, `reconstruction.tex:263-281`) and
  Section "Method" (`reconstruction.tex:627-632, 663-664, 678`).

## Formalization Notes

* In `reconstruction.tex:629`, the displayed difference
  $2(p^\circ_D - \frac{r}{r+s} p^\circ_A - \frac{s}{r+s} p^\circ_B)$ has opposite sign to the
  casino's asymptotic profit expectation $R_D$ (`literalPeriodicProfitFormula_eq_neg`,
  `literalPeriodicProfitFormula_counterexample`); see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2212_11766

/-! ### Periodic summation and product helpers -/

private lemma int_eq_emod_add_ediv (a d : ℤ) : a = a % d + a / d * d := by
  have h := Int.mul_ediv_add_emod a d
  linarith

private lemma sum_Icc_int_succ_top (f : ℤ → ℝ) {a b : ℤ} (hab : a ≤ b + 1) :
    ∑ k ∈ Finset.Icc a (b + 1), f k = (∑ k ∈ Finset.Icc a b, f k) + f (b + 1) := by
  have hs : Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hs, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), add_comm]

private lemma list_length_eq_count_add_count (W : List Arm) :
    W.length = W.count Arm.armA + W.count Arm.armB := by
  induction W with
  | nil => simp
  | cons a tl ih => cases a <;> simp [ih] <;> omega

private lemma sum_Icc_one_eq_sum_range (g : ℕ → ℝ) (L : ℕ) :
    ∑ j ∈ Finset.Icc 1 L, g j = ∑ m ∈ Finset.range L, g (m + 1) := by
  refine Finset.sum_nbij' (· - 1) (· + 1) ?_ ?_ ?_ ?_ ?_ <;> intro x hx <;>
    simp only [Finset.mem_Icc, Finset.mem_range] at hx ⊢
  · omega
  · omega
  · omega
  · omega
  · exact congrArg g (by omega)

private lemma prod_Icc_add_eq_prod_range (g : ℕ → ℝ) (j m : ℕ) :
    ∏ i ∈ Finset.Icc (j + 1) (j + m), g i = ∏ t ∈ Finset.range m, g (j + 1 + t) := by
  refine Finset.prod_nbij' (fun i ↦ i - (j + 1)) (fun t ↦ j + 1 + t) ?_ ?_ ?_ ?_ ?_ <;>
    intro x hx <;> simp only [Finset.mem_Icc, Finset.mem_range] at hx ⊢
  · omega
  · omega
  · omega
  · omega
  · exact congrArg g (by omega)

private lemma sum_range_shift_of_periodic {g : ℕ → ℝ} {L : ℕ}
    (hper : ∀ n, g (n + L) = g n) (l : ℕ) :
    ∑ m ∈ Finset.range L, g (m + l) = ∑ m ∈ Finset.range L, g m := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [← ih]
    rcases Nat.eq_zero_or_pos L with rfl | _
    · simp
    · let f : ℕ → ℝ := fun m ↦ g (m + l)
      have h1 := Finset.sum_range_succ f L
      have h2 := Finset.sum_range_succ' f L
      have h3 : f L = f 0 := by
        dsimp [f]
        rw [Nat.zero_add, Nat.add_comm L l, hper l]
      have hsum : ∑ m ∈ Finset.range L, f (m + 1) = ∑ m ∈ Finset.range L, f m := by linarith
      simpa [f, Nat.add_right_comm, Nat.add_assoc] using hsum

private lemma prod_range_shift_of_periodic {g : ℕ → ℝ} {L : ℕ}
    (hper : ∀ n, g (n + L) = g n) (l : ℕ) :
    ∏ m ∈ Finset.range L, g (m + l) = ∏ m ∈ Finset.range L, g m := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp
  · refine Finset.prod_nbij' (fun m ↦ (m + l) % L) (fun k ↦ (k + (L - l % L)) % L) ?_ ?_ ?_ ?_ ?_
    · intro _ _
      exact Finset.mem_range.mpr (Nat.mod_lt _ hL)
    · intro _ _
      exact Finset.mem_range.mpr (Nat.mod_lt _ hL)
    · intro m hm
      have hm' : m < L := Finset.mem_range.mp hm
      have hle : l % L ≤ L := Nat.le_of_lt (Nat.mod_lt l hL)
      have hd := Nat.div_add_mod l L
      have hsub : m + l + (L - l % L) = m + (L * (l / L) + L) := by omega
      rw [Nat.mod_add_mod, hsub, show L * (l / L) + L = (l / L + 1) * L by ring,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hm']
    · intro k hk
      have hk' : k < L := Finset.mem_range.mp hk
      have hle : l % L ≤ L := Nat.le_of_lt (Nat.mod_lt l hL)
      have hd := Nat.div_add_mod l L
      have hsub : k + (L - l % L) + l = k + (L * (l / L) + L) := by omega
      rw [Nat.mod_add_mod, hsub, show L * (l / L) + L = (l / L + 1) * L by ring,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk']
    · intro m _
      have hdiv : ∀ q : ℕ, g ((m + l) % L + q * L) = g ((m + l) % L) := by
        intro q
        induction q with
        | zero => simp
        | succ q ihq => rw [Nat.succ_mul, ← Nat.add_assoc, hper, ihq]
      have := hdiv ((m + l) / L)
      rwa [Nat.mod_add_div' (m + l) L] at this

/-! ### Periodic first-order recurrence and general casino profit reduction -/

private def patFailSeq (W : List Arm) (pA pB : ℝ) (n : ℕ) : ℝ :=
  armFailProb pA pB (periodicArm W n)

private lemma patFailSeq_periodic (W : List Arm) (pA pB : ℝ) (n : ℕ) :
    patFailSeq W pA pB (n + W.length) = patFailSeq W pA pB n := by
  simp [patFailSeq, periodicArm_add_length]

private lemma sum_patFailSeq (W : List Arm) (pA pB : ℝ) :
    ∑ j ∈ Finset.range W.length, patFailSeq W pA pB j =
      (W.count Arm.armA : ℝ) * (1 - pA) + (W.count Arm.armB : ℝ) * (1 - pB) := by
  have hget : ∀ j ∈ Finset.range W.length,
      patFailSeq W pA pB j = armFailProb pA pB (W.getD j Arm.armA) := by
    intro j hj
    rw [patFailSeq, periodicArm_def, Nat.mod_eq_of_lt (Finset.mem_range.mp hj)]
  rw [Finset.sum_congr rfl hget]
  clear hget
  induction W with
  | nil => simp
  | cons a tl ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    have htl : (∑ k ∈ Finset.range tl.length,
        armFailProb pA pB ((a :: tl).getD (k + 1) Arm.armA)) =
        ∑ k ∈ Finset.range tl.length, armFailProb pA pB (tl.getD k Arm.armA) := by rfl
    rw [htl, ih]
    cases a <;> simp [Nat.cast_add] <;> ring

private lemma prod_patFailSeq_zero (W : List Arm) (pA pB : ℝ) :
    ∏ j ∈ Finset.range W.length, patFailSeq W pA pB j =
      (1 - pA) ^ W.count Arm.armA * (1 - pB) ^ W.count Arm.armB := by
  have hget : ∀ j ∈ Finset.range W.length,
      patFailSeq W pA pB j = armFailProb pA pB (W.getD j Arm.armA) := by
    intro j hj
    rw [patFailSeq, periodicArm_def, Nat.mod_eq_of_lt (Finset.mem_range.mp hj)]
  rw [Finset.prod_congr rfl hget]
  clear hget
  induction W with
  | nil => simp
  | cons a tl ih =>
    rw [List.length_cons, Finset.prod_range_succ']
    have htl : (∏ k ∈ Finset.range tl.length,
        armFailProb pA pB ((a :: tl).getD (k + 1) Arm.armA)) =
        ∏ k ∈ Finset.range tl.length, armFailProb pA pB (tl.getD k Arm.armA) := by rfl
    rw [htl, ih]
    cases a <;> simp [pow_succ] <;> ring

private lemma prod_patFailSeq (W : List Arm) (pA pB : ℝ) (j : ℕ) :
    ∏ t ∈ Finset.range W.length, patFailSeq W pA pB (j + t) =
      (1 - pA) ^ W.count Arm.armA * (1 - pB) ^ W.count Arm.armB := by
  have hsh : (∏ t ∈ Finset.range W.length, patFailSeq W pA pB (j + t)) =
      ∏ t ∈ Finset.range W.length, patFailSeq W pA pB t := by
    simpa [Nat.add_comm] using prod_range_shift_of_periodic (patFailSeq_periodic W pA pB) j
  rw [hsh, prod_patFailSeq_zero W pA pB]

private lemma prod_patFailSeq_two_mul (W : List Arm) (pA pB : ℝ) (j : ℕ) :
    ∏ t ∈ Finset.range (2 * W.length), patFailSeq W pA pB (j + t) =
      ((1 - pA) ^ W.count Arm.armA * (1 - pB) ^ W.count Arm.armB) ^ 2 := by
  rw [two_mul, Finset.prod_range_add]
  have h₁ := prod_patFailSeq W pA pB j
  have h₂ : (∏ t ∈ Finset.range W.length, patFailSeq W pA pB (j + (W.length + t))) =
      (1 - pA) ^ W.count Arm.armA * (1 - pB) ^ W.count Arm.armB := by
    simpa [Nat.add_assoc] using prod_patFailSeq W pA pB (j + W.length)
  rw [h₁, h₂, sq]

private lemma one_sub_period_sq_ne_zero {r s : ℕ} (hL : 0 < r + s) {pA pB : ℝ}
    (hpA0 : 0 < pA) (hpA1 : pA < 1) (hpB0 : 0 < pB) (hpB1 : pB < 1) :
    1 - ((1 - pA) ^ r * (1 - pB) ^ s) ^ 2 ≠ 0 := by
  have hx0 : 0 < 1 - pA := by linarith
  have hx1 : 1 - pA < 1 := by linarith
  have hy0 : 0 < 1 - pB := by linarith
  have hy1 : 1 - pB < 1 := by linarith
  have hprod_nonneg : 0 ≤ (1 - pA) ^ r * (1 - pB) ^ s :=
    mul_nonneg (pow_nonneg hx0.le r) (pow_nonneg hy0.le s)
  have hprod_lt_one : (1 - pA) ^ r * (1 - pB) ^ s < 1 := by
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · have hs : 0 < s := by omega
      simpa using pow_lt_one₀ hy0.le hy1 hs.ne'
    · have hxr : (1 - pA) ^ r < 1 := pow_lt_one₀ hx0.le hx1 hr.ne'
      have hys : (1 - pB) ^ s ≤ 1 := pow_le_one₀ hy0.le hy1.le
      calc (1 - pA) ^ r * (1 - pB) ^ s
        _ ≤ (1 - pA) ^ r * 1 := mul_le_mul_of_nonneg_left hys (pow_nonneg hx0.le r)
        _ < 1 := by simpa using hxr
  have hsq_lt : ((1 - pA) ^ r * (1 - pB) ^ s) ^ 2 < 1 :=
    pow_lt_one₀ hprod_nonneg hprod_lt_one (by norm_num)
  linarith

private noncomputable def patRecSol (W : List Arm) (pA pB : ℝ) (j : ℕ) : ℝ :=
  let r := W.count Arm.armA
  let s := W.count Arm.armB
  (1 / (1 - ((1 - pA) ^ r * (1 - pB) ^ s) ^ 2)) *
    ∑ m ∈ Finset.range (2 * W.length),
      (-1 : ℝ) ^ m * ∏ t ∈ Finset.range m, patFailSeq W pA pB (j + t)

private lemma patRecSol_periodic (W : List Arm) (pA pB : ℝ) (j : ℕ) :
    patRecSol W pA pB (j + W.length) = patRecSol W pA pB j := by
  dsimp [patRecSol]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  congr 1
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  rw [show j + W.length + t = (j + t) + W.length by omega, patFailSeq_periodic]

private lemma patRecSol_raw_step (W : List Arm) (pA pB : ℝ) (j : ℕ) :
    (∑ m ∈ Finset.range (2 * W.length),
        (-1 : ℝ) ^ m * ∏ t ∈ Finset.range m, patFailSeq W pA pB (j + t)) +
      ((1 - pA) ^ W.count Arm.armA * (1 - pB) ^ W.count Arm.armB) ^ 2 =
    1 - patFailSeq W pA pB j *
      ∑ m ∈ Finset.range (2 * W.length),
        (-1 : ℝ) ^ m * ∏ t ∈ Finset.range m, patFailSeq W pA pB (j + 1 + t) := by
  let term : ℕ → ℝ := fun m ↦ (-1 : ℝ) ^ m * ∏ t ∈ Finset.range m, patFailSeq W pA pB (j + t)
  have h1 := Finset.sum_range_succ term (2 * W.length)
  have h2 := Finset.sum_range_succ' term (2 * W.length)
  have htop : term (2 * W.length) =
      ((1 - pA) ^ W.count Arm.armA * (1 - pB) ^ W.count Arm.armB) ^ 2 := by
    dsimp [term]
    rw [pow_mul, neg_one_sq, one_pow, one_mul, prod_patFailSeq_two_mul W pA pB j]
  have hzero : term 0 = 1 := by simp [term]
  have hshift : ∑ m ∈ Finset.range (2 * W.length), term (m + 1) =
      -(patFailSeq W pA pB j *
        ∑ m ∈ Finset.range (2 * W.length),
          (-1 : ℝ) ^ m * ∏ t ∈ Finset.range m, patFailSeq W pA pB (j + 1 + t)) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hpr : ∏ t ∈ Finset.range (m + 1), patFailSeq W pA pB (j + t) =
        (∏ t ∈ Finset.range m, patFailSeq W pA pB (j + 1 + t)) * patFailSeq W pA pB j := by
      rw [Finset.prod_range_succ' (fun t ↦ patFailSeq W pA pB (j + t)) m, add_zero]
      exact congrArg (· * patFailSeq W pA pB j)
        (Finset.prod_congr rfl fun t _ ↦ congrArg (patFailSeq W pA pB) (by omega))
    dsimp only [term]
    rw [pow_succ, hpr]
    ring
  dsimp only [term] at h1
  linarith

private lemma patRecSol_step {W : List Arm} (hW : W ≠ []) {pA pB : ℝ}
    (hpA0 : 0 < pA) (hpA1 : pA < 1) (hpB0 : 0 < pB) (hpB1 : pB < 1) (j : ℕ) :
    patRecSol W pA pB j + patFailSeq W pA pB j * patRecSol W pA pB (j + 1) = 1 := by
  have hL : 0 < W.count Arm.armA + W.count Arm.armB := by
    rw [← list_length_eq_count_add_count]
    exact List.length_pos_of_ne_nil hW
  have hden := one_sub_period_sq_ne_zero hL hpA0 hpA1 hpB0 hpB1
  apply mul_left_cancel₀ hden
  have hraw := patRecSol_raw_step W pA pB j
  dsimp [patRecSol]
  set S₀ := ∑ m ∈ Finset.range (2 * W.length),
    (-1 : ℝ) ^ m * ∏ t ∈ Finset.range m, patFailSeq W pA pB (j + t)
  set S₁ := ∑ m ∈ Finset.range (2 * W.length),
    (-1 : ℝ) ^ m * ∏ t ∈ Finset.range m, patFailSeq W pA pB (j + 1 + t)
  set P2 := ((1 - pA) ^ W.count Arm.armA * (1 - pB) ^ W.count Arm.armB) ^ 2
  calc (1 - P2) * (1 / (1 - P2) * S₀ + patFailSeq W pA pB j * (1 / (1 - P2) * S₁))
    _ = ((1 - P2) * (1 / (1 - P2))) * (S₀ + patFailSeq W pA pB j * S₁) := by ring
    _ = 1 * (S₀ + patFailSeq W pA pB j * S₁) := by rw [mul_one_div_cancel hden]
    _ = (1 - P2) * 1 := by linarith

private lemma sum_even_eq_half_sum_range (g : ℕ → ℝ) (L : ℕ) :
    ∑ k ∈ Finset.range L, g (2 * k + 2) =
      (1 / 2 : ℝ) * ∑ n ∈ Finset.range (2 * L), (1 + (-1 : ℝ) ^ (n + 1)) * g (n + 1) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, ih, show 2 * (L + 1) = 2 * L + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ]
    have hodd : (-1 : ℝ) ^ (2 * L + 1) = -1 := by rw [pow_add, pow_mul, neg_one_sq]; norm_num
    have heven : (-1 : ℝ) ^ (2 * L + 1 + 1) = 1 := by
      rw [show 2 * L + 1 + 1 = 2 * (L + 1) by omega, pow_mul, neg_one_sq, one_pow]
    rw [hodd, heven]
    ring

private lemma patternCasinoProfit_eq_sum_patRecSol {W : List Arm} (hW : W ≠ []) {pA pB : ℝ}
    (hpA0 : 0 < pA) (hpA1 : pA < 1) (hpB0 : 0 < pB) (hpB1 : pB < 1) :
    patternCasinoProfit W pA pB =
      let r := W.count Arm.armA
      let s := W.count Arm.armB
      (2 / ((r + s : ℕ) : ℝ)) *
        ((r : ℝ) / (2 - pA) + (s : ℝ) / (2 - pB) -
          ∑ j ∈ Finset.range W.length, patRecSol W pA pB j) := by
  set r := W.count Arm.armA
  set s := W.count Arm.armB
  set L := W.length
  have hL_eq : L = r + s := list_length_eq_count_add_count W
  have hL_pos : 0 < L := List.length_pos_of_ne_nil hW
  have hLr_ne : ((r + s : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (hL_eq ▸ hL_pos).ne'
  set P2 := ((1 - pA) ^ r * (1 - pB) ^ s) ^ 2
  have hden : 1 - P2 ≠ 0 := one_sub_period_sq_ne_zero (hL_eq ▸ hL_pos) hpA0 hpA1 hpB0 hpB1
  let prodQ : ℕ → ℕ → ℝ := fun j m ↦ ∏ t ∈ Finset.range m, patFailSeq W pA pB (j + t)
  have hprodQ_per : ∀ m j, prodQ (j + L) m = prodQ j m := by
    intro m j
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    rw [show j + L + t = (j + t) + W.length by omega, patFailSeq_periodic]
  let rowSum : ℕ → ℝ := fun m ↦ ∑ j ∈ Finset.range L, (1 - patFailSeq W pA pB j) * prodQ (j + 1) m
  have hdouble : (∑ k ∈ Finset.Icc 1 (r + s), ∑ j₁ ∈ Finset.Icc 1 (r + s),
      stepWinProb W pA pB j₁ * ∏ i ∈ Finset.Icc (j₁ + 1) (j₁ + 2 * k), stepFailProb W pA pB i) =
      (1 / 2 : ℝ) * (∑ n ∈ Finset.range (2 * L), rowSum (n + 1) +
        ∑ n ∈ Finset.range (2 * L), (-1 : ℝ) ^ (n + 1) * rowSum (n + 1)) := by
    rw [← hL_eq, sum_Icc_one_eq_sum_range]
    have hk_eq : ∀ k₀ ∈ Finset.range L,
        (∑ j₁ ∈ Finset.Icc 1 L, stepWinProb W pA pB j₁ *
          ∏ i ∈ Finset.Icc (j₁ + 1) (j₁ + 2 * (k₀ + 1)), stepFailProb W pA pB i) =
        rowSum (2 * k₀ + 2) := by
      intro k₀ _
      rw [sum_Icc_one_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [prod_Icc_add_eq_prod_range, stepWinProb_def, Nat.add_sub_cancel]
      have hw : armWinProb pA pB (periodicArm W j) = 1 - patFailSeq W pA pB j := by
        rw [patFailSeq, armFailProb_def]
        ring
      rw [hw]
      refine congrArg ((1 - patFailSeq W pA pB j) * ·) ?_
      dsimp [prodQ]
      rw [show 2 * (k₀ + 1) = 2 * k₀ + 2 by omega]
      refine Finset.prod_congr rfl fun t _ ↦ ?_
      rw [stepFailProb_def, stepWinProb_def, show j + 1 + 1 + t - 1 = j + 1 + t by omega,
        ← armFailProb_def]
      rfl
    rw [Finset.sum_congr rfl hk_eq, sum_even_eq_half_sum_range rowSum L, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    ring
  let Cpos : ℕ → ℝ := fun m ↦ ∑ j ∈ Finset.range L, prodQ j m
  have hrow_tel : ∀ m, rowSum m = Cpos m - Cpos (m + 1) := by
    intro m
    dsimp [rowSum, Cpos]
    have hstep : ∀ j, (1 - patFailSeq W pA pB j) * prodQ (j + 1) m =
        prodQ (j + 1) m - prodQ j (m + 1) := by
      intro j
      have hsucc : prodQ j (m + 1) = patFailSeq W pA pB j * prodQ (j + 1) m := by
        dsimp [prodQ]
        rw [Finset.prod_range_succ']
        refine congrArg (· * patFailSeq W pA pB j) ?_ |>.trans (mul_comm _ _)
        exact Finset.prod_congr rfl fun t _ ↦ congrArg (patFailSeq W pA pB) (by omega)
      rw [hsucc]
      ring
    simp_rw [hstep, Finset.sum_sub_distrib]
    rw [sum_range_shift_of_periodic (g := fun j ↦ prodQ j m) (hprodQ_per m) 1]
  have hGpos : ∑ n ∈ Finset.range (2 * L), rowSum (n + 1) =
      ((r : ℝ) * (1 - pA) + (s : ℝ) * (1 - pB)) * (1 - P2) := by
    simp_rw [hrow_tel]
    rw [Finset.sum_range_sub' (fun n ↦ Cpos (n + 1)) (2 * L)]
    have hC1 : Cpos 1 = (r : ℝ) * (1 - pA) + (s : ℝ) * (1 - pB) := by
      simp only [Cpos, prodQ, Finset.range_one, Finset.prod_singleton, add_zero]
      exact sum_patFailSeq W pA pB
    have hC2L : Cpos (2 * L + 1) = P2 * ((r : ℝ) * (1 - pA) + (s : ℝ) * (1 - pB)) := by
      dsimp [Cpos, prodQ]
      have hj : ∀ j ∈ Finset.range L,
          (∏ t ∈ Finset.range (2 * L + 1), patFailSeq W pA pB (j + t)) =
          P2 * patFailSeq W pA pB j := by
        intro j _
        rw [Finset.prod_range_succ, prod_patFailSeq_two_mul W pA pB j]
        have hper2 : patFailSeq W pA pB (j + 2 * L) = patFailSeq W pA pB j := by
          rw [show j + 2 * L = (j + W.length) + W.length by omega, patFailSeq_periodic,
            patFailSeq_periodic]
        rw [hper2]
      rw [Finset.sum_congr rfl hj, ← Finset.mul_sum, sum_patFailSeq W pA pB]
    rw [hC1, hC2L]
    ring
  have hGalt : ∑ n ∈ Finset.range (2 * L), (-1 : ℝ) ^ (n + 1) * rowSum (n + 1) =
      (1 - P2) * (2 * (∑ j ∈ Finset.range L, patRecSol W pA pB j) - 2 * (L : ℝ) +
        ((r : ℝ) * (1 - pA) + (s : ℝ) * (1 - pB))) := by
    have hswap : (∑ n ∈ Finset.range (2 * L), (-1 : ℝ) ^ (n + 1) * rowSum (n + 1)) =
        ∑ j ∈ Finset.range L, (1 - patFailSeq W pA pB j) *
          ∑ n ∈ Finset.range (2 * L), (-1 : ℝ) ^ (n + 1) * prodQ (j + 1) (n + 1) := by
      dsimp [rowSum]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring
    rw [hswap]
    have hinner : ∀ j, ∑ n ∈ Finset.range (2 * L), (-1 : ℝ) ^ (n + 1) * prodQ (j + 1) (n + 1) =
        (1 - P2) * (patRecSol W pA pB (j + 1) - 1) := by
      intro j
      let f : ℕ → ℝ := fun m ↦ (-1 : ℝ) ^ m * prodQ (j + 1) m
      have h1 := Finset.sum_range_succ f (2 * L)
      have h2 := Finset.sum_range_succ' f (2 * L)
      have hf0 : f 0 = 1 := by simp [f, prodQ]
      have hf2L : f (2 * L) = P2 := by
        dsimp [f, prodQ]
        rw [pow_mul, neg_one_sq, one_pow, one_mul, prod_patFailSeq_two_mul W pA pB (j + 1)]
      have hsum_u : ∑ m ∈ Finset.range (2 * L), f m = (1 - P2) * patRecSol W pA pB (j + 1) := by
        dsimp [patRecSol, f, prodQ]
        rw [← mul_assoc, mul_one_div_cancel hden, one_mul]
      linarith
    simp_rw [hinner, ← mul_assoc]
    have hfactor : ∀ j,
        (1 - patFailSeq W pA pB j) * (1 - P2) * (patRecSol W pA pB (j + 1) - 1) =
        (1 - P2) *
          (patRecSol W pA pB j + patRecSol W pA pB (j + 1) - 2 + patFailSeq W pA pB j) := by
      intro j
      have hst := patRecSol_step hW hpA0 hpA1 hpB0 hpB1 j
      calc (1 - patFailSeq W pA pB j) * (1 - P2) * (patRecSol W pA pB (j + 1) - 1)
        _ = (1 - P2) * (patRecSol W pA pB (j + 1) - 1 -
              patFailSeq W pA pB j * patRecSol W pA pB (j + 1) + patFailSeq W pA pB j) := by ring
        _ = (1 - P2) * (patRecSol W pA pB j + patRecSol W pA pB (j + 1) - 2 +
              patFailSeq W pA pB j) := by
          congr 1
          linarith
    simp_rw [hfactor, ← Finset.mul_sum]
    congr 1
    have hsum_shift : ∑ j ∈ Finset.range L, patRecSol W pA pB (j + 1) =
        ∑ j ∈ Finset.range L, patRecSol W pA pB j :=
      sum_range_shift_of_periodic (patRecSol_periodic W pA pB) 1
    have hsum_q := sum_patFailSeq W pA pB
    have hsum_two : ∑ _ ∈ Finset.range L, (2 : ℝ) = 2 * (L : ℝ) := by simp [mul_comm]
    have hsplit : (∑ j ∈ Finset.range L,
        (patRecSol W pA pB j + patRecSol W pA pB (j + 1) - 2 + patFailSeq W pA pB j)) =
        (∑ j ∈ Finset.range L, patRecSol W pA pB j) +
        (∑ j ∈ Finset.range L, patRecSol W pA pB (j + 1)) -
        (∑ _ ∈ Finset.range L, (2 : ℝ)) +
        (∑ j ∈ Finset.range L, patFailSeq W pA pB j) := by
      simp [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hsplit, hsum_shift, hsum_two, hsum_q]
    ring
  have hpD : ((r + s : ℕ) : ℝ) * patternFuturityProb W pA pB =
      (r : ℝ) * (1 - pA) + (s : ℝ) * (1 - pB) - (L : ℝ) +
        ∑ j ∈ Finset.range L, patRecSol W pA pB j := by
    rw [patternFuturityProb_def]
    change ((r + s : ℕ) : ℝ) * ((1 / ((r + s : ℕ) : ℝ)) * _ * (1 / (1 - P2))) = _
    rw [hdouble, hGpos, hGalt]
    set U := ∑ j ∈ Finset.range L, patRecSol W pA pB j
    calc ((r + s : ℕ) : ℝ) * ((1 / ((r + s : ℕ) : ℝ)) *
          (1 / 2 * (((r : ℝ) * (1 - pA) + (s : ℝ) * (1 - pB)) * (1 - P2) +
            (1 - P2) * (2 * U - 2 * (L : ℝ) + ((r : ℝ) * (1 - pA) + (s : ℝ) * (1 - pB))))) *
          (1 / (1 - P2)))
      _ = (((r + s : ℕ) : ℝ) * (1 / ((r + s : ℕ) : ℝ))) * ((1 - P2) * (1 / (1 - P2))) *
          ((r : ℝ) * (1 - pA) + (s : ℝ) * (1 - pB) - (L : ℝ) + U) := by ring
      _ = 1 * 1 * ((r : ℝ) * (1 - pA) + (s : ℝ) * (1 - pB) - (L : ℝ) + U) := by
          rw [mul_one_div_cancel hLr_ne, mul_one_div_cancel hden]
      _ = (r : ℝ) * (1 - pA) + (s : ℝ) * (1 - pB) - (L : ℝ) + U := by ring
  have hsA : singleArmFuturityProb pA = (1 - pA) - 1 + 1 / (2 - pA) := by
    rw [singleArmFuturityProb_def]
    have h1 : 2 - pA ≠ 0 := by linarith
    have h2 : 1 - (1 - pA) ^ 2 ≠ 0 := by nlinarith
    field_simp [h1, h2]
    ring
  have hsB : singleArmFuturityProb pB = (1 - pB) - 1 + 1 / (2 - pB) := by
    rw [singleArmFuturityProb_def]
    have h1 : 2 - pB ≠ 0 := by linarith
    have h2 : 1 - (1 - pB) ^ 2 ≠ 0 := by nlinarith
    field_simp [h1, h2]
    ring
  have hpD' : patternFuturityProb W pA pB =
      ((r : ℝ) * (1 - pA) + (s : ℝ) * (1 - pB) - ((r : ℝ) + (s : ℝ)) +
        ∑ j ∈ Finset.range L, patRecSol W pA pB j) / ((r + s : ℕ) : ℝ) := by
    rw [eq_div_iff hLr_ne]
    have hL_cast : (L : ℝ) = (r : ℝ) + (s : ℝ) := by exact_mod_cast hL_eq
    linarith
  rw [patternCasinoProfit_def]
  change 2 * (((r : ℝ) / ((r + s : ℕ) : ℝ)) * singleArmFuturityProb pA +
    ((s : ℝ) / ((r + s : ℕ) : ℝ)) * singleArmFuturityProb pB - patternFuturityProb W pA pB) = _
  rw [hsA, hsB, hpD']
  ring

/-! ### Block recurrence and closed-form casino profit $R_D = 2 Q S$ -/

private lemma const_run_jump {u q : ℕ → ℝ} (hstep : ∀ n, u n + q n * u (n + 1) = 1) {z : ℝ}
    (hz : 1 + z ≠ 0) (pos a : ℕ) (hrun : ∀ t < a, q (pos + t) = z) :
    u pos - 1 / (1 + z) = (-1 : ℝ) ^ a * z ^ a * (u (pos + a) - 1 / (1 + z)) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hprev := ih fun t ht ↦ hrun t (Nat.lt_succ_of_lt ht)
    have hqa : q (pos + a) = z := hrun a (Nat.lt_succ_self a)
    have hst := hstep (pos + a)
    rw [hqa] at hst
    have hone : u (pos + a) - 1 / (1 + z) = (-z) * (u (pos + (a + 1)) - 1 / (1 + z)) := by
      apply mul_left_cancel₀ hz
      rw [show pos + (a + 1) = pos + a + 1 by omega]
      calc (1 + z) * (u (pos + a) - 1 / (1 + z))
        _ = (1 + z) * u (pos + a) - (1 + z) * (1 / (1 + z)) := by ring
        _ = (1 + z) * u (pos + a) - 1 := by rw [mul_one_div_cancel hz]
        _ = (1 + z) * (1 - z * u (pos + a + 1)) - 1 := by
          rw [show u (pos + a) = 1 - z * u (pos + a + 1) by linarith]
        _ = (-z) * ((1 + z) * u (pos + a + 1) - 1) := by ring
        _ = (-z) * ((1 + z) * u (pos + a + 1) - (1 + z) * (1 / (1 + z))) := by
          rw [mul_one_div_cancel hz]
        _ = (1 + z) * (-z * (u (pos + a + 1) - 1 / (1 + z))) := by ring
    rw [hprev, hone, pow_succ, pow_succ]
    ring

private lemma const_run_sum {u q : ℕ → ℝ} (hstep : ∀ n, u n + q n * u (n + 1) = 1) {z : ℝ}
    (hz : 1 + z ≠ 0) (pos a : ℕ) (hrun : ∀ t < a, q (pos + t) = z) :
    (∑ t ∈ Finset.range a, u (pos + t)) - (a : ℝ) / (1 + z) =
      (z / (1 + z)) * (u pos - u (pos + a)) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hprev := ih fun t ht ↦ hrun t (Nat.lt_succ_of_lt ht)
    have hqa : q (pos + a) = z := hrun a (Nat.lt_succ_self a)
    have hst := hstep (pos + a)
    rw [hqa] at hst
    have hone : u (pos + a) - 1 / (1 + z) = (z / (1 + z)) * (u (pos + a) - u (pos + (a + 1))) := by
      apply mul_left_cancel₀ hz
      rw [show pos + (a + 1) = pos + a + 1 by omega]
      calc (1 + z) * (u (pos + a) - 1 / (1 + z))
        _ = (1 + z) * u (pos + a) - (1 + z) * (1 / (1 + z)) := by ring
        _ = (1 + z) * u (pos + a) - (u (pos + a) + z * u (pos + a + 1)) := by
          rw [mul_one_div_cancel hz, hst]
        _ = ((1 + z) * (1 / (1 + z))) * (z * (u (pos + a) - u (pos + a + 1))) := by
          rw [mul_one_div_cancel hz, one_mul]
          ring
        _ = (1 + z) * (z / (1 + z) * (u (pos + a) - u (pos + a + 1))) := by ring
    rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one, add_div]
    linarith

private def altPrefix (h : ℕ) (rRun sRun : Fin h → ℕ) (m : ℕ) : List Arm :=
  ((List.finRange h).take m).flatMap fun k ↦
    List.replicate (rRun k) Arm.armA ++ List.replicate (sRun k) Arm.armB

private def altOffset (h : ℕ) (rRun sRun : Fin h → ℕ) (m : ℕ) : ℕ :=
  (altPrefix h rRun sRun m).length

private lemma altPrefix_succ (h : ℕ) (rRun sRun : Fin h → ℕ) (k : Fin h) :
    altPrefix h rRun sRun (k.1 + 1) =
      altPrefix h rRun sRun k.1 ++
        List.replicate (rRun k) Arm.armA ++ List.replicate (sRun k) Arm.armB := by
  dsimp [altPrefix]
  have hlt : k.1 < (List.finRange h).length := by simp
  rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some, List.flatMap_append,
    List.flatMap_singleton]
  simp [List.append_assoc]

private lemma altOffset_zero (h : ℕ) (rRun sRun : Fin h → ℕ) :
    altOffset h rRun sRun 0 = 0 := rfl

private lemma altOffset_succ (h : ℕ) (rRun sRun : Fin h → ℕ) (k : Fin h) :
    altOffset h rRun sRun (k.1 + 1) = altOffset h rRun sRun k.1 + rRun k + sRun k := by
  dsimp [altOffset]
  rw [altPrefix_succ, List.length_append, List.length_append, List.length_replicate,
    List.length_replicate]

private lemma altPrefix_self (h : ℕ) (rRun sRun : Fin h → ℕ) :
    altPrefix h rRun sRun h = alternatingPattern h rRun sRun := by
  dsimp [altPrefix]
  rw [alternatingPattern_def, List.take_of_length_le (by simp)]

private lemma altOffset_self (h : ℕ) (rRun sRun : Fin h → ℕ) :
    altOffset h rRun sRun h = (alternatingPattern h rRun sRun).length := by
  dsimp [altOffset]
  rw [altPrefix_self]

private lemma alternatingPattern_eq_altPrefix_append (h : ℕ) (rRun sRun : Fin h → ℕ) (m : ℕ) :
    alternatingPattern h rRun sRun =
      altPrefix h rRun sRun m ++
        ((List.finRange h).drop m).flatMap fun k ↦
          List.replicate (rRun k) Arm.armA ++ List.replicate (sRun k) Arm.armB := by
  conv_lhs =>
    rw [alternatingPattern_def, ← List.take_append_drop m (List.finRange h), List.flatMap_append]
  rfl

private lemma patFailSeq_alternating_armA (h : ℕ) (rRun sRun : Fin h → ℕ) (pA pB : ℝ)
    (k : Fin h) {t : ℕ} (ht : t < rRun k) :
    patFailSeq (alternatingPattern h rRun sRun) pA pB (altOffset h rRun sRun k.1 + t) =
      1 - pA := by
  let W := alternatingPattern h rRun sRun
  have hsplit := alternatingPattern_eq_altPrefix_append h rRun sRun (k.1 + 1)
  rw [altPrefix_succ] at hsplit
  have hidx_lt : altOffset h rRun sRun k.1 + t < W.length := by
    have hlen := congrArg List.length hsplit
    simp only [List.length_append, List.length_replicate] at hlen
    dsimp only [W, altOffset] at hlen ⊢
    omega
  rw [patFailSeq, periodicArm_def, Nat.mod_eq_of_lt hidx_lt, List.getD_eq_getElem?_getD]
  have hget : W[altOffset h rRun sRun k.1 + t]? = some Arm.armA := by
    dsimp only [W]
    rw [hsplit, List.append_assoc, List.append_assoc,
      List.getElem?_append_right (by dsimp only [altOffset]; omega),
      List.getElem?_append_left (by
        simp only [List.length_replicate]; dsimp only [altOffset]; omega)]
    simp [show altOffset h rRun sRun k.1 + t - (altPrefix h rRun sRun k.1).length < rRun k by
      dsimp only [altOffset]; omega]
  rw [hget, Option.getD_some, armFailProb_armA]

private lemma patFailSeq_alternating_armB (h : ℕ) (rRun sRun : Fin h → ℕ) (pA pB : ℝ)
    (k : Fin h) {t : ℕ} (ht : t < sRun k) :
    patFailSeq (alternatingPattern h rRun sRun) pA pB
        (altOffset h rRun sRun k.1 + rRun k + t) =
      1 - pB := by
  let W := alternatingPattern h rRun sRun
  have hsplit := alternatingPattern_eq_altPrefix_append h rRun sRun (k.1 + 1)
  rw [altPrefix_succ] at hsplit
  have hidx_lt : altOffset h rRun sRun k.1 + rRun k + t < W.length := by
    have hlen := congrArg List.length hsplit
    simp only [List.length_append, List.length_replicate] at hlen
    dsimp only [W, altOffset] at hlen ⊢
    omega
  rw [patFailSeq, periodicArm_def, Nat.mod_eq_of_lt hidx_lt, List.getD_eq_getElem?_getD]
  have hget : W[altOffset h rRun sRun k.1 + rRun k + t]? = some Arm.armB := by
    dsimp only [W]
    rw [hsplit,
      List.getElem?_append_left (by
        simp only [List.length_append, List.length_replicate]; dsimp only [altOffset]; omega),
      List.getElem?_append_right (by
        simp only [List.length_append, List.length_replicate]; dsimp only [altOffset]; omega)]
    simp [show altOffset h rRun sRun k.1 + rRun k + t -
        ((altPrefix h rRun sRun k.1).length + rRun k) < sRun k by
      dsimp only [altOffset]; omega]
  rw [hget, Option.getD_some, armFailProb_armB]

private lemma sum_range_altOffset (h : ℕ) (rRun sRun : Fin h → ℕ) (g : ℕ → ℝ) :
    ∀ m ≤ h, ∑ j ∈ Finset.range (altOffset h rRun sRun m), g j =
      ∑ k ∈ Finset.univ.filter (fun k : Fin h ↦ k.1 < m),
        ((∑ t ∈ Finset.range (rRun k), g (altOffset h rRun sRun k.1 + t)) +
          (∑ t ∈ Finset.range (sRun k), g (altOffset h rRun sRun k.1 + rRun k + t))) := by
  intro m hm
  induction m with
  | zero => simp [altOffset_zero]
  | succ m ih =>
    have hm_lt : m < h := hm
    let km : Fin h := ⟨m, hm_lt⟩
    have hoff : altOffset h rRun sRun (m + 1) =
        altOffset h rRun sRun m + rRun km + sRun km := altOffset_succ h rRun sRun km
    rw [hoff, Finset.sum_range_add, Finset.sum_range_add, ih (Nat.le_of_lt hm_lt)]
    have hfilt : Finset.univ.filter (fun k : Fin h ↦ k.1 < m + 1) =
        insert km (Finset.univ.filter fun k : Fin h ↦ k.1 < m) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hk
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
        · exact Or.inr hlt
        · exact Or.inl (Fin.ext heq)
      · rintro (rfl | hlt)
        · exact Nat.lt_succ_self m
        · exact Nat.lt_succ_of_lt hlt
    have hnotmem : km ∉ Finset.univ.filter (fun k : Fin h ↦ k.1 < m) := by simp [km]
    rw [hfilt, Finset.sum_insert hnotmem]
    dsimp [km]
    ring

/-- Alternating-sign partial-product polynomial
$Y_m = \sum_{j=0}^{2h-1} (-1)^j \prod_{t=0}^{j-1} b_{m+t}$ solving $Y_m + b_m Y_{m+1} = 1 - P$. -/
def blockPolyY (h : ℕ) (b : ℤ → ℝ) (m : ℤ) : ℝ :=
  ∑ j ∈ Finset.range (2 * h), (-1 : ℝ) ^ j * ∏ t ∈ Finset.range j, b (m + (t : ℤ))

theorem blockPolyY_def (h : ℕ) (b : ℤ → ℝ) (m : ℤ) :
    blockPolyY h b m =
      ∑ j ∈ Finset.range (2 * h), (-1 : ℝ) ^ j * ∏ t ∈ Finset.range j, b (m + (t : ℤ)) := by rfl

/-- Full-period product $P = \prod_{t=0}^{2h-1} b_{1+t}$ of a $2h$-periodic block sequence. -/
def blockPeriodProd (h : ℕ) (b : ℤ → ℝ) : ℝ :=
  ∏ t ∈ Finset.range (2 * h), b (1 + (t : ℤ))

theorem blockPeriodProd_def (h : ℕ) (b : ℤ → ℝ) :
    blockPeriodProd h b = ∏ t ∈ Finset.range (2 * h), b (1 + (t : ℤ)) := by rfl

private lemma prod_range_int_eq_prod_Icc (b : ℤ → ℝ) (m : ℤ) (j : ℕ) :
    ∏ t ∈ Finset.range j, b (m + (t : ℤ)) = ∏ i ∈ Finset.Icc m (m + (j : ℤ) - 1), b i := by
  refine Finset.prod_nbij' (fun t : ℕ ↦ m + (t : ℤ)) (fun i : ℤ ↦ (i - m).toNat) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    have ht' := Finset.mem_range.mp ht
    simp only [Finset.mem_Icc]
    omega
  · intro i hi
    simp only [Finset.mem_Icc] at hi
    simp only [Finset.mem_range]
    omega
  · intro _ _
    omega
  · intro i hi
    simp only [Finset.mem_Icc] at hi
    omega
  · intro _ _
    rfl

/-- The full-period product `blockPeriodProd h b` equals $\prod_{i=1}^{2h} b_i$. -/
theorem blockPeriodProd_eq_prod_Icc (h : ℕ) (b : ℤ → ℝ) :
    blockPeriodProd h b = ∏ i ∈ Finset.Icc (1 : ℤ) (2 * (h : ℤ)), b i := by
  rw [blockPeriodProd_def, prod_range_int_eq_prod_Icc]
  exact congrArg (fun u ↦ ∏ i ∈ Finset.Icc 1 u, b i) (by push_cast; ring)

/-- If `b` is $2h$-periodic on $\mathbb{Z}$, then `blockPolyY h b` is also $2h$-periodic. -/
theorem blockPolyY_periodic {h : ℕ} {b : ℤ → ℝ}
    (hb : ∀ i : ℤ, b (i + 2 * (h : ℤ)) = b i) (m : ℤ) :
    blockPolyY h b (m + 2 * (h : ℤ)) = blockPolyY h b m := by
  rw [blockPolyY_def, blockPolyY_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  rw [show m + 2 * (h : ℤ) + (t : ℤ) = (m + (t : ℤ)) + 2 * (h : ℤ) by ring, hb]

private lemma prod_range_periodic_int {h : ℕ} (hh : 0 < h) {b : ℤ → ℝ}
    (hb : ∀ i : ℤ, b (i + 2 * (h : ℤ)) = b i) (m : ℤ) :
    ∏ t ∈ Finset.range (2 * h), b (m + (t : ℤ)) = blockPeriodProd h b := by
  have hPpos : (0 : ℤ) < 2 * (h : ℤ) := by omega
  have hb_mul : ∀ (i : ℤ) (q : ℤ), b (i + q * (2 * (h : ℤ))) = b i := by
    intro i q
    induction q using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [show i + ((n : ℤ) + 1) * (2 * (h : ℤ)) =
        (i + (n : ℤ) * (2 * (h : ℤ))) + 2 * (h : ℤ) by ring, hb, ih]
    | pred n ih =>
      have hsub : b ((i + (-(n : ℤ) - 1) * (2 * (h : ℤ))) + 2 * (h : ℤ)) =
          b (i + (-(n : ℤ) - 1) * (2 * (h : ℤ))) := hb _
      rw [show (i + (-(n : ℤ) - 1) * (2 * (h : ℤ))) + 2 * (h : ℤ) =
        i + (-(n : ℤ)) * (2 * (h : ℤ)) by ring] at hsub
      exact hsub.symm.trans ih
  let r₀ : ℕ := ((m - 1) % (2 * (h : ℤ))).toNat
  have hr₀_eq : (r₀ : ℤ) = (m - 1) % (2 * (h : ℤ)) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hPpos.ne')
  have hm_eq : ∀ t : ℕ, b (m + (t : ℤ)) = b (1 + ((t + r₀ : ℕ) : ℤ)) := by
    intro t
    have hdiv := int_eq_emod_add_ediv (m - 1) (2 * (h : ℤ))
    have harg : m + (t : ℤ) =
        (1 + ((t + r₀ : ℕ) : ℤ)) + ((m - 1) / (2 * (h : ℤ))) * (2 * (h : ℤ)) := by
      push_cast
      linarith
    rw [harg, hb_mul]
  simp_rw [hm_eq]
  have hg_per : ∀ n : ℕ, b (1 + ((n + 2 * h : ℕ) : ℤ)) = b (1 + (n : ℤ)) := by
    intro n
    rw [show (1 + ((n + 2 * h : ℕ) : ℤ)) = (1 + (n : ℤ)) + 2 * (h : ℤ) by push_cast; ring, hb]
  exact prod_range_shift_of_periodic (g := fun n : ℕ ↦ b (1 + (n : ℤ))) hg_per r₀

/-- First-order recurrence $Y_m + b_m Y_{m+1} = 1 - P$ satisfied by `blockPolyY h b`. -/
theorem blockPolyY_step {h : ℕ} (hh : 0 < h) {b : ℤ → ℝ}
    (hb : ∀ i : ℤ, b (i + 2 * (h : ℤ)) = b i) (m : ℤ) :
    blockPolyY h b m + b m * blockPolyY h b (m + 1) = 1 - blockPeriodProd h b := by
  let term : ℕ → ℝ := fun j ↦ (-1 : ℝ) ^ j * ∏ t ∈ Finset.range j, b (m + (t : ℤ))
  have h1 := Finset.sum_range_succ term (2 * h)
  have h2 := Finset.sum_range_succ' term (2 * h)
  have h0 : term 0 = 1 := by simp [term]
  have htop : term (2 * h) = blockPeriodProd h b := by
    dsimp [term]
    rw [pow_mul, neg_one_sq, one_pow, one_mul, prod_range_periodic_int hh hb m]
  have hshift : ∑ j ∈ Finset.range (2 * h), term (j + 1) = -b m * blockPolyY h b (m + 1) := by
    rw [blockPolyY_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hp : ∏ t ∈ Finset.range (j + 1), b (m + (t : ℤ)) =
        (∏ t ∈ Finset.range j, b (m + 1 + (t : ℤ))) * b m := by
      rw [Finset.prod_range_succ' (fun t : ℕ ↦ b (m + (t : ℤ))) j, Nat.cast_zero, add_zero]
      exact congrArg (· * b m)
        (Finset.prod_congr rfl fun x _ ↦ congrArg b (by push_cast; ring))
    dsimp only [term]
    rw [pow_succ, hp]
    ring
  have hm_def : blockPolyY h b m = ∑ j ∈ Finset.range (2 * h), term j := rfl
  linarith

private lemma blockRec_unique_zero {h : ℕ} (hh : 0 < h) {b d : ℤ → ℝ}
    (hb : ∀ i : ℤ, b (i + 2 * (h : ℤ)) = b i)
    (hd_per : ∀ i : ℤ, d (i + 2 * (h : ℤ)) = d i)
    (hd_step : ∀ i : ℤ, d i + b i * d (i + 1) = 0)
    (hP : 1 - blockPeriodProd h b ≠ 0) (m : ℤ) : d m = 0 := by
  have hiter : ∀ j : ℕ, d m =
      (-1 : ℝ) ^ j * (∏ t ∈ Finset.range j, b (m + (t : ℤ))) * d (m + (j : ℤ)) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hst := hd_step (m + (j : ℤ))
      have hd_eq : d (m + (j : ℤ)) = -b (m + (j : ℤ)) * d (m + (j : ℤ) + 1) := by linarith
      rw [ih, hd_eq, Finset.prod_range_succ, pow_succ,
        show m + ((j + 1 : ℕ) : ℤ) = m + (j : ℤ) + 1 by push_cast; ring]
      ring
  have h2h := hiter (2 * h)
  rw [pow_mul, neg_one_sq, one_pow, one_mul, prod_range_periodic_int hh hb m,
    show m + ((2 * h : ℕ) : ℤ) = m + 2 * (h : ℤ) by push_cast; rfl, hd_per m] at h2h
  have hmul : (1 - blockPeriodProd h b) * d m = 0 := by linarith
  exact (mul_eq_zero.mp hmul).resolve_left hP

/-- Full-period product of `blockTerm h rRun sRun pA pB` equals
$(-1)^{r + s} (1 - p_A)^r (1 - p_B)^s$. -/
theorem blockPeriodProd_blockTerm (h : ℕ) (rRun sRun : Fin h → ℕ) (pA pB : ℝ) :
    blockPeriodProd h (blockTerm h rRun sRun pA pB) =
      (-1 : ℝ) ^ ((∑ k, rRun k) + ∑ k, sRun k) *
        (1 - pA) ^ (∑ k, rRun k) * (1 - pB) ^ (∑ k, sRun k) := by
  have hpre : ∀ n ≤ h,
      (∏ t ∈ Finset.range (2 * n), blockTerm h rRun sRun pA pB (1 + (t : ℤ))) =
      (-1 : ℝ) ^ ((∑ k ∈ Finset.univ.filter (fun k : Fin h ↦ k.1 < n), rRun k) +
          ∑ k ∈ Finset.univ.filter (fun k : Fin h ↦ k.1 < n), sRun k) *
        (1 - pA) ^ (∑ k ∈ Finset.univ.filter (fun k : Fin h ↦ k.1 < n), rRun k) *
        (1 - pB) ^ (∑ k ∈ Finset.univ.filter (fun k : Fin h ↦ k.1 < n), sRun k) := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      have hn_lt : n < h := hn
      let kn : Fin h := ⟨n, hn_lt⟩
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Finset.prod_range_succ,
        Finset.prod_range_succ, ih (Nat.le_of_lt hn_lt)]
      have hodd : blockTerm h rRun sRun pA pB (1 + ((2 * n : ℕ) : ℤ)) =
          (-1 : ℝ) ^ rRun kn * (1 - pA) ^ rRun kn := by
        have hidx : (1 + ((2 * n : ℕ) : ℤ)) = 2 * (kn.1 : ℤ) + 1 := by
          dsimp [kn]; omega
        rw [hidx, blockTerm_odd]
      have heven : blockTerm h rRun sRun pA pB (1 + ((2 * n + 1 : ℕ) : ℤ)) =
          (-1 : ℝ) ^ sRun kn * (1 - pB) ^ sRun kn := by
        have hidx : (1 + ((2 * n + 1 : ℕ) : ℤ)) = 2 * ((kn.1 : ℤ) + 1) := by
          dsimp [kn]; omega
        rw [hidx, blockTerm_even]
      have hfilt : Finset.univ.filter (fun k : Fin h ↦ k.1 < n + 1) =
          insert kn (Finset.univ.filter fun k : Fin h ↦ k.1 < n) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hk
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
          · exact Or.inr hlt
          · exact Or.inl (Fin.ext heq)
        · rintro (rfl | hlt)
          · exact Nat.lt_succ_self n
          · exact Nat.lt_succ_of_lt hlt
      have hnotmem : kn ∉ Finset.univ.filter (fun k : Fin h ↦ k.1 < n) := by simp [kn]
      rw [hodd, heven, hfilt, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem]
      simp only [pow_add]
      ring
  have hfull := hpre h le_rfl
  have huniv : Finset.univ.filter (fun k : Fin h ↦ k.1 < h) = Finset.univ :=
    Finset.filter_true_of_mem fun k _ ↦ k.2
  rw [huniv] at hfull
  exact hfull

/-- For $r + s > 0$ and $p_A, p_B \in (0, 1)$, the signed period factor
$1 - (-1)^{r+s}(1 - p_A)^r(1 - p_B)^s$ is nonzero. -/
theorem one_sub_signed_period_ne_zero {r s : ℕ} (hL : 0 < r + s) {pA pB : ℝ}
    (hpA0 : 0 < pA) (hpA1 : pA < 1) (hpB0 : 0 < pB) (hpB1 : pB < 1) :
    1 - (-1 : ℝ) ^ (r + s) * (1 - pA) ^ r * (1 - pB) ^ s ≠ 0 := by
  intro heq
  have hP1 : (-1 : ℝ) ^ (r + s) * ((1 - pA) ^ r * (1 - pB) ^ s) = 1 := by linarith
  have hsq : ((-1 : ℝ) ^ (r + s) * ((1 - pA) ^ r * (1 - pB) ^ s)) ^ 2 = 1 := by
    rw [hP1, one_pow]
  rw [mul_pow, ← pow_mul, mul_comm (r + s) 2, pow_mul, neg_one_sq, one_pow, one_mul] at hsq
  exact one_sub_period_sq_ne_zero hL hpA0 hpA1 hpB0 hpB1 (by linarith)

/-- Representation of the strategy structure factor $Q$ as
$\sum_{m=1}^{2h} Y_m - h (1 - \prod_{i=1}^{2h} b_i)$. -/
theorem structureFactorQ_eq_sum_blockPolyY {h : ℕ} (hh : 0 < h) (rRun sRun : Fin h → ℕ)
    (pA pB : ℝ) :
    structureFactorQ h rRun sRun pA pB =
      (∑ m ∈ Finset.Icc (1 : ℤ) (2 * (h : ℤ)),
        blockPolyY h (blockTerm h rRun sRun pA pB) m) -
      (h : ℝ) * (1 - blockPeriodProd h (blockTerm h rRun sRun pA pB)) := by
  let b := blockTerm h rRun sRun pA pB
  have hY : ∀ m : ℤ, blockPolyY h b m =
      1 + ∑ j ∈ Finset.Icc (1 : ℕ) (2 * h - 1),
        (-1 : ℝ) ^ j * ∏ i ∈ Finset.Icc m (m + (j : ℤ) - 1), b i := by
    intro m
    rw [blockPolyY_def, show 2 * h = (2 * h - 1) + 1 by omega, Finset.sum_range_succ',
      sum_Icc_one_eq_sum_range]
    have h0 : (-1 : ℝ) ^ 0 * ∏ t ∈ Finset.range 0, b (m + (t : ℤ)) = 1 := by simp
    rw [h0, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [prod_range_int_eq_prod_Icc]
  have hsumY : (∑ m ∈ Finset.Icc (1 : ℤ) (2 * (h : ℤ)), blockPolyY h b m) =
      (∑ _ ∈ Finset.Icc (1 : ℤ) (2 * (h : ℤ)), (1 : ℝ)) +
        ∑ m ∈ Finset.Icc (1 : ℤ) (2 * (h : ℤ)),
          ∑ j ∈ Finset.Icc (1 : ℕ) (2 * h - 1),
            (-1 : ℝ) ^ j * ∏ i ∈ Finset.Icc m (m + (j : ℤ) - 1), b i := by
    simp_rw [hY]
    exact Finset.sum_add_distrib
  have hcard : ∑ _ ∈ Finset.Icc (1 : ℤ) (2 * (h : ℤ)), (1 : ℝ) = 2 * (h : ℝ) := by
    simp only [Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_one]
    rw [show 2 * (h : ℤ) + 1 - 1 = 2 * (h : ℤ) by ring,
      show (2 * (h : ℤ)).toNat = 2 * h by omega]
    push_cast
    rfl
  rw [structureFactorQ_def, blockPeriodProd_eq_prod_Icc]
  change (h : ℝ) +
      (∑ m ∈ Finset.Icc (1 : ℤ) (2 * (h : ℤ)),
        ∑ j ∈ Finset.Icc (1 : ℕ) (2 * h - 1),
          (-1 : ℝ) ^ j * ∏ i ∈ Finset.Icc m (m + (j : ℤ) - 1), b i) +
      (h : ℝ) * ∏ i ∈ Finset.Icc (1 : ℤ) (2 * (h : ℤ)), b i =
    (∑ m ∈ Finset.Icc (1 : ℤ) (2 * (h : ℤ)), blockPolyY h b m) -
      (h : ℝ) * (1 - ∏ i ∈ Finset.Icc (1 : ℤ) (2 * (h : ℤ)), b i)
  rw [hsumY, hcard]
  ring

/-- For any alternating run-length pattern $D(\boldsymbol{a}(h, r, s))$ with $h > 0$, positive run
lengths, and arm winning probabilities $p_A, p_B \in (0, 1)$, the casino's asymptotic profit
expectation equals $2 Q S$. -/
theorem patternCasinoProfit_alternatingPattern {h : ℕ} (hh : 0 < h) {rRun sRun : Fin h → ℕ}
    (hr : ∀ k, 0 < rRun k) (hs : ∀ k, 0 < sRun k) {pA pB : ℝ}
    (hpA0 : 0 < pA) (hpA1 : pA < 1) (hpB0 : 0 < pB) (hpB1 : pB < 1) :
    patternCasinoProfit (alternatingPattern h rRun sRun) pA pB =
      2 * structureFactorQ h rRun sRun pA pB *
        parameterFactorS (∑ k, rRun k) (∑ k, sRun k) pA pB := by
  set W := alternatingPattern h rRun sRun
  set r := ∑ k, rRun k
  set s := ∑ k, sRun k
  have hW_ne : W ≠ [] := alternatingPattern_ne_nil hh hr
  have hrW : W.count Arm.armA = r := alternatingPattern_count_armA h rRun sRun
  have hsW : W.count Arm.armB = s := alternatingPattern_count_armB h rRun sRun
  have hr_pos : 0 < r := lt_of_lt_of_le (hr ⟨0, hh⟩)
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _))
  have hs_pos : 0 < s := lt_of_lt_of_le (hs ⟨0, hh⟩)
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _))
  have hL_pos : 0 < r + s := add_pos hr_pos hs_pos
  set x := 1 - pA
  set y := 1 - pB
  have hx1 : 1 + x ≠ 0 := by dsimp [x]; linarith
  have hy1 : 1 + y ≠ 0 := by dsimp [y]; linarith
  set α := 1 / (1 + x)
  set β := 1 / (1 + y)
  let u := patRecSol W pA pB
  have hu_step : ∀ n, u n + patFailSeq W pA pB n * u (n + 1) = 1 :=
    patRecSol_step hW_ne hpA0 hpA1 hpB0 hpB1
  have hu_per : ∀ n, u (n + W.length) = u n := patRecSol_periodic W pA pB
  let uA : Fin h → ℝ := fun k ↦ u (altOffset h rRun sRun k.1)
  let uB : Fin h → ℝ := fun k ↦ u (altOffset h rRun sRun k.1 + rRun k)
  let uAnext : Fin h → ℝ := fun k ↦ u (altOffset h rRun sRun (k.1 + 1))
  have hsum_uAnext : ∑ k : Fin h, uAnext k = ∑ k : Fin h, uA k := by
    let cyc : Fin h → Fin h := fun k ↦ ⟨(k.1 + 1) % h, Nat.mod_lt _ hh⟩
    refine Finset.sum_nbij' cyc (fun j ↦ ⟨(j.1 + (h - 1)) % h, Nat.mod_lt _ hh⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro k _
      refine Fin.ext ?_
      dsimp only [cyc]
      have hk := k.2
      by_cases htop : k.1 + 1 = h
      · rw [htop, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
        omega
      · have hmod1 : (k.1 + 1) % h = k.1 + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hmod1, show k.1 + 1 + (h - 1) = k.1 + 1 * h by omega,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
    · intro j _
      refine Fin.ext ?_
      dsimp only [cyc]
      have hj := j.2
      by_cases hj0 : j.1 = 0
      · have hmod1 : (0 + (h - 1)) % h = h - 1 := by
          rw [Nat.zero_add]
          exact Nat.mod_eq_of_lt (by omega)
        rw [hj0, hmod1, show h - 1 + 1 = h by omega, Nat.mod_self]
      · have hmod1 : (j.1 + (h - 1)) % h = j.1 - 1 := by
          rw [show j.1 + (h - 1) = (j.1 - 1) + 1 * h by omega,
            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod1, show j.1 - 1 + 1 = j.1 by omega, Nat.mod_eq_of_lt hj]
    · intro k _
      dsimp only [uAnext, uA, cyc]
      by_cases htop : k.1 + 1 = h
      · rw [htop, Nat.mod_self, altOffset_self, altOffset_zero]
        have h0 := hu_per 0
        rw [Nat.zero_add] at h0
        exact h0
      · rw [Nat.mod_eq_of_lt (by omega)]
  have hblock_sum : (∑ j ∈ Finset.range W.length, u j) - ((r : ℝ) * α + (s : ℝ) * β) =
      -(α - β) * ∑ k : Fin h, (uA k - uB k) := by
    have hsplit := sum_range_altOffset h rRun sRun u h le_rfl
    have huniv : Finset.univ.filter (fun k : Fin h ↦ k.1 < h) = Finset.univ :=
      Finset.filter_true_of_mem fun k _ ↦ k.2
    rw [altOffset_self] at hsplit
    rw [huniv] at hsplit
    have hr_sum : (r : ℝ) * α = ∑ k : Fin h, (rRun k : ℝ) / (1 + x) := by
      dsimp [r, α]
      rw [Nat.cast_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hs_sum : (s : ℝ) * β = ∑ k : Fin h, (sRun k : ℝ) / (1 + y) := by
      dsimp [s, β]
      rw [Nat.cast_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hkA : ∀ k : Fin h,
        (∑ t ∈ Finset.range (rRun k), u (altOffset h rRun sRun k.1 + t)) -
          (rRun k : ℝ) / (1 + x) = (x / (1 + x)) * (uA k - uB k) := by
      intro k
      exact const_run_sum hu_step hx1 (altOffset h rRun sRun k.1) (rRun k)
        (fun t ht ↦ patFailSeq_alternating_armA h rRun sRun pA pB k ht)
    have hkB : ∀ k : Fin h,
        (∑ t ∈ Finset.range (sRun k), u (altOffset h rRun sRun k.1 + rRun k + t)) -
          (sRun k : ℝ) / (1 + y) = (y / (1 + y)) * (uB k - uAnext k) := by
      intro k
      have hcs := const_run_sum hu_step hy1 (altOffset h rRun sRun k.1 + rRun k) (sRun k)
        (fun t ht ↦ patFailSeq_alternating_armB h rRun sRun pA pB k ht)
      rwa [← altOffset_succ] at hcs
    rw [hsplit, hr_sum, hs_sum, Finset.sum_add_distrib,
      show ∀ a b c d : ℝ, (a + b) - (c + d) = (a - c) + (b - d) by intros; ring,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      Finset.sum_congr rfl fun k _ ↦ hkA k, Finset.sum_congr rfl fun k _ ↦ hkB k,
      ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      hsum_uAnext]
    have hcoef : x / (1 + x) - y / (1 + y) = -(α - β) := by
      dsimp [α, β]
      field_simp [hx1, hy1]
      ring
    linear_combination (∑ k : Fin h, uA k - ∑ k : Fin h, uB k) * hcoef
  set b := blockTerm h rRun sRun pA pB
  let v : ℤ → ℝ := fun m ↦
    let n : ℕ := ((m - 1) % (2 * (h : ℤ))).toNat
    have hn : n / 2 < h := by
      have hlt := Int.emod_lt_of_pos (m - 1) (by omega : (0 : ℤ) < 2 * (h : ℤ))
      have hnn := Int.emod_nonneg (m - 1) (by omega : (2 * (h : ℤ)) ≠ 0)
      omega
    if n % 2 = 0 then uA ⟨n / 2, hn⟩ - β else α - uB ⟨n / 2, hn⟩
  have hv_per : ∀ m : ℤ, v (m + 2 * (h : ℤ)) = v m := by
    intro m
    have hmod : (m + 2 * (h : ℤ) - 1) % (2 * (h : ℤ)) = (m - 1) % (2 * (h : ℤ)) := by
      rw [show m + 2 * (h : ℤ) - 1 = (m - 1) + 2 * (h : ℤ) by ring, Int.add_emod_right]
    simp only [v, hmod]
  have hv_odd : ∀ k : Fin h, v (2 * (k.1 : ℤ) + 1) = uA k - β := by
    intro k
    have hnat : ((2 * (k.1 : ℤ) + 1 - 1) % (2 * (h : ℤ))).toNat = 2 * k.1 := by
      have : (2 * (k.1 : ℤ) + 1 - 1) % (2 * (h : ℤ)) = 2 * (k.1 : ℤ) := by
        rw [show 2 * (k.1 : ℤ) + 1 - 1 = 2 * (k.1 : ℤ) by ring]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      omega
    simp only [v, hnat, Nat.mul_mod_right, ↓reduceIte]
    have hfin : (⟨2 * k.1 / 2, by omega⟩ : Fin h) = k := Fin.ext (by dsimp; omega)
    rw [hfin]
  have hv_even : ∀ k : Fin h, v (2 * ((k.1 : ℤ) + 1)) = α - uB k := by
    intro k
    have hnat : ((2 * ((k.1 : ℤ) + 1) - 1) % (2 * (h : ℤ))).toNat = 2 * k.1 + 1 := by
      have : (2 * ((k.1 : ℤ) + 1) - 1) % (2 * (h : ℤ)) = 2 * (k.1 : ℤ) + 1 := by
        rw [show 2 * ((k.1 : ℤ) + 1) - 1 = 2 * (k.1 : ℤ) + 1 by ring]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      omega
    simp only [v, hnat, show (2 * k.1 + 1) % 2 = 1 by omega, one_ne_zero, ↓reduceIte]
    have hfin : (⟨(2 * k.1 + 1) / 2, by omega⟩ : Fin h) = k := Fin.ext (by dsimp; omega)
    rw [hfin]
  have hv_step_fund : ∀ k : Fin h,
      v (2 * (k.1 : ℤ) + 1) + b (2 * (k.1 : ℤ) + 1) * v (2 * ((k.1 : ℤ) + 1)) = α - β ∧
      v (2 * ((k.1 : ℤ) + 1)) + b (2 * ((k.1 : ℤ) + 1)) * v (2 * ((k.1 : ℤ) + 1) + 1) = α - β := by
    intro k
    constructor
    · rw [hv_odd k, hv_even k]
      have hjump := const_run_jump hu_step hx1 (altOffset h rRun sRun k.1) (rRun k)
        (fun t ht ↦ patFailSeq_alternating_armA h rRun sRun pA pB k ht)
      have hb_odd : b (2 * (k.1 : ℤ) + 1) = (-1 : ℝ) ^ rRun k * x ^ rRun k :=
        blockTerm_odd _ _ _ _ _ k
      change uA k - α = (-1 : ℝ) ^ rRun k * x ^ rRun k * (uB k - α) at hjump
      rw [← hb_odd] at hjump
      linarith
    · rw [hv_even k]
      have hnext_v : v (2 * ((k.1 : ℤ) + 1) + 1) = uAnext k - β := by
        by_cases htop : k.1 + 1 = h
        · have hidx : 2 * ((k.1 : ℤ) + 1) + 1 = 1 + 2 * (h : ℤ) := by omega
          rw [hidx, hv_per 1]
          have h1 : v 1 = uA ⟨0, hh⟩ - β := hv_odd ⟨0, hh⟩
          have h0 : u W.length = u 0 := by simpa using hu_per 0
          dsimp only [uAnext, uA] at h1 ⊢
          rw [htop, altOffset_self, h0, ← altOffset_zero h rRun sRun]
          exact h1
        · let k' : Fin h := ⟨k.1 + 1, by omega⟩
          have hidx : 2 * ((k.1 : ℤ) + 1) + 1 = 2 * (k'.1 : ℤ) + 1 := by dsimp [k']
          rw [hidx, hv_odd k']
      rw [hnext_v]
      have hjump := const_run_jump hu_step hy1 (altOffset h rRun sRun k.1 + rRun k) (sRun k)
        (fun t ht ↦ patFailSeq_alternating_armB h rRun sRun pA pB k ht)
      rw [← altOffset_succ] at hjump
      have hb_even : b (2 * ((k.1 : ℤ) + 1)) = (-1 : ℝ) ^ sRun k * y ^ sRun k :=
        blockTerm_even _ _ _ _ _ k
      change uB k - β = (-1 : ℝ) ^ sRun k * y ^ sRun k * (uAnext k - β) at hjump
      rw [← hb_even] at hjump
      linarith
  have hv_step : ∀ m : ℤ, v m + b m * v (m + 1) = α - β := by
    intro m
    let r₀ := (m - 1) % (2 * (h : ℤ))
    let q₀ := (m - 1) / (2 * (h : ℤ))
    have hPpos : (0 : ℤ) < 2 * (h : ℤ) := by omega
    have hr₀_nn : 0 ≤ r₀ := Int.emod_nonneg _ hPpos.ne'
    have hr₀_lt : r₀ < 2 * (h : ℤ) := Int.emod_lt_of_pos _ hPpos
    have hm_decomp : m = (r₀ + 1) + q₀ * (2 * (h : ℤ)) := by
      have := int_eq_emod_add_ediv (m - 1) (2 * (h : ℤ))
      dsimp [r₀, q₀]
      linarith
    have hper_f : ∀ i : ℤ,
        (v (i + 2 * (h : ℤ)) + b (i + 2 * (h : ℤ)) * v (i + 2 * (h : ℤ) + 1)) =
        (v i + b i * v (i + 1)) := by
      intro i
      rw [hv_per, show b (i + 2 * (h : ℤ)) = b i from blockTerm_periodic h rRun sRun pA pB i,
        show i + 2 * (h : ℤ) + 1 = (i + 1) + 2 * (h : ℤ) by ring, hv_per]
    have hmul_f : ∀ (i q : ℤ),
        v (i + q * (2 * (h : ℤ))) + b (i + q * (2 * (h : ℤ))) * v (i + q * (2 * (h : ℤ)) + 1) =
        v i + b i * v (i + 1) := by
      intro i q
      induction q using Int.induction_on with
      | zero => simp
      | succ n ih =>
        rw [show i + ((n : ℤ) + 1) * (2 * (h : ℤ)) =
          (i + (n : ℤ) * (2 * (h : ℤ))) + 2 * (h : ℤ) by ring, hper_f, ih]
      | pred n ih =>
        have hs := hper_f (i + (-(n : ℤ) - 1) * (2 * (h : ℤ)))
        rw [show (i + (-(n : ℤ) - 1) * (2 * (h : ℤ))) + 2 * (h : ℤ) =
          i + (-(n : ℤ)) * (2 * (h : ℤ)) by ring] at hs
        exact hs.symm.trans ih
    rw [hm_decomp, hmul_f]
    let n : ℕ := r₀.toNat
    have hn_eq : (n : ℤ) = r₀ := Int.toNat_of_nonneg hr₀_nn
    let k : Fin h := ⟨n / 2, by omega⟩
    by_cases hpar : n % 2 = 0
    · have hr1 : r₀ + 1 = 2 * (k.1 : ℤ) + 1 := by dsimp [k]; omega
      rw [hr1, show 2 * (k.1 : ℤ) + 1 + 1 = 2 * ((k.1 : ℤ) + 1) by ring]
      exact (hv_step_fund k).1
    · have hr1 : r₀ + 1 = 2 * ((k.1 : ℤ) + 1) := by dsimp [k]; omega
      rw [hr1]
      exact (hv_step_fund k).2
  set P := blockPeriodProd h b
  have hP_val : P = (-1 : ℝ) ^ (r + s) * (1 - pA) ^ r * (1 - pB) ^ s :=
    blockPeriodProd_blockTerm h rRun sRun pA pB
  have hP1 : 1 - P ≠ 0 := by
    rw [hP_val]
    exact one_sub_signed_period_ne_zero hL_pos hpA0 hpA1 hpB0 hpB1
  have hv_eq : ∀ m : ℤ, v m = ((α - β) / (1 - P)) * blockPolyY h b m := by
    intro m
    let d : ℤ → ℝ := fun i ↦ v i - ((α - β) / (1 - P)) * blockPolyY h b i
    have hd0 : d m = 0 := by
      refine blockRec_unique_zero hh (blockTerm_periodic h rRun sRun pA pB) ?_ ?_ hP1 m
      · intro i
        dsimp [d]
        rw [hv_per, blockPolyY_periodic (blockTerm_periodic h rRun sRun pA pB)]
      · intro i
        dsimp [d]
        have hvs := hv_step i
        have hYs := blockPolyY_step hh (blockTerm_periodic h rRun sRun pA pB) i
        calc v i - (α - β) / (1 - P) * blockPolyY h b i +
              b i * (v (i + 1) - (α - β) / (1 - P) * blockPolyY h b (i + 1))
          _ = (v i + b i * v (i + 1)) -
              ((α - β) / (1 - P)) * (blockPolyY h b i + b i * blockPolyY h b (i + 1)) := by ring
          _ = (α - β) - ((α - β) / (1 - P)) * (1 - P) := by rw [hvs, hYs]
          _ = 0 := by rw [div_mul_cancel₀ _ hP1, sub_self]
    dsimp [d] at hd0
    linarith
  have hsum_Icc_pair : ∀ f : ℤ → ℝ,
      ∑ m ∈ Finset.Icc (1 : ℤ) (2 * (h : ℤ)), f m =
        ∑ k : Fin h, (f (2 * (k.1 : ℤ) + 1) + f (2 * ((k.1 : ℤ) + 1))) := by
    intro f
    have hpre : ∀ n ≤ h, ∑ m ∈ Finset.Icc (1 : ℤ) (2 * (n : ℤ)), f m =
        ∑ k ∈ Finset.univ.filter (fun k : Fin h ↦ k.1 < n),
          (f (2 * (k.1 : ℤ) + 1) + f (2 * ((k.1 : ℤ) + 1))) := by
      intro n hn
      induction n with
      | zero => simp
      | succ n ih =>
        have hn_lt : n < h := hn
        let kn : Fin h := ⟨n, hn_lt⟩
        rw [show 2 * ((n + 1 : ℕ) : ℤ) = (2 * (n : ℤ) + 1) + 1 by push_cast; ring,
          sum_Icc_int_succ_top f (by omega), sum_Icc_int_succ_top f (by omega),
          ih (Nat.le_of_lt hn_lt)]
        have hfilt : Finset.univ.filter (fun k : Fin h ↦ k.1 < n + 1) =
            insert kn (Finset.univ.filter fun k : Fin h ↦ k.1 < n) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro hk
            rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
            · exact Or.inr hlt
            · exact Or.inl (Fin.ext heq)
          · rintro (rfl | hlt)
            · exact Nat.lt_succ_self n
            · exact Nat.lt_succ_of_lt hlt
        have hnotmem : kn ∉ Finset.univ.filter (fun k : Fin h ↦ k.1 < n) := by simp [kn]
        rw [hfilt, Finset.sum_insert hnotmem]
        dsimp [kn]
        rw [show 2 * (n : ℤ) + 1 + 1 = 2 * ((n : ℤ) + 1) by ring]
        ring
    have hfull := hpre h le_rfl
    have huniv : Finset.univ.filter (fun k : Fin h ↦ k.1 < h) = Finset.univ :=
      Finset.filter_true_of_mem fun k _ ↦ k.2
    rwa [huniv] at hfull
  have hsum_uAB : ∑ k : Fin h, (uA k - uB k) =
      ((α - β) / (1 - P)) * structureFactorQ h rRun sRun pA pB := by
    let γ := α - β
    have hk_pair : ∀ k : Fin h,
        uA k - uB k = v (2 * (k.1 : ℤ) + 1) + v (2 * ((k.1 : ℤ) + 1)) - γ := by
      intro k
      rw [hv_odd k, hv_even k]
      dsimp only [γ]
      ring
    simp_rw [hk_pair, Finset.sum_sub_distrib, ← hsum_Icc_pair v, hv_eq, ← Finset.mul_sum]
    have hconst : ∑ _ : Fin h, γ = (h : ℝ) * γ := by simp
    rw [hconst, structureFactorQ_eq_sum_blockPolyY hh rRun sRun pA pB]
    change (α - β) / (1 - P) * ∑ i ∈ Finset.Icc 1 (2 * (h : ℤ)), blockPolyY h b i -
        (h : ℝ) * (α - β) =
      (α - β) / (1 - P) *
        ((∑ m ∈ Finset.Icc 1 (2 * (h : ℤ)), blockPolyY h b m) - (h : ℝ) * (1 - P))
    calc (α - β) / (1 - P) * ∑ i ∈ Finset.Icc 1 (2 * (h : ℤ)), blockPolyY h b i -
          (h : ℝ) * (α - β)
      _ = (α - β) / (1 - P) * ∑ i ∈ Finset.Icc 1 (2 * (h : ℤ)), blockPolyY h b i -
          (h : ℝ) * ((α - β) / (1 - P) * (1 - P)) := by rw [div_mul_cancel₀ _ hP1]
      _ = (α - β) / (1 - P) *
          ((∑ m ∈ Finset.Icc 1 (2 * (h : ℤ)), blockPolyY h b m) - (h : ℝ) * (1 - P)) := by ring
  rw [patternCasinoProfit_eq_sum_patRecSol hW_ne hpA0 hpA1 hpB0 hpB1]
  dsimp only
  rw [hrW, hsW]
  have h2A : 2 - pA = 1 + x := by dsimp [x]; ring
  have h2B : 2 - pB = 1 + y := by dsimp [y]; ring
  have hsub_u : (r : ℝ) / (2 - pA) + (s : ℝ) / (2 - pB) - ∑ j ∈ Finset.range W.length, u j =
      (α - β) * ∑ k : Fin h, (uA k - uB k) := by
    rw [h2A, h2B, show (r : ℝ) / (1 + x) = (r : ℝ) * α by dsimp [α]; ring,
      show (s : ℝ) / (1 + y) = (s : ℝ) * β by dsimp [β]; ring]
    linarith
  change (2 / ((r + s : ℕ) : ℝ)) *
      ((r : ℝ) / (2 - pA) + (s : ℝ) / (2 - pB) - ∑ j ∈ Finset.range W.length, u j) = _
  rw [hsub_u, hsum_uAB, parameterFactorS_def]
  have hLr_ne : ((r + s : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hL_pos.ne'
  have hden2 : 1 - (1 - pA) ^ (2 * r) * (1 - pB) ^ (2 * s) ≠ 0 := by
    have heq2 : (1 - pA) ^ (2 * r) * (1 - pB) ^ (2 * s) = ((1 - pA) ^ r * (1 - pB) ^ s) ^ 2 := by
      rw [mul_comm 2 r, mul_comm 2 s, pow_mul, pow_mul, mul_pow]
    rw [heq2]
    exact one_sub_period_sq_ne_zero hL_pos hpA0 hpA1 hpB0 hpB1
  have hP_sq : 1 - (1 - pA) ^ (2 * r) * (1 - pB) ^ (2 * s) = (1 - P) * (1 + P) := by
    have hP2_eq : P ^ 2 = (1 - pA) ^ (2 * r) * (1 - pB) ^ (2 * s) := by
      rw [hP_val, mul_assoc, mul_pow, ← pow_mul, mul_comm (r + s) 2, pow_mul, neg_one_sq,
        one_pow, one_mul, mul_pow, ← pow_mul, ← pow_mul, mul_comm r 2, mul_comm s 2]
    rw [← hP2_eq]
    ring
  have hαβ : α - β = (pA - pB) / ((2 - pA) * (2 - pB)) := by
    dsimp [α, β, x, y]
    field_simp [show (2 - pA : ℝ) ≠ 0 by linarith, show (2 - pB : ℝ) ≠ 0 by linarith]
    ring
  rw [hαβ, ← hP_val, hP_sq]
  have hP_plus : 1 + P ≠ 0 := fun h0 ↦ hden2 (by rw [hP_sq, h0, mul_zero])
  field_simp [hLr_ne, hP1, hP_plus, show (2 - pA : ℝ) ≠ 0 by linarith,
    show (2 - pB : ℝ) ≠ 0 by linarith]

/-- For the two-block pattern $D_1 = A^r B^s$ with $r, s > 0$ and $p_A, p_B \in (0, 1)$, the
casino's asymptotic profit expectation equals
$2 S(r, s, p_A, p_B) (1 - (-1)^r (1 - p_A)^r) (1 - (-1)^s (1 - p_B)^s)$. -/
theorem patternCasinoProfit_twoBlock {r s : ℕ} (hr : 0 < r) (hs : 0 < s) {pA pB : ℝ}
    (hpA0 : 0 < pA) (hpA1 : pA < 1) (hpB0 : 0 < pB) (hpB1 : pB < 1) :
    patternCasinoProfit (List.replicate r Arm.armA ++ List.replicate s Arm.armB) pA pB =
      2 * parameterFactorS r s pA pB *
        (1 - (-1 : ℝ) ^ r * (1 - pA) ^ r) * (1 - (-1 : ℝ) ^ s * (1 - pB) ^ s) := by
  have halt : List.replicate r Arm.armA ++ List.replicate s Arm.armB =
      alternatingPattern 1 (fun _ ↦ r) (fun _ ↦ s) := by
    rw [alternatingPattern_def]
    have hfr : List.finRange 1 = [0] := rfl
    simp [hfr]
  rw [halt, patternCasinoProfit_alternatingPattern Nat.one_pos (fun _ ↦ hr) (fun _ ↦ hs)
    hpA0 hpA1 hpB0 hpB1]
  have hQ : structureFactorQ 1 (fun _ ↦ r) (fun _ ↦ s) pA pB =
      (1 - (-1 : ℝ) ^ r * (1 - pA) ^ r) * (1 - (-1 : ℝ) ^ s * (1 - pB) ^ s) := by
    rw [structureFactorQ_def]
    dsimp only
    have hIcc2 : Finset.Icc (1 : ℤ) (2 * ((1 : ℕ) : ℤ)) = {1, 2} := by decide
    have hIcc1 : Finset.Icc (1 : ℕ) (2 * 1 - 1) = {1} := by decide
    rw [hIcc2, hIcc1]
    simp only [Finset.sum_insert (by decide : (1 : ℤ) ∉ ({2} : Finset ℤ)), Finset.sum_singleton,
      Finset.prod_insert (by decide : (1 : ℤ) ∉ ({2} : Finset ℤ)), Finset.prod_singleton]
    have h11 : Finset.Icc (1 : ℤ) (1 + ((1 : ℕ) : ℤ) - 1) = {1} := by decide
    have h22 : Finset.Icc (2 : ℤ) (2 + ((1 : ℕ) : ℤ) - 1) = {2} := by decide
    rw [h11, h22, Finset.prod_singleton, Finset.prod_singleton]
    have hb1 : blockTerm 1 (fun _ ↦ r) (fun _ ↦ s) pA pB 1 = (-1 : ℝ) ^ r * (1 - pA) ^ r := by
      simpa using blockTerm_odd 1 (fun _ ↦ r) (fun _ ↦ s) pA pB 0
    have hb2 : blockTerm 1 (fun _ ↦ r) (fun _ ↦ s) pA pB 2 = (-1 : ℝ) ^ s * (1 - pB) ^ s := by
      simpa using blockTerm_even 1 (fun _ ↦ r) (fun _ ↦ s) pA pB 0
    rw [hb1, hb2]
    ring
  rw [hQ]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  ring

/-- The reversed periodic profit difference `literalPeriodicProfitFormula W pA pB` equals the
negation of `patternCasinoProfit W pA pB` for every periodic pattern `W` and parameters `pA, pB`. -/
theorem literalPeriodicProfitFormula_eq_neg (W : List Arm) (pA pB : ℝ) :
    literalPeriodicProfitFormula W pA pB = -patternCasinoProfit W pA pB := by
  rw [literalPeriodicProfitFormula_def, patternCasinoProfit_def]
  ring

/-- Concrete two-arm alternating strategy `[Arm.armA, Arm.armB]` with $p_A = 4/5$ and $p_B = 1/5$
demonstrating that `patternCasinoProfit` equals $+25/126$ whereas `literalPeriodicProfitFormula`
equals $-25/126 < 0$. -/
theorem literalPeriodicProfitFormula_counterexample :
    patternCasinoProfit [Arm.armA, Arm.armB] (4 / 5) (1 / 5) = 25 / 126 ∧
      literalPeriodicProfitFormula [Arm.armA, Arm.armB] (4 / 5) (1 / 5) = -(25 / 126) ∧
      literalPeriodicProfitFormula [Arm.armA, Arm.armB] (4 / 5) (1 / 5) < 0 := by
  have hprof : patternCasinoProfit [Arm.armA, Arm.armB] (4 / 5) (1 / 5) = 25 / 126 := by
    have hlist : ([Arm.armA, Arm.armB] : List Arm) =
        List.replicate 1 Arm.armA ++ List.replicate 1 Arm.armB := rfl
    rw [hlist, patternCasinoProfit_twoBlock Nat.one_pos Nat.one_pos
      (by norm_num) (by norm_num) (by norm_num) (by norm_num), parameterFactorS_def]
    norm_num
  have hlit : literalPeriodicProfitFormula [Arm.armA, Arm.armB] (4 / 5) (1 / 5) = -(25 / 126) := by
    rw [literalPeriodicProfitFormula_eq_neg, hprof]
  exact ⟨hprof, hlit, by rw [hlit]; norm_num⟩

end Papers.arxiv_2212_11766
