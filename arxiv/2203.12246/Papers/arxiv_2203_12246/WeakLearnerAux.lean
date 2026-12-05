module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhihuai Chen, Siyao Guo, Qian Li, Chengyu
   Lin, Xiaoming Sun, "New Distinguishers for Negation-Limited Weak Pseudorandom Functions",
   arXiv:2203.12246, https://arxiv.org/abs/2203.12246. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.MachineLearning.UniformLearning.Basic
public import Mathlib.Data.BitVec
public import Papers.arxiv_2203_12246.BasicInequalities
public import Papers.arxiv_2203_12246.CircuitArith
public import Papers.arxiv_2203_12246.SliceBasis
public import Papers.arxiv_2203_12246.SliceRounding

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.UniformBridge
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2203_12246.SliceEstimator
import Papers.arxiv_2203_12246.SliceFourier

/-!
# Auxiliary Lemmas for Algorithm 2 Weak Learning

This module provides the fixed-point overflow invariants, slice approximation accuracy,
keyed-minimum winner selection, validation Hoeffding union bound, sample-splitting union bound,
and parameter/gate-count bounds supporting Proposition 5.1 (`prop:learner`) and Theorem 1.4
(`thm:learner`) in `Papers.arxiv_2203_12246.WeakLearner`.

## Main definitions

* `Papers.arxiv_2203_12246.pickMinKey`: auxiliary argmin fold tracking the winning candidate
  alongside its minimum `BitVec` key.

## Main results

* `Papers.arxiv_2203_12246.foldl_keyedMinWord_eq_pickMinKey`, `pickMinKey_spec`:
  query-independent winner selection for `keyedMinWord`.
* `Papers.arxiv_2203_12246.learner_no_overflow`: fixed-point no-overflow invariants for
  `gPosWord` and `gNegWord`.
* `Papers.arxiv_2203_12246.gWord_approx_exists_cand`: deterministic slice-accuracy guarantee.
* `Papers.arxiv_2203_12246.validation_good_event_prob`, `split_sample_union_bound`: validation
  concentration and two-block sample-splitting union bound.
* `Papers.arxiv_2203_12246.learner_param_bounds`, `learner_gate_bound`: explicit sample,
  word-width, and circuit gate bounds for Algorithm 2.
-/

public section

namespace Papers.arxiv_2203_12246

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.MachineLearning.UniformLearning Cslib.Probability
open Finset Real
open scoped BigOperators

/-! ### Keyed-minimum winner selection independent of the query payload -/

/-- Auxiliary argmin fold tracking the winning candidate element alongside its minimum key. -/
def pickMinKey {α : Type*} {w : ℕ} (key : α → BitVec w) (l : List α)
    (acc : BitVec w × Option α) : BitVec w × Option α :=
  l.foldl (fun p c => if (key c).ult p.1 then (key c, some c) else p) acc

/-- `keyedMinWord` fold on payload evaluations agrees with evaluating the single candidate returned
by `pickMinKey`, uniformly over all evaluation maps `eval : α → Bool`. -/
theorem foldl_keyedMinWord_eq_pickMinKey {α : Type*} {w : ℕ}
    (key : α → BitVec w) (eval : α → Bool) (b₀ : Bool)
    (l : List α) (acc : BitVec w × Option α) :
    ((l.map fun c => (key c, eval c)).foldl keyedMinWord
        (acc.1, match acc.2 with | some c => eval c | none => b₀)) =
      ((pickMinKey key l acc).1,
        match (pickMinKey key l acc).2 with | some c => eval c | none => b₀) := by
  induction l generalizing acc with
  | nil => rfl
  | cons c tl ih =>
    simp only [List.map_cons, List.foldl_cons, pickMinKey]
    by_cases hult : (key c).ult acc.1 = true
    · have h1 : keyedMinWord
          (acc.1, match acc.2 with | some a => eval a | none => b₀) (key c, eval c) =
          (key c, eval c) := by
        rw [keyedMinWord_eq]
        simp [hult]
      rw [h1]
      simp only [hult, ↓reduceIte]
      exact ih (key c, some c)
    · have h1 : keyedMinWord
          (acc.1, match acc.2 with | some a => eval a | none => b₀) (key c, eval c) =
          (acc.1, match acc.2 with | some a => eval a | none => b₀) := by
        rw [keyedMinWord_eq]
        simp [hult]
      rw [h1]
      simp only [hult]
      exact ih acc

/-- Specification of `pickMinKey`: returns either the initial accumulator or a list element, and
its key is at most the initial key and every key in the list. -/
theorem pickMinKey_spec {α : Type*} {w : ℕ} (key : α → BitVec w)
    (l : List α) (acc : BitVec w × Option α) :
    (pickMinKey key l acc = acc ∨ ∃ c ∈ l, pickMinKey key l acc = (key c, some c)) ∧
      (pickMinKey key l acc).1.toNat ≤ acc.1.toNat ∧
      ∀ c ∈ l, (pickMinKey key l acc).1.toNat ≤ (key c).toNat := by
  induction l generalizing acc with
  | nil => simp [pickMinKey]
  | cons c tl ih =>
    simp only [pickMinKey, List.foldl_cons]
    let nxt : BitVec w × Option α := if (key c).ult acc.1 then (key c, some c) else acc
    have hstep : nxt.1.toNat ≤ acc.1.toNat ∧ nxt.1.toNat ≤ (key c).toNat ∧
        (nxt = acc ∨ nxt = (key c, some c)) := by
      dsimp only [nxt]
      by_cases hlt : (key c).toNat < acc.1.toNat
      · have hult : (key c).ult acc.1 = true := by simp [BitVec.ult, hlt]
        simp only [hult, ↓reduceIte]
        exact ⟨le_of_lt hlt, le_rfl, Or.inr trivial⟩
      · have hult : (key c).ult acc.1 = false := by simp [BitVec.ult, hlt]
        simp only [hult, Bool.false_eq_true, ↓reduceIte]
        exact ⟨le_rfl, not_lt.mp hlt, Or.inl trivial⟩
    have hrec := ih nxt
    refine ⟨?_, hrec.2.1.trans hstep.1, fun a ha => ?_⟩
    · rcases hrec.1 with hEq | ⟨a, ha, hEq⟩
      · rcases hstep.2.2 with h1 | h2
        · exact Or.inl (hEq.trans h1)
        · exact Or.inr ⟨c, List.mem_cons_self .., hEq.trans h2⟩
      · exact Or.inr ⟨a, List.mem_cons_of_mem c ha, hEq⟩
    · rcases List.mem_cons.mp ha with rfl | hmem
      · exact hrec.2.1.trans hstep.2.1
      · exact hrec.2.2 a hmem

/-! ### Fixed-point overflow, approximation accuracy, validation, and complexity helpers -/

/-- No-overflow invariants for all Algorithm 2 `BitVec w` arithmetic on slices `r ∈ [L, U]`. -/
theorem learner_no_overflow {n d L U m₁ m₂ M_scale P_inv S_max w : ℕ} {p_min : ℝ}
    (hn1 : 1 ≤ n) (h4L : n ≤ 4 * L) (h4U : 4 * U ≤ 3 * n) (h8d : 8 * d ≤ n)
    (hm1_pos : 0 < m₁) (hM_pos : 1 ≤ M_scale) (hP_pos : 1 ≤ P_inv) (hw_pos : 0 < w)
    (hp_pos : 0 < p_min) (hp_le : ∀ r ∈ Finset.Icc L U, p_min ≤ (n.choose r : ℝ) / (2 : ℝ) ^ n)
    (hP_inv_ge : 1 / p_min ≤ (P_inv : ℝ))
    (hS_eq : S_max = 100 * (n + 1) ^ d * (2 * m₁ * n ^ (2 * d) * M_scale * P_inv * 32 ^ d) +
        200 * M_scale + m₂ + n + 4)
    (hS_lt_2w : S_max < 2 ^ w) :
    m₂ + 1 < 2 ^ w ∧
    ∀ r ∈ Finset.Icc L U, ∀ (z₁ : BitString (m₁ * (n + 1))) (x : BitString n),
      let Bterm := 2 * m₁ * n ^ (2 * d) * M_scale * P_inv * 32 ^ d
      (gPosWord w M_scale m₁ n d r z₁ x).toNat ≤ (n + 1) ^ d * Bterm ∧
      (gNegWord w M_scale m₁ n d r z₁ x).toNat ≤ (n + 1) ^ d * Bterm ∧
      (gPosWord w M_scale m₁ n d r z₁ x).toNat * 100 + 100 * M_scale < 2 ^ w ∧
      (gNegWord w M_scale m₁ n d r z₁ x).toNat * 100 + 200 * M_scale < 2 ^ w ∧
      (((gPosWord w M_scale m₁ n d r z₁ x).toNat : ℝ) -
        ((gNegWord w M_scale m₁ n d r z₁ x).toNat : ℝ)) =
        ∑ p : Σ d' : Fin (d + 1), TopSet n d'.1,
          (evalScaledWeight M_scale m₁ n r p.1.1 p.2 : ℝ) *
            (∑ j : Fin m₁, (if weight (unpackSampleX z₁ j) = r then (1 : ℝ) else 0) *
              signVal (unpackSampleY z₁ j) * chiBasis p.2 (unpackSampleX z₁ j)) *
            chiBasis p.2 x := by
  have hm2_lt : m₂ + 1 < 2 ^ w := lt_of_le_of_lt (by omega) hS_lt_2w
  refine ⟨hm2_lt, ?_⟩
  intro r hrIcc z₁ x
  dsimp only
  have hr1 : n ≤ 4 * r := h4L.trans (Nat.mul_le_mul_left 4 (Finset.mem_Icc.mp hrIcc).1)
  have hr2 : 4 * r ≤ 3 * n := (Nat.mul_le_mul_left 4 (Finset.mem_Icc.mp hrIcc).2).trans h4U
  have hr_le : r ≤ n := by omega
  have hpr_ge : p_min ≤ (n.choose r : ℝ) / (2 : ℝ) ^ n := hp_le r hrIcc
  let Bterm : ℕ := 2 * m₁ * n ^ (2 * d) * M_scale * P_inv * 32 ^ d
  have hpos_n1 : 1 ≤ (n + 1) ^ d := Nat.one_le_pow _ _ (by omega)
  have hpos_n2 : 1 ≤ n ^ (2 * d) := Nat.one_le_pow _ _ hn1
  have hpos_32 : 1 ≤ 32 ^ d := Nat.one_le_pow _ _ (by norm_num)
  have hBterm_lt : (n + 1) ^ d * Bterm < 2 ^ w := by
    have h1 : (n + 1) ^ d * Bterm ≤ 100 * (n + 1) ^ d * Bterm := by
      have := Nat.mul_le_mul_right ((n + 1) ^ d * Bterm) (by norm_num : 1 ≤ 100)
      have hrew : 100 * ((n + 1) ^ d * Bterm) = 100 * (n + 1) ^ d * Bterm := by ring
      omega
    exact lt_of_le_of_lt (h1.trans (by dsimp only [Bterm]; omega)) hS_lt_2w
  have h100_lt : 100 * ((n + 1) ^ d * Bterm) + 200 * M_scale < 2 ^ w := by
    have hrew : 100 * ((n + 1) ^ d * Bterm) = 100 * (n + 1) ^ d * Bterm := by ring
    exact lt_of_le_of_lt (by dsimp only [Bterm] at hrew ⊢; omega) hS_lt_2w
  have hle_Bterm_lt : ∀ a ≤ Bterm, a < 2 ^ w := fun a ha => by
    have h1 : a ≤ (n + 1) ^ d * Bterm := by
      calc a ≤ 1 * Bterm := by simpa using ha
        _ ≤ (n + 1) ^ d * Bterm := Nat.mul_le_mul_right Bterm hpos_n1
    exact lt_of_le_of_lt h1 hBterm_lt
  have hper : ∀ p ∈ topSetPairs n d,
      (gTermPosWord w M_scale m₁ n r p.1.1 p.2 z₁ x).toNat ≤ Bterm ∧
      (gTermNegWord w M_scale m₁ n r p.1.1 p.2 z₁ x).toNat ≤ Bterm ∧
      ((gTermPosWord w M_scale m₁ n r p.1.1 p.2 z₁ x).toNat : ℝ) -
        ((gTermNegWord w M_scale m₁ n r p.1.1 p.2 z₁ x).toNat : ℝ) =
        (evalScaledWeight M_scale m₁ n r p.1.1 p.2 : ℝ) *
          (∑ j : Fin m₁, (if weight (unpackSampleX z₁ j) = r then (1 : ℝ) else 0) *
            signVal (unpackSampleY z₁ j) * chiBasis p.2 (unpackSampleX z₁ j)) *
          chiBasis p.2 x := by
    intro p _
    have hd'_le : p.1.1 ≤ d := Nat.lt_succ_iff.mp p.1.2
    have hnpow : n ^ p.1.1 ≤ n ^ d := Nat.pow_le_pow_right hn1 hd'_le
    have hnd_le_n2d : n ^ d ≤ n ^ (2 * d) := by
      rw [show 2 * d = d + d by omega, pow_add]
      simpa using Nat.mul_le_mul_left (n ^ d) (Nat.one_le_pow d n hn1)
    have hpos_rest : 1 ≤ 2 * M_scale * P_inv * 32 ^ d :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) hM_pos) hP_pos) hpos_32
    have hpos_m1 : 1 ≤ m₁ := hm1_pos
    have hm1_nd_lt : m₁ * n ^ p.1.1 < 2 ^ w := hle_Bterm_lt _ (by
      calc m₁ * n ^ p.1.1 ≤ m₁ * n ^ (2 * d) := Nat.mul_le_mul_left m₁ (hnpow.trans hnd_le_n2d)
        _ = (m₁ * n ^ (2 * d)) * 1 := (mul_one _).symm
        _ ≤ (m₁ * n ^ (2 * d)) * (2 * M_scale * P_inv * 32 ^ d) :=
            Nat.mul_le_mul_left _ hpos_rest
        _ = Bterm := by dsimp only [Bterm]; ring)
    have hnd_lt : n ^ p.1.1 < 2 ^ w := lt_of_le_of_lt (by
      calc n ^ p.1.1 = 1 * n ^ p.1.1 := (one_mul _).symm
        _ ≤ m₁ * n ^ p.1.1 := Nat.mul_le_mul_right _ hpos_m1) hm1_nd_lt
    have hest := toNat_estPosNeg_spec r p.2 hw_pos hm1_nd_lt z₁
    have hchi := toNat_chiBasisPosNeg_spec p.2 hw_pos hnd_lt x
    have hW_le : evalScaledWeight M_scale m₁ n r p.1.1 p.2 ≤ M_scale * P_inv * 32 ^ d := by
      rw [evalScaledWeight_eq_floor]
      have hnorm_ge : ((1 : ℝ) / 32) ^ d ≤
          sliceNormSq (fun u : Slice n r => chiBasis p.2 u.1) := by
        have h1 := filmus_normSq_ge hn1 hr1 hr2 (by omega : 8 * p.1.1 ≤ n) p.2
        have h2 : ((1 : ℝ) / 32) ^ d ≤ ((1 : ℝ) / 32) ^ p.1.1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hd'_le
        exact h2.trans h1
      have hden_ge : p_min * ((1 : ℝ) / 32) ^ d ≤
          (m₁ : ℝ) * ((n.choose r : ℝ) / (2 : ℝ) ^ n) *
            sliceNormSq (fun u : Slice n r => chiBasis p.2 u.1) := by
        have hm1_r : (1 : ℝ) ≤ (m₁ : ℝ) := by exact_mod_cast hm1_pos
        calc p_min * ((1 : ℝ) / 32) ^ d
            = 1 * p_min * ((1 : ℝ) / 32) ^ d := by ring
          _ ≤ (m₁ : ℝ) * ((n.choose r : ℝ) / (2 : ℝ) ^ n) *
              sliceNormSq (fun u : Slice n r => chiBasis p.2 u.1) :=
              mul_le_mul (mul_le_mul hm1_r hpr_ge (le_of_lt hp_pos) (by positivity))
                hnorm_ge (by positivity) (by positivity)
      refine Nat.floor_le_of_le ?_
      have h1 : (M_scale : ℝ) / ((m₁ : ℝ) * ((n.choose r : ℝ) / (2 : ℝ) ^ n) *
            sliceNormSq (fun u : Slice n r => chiBasis p.2 u.1)) ≤
          (M_scale : ℝ) / (p_min * ((1 : ℝ) / 32) ^ d) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
      refine h1.trans ?_
      have hrew : (M_scale : ℝ) / (p_min * ((1 : ℝ) / 32) ^ d) =
          (M_scale : ℝ) * (1 / p_min) * (32 : ℝ) ^ d := by
        rw [one_div_pow]; field_simp [ne_of_gt hp_pos]
      rw [hrew]
      calc (M_scale : ℝ) * (1 / p_min) * (32 : ℝ) ^ d
          ≤ (M_scale : ℝ) * (P_inv : ℝ) * (32 : ℝ) ^ d := by
            have := mul_le_mul_of_nonneg_left hP_inv_ge (Nat.cast_nonneg (α := ℝ) M_scale)
            exact mul_le_mul_of_nonneg_right this (by positivity)
        _ = ((M_scale * P_inv * 32 ^ d : ℕ) : ℝ) := by push_cast; rfl
    have hep : (estPosWord w m₁ r p.2 z₁).toNat ≤ m₁ * n ^ d :=
      hest.1.trans (Nat.mul_le_mul_left m₁ hnpow)
    have hen : (estNegWord w m₁ r p.2 z₁).toNat ≤ m₁ * n ^ d :=
      hest.2.1.trans (Nat.mul_le_mul_left m₁ hnpow)
    have hcp : (chiBasisPosWord w p.2 x).toNat ≤ n ^ d := hchi.1.trans hnpow
    have hcn : (chiBasisNegWord w p.2 x).toNat ≤ n ^ d := hchi.2.1.trans hnpow
    have hmul_le : ∀ a b, a ≤ m₁ * n ^ d → b ≤ n ^ d → a * b ≤ m₁ * n ^ (2 * d) :=
      fun a b ha hb => by
      calc a * b ≤ (m₁ * n ^ d) * n ^ d := Nat.mul_le_mul ha hb
        _ = m₁ * n ^ (2 * d) := by rw [show 2 * d = d + d by omega, pow_add]; ring
    have hp1 := hmul_le _ _ hep hcp
    have hp2 := hmul_le _ _ hen hcn
    have hn1' := hmul_le _ _ hep hcn
    have hn2' := hmul_le _ _ hen hcp
    have hsum_le_B : ∀ a b, a ≤ m₁ * n ^ (2 * d) → b ≤ m₁ * n ^ (2 * d) →
        (a + b) * evalScaledWeight M_scale m₁ n r p.1.1 p.2 ≤ Bterm := fun a b ha hb => by
      calc (a + b) * evalScaledWeight M_scale m₁ n r p.1.1 p.2
          ≤ (2 * (m₁ * n ^ (2 * d))) * (M_scale * P_inv * 32 ^ d) :=
            Nat.mul_le_mul (by omega) hW_le
        _ = Bterm := by dsimp only [Bterm]; ring
    have hpos_m : 1 ≤ 2 * m₁ * n ^ (2 * d) :=
      Nat.mul_pos (Nat.mul_pos (by norm_num) hm1_pos) hpos_n2
    have hW_lt : evalScaledWeight M_scale m₁ n r p.1.1 p.2 < 2 ^ w := hle_Bterm_lt _ (by
      calc evalScaledWeight M_scale m₁ n r p.1.1 p.2
          = 1 * evalScaledWeight M_scale m₁ n r p.1.1 p.2 := (one_mul _).symm
        _ ≤ (2 * m₁ * n ^ (2 * d)) * (M_scale * P_inv * 32 ^ d) := Nat.mul_le_mul hpos_m hW_le
        _ = Bterm := by dsimp only [Bterm]; ring)
    have hpos_MP32 : 1 ≤ M_scale * P_inv * 32 ^ d :=
      Nat.mul_pos (Nat.mul_pos hM_pos hP_pos) hpos_32
    have hlt_ab : ∀ a b, a ≤ m₁ * n ^ (2 * d) → b ≤ m₁ * n ^ (2 * d) →
        a < 2 ^ w ∧ b < 2 ^ w ∧ a + b < 2 ^ w := fun a b ha hb => by
      have hab : a + b ≤ Bterm := by
        calc a + b ≤ 2 * (m₁ * n ^ (2 * d)) := by omega
          _ = (2 * (m₁ * n ^ (2 * d))) * 1 := (mul_one _).symm
          _ ≤ (2 * (m₁ * n ^ (2 * d))) * (M_scale * P_inv * 32 ^ d) :=
              Nat.mul_le_mul_left _ hpos_MP32
          _ = Bterm := by dsimp only [Bterm]; ring
      exact ⟨hle_Bterm_lt a (by omega), hle_Bterm_lt b (by omega), hle_Bterm_lt (a + b) hab⟩
    have hgp_val : (gTermPosWord w M_scale m₁ n r p.1.1 p.2 z₁ x).toNat =
        ((estPosWord w m₁ r p.2 z₁).toNat * (chiBasisPosWord w p.2 x).toNat +
          (estNegWord w m₁ r p.2 z₁).toNat * (chiBasisNegWord w p.2 x).toNat) *
          evalScaledWeight M_scale m₁ n r p.1.1 p.2 := by
      have hlt := hlt_ab _ _ hp1 hp2
      rw [gTermPosWord_eq, BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_mul,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt.1, Nat.mod_eq_of_lt hlt.2.1,
        Nat.mod_eq_of_lt hlt.2.2, Nat.mod_eq_of_lt hW_lt,
        Nat.mod_eq_of_lt (hle_Bterm_lt _ (hsum_le_B _ _ hp1 hp2))]
    have hgn_val : (gTermNegWord w M_scale m₁ n r p.1.1 p.2 z₁ x).toNat =
        ((estPosWord w m₁ r p.2 z₁).toNat * (chiBasisNegWord w p.2 x).toNat +
          (estNegWord w m₁ r p.2 z₁).toNat * (chiBasisPosWord w p.2 x).toNat) *
          evalScaledWeight M_scale m₁ n r p.1.1 p.2 := by
      have hlt := hlt_ab _ _ hn1' hn2'
      rw [gTermNegWord_eq, BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_mul,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt.1, Nat.mod_eq_of_lt hlt.2.1,
        Nat.mod_eq_of_lt hlt.2.2, Nat.mod_eq_of_lt hW_lt,
        Nat.mod_eq_of_lt (hle_Bterm_lt _ (hsum_le_B _ _ hn1' hn2'))]
    refine ⟨hgp_val.le.trans (hsum_le_B _ _ hp1 hp2), hgn_val.le.trans (hsum_le_B _ _ hn1' hn2'),
      ?_⟩
    rw [hgp_val, hgn_val]
    push_cast
    rw [← hest.2.2, ← hchi.2.2]
    ring
  have hpos_sum_le : (((topSetPairs n d).map fun p =>
      gTermPosWord w M_scale m₁ n r p.1.1 p.2 z₁ x).map BitVec.toNat).sum ≤
        (n + 1) ^ d * Bterm := by
    rw [List.map_map]
    exact (list_sum_map_le_mul (topSetPairs n d) _ Bterm fun p hp => (hper p hp).1).trans
      (Nat.mul_le_mul_right Bterm (length_topSetPairs_le n d))
  have hneg_sum_le : (((topSetPairs n d).map fun p =>
      gTermNegWord w M_scale m₁ n r p.1.1 p.2 z₁ x).map BitVec.toNat).sum ≤
        (n + 1) ^ d * Bterm := by
    rw [List.map_map]
    exact (list_sum_map_le_mul (topSetPairs n d) _ Bterm fun p hp => (hper p hp).2.1).trans
      (Nat.mul_le_mul_right Bterm (length_topSetPairs_le n d))
  have hpos_eq : (gPosWord w M_scale m₁ n d r z₁ x).toNat =
      (((topSetPairs n d).map fun p =>
        gTermPosWord w M_scale m₁ n r p.1.1 p.2 z₁ x).map BitVec.toNat).sum := by
    rw [gPosWord_eq]
    exact toNat_bitVecSum_of_lt _ (lt_of_le_of_lt hpos_sum_le hBterm_lt)
  have hneg_eq : (gNegWord w M_scale m₁ n d r z₁ x).toNat =
      (((topSetPairs n d).map fun p =>
        gTermNegWord w M_scale m₁ n r p.1.1 p.2 z₁ x).map BitVec.toNat).sum := by
    rw [gNegWord_eq]
    exact toNat_bitVecSum_of_lt _ (lt_of_le_of_lt hneg_sum_le hBterm_lt)
  have hgp_le : (gPosWord w M_scale m₁ n d r z₁ x).toNat ≤ (n + 1) ^ d * Bterm :=
    hpos_eq.le.trans hpos_sum_le
  have hgn_le : (gNegWord w M_scale m₁ n d r z₁ x).toNat ≤ (n + 1) ^ d * Bterm :=
    hneg_eq.le.trans hneg_sum_le
  have hcast : ∀ (l : List (Σ d' : Fin (d + 1), TopSet n d'.1))
      (g : (Σ d' : Fin (d + 1), TopSet n d'.1) → ℕ),
      ((l.map g).sum : ℝ) = (l.map fun p => (g p : ℝ)).sum := by
    intro l g
    induction l with
    | nil => simp
    | cons a l ih => simp [ih]
  refine ⟨hgp_le, hgn_le,
    lt_of_le_of_lt (by have := Nat.mul_le_mul_right 100 hgp_le; omega) h100_lt,
    lt_of_le_of_lt (by have := Nat.mul_le_mul_right 100 hgn_le; omega) h100_lt, ?_⟩
  rw [hpos_eq, hneg_eq, List.map_map, List.map_map, hcast, hcast]
  rw [topSetPairs_eq, finset_sum_toList_real, finset_sum_toList_real, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ =>
    (hper p (by rw [topSetPairs_eq]; exact Finset.mem_toList.mpr (Finset.mem_univ p))).2.2

/-- Deterministic slice-accuracy theorem: when the training sample `x₁` estimates every low-degree
inner product on slice `r` accurately and `sliceWeightGt (signVal ∘ f)|_r d < 1 / 2`, there exist a
grid threshold `j₀ : Fin 100` and off-slice constant `b₀ : Bool` such that `candEval (r, j₀, b₀)`
achieves uniform error at most `1 / 2 - p_min / 20`. -/
theorem gWord_approx_exists_cand {w M_scale m₁ n d r : ℕ} {p_min : ℝ}
    (hn1 : 1 ≤ n) (hr1 : n ≤ 4 * r) (hr2 : 4 * r ≤ 3 * n) (h8d : 8 * d ≤ n)
    (hm1 : 0 < m₁) (hM_ge : 64 * (n + 1) ^ d * m₁ * n ^ (2 * d) + 1 ≤ M_scale)
    (hpr_ge : p_min ≤ (n.choose r : ℝ) / (2 : ℝ) ^ n)
    (f : BooleanFunction n) (x₁ : Fin m₁ → BitString n)
    (z₁ : BitString (m₁ * (n + 1)))
    (hz₁_x : ∀ j : Fin m₁, unpackSampleX z₁ j = x₁ j)
    (hz₁_y : ∀ j : Fin m₁, unpackSampleY z₁ j = f (x₁ j))
    (hwt_gt : sliceWeightGt (sliceRestrict (fun u => signVal (f u)) r) d < 1 / 2)
    (hov : ∀ x : BitString n,
      (gPosWord w M_scale m₁ n d r z₁ x).toNat * 100 + 100 * M_scale < 2 ^ w ∧
      (gNegWord w M_scale m₁ n d r z₁ x).toNat * 100 + 200 * M_scale < 2 ^ w ∧
      (((gPosWord w M_scale m₁ n d r z₁ x).toNat : ℝ) -
        ((gNegWord w M_scale m₁ n d r z₁ x).toNat : ℝ)) =
        ∑ p : Σ d' : Fin (d + 1), TopSet n d'.1,
          (evalScaledWeight M_scale m₁ n r p.1.1 p.2 : ℝ) *
            (∑ j : Fin m₁, (if weight (unpackSampleX z₁ j) = r then (1 : ℝ) else 0) *
              signVal (unpackSampleY z₁ j) * chiBasis p.2 (unpackSampleX z₁ j)) *
            chiBasis p.2 x)
    (hgood : ∀ (d' : Fin (d + 1)) (B : TopSet n d'.1),
      |(∑ j : Fin m₁, (if weight (x₁ j) = r then (1 : ℝ) else 0) *
          signVal (f (x₁ j)) * chiBasis B (x₁ j)) / (m₁ : ℝ) -
        ((n.choose r : ℝ) / (2 : ℝ) ^ n) *
          sliceInner (sliceRestrict (fun u => signVal (f u)) r)
            (fun u : Slice n r => chiBasis B u.1)| ≤
      ((n.choose r : ℝ) / (2 : ℝ) ^ n) * ((1 : ℝ) / 32) ^ d /
        (128 * ((n + 1 : ℝ) ^ d) * ((n : ℝ) ^ d + 1))) :
    ∃ (j₀ : Fin 100) (b₀ : Bool),
      uniformError f (fun x => candEval w M_scale m₁ n d (r, j₀, b₀) z₁ x) ≤
        1 / 2 - p_min / 20 := by
  have hr : r ≤ n := by omega
  have hpr_pos : (0 : ℝ) < (n.choose r : ℝ) / (2 : ℝ) ^ n :=
    div_pos (Nat.cast_pos.mpr (Nat.choose_pos hr)) (by positivity)
  have hm1_pos : (0 : ℝ) < (m₁ : ℝ) := Nat.cast_pos.mpr hm1
  have hM_pos : (0 : ℝ) < (M_scale : ℝ) := by
    have : 0 < M_scale := by omega
    exact Nat.cast_pos.mpr this
  let pr : ℝ := (n.choose r : ℝ) / (2 : ℝ) ^ n
  have hpr_ne : pr ≠ 0 := ne_of_gt hpr_pos
  let fr : Slice n r → ℝ := sliceRestrict (fun u => signVal (f u)) r
  let g_r : Slice n r → ℝ := fun x =>
    (((gPosWord w M_scale m₁ n d r z₁ x.1).toNat : ℝ) -
      ((gNegWord w M_scale m₁ n d r z₁ x.1).toNat : ℝ)) / (M_scale : ℝ)
  let c_int : ∀ d', TopSet n d' → ℝ := fun d' B =>
    (evalScaledWeight M_scale m₁ n r d' B : ℝ) *
      (∑ j : Fin m₁, (if weight (x₁ j) = r then (1 : ℝ) else 0) *
        signVal (f (x₁ j)) * chiBasis B (x₁ j)) / (M_scale : ℝ)
  let c_signed : ∀ d', TopSet n d' → ℝ := fun d' B =>
    if 2 * r ≤ n then c_int d' B else (-1 : ℝ) ^ d' * c_int d' B
  have hg_eq : g_r = fun x : Slice n r =>
      ∑ d' ∈ Finset.range (d + 1), ∑ B : TopSet n d',
        c_signed d' B * (if 2 * r ≤ n then chiBasis B x.1 else chiBasisDual B x.1) := by
    funext x
    dsimp only [g_r]
    rw [(hov x.1).2.2]
    simp_rw [hz₁_x, hz₁_y]
    rw [Fintype.sum_sigma]
    dsimp only
    rw [Fin.sum_univ_eq_sum_range (f := fun d' => ∑ B : TopSet n d',
      (evalScaledWeight M_scale m₁ n r d' B : ℝ) *
        (∑ j : Fin m₁, (if weight (x₁ j) = r then (1 : ℝ) else 0) *
          signVal (f (x₁ j)) * chiBasis B (x₁ j)) * chiBasis B x.1), Finset.sum_div]
    refine Finset.sum_congr rfl fun d' _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun B _ => ?_
    dsimp only [c_signed, c_int]
    by_cases hhalf : 2 * r ≤ n
    · simp only [hhalf, ↓reduceIte]
      ring
    · simp only [hhalf, ↓reduceIte, chiBasisDual_eq_neg_one_pow_mul]
      have hsq : (-1 : ℝ) ^ d' * (-1 : ℝ) ^ d' = 1 := by
        rw [← mul_pow]; norm_num
      calc _ = ((evalScaledWeight M_scale m₁ n r d' B : ℝ) *
            (∑ j : Fin m₁, (if weight (x₁ j) = r then (1 : ℝ) else 0) *
              signVal (f (x₁ j)) * chiBasis B (x₁ j)) / (M_scale : ℝ)) *
            chiBasis B x.1 := by ring
        _ = ((-1 : ℝ) ^ d' * (-1 : ℝ) ^ d') *
            ((evalScaledWeight M_scale m₁ n r d' B : ℝ) *
              (∑ j : Fin m₁, (if weight (x₁ j) = r then (1 : ℝ) else 0) *
                signVal (f (x₁ j)) * chiBasis B (x₁ j)) / (M_scale : ℝ)) *
            chiBasis B x.1 := by rw [hsq, one_mul]
        _ = _ := by ring
  have hnorm_sub : sliceNormSq (fun x : Slice n r => signVal (f x.1) - g_r x) ≤ 9 / 16 := by
    have hparse := sliceNormSq_sub_approx hr (by omega : d ≤ min r (n - r)) fr c_signed
    have hfr_eq : (fun x : Slice n r => signVal (f x.1) - g_r x) =
        (fun x : Slice n r => fr x -
          ∑ d' ∈ Finset.range (d + 1), ∑ B : TopSet n d',
            c_signed d' B * (if 2 * r ≤ n then chiBasis B x.1 else chiBasisDual B x.1)) := by
      funext x
      rw [congrFun hg_eq x]
      simp [fr, sliceRestrict_apply]
    rw [hfr_eq, hparse]
    have hlow : ∑ d' ∈ Finset.range (d + 1), ∑ B : TopSet n d',
        (youngFourierCoeff fr B - c_signed d' B) ^ 2 *
          sliceNormSq (fun x : Slice n r => chiBasis B x.1) ≤ 1 / 16 := by
      have hterm : ∀ d' ∈ Finset.range (d + 1), ∀ B : TopSet n d',
          (youngFourierCoeff fr B - c_signed d' B) ^ 2 *
            sliceNormSq (fun x : Slice n r => chiBasis B x.1) ≤
          1 / (16 * ((n + 1 : ℝ) ^ d)) := by
        intro d' hd' B
        have hd'_le : d' ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd')
        have hnorm_pos : 0 < sliceNormSq (fun u : Slice n r => chiBasis B u.1) :=
          sliceNormSq_chiBasis_pos hr (by omega) (by omega) B
        have hnorm_ge : ((1 : ℝ) / 32) ^ d ≤
            sliceNormSq (fun u : Slice n r => chiBasis B u.1) :=
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) hd'_le).trans
            (filmus_normSq_ge hn1 hr1 hr2 (by omega : 8 * d' ≤ n) B)
        have hnorm_le : sliceNormSq (fun u : Slice n r => chiBasis B u.1) ≤ (n : ℝ) ^ (2 * d) := by
          rw [sliceNormSq_eq_inner, sliceInner_eq_sum_div]
          have hch_pos : (0 : ℝ) < (n.choose r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hr)
          rw [div_le_iff₀ hch_pos]
          calc ∑ u : Slice n r, chiBasis B u.1 * chiBasis B u.1
              ≤ ∑ _u : Slice n r, (n : ℝ) ^ (2 * d) := by
                refine Finset.sum_le_sum fun u _ => ?_
                have hchi := (abs_chiBasis_le_pow B u.1).trans
                  (pow_le_pow_right₀ (by exact_mod_cast hn1) hd'_le)
                calc chiBasis B u.1 * chiBasis B u.1 = |chiBasis B u.1| ^ 2 := by
                      rw [sq_abs, sq]
                  _ ≤ ((n : ℝ) ^ d) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hchi 2
                  _ = (n : ℝ) ^ (2 * d) := by rw [← pow_mul, mul_comm d 2]
            _ = (n : ℝ) ^ (2 * d) * (n.choose r : ℝ) := by
                rw [Finset.sum_const, Finset.card_univ, card_slice, nsmul_eq_mul, mul_comm]
        have hsq_eq : (youngFourierCoeff fr B - c_signed d' B) ^ 2 =
            (sliceInner fr (fun u : Slice n r => chiBasis B u.1) /
              sliceNormSq (fun u : Slice n r => chiBasis B u.1) - c_int d' B) ^ 2 := by
          dsimp only [c_signed]
          by_cases hhalf : 2 * r ≤ n
          · simp only [hhalf, ↓reduceIte, youngFourierCoeff_of_le_half hhalf]
          · have hgt : n < 2 * r := not_le.mp hhalf
            simp only [hhalf, ↓reduceIte, youngFourierCoeff_of_gt_half hgt,
              sliceNormSq_chiBasisDual]
            have hdual : sliceInner fr (fun u : Slice n r => chiBasisDual B u.1) =
                (-1 : ℝ) ^ d' * sliceInner fr (fun u : Slice n r => chiBasis B u.1) := by
              simp_rw [chiBasisDual_eq_neg_one_pow_mul]
              rw [sliceInner_comm, sliceInner_smul_left, sliceInner_comm]
            rw [hdual, mul_div_assoc, ← mul_sub, mul_pow, ← pow_mul, mul_comm d' 2, pow_mul]
            norm_num
        rw [hsq_eq]
        let num : ℝ := ∑ j : Fin m₁, (if weight (x₁ j) = r then (1 : ℝ) else 0) *
          signVal (f (x₁ j)) * chiBasis B (x₁ j)
        let ideal : ℝ := (M_scale : ℝ) /
          ((m₁ : ℝ) * pr * sliceNormSq (fun u : Slice n r => chiBasis B u.1))
        have hnum_le : |num| ≤ (m₁ : ℝ) * (n : ℝ) ^ d := by
          calc |num| ≤ ∑ j : Fin m₁, |(if weight (x₁ j) = r then (1 : ℝ) else 0) *
                  signVal (f (x₁ j)) * chiBasis B (x₁ j)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _j : Fin m₁, (n : ℝ) ^ d := by
                refine Finset.sum_le_sum fun j _ => ?_
                rw [abs_mul, abs_mul, abs_signVal, mul_one]
                have hind : |(if weight (x₁ j) = r then (1 : ℝ) else 0)| ≤ 1 := by
                  split_ifs <;> norm_num
                have hchi := (abs_chiBasis_le_pow B (x₁ j)).trans
                  (pow_le_pow_right₀ (by exact_mod_cast hn1) hd'_le)
                calc _ ≤ 1 * (n : ℝ) ^ d := mul_le_mul hind hchi (abs_nonneg _) (by norm_num)
                  _ = (n : ℝ) ^ d := one_mul _
            _ = (m₁ : ℝ) * (n : ℝ) ^ d := by simp
        have hfl_abs : |(evalScaledWeight M_scale m₁ n r d' B : ℝ) - ideal| ≤ 1 := by
          rw [evalScaledWeight_eq_floor, abs_le]
          have h1 : (⌊ideal⌋₊ : ℝ) ≤ ideal := Nat.floor_le (by positivity)
          have h2 : ideal < (⌊ideal⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one ideal
          constructor <;> linarith
        have hdiff_split :
            c_int d' B - sliceInner fr (fun u : Slice n r => chiBasis B u.1) /
              sliceNormSq (fun u : Slice n r => chiBasis B u.1) =
            (num / (m₁ : ℝ) - pr * sliceInner fr (fun u : Slice n r => chiBasis B u.1)) /
              (pr * sliceNormSq (fun u : Slice n r => chiBasis B u.1)) +
            ((evalScaledWeight M_scale m₁ n r d' B : ℝ) - ideal) * (num / (M_scale : ℝ)) := by
          dsimp only [c_int, num, ideal]
          field_simp [ne_of_gt hM_pos, ne_of_gt hm1_pos, hpr_ne, ne_of_gt hnorm_pos]
          ring
        have hpart1 :
            |(num / (m₁ : ℝ) - pr * sliceInner fr (fun u : Slice n r => chiBasis B u.1)) /
              (pr * sliceNormSq (fun u : Slice n r => chiBasis B u.1))| ≤
            1 / (128 * ((n + 1 : ℝ) ^ d) * (n : ℝ) ^ d) := by
          rw [abs_div, abs_of_pos (mul_pos hpr_pos hnorm_pos)]
          have hgd := hgood ⟨d', Nat.lt_succ_of_le hd'_le⟩ B
          have hden_ge : pr * ((1 : ℝ) / 32) ^ d ≤
              pr * sliceNormSq (fun u : Slice n r => chiBasis B u.1) :=
            mul_le_mul_of_nonneg_left hnorm_ge (le_of_lt hpr_pos)
          have h1 : |num / (m₁ : ℝ) - pr * sliceInner fr (fun u : Slice n r => chiBasis B u.1)| /
              (pr * sliceNormSq (fun u : Slice n r => chiBasis B u.1)) ≤
              (pr * ((1 : ℝ) / 32) ^ d / (128 * ((n + 1 : ℝ) ^ d) * ((n : ℝ) ^ d + 1))) /
                (pr * ((1 : ℝ) / 32) ^ d) :=
            div_le_div₀ (by positivity) hgd (by positivity) hden_ge
          refine h1.trans ?_
          have hcancel :
              (pr * ((1 : ℝ) / 32) ^ d / (128 * ((n + 1 : ℝ) ^ d) * ((n : ℝ) ^ d + 1))) /
                (pr * ((1 : ℝ) / 32) ^ d) =
              1 / (128 * ((n + 1 : ℝ) ^ d) * ((n : ℝ) ^ d + 1)) := by
            field_simp [hpr_ne]
          rw [hcancel]
          have hpos_nd : (0 : ℝ) < (n : ℝ) ^ d := by positivity
          exact one_div_le_one_div_of_le (by positivity)
            (by nlinarith [pow_pos (by positivity : (0 : ℝ) < (n + 1 : ℝ)) d])
        have hpart2 :
            |((evalScaledWeight M_scale m₁ n r d' B : ℝ) - ideal) * (num / (M_scale : ℝ))| ≤
            1 / (64 * ((n + 1 : ℝ) ^ d) * (n : ℝ) ^ d) := by
          rw [abs_mul, abs_div, abs_of_pos hM_pos]
          have hM_ge_r : (64 : ℝ) * (n + 1 : ℝ) ^ d * (m₁ : ℝ) * (n : ℝ) ^ (2 * d) ≤
              (M_scale : ℝ) := by
            have hnat : 64 * (n + 1) ^ d * m₁ * n ^ (2 * d) ≤ M_scale := by omega
            exact_mod_cast hnat
          calc _ ≤ 1 * (((m₁ : ℝ) * (n : ℝ) ^ d) / (M_scale : ℝ)) :=
                mul_le_mul hfl_abs (div_le_div_of_nonneg_right hnum_le (le_of_lt hM_pos))
                  (by positivity) (by norm_num)
            _ = ((m₁ : ℝ) * (n : ℝ) ^ d) / (M_scale : ℝ) := one_mul _
            _ ≤ ((m₁ : ℝ) * (n : ℝ) ^ d) /
                  (64 * (n + 1 : ℝ) ^ d * (m₁ : ℝ) * (n : ℝ) ^ (2 * d)) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hM_ge_r
            _ = 1 / (64 * ((n + 1 : ℝ) ^ d) * (n : ℝ) ^ d) := by
                rw [show (n : ℝ) ^ (2 * d) = (n : ℝ) ^ d * (n : ℝ) ^ d by
                  rw [show 2 * d = d + d by omega, pow_add]]
                field_simp
        have habs_diff : |sliceInner fr (fun u : Slice n r => chiBasis B u.1) /
              sliceNormSq (fun u : Slice n r => chiBasis B u.1) - c_int d' B| ≤
            1 / (32 * ((n + 1 : ℝ) ^ d) * (n : ℝ) ^ d) := by
          rw [abs_sub_comm, hdiff_split]
          have htri := (abs_add_le _ _).trans (add_le_add hpart1 hpart2)
          have hsum_frac : 1 / (128 * ((n + 1 : ℝ) ^ d) * (n : ℝ) ^ d) +
              1 / (64 * ((n + 1 : ℝ) ^ d) * (n : ℝ) ^ d) ≤
              1 / (32 * ((n + 1 : ℝ) ^ d) * (n : ℝ) ^ d) := by
            have hpos : (0 : ℝ) < ((n + 1 : ℝ) ^ d) * (n : ℝ) ^ d := by positivity
            have h1 : 1 / (128 * ((n + 1 : ℝ) ^ d) * (n : ℝ) ^ d) =
                (1 / 128) * (1 / (((n + 1 : ℝ) ^ d) * (n : ℝ) ^ d)) := by ring
            have h2 : 1 / (64 * ((n + 1 : ℝ) ^ d) * (n : ℝ) ^ d) =
                (1 / 64) * (1 / (((n + 1 : ℝ) ^ d) * (n : ℝ) ^ d)) := by ring
            have h3 : 1 / (32 * ((n + 1 : ℝ) ^ d) * (n : ℝ) ^ d) =
                (1 / 32) * (1 / (((n + 1 : ℝ) ^ d) * (n : ℝ) ^ d)) := by ring
            rw [h1, h2, h3]
            have hinv : 0 < 1 / (((n + 1 : ℝ) ^ d) * (n : ℝ) ^ d) := by positivity
            linarith
          exact htri.trans hsum_frac
        have hsq_le : (sliceInner fr (fun u : Slice n r => chiBasis B u.1) /
              sliceNormSq (fun u : Slice n r => chiBasis B u.1) - c_int d' B) ^ 2 ≤
            1 / (1024 * ((n + 1 : ℝ) ^ d) ^ 2 * (n : ℝ) ^ (2 * d)) := by
          calc _ = |sliceInner fr (fun u : Slice n r => chiBasis B u.1) /
                  sliceNormSq (fun u : Slice n r => chiBasis B u.1) - c_int d' B| ^ 2 :=
                (sq_abs _).symm
            _ ≤ (1 / (32 * ((n + 1 : ℝ) ^ d) * (n : ℝ) ^ d)) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) habs_diff 2
            _ = 1 / (1024 * ((n + 1 : ℝ) ^ d) ^ 2 * (n : ℝ) ^ (2 * d)) := by
                rw [div_pow, one_pow, mul_pow, mul_pow, ← pow_mul, mul_comm d 2]
                ring_nf
        calc _ ≤ (1 / (1024 * ((n + 1 : ℝ) ^ d) ^ 2 * (n : ℝ) ^ (2 * d))) * (n : ℝ) ^ (2 * d) :=
              mul_le_mul hsq_le hnorm_le (le_of_lt hnorm_pos) (by positivity)
          _ = 1 / (1024 * ((n + 1 : ℝ) ^ d) ^ 2) := by
              have hne : (n : ℝ) ^ (2 * d) ≠ 0 := by positivity
              field_simp [hne]
          _ ≤ 1 / (16 * ((n + 1 : ℝ) ^ d)) := by
              have hge1 : (1 : ℝ) ≤ (n + 1 : ℝ) ^ d := one_le_pow₀ (by linarith)
              exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
      calc _ ≤ ∑ d' ∈ Finset.range (d + 1), ∑ _B : TopSet n d',
              (1 / (16 * ((n + 1 : ℝ) ^ d))) :=
            Finset.sum_le_sum fun d' hd' => Finset.sum_le_sum fun B _ => hterm d' hd' B
        _ = ((∑ d' ∈ Finset.range (d + 1), Fintype.card (TopSet n d') : ℕ) : ℝ) *
              (1 / (16 * ((n + 1 : ℝ) ^ d))) := by
            simp [Finset.sum_const, nsmul_eq_mul, Finset.sum_mul]
        _ ≤ ((n + 1 : ℝ) ^ d) * (1 / (16 * ((n + 1 : ℝ) ^ d))) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast sum_card_topSet_le_pow n d
        _ = 1 / 16 := by
            have hne : (n + 1 : ℝ) ^ d ≠ 0 := by positivity
            field_simp [hne]
    linarith
  have hL1 : sliceL1Norm (fun x : Slice n r => signVal (f x.1) - g_r x) ≤ 3 / 4 := by
    refine (sliceL1Norm_le_sqrt_sliceNormSq hr _).trans ?_
    calc Real.sqrt (sliceNormSq (fun x : Slice n r => signVal (f x.1) - g_r x))
        ≤ Real.sqrt (9 / 16) := Real.sqrt_le_sqrt hnorm_sub
      _ = 3 / 4 := by
          rw [show (9 / 16 : ℝ) = (3 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  obtain ⟨j₀, hj₀⟩ := grid_threshold_rounding_le hr (by norm_num : 0 < 100)
    (fun x : Slice n r => f x.1) g_r
  obtain ⟨b₀, hb₀⟩ := exists_offSlice_const_le_half (r := r) f
  refine ⟨j₀, b₀, ?_⟩
  rw [uniformError_slice_decompose hr]
  have hon_slice : (fun x : Slice n r => candEval w M_scale m₁ n d (r, j₀, b₀) z₁ x.1) =
      fun x : Slice n r => decide (g_r x < -1 + (2 * (j₀.1 : ℝ) + 1) / (100 : ℝ)) := by
    funext x
    rw [candEval_eq]
    simp only [x.2, ↓reduceIte]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    have hx_ov := hov x.1
    have h100_lt : 100 < 2 ^ w := by
      have : 100 * M_scale < 2 ^ w := by omega
      have : 1 ≤ M_scale := by omega
      nlinarith
    have h100M_lt : 100 * M_scale < 2 ^ w := by omega
    have hjM_lt : (2 * j₀.1 + 1) * M_scale < 2 ^ w := by
      have hj : 2 * j₀.1 + 1 ≤ 200 := by omega
      have hmul := Nat.mul_le_mul_right M_scale hj
      omega
    have hmulP_lt : (gPosWord w M_scale m₁ n d r z₁ x.1).toNat * 100 < 2 ^ w := by omega
    have hmulN_lt : (gNegWord w M_scale m₁ n d r z₁ x.1).toNat * 100 < 2 ^ w := by omega
    have haddN_lt : (gNegWord w M_scale m₁ n d r z₁ x.1).toNat * 100 +
        (2 * j₀.1 + 1) * M_scale < 2 ^ w := by
      have hj : 2 * j₀.1 + 1 ≤ 200 := by omega
      have hmul := Nat.mul_le_mul_right M_scale hj
      omega
    have hult_iff :
        ((gPosWord w M_scale m₁ n d r z₁ x.1 * BitVec.ofNat w 100 +
            BitVec.ofNat w (100 * M_scale)).ult
          (gNegWord w M_scale m₁ n d r z₁ x.1 * BitVec.ofNat w 100 +
            BitVec.ofNat w ((2 * j₀.1 + 1) * M_scale)) = true) ↔
        (gPosWord w M_scale m₁ n d r z₁ x.1).toNat * 100 + 100 * M_scale <
          (gNegWord w M_scale m₁ n d r z₁ x.1).toNat * 100 + (2 * j₀.1 + 1) * M_scale := by
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_mul,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt h100_lt, Nat.mod_eq_of_lt h100M_lt,
        Nat.mod_eq_of_lt hjM_lt, Nat.mod_eq_of_lt hmulP_lt, Nat.mod_eq_of_lt hmulN_lt,
        Nat.mod_eq_of_lt hx_ov.1, Nat.mod_eq_of_lt haddN_lt]
    rw [hult_iff]
    constructor
    · intro hlt
      have hlt_r : ((gPosWord w M_scale m₁ n d r z₁ x.1).toNat : ℝ) * 100 + 100 * (M_scale : ℝ) <
          ((gNegWord w M_scale m₁ n d r z₁ x.1).toNat : ℝ) * 100 +
            (2 * (j₀.1 : ℝ) + 1) * (M_scale : ℝ) := by exact_mod_cast hlt
      dsimp only [g_r]
      rw [div_lt_iff₀ hM_pos]
      linarith [show (-1 + (2 * (j₀.1 : ℝ) + 1) / (100 : ℝ)) * (M_scale : ℝ) =
        ((2 * (j₀.1 : ℝ) + 1) * (M_scale : ℝ) - 100 * (M_scale : ℝ)) / 100 by ring]
    · intro hlt
      dsimp only [g_r] at hlt
      have hlt_r := (div_lt_iff₀ hM_pos).mp hlt
      have hreal : ((gPosWord w M_scale m₁ n d r z₁ x.1).toNat : ℝ) * 100 + 100 * (M_scale : ℝ) <
          ((gNegWord w M_scale m₁ n d r z₁ x.1).toNat : ℝ) * 100 +
            (2 * (j₀.1 : ℝ) + 1) * (M_scale : ℝ) := by
        linarith [show (-1 + (2 * (j₀.1 : ℝ) + 1) / (100 : ℝ)) * (M_scale : ℝ) =
          ((2 * (j₀.1 : ℝ) + 1) * (M_scale : ℝ) - 100 * (M_scale : ℝ)) / 100 by ring]
      exact_mod_cast hreal
  have hoff_eq : (Finset.univ.filter fun x : BitString n =>
        weight x ≠ r ∧ candEval w M_scale m₁ n d (r, j₀, b₀) z₁ x ≠ f x) =
      (Finset.univ.filter fun x : BitString n => weight x ≠ r ∧ b₀ ≠ f x) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine and_congr_right fun hne => ?_
    rw [candEval_eq]
    simp only [hne, ↓reduceIte]
  rw [hon_slice, hoff_eq]
  have hslice_le : sliceError (fun x : Slice n r => f x.1)
      (fun x : Slice n r => decide (g_r x < -1 + (2 * (j₀.1 : ℝ) + 1) / (100 : ℝ))) ≤ 9 / 20 := by
    have : sliceL1Norm (fun x : Slice n r => signVal (f x.1) - g_r x) / 2 +
        1 / (2 * (100 : ℝ)) ≤ 9 / 20 := by linarith
    exact hj₀.trans this
  have hterm1 : ((n.choose r : ℝ) / (2 : ℝ) ^ n) *
      sliceError (fun x : Slice n r => f x.1)
        (fun x : Slice n r => decide (g_r x < -1 + (2 * (j₀.1 : ℝ) + 1) / (100 : ℝ))) ≤
      ((n.choose r : ℝ) / (2 : ℝ) ^ n) * (9 / 20) :=
    mul_le_mul_of_nonneg_left hslice_le (le_of_lt hpr_pos)
  linarith

/-- Validation Hoeffding union bound: for any fixed family of hypotheses indexed by `sliceCandList`,
empirical error on `m₂` independent uniform samples is within `p_min / 80` of `uniformError` for
every candidate with failure probability at most `1 / 20`. -/
theorem validation_good_event_prob {n L U m₂ : ℕ} {p_min : ℝ}
    (hUn : U ≤ n) (hm2_pos : 0 < m₂) (hp_pos : 0 < p_min)
    (hm2_ge : Real.log (40 * (200 * (n + 1 : ℝ))) / (2 * (p_min / 80) ^ 2) ≤ (m₂ : ℝ))
    (f : BooleanFunction n) (H : (ℕ × Fin 100 × Bool) → BooleanFunction n) :
    ((PMF.uniformOfFintype (Fin m₂ → BitString n)).toOuterMeasure
      {x₂ | ∃ c ∈ sliceCandList L U,
        p_min / 80 ≤
          |(∑ k : Fin m₂, if H c (x₂ k) ≠ f (x₂ k) then (1 : ℝ) else 0) / (m₂ : ℝ) -
            uniformError f (H c)|}).toReal ≤ 1 / 20 := by
  classical
  let γ₂ : ℝ := p_min / 80
  have hγ₂_pos : 0 < γ₂ := by positivity
  let δ₂ : ℝ := 1 / (20 * (200 * (n + 1 : ℝ)))
  have hδ₂_pos : 0 < δ₂ := by positivity
  let μ := (PMF.uniformOfFintype (Fin m₂ → BitString n)).toOuterMeasure
  have hpi : PMF.pi (fun _ : Fin m₂ => PMF.uniformOfFintype (BitString n)) =
      PMF.uniformOfFintype (Fin m₂ → BitString n) := PMF.pi_uniformOfFintype
  have hsingle : ∀ c ∈ sliceCandList L U,
      (μ {x₂ | γ₂ ≤
        |(∑ k : Fin m₂, if H c (x₂ k) ≠ f (x₂ k) then (1 : ℝ) else 0) / (m₂ : ℝ) -
          uniformError f (H c)|}).toReal ≤ δ₂ := by
    intro c _
    let X : BitString n → ℝ := fun u => if H c u ≠ f u then (1 : ℝ) else 0
    have hX : ∀ u : BitString n, X u ∈ Set.Icc (0 : ℝ) 1 := fun u => by
      dsimp only [X]; split_ifs <;> simp
    have hmean : ∑ u : BitString n,
        ((PMF.uniformOfFintype (BitString n)) u).toReal * X u = uniformError f (H c) := by
      have hcard : Fintype.card (BitString n) = 2 ^ n := by rw [Fintype.card_pi]; simp
      have hunif : ∀ u : BitString n,
          ((PMF.uniformOfFintype (BitString n)) u).toReal = (1 : ℝ) / (2 : ℝ) ^ n := fun u => by
        simp [PMF.uniformOfFintype_apply, hcard]
      simp_rw [hunif, ← Finset.mul_sum]
      unfold uniformError
      rw [show Fintype.card (Fin n) = n from Fintype.card_fin n]
      have hsum : ∑ u : BitString n, X u = (hammingDist (H c) f : ℝ) := by
        dsimp only [X]
        rw [Finset.sum_boole]
        rfl
      rw [hsum]
      ring
    have hhoeff := hoeffding_iid_samples (PMF.uniformOfFintype (BitString n)) X
      (l := 0) (u := 1) (by norm_num) hX hγ₂_pos hδ₂_pos hm2_pos (by
        have hrew1 : (1 : ℝ) - 0 = 1 := by norm_num
        have hrew2 : 2 / δ₂ = 40 * (200 * (n + 1 : ℝ)) := by
          dsimp only [δ₂]
          field_simp
          ring
        rw [hrew1, one_pow, one_mul, hrew2]
        exact hm2_ge)
    rw [hpi, hmean] at hhoeff
    exact hhoeff
  let S : Finset (ℕ × Fin 100 × Bool) := (sliceCandList L U).toFinset
  have hsub : {x₂ : Fin m₂ → BitString n | ∃ c ∈ sliceCandList L U,
        γ₂ ≤ |(∑ k : Fin m₂, if H c (x₂ k) ≠ f (x₂ k) then (1 : ℝ) else 0) / (m₂ : ℝ) -
          uniformError f (H c)|} ⊆
      ⋃ c ∈ S, {x₂ : Fin m₂ → BitString n |
        γ₂ ≤ |(∑ k : Fin m₂, if H c (x₂ k) ≠ f (x₂ k) then (1 : ℝ) else 0) / (m₂ : ℝ) -
          uniformError f (H c)|} := by
    intro x₂ hx₂
    obtain ⟨c, hc, hge⟩ := hx₂
    exact Set.mem_iUnion₂.mpr ⟨c, List.mem_toFinset.mpr hc, hge⟩
  have hfin : ∀ s : Set (Fin m₂ → BitString n), μ s ≠ ⊤ := fun s => PMF.toOuterMeasure_ne_top _ s
  have hμ_le := (μ.mono hsub).trans (outerMeasure_biUnion_finset_le μ S _)
  have htoReal : (μ {x₂ | ∃ c ∈ sliceCandList L U,
        γ₂ ≤ |(∑ k : Fin m₂, if H c (x₂ k) ≠ f (x₂ k) then (1 : ℝ) else 0) / (m₂ : ℝ) -
          uniformError f (H c)|}).toReal ≤
      ∑ c ∈ S, (μ {x₂ | γ₂ ≤ |(∑ k : Fin m₂, if H c (x₂ k) ≠ f (x₂ k) then (1 : ℝ) else 0) /
        (m₂ : ℝ) - uniformError f (H c)|}).toReal := by
    have h1 := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ => hfin _) hμ_le
    rwa [ENNReal.toReal_sum fun _ _ => hfin _] at h1
  refine htoReal.trans ?_
  calc _ ≤ ∑ _c ∈ S, δ₂ :=
        Finset.sum_le_sum fun c hc => hsingle c (List.mem_toFinset.mp hc)
    _ = (S.card : ℝ) * δ₂ := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (200 * (n + 1 : ℝ)) * δ₂ := by
        refine mul_le_mul_of_nonneg_right ?_ (le_of_lt hδ₂_pos)
        have hcard_le : S.card ≤ 200 * (n + 1) :=
          (List.toFinset_card_le _).trans
            ((length_sliceCandList_le L U).trans (Nat.mul_le_mul_left 200 (by omega)))
        exact_mod_cast hcard_le
    _ = 1 / 20 := by
        dsimp only [δ₂]
        have hne : (200 * (n + 1 : ℝ)) ≠ 0 := by positivity
        field_simp [hne]

/-- Splitting a uniform sample of length `m₁ + m₂` into two independent blocks of lengths `m₁` and
`m₂` yields a direct union bound for a first-block failure event `Bad₁` and a conditional
second-block failure event `Bad₂ x₁`. -/
theorem split_sample_union_bound {m₁ m₂ n : ℕ}
    (Bad₁ : Set (Fin m₁ → BitString n))
    (Bad₂ : (Fin m₁ → BitString n) → Set (Fin m₂ → BitString n))
    {p₁ p₂ : ℝ}
    (hp₁ : ((PMF.uniformOfFintype (Fin m₁ → BitString n)).toOuterMeasure Bad₁).toReal ≤ p₁)
    (hp₂ : ∀ x₁,
      ((PMF.uniformOfFintype (Fin m₂ → BitString n)).toOuterMeasure (Bad₂ x₁)).toReal ≤ p₂) :
    ((PMF.uniformOfFintype (Fin (m₁ + m₂) → BitString n)).toOuterMeasure
      {X | (fun j : Fin m₁ => X ⟨j.1, by omega⟩) ∈ Bad₁ ∨
           (fun k : Fin m₂ => X ⟨m₁ + k.1, by omega⟩) ∈
             Bad₂ (fun j : Fin m₁ => X ⟨j.1, by omega⟩)}).toReal ≤ p₁ + p₂ := by
  classical
  let e : (Fin (m₁ + m₂) → BitString n) ≃ (Fin m₁ → BitString n) × (Fin m₂ → BitString n) :=
    { toFun := fun X => (fun j => X ⟨j.1, by omega⟩, fun k => X ⟨m₁ + k.1, by omega⟩)
      invFun := fun p idx =>
        if h : idx.1 < m₁ then p.1 ⟨idx.1, h⟩ else p.2 ⟨idx.1 - m₁, by omega⟩
      left_inv := fun X => by
        funext idx
        dsimp only
        by_cases h : idx.1 < m₁
        · rw [dite_eq_left_of_eq_true (eq_true h)]
        · rw [dite_eq_right_of_eq_false (eq_false h)]
          congr 1; apply Fin.ext; change m₁ + (idx.1 - m₁) = idx.1; omega
      right_inv := fun p => by
        ext j i
        · simp [j.2]
        · dsimp only
          have hge : ¬ m₁ + j.1 < m₁ := by omega
          rw [dite_eq_right_of_eq_false (eq_false hge)]
          exact congrFun (congrArg p.2 (Fin.ext (by change m₁ + j.1 - m₁ = j.1; omega))) i }
  let S := Finset.univ.filter fun X : Fin (m₁ + m₂) → BitString n =>
    (e X).1 ∈ Bad₁ ∨ (e X).2 ∈ Bad₂ (e X).1
  let A₁ := Finset.univ.filter fun x₁ : Fin m₁ → BitString n => x₁ ∈ Bad₁
  let A₂ : (Fin m₁ → BitString n) → Finset (Fin m₂ → BitString n) := fun x₁ =>
    Finset.univ.filter fun x₂ : Fin m₂ → BitString n => x₂ ∈ Bad₂ x₁
  have hcard_S : S.card ≤
      A₁.card * Fintype.card (Fin m₂ → BitString n) +
        ∑ x₁ : Fin m₁ → BitString n, (A₂ x₁).card := by
    let P := Finset.univ.filter fun p : (Fin m₁ → BitString n) × (Fin m₂ → BitString n) =>
      p.1 ∈ Bad₁ ∨ p.2 ∈ Bad₂ p.1
    have hS_P : S.card = P.card := by
      refine Finset.card_bij (fun X _ => e X)
        (fun X hX => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hX).2⟩)
        (fun _ _ _ _ h => e.injective h)
        (fun p hp => ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa [e.apply_symm_apply] using (Finset.mem_filter.mp hp).2⟩, e.apply_symm_apply p⟩)
    let P₁ := A₁ ×ˢ (Finset.univ : Finset (Fin m₂ → BitString n))
    let P₂ := (Finset.univ : Finset (Fin m₁ → BitString n)).biUnion fun x₁ =>
      (A₂ x₁).map ⟨fun x₂ => (x₁, x₂), fun _ _ h => congrArg Prod.snd h⟩
    have hP_sub : P ⊆ P₁ ∪ P₂ := by
      intro p hp
      rcases (Finset.mem_filter.mp hp).2 with h1 | h2
      · exact Finset.mem_union_left _
          (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
            Finset.mem_univ _⟩)
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p.1, Finset.mem_univ _, ?_⟩)
        exact Finset.mem_map.mpr ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, rfl⟩
    rw [hS_P]
    refine (Finset.card_le_card hP_sub).trans ((Finset.card_union_le P₁ P₂).trans ?_)
    refine Nat.add_le_add ?_ ?_
    · simp [P₁]
    · refine (Finset.card_biUnion_le).trans (le_of_eq ?_)
      refine Finset.sum_congr rfl fun x₁ _ => Finset.card_map _
  have hcard_tot : (Fintype.card (Fin (m₁ + m₂) → BitString n) : ℝ) =
      (Fintype.card (Fin m₁ → BitString n) : ℝ) * (Fintype.card (Fin m₂ → BitString n) : ℝ) := by
    have h := Fintype.card_congr e
    rw [Fintype.card_prod] at h
    exact_mod_cast h
  have hpos1 : (0 : ℝ) < (Fintype.card (Fin m₁ → BitString n) : ℝ) := by positivity
  have hpos2 : (0 : ℝ) < (Fintype.card (Fin m₂ → BitString n) : ℝ) := by positivity
  have hS_eq := PMF.card_filter_univ_eq_card_mul_toOuterMeasure_uniformOfFintype
    (α := Fin (m₁ + m₂) → BitString n)
    (fun X => (e X).1 ∈ Bad₁ ∨ (e X).2 ∈ Bad₂ (e X).1)
  have hA1_eq := PMF.card_filter_univ_eq_card_mul_toOuterMeasure_uniformOfFintype
    (α := Fin m₁ → BitString n) (fun x₁ => x₁ ∈ Bad₁)
  have hA2_eq : ∀ x₁, ((A₂ x₁).card : ℝ) =
      (Fintype.card (Fin m₂ → BitString n) : ℝ) *
        ((PMF.uniformOfFintype (Fin m₂ → BitString n)).toOuterMeasure (Bad₂ x₁)).toReal :=
    fun x₁ => by
      simpa [A₂] using PMF.card_filter_univ_eq_card_mul_toOuterMeasure_uniformOfFintype
        (α := Fin m₂ → BitString n) (fun x₂ => x₂ ∈ Bad₂ x₁)
  have hcard_r : (S.card : ℝ) ≤
      (A₁.card : ℝ) * (Fintype.card (Fin m₂ → BitString n) : ℝ) +
        ∑ x₁ : Fin m₁ → BitString n, ((A₂ x₁).card : ℝ) := by exact_mod_cast hcard_S
  have hS_eq' : (S.card : ℝ) =
      (Fintype.card (Fin m₁ → BitString n) : ℝ) * (Fintype.card (Fin m₂ → BitString n) : ℝ) *
        ((PMF.uniformOfFintype (Fin (m₁ + m₂) → BitString n)).toOuterMeasure
          {X | (fun j : Fin m₁ => X ⟨j.1, by omega⟩) ∈ Bad₁ ∨
               (fun k : Fin m₂ => X ⟨m₁ + k.1, by omega⟩) ∈
                 Bad₂ (fun j : Fin m₁ => X ⟨j.1, by omega⟩)}).toReal := by
    simpa [S, e, hcard_tot, pow_add] using hS_eq
  have hA1_le : (A₁.card : ℝ) ≤ (Fintype.card (Fin m₁ → BitString n) : ℝ) * p₁ := by
    have h1 : (A₁.card : ℝ) = (Fintype.card (Fin m₁ → BitString n) : ℝ) *
        ((PMF.uniformOfFintype (Fin m₁ → BitString n)).toOuterMeasure Bad₁).toReal := by
      simpa [A₁] using hA1_eq
    rw [h1]
    exact mul_le_mul_of_nonneg_left hp₁ (le_of_lt hpos1)
  have hA2_sum : ∑ x₁ : Fin m₁ → BitString n, ((A₂ x₁).card : ℝ) ≤
      (Fintype.card (Fin m₁ → BitString n) : ℝ) * (Fintype.card (Fin m₂ →
        BitString n) : ℝ) * p₂ := by
    calc ∑ x₁ : Fin m₁ → BitString n, ((A₂ x₁).card : ℝ)
        ≤ ∑ _x₁ : Fin m₁ → BitString n, (Fintype.card (Fin m₂ → BitString n) : ℝ) * p₂ :=
          Finset.sum_le_sum fun x₁ _ => by
            rw [hA2_eq x₁]
            exact mul_le_mul_of_nonneg_left (hp₂ x₁) (le_of_lt hpos2)
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hmul_le : (Fintype.card (Fin m₁ → BitString n) : ℝ) *
      (Fintype.card (Fin m₂ → BitString n) : ℝ) *
      ((PMF.uniformOfFintype (Fin (m₁ + m₂) → BitString n)).toOuterMeasure
        {X | (fun j : Fin m₁ => X ⟨j.1, by omega⟩) ∈ Bad₁ ∨
             (fun k : Fin m₂ => X ⟨m₁ + k.1, by omega⟩) ∈
               Bad₂ (fun j : Fin m₁ => X ⟨j.1, by omega⟩)}).toReal ≤
      (Fintype.card (Fin m₁ → BitString n) : ℝ) * (Fintype.card (Fin m₂ → BitString n) : ℝ) *
        (p₁ + p₂) := by
    have h1 := mul_le_mul_of_nonneg_right hA1_le (le_of_lt hpos2)
    linarith
  exact le_of_mul_le_mul_left hmul_le (mul_pos hpos1 hpos2)

/-- Bound `Nat.clog 2 S_max + 1 ≤ exp(2 * E)` whenever `2 ≤ S_max ≤ exp(63 * E)` and `10 ≤ E`. -/
private theorem clog_succ_le_exp_two {S_max : ℕ} {E : ℝ}
    (hS2 : 2 ≤ S_max) (hE_ge : (10 : ℝ) ≤ E) (hS_max_le : (S_max : ℝ) ≤ Real.exp (63 * E)) :
    ((Nat.clog 2 S_max + 1 : ℕ) : ℝ) ≤ Real.exp (2 * E) := by
  have hclog_pos : 1 ≤ Nat.clog 2 S_max := Nat.clog_pos (by norm_num) hS2
  have hpow_lt : 2 ^ (Nat.clog 2 S_max - 1) < S_max := by
    by_contra hle
    push Not at hle
    have hclog_le := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr hle
    omega
  have hlog2_gt : (1 : ℝ) / 2 < Real.log 2 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have he : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hclog_le : ((Nat.clog 2 S_max - 1 : ℕ) : ℝ) ≤ 126 * E := by
    have hlt_r : ((2 : ℝ) ^ (Nat.clog 2 S_max - 1)) < Real.exp (63 * E) :=
      lt_of_lt_of_le (by exact_mod_cast hpow_lt) hS_max_le
    have hlog_lt := Real.log_lt_log (by positivity) hlt_r
    rw [Real.log_pow, Real.log_exp] at hlog_lt
    have hmul : ((Nat.clog 2 S_max - 1 : ℕ) : ℝ) * (1 / 2) ≤
        ((Nat.clog 2 S_max - 1 : ℕ) : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left (le_of_lt hlog2_gt) (Nat.cast_nonneg _)
    linarith
  have hw_lin : ((Nat.clog 2 S_max + 1 : ℕ) : ℝ) ≤ 130 * E := by
    have hw_eq : ((Nat.clog 2 S_max + 1 : ℕ) : ℝ) = ((Nat.clog 2 S_max - 1 : ℕ) : ℝ) + 2 := by
      have : Nat.clog 2 S_max + 1 = (Nat.clog 2 S_max - 1) + 2 := by omega
      exact_mod_cast this
    linarith
  have hexp_2E : 130 * E ≤ Real.exp (2 * E) := by
    have h4 := Real.pow_div_factorial_le_exp (2 * E) (by linarith) 4
    have hfact : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
    rw [hfact] at h4
    have hE3 : (1000 : ℝ) ≤ E ^ 3 := by
      calc (1000 : ℝ) = 10 ^ 3 := by norm_num
        _ ≤ E ^ 3 := pow_le_pow_left₀ (by norm_num) hE_ge 3
    have hnum : (2 * E) ^ 4 / 24 = (2 / 3 : ℝ) * E ^ 3 * E := by ring
    have hstep1 : 130 * E ≤ (2 / 3 : ℝ) * 1000 * E := by linarith
    have hstep2 : (2 / 3 : ℝ) * 1000 * E ≤ (2 / 3 : ℝ) * E ^ 3 * E :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hE3 (by norm_num)) (by linarith)
    linarith
  exact hw_lin.trans hexp_2E

/-- Parameter selection and exponential bounds for Algorithm 2 (`weakLearner_concentrated`). -/
theorem learner_param_bounds {n d : ℕ} {E p_min : ℝ}
    (hn : 1024 ≤ n) (hE_ge : (10 : ℝ) ≤ E) (hp_pos : 0 < p_min)
    (hn_le_expE : (n : ℝ) ≤ Real.exp E) (hnd_le_expE : (n : ℝ) ^ d ≤ Real.exp E)
    (hn1d_le_exp2E : (n + 1 : ℝ) ^ d ≤ Real.exp (2 * E))
    (h32d_le_expE : (32 : ℝ) ^ d ≤ Real.exp E)
    (hpinv_le : 1 / p_min ≤ Real.exp (3 * E)) :
    ∃ (m₁ m₂ M_scale P_inv S_max w : ℕ),
      0 < m₁ ∧ 0 < m₂ ∧ 1 ≤ M_scale ∧ 1 ≤ P_inv ∧ 1 ≤ w ∧
      S_max = 100 * (n + 1) ^ d * (2 * m₁ * n ^ (2 * d) * M_scale * P_inv * 32 ^ d) +
        200 * M_scale + m₂ + n + 4 ∧
      S_max < 2 ^ w ∧
      64 * (n + 1) ^ d * m₁ * n ^ (2 * d) + 1 ≤ M_scale ∧
      1 / p_min ≤ (P_inv : ℝ) ∧
      (let γ := p_min * ((1 : ℝ) / 32) ^ d / (128 * ((n + 1 : ℝ) ^ d) * ((n : ℝ) ^ d + 1));
        (2 * (n : ℝ) ^ d) ^ 2 * Real.log (200 * ((n + 1 : ℝ) ^ (d + 1))) /
          (2 * γ ^ 2) ≤ (m₁ : ℝ)) ∧
      Real.log (40 * (200 * (n + 1 : ℝ))) / (2 * (p_min / 80) ^ 2) ≤ (m₂ : ℝ) ∧
      (m₁ : ℝ) ≤ Real.exp (22 * E) ∧ (m₂ : ℝ) ≤ Real.exp (10 * E) ∧
      (w : ℝ) ≤ Real.exp (2 * E) := by
  have hn_r : (1024 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let γ : ℝ := p_min * ((1 : ℝ) / 32) ^ d / (128 * ((n + 1 : ℝ) ^ d) * ((n : ℝ) ^ d + 1))
  have hγ_pos : 0 < γ := by positivity
  obtain ⟨m₁, hm1_def⟩ : ∃ m₁ : ℕ, m₁ = ⌈(2 * (n : ℝ) ^ d) ^ 2 *
      Real.log (200 * ((n + 1 : ℝ) ^ (d + 1))) / (2 * γ ^ 2)⌉₊ + 1 := ⟨_, rfl⟩
  have hm1_pos : 0 < m₁ := by rw [hm1_def]; exact Nat.succ_pos _
  have hm1_ge : (2 * (n : ℝ) ^ d) ^ 2 * Real.log (200 * ((n + 1 : ℝ) ^ (d + 1))) /
      (2 * γ ^ 2) ≤ (m₁ : ℝ) := by
    have h1 := Nat.le_ceil
      ((2 * (n : ℝ) ^ d) ^ 2 * Real.log (200 * ((n + 1 : ℝ) ^ (d + 1))) / (2 * γ ^ 2))
    rw [hm1_def]; push_cast; linarith
  have h2_le_expE : (2 : ℝ) ≤ Real.exp E := (by linarith : (2 : ℝ) ≤ (n : ℝ)).trans hn_le_expE
  have h5E_exp : 5 * E ≤ Real.exp E := by
    have hsq := Real.pow_div_factorial_le_exp E (by linarith) 2
    have hfact : (Nat.factorial 2 : ℝ) = 2 := by norm_num [Nat.factorial]
    rw [hfact] at hsq; nlinarith
  have hn1_le_exp2E : (n + 1 : ℝ) ≤ Real.exp (2 * E) := by
    calc (n + 1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      _ ≤ Real.exp E ^ 2 := pow_le_pow_left₀ (by positivity) hn_le_expE 2
      _ = Real.exp (2 * E) := by rw [← Real.exp_nat_mul]; norm_cast
  have hm1_le : (m₁ : ℝ) ≤ Real.exp (22 * E) := by
    have hγinv_le : 1 / γ ≤ Real.exp (9 * E) := by
      dsimp only [γ]
      have hrew :
          1 / (p_min * ((1 : ℝ) / 32) ^ d / (128 * ((n + 1 : ℝ) ^ d) * ((n : ℝ) ^ d + 1))) =
          128 * ((n + 1 : ℝ) ^ d) * ((n : ℝ) ^ d + 1) * (32 : ℝ) ^ d * (1 / p_min) := by
        rw [one_div_pow]; field_simp [ne_of_gt hp_pos]
      rw [hrew]
      have h128 : (128 : ℝ) ≤ Real.exp E := (by linarith : (128 : ℝ) ≤ (n : ℝ)).trans hn_le_expE
      have hnd1 : (n : ℝ) ^ d + 1 ≤ Real.exp (2 * E) := by
        have h1 : (n : ℝ) ^ d + 1 ≤ 2 * (n : ℝ) ^ d := by
          have : (1 : ℝ) ≤ (n : ℝ) ^ d := one_le_pow₀ (by linarith); linarith
        calc (n : ℝ) ^ d + 1 ≤ 2 * (n : ℝ) ^ d := h1
          _ ≤ Real.exp E * Real.exp E :=
            mul_le_mul h2_le_expE hnd_le_expE (by positivity) (by positivity)
          _ = Real.exp (2 * E) := by rw [← Real.exp_add]; ring_nf
      calc 128 * ((n + 1 : ℝ) ^ d) * ((n : ℝ) ^ d + 1) * (32 : ℝ) ^ d * (1 / p_min)
          ≤ Real.exp E * Real.exp (2 * E) * Real.exp (2 * E) * Real.exp E * Real.exp (3 * E) := by
            gcongr
        _ = Real.exp (9 * E) := by simp only [← Real.exp_add]; ring_nf
    have hceil := Nat.ceil_lt_add_one (a := (2 * (n : ℝ) ^ d) ^ 2 *
      Real.log (200 * ((n + 1 : ℝ) ^ (d + 1))) / (2 * γ ^ 2)) (by
        refine div_nonneg (mul_nonneg (sq_nonneg _) (Real.log_nonneg ?_)) (by positivity)
        have : (1 : ℝ) ≤ (n + 1 : ℝ) ^ (d + 1) := one_le_pow₀ (by linarith); linarith)
    have hlog_le : Real.log (200 * ((n + 1 : ℝ) ^ (d + 1))) ≤ Real.exp E := by
      have harg : 200 * ((n + 1 : ℝ) ^ (d + 1)) ≤ Real.exp (5 * E) := by
        have h200 : (200 : ℝ) ≤ Real.exp E :=
          (by linarith : (200 : ℝ) ≤ (n : ℝ)).trans hn_le_expE
        rw [pow_succ']
        calc 200 * ((n + 1 : ℝ) * (n + 1 : ℝ) ^ d)
            ≤ Real.exp E * (Real.exp (2 * E) * Real.exp (2 * E)) := by gcongr
          _ = Real.exp (5 * E) := by simp only [← Real.exp_add]; ring_nf
      exact ((Real.log_le_iff_le_exp (by positivity)).mpr harg).trans h5E_exp
    have hterm :
        (2 * (n : ℝ) ^ d) ^ 2 * Real.log (200 * ((n + 1 : ℝ) ^ (d + 1))) / (2 * γ ^ 2) ≤
        Real.exp (22 * E) / 2 := by
      have hrew :
          (2 * (n : ℝ) ^ d) ^ 2 * Real.log (200 * ((n + 1 : ℝ) ^ (d + 1))) / (2 * γ ^ 2) =
          2 * ((n : ℝ) ^ d) ^ 2 * Real.log (200 * ((n + 1 : ℝ) ^ (d + 1))) * (1 / γ) ^ 2 := by
        field_simp [ne_of_gt hγ_pos]
      rw [hrew]
      have h2le : (2 : ℝ) ≤ Real.exp E / 2 := by
        have : (4 : ℝ) ≤ Real.exp E := (by linarith : (4 : ℝ) ≤ (n : ℝ)).trans hn_le_expE
        linarith
      calc 2 * ((n : ℝ) ^ d) ^ 2 * Real.log (200 * ((n + 1 : ℝ) ^ (d + 1))) * (1 / γ) ^ 2
          ≤ (Real.exp E / 2) * (Real.exp E) ^ 2 * Real.exp E * (Real.exp (9 * E)) ^ 2 := by
            have hlog_nn : 0 ≤ Real.log (200 * ((n + 1 : ℝ) ^ (d + 1))) :=
              Real.log_nonneg (by
                have : (1 : ℝ) ≤ (n + 1 : ℝ) ^ (d + 1) := one_le_pow₀ (by linarith); linarith)
            gcongr
        _ = Real.exp (22 * E) / 2 := by
            rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
              ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add,
              ← Real.exp_add]
            congr 2; ring
    have hexp_ge4 : (4 : ℝ) ≤ Real.exp (22 * E) := by linarith [Real.add_one_le_exp (22 * E)]
    have hm_cast : (m₁ : ℝ) = (⌈(2 * (n : ℝ) ^ d) ^ 2 *
        Real.log (200 * ((n + 1 : ℝ) ^ (d + 1))) / (2 * γ ^ 2)⌉₊ : ℝ) + 1 := by
      rw [hm1_def]; push_cast; rfl
    linarith
  obtain ⟨m₂, hm2_def⟩ : ∃ m₂ : ℕ, m₂ =
      ⌈Real.log (40 * (200 * (n + 1 : ℝ))) / (2 * (p_min / 80) ^ 2)⌉₊ + 1 := ⟨_, rfl⟩
  have hm2_pos : 0 < m₂ := by rw [hm2_def]; exact Nat.succ_pos _
  have hm2_ge : Real.log (40 * (200 * (n + 1 : ℝ))) / (2 * (p_min / 80) ^ 2) ≤ (m₂ : ℝ) := by
    have h1 := Nat.le_ceil (Real.log (40 * (200 * (n + 1 : ℝ))) / (2 * (p_min / 80) ^ 2))
    rw [hm2_def]; push_cast; linarith
  have hm2_le : (m₂ : ℝ) ≤ Real.exp (10 * E) := by
    have hlog2_le : Real.log (40 * (200 * (n + 1 : ℝ))) ≤ Real.exp E := by
      have h8000 : (8000 : ℝ) ≤ Real.exp (2 * E) := by
        calc (8000 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
          _ ≤ Real.exp E ^ 2 := pow_le_pow_left₀ (by positivity) hn_le_expE 2
          _ = Real.exp (2 * E) := by rw [← Real.exp_nat_mul]; norm_cast
      have harg : 40 * (200 * (n + 1 : ℝ)) ≤ Real.exp (5 * E) := by
        calc 40 * (200 * (n + 1 : ℝ)) = 8000 * (n + 1 : ℝ) := by ring
          _ ≤ Real.exp (2 * E) * Real.exp (2 * E) :=
              mul_le_mul h8000 hn1_le_exp2E (by positivity) (by positivity)
          _ = Real.exp (4 * E) := by rw [← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp (5 * E) := Real.exp_le_exp.mpr (by linarith)
      exact ((Real.log_le_iff_le_exp (by positivity)).mpr harg).trans h5E_exp
    have hterm2 : Real.log (40 * (200 * (n + 1 : ℝ))) / (2 * (p_min / 80) ^ 2) ≤
        Real.exp (10 * E) / 2 := by
      have hrew : Real.log (40 * (200 * (n + 1 : ℝ))) / (2 * (p_min / 80) ^ 2) =
          3200 * Real.log (40 * (200 * (n + 1 : ℝ))) * (1 / p_min) ^ 2 := by
        field_simp [ne_of_gt hp_pos]; ring
      rw [hrew]
      have h3200 : (3200 : ℝ) ≤ Real.exp (3 * E) / 2 := by
        have h6400 : (6400 : ℝ) ≤ Real.exp (3 * E) := by
          have h1 : (6400 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
          calc (6400 : ℝ) ≤ (n : ℝ) ^ 2 := h1
            _ ≤ Real.exp E ^ 2 := pow_le_pow_left₀ (by positivity) hn_le_expE 2
            _ = Real.exp (2 * E) := by rw [← Real.exp_nat_mul]; norm_cast
            _ ≤ Real.exp (3 * E) := Real.exp_le_exp.mpr (by linarith)
        linarith
      have hlog_nn : 0 ≤ Real.log (40 * (200 * (n + 1 : ℝ))) := Real.log_nonneg (by linarith)
      calc 3200 * Real.log (40 * (200 * (n + 1 : ℝ))) * (1 / p_min) ^ 2
          ≤ (Real.exp (3 * E) / 2) * Real.exp E * (Real.exp (3 * E)) ^ 2 := by gcongr
        _ = Real.exp (10 * E) / 2 := by
            rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← Real.exp_nat_mul,
              ← Real.exp_add, ← Real.exp_add]
            congr 2; ring
    have hceil := Nat.ceil_lt_add_one
      (a := Real.log (40 * (200 * (n + 1 : ℝ))) / (2 * (p_min / 80) ^ 2))
      (div_nonneg (Real.log_nonneg (by linarith)) (by positivity))
    have hexp_ge4 : (4 : ℝ) ≤ Real.exp (10 * E) := by linarith [Real.add_one_le_exp (10 * E)]
    have hm2_cast : (m₂ : ℝ) = (⌈Real.log (40 * (200 * (n + 1 : ℝ))) /
        (2 * (p_min / 80) ^ 2)⌉₊ : ℝ) + 1 := by rw [hm2_def]; push_cast; rfl
    linarith
  obtain ⟨M_scale, hM_def⟩ : ∃ M_scale : ℕ,
      M_scale = 64 * (n + 1) ^ d * m₁ * n ^ (2 * d) + 1 := ⟨_, rfl⟩
  obtain ⟨P_inv, hP_def⟩ : ∃ P_inv : ℕ, P_inv = ⌈1 / p_min⌉₊ + 1 := ⟨_, rfl⟩
  obtain ⟨S_max, hS_def⟩ : ∃ S_max : ℕ,
      S_max = 100 * (n + 1) ^ d * (2 * m₁ * n ^ (2 * d) * M_scale * P_inv * 32 ^ d) +
        200 * M_scale + m₂ + n + 4 := ⟨_, rfl⟩
  obtain ⟨w, hw_def⟩ : ∃ w : ℕ, w = Nat.clog 2 S_max + 1 := ⟨_, rfl⟩
  have hS_lt_2w : S_max < 2 ^ w := by
    have h1 : S_max ≤ 2 ^ Nat.clog 2 S_max := Nat.le_pow_clog (by norm_num) S_max
    have h2 : 2 ^ Nat.clog 2 S_max < 2 ^ w := by
      rw [hw_def]; exact Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)
    exact lt_of_le_of_lt h1 h2
  have hP_inv_ge : 1 / p_min ≤ (P_inv : ℝ) := by
    have h1 := Nat.le_ceil (1 / p_min)
    have hP_cast : (P_inv : ℝ) = (⌈1 / p_min⌉₊ : ℝ) + 1 := by rw [hP_def]; push_cast; rfl
    linarith
  have hP_inv_le : (P_inv : ℝ) ≤ Real.exp (4 * E) := by
    have h1 := Nat.ceil_lt_add_one (a := 1 / p_min) (by positivity)
    have hmul : Real.exp (3 * E) * 2 ≤ Real.exp (4 * E) := by
      calc Real.exp (3 * E) * 2 ≤ Real.exp (3 * E) * Real.exp E :=
            mul_le_mul_of_nonneg_left h2_le_expE (le_of_lt (Real.exp_pos _))
        _ = Real.exp (4 * E) := by rw [← Real.exp_add]; congr 1; ring
    have hge2 : (2 : ℝ) ≤ Real.exp (3 * E) := by linarith [Real.add_one_le_exp (3 * E)]
    have hP_cast : (P_inv : ℝ) = (⌈1 / p_min⌉₊ : ℝ) + 1 := by rw [hP_def]; push_cast; rfl
    linarith
  have hn2d : (n : ℝ) ^ (2 * d) ≤ Real.exp (2 * E) := by
    rw [mul_comm, pow_mul]
    calc ((n : ℝ) ^ d) ^ 2 ≤ (Real.exp E) ^ 2 := pow_le_pow_left₀ (by positivity) hnd_le_expE 2
      _ = Real.exp (2 * E) := by rw [← Real.exp_nat_mul]; norm_cast
  have hM_le : (M_scale : ℝ) ≤ Real.exp (28 * E) := by
    have h64 : (64 : ℝ) ≤ Real.exp E := (by linarith : (64 : ℝ) ≤ (n : ℝ)).trans hn_le_expE
    have hprod :
        (64 : ℝ) * (n + 1 : ℝ) ^ d * (m₁ : ℝ) * (n : ℝ) ^ (2 * d) ≤ Real.exp (27 * E) := by
      calc _ ≤ Real.exp E * Real.exp (2 * E) * Real.exp (22 * E) * Real.exp (2 * E) := by gcongr
        _ = Real.exp (27 * E) := by simp only [← Real.exp_add]; congr 1; ring
    have h27 : (1 : ℝ) ≤ Real.exp (27 * E) := by linarith [Real.add_one_le_exp (27 * E)]
    have hstep : Real.exp (27 * E) * 2 ≤ Real.exp (28 * E) := by
      calc Real.exp (27 * E) * 2 ≤ Real.exp (27 * E) * Real.exp E :=
            mul_le_mul_of_nonneg_left h2_le_expE (le_of_lt (Real.exp_pos _))
        _ = Real.exp (28 * E) := by rw [← Real.exp_add]; congr 1; ring
    have hM_cast : (M_scale : ℝ) =
        (64 : ℝ) * (n + 1 : ℝ) ^ d * (m₁ : ℝ) * (n : ℝ) ^ (2 * d) + 1 := by
      rw [hM_def]; push_cast; rfl
    linarith
  have hS_max_le : (S_max : ℝ) ≤ Real.exp (63 * E) := by
    have h200 : (200 : ℝ) ≤ Real.exp E := (by linarith : (200 : ℝ) ≤ (n : ℝ)).trans hn_le_expE
    have hmain : (100 : ℝ) * (n + 1 : ℝ) ^ d *
        (2 * (m₁ : ℝ) * (n : ℝ) ^ (2 * d) * (M_scale : ℝ) * (P_inv : ℝ) * (32 : ℝ) ^ d) ≤
        Real.exp (60 * E) := by
      have hrew : (100 : ℝ) * (n + 1 : ℝ) ^ d *
          (2 * (m₁ : ℝ) * (n : ℝ) ^ (2 * d) * (M_scale : ℝ) * (P_inv : ℝ) * (32 : ℝ) ^ d) =
          200 * (n + 1 : ℝ) ^ d * (m₁ : ℝ) * (n : ℝ) ^ (2 * d) *
            (M_scale : ℝ) * (P_inv : ℝ) * (32 : ℝ) ^ d := by ring
      rw [hrew]
      calc _ ≤ Real.exp E * Real.exp (2 * E) * Real.exp (22 * E) * Real.exp (2 * E) *
            Real.exp (28 * E) * Real.exp (4 * E) * Real.exp E := by gcongr
        _ = Real.exp (60 * E) := by simp only [← Real.exp_add]; congr 1; ring
    have hrest1 : (200 : ℝ) * (M_scale : ℝ) ≤ Real.exp (60 * E) := by
      calc (200 : ℝ) * (M_scale : ℝ) ≤ Real.exp E * Real.exp (28 * E) :=
            mul_le_mul h200 hM_le (by positivity) (by positivity)
        _ = Real.exp (29 * E) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (60 * E) := Real.exp_le_exp.mpr (by linarith)
    have hrest2 : (m₂ : ℝ) ≤ Real.exp (60 * E) :=
      hm2_le.trans (Real.exp_le_exp.mpr (by linarith))
    have hrest3 : (n : ℝ) + 4 ≤ Real.exp (60 * E) := by
      calc (n : ℝ) + 4 ≤ 2 * (n : ℝ) := by linarith
        _ ≤ Real.exp E * Real.exp E :=
          mul_le_mul h2_le_expE hn_le_expE (by positivity) (by positivity)
        _ = Real.exp (2 * E) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (60 * E) := Real.exp_le_exp.mpr (by linarith)
    have h4_le : (4 : ℝ) ≤ Real.exp (3 * E) := by linarith [Real.add_one_le_exp (3 * E)]
    have hmul : 4 * Real.exp (60 * E) ≤ Real.exp (63 * E) := by
      calc 4 * Real.exp (60 * E) ≤ Real.exp (3 * E) * Real.exp (60 * E) :=
            mul_le_mul_of_nonneg_right h4_le (le_of_lt (Real.exp_pos _))
        _ = Real.exp (63 * E) := by rw [← Real.exp_add]; congr 1; ring
    have hS_cast : (S_max : ℝ) = (100 : ℝ) * (n + 1 : ℝ) ^ d *
        (2 * (m₁ : ℝ) * (n : ℝ) ^ (2 * d) * (M_scale : ℝ) * (P_inv : ℝ) * (32 : ℝ) ^ d) +
        200 * (M_scale : ℝ) + (m₂ : ℝ) + (n : ℝ) + 4 := by
      rw [hS_def]; push_cast; rfl
    linarith
  have hM_pos : 1 ≤ M_scale := by rw [hM_def]; exact Nat.succ_pos _
  have hP_pos : 1 ≤ P_inv := by rw [hP_def]; exact Nat.succ_pos _
  have hw_pos : 1 ≤ w := by rw [hw_def]; exact Nat.succ_pos _
  have hS2 : 2 ≤ S_max := by rw [hS_def]; omega
  have hw_le : (w : ℝ) ≤ Real.exp (2 * E) := by
    rw [hw_def]
    exact clog_succ_le_exp_two hS2 hE_ge hS_max_le
  exact ⟨m₁, m₂, M_scale, P_inv, S_max, w, hm1_pos, hm2_pos, hM_pos, hP_pos, hw_pos,
    hS_def, hS_lt_2w, le_of_eq hM_def.symm, hP_inv_ge, hm1_ge, hm2_ge, hm1_le, hm2_le, hw_le⟩

/-- Gate-count upper bound for Algorithm 2 (`sliceWeakLearnerFn`) in terms of `E`. -/
theorem learner_gate_bound {n d m₁ m₂ w : ℕ} {E : ℝ}
    (hn : 1024 ≤ n) (hdn : d ≤ n) (hw1 : 1 ≤ w) (hE : 10 ≤ E)
    (hn_le : (n : ℝ) ≤ Real.exp E) (hnd_le : (n : ℝ) ^ d ≤ Real.exp E)
    (hn1d_le : (n + 1 : ℝ) ^ d ≤ Real.exp (2 * E))
    (hm1_le : (m₁ : ℝ) ≤ Real.exp (22 * E)) (hm2_le : (m₂ : ℝ) ≤ Real.exp (10 * E))
    (hw_le : (w : ℝ) ≤ Real.exp (2 * E)) :
    let cTerm : ℕ :=
      2 * (w + m₁ * n ^ d * (n * (12 * w + 2) + 15 * w + 11 * d + 17)) +
      2 * (w + n ^ d * (12 * w + 11 * d + 8)) + 80 * w ^ 2 + 60 * w + 12
    let cEval : ℕ :=
      2 * (w + (n + 1) ^ d * (cTerm + 12 * w + 1)) + n * (12 * w + 2) + 30 * w ^ 2 + 50 * w + 16
    ((w + 1 + 200 * (n + 1) * (w + m₂ * (cEval + 12 * w + 6) + cEval + 9 * w + 6) : ℕ) : ℝ) ≤
      Real.exp (50 * E) := by
  intro cTerm cEval
  have hn_r : (1024 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hw1_r : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw1
  have hd_le_n : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdn
  have hw2 : (w : ℝ) ^ 2 ≤ Real.exp (4 * E) := by
    calc (w : ℝ) ^ 2 ≤ (Real.exp (2 * E)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg w) hw_le 2
      _ = Real.exp (4 * E) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have h50 : (50 : ℝ) ≤ Real.exp E := (by linarith : (50 : ℝ) ≤ (n : ℝ)).trans hn_le
  have h200 : (200 : ℝ) ≤ Real.exp E := (by linarith : (200 : ℝ) ≤ (n : ℝ)).trans hn_le
  have h1000 : (1000 : ℝ) ≤ Real.exp E := (by linarith : (1000 : ℝ) ≤ (n : ℝ)).trans hn_le
  have hn1_le : (n + 1 : ℝ) ≤ Real.exp (2 * E) := by
    calc (n + 1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      _ ≤ Real.exp E ^ 2 := pow_le_pow_left₀ (by positivity) hn_le 2
      _ = Real.exp (2 * E) := by rw [← Real.exp_nat_mul]; norm_cast
  have hcTerm_le : (cTerm : ℝ) ≤ Real.exp (29 * E) := by
    have hinner1 : (n : ℝ) * (12 * (w : ℝ) + 2) + 15 * (w : ℝ) + 11 * (d : ℝ) + 17 ≤
        Real.exp (4 * E) := by
      calc _ ≤ 50 * (n : ℝ) * (w : ℝ) := by nlinarith
        _ ≤ Real.exp E * Real.exp E * Real.exp (2 * E) := by gcongr
        _ = Real.exp (4 * E) := by simp only [← Real.exp_add]; congr 1; ring
    have ht1 : (m₁ : ℝ) * (n : ℝ) ^ d *
        ((n : ℝ) * (12 * (w : ℝ) + 2) + 15 * (w : ℝ) + 11 * (d : ℝ) + 17) ≤
        Real.exp (27 * E) := by
      calc _ ≤ Real.exp (22 * E) * Real.exp E * Real.exp (4 * E) := by gcongr
        _ = Real.exp (27 * E) := by simp only [← Real.exp_add]; congr 1; ring
    have ht2 : (n : ℝ) ^ d * (12 * (w : ℝ) + 11 * (d : ℝ) + 8) ≤ Real.exp (27 * E) := by
      calc _ ≤ (n : ℝ) ^ d * (50 * (n : ℝ) * (w : ℝ)) :=
            mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
        _ ≤ Real.exp E * (Real.exp E * Real.exp E * Real.exp (2 * E)) := by gcongr
        _ = Real.exp (5 * E) := by simp only [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (27 * E) := Real.exp_le_exp.mpr (by linarith)
    have h2_27 : Real.exp (2 * E) ≤ Real.exp (27 * E) := Real.exp_le_exp.mpr (by linarith)
    have h4_27 : Real.exp (4 * E) ≤ Real.exp (27 * E) := Real.exp_le_exp.mpr (by linarith)
    have h1_27 : (1 : ℝ) ≤ Real.exp (27 * E) := by linarith [Real.add_one_le_exp (27 * E)]
    have hc_cast : (cTerm : ℝ) =
        2 * ((w : ℝ) + (m₁ : ℝ) * (n : ℝ) ^ d *
          ((n : ℝ) * (12 * (w : ℝ) + 2) + 15 * (w : ℝ) + 11 * (d : ℝ) + 17)) +
        2 * ((w : ℝ) + (n : ℝ) ^ d * (12 * (w : ℝ) + 11 * (d : ℝ) + 8)) +
        80 * (w : ℝ) ^ 2 + 60 * (w : ℝ) + 12 := by dsimp only [cTerm]; push_cast; rfl
    have hsum : (cTerm : ℝ) ≤ 200 * Real.exp (27 * E) := by rw [hc_cast]; nlinarith
    calc (cTerm : ℝ) ≤ 200 * Real.exp (27 * E) := hsum
      _ ≤ Real.exp E * Real.exp (27 * E) := mul_le_mul_of_nonneg_right h200 (by positivity)
      _ = Real.exp (28 * E) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (29 * E) := Real.exp_le_exp.mpr (by linarith)
  have hcEval_le : (cEval : ℝ) ≤ Real.exp (34 * E) := by
    have h2_29 : Real.exp (2 * E) ≤ Real.exp (29 * E) := Real.exp_le_exp.mpr (by linarith)
    have h1_29 : (1 : ℝ) ≤ Real.exp (29 * E) := by linarith [Real.add_one_le_exp (29 * E)]
    have hterm_prod :
        (n + 1 : ℝ) ^ d * ((cTerm : ℝ) + 12 * (w : ℝ) + 1) ≤ Real.exp (32 * E) := by
      have h1 : (cTerm : ℝ) + 12 * (w : ℝ) + 1 ≤ 14 * Real.exp (29 * E) := by linarith
      have h2 : 14 * Real.exp (29 * E) ≤ Real.exp (30 * E) := by
        calc 14 * Real.exp (29 * E) ≤ Real.exp E * Real.exp (29 * E) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = Real.exp (30 * E) := by rw [← Real.exp_add]; congr 1; ring
      calc _ ≤ Real.exp (2 * E) * Real.exp (30 * E) :=
            mul_le_mul hn1d_le (h1.trans h2) (by positivity) (by positivity)
        _ = Real.exp (32 * E) := by rw [← Real.exp_add]; congr 1; ring
    have hnw : (n : ℝ) * (12 * (w : ℝ) + 2) ≤ Real.exp (32 * E) := by
      calc (n : ℝ) * (12 * (w : ℝ) + 2) ≤ 14 * (n : ℝ) * (w : ℝ) := by nlinarith
        _ ≤ Real.exp E * Real.exp E * Real.exp (2 * E) := by
            have : (14 : ℝ) ≤ Real.exp E := by linarith
            gcongr
        _ = Real.exp (4 * E) := by simp only [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (32 * E) := Real.exp_le_exp.mpr (by linarith)
    have h2_32 : Real.exp (2 * E) ≤ Real.exp (32 * E) := Real.exp_le_exp.mpr (by linarith)
    have h4_32 : Real.exp (4 * E) ≤ Real.exp (32 * E) := Real.exp_le_exp.mpr (by linarith)
    have h1_32 : (1 : ℝ) ≤ Real.exp (32 * E) := by linarith [Real.add_one_le_exp (32 * E)]
    have he_cast : (cEval : ℝ) =
        2 * ((w : ℝ) + (n + 1 : ℝ) ^ d * ((cTerm : ℝ) + 12 * (w : ℝ) + 1)) +
        (n : ℝ) * (12 * (w : ℝ) + 2) + 30 * (w : ℝ) ^ 2 + 50 * (w : ℝ) + 16 := by
      dsimp only [cEval]; push_cast; rfl
    have hsum : (cEval : ℝ) ≤ 200 * Real.exp (32 * E) := by rw [he_cast]; nlinarith
    calc (cEval : ℝ) ≤ 200 * Real.exp (32 * E) := hsum
      _ ≤ Real.exp E * Real.exp (32 * E) := mul_le_mul_of_nonneg_right h200 (by positivity)
      _ = Real.exp (33 * E) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (34 * E) := Real.exp_le_exp.mpr (by linarith)
  have hinner_tot : (w : ℝ) + (m₂ : ℝ) * ((cEval : ℝ) + 12 * (w : ℝ) + 6) +
      (cEval : ℝ) + 9 * (w : ℝ) + 6 ≤ Real.exp (46 * E) := by
    have h2_34 : Real.exp (2 * E) ≤ Real.exp (34 * E) := Real.exp_le_exp.mpr (by linarith)
    have h1_34 : (1 : ℝ) ≤ Real.exp (34 * E) := by linarith [Real.add_one_le_exp (34 * E)]
    have hprod : (m₂ : ℝ) * ((cEval : ℝ) + 12 * (w : ℝ) + 6) ≤ Real.exp (45 * E) := by
      have h1 : (cEval : ℝ) + 12 * (w : ℝ) + 6 ≤ 20 * Real.exp (34 * E) := by linarith
      have h2 : 20 * Real.exp (34 * E) ≤ Real.exp (35 * E) := by
        calc 20 * Real.exp (34 * E) ≤ Real.exp E * Real.exp (34 * E) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = Real.exp (35 * E) := by rw [← Real.exp_add]; congr 1; ring
      calc _ ≤ Real.exp (10 * E) * Real.exp (35 * E) :=
            mul_le_mul hm2_le (h1.trans h2) (by positivity) (by positivity)
        _ = Real.exp (45 * E) := by rw [← Real.exp_add]; congr 1; ring
    have h34_45 : Real.exp (34 * E) ≤ Real.exp (45 * E) := Real.exp_le_exp.mpr (by linarith)
    have h2_45 : Real.exp (2 * E) ≤ Real.exp (45 * E) := Real.exp_le_exp.mpr (by linarith)
    have h1_45 : (1 : ℝ) ≤ Real.exp (45 * E) := by linarith [Real.add_one_le_exp (45 * E)]
    have hsum : (w : ℝ) + (m₂ : ℝ) * ((cEval : ℝ) + 12 * (w : ℝ) + 6) +
        (cEval : ℝ) + 9 * (w : ℝ) + 6 ≤ 20 * Real.exp (45 * E) := by linarith
    calc _ ≤ 20 * Real.exp (45 * E) := hsum
      _ ≤ Real.exp E * Real.exp (45 * E) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = Real.exp (46 * E) := by rw [← Real.exp_add]; congr 1; ring
  have hbig : (200 : ℝ) * (n + 1 : ℝ) *
      ((w : ℝ) + (m₂ : ℝ) * ((cEval : ℝ) + 12 * (w : ℝ) + 6) +
        (cEval : ℝ) + 9 * (w : ℝ) + 6) ≤ Real.exp (49 * E) := by
    calc _ ≤ Real.exp E * Real.exp (2 * E) * Real.exp (46 * E) := by gcongr
      _ = Real.exp (49 * E) := by simp only [← Real.exp_add]; congr 1; ring
  have h2_49 : Real.exp (2 * E) ≤ Real.exp (49 * E) := Real.exp_le_exp.mpr (by linarith)
  have h1_49 : (1 : ℝ) ≤ Real.exp (49 * E) := by linarith [Real.add_one_le_exp (49 * E)]
  have hstep : 3 * Real.exp (49 * E) ≤ Real.exp (50 * E) := by
    calc 3 * Real.exp (49 * E) ≤ Real.exp E * Real.exp (49 * E) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = Real.exp (50 * E) := by rw [← Real.exp_add]; congr 1; ring
  push_cast
  linarith

end Papers.arxiv_2203_12246
