module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongwei Zhu, Minjia Shi, "The b-symbol
   weight distribution of irreducible cyclic codes and related consequences", arXiv:2203.11567
   (v1), https://arxiv.org/abs/2203.11567. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.InformationTheory.Coding.PlotkinGriesmer
public import Mathlib.Algebra.Order.Floor.Defs
public import Papers.arxiv_2203_11567.Defs

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FinCases

/-!
# Cyclic $b$-Symbol Hierarchy Bounds, Shortening, and the Griesmer Bound

Formalization of the general cyclic-code $b$-symbol results, counterexamples, sharp repairs,
$b$-symbol shortening bounds, and the Griesmer bound from `arXiv:2203.11567v1`.

## Main declarations

* `Papers.arxiv_2203_11567.linearIndependent_cyclicShift_of_bSymbolWeight_lt`:
  if `c ≠ 0`, `1 ≤ b`, and `w_b(c) < n`, then `b < n` and `{τ^j c}_{0 ≤ j < b}` is linearly
  independent.
* `Papers.arxiv_2203_11567.bSymbolMinDist_eq_card_of_finrank_le`,
  `Papers.arxiv_2203_11567.bSymbolMinDist_eq_generalizedHammingWeight_one_or_finrank`:
  for a nonzero cyclic code `C` of dimension `K`, `d_b(C) = n` when `K ≤ b`, and `d_b(C) = dd_b(C)`
  when `b = 1 ∨ b = K`.
* `Papers.arxiv_2203_11567.generalizedHammingWeight_le_bSymbolMinDist`:
  for any cyclic code `C` and any `b : ℕ`, `dd_b(C) ≤ d_b(C)`.
* `Papers.arxiv_2203_11567.bSymbolWeight_example_fourteen`:
  exact $b$-symbol weights `4, 8, 11, 13, 14` of `(0, 0, a, 0, 0, 0, b, 0, 0, 0, 0, c, 0, a)`.
* `Papers.arxiv_2203_11567.cyclicShiftSpanFinset`,
  `Papers.arxiv_2203_11567.card_mul_bSymbolWeight_eq_sum_hammingNorm_comb`,
  `Papers.arxiv_2203_11567.card_mul_bSymbolWeight_eq_sum_span_cyclicShift`,
  `Papers.arxiv_2203_11567.bSymbolWeight_eq_sum_span_cyclicShift`,
  `Papers.arxiv_2203_11567.lem3_literal_counterexample`:
  exact tuple-combination identity for `w_b(c)`, sharp linear-independence repair of Lemma 7, and
  literal `[4, 3]_2` counterexample `![1, 0, 1, 0]` at `b = 3` (refuting both the unconditioned
  sum formula and the rank claim of `\cite[Lemma 16]{BUG}`).
* `Papers.arxiv_2203_11567.shorten_bSymbolSupport_params`,
  `Papers.arxiv_2203_11567.finrank_shorten_bSymbolSupport_eq`,
  `Papers.arxiv_2203_11567.prop1_literal_counterexample`:
  unconditional shortening parameters `[d_b(C), ≥ b, ≥ d_H(C)]`, sharp dimension-equality repair
  (`b = K` or `d_b(C) < dd_{b+1}(C)`), and literal `[15, 8]_2` counterexample with `b = 3`,
  `w_3(c) = d_3(C) = 10`, and shortened dimension `≥ 4 > 3`.
* `Papers.arxiv_2203_11567.griesmerBound_eq_sum_ceil`,
  `Papers.arxiv_2203_11567.griesmer_bound_linearCode`:
  the Griesmer length lower bound for linear codes over finite fields.

## Source correspondence

* `main.tex` (`arXiv:2203.11567v1`):
  * Section 1, Theorem 1 (, L184–186):
    `bSymbolMinDist_eq_card_of_finrank_le`,
    `bSymbolMinDist_eq_generalizedHammingWeight_one_or_finrank`.
  * Section 1, Theorem 2 (, L190–192):
    `generalizedHammingWeight_le_bSymbolMinDist`.
  * Section 2.1, Example 3 (L224–240): `bSymbolWeight_example_fourteen`.
  * Section 3, Lemma 7 (, L409–412):
    `card_mul_bSymbolWeight_eq_sum_hammingNorm_comb`,
    `card_mul_bSymbolWeight_eq_sum_span_cyclicShift`,
    `bSymbolWeight_eq_sum_span_cyclicShift`, `lem3_literal_counterexample`.
  * Section 5, Proposition 30 (, L1077–1079):
    `shorten_bSymbolSupport_params`, `finrank_shorten_bSymbolSupport_eq`,
    `prop1_literal_counterexample`.
  * Section 5, Theorem 31 (, L1125–1130):
    `griesmerBound_eq_sum_ceil`, `griesmer_bound_linearCode`.

## Formalization Notes

* Lemma 7 (, L409–412) omits linear independence of `{c, τ c, ..., τ^{b-1} c}`:
  each vector in `V_b(c)` is weighted once rather than by `q^{b - dim V_b(c)}`, failing at
  `c = ![1, 0, 1, 0]` (`b = 3`) in `[4, 3]_2` (`lem3_literal_counterexample`, where also
  `rank G_3(c) = 2 < 3`, refuting `\cite[Lemma 16]{BUG}`).
* Proposition 30 (, L1077–1079) claims `dim(C_{\overline{I_b(c)}}) = b` for any
  minimum-$b$-symbol-weight codeword `c`, whereas in general only `b ≤ dim` holds; the `[15, 8]_2`
  cyclic code with `g(X) = 1 + X + X^2 + X^5 + X^6 + X^7` and `b = 3` has `d_3(C) = w_3(c) = 10`
  and `4 ≤ dim(C_{\overline{I_3(c)}})` (`prop1_literal_counterexample`).
-/

public section

namespace Papers.arxiv_2203_11567

open Finset Polynomial

/-! ### Cyclic-shift powers and triangular shift independence -/

section ShiftIndependence

private lemma cyclicShiftPerm_pow_apply_val {n : ℕ} [NeZero n] (k : ℕ) (i : Fin n) :
    (((TauCeti.cyclicShiftPerm n) ^ k) i : ℕ) = ((i : ℕ) + k) % n := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt i.2]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, TauCeti.cyclicShiftPerm_apply_val, ih, Nat.mod_add_mod,
      Nat.add_assoc]

private lemma cyclicShiftPerm_symm_pow_apply_val_of_le {n : ℕ} [NeZero n] {k : ℕ} {i : Fin n}
    (hk : k ≤ i.1) :
    (((TauCeti.cyclicShiftPerm n).symm ^ k) i : ℕ) = i.1 - k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k ≤ i.1 := Nat.le_of_succ_le hk
    have hj_pos : 1 ≤ (((TauCeti.cyclicShiftPerm n).symm ^ k) i : ℕ) := by
      rw [ih hk']; omega
    have hj_lt : (((TauCeti.cyclicShiftPerm n).symm ^ k) i : ℕ) < n :=
      (((TauCeti.cyclicShiftPerm n).symm ^ k) i).2
    rw [pow_succ', Equiv.Perm.mul_apply, TauCeti.cyclicShiftPerm_symm_apply_val, ih hk']
    have hrew : i.1 - k + (n - 1) = (i.1 - (k + 1)) + n := by omega
    rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma cyclicShift_pow_apply {R : Type*} [Semiring R] {n : ℕ} (k : ℕ) (v : Fin n → R)
    (i : Fin n) :
    ((TauCeti.cyclicShift R n ^ k) v) i = v (((TauCeti.cyclicShiftPerm n).symm ^ k) i) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, TauCeti.cyclicShift_apply, ih, ← Equiv.Perm.mul_apply,
      ← pow_succ]

private lemma cyclicShiftEquiv_pow_eq_cyclicShift_pow {R : Type*} [Semiring R] {n : ℕ} (k : ℕ)
    (v : Fin n → R) :
    ((TauCeti.cyclicShiftEquiv R n ^ k) v) = (TauCeti.cyclicShift R n ^ k) v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih]
    rfl

private lemma cyclicShiftEquiv_symm_pow_apply {R : Type*} [Semiring R] {n : ℕ} (k : ℕ)
    (v : Fin n → R) (i : Fin n) :
    (((TauCeti.cyclicShiftEquiv R n).symm ^ k) v) i =
      v (((TauCeti.cyclicShiftPerm n) ^ k) i) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, TauCeti.cyclicShiftEquiv_symm_apply, ih,
      ← Equiv.Perm.mul_apply, ← pow_succ]

private lemma cyclicShiftEquiv_pow_symm_pow {R : Type*} [Semiring R] {n : ℕ} (r : ℕ)
    (v : Fin n → R) :
    ((TauCeti.cyclicShiftEquiv R n ^ r) (((TauCeti.cyclicShiftEquiv R n).symm ^ r) v)) = v := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [pow_succ, mul_apply_eq_comp, pow_succ', mul_apply_eq_comp,
      LinearEquiv.apply_symm_apply, ih]

private lemma mem_linearCode_pow_cyclicShift {R : Type*} [Semiring R] {n : ℕ}
    {C : TauCeti.LinearCode R (Fin n)} (hcyc : TauCeti.IsCyclicCode C) {c : Fin n → R}
    (hc : c ∈ C) (k : ℕ) :
    (TauCeti.cyclicShift R n ^ k) c ∈ C := by
  induction k with
  | zero => simpa using hc
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact hcyc _ ih

private lemma bSymbolWeight_eq_card_of_le {b n : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    {c : Fin n → α} (hc0 : c ≠ 0) (hnb : n ≤ b) :
    TauCeti.bSymbolWeight b c = n := by
  obtain ⟨m, hm⟩ := Function.ne_iff.mp hc0
  have hn : NeZero n := ⟨Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) m.2)⟩
  have hfull : ∀ i : Fin n, TauCeti.bSymbolRead b n c i ≠ 0 := by
    intro i hzero
    let d : ℕ := (m.1 + (n - i.1)) % n
    have hd_lt_n : d < n := Nat.mod_lt _ (NeZero.pos n)
    have hd_lt_b : d < b := hd_lt_n.trans_le hnb
    have hcoord := congrFun hzero ⟨d, hd_lt_b⟩
    rw [TauCeti.bSymbolRead_apply, Pi.zero_apply] at hcoord
    have hidx : ((TauCeti.cyclicShiftPerm n) ^ d) i = m := by
      refine Fin.ext ?_
      rw [cyclicShiftPerm_pow_apply_val, Nat.add_mod_mod]
      have hrew : i.1 + (m.1 + (n - i.1)) = m.1 + n := by omega
      rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt m.2]
    rw [hidx] at hcoord
    exact hm hcoord
  have hfilt : (Finset.univ.filter fun i : Fin n ↦ TauCeti.bSymbolRead b n c i ≠ 0) =
      Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun i ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hfull i⟩
  rw [TauCeti.bSymbolWeight_def, hammingNorm, hfilt, Finset.card_univ, Fintype.card_fin]

private lemma exists_shifted_zero_window {Fq : Type*} [Field Fq] [DecidableEq Fq]
    {n b : ℕ} (hb : 1 ≤ b) {c : Fin n → Fq} (hc0 : c ≠ 0)
    (hwt : TauCeti.bSymbolWeight b c < n) :
    b < n ∧ ∃ r : ℕ,
      let c' := ((TauCeti.cyclicShiftEquiv Fq n).symm ^ r) c
      c' ⟨0, by omega⟩ ≠ 0 ∧
        ∀ j : ℕ, 1 ≤ j → j ≤ b → ∀ hj : j < n, c' ⟨j, hj⟩ = 0 := by
  classical
  have hn_pos : 0 < n := by omega
  have hn : NeZero n := ⟨hn_pos.ne'⟩
  have hbn : b < n := by
    by_contra hle
    exact hwt.ne (bSymbolWeight_eq_card_of_le hc0 (Nat.le_of_not_gt hle))
  refine ⟨hbn, ?_⟩
  have hlt_card : (Finset.univ.filter fun i : Fin n ↦ TauCeti.bSymbolRead b n c i ≠ 0).card <
      (Finset.univ : Finset (Fin n)).card := by
    simpa only [TauCeti.bSymbolWeight_def, hammingNorm, Finset.card_univ, Fintype.card_fin]
      using hwt
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_card
  have hi₀_zero : TauCeti.bSymbolRead b n c i₀ = 0 := by
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] using hi₀
  have hwin : ∀ j : Fin b, c (((TauCeti.cyclicShiftPerm n) ^ j.1) i₀) = 0 := fun j ↦ by
    have hj := congrFun hi₀_zero j
    simpa only [TauCeti.bSymbolRead_apply, Pi.zero_apply] using hj
  obtain ⟨m, hm⟩ := Function.ne_iff.mp hc0
  have hex_k : ∃ k : ℕ, 0 < k ∧ c (((TauCeti.cyclicShiftPerm n).symm ^ k) i₀) ≠ 0 := by
    let t : ℕ := (i₀.1 + (n - m.1)) % n
    have hpow_m : ((TauCeti.cyclicShiftPerm n) ^ t) m = i₀ := by
      refine Fin.ext ?_
      rw [cyclicShiftPerm_pow_apply_val, Nat.add_mod_mod]
      have hrew : m.1 + (i₀.1 + (n - m.1)) = i₀.1 + n := by omega
      rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt i₀.2]
    have hsymm_i0 : ((TauCeti.cyclicShiftPerm n).symm ^ t) i₀ = m := by
      have hid : ∀ s : ℕ, ∀ x : Fin n,
          ((TauCeti.cyclicShiftPerm n).symm ^ s) (((TauCeti.cyclicShiftPerm n) ^ s) x) = x := by
        intro s x
        induction s with
        | zero => rfl
        | succ s ih =>
          rw [pow_succ, Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply,
            Equiv.symm_apply_apply, ih]
      rw [← hpow_m, hid]
    have ht_pos : 0 < t := by
      by_contra h0
      have ht0 : t = 0 := by omega
      rw [ht0, pow_zero, Equiv.Perm.one_apply] at hsymm_i0
      have hi00 := hwin ⟨0, hb⟩
      rw [pow_zero, Equiv.Perm.one_apply, hsymm_i0] at hi00
      exact hm hi00
    exact ⟨t, ht_pos, hsymm_i0 ▸ hm⟩
  let k : ℕ := Nat.find hex_k
  have hk_spec : 0 < k ∧ c (((TauCeti.cyclicShiftPerm n).symm ^ k) i₀) ≠ 0 :=
    Nat.find_spec hex_k
  have hk_min : ∀ k' : ℕ, k' < k → c (((TauCeti.cyclicShiftPerm n).symm ^ k') i₀) = 0 := by
    intro k' hk'
    rcases Nat.eq_zero_or_pos k' with rfl | hk'_pos
    · simpa using hwin ⟨0, hb⟩
    · by_contra hne
      exact Nat.find_min hex_k hk' ⟨hk'_pos, hne⟩
  let p : Fin n := ((TauCeti.cyclicShiftPerm n).symm ^ k) i₀
  refine ⟨p.1, ?_, ?_⟩
  · rw [cyclicShiftEquiv_symm_pow_apply]
    have hp0 : ((TauCeti.cyclicShiftPerm n) ^ p.1) ⟨0, hn_pos⟩ = p := by
      refine Fin.ext ?_
      rw [cyclicShiftPerm_pow_apply_val]
      change (0 + p.1) % n = p.1
      rw [zero_add, Nat.mod_eq_of_lt p.2]
    rw [hp0]
    exact hk_spec.2
  · intro j hj1 hjb hj_lt
    rw [cyclicShiftEquiv_symm_pow_apply]
    have hidx : ((TauCeti.cyclicShiftPerm n) ^ p.1) ⟨j, hj_lt⟩ =
        ((TauCeti.cyclicShiftPerm n) ^ j) p := by
      refine Fin.ext ?_
      rw [cyclicShiftPerm_pow_apply_val, cyclicShiftPerm_pow_apply_val]
      change (j + p.1) % n = (p.1 + j) % n
      rw [Nat.add_comm]
    rw [hidx]
    have hperm_cancel : ∀ a : ℕ, ∀ x : Fin n,
        ((TauCeti.cyclicShiftPerm n) ^ a) (((TauCeti.cyclicShiftPerm n).symm ^ a) x) = x := by
      intro a x
      induction a with
      | zero => rfl
      | succ a ih =>
        rw [pow_succ, Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply,
          Equiv.apply_symm_apply, ih]
    by_cases hjk : j ≤ k
    · have hperm_sub : ((TauCeti.cyclicShiftPerm n) ^ j) p =
          ((TauCeti.cyclicShiftPerm n).symm ^ (k - j)) i₀ := by
        dsimp [p]
        have hk_eq : k = j + (k - j) := by omega
        conv_lhs => rw [hk_eq, pow_add, Equiv.Perm.mul_apply]
        exact hperm_cancel j _
      rw [hperm_sub]
      exact hk_min (k - j) (by omega)
    · have hperm_gt : ((TauCeti.cyclicShiftPerm n) ^ j) p =
          ((TauCeti.cyclicShiftPerm n) ^ (j - k)) i₀ := by
        dsimp [p]
        have hj_eq : j = (j - k) + k := by omega
        conv_lhs => rw [hj_eq, pow_add, Equiv.Perm.mul_apply]
        rw [hperm_cancel k i₀]
      rw [hperm_gt]
      exact hwin ⟨j - k, by omega⟩

private lemma linearIndependent_cyclicShift_succ_of_bSymbolWeight_lt {Fq : Type*} [Field Fq]
    [DecidableEq Fq] {n b : ℕ} (hb : 1 ≤ b) {c : Fin n → Fq} (hc0 : c ≠ 0)
    (hwt : TauCeti.bSymbolWeight b c < n) :
    b < n ∧
      LinearIndependent Fq (fun j : Fin (b + 1) ↦ (TauCeti.cyclicShift Fq n ^ j.1) c) := by
  classical
  obtain ⟨hbn, r, hc'_0, hc'_van⟩ := exists_shifted_zero_window hb hc0 hwt
  have hn_pos : 0 < n := by omega
  have hn : NeZero n := ⟨hn_pos.ne'⟩
  let c' : Fin n → Fq := ((TauCeti.cyclicShiftEquiv Fq n).symm ^ r) c
  have hli' : LinearIndependent Fq
      (fun j : Fin (b + 1) ↦ (TauCeti.cyclicShift Fq n ^ j.1) c') := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    by_contra hne
    push Not at hne
    let S : Finset (Fin (b + 1)) := Finset.univ.filter fun s ↦ a s ≠ 0
    have hS_ne : S.Nonempty := by
      obtain ⟨s, hs⟩ := hne
      exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩⟩
    let s₀ : Fin (b + 1) := S.max' hS_ne
    have hs₀_ne : a s₀ ≠ 0 := (Finset.mem_filter.mp (S.max'_mem hS_ne)).2
    let t₀ : Fin n := ⟨s₀.1, by omega⟩
    have hcoord := congrFun ha t₀
    rw [Finset.sum_apply, Pi.zero_apply] at hcoord
    have hsum_single : (∑ s : Fin (b + 1), (a s • (TauCeti.cyclicShift Fq n ^ s.1) c') t₀) =
        a s₀ * c' ⟨0, hn_pos⟩ := by
      rw [Finset.sum_eq_single s₀]
      · rw [Pi.smul_apply, smul_eq_mul, cyclicShift_pow_apply]
        have hidx0 : ((TauCeti.cyclicShiftPerm n).symm ^ s₀.1) t₀ = ⟨0, hn_pos⟩ := by
          refine Fin.ext ?_
          have hle : s₀.1 ≤ t₀.1 := le_refl s₀.1
          rw [cyclicShiftPerm_symm_pow_apply_val_of_le hle]
          change t₀.1 - s₀.1 = 0
          dsimp [t₀]; omega
        rw [hidx0]
      · intro s _ hs_ne
        rw [Pi.smul_apply, smul_eq_mul]
        rcases lt_trichotomy s s₀ with hlt | rfl | hgt
        · rw [cyclicShift_pow_apply]
          have hsub_le : s.1 ≤ t₀.1 := by dsimp [t₀]; omega
          have hidx_sub : ((TauCeti.cyclicShiftPerm n).symm ^ s.1) t₀ =
              ⟨s₀.1 - s.1, by omega⟩ :=
            Fin.ext (cyclicShiftPerm_symm_pow_apply_val_of_le hsub_le)
          rw [hidx_sub]
          dsimp only [c']
          rw [hc'_van (s₀.1 - s.1) (by omega) (by omega) (by omega), mul_zero]
        · exact absurd rfl hs_ne
        · have hs_not : s ∉ S := fun hmem ↦ (not_lt_of_ge (S.le_max' s hmem)) hgt
          have has0 : a s = 0 := by
            simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] using hs_not
          rw [has0, zero_mul]
      · intro hmem
        exact absurd (Finset.mem_univ s₀) hmem
    rw [hsum_single] at hcoord
    change a s₀ * c' ⟨0, hn_pos⟩ = 0 at hcoord
    exact (mul_ne_zero hs₀_ne hc'_0) hcoord
  refine ⟨hbn, ?_⟩
  let e : (Fin n → Fq) ≃ₗ[Fq] (Fin n → Fq) := (TauCeti.cyclicShiftEquiv Fq n) ^ r
  have hpow_comm : ∀ (j r : ℕ) (v : Fin n → Fq),
      ((TauCeti.cyclicShiftEquiv Fq n ^ j) ((TauCeti.cyclicShiftEquiv Fq n ^ r) v)) =
        ((TauCeti.cyclicShiftEquiv Fq n ^ r) ((TauCeti.cyclicShiftEquiv Fq n ^ j) v)) := by
    intro j r v
    change ((TauCeti.cyclicShiftEquiv Fq n ^ j * TauCeti.cyclicShiftEquiv Fq n ^ r) v) =
      ((TauCeti.cyclicShiftEquiv Fq n ^ r * TauCeti.cyclicShiftEquiv Fq n ^ j) v)
    rw [← pow_add, ← pow_add, add_comm]
  have he_eq : ∀ j : Fin (b + 1),
      (TauCeti.cyclicShift Fq n ^ j.1) c = e ((TauCeti.cyclicShift Fq n ^ j.1) c') := by
    intro j
    have hc_rec : c = e c' := (cyclicShiftEquiv_pow_symm_pow r c).symm
    rw [← cyclicShiftEquiv_pow_eq_cyclicShift_pow, ← cyclicShiftEquiv_pow_eq_cyclicShift_pow]
    conv_lhs => rw [hc_rec]
    exact hpow_comm j.1 r c'
  rw [Fintype.linearIndependent_iff] at hli' ⊢
  intro a ha
  apply hli' a
  apply e.injective
  rw [map_sum, map_zero]
  simpa only [map_smul, ← he_eq] using ha

/-- If a nonzero word `c : Fin n → Fq` has $b$-symbol weight strictly less than `n` (`1 ≤ b`), then
`b < n` and `{c, τ c, ..., τ^{b-1} c}` is `Fq`-linearly independent. -/
theorem linearIndependent_cyclicShift_of_bSymbolWeight_lt {Fq : Type*} [Field Fq] [DecidableEq Fq]
    {n b : ℕ} (hb : 1 ≤ b) {c : Fin n → Fq} (hc0 : c ≠ 0)
    (hwt : TauCeti.bSymbolWeight b c < n) :
    b < n ∧ LinearIndependent Fq (fun j : Fin b ↦ (TauCeti.cyclicShift Fq n ^ j.1) c) := by
  obtain ⟨hbn, hli⟩ := linearIndependent_cyclicShift_succ_of_bSymbolWeight_lt hb hc0 hwt
  exact ⟨hbn, hli.comp Fin.castSucc (Fin.castSucc_injective b)⟩

end ShiftIndependence

/-! ### Cyclic $b$-symbol hierarchy bounds and concrete weight example -/

section HierarchyBounds

private lemma ne_zero_card_of_ne_bot {Fq : Type*} [Field Fq] {n : ℕ}
    {C : TauCeti.LinearCode Fq (Fin n)} (hC : C ≠ ⊥) : 0 < n := by
  by_contra h0
  have hn0 : n = 0 := by omega
  subst hn0
  apply hC
  ext x
  simp only [Submodule.mem_bot]
  exact ⟨fun _ ↦ Subsingleton.elim x 0, fun hx ↦ by rw [hx]; exact C.zero_mem⟩

private lemma exists_ne_zero_mem_of_ne_bot {Fq : Type*} [Field Fq] {n : ℕ}
    {C : TauCeti.LinearCode Fq (Fin n)} (hC : C ≠ ⊥) : ∃ c ∈ C, c ≠ 0 := by
  by_contra h
  push Not at h
  apply hC
  ext x
  simp only [Submodule.mem_bot]
  exact ⟨fun hx ↦ h x hx, fun hx ↦ by rw [hx]; exact C.zero_mem⟩

private lemma exists_bSymbolWeight_eq_bSymbolMinDist {Fq : Type*} [Field Fq] [DecidableEq Fq]
    {n b : ℕ} {C : TauCeti.LinearCode Fq (Fin n)} (hC : C ≠ ⊥) :
    ∃ c ∈ C, c ≠ 0 ∧
      TauCeti.bSymbolWeight b c = TauCeti.bSymbolMinDist b (C : Set (Fin n → Fq)) := by
  obtain ⟨u, hu, hu0⟩ := exists_ne_zero_mem_of_ne_bot hC
  have hnt : (C : Set (Fin n → Fq)).Nontrivial := ⟨u, hu, 0, C.zero_mem, hu0⟩
  obtain ⟨x, hx, y, hy, hxy, hdist⟩ := TauCeti.exists_bSymbolDist_eq_bSymbolMinDist (b := b) hnt
  refine ⟨x - y, C.sub_mem hx hy, sub_ne_zero.mpr hxy, ?_⟩
  rw [← TauCeti.bSymbolDist_eq_bSymbolWeight_sub, hdist]

/-- **Theorem 1 (, part 1)**: for a nonzero cyclic code `C ≤ (Fin n → Fq)` of
dimension `K ≤ b`, every nonzero codeword has full $b$-symbol weight `n` and `d_b(C) = n`. -/
theorem bSymbolMinDist_eq_card_of_finrank_le {Fq : Type*} [Field Fq] [DecidableEq Fq]
    {n b : ℕ} {C : TauCeti.LinearCode Fq (Fin n)} (hC : C ≠ ⊥) (hcyc : TauCeti.IsCyclicCode C)
    (hb : Module.finrank Fq C ≤ b) :
    TauCeti.bSymbolMinDist b (C : Set (Fin n → Fq)) = n := by
  have hwt_all : ∀ c ∈ C, c ≠ 0 → TauCeti.bSymbolWeight b c = n := by
    intro c hc hc0
    by_contra hne
    have hlt : TauCeti.bSymbolWeight b c < n := lt_of_le_of_ne (TauCeti.bSymbolWeight_le b c) hne
    have _ : Nontrivial C := Submodule.nontrivial_iff_ne_bot.mpr hC
    have hK_pos : 1 ≤ Module.finrank Fq C := Module.finrank_pos
    have hb1 : 1 ≤ b := hK_pos.trans hb
    obtain ⟨_, hli⟩ := linearIndependent_cyclicShift_succ_of_bSymbolWeight_lt hb1 hc0 hlt
    let D : TauCeti.LinearCode Fq (Fin n) :=
      Submodule.span Fq (Set.range fun j : Fin (b + 1) ↦ (TauCeti.cyclicShift Fq n ^ j.1) c)
    have hDC : D ≤ C := Submodule.span_le.mpr fun x ⟨j, hj⟩ ↦ by
      rw [← hj]
      exact mem_linearCode_pow_cyclicShift hcyc hc j.1
    have hdimD : Module.finrank Fq D = b + 1 := by
      simpa only [Fintype.card_fin] using finrank_span_eq_card hli
    have hle := Submodule.finrank_mono hDC
    omega
  obtain ⟨c, hc, hc0, hwc⟩ := exists_bSymbolWeight_eq_bSymbolMinDist (b := b) hC
  rw [← hwc, hwt_all c hc hc0]

/-- **Theorem 1 (, part 2)**: for a nonzero cyclic code `C ≤ (Fin n → Fq)`, if
`b = 1` or `b = Module.finrank Fq C`, then `d_b(C) = dd_b(C)`. -/
theorem bSymbolMinDist_eq_generalizedHammingWeight_one_or_finrank {Fq : Type*} [Field Fq]
    [DecidableEq Fq] {n b : ℕ} {C : TauCeti.LinearCode Fq (Fin n)} (hC : C ≠ ⊥)
    (hcyc : TauCeti.IsCyclicCode C) (hb : b = 1 ∨ b = Module.finrank Fq C) :
    TauCeti.bSymbolMinDist b (C : Set (Fin n → Fq)) = TauCeti.generalizedHammingWeight C b := by
  rcases hb with rfl | rfl
  · rw [TauCeti.bSymbolMinDist_one_eq_hammingMinDist,
      TauCeti.generalizedHammingWeight_one_eq_hammingMinDist hC]
  · rw [bSymbolMinDist_eq_card_of_finrank_le hC hcyc le_rfl]
    have hsupp : TauCeti.subcodeSupport C = Set.univ := by
      refine Set.eq_univ_iff_forall.mpr fun i ↦ ?_
      rw [TauCeti.mem_subcodeSupport]
      obtain ⟨c, hc, hc0⟩ := exists_ne_zero_mem_of_ne_bot hC
      obtain ⟨m, hm⟩ := Function.ne_iff.mp hc0
      have hn : NeZero n := ⟨(ne_zero_card_of_ne_bot hC).ne'⟩
      let k : ℕ := (i.1 + (n - m.1)) % n
      refine ⟨(TauCeti.cyclicShift Fq n ^ k) c, mem_linearCode_pow_cyclicShift hcyc hc k, ?_⟩
      rw [cyclicShift_pow_apply]
      have hidx : ((TauCeti.cyclicShiftPerm n).symm ^ k) i = m := by
        have hid : ∀ s : ℕ, ∀ x : Fin n,
            ((TauCeti.cyclicShiftPerm n).symm ^ s) (((TauCeti.cyclicShiftPerm n) ^ s) x) =
              x := by
          intro s x
          induction s with
          | zero => rfl
          | succ s ih =>
            rw [pow_succ, Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply,
              Equiv.symm_apply_apply, ih]
        have hpow : ((TauCeti.cyclicShiftPerm n) ^ k) m = i := by
          refine Fin.ext ?_
          rw [cyclicShiftPerm_pow_apply_val, Nat.add_mod_mod]
          have hrew : m.1 + (i.1 + (n - m.1)) = i.1 + n := by omega
          rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
        rw [← hpow, hid]
      rw [hidx]
      exact hm
    have hghw := (TauCeti.generalizedHammingWeight_finrank_eq_card_iff C).mpr hsupp
    simpa only [Fintype.card_fin] using hghw.symm

private lemma subcodeSupport_span_cyclicShift {Fq : Type*} [Field Fq] [DecidableEq Fq]
    {n b : ℕ} (c : Fin n → Fq) :
    TauCeti.subcodeSupport
        (Submodule.span Fq (Set.range fun j : Fin b ↦ (TauCeti.cyclicShift Fq n ^ j.1) c)) =
      (bSymbolSupport b c : Set (Fin n)) := by
  ext i
  rw [TauCeti.mem_subcodeSupport, Finset.mem_coe, mem_bSymbolSupport_iff_cyclicShift]
  constructor
  · rintro ⟨x, hxD, hxi⟩
    obtain ⟨u, hu⟩ := (Submodule.mem_span_range_iff_exists_fun Fq).mp hxD
    by_contra hnone
    push Not at hnone
    apply hxi
    rw [← hu, Finset.sum_apply]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [Pi.smul_apply, smul_eq_mul, hnone j, mul_zero]
  · rintro ⟨j, hj⟩
    exact ⟨(TauCeti.cyclicShift Fq n ^ j.1) c, Submodule.subset_span ⟨j, rfl⟩, hj⟩

/-- **Theorem 2**: for any cyclic code `C ≤ (Fin n → Fq)` and any `b : ℕ`,
`dd_b(C) ≤ d_b(C)`. -/
theorem generalizedHammingWeight_le_bSymbolMinDist {Fq : Type*} [Field Fq] [DecidableEq Fq]
    {n : ℕ} (b : ℕ) {C : TauCeti.LinearCode Fq (Fin n)} (hcyc : TauCeti.IsCyclicCode C) :
    TauCeti.generalizedHammingWeight C b ≤ TauCeti.bSymbolMinDist b (C : Set (Fin n → Fq)) := by
  rcases Nat.eq_zero_or_pos b with rfl | hb1
  · simp [TauCeti.generalizedHammingWeight_zero]
  by_cases hbK : b ≤ Module.finrank Fq C
  · have hC : C ≠ ⊥ := by
      intro hbot
      subst hbot
      simp at hbK
      omega
    by_cases hfull : TauCeti.bSymbolMinDist b (C : Set (Fin n → Fq)) = n
    · rw [hfull]
      simpa only [Fintype.card_fin] using TauCeti.generalizedHammingWeight_le_card C hbK
    · have hlt : TauCeti.bSymbolMinDist b (C : Set (Fin n → Fq)) < n :=
        lt_of_le_of_ne (TauCeti.bSymbolMinDist_le_card b _) hfull
      obtain ⟨c, hc, hc0, hwc⟩ := exists_bSymbolWeight_eq_bSymbolMinDist (b := b) hC
      have hwt_lt : TauCeti.bSymbolWeight b c < n := hwc.symm ▸ hlt
      obtain ⟨_, hli⟩ := linearIndependent_cyclicShift_of_bSymbolWeight_lt hb1 hc0 hwt_lt
      let D : TauCeti.LinearCode Fq (Fin n) :=
        Submodule.span Fq (Set.range fun j : Fin b ↦ (TauCeti.cyclicShift Fq n ^ j.1) c)
      have hDC : D ≤ C := Submodule.span_le.mpr fun x ⟨j, hj⟩ ↦ by
        rw [← hj]
        exact mem_linearCode_pow_cyclicShift hcyc hc j.1
      have hdimD : Module.finrank Fq D = b := by
        simpa only [Fintype.card_fin] using finrank_span_eq_card hli
      calc
        TauCeti.generalizedHammingWeight C b ≤ (TauCeti.subcodeSupport D).ncard :=
          TauCeti.generalizedHammingWeight_le_ncard_subcodeSupport hDC hdimD
        _ = ((bSymbolSupport b c : Set (Fin n))).ncard := by
          rw [subcodeSupport_span_cyclicShift]
        _ = (bSymbolSupport b c).card := Set.ncard_coe_finset _
        _ = TauCeti.bSymbolWeight b c := card_bSymbolSupport_eq_bSymbolWeight b c
        _ = TauCeti.bSymbolMinDist b (C : Set (Fin n → Fq)) := hwc
  · have hempty : {w : ℕ | ∃ D : TauCeti.LinearCode Fq (Fin n),
        D ≤ C ∧ Module.finrank Fq D = b ∧ (TauCeti.subcodeSupport D).ncard = w} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun _ ⟨D, hDC, hdimD, _⟩ ↦ ?_
      have hle := Submodule.finrank_mono hDC
      omega
    rw [TauCeti.generalizedHammingWeight_def, hempty, Nat.sInf_empty]
    exact Nat.zero_le _

/-- **Example (`main.tex:224-240`)**: for nonzero `a, b, c : α`, the length-14 vector
`x = ![0, 0, a, 0, 0, 0, b, 0, 0, 0, 0, c, 0, a]` has `w_1 x = 4`, `w_2 x = 8`, `w_3 x = 11`,
`w_4 x = 13`, and `w_k x = 14` for all `k ≥ 5`. -/
theorem bSymbolWeight_example_fourteen {α : Type*} [Zero α] [DecidableEq α] (a b c : α)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    let x : Fin 14 → α := ![0, 0, a, 0, 0, 0, b, 0, 0, 0, 0, c, 0, a]
    TauCeti.bSymbolWeight 1 x = 4 ∧
      TauCeti.bSymbolWeight 2 x = 8 ∧
      TauCeti.bSymbolWeight 3 x = 11 ∧
      TauCeti.bSymbolWeight 4 x = 13 ∧
      ∀ k : ℕ, 5 ≤ k → TauCeti.bSymbolWeight k x = 14 := by
  intro x
  let S : Finset (Fin 14) := {2, 6, 11, 13}
  have hx_supp : ∀ i : Fin 14, x i ≠ 0 ↔ i ∈ S := by
    intro i
    fin_cases i <;> simp [x, S, ha, hb, hc]
  have hwt_eq : ∀ k : ℕ, TauCeti.bSymbolWeight k x =
      (Finset.univ.filter fun i : Fin 14 ↦
        ∃ j : Fin k, ((TauCeti.cyclicShiftPerm 14) ^ j.1) i ∈ S).card := by
    intro k
    rw [TauCeti.bSymbolWeight_def, hammingNorm]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Function.ne_iff,
      TauCeti.bSymbolRead_apply, Pi.zero_apply, hx_supp]
  have h1 : (Finset.univ.filter fun i : Fin 14 ↦
      ∃ j : Fin 1, ((TauCeti.cyclicShiftPerm 14) ^ j.1) i ∈ S).card = 4 := by decide
  have h2 : (Finset.univ.filter fun i : Fin 14 ↦
      ∃ j : Fin 2, ((TauCeti.cyclicShiftPerm 14) ^ j.1) i ∈ S).card = 8 := by decide
  have h3 : (Finset.univ.filter fun i : Fin 14 ↦
      ∃ j : Fin 3, ((TauCeti.cyclicShiftPerm 14) ^ j.1) i ∈ S).card = 11 := by decide
  have h4 : (Finset.univ.filter fun i : Fin 14 ↦
      ∃ j : Fin 4, ((TauCeti.cyclicShiftPerm 14) ^ j.1) i ∈ S).card = 13 := by decide
  have h5 : ∀ i : Fin 14,
      ∃ j : Fin 5, ((TauCeti.cyclicShiftPerm 14) ^ j.1) i ∈ S := by decide
  refine ⟨(hwt_eq 1).trans h1, (hwt_eq 2).trans h2, (hwt_eq 3).trans h3, (hwt_eq 4).trans h4,
    fun k hk ↦ ?_⟩
  rw [hwt_eq k]
  have huniv : (Finset.univ.filter fun i : Fin 14 ↦
      ∃ j : Fin k, ((TauCeti.cyclicShiftPerm 14) ^ j.1) i ∈ S) = Finset.univ := by
    refine Finset.eq_univ_iff_forall.mpr fun i ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
    obtain ⟨j, hj⟩ := h5 i
    exact ⟨⟨j.1, by omega⟩, hj⟩
  rw [huniv, Finset.card_univ, Fintype.card_fin]

end HierarchyBounds

/-! ### Linear-combination weight identity and Lemma 7 counterexample -/

section LinearCombinationIdentity

/-- The finite set of codewords in `Submodule.span Fq {c, τ c, ..., τ^{b-1} c}`, realized as the
computable image of all `b`-tuple linear combinations over `Fq`. -/
def cyclicShiftSpanFinset (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq Fq]
    {n : ℕ} (b : ℕ) (c : Fin n → Fq) : Finset (Fin n → Fq) :=
  Finset.univ.image fun u : Fin b → Fq ↦ ∑ j : Fin b, u j • (TauCeti.cyclicShift Fq n ^ j.1) c

/-- Definitional expansion of `cyclicShiftSpanFinset`. -/
theorem cyclicShiftSpanFinset_def (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq Fq]
    {n : ℕ} (b : ℕ) (c : Fin n → Fq) :
    cyclicShiftSpanFinset Fq b c =
      Finset.univ.image fun u : Fin b → Fq ↦
        ∑ j : Fin b, u j • (TauCeti.cyclicShift Fq n ^ j.1) c := by rfl

/-- Membership in `cyclicShiftSpanFinset Fq b c` coincides with membership in the linear span of
`{c, τ c, ..., τ^{b-1} c}`. -/
@[simp, grind =]
theorem mem_cyclicShiftSpanFinset {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    {n b : ℕ} {c x : Fin n → Fq} :
    x ∈ cyclicShiftSpanFinset Fq b c ↔
      x ∈ Submodule.span Fq (Set.range fun j : Fin b ↦ (TauCeti.cyclicShift Fq n ^ j.1) c) := by
  rw [cyclicShiftSpanFinset_def, Finset.mem_image, Submodule.mem_span_range_iff_exists_fun]
  exact ⟨fun ⟨u, _, hu⟩ ↦ ⟨u, hu⟩, fun ⟨u, hu⟩ ↦ ⟨u, Finset.mem_univ u, hu⟩⟩

/-- Set coercion of `cyclicShiftSpanFinset Fq b c` equals `Submodule.span Fq (Set.range ...)`. -/
theorem coe_cyclicShiftSpanFinset {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    {n : ℕ} (b : ℕ) (c : Fin n → Fq) :
    (cyclicShiftSpanFinset Fq b c : Set (Fin n → Fq)) =
      (Submodule.span Fq (Set.range fun j : Fin b ↦ (TauCeti.cyclicShift Fq n ^ j.1) c) :
        Set (Fin n → Fq)) := by
  ext x
  exact mem_cyclicShiftSpanFinset

/-- **Unconditional tuple-combination identity** (powers the repair of Lemma 7, ):
for any `c : Fin n → Fq` and `1 ≤ b`,
`q^(b - 1) * (q - 1) * w_b(c) = ∑ u : Fin b → Fq, w_1(∑ j, u_j • τ^j c)`. -/
theorem card_mul_bSymbolWeight_eq_sum_hammingNorm_comb {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] {n b : ℕ} (hb : 1 ≤ b) (c : Fin n → Fq) :
    Fintype.card Fq ^ (b - 1) * (Fintype.card Fq - 1) * TauCeti.bSymbolWeight b c =
      ∑ u : Fin b → Fq, hammingNorm (∑ j : Fin b, u j • (TauCeti.cyclicShift Fq n ^ j.1) c) := by
  classical
  have hswap :
      (∑ u : Fin b → Fq, hammingNorm (∑ j : Fin b, u j • (TauCeti.cyclicShift Fq n ^ j.1) c)) =
        ∑ i : Fin n, ∑ u : Fin b → Fq,
          if (∑ j : Fin b, u j * (TauCeti.cyclicShift Fq n ^ j.1) c i) ≠ 0 then 1 else 0 := by
    simp_rw [hammingNorm, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hswap]
  have hfiber : ∀ i : Fin n,
      (∑ u : Fin b → Fq,
        if (∑ j : Fin b, u j * (TauCeti.cyclicShift Fq n ^ j.1) c i) ≠ 0 then 1 else 0) =
      if i ∈ bSymbolSupport b c then Fintype.card Fq ^ (b - 1) * (Fintype.card Fq - 1) else 0 := by
    intro i
    let φ : (Fin b → Fq) →ₗ[Fq] Fq :=
      { toFun := fun u ↦ ∑ j : Fin b, u j * (TauCeti.cyclicShift Fq n ^ j.1) c i
        map_add' := fun u v ↦ by simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun a u ↦ by simp [smul_eq_mul, mul_assoc, Finset.mul_sum] }
    change (∑ u : Fin b → Fq, if φ u ≠ 0 then 1 else 0) = _
    by_cases hi : i ∈ bSymbolSupport b c
    · simp only [hi, ↓reduceIte]
      obtain ⟨j₀, hj₀⟩ := mem_bSymbolSupport_iff_cyclicShift.mp hi
      have hrange : LinearMap.range φ = ⊤ := by
        refine eq_top_iff.mpr fun a _ ↦ ?_
        refine ⟨(a * ((TauCeti.cyclicShift Fq n ^ j₀.1) c i)⁻¹) • Pi.single j₀ 1, ?_⟩
        dsimp [φ]
        rw [Finset.sum_eq_single j₀]
        · simp [mul_assoc, inv_mul_cancel₀ hj₀]
        · intro j _ hne
          simp [Pi.single_eq_of_ne hne]
        · intro hmem
          exact absurd (Finset.mem_univ j₀) hmem
      have hker_dim : Module.finrank Fq (LinearMap.ker φ) = b - 1 := by
        have hrn := φ.finrank_range_add_finrank_ker
        rw [hrange, finrank_top, Module.finrank_self, Module.finrank_fintype_fun_eq_card,
          Fintype.card_fin] at hrn
        omega
      have hker_card : Fintype.card (LinearMap.ker φ) = Fintype.card Fq ^ (b - 1) := by
        have hnc := Module.natCard_eq_pow_finrank (K := Fq) (V := LinearMap.ker φ)
        rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hker_dim] at hnc
      have hfilt_eq : (Finset.univ.filter fun u : Fin b → Fq ↦ φ u = 0).card =
          Fintype.card Fq ^ (b - 1) := by
        have hbij : (Finset.univ.filter fun u : Fin b → Fq ↦ φ u = 0).card =
            Fintype.card (LinearMap.ker φ) := by
          rw [← Fintype.card_subtype]
          refine Fintype.card_congr ?_
          exact
            { toFun := fun ⟨u, hu⟩ ↦ ⟨u, LinearMap.mem_ker.mpr hu⟩
              invFun := fun ⟨u, hu⟩ ↦ ⟨u, LinearMap.mem_ker.mp hu⟩
              left_inv := fun ⟨_, _⟩ ↦ rfl
              right_inv := fun ⟨_, _⟩ ↦ rfl }
        rw [hbij, hker_card]
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin b → Fq))) (fun u ↦ φ u = 0)
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hfilt_eq] at hpart
      have hne_card : (∑ u : Fin b → Fq, if φ u ≠ 0 then 1 else 0) =
          (Finset.univ.filter fun u : Fin b → Fq ↦ ¬ φ u = 0).card := by
        rw [Finset.card_filter]
      have hpow_b : Fintype.card Fq ^ b = Fintype.card Fq ^ (b - 1) * Fintype.card Fq := by
        conv_lhs => rw [show b = (b - 1) + 1 by omega, pow_succ]
      have hq1 : 1 ≤ Fintype.card Fq := Fintype.card_pos
      have hdiff : Fintype.card Fq ^ (b - 1) * Fintype.card Fq - Fintype.card Fq ^ (b - 1) =
          Fintype.card Fq ^ (b - 1) * (Fintype.card Fq - 1) := by
        rw [Nat.mul_sub_left_distrib, mul_one]
      omega
    · simp only [hi, ↓reduceIte]
      have hzero : ∀ j : Fin b, (TauCeti.cyclicShift Fq n ^ j.1) c i = 0 := by
        by_contra h
        push Not at h
        exact hi (mem_bSymbolSupport_iff_cyclicShift.mpr h)
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      have hφ0 : φ u = 0 := by
        dsimp [φ]
        exact Finset.sum_eq_zero fun j _ ↦ by simp [hzero j]
      simp [hφ0]
  simp_rw [hfiber]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul,
    card_bSymbolSupport_eq_bSymbolWeight, mul_comm]

/-- **Sharp repair of Lemma 7 (, cleared-denominator form)**: when `1 ≤ b` and
`{c, τ c, ..., τ^{b-1} c}` is linearly independent over `Fq`,
`q^(b - 1) * (q - 1) * w_b(c) = ∑ c' ∈ V_b(c), w_1(c')`. -/
theorem card_mul_bSymbolWeight_eq_sum_span_cyclicShift {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] {n b : ℕ} (hb : 1 ≤ b) {c : Fin n → Fq}
    (hli : LinearIndependent Fq (fun j : Fin b ↦ (TauCeti.cyclicShift Fq n ^ j.1) c)) :
    Fintype.card Fq ^ (b - 1) * (Fintype.card Fq - 1) * TauCeti.bSymbolWeight b c =
      ∑ c' ∈ cyclicShiftSpanFinset Fq b c, hammingNorm c' := by
  rw [card_mul_bSymbolWeight_eq_sum_hammingNorm_comb hb c, cyclicShiftSpanFinset_def,
    Finset.sum_image]
  intro u₁ _ u₂ _ hu
  have hsub : ∑ j : Fin b, (u₁ j - u₂ j) • (TauCeti.cyclicShift Fq n ^ j.1) c = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib, hu, sub_self]
  have hzero := (Fintype.linearIndependent_iff.mp hli) (u₁ - u₂) hsub
  ext j
  exact sub_eq_zero.mp (hzero j)

/-- **Sharp repair of Lemma 7 (, rational form)**: when `1 ≤ b` and
`{c, τ c, ..., τ^{b-1} c}` is linearly independent over `Fq`,
`w_b(c) = (∑ c' ∈ V_b(c), w_1(c')) / (q^(b - 1) * (q - 1))`. -/
theorem bSymbolWeight_eq_sum_span_cyclicShift {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] {n b : ℕ} (hb : 1 ≤ b) {c : Fin n → Fq}
    (hli : LinearIndependent Fq (fun j : Fin b ↦ (TauCeti.cyclicShift Fq n ^ j.1) c)) :
    (TauCeti.bSymbolWeight b c : ℚ) =
      (∑ c' ∈ cyclicShiftSpanFinset Fq b c, (hammingNorm c' : ℚ)) /
        ((Fintype.card Fq : ℚ) ^ (b - 1) * ((Fintype.card Fq : ℚ) - 1)) := by
  have hnat := card_mul_bSymbolWeight_eq_sum_span_cyclicShift hb hli
  have hq1 : 1 < Fintype.card Fq := Fintype.one_lt_card
  have hden_ne : (Fintype.card Fq : ℚ) ^ (b - 1) * ((Fintype.card Fq : ℚ) - 1) ≠ 0 := by
    have hq_gt : (1 : ℚ) < Fintype.card Fq := Nat.one_lt_cast.mpr hq1
    exact mul_ne_zero (pow_ne_zero _ (by linarith)) (by linarith)
  have hq : ((Fintype.card Fq ^ (b - 1) * (Fintype.card Fq - 1) * TauCeti.bSymbolWeight b c : ℕ) :
      ℚ) = ((∑ c' ∈ cyclicShiftSpanFinset Fq b c, hammingNorm c' : ℕ) : ℚ) := by
    exact_mod_cast hnat
  push_cast [Nat.cast_sub (le_of_lt hq1)] at hq
  exact eq_div_of_mul_eq hden_ne (by linarith)

/-- **Literal counterexample to Lemma 7 (, `main.tex:409-412`) and
`\cite[Lemma 16]{BUG}`**: in the `[4, 3]_2` cyclic single-parity-check code,
`c = ![1, 0, 1, 0]` has `w_3(c) = d_3(C) = 4`, yet `span{c, τ c, τ^2 c}` has dimension `2 < 3`
and Hamming-weight sum `8 ≠ 16 = 2^2 * (2 - 1) * w_3(c)` (so the lemma formula evaluates to
`2 ≠ 4`). -/
theorem lem3_literal_counterexample :
    let C : TauCeti.LinearCode (ZMod 2) (Fin 4) := TauCeti.singleParityCheckCode (ZMod 2) (Fin 4)
    let c : Fin 4 → ZMod 2 := ![1, 0, 1, 0]
    let V : TauCeti.LinearCode (ZMod 2) (Fin 4) :=
      Submodule.span (ZMod 2) (Set.range fun j : Fin 3 ↦ (TauCeti.cyclicShift (ZMod 2) 4 ^ j.1) c)
    TauCeti.IsCyclicCode C ∧
      Module.finrank (ZMod 2) C = 3 ∧
      c ∈ C ∧
      c ≠ 0 ∧
      TauCeti.bSymbolWeight 3 c = 4 ∧
      TauCeti.bSymbolMinDist 3 (C : Set (Fin 4 → ZMod 2)) = 4 ∧
      Module.finrank (ZMod 2) V = 2 ∧
      ∑ c' ∈ cyclicShiftSpanFinset (ZMod 2) 3 c, hammingNorm c' = 8 ∧
      Fintype.card (ZMod 2) ^ (3 - 1) * (Fintype.card (ZMod 2) - 1) *
          TauCeti.bSymbolWeight 3 c ≠
        ∑ c' ∈ cyclicShiftSpanFinset (ZMod 2) 3 c, hammingNorm c' ∧
      (TauCeti.bSymbolWeight 3 c : ℚ) ≠
        (∑ c' ∈ cyclicShiftSpanFinset (ZMod 2) 3 c, (hammingNorm c' : ℚ)) /
          ((Fintype.card (ZMod 2) : ℚ) ^ (3 - 1) * ((Fintype.card (ZMod 2) : ℚ) - 1)) := by
  intro C c V
  have hcyc : TauCeti.IsCyclicCode C := TauCeti.isCyclicCode_singleParityCheckCode 4
  have hdimC : Module.finrank (ZMod 2) C = 3 := by
    rw [TauCeti.finrank_singleParityCheckCode, Fintype.card_fin]
  have hcC : c ∈ C := by
    rw [TauCeti.mem_singleParityCheckCode]
    decide
  have hc0 : c ≠ 0 := by decide
  have hw3 : TauCeti.bSymbolWeight 3 c = 4 := by decide
  have hd3 : TauCeti.bSymbolMinDist 3 (C : Set (Fin 4 → ZMod 2)) = 4 := by
    have hCne : C ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hdimC
      omega
    exact bSymbolMinDist_eq_card_of_finrank_le hCne hcyc (by omega)
  have hcs : TauCeti.cyclicShift (ZMod 2) 4 c = ![0, 1, 0, 1] := by
    ext i
    fin_cases i <;> decide
  have hV_eq : V = Submodule.span (ZMod 2) (Set.range ![c, TauCeti.cyclicShift (ZMod 2) 4 c]) := by
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      fin_cases j
      · exact Submodule.subset_span ⟨0, rfl⟩
      · exact Submodule.subset_span ⟨1, rfl⟩
      · have h2 : (TauCeti.cyclicShift (ZMod 2) 4 ^ 2) c = c := by
          ext i
          fin_cases i <;> decide
        change (TauCeti.cyclicShift (ZMod 2) 4 ^ 2) c ∈ _
        rw [h2]
        exact Submodule.subset_span ⟨0, rfl⟩
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      fin_cases j
      · exact Submodule.subset_span ⟨0, rfl⟩
      · exact Submodule.subset_span ⟨1, rfl⟩
  have hli2 : LinearIndependent (ZMod 2) ![c, TauCeti.cyclicShift (ZMod 2) 4 c] := by
    rw [Fintype.linearIndependent_iff]
    intro a ha j
    have ha' : a 0 • c + a 1 • ![0, 1, 0, 1] = 0 := by
      simpa [Fin.sum_univ_two, hcs] using ha
    fin_cases j
    · have h0 := congrFun ha' 0
      simpa [c] using h0
    · have h1 := congrFun ha' 1
      simpa [c] using h1
  have hdimV : Module.finrank (ZMod 2) V = 2 := by
    rw [hV_eq]
    simpa only [Fintype.card_fin] using finrank_span_eq_card hli2
  have hsum8 : ∑ c' ∈ cyclicShiftSpanFinset (ZMod 2) 3 c, hammingNorm c' = 8 := by decide
  have hne_nat : Fintype.card (ZMod 2) ^ (3 - 1) * (Fintype.card (ZMod 2) - 1) *
      TauCeti.bSymbolWeight 3 c ≠
      ∑ c' ∈ cyclicShiftSpanFinset (ZMod 2) 3 c, hammingNorm c' := by
    rw [hw3, hsum8, ZMod.card]
    omega
  have hne_rat : (TauCeti.bSymbolWeight 3 c : ℚ) ≠
      (∑ c' ∈ cyclicShiftSpanFinset (ZMod 2) 3 c, (hammingNorm c' : ℚ)) /
        ((Fintype.card (ZMod 2) : ℚ) ^ (3 - 1) * ((Fintype.card (ZMod 2) : ℚ) - 1)) := by
    have hsumQ : (∑ c' ∈ cyclicShiftSpanFinset (ZMod 2) 3 c, (hammingNorm c' : ℚ)) = 8 := by
      exact_mod_cast hsum8
    rw [hw3, hsumQ, ZMod.card]
    norm_num
  exact ⟨hcyc, hdimC, hcC, hc0, hw3, hd3, hdimV, hsum8, hne_nat, hne_rat⟩

end LinearCombinationIdentity

/-! ### Shortening by $b$-symbol support and the Griesmer bound -/

section ShorteningAndGriesmer

private lemma hammingMinDist_le_hammingMinDist_shorten {Fq ι : Type*} [Field Fq] [DecidableEq Fq]
    [Fintype ι] (C : TauCeti.LinearCode Fq ι) (S : Set ι) [Fintype S]
    (hS : TauCeti.shorten C S ≠ ⊥) :
    (C : Set (ι → Fq)).hammingMinDist ≤ (TauCeti.shorten C S : Set (S → Fq)).hammingMinDist := by
  have hadd : (TauCeti.shorten C S).toAddSubgroup ≠ ⊥ := fun h ↦
    hS (Submodule.toAddSubgroup_injective (by simpa using h))
  obtain ⟨y, hyS, hy0, hy_dist⟩ := Set.exists_hammingNorm_eq_hammingMinDist hadd
  rw [Submodule.coe_toAddSubgroup] at hy_dist
  obtain ⟨x, hxC, hx_zero, hxy⟩ := TauCeti.mem_shorten.mp (show y ∈ TauCeti.shorten C S from hyS)
  have hx0 : x ≠ 0 := by
    intro h0
    apply hy0
    ext j
    rw [← hxy j, h0]
    rfl
  have hsupp_eq : Function.support x = Subtype.val '' Function.support y := by
    ext i
    simp only [Function.mem_support, Set.mem_image, Subtype.exists, exists_and_right,
      exists_eq_right]
    constructor
    · intro hxi
      have hiS : i ∈ S := by
        by_contra hnot
        exact hxi (hx_zero i hnot)
      exact ⟨hiS, by simpa only [hxy ⟨i, hiS⟩] using hxi⟩
    · rintro ⟨hiS, hyi⟩
      simpa only [hxy ⟨i, hiS⟩] using hyi
  have hnorm_eq : hammingNorm x = hammingNorm y := by
    rw [TauCeti.hammingNorm_eq_ncard_support, TauCeti.hammingNorm_eq_ncard_support, hsupp_eq,
      Set.ncard_image_of_injective _ Subtype.val_injective]
  calc
    (C : Set (ι → Fq)).hammingMinDist ≤ hammingNorm x :=
      Set.hammingMinDist_le_hammingNorm C.zero_mem hxC hx0
    _ = hammingNorm y := hnorm_eq
    _ = (TauCeti.shorten C S : Set (S → Fq)).hammingMinDist := hy_dist

/-- **Unconditional Proposition 30 (, `main.tex:1077-1079`)**: for a cyclic code
`C ≤ (Fin n → Fq)`, `1 ≤ b ≤ K`, and `c ∈ C \ {0}` attaining `w_b(c) = d_b(C)`, shortening `C` to
`bSymbolSupport b c` yields a nonzero code of length `d_b(C)`, dimension at least `b`, and minimum
Hamming distance at least `d_H(C)`. -/
theorem shorten_bSymbolSupport_params {Fq : Type*} [Field Fq] [DecidableEq Fq] {n b : ℕ}
    {C : TauCeti.LinearCode Fq (Fin n)} (hcyc : TauCeti.IsCyclicCode C) (hb1 : 1 ≤ b)
    (hbK : b ≤ Module.finrank Fq C) {c : Fin n → Fq} (hc : c ∈ C) (hc0 : c ≠ 0)
    (hw : TauCeti.bSymbolWeight b c = TauCeti.bSymbolMinDist b (C : Set (Fin n → Fq))) :
    Fintype.card ↥(bSymbolSupport b c : Set (Fin n)) =
        TauCeti.bSymbolMinDist b (C : Set (Fin n → Fq)) ∧
      b ≤ Module.finrank Fq (TauCeti.shorten C (bSymbolSupport b c : Set (Fin n))) ∧
      TauCeti.shorten C (bSymbolSupport b c : Set (Fin n)) ≠ ⊥ ∧
      (C : Set (Fin n → Fq)).hammingMinDist ≤
        (TauCeti.shorten C (bSymbolSupport b c : Set (Fin n)) :
          Set (↥(bSymbolSupport b c : Set (Fin n)) → Fq)).hammingMinDist := by
  let S : Set (Fin n) := (bSymbolSupport b c : Set (Fin n))
  have hlen : Fintype.card ↥S = TauCeti.bSymbolMinDist b (C : Set (Fin n → Fq)) := by
    dsimp [S]
    rw [Fintype.card_coe, card_bSymbolSupport_eq_bSymbolWeight, hw]
  have hdim_ge : b ≤ Module.finrank Fq (TauCeti.shorten C S) := by
    by_cases hfull : TauCeti.bSymbolWeight b c = n
    · have hS_univ : S = Set.univ := by
        have huniv : bSymbolSupport b c = Finset.univ := Finset.eq_univ_of_card _ (by
          rw [card_bSymbolSupport_eq_bSymbolWeight, hfull, Fintype.card_fin])
        simp [S, huniv]
      rw [hS_univ, TauCeti.finrank_shorten_eq, Set.compl_univ]
      have hpi : (Submodule.pi (∅ : Set (Fin n)) fun _ ↦ (⊥ : Submodule Fq Fq)) = ⊤ := by
        ext x
        simp
      rw [hpi, inf_top_eq]
      exact hbK
    · have hlt : TauCeti.bSymbolWeight b c < n :=
        lt_of_le_of_ne (TauCeti.bSymbolWeight_le b c) hfull
      obtain ⟨_, hli⟩ := linearIndependent_cyclicShift_of_bSymbolWeight_lt hb1 hc0 hlt
      let D : TauCeti.LinearCode Fq (Fin n) :=
        Submodule.span Fq (Set.range fun j : Fin b ↦ (TauCeti.cyclicShift Fq n ^ j.1) c)
      have hDC : D ≤ C := Submodule.span_le.mpr fun x ⟨j, hj⟩ ↦ by
        rw [← hj]
        exact mem_linearCode_pow_cyclicShift hcyc hc j.1
      have hdimD : Module.finrank Fq D = b := by
        simpa only [Fintype.card_fin] using finrank_span_eq_card hli
      have hsuppD : TauCeti.subcodeSupport D ⊆ S := by
        rw [subcodeSupport_span_cyclicShift]
      exact hdimD ▸ TauCeti.finrank_le_finrank_shorten_of_subcodeSupport_subset hDC hsuppD
  have hne : TauCeti.shorten C S ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hdim_ge
    omega
  exact ⟨hlen, hdim_ge, hne, hammingMinDist_le_hammingMinDist_shorten C S hne⟩

/-- **Sharp repair of Proposition 30 (, `main.tex:1077-1079`)**: if in addition
`b = Module.finrank Fq C` or `d_b(C) < dd_{b + 1}(C)`, then
`Module.finrank Fq (TauCeti.shorten C (bSymbolSupport b c : Set (Fin n))) = b`. -/
theorem finrank_shorten_bSymbolSupport_eq {Fq : Type*} [Field Fq] [DecidableEq Fq] {n b : ℕ}
    {C : TauCeti.LinearCode Fq (Fin n)} (hcyc : TauCeti.IsCyclicCode C) (hb1 : 1 ≤ b)
    (hbK : b ≤ Module.finrank Fq C) {c : Fin n → Fq} (hc : c ∈ C) (hc0 : c ≠ 0)
    (hw : TauCeti.bSymbolWeight b c = TauCeti.bSymbolMinDist b (C : Set (Fin n → Fq)))
    (hsharp : b = Module.finrank Fq C ∨
      TauCeti.bSymbolMinDist b (C : Set (Fin n → Fq)) <
        TauCeti.generalizedHammingWeight C (b + 1)) :
    Module.finrank Fq (TauCeti.shorten C (bSymbolSupport b c : Set (Fin n))) = b := by
  have hge := (shorten_bSymbolSupport_params hcyc hb1 hbK hc hc0 hw).2.1
  rcases hsharp with rfl | hlt
  · exact le_antisymm (TauCeti.finrank_shorten_le C _) hge
  · refine le_antisymm ?_ hge
    by_contra hgt
    have hsucc :
        b + 1 ≤ Module.finrank Fq (TauCeti.shorten C (bSymbolSupport b c : Set (Fin n))) := by
      omega
    obtain ⟨D, hDC, hdimD, hsuppD⟩ :=
      TauCeti.exists_subcode_finrank_eq_and_subcodeSupport_subset C hsucc
    have hghw : TauCeti.generalizedHammingWeight C (b + 1) ≤
        TauCeti.bSymbolMinDist b (C : Set (Fin n → Fq)) := by
      calc
        TauCeti.generalizedHammingWeight C (b + 1) ≤ (TauCeti.subcodeSupport D).ncard :=
          TauCeti.generalizedHammingWeight_le_ncard_subcodeSupport hDC hdimD
        _ ≤ ((bSymbolSupport b c : Set (Fin n))).ncard := Set.ncard_le_ncard hsuppD
        _ = (bSymbolSupport b c).card := Set.ncard_coe_finset _
        _ = TauCeti.bSymbolWeight b c := card_bSymbolSupport_eq_bSymbolWeight b c
        _ = TauCeti.bSymbolMinDist b (C : Set (Fin n → Fq)) := hw
    omega

private def wordOfMask15 (m : ℕ) : Fin 15 → ZMod 2 :=
  fun i ↦ if m.testBit i.1 then 1 else 0

private def w3Loop15 (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => w3Loop15 m i +
      if m.testBit i || m.testBit ((i + 1) % 15) || m.testBit ((i + 2) % 15) then 1 else 0

private def maskLoop15 (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => maskLoop15 k j ^^^ (if k.testBit j then 231 <<< (j + 1) else 0)

private def maskOfNat15 (b0 : Bool) (k : ℕ) : ℕ :=
  (if b0 then 231 else 0) ^^^ maskLoop15 k 7

private def checkWindowTrue15 : ℕ → ℕ → Bool
  | 0, lo => 10 ≤ w3Loop15 (maskOfNat15 true lo) 15
  | d + 1, lo => checkWindowTrue15 d lo && checkWindowTrue15 d (lo + 2 ^ d)

private def checkWindowFalse15 : ℕ → ℕ → Bool
  | 0, lo => lo == 0 || 10 ≤ w3Loop15 (maskOfNat15 false lo) 15
  | d + 1, lo => checkWindowFalse15 d lo && checkWindowFalse15 d (lo + 2 ^ d)

private lemma checkWindowTrue15_spec (d lo k : ℕ)
    (h : checkWindowTrue15 d lo = true) (hlo : lo ≤ k) (hhi : k < lo + 2 ^ d) :
    10 ≤ w3Loop15 (maskOfNat15 true k) 15 := by
  induction d generalizing lo with
  | zero =>
    have hkeq : k = lo := by simp at hhi; omega
    subst hkeq
    simpa [checkWindowTrue15] using h
  | succ d ih =>
    simp only [checkWindowTrue15, Bool.and_eq_true] at h
    rw [pow_succ'] at hhi
    by_cases hmid : k < lo + 2 ^ d
    · exact ih lo h.1 hlo hmid
    · exact ih (lo + 2 ^ d) h.2 (by omega) (by omega)

private lemma checkWindowFalse15_spec (d lo k : ℕ)
    (h : checkWindowFalse15 d lo = true) (hlo : lo ≤ k) (hhi : k < lo + 2 ^ d) (hk0 : k ≠ 0) :
    10 ≤ w3Loop15 (maskOfNat15 false k) 15 := by
  induction d generalizing lo with
  | zero =>
    have hkeq : k = lo := by simp at hhi; omega
    subst hkeq
    simp only [checkWindowFalse15, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with rfl | hge
    · exact absurd rfl hk0
    · exact hge
  | succ d ih =>
    simp only [checkWindowFalse15, Bool.and_eq_true] at h
    rw [pow_succ'] at hhi
    by_cases hmid : k < lo + 2 ^ d
    · exact ih lo h.1 hlo hmid
    · exact ih (lo + 2 ^ d) h.2 (by omega) (by omega)

private lemma w3Loop15_eq_sum (m n : ℕ) :
    w3Loop15 m n = ∑ i ∈ Finset.range n,
      if m.testBit i || m.testBit ((i + 1) % 15) || m.testBit ((i + 2) % 15) then 1 else 0 := by
  induction n with
  | zero => simp [w3Loop15]
  | succ n ih => rw [w3Loop15, Finset.sum_range_succ, ih]

private lemma wordOfMask15_xor (m₁ m₂ : ℕ) :
    wordOfMask15 (m₁ ^^^ m₂) = wordOfMask15 m₁ + wordOfMask15 m₂ := by
  ext i
  simp only [wordOfMask15, Pi.add_apply, Nat.testBit_xor]
  cases m₁.testBit i.1 <;> cases m₂.testBit i.1 <;> decide

private lemma bSymbolWeight_wordOfMask15 (m : ℕ) :
    TauCeti.bSymbolWeight 3 (wordOfMask15 m) = w3Loop15 m 15 := by
  rw [TauCeti.bSymbolWeight_def, hammingNorm, Finset.card_filter, w3Loop15_eq_sum,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hb0 : wordOfMask15 m (((TauCeti.cyclicShiftPerm 15) ^ 0) i) ≠ 0 ↔
      m.testBit i.1 = true := by
    simp [wordOfMask15]
  have hb1 : wordOfMask15 m (((TauCeti.cyclicShiftPerm 15) ^ 1) i) ≠ 0 ↔
      m.testBit ((i.1 + 1) % 15) = true := by
    have hidx : (((TauCeti.cyclicShiftPerm 15) ^ 1) i : ℕ) = (i.1 + 1) % 15 :=
      cyclicShiftPerm_pow_apply_val 1 i
    simp only [wordOfMask15, ← hidx, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not]
  have hb2 : wordOfMask15 m (((TauCeti.cyclicShiftPerm 15) ^ 2) i) ≠ 0 ↔
      m.testBit ((i.1 + 2) % 15) = true := by
    have hidx : (((TauCeti.cyclicShiftPerm 15) ^ 2) i : ℕ) = (i.1 + 2) % 15 :=
      cyclicShiftPerm_pow_apply_val 2 i
    simp only [wordOfMask15, ← hidx, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not]
  have hne : TauCeti.bSymbolRead 3 15 (wordOfMask15 m) i ≠ 0 ↔
      (m.testBit i.1 || m.testBit ((i.1 + 1) % 15) || m.testBit ((i.1 + 2) % 15)) = true := by
    rw [Function.ne_iff]
    constructor
    · rintro ⟨j, hj⟩
      fin_cases j <;> simp only [TauCeti.bSymbolRead_apply, Pi.zero_apply] at hj
      · simp [hb0.mp hj]
      · simp [hb1.mp hj]
      · simp [hb2.mp hj]
    · intro hor
      rcases Bool.or_eq_true_iff.mp hor with h01 | h2
      · rcases Bool.or_eq_true_iff.mp h01 with h0 | h1
        · exact ⟨0, by simpa [TauCeti.bSymbolRead_apply] using hb0.mpr h0⟩
        · exact ⟨1, by simpa [TauCeti.bSymbolRead_apply] using hb1.mpr h1⟩
      · exact ⟨2, by simpa [TauCeti.bSymbolRead_apply] using hb2.mpr h2⟩
  by_cases h : TauCeti.bSymbolRead 3 15 (wordOfMask15 m) i ≠ 0
  · simp [h, hne.mp h]
  · simp [h, mt hne.mpr h]

private lemma exists_fin_pow_two_testBit (m : ℕ) (u : Fin m → ZMod 2) :
    ∃ k : Fin (2 ^ m), ∀ j : Fin m, (if k.1.testBit j.1 then (1 : ZMod 2) else 0) = u j := by
  induction m with
  | zero => exact ⟨⟨0, by simp⟩, fun j ↦ Fin.elim0 j⟩
  | succ m ih =>
    obtain ⟨k', hk'⟩ := ih (fun j : Fin m ↦ u j.succ)
    let b0 : Bool := decide (u 0 = 1)
    have hbit_lt : Nat.bit b0 k'.1 < 2 ^ (m + 1) := by
      rw [Nat.bit_val, pow_succ']
      have htoNat : b0.toNat ≤ 1 := by cases b0 <;> simp
      omega
    refine ⟨⟨Nat.bit b0 k'.1, hbit_lt⟩, fun j ↦ ?_⟩
    refine Fin.cases ?_ (fun j ↦ ?_) j
    · change (if (Nat.bit b0 k'.1).testBit 0 = true then (1 : ZMod 2) else 0) = u 0
      rw [Nat.testBit_bit_zero]
      rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (u 0) with h0 | h1
      · simp [b0, h0]
      · simp [b0, h1]
    · simpa only [Fin.val_succ, Nat.testBit_bit_succ] using hk' j

private lemma wordOfMask15_shiftLeft_g (j : Fin 8) :
    wordOfMask15 (231 <<< j.1) =
      TauCeti.polyToCodeword 15
        (X ^ j.1 * (1 + X + X ^ 2 + X ^ 5 + X ^ 6 + X ^ 7 : (ZMod 2)[X])) := by
  let g : (ZMod 2)[X] := 1 + X + X ^ 2 + X ^ 5 + X ^ 6 + X ^ 7
  have hg_coeff : ∀ d : ℕ, g.coeff d = if (231 : ℕ).testBit d then (1 : ZMod 2) else 0 := by
    intro d
    rcases lt_or_ge d 8 with hd | hd
    · interval_cases d <;>
        simp only [g, coeff_add, coeff_one, coeff_X, coeff_X_pow] <;> decide
    · have hg_deg : g.natDegree ≤ 7 := by
        dsimp [g]
        compute_degree!
      have hc0 : g.coeff d = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have htb : (231 : ℕ).testBit d = false :=
        Nat.testBit_lt_two_pow (by calc (231 : ℕ) < 2 ^ 8 := by decide
          _ ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hd)
      simp [hc0, htb]
  ext i
  rw [wordOfMask15, TauCeti.polyToCodeword_apply, Polynomial.coeff_X_pow_mul', hg_coeff]
  by_cases hij : j.1 ≤ i.1
  · have htb : (231 <<< j.1).testBit i.1 = (231 : ℕ).testBit (i.1 - j.1) := by
      simp [Nat.testBit_shiftLeft, hij]
    simp [hij, htb]
  · have htb : (231 <<< j.1).testBit i.1 = false := by
      simp [Nat.testBit_shiftLeft, hij]
    simp [hij, htb]

private lemma wordOfMask15_maskOfNat15 (b0 : Bool) (k : ℕ) :
    wordOfMask15 (maskOfNat15 b0 k) =
      (if b0 then (1 : ZMod 2) else 0) •
          TauCeti.polyToCodeword 15
            (X ^ 0 * (1 + X + X ^ 2 + X ^ 5 + X ^ 6 + X ^ 7 : (ZMod 2)[X])) +
        ∑ j : Fin 7, (if k.testBit j.1 then (1 : ZMod 2) else 0) •
          TauCeti.polyToCodeword 15
            (X ^ (j.1 + 1) * (1 + X + X ^ 2 + X ^ 5 + X ^ 6 + X ^ 7 : (ZMod 2)[X])) := by
  have hzero : wordOfMask15 0 = 0 := funext fun i ↦ by simp [wordOfMask15]
  have hloop : ∀ m : ℕ, m ≤ 7 →
      wordOfMask15 (maskLoop15 k m) =
        ∑ j : Fin m, (if k.testBit j.1 then (1 : ZMod 2) else 0) •
          TauCeti.polyToCodeword 15
            (X ^ (j.1 + 1) * (1 + X + X ^ 2 + X ^ 5 + X ^ 6 + X ^ 7 : (ZMod 2)[X])) := by
    intro m hm
    induction m with
    | zero => simpa [maskLoop15] using hzero
    | succ m ih =>
      rw [maskLoop15, wordOfMask15_xor, ih (by omega), Fin.sum_univ_castSucc]
      congr 1
      have hterm := wordOfMask15_shiftLeft_g ⟨m + 1, by omega⟩
      by_cases htb : k.testBit m
      · simpa [htb] using hterm
      · simp [htb, hzero]
  rw [maskOfNat15, wordOfMask15_xor, hloop 7 le_rfl]
  congr 1
  have h0 := wordOfMask15_shiftLeft_g 0
  cases b0
  · simp [hzero]
  · simpa using h0

/-- **Literal counterexample to Proposition 30 (, `main.tex:1077-1079`)**: in the
`[15, 8]_2` cyclic code generated by `g(X) = 1 + X + X^2 + X^5 + X^6 + X^7 = (1 + X)(1 + X + X^2)
(1 + X + X^2 + X^3 + X^4)` (`g ∣ X^{15} - 1`, `Nat.Coprime 15 2`), `c = ![0, 0, 0, 0, 1, 1, 0,
0, 0, 0, 1, 0, 0, 0, 1]` (`codewordToPoly c = (X^4 + X^6 + X^7) g`) satisfies
`w_3(c) = d_3(C) = 10` (`b = 3`), yet shortening `C` to `bSymbolSupport 3 c` yields dimension
`≥ 4 ≠ 3` (adding `d = ![1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0]`, corresponding to
`(1 + X^2 + X^3) g`). See also `lem3_literal_counterexample` for a `[4, 3]_2` counterexample to
`\cite[Lemma 16]{BUG}`. -/
theorem prop1_literal_counterexample :
    let g : (ZMod 2)[X] := 1 + X + X ^ 2 + X ^ 5 + X ^ 6 + X ^ 7
    let C : TauCeti.LinearCode (ZMod 2) (Fin 15) := TauCeti.cyclicCodeOfGenPoly 15 g
    let c : Fin 15 → ZMod 2 := ![0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1]
    g = (1 + X) * (1 + X + X ^ 2) * (1 + X + X ^ 2 + X ^ 3 + X ^ 4) ∧
      g ∣ (X ^ 15 - 1 : (ZMod 2)[X]) ∧
      Nat.Coprime 15 (Fintype.card (ZMod 2)) ∧
      TauCeti.IsCyclicCode C ∧
      Module.finrank (ZMod 2) C = 8 ∧
      c ∈ C ∧
      c ≠ 0 ∧
      TauCeti.bSymbolWeight 3 c = 10 ∧
      TauCeti.bSymbolMinDist 3 (C : Set (Fin 15 → ZMod 2)) = 10 ∧
      4 ≤ Module.finrank (ZMod 2) (TauCeti.shorten C (bSymbolSupport 3 c : Set (Fin 15))) ∧
      Module.finrank (ZMod 2) (TauCeti.shorten C (bSymbolSupport 3 c : Set (Fin 15))) ≠ 3 := by
  intro g C c
  have htwo : (2 : (ZMod 2)[X]) = 0 := by
    rw [← map_ofNat (Polynomial.C : ZMod 2 →+* (ZMod 2)[X]) 2]
    simp [show (2 : ZMod 2) = 0 from rfl]
  have hg_fac : g = (1 + X) * (1 + X + X ^ 2) * (1 + X + X ^ 2 + X ^ 3 + X ^ 4) := by
    rw [← sub_eq_zero]
    have hid : g - (1 + X) * (1 + X + X ^ 2) * (1 + X + X ^ 2 + X ^ 3 + X ^ 4) =
        2 * -(X + 2 * X ^ 2 + 3 * X ^ 3 + 3 * X ^ 4 + 2 * X ^ 5 + X ^ 6) := by
      dsimp [g]; ring
    rw [hid, htwo, zero_mul]
  have hg_dvd : g ∣ (X ^ 15 - 1 : (ZMod 2)[X]) := by
    refine ⟨1 + X + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 7 + X ^ 8, ?_⟩
    rw [← sub_eq_zero]
    have hid : (X ^ 15 - 1 : (ZMod 2)[X]) -
        g * (1 + X + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 7 + X ^ 8) =
        2 * (-1 - X - X ^ 2 - X ^ 3 - X ^ 4 - 2 * X ^ 5 - 2 * X ^ 6 - 2 * X ^ 7 -
          2 * X ^ 8 - 2 * X ^ 9 - 2 * X ^ 10 - X ^ 11 - X ^ 12 - X ^ 13 - X ^ 14) := by
      dsimp [g]; ring
    rw [hid, htwo, zero_mul]
  have hcop : Nat.Coprime 15 (Fintype.card (ZMod 2)) := by rw [ZMod.card]; decide
  have hcyc : TauCeti.IsCyclicCode C := TauCeti.isCyclicCode_cyclicCodeOfGenPoly hg_dvd
  have hdimC : Module.finrank (ZMod 2) C = 8 := by
    have hg_deg : g.natDegree = 7 := by dsimp [g]; compute_degree!
    rw [TauCeti.finrank_cyclicCodeOfGenPoly hg_dvd, hg_deg]
  have hpoly_c : (X ^ 4 + X ^ 6 + X ^ 7) * g = X ^ 4 + X ^ 5 + X ^ 10 + X ^ 14 := by
    rw [← sub_eq_zero]
    have hid : (X ^ 4 + X ^ 6 + X ^ 7) * g - (X ^ 4 + X ^ 5 + X ^ 10 + X ^ 14) =
        2 * (X ^ 6 + X ^ 7 + X ^ 8 + X ^ 9 + X ^ 11 + X ^ 12 + X ^ 13) := by
      dsimp [g]; ring
    rw [hid, htwo, zero_mul]
  have hcw_c : TauCeti.polyToCodeword 15 ((X ^ 4 + X ^ 6 + X ^ 7) * g) = c := by
    rw [hpoly_c]
    ext i
    rw [TauCeti.polyToCodeword_apply]
    fin_cases i <;> simp [c, coeff_X_pow]
  have hcC : c ∈ C := by
    rw [← hcw_c]
    refine TauCeti.polyToCodeword_mem_cyclicCodeOfGenPoly_of_degree_lt ?_ (dvd_mul_left g _)
    have hdeg14 : ((X ^ 4 + X ^ 6 + X ^ 7) * g).natDegree ≤ 14 := by dsimp [g]; compute_degree!
    exact lt_of_le_of_lt (Polynomial.degree_le_natDegree) (Nat.cast_lt.mpr (by omega))
  have hc0 : c ≠ 0 := by decide
  have hw3c : TauCeti.bSymbolWeight 3 c = 10 := by decide
  have htrue_ok : checkWindowTrue15 7 0 = true := by decide
  have hfalse_ok : checkWindowFalse15 7 0 = true := by decide
  have htrue : ∀ k : ℕ, k < 128 → 10 ≤ w3Loop15 (maskOfNat15 true k) 15 := fun k hk ↦
    checkWindowTrue15_spec 7 0 k htrue_ok (Nat.zero_le _) (by simpa using hk)
  have hfalse : ∀ k : ℕ, k < 128 → k ≠ 0 → 10 ≤ w3Loop15 (maskOfNat15 false k) 15 :=
    fun k hk hk0 ↦
      checkWindowFalse15_spec 7 0 k hfalse_ok (Nat.zero_le _) (by simpa using hk) hk0
  have hmin10 : TauCeti.bSymbolMinDist 3 (C : Set (Fin 15 → ZMod 2)) = 10 := by
    apply le_antisymm
    · calc
        TauCeti.bSymbolMinDist 3 (C : Set (Fin 15 → ZMod 2)) ≤ TauCeti.bSymbolDist 3 0 c :=
          TauCeti.bSymbolMinDist_le C.zero_mem hcC hc0.symm
        _ = 10 := by rw [TauCeti.bSymbolDist_zero_left, hw3c]
    · have hnt : (C : Set (Fin 15 → ZMod 2)).Nontrivial := ⟨c, hcC, 0, C.zero_mem, hc0⟩
      rw [TauCeti.le_bSymbolMinDist_iff hnt]
      intro x hx y hy hxy
      rw [TauCeti.bSymbolDist_eq_bSymbolWeight_sub]
      set w : Fin 15 → ZMod 2 := x - y
      have hwC : w ∈ C := C.sub_mem hx hy
      have hw0 : w ≠ 0 := sub_ne_zero.mpr hxy
      obtain ⟨q, hq⟩ := TauCeti.mem_cyclicCodeOfGenPoly.mp hwC
      have hg0 : g ≠ 0 := TauCeti.ne_zero_of_dvd_X_pow_sub_one hg_dvd
      have hq_deg : q.natDegree < 8 := by
        by_contra hge
        have hq0 : q ≠ 0 := by
          intro hq0
          apply hw0
          apply TauCeti.codewordToPoly_injective
          rw [hq, hq0, mul_zero, map_zero]
        have hwdeg := TauCeti.natDegree_codewordToPoly_lt w
        have hg_deg : g.natDegree = 7 := by dsimp [g]; compute_degree!
        rw [hq, Polynomial.natDegree_mul hg0 hq0, hg_deg] at hwdeg
        omega
      have hq_sum : q = ∑ j : Fin 8, Polynomial.C (q.coeff j.1) * X ^ j.1 := by
        ext m
        change (Polynomial.lcoeff (ZMod 2) m) q =
          (Polynomial.lcoeff (ZMod 2) m) (∑ j : Fin 8, Polynomial.C (q.coeff j.1) * X ^ j.1)
        rw [map_sum]
        simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
        by_cases hm : m < 8
        · rw [Finset.sum_eq_single (⟨m, hm⟩ : Fin 8)]
          · simp
          · intro j _ hne
            have hmj : m ≠ j.1 := fun h ↦ hne (Fin.ext h.symm)
            simp [hmj]
          · intro hmem
            exact absurd (Finset.mem_univ (⟨m, hm⟩ : Fin 8)) hmem
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
          symm
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hmj : m ≠ j.1 := by omega
          simp [hmj]
      have hw_sum : w = ∑ j : Fin 8, q.coeff j.1 • TauCeti.polyToCodeword 15 (X ^ j.1 * g) := by
        conv_lhs => rw [← TauCeti.polyToCodeword_codewordToPoly w, hq, hq_sum, mul_comm g _,
          Finset.sum_mul, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_assoc, ← Polynomial.smul_eq_C_mul, map_smul]
      let u : Fin 7 → ZMod 2 := fun j ↦ q.coeff j.succ.1
      obtain ⟨k, hk⟩ := exists_fin_pow_two_testBit 7 u
      let b0 : Bool := decide (q.coeff 0 = 1)
      have hq0 : q.coeff 0 = 0 ∨ q.coeff 0 = 1 :=
        (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (q.coeff 0)
      have hw_mask : w = wordOfMask15 (maskOfNat15 b0 k.1) := by
        rw [wordOfMask15_maskOfNat15, hw_sum, Fin.sum_univ_succ]
        congr 1
        · change q.coeff 0 • TauCeti.polyToCodeword 15 (X ^ 0 * g) =
            (if b0 then (1 : ZMod 2) else 0) • TauCeti.polyToCodeword 15 (X ^ 0 * g)
          rcases hq0 with h0 | h1
          · simp [b0, h0]
          · simp [b0, h1]
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hk j]
          rfl
      rw [hw_mask, bSymbolWeight_wordOfMask15]
      cases hb0 : b0
      · refine hfalse k.1 k.2 ?_
        intro hk0
        apply hw0
        rw [hw_mask, hb0, hk0, show maskOfNat15 false 0 = 0 from rfl]
        exact funext fun i ↦ by simp [wordOfMask15]
      · exact htrue k.1 k.2
  let d : Fin 15 → ZMod 2 := ![1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0]
  have hpoly_d : (1 + X ^ 2 + X ^ 3) * g = 1 + X + X ^ 6 + X ^ 10 := by
    rw [← sub_eq_zero]
    have hid : (1 + X ^ 2 + X ^ 3) * g - (1 + X + X ^ 6 + X ^ 10) =
        2 * (X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 7 + X ^ 8 + X ^ 9) := by
      dsimp [g]; ring
    rw [hid, htwo, zero_mul]
  have hcw_d : TauCeti.polyToCodeword 15 ((1 + X ^ 2 + X ^ 3) * g) = d := by
    rw [hpoly_d]
    ext i
    rw [TauCeti.polyToCodeword_apply]
    fin_cases i <;> simp [d, coeff_one, coeff_X, coeff_X_pow]
  have hdC : d ∈ C := by
    rw [← hcw_d]
    refine TauCeti.polyToCodeword_mem_cyclicCodeOfGenPoly_of_degree_lt ?_ (dvd_mul_left g _)
    have hdeg10 : ((1 + X ^ 2 + X ^ 3) * g).natDegree ≤ 10 := by dsimp [g]; compute_degree!
    exact lt_of_le_of_lt (Polynomial.degree_le_natDegree) (Nat.cast_lt.mpr (by omega))
  let v : Fin 4 → Fin 15 → ZMod 2 :=
    ![c, TauCeti.cyclicShift (ZMod 2) 15 c, (TauCeti.cyclicShift (ZMod 2) 15 ^ 2) c, d]
  let D : TauCeti.LinearCode (ZMod 2) (Fin 15) := Submodule.span (ZMod 2) (Set.range v)
  have hDC : D ≤ C := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    fin_cases j
    · exact hcC
    · exact hcyc c hcC
    · exact mem_linearCode_pow_cyclicShift hcyc hcC 2
    · exact hdC
  have hsuppD : TauCeti.subcodeSupport D ⊆ (bSymbolSupport 3 c : Set (Fin 15)) := by
    rw [TauCeti.subcodeSupport_subset_iff]
    intro x hx i hiS
    rw [Finset.mem_coe, mem_bSymbolSupport_iff_cyclicShift] at hiS
    push Not at hiS
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp hx
    rw [← ha, Finset.sum_apply, Fin.sum_univ_four]
    have hv0 : v 0 i = 0 := hiS 0
    have hv1 : v 1 i = 0 := by simpa [v] using hiS 1
    have hv2 : v 2 i = 0 := hiS 2
    have hv3 : v 3 i = 0 := by
      have hd_zero : ∀ j : Fin 15, c j = 0 →
          TauCeti.cyclicShift (ZMod 2) 15 c j = 0 →
          (TauCeti.cyclicShift (ZMod 2) 15 ^ 2) c j = 0 → d j = 0 := by decide
      exact hd_zero i (hiS 0) (by simpa [v] using hiS 1) (hiS 2)
    simp [hv0, hv1, hv2, hv3]
  have hli4 : LinearIndependent (ZMod 2) v := by
    rw [Fintype.linearIndependent_iff]
    intro a ha j
    have ha4 : a 0 = 0 := by
      have h := congrFun ha 4
      have h0 : v 0 4 = 1 := by decide
      have h1 : v 1 4 = 0 := by decide
      have h2 : v 2 4 = 0 := by decide
      have h3 : v 3 4 = 0 := by decide
      simpa [Finset.sum_apply, Fin.sum_univ_four, h0, h1, h2, h3] using h
    have ha5 : a 1 = 0 := by
      have h := congrFun ha 5
      have h0 : v 0 5 = 1 := by decide
      have h1 : v 1 5 = 1 := by decide
      have h2 : v 2 5 = 0 := by decide
      have h3 : v 3 5 = 0 := by decide
      simpa [Finset.sum_apply, Fin.sum_univ_four, ha4, h0, h1, h2, h3] using h
    have ha7 : a 2 = 0 := by
      have h := congrFun ha 7
      have h0 : v 0 7 = 0 := by decide
      have h1 : v 1 7 = 0 := by decide
      have h2 : v 2 7 = 1 := by decide
      have h3 : v 3 7 = 0 := by decide
      simpa [Finset.sum_apply, Fin.sum_univ_four, ha4, ha5, h0, h1, h2, h3] using h
    have ha6 : a 3 = 0 := by
      have h := congrFun ha 6
      have h0 : v 0 6 = 0 := by decide
      have h1 : v 1 6 = 1 := by decide
      have h2 : v 2 6 = 1 := by decide
      have h3 : v 3 6 = 1 := by decide
      simpa [Finset.sum_apply, Fin.sum_univ_four, ha4, ha5, ha7, h0, h1, h2, h3] using h
    fin_cases j <;> assumption
  have hdimD : Module.finrank (ZMod 2) D = 4 := by
    simpa only [Fintype.card_fin] using finrank_span_eq_card hli4
  have hshort_ge : 4 ≤ Module.finrank (ZMod 2)
      (TauCeti.shorten C (bSymbolSupport 3 c : Set (Fin 15))) := by
    rw [← hdimD]
    exact TauCeti.finrank_le_finrank_shorten_of_subcodeSupport_subset hDC hsuppD
  exact ⟨hg_fac, hg_dvd, hcop, hcyc, hdimC, hcC, hc0, hw3c, hmin10, hshort_ge, by omega⟩

/-- Bridge between `TauCeti.griesmerBound` and the rational ceiling sum
`∑ i ∈ Finset.range k, Nat.ceil ((d : ℚ) / (q : ℚ) ^ i)` for `0 < q`. -/
theorem griesmerBound_eq_sum_ceil {q : ℕ} (hq : 0 < q) (k d : ℕ) :
    TauCeti.griesmerBound q k d =
      ∑ i ∈ Finset.range k, Nat.ceil ((d : ℚ) / (q : ℚ) ^ i) := by
  rw [TauCeti.griesmerBound_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  set m : ℕ := q ^ i
  have hm : 0 < m := Nat.pow_pos hq
  have hmQ : (0 : ℚ) < m := Nat.cast_pos.mpr hm
  have hm_cast : (q : ℚ) ^ i = (m : ℚ) := by rw [← Nat.cast_pow]
  rw [hm_cast]
  apply le_antisymm
  · rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [Nat.div_eq_of_lt (by omega : m - 1 < m)]
    · set c : ℕ := Nat.ceil ((d : ℚ) / (m : ℚ))
      have hmulQ : (d : ℚ) ≤ (c : ℚ) * (m : ℚ) := (div_le_iff₀ hmQ).mp (Nat.le_ceil _)
      have hmul : d ≤ c * m := by exact_mod_cast hmulQ
      rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hm, Nat.succ_mul]
      omega
  · rw [Nat.ceil_le, div_le_iff₀ hmQ]
    have hdm : d ≤ ((d + m - 1) / m) * m := by
      have hdiv := Nat.div_add_mod (d + m - 1) m
      have hmod := Nat.mod_lt (d + m - 1) hm
      rw [mul_comm] at hdiv
      omega
    exact_mod_cast hdm

/-- **Theorem 31 (, `main.tex:1125-1130`, Griesmer bound)**: any linear code
`C : TauCeti.LinearCode Fq ι` with `1 ≤ Module.finrank Fq C` satisfies both
`TauCeti.griesmerBound (Fintype.card Fq) (Module.finrank Fq C) d_H(C) ≤ Fintype.card ι` and its
rational ceiling-sum form `∑ i < K, ⌈d_H(C) / q^i⌉ ≤ n`. -/
theorem griesmer_bound_linearCode {Fq ι : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    [Fintype ι] {C : TauCeti.LinearCode Fq ι} (hK : 1 ≤ Module.finrank Fq C) :
    TauCeti.griesmerBound (Fintype.card Fq) (Module.finrank Fq C)
        (C : Set (ι → Fq)).hammingMinDist ≤ Fintype.card ι ∧
      ∑ i ∈ Finset.range (Module.finrank Fq C),
        Nat.ceil (((C : Set (ι → Fq)).hammingMinDist : ℚ) / (Fintype.card Fq : ℚ) ^ i) ≤
        Fintype.card ι := by
  have hC : C ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hK
    omega
  have hgb := TauCeti.griesmerBound_le_card hC
  refine ⟨hgb, ?_⟩
  rwa [← griesmerBound_eq_sum_ceil Fintype.card_pos]

end ShorteningAndGriesmer

end Papers.arxiv_2203_11567
