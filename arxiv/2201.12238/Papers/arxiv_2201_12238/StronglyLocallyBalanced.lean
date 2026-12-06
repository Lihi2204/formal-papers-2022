module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen Wang, Ziyang Lu, Zhaojun Lan, Gennian
   Ge, Yiwei Zhang, "Coding schemes for locally balanced constraints", arXiv:2201.12238 (v1),
   https://arxiv.org/abs/2201.12238. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.LocallyBalanced
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio

import Papers.arxiv_2201_12238.Preliminaries
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Find
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounded-Dyck Coding Schemes for Strongly $(4, 1)$-Locally Balanced Constraints

This module formalizes the bounded-Dyck coding schemes for strongly $(4, 1)$-locally balanced
binary words and the exact `δ = 1` strongly locally balanced capacity specialization under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2201_12238.trivialSLBEncode`, `Papers.arxiv_2201_12238.trivialSLBDecode`,
  `Papers.arxiv_2201_12238.trivialSLBDecode_trivialSLBEncode`,
  `Papers.arxiv_2201_12238.rdsSeq_trivialSLBEncode_mem_Icc`,
  `Papers.arxiv_2201_12238.rdsDiscrepancy_trivialSLBEncode_le`,
  `Papers.arxiv_2201_12238.trivialSLBEncode_mem_stronglyLocallyBalancedWords`:
  rate-$0.5$ encoder mapping `0 ↦ (0, 1)` and `1 ↦ (1, 0)` with running digital sum in
  `[-1, 1]` and discrepancy at most `2`.
- `Papers.arxiv_2201_12238.IsBoundedDyckWord`, `Papers.arxiv_2201_12238.boundedDyckWords`,
  `Papers.arxiv_2201_12238.dyckCountP`, `Papers.arxiv_2201_12238.dyckCountQ`,
  `Papers.arxiv_2201_12238.card_boundedDyckWords_neg_one`,
  `Papers.arxiv_2201_12238.card_boundedDyckWords_zero`,
  `Papers.arxiv_2201_12238.dyckCountP_eq_fib`, `Papers.arxiv_2201_12238.dyckCountQ_eq_fib`,
  `Papers.arxiv_2201_12238.dyckCountP_le_dyckCountQ`:
  binary words whose shifted running digital sum stays in `[-1, 2]`, layer complement
  symmetry, and exact Fibonacci counts $p(m) = F_{m+1}$ and $q(m) = F_{m+2}$.
- `Papers.arxiv_2201_12238.dyckThreeFiveWordsP`,
  `Papers.arxiv_2201_12238.dyckCountP_five`, `Papers.arxiv_2201_12238.dyckCountQ_five`,
  `Papers.arxiv_2201_12238.dyckThreeFiveEncode`,
  `Papers.arxiv_2201_12238.dyckThreeFiveDecode`:
  the $8$ length-$5$ bounded Dyck words starting at layer `2` and the explicit rate-$0.6$
  (`3k → 5k`) strongly $(4, 1)$-locally balanced block scheme.
- `Papers.arxiv_2201_12238.exists_dyckCount_ge`,
  `Papers.arxiv_2201_12238.dyckMinBlockLen`,
  `Papers.arxiv_2201_12238.dyckMinBlockLen_eq_find_fib`,
  `Papers.arxiv_2201_12238.dyckPathEncode`, `Papers.arxiv_2201_12238.dyckPathDecode`,
  `Papers.arxiv_2201_12238.dyckMinBlockLen_rate_tendsto`,
  `Papers.arxiv_2201_12238.rdsCapacity_three`,
  `Papers.arxiv_2201_12238.stronglyLocallyBalancedCapacity_one`,
  `Papers.arxiv_2201_12238.dyckMinBlockLen_rate_tendsto_capacity`:
  general sequential bounded-Dyck encoder and decoder achieving rate $s / m$, exact minimal block
  lengths for $2 \le s \le 15$, exact capacity
  $\mathbb{C}(\ge \ell, 1) = \mathbb{C}_{\mathrm{RDS}}(3) = \log_2 \varphi$, and asymptotic
  optimality $s / m \to \mathbb{C}(\ge 4, 1)$.

## Source correspondence

Formalizes the bounded-Dyck schemes, Fibonacci path counts, and minimal block-length table from
`Coding-for-locally-balanced-ISIT.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_12238

section TrivialScheme

/-- Trivial rate-`0.5` encoder mapping each bit `0 ↦ (0, 1)` and `1 ↦ (1, 0)`. -/
def trivialSLBEncode {k : ℕ} (x : Fin k → ZMod 2) : Fin (2 * k) → ZMod 2 :=
  fun i ↦
    let b := x ⟨i.1 / 2, Nat.div_lt_of_lt_mul i.2⟩
    if i.1 % 2 = 0 then b else 1 - b

/-- Definitional coordinate evaluation of `trivialSLBEncode`. -/
@[simp, grind =]
lemma trivialSLBEncode_apply {k : ℕ} (x : Fin k → ZMod 2) (i : Fin (2 * k)) :
    trivialSLBEncode x i =
      if i.1 % 2 = 0 then x ⟨i.1 / 2, Nat.div_lt_of_lt_mul i.2⟩
      else 1 - x ⟨i.1 / 2, Nat.div_lt_of_lt_mul i.2⟩ := by
  rfl

/-- At even coordinates `2 * j`, `trivialSLBEncode x` outputs `x j`. -/
lemma trivialSLBEncode_two_mul {k : ℕ} (x : Fin k → ZMod 2) (j : Fin k) :
    trivialSLBEncode x ⟨2 * j.1, by omega⟩ = x j := by
  simp [trivialSLBEncode_apply]

/-- At odd coordinates `2 * j + 1`, `trivialSLBEncode x` outputs `1 - x j`. -/
lemma trivialSLBEncode_two_mul_add_one {k : ℕ} (x : Fin k → ZMod 2) (j : Fin k) :
    trivialSLBEncode x ⟨2 * j.1 + 1, by omega⟩ = 1 - x j := by
  rw [trivialSLBEncode_apply]
  split_ifs with hmod
  · simp at hmod
  · congr 2
    ext
    simp
    omega

/-- Decoder for `trivialSLBEncode` reading the even-indexed coordinates. -/
def trivialSLBDecode {k : ℕ} (y : Fin (2 * k) → ZMod 2) : Fin k → ZMod 2 :=
  fun j ↦ y ⟨2 * j.1, by omega⟩

/-- Definitional coordinate evaluation of `trivialSLBDecode`. -/
@[simp, grind =]
lemma trivialSLBDecode_apply {k : ℕ} (y : Fin (2 * k) → ZMod 2) (j : Fin k) :
    trivialSLBDecode y j = y ⟨2 * j.1, by omega⟩ := by
  rfl

/-- `trivialSLBDecode` is a left inverse to `trivialSLBEncode`. -/
theorem trivialSLBDecode_trivialSLBEncode {k : ℕ} (x : Fin k → ZMod 2) :
    trivialSLBDecode (trivialSLBEncode x) = x := by
  ext j
  simp

private lemma rdsPrefixSum_trivialSLBEncode {k : ℕ} (x : Fin k → ZMod 2) (i : ℕ)
    (hi : i ≤ 2 * k) :
    Coding.rdsPrefixSum (trivialSLBEncode x) i =
      if h : i % 2 = 0 then 0
      else if x ⟨i / 2, by omega⟩ = 1 then (1 : ℤ) else -1 := by
  induction i with
  | zero => simp
  | succ i ih =>
      have hi' : i < 2 * k := by omega
      rw [Coding.rdsPrefixSum_succ (trivialSLBEncode x) i hi', ih (by omega)]
      simp only [trivialSLBEncode_apply]
      by_cases him : i % 2 = 0
      · have hsucc_mod : (i + 1) % 2 ≠ 0 := by omega
        have hlt : (i + 1) / 2 < k := by omega
        have hidx : (⟨(i + 1) / 2, hlt⟩ : Fin k) =
            ⟨i / 2, Nat.div_lt_of_lt_mul hi'⟩ := by
          ext
          simp
          omega
        simp [him, hsucc_mod, hidx]
      · have hsucc_mod : (i + 1) % 2 = 0 := by omega
        simp only [him, ↓reduceDIte, ↓reduceIte, hsucc_mod]
        rcases Coding.zmod_two_eq_zero_or_one (x ⟨i / 2, Nat.div_lt_of_lt_mul hi'⟩) with
          hb | hb <;> simp [hb]

/-- Every entry of `RDS(trivialSLBEncode x)` lies in `[-1, 1]`. -/
theorem rdsSeq_trivialSLBEncode_mem_Icc {k : ℕ} (x : Fin k → ZMod 2) :
    ∀ i : Fin (2 * k + 1),
      -1 ≤ Coding.rdsSeq (trivialSLBEncode x) i ∧
        Coding.rdsSeq (trivialSLBEncode x) i ≤ 1 := by
  intro i
  rw [Coding.rdsSeq_apply, rdsPrefixSum_trivialSLBEncode x i.1 (by omega)]
  split_ifs <;> omega

/-- The running digital sum discrepancy of `trivialSLBEncode x` is at most `2`. -/
theorem rdsDiscrepancy_trivialSLBEncode_le {k : ℕ} (x : Fin k → ZMod 2) :
    Coding.rdsDiscrepancy (trivialSLBEncode x) ≤ 2 := by
  have h := Coding.rdsDiscrepancy_le_of_mem_Icc (trivialSLBEncode x)
    (rdsSeq_trivialSLBEncode_mem_Icc x)
  omega

/-- For every `x`, `trivialSLBEncode x` is strongly `(4, 1)`-locally balanced. -/
theorem trivialSLBEncode_mem_stronglyLocallyBalancedWords {k : ℕ} (x : Fin k → ZMod 2) :
    trivialSLBEncode x ∈ Coding.stronglyLocallyBalancedWords (2 * k) 4 1 := by
  rw [Coding.mem_stronglyLocallyBalancedWords]
  refine Coding.isStronglyLocallyBalanced_of_rdsDiscrepancy_le (ℓ := 4) (δ := 1) ?_
  have h := rdsDiscrepancy_trivialSLBEncode_le x
  omega

end TrivialScheme

section BoundedDyckPaths

/-- A binary word `w` of length `m` is a bounded Dyck word starting at layer `h` if every entry of
`h + RDS(w)` lies in `[-1, 2]`. -/
def IsBoundedDyckWord (h : ℤ) {m : ℕ} (w : Fin m → ZMod 2) : Prop :=
  ∀ i : Fin (m + 1), -1 ≤ h + Coding.rdsSeq w i ∧ h + Coding.rdsSeq w i ≤ 2

/-- Definitional unfolding of `IsBoundedDyckWord`. -/
lemma isBoundedDyckWord_def (h : ℤ) {m : ℕ} (w : Fin m → ZMod 2) :
    IsBoundedDyckWord h w ↔
      ∀ i : Fin (m + 1), -1 ≤ h + Coding.rdsSeq w i ∧ h + Coding.rdsSeq w i ≤ 2 := by
  rfl

/-- Characterization of `IsBoundedDyckWord`. -/
@[simp, grind =]
lemma isBoundedDyckWord_iff (h : ℤ) {m : ℕ} (w : Fin m → ZMod 2) :
    IsBoundedDyckWord h w ↔
      ∀ i : Fin (m + 1), -1 ≤ h + Coding.rdsSeq w i ∧ h + Coding.rdsSeq w i ≤ 2 := by
  rfl

/-- Decidability of `IsBoundedDyckWord h` on binary words of length `m`. -/
instance instDecidablePredIsBoundedDyckWord (h : ℤ) (m : ℕ) :
    DecidablePred (IsBoundedDyckWord h (m := m)) :=
  fun w ↦ decidable_of_iff _ (isBoundedDyckWord_iff h w).symm

/-- Finset of all bounded Dyck words of length `m` starting at layer `h`. -/
def boundedDyckWords (h : ℤ) (m : ℕ) : Finset (Fin m → ZMod 2) :=
  Finset.univ.filter (IsBoundedDyckWord h)

/-- Membership in `boundedDyckWords h m`. -/
@[simp, grind =]
lemma mem_boundedDyckWords {h : ℤ} {m : ℕ} {w : Fin m → ZMod 2} :
    w ∈ boundedDyckWords h m ↔ IsBoundedDyckWord h w := by
  simp [boundedDyckWords]

/-- Count `p(m)` of length-`m` bounded Dyck words starting at layer `2`. -/
def dyckCountP (m : ℕ) : ℕ :=
  (boundedDyckWords 2 m).card

/-- Definitional unfolding of `dyckCountP`. -/
lemma dyckCountP_def (m : ℕ) : dyckCountP m = (boundedDyckWords 2 m).card := by
  rfl

/-- Count `q(m)` of length-`m` bounded Dyck words starting at layer `1`. -/
def dyckCountQ (m : ℕ) : ℕ :=
  (boundedDyckWords 1 m).card

/-- Definitional unfolding of `dyckCountQ`. -/
lemma dyckCountQ_def (m : ℕ) : dyckCountQ m = (boundedDyckWords 1 m).card := by
  rfl

/-- Bitwise complement `w ↦ fun i ↦ 1 - w i` on binary words of length `m`. -/
def complementWord {m : ℕ} (w : Fin m → ZMod 2) : Fin m → ZMod 2 :=
  fun i ↦ 1 - w i

/-- Coordinate evaluation of `complementWord`. -/
@[simp, grind =]
lemma complementWord_apply {m : ℕ} (w : Fin m → ZMod 2) (i : Fin m) :
    complementWord w i = 1 - w i := by
  rfl

/-- `complementWord` is an involution. -/
@[simp]
lemma complementWord_complementWord {m : ℕ} (w : Fin m → ZMod 2) :
    complementWord (complementWord w) = w := by
  ext i
  simp [sub_sub_cancel]

private lemma rdsPrefixSum_complementWord {m : ℕ} (w : Fin m → ZMod 2) (i : ℕ) :
    Coding.rdsPrefixSum (complementWord w) i = - Coding.rdsPrefixSum w i := by
  rw [Coding.rdsPrefixSum_def, Coding.rdsPrefixSum_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j.1 < i
  · rcases Coding.zmod_two_eq_zero_or_one (w j) with hb | hb <;> simp [hj, hb]
  · simp [hj]

private lemma rdsSeq_complementWord {m : ℕ} (w : Fin m → ZMod 2) (i : Fin (m + 1)) :
    Coding.rdsSeq (complementWord w) i = - Coding.rdsSeq w i := by
  simp [Coding.rdsSeq_apply, rdsPrefixSum_complementWord]

/-- Layer symmetry: `complementWord w` is bounded from layer `1 - h` iff `w` is bounded from
layer `h`. -/
theorem isBoundedDyckWord_complementWord_iff (h : ℤ) {m : ℕ} (w : Fin m → ZMod 2) :
    IsBoundedDyckWord (1 - h) (complementWord w) ↔ IsBoundedDyckWord h w := by
  simp only [isBoundedDyckWord_iff, rdsSeq_complementWord]
  refine forall_congr' fun i ↦ ?_
  omega

/-- General layer symmetry: `(boundedDyckWords (1 - h) m).card = (boundedDyckWords h m).card`. -/
theorem card_boundedDyckWords_one_sub (h : ℤ) (m : ℕ) :
    (boundedDyckWords (1 - h) m).card = (boundedDyckWords h m).card := by
  refine Finset.card_bij (fun (w : Fin m → ZMod 2) _ ↦ complementWord w) ?_ ?_ ?_
  · intro w hw
    rw [mem_boundedDyckWords] at hw ⊢
    simpa only [sub_sub_cancel] using (isBoundedDyckWord_complementWord_iff (1 - h) w).mpr hw
  · intro w₁ _ w₂ _ hcomp
    have h1 := congr_arg complementWord hcomp
    simpa using h1
  · intro u hu
    refine ⟨complementWord u, ?_, complementWord_complementWord u⟩
    rw [mem_boundedDyckWords] at hu ⊢
    exact (isBoundedDyckWord_complementWord_iff h u).mpr hu

/-- Symmetry between starting layer `-1` and starting layer `2`. -/
theorem card_boundedDyckWords_neg_one (m : ℕ) :
    (boundedDyckWords (-1) m).card = dyckCountP m := by
  simpa [dyckCountP_def] using card_boundedDyckWords_one_sub 2 m

/-- Symmetry between starting layer `0` and starting layer `1`. -/
theorem card_boundedDyckWords_zero (m : ℕ) :
    (boundedDyckWords 0 m).card = dyckCountQ m := by
  simpa [dyckCountQ_def] using card_boundedDyckWords_one_sub 1 m

private def stepVal (b : ZMod 2) : ℤ :=
  if b = 1 then 1 else -1

private lemma rdsPrefixSum_cons {m : ℕ} (b : ZMod 2) (w : Fin m → ZMod 2) (r : ℕ) :
    Coding.rdsPrefixSum (Fin.cons b w) (r + 1) =
      stepVal b + Coding.rdsPrefixSum w r := by
  rw [Coding.rdsPrefixSum_def, Coding.rdsPrefixSum_def, Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.zero_lt_succ, ↓reduceIte, Fin.cons_zero, Fin.val_succ,
    Fin.cons_succ, Nat.add_lt_add_iff_right, stepVal]

private lemma isBoundedDyckWord_cons_iff (h : ℤ) {m : ℕ} (b : ZMod 2)
    (w : Fin m → ZMod 2) :
    IsBoundedDyckWord h (Fin.cons b w) ↔
      (-1 ≤ h ∧ h ≤ 2) ∧ IsBoundedDyckWord (h + stepVal b) w := by
  rw [isBoundedDyckWord_iff, isBoundedDyckWord_iff, Fin.forall_fin_succ]
  simp only [Coding.rdsSeq_apply, Fin.val_zero, Coding.rdsPrefixSum_zero, add_zero,
    Fin.val_succ, rdsPrefixSum_cons, add_assoc]

private lemma dyckCountP_succ (m : ℕ) : dyckCountP (m + 1) = dyckCountQ m := by
  rw [dyckCountP_def, dyckCountQ_def]
  symm
  refine Finset.card_bij (fun (w : Fin m → ZMod 2) _ ↦ (Fin.cons 0 w : Fin (m + 1) → ZMod 2))
    ?_ ?_ ?_
  · intro w hw
    rw [mem_boundedDyckWords] at hw ⊢
    rw [isBoundedDyckWord_cons_iff]
    refine ⟨by omega, ?_⟩
    simpa [stepVal] using hw
  · intro w₁ _ w₂ _ hcons
    ext j
    have hj := congr_fun hcons j.succ
    simpa using hj
  · intro u hu
    rw [mem_boundedDyckWords] at hu
    have hu_eq : u = Fin.cons (u 0) (fun j ↦ u j.succ) := (Fin.cons_self_tail u).symm
    rw [hu_eq, isBoundedDyckWord_cons_iff] at hu
    rcases Coding.zmod_two_eq_zero_or_one (u 0) with hb | hb
    · refine ⟨fun j ↦ u j.succ, ?_, ?_⟩
      · rw [mem_boundedDyckWords]
        simpa [hb, stepVal] using hu.2
      · rw [← hb]
        exact Fin.cons_self_tail u
    · have h0 := (isBoundedDyckWord_iff _ _).mp hu.2 0
      simp only [Coding.rdsSeq_apply, Fin.val_zero, Coding.rdsPrefixSum_zero, add_zero, hb,
        stepVal, ↓reduceIte] at h0
      omega

private lemma dyckCountQ_succ (m : ℕ) :
    dyckCountQ (m + 1) = dyckCountP m + dyckCountQ m := by
  rw [dyckCountQ_def]
  have hsplit := (boundedDyckWords 1 (m + 1)).card_filter_add_card_filter_not (fun u ↦ u 0 = 0)
  have hzero : ((boundedDyckWords 1 (m + 1)).filter (fun u ↦ u 0 = 0)).card = dyckCountQ m := by
    rw [← card_boundedDyckWords_zero]
    symm
    refine Finset.card_bij (fun (w : Fin m → ZMod 2) _ ↦ (Fin.cons 0 w : Fin (m + 1) → ZMod 2))
      ?_ ?_ ?_
    · intro w hw
      rw [mem_boundedDyckWords] at hw
      rw [Finset.mem_filter, mem_boundedDyckWords]
      refine ⟨?_, by simp⟩
      rw [isBoundedDyckWord_cons_iff]
      refine ⟨by omega, ?_⟩
      simpa [stepVal] using hw
    · intro w₁ _ w₂ _ hcons
      ext j
      have hj := congr_fun hcons j.succ
      simpa using hj
    · intro u hu
      rw [Finset.mem_filter, mem_boundedDyckWords] at hu
      rcases hu with ⟨hu_dyck, hu0⟩
      have hu_eq : u = Fin.cons (u 0) (fun j ↦ u j.succ) := (Fin.cons_self_tail u).symm
      rw [hu_eq, isBoundedDyckWord_cons_iff] at hu_dyck
      refine ⟨fun j ↦ u j.succ, ?_, ?_⟩
      · rw [mem_boundedDyckWords]
        simpa [hu0, stepVal] using hu_dyck.2
      · rw [← hu0]
        exact Fin.cons_self_tail u
  have hone :
      ((boundedDyckWords 1 (m + 1)).filter (fun u ↦ ¬ (u 0 = 0))).card = dyckCountP m := by
    rw [dyckCountP_def]
    symm
    refine Finset.card_bij (fun (w : Fin m → ZMod 2) _ ↦ (Fin.cons 1 w : Fin (m + 1) → ZMod 2))
      ?_ ?_ ?_
    · intro w hw
      rw [mem_boundedDyckWords] at hw
      rw [Finset.mem_filter, mem_boundedDyckWords]
      refine ⟨?_, by simp⟩
      rw [isBoundedDyckWord_cons_iff]
      refine ⟨by omega, ?_⟩
      simpa [stepVal] using hw
    · intro w₁ _ w₂ _ hcons
      ext j
      have hj := congr_fun hcons j.succ
      simpa using hj
    · intro u hu
      rw [Finset.mem_filter, mem_boundedDyckWords] at hu
      rcases hu with ⟨hu_dyck, hu0⟩
      have hu1 : u 0 = 1 := Coding.zmod_two_ne_zero_iff.mp hu0
      have hu_eq : u = Fin.cons (u 0) (fun j ↦ u j.succ) := (Fin.cons_self_tail u).symm
      rw [hu_eq, isBoundedDyckWord_cons_iff] at hu_dyck
      refine ⟨fun j ↦ u j.succ, ?_, ?_⟩
      · rw [mem_boundedDyckWords]
        simpa [hu1, stepVal] using hu_dyck.2
      · rw [← hu1]
        exact Fin.cons_self_tail u
  omega

private lemma dyckCountP_zero : dyckCountP 0 = 1 := by
  decide

private lemma dyckCountQ_zero : dyckCountQ 0 = 1 := by
  decide

private lemma dyckCountP_and_Q_eq_fib (m : ℕ) :
    dyckCountP m = Nat.fib (m + 1) ∧ dyckCountQ m = Nat.fib (m + 2) := by
  induction m with
  | zero =>
      simp [dyckCountP_zero, dyckCountQ_zero]
  | succ m ih =>
      refine ⟨?_, ?_⟩
      · rw [dyckCountP_succ, ih.2]
      · rw [dyckCountQ_succ, ih.1, ih.2, ← Nat.fib_add_two]

/-- For every positive integer `m`, `p(m) = F_{m+1}`. -/
theorem dyckCountP_eq_fib (m : ℕ) (hm : 0 < m) : dyckCountP m = Nat.fib (m + 1) := by
  rcases Nat.exists_eq_add_one_of_ne_zero hm.ne' with ⟨n, rfl⟩
  exact (dyckCountP_and_Q_eq_fib (n + 1)).1

/-- For every positive integer `m`, `q(m) = F_{m+2}`. -/
theorem dyckCountQ_eq_fib (m : ℕ) (hm : 0 < m) : dyckCountQ m = Nat.fib (m + 2) := by
  rcases Nat.exists_eq_add_one_of_ne_zero hm.ne' with ⟨n, rfl⟩
  exact (dyckCountP_and_Q_eq_fib (n + 1)).2

/-- For every `m`, `p(m) ≤ q(m)`. -/
theorem dyckCountP_le_dyckCountQ (m : ℕ) : dyckCountP m ≤ dyckCountQ m := by
  rw [(dyckCountP_and_Q_eq_fib m).1, (dyckCountP_and_Q_eq_fib m).2]
  exact Nat.fib_le_fib_succ

end BoundedDyckPaths

section SequentialDyckEngine

/-- Leading `s * k` coordinates of a word of length `s * (k + 1)`. -/
def prefixBits {s k : ℕ} (x : Fin (s * (k + 1)) → ZMod 2) : Fin (s * k) → ZMod 2 :=
  fun i ↦ x (Fin.castAdd s i)

/-- Coordinate evaluation of `prefixBits`. -/
@[simp, grind =]
lemma prefixBits_apply {s k : ℕ} (x : Fin (s * (k + 1)) → ZMod 2) (i : Fin (s * k)) :
    prefixBits x i = x (Fin.castAdd s i) := by
  rfl

/-- Trailing `s`-bit block of a word of length `s * (k + 1)`. -/
def lastBits {s k : ℕ} (x : Fin (s * (k + 1)) → ZMod 2) : Fin s → ZMod 2 :=
  fun j ↦ x (Fin.natAdd (s * k) j)

/-- Coordinate evaluation of `lastBits`. -/
@[simp, grind =]
lemma lastBits_apply {s k : ℕ} (x : Fin (s * (k + 1)) → ZMod 2) (j : Fin s) :
    lastBits x j = x (Fin.natAdd (s * k) j) := by
  rfl

@[simp]
private lemma prefixBits_append {s k : ℕ} (u : Fin (s * k) → ZMod 2) (v : Fin s → ZMod 2) :
    prefixBits (Fin.append u v) = u := by
  ext i
  exact Fin.append_left u v i

@[simp]
private lemma lastBits_append {s k : ℕ} (u : Fin (s * k) → ZMod 2) (v : Fin s → ZMod 2) :
    lastBits (Fin.append u v) = v := by
  ext j
  exact Fin.append_right u v j

@[simp]
private lemma append_prefixBits_lastBits {s k : ℕ} (x : Fin (s * (k + 1)) → ZMod 2) :
    Fin.append (prefixBits x) (lastBits x) = x := by
  ext i
  by_cases hi : i.1 < s * k
  · have hidx : i = Fin.castAdd s ⟨i.1, hi⟩ := Fin.ext rfl
    rw [hidx, Fin.append_left]
    rfl
  · have hi2 := i.2
    have hi' : i.1 - s * k < s := by omega
    have hidx : i = Fin.natAdd (s * k) ⟨i.1 - s * k, hi'⟩ := Fin.ext (by simp; omega)
    rw [hidx, Fin.append_right]
    rfl

/-- Layer-selected block encoding table built from layer-`2` table `tableP`, layer-`1` table
`tableQ`, and bitwise complement symmetry for layers `0` and `-1`. -/
def dyckLayerTable {s m : ℕ}
    (tableP tableQ : (Fin s → ZMod 2) → (Fin m → ZMod 2)) (h : ℤ) :
    (Fin s → ZMod 2) → (Fin m → ZMod 2) :=
  if h = 2 then tableP
  else if h = 1 then tableQ
  else if h = 0 then fun u ↦ complementWord (tableQ u)
  else fun u ↦ complementWord (tableP u)

/-- Definitional unfolding of `dyckLayerTable`. -/
lemma dyckLayerTable_def {s m : ℕ}
    (tableP tableQ : (Fin s → ZMod 2) → (Fin m → ZMod 2)) (h : ℤ) :
    dyckLayerTable tableP tableQ h =
      if h = 2 then tableP
      else if h = 1 then tableQ
      else if h = 0 then fun u ↦ complementWord (tableQ u)
      else fun u ↦ complementWord (tableP u) := by
  rfl

private lemma isBoundedDyckWord_dyckLayerTable {s m : ℕ}
    {tableP tableQ : (Fin s → ZMod 2) → (Fin m → ZMod 2)}
    (htableP : ∀ u, IsBoundedDyckWord 2 (tableP u))
    (htableQ : ∀ u, IsBoundedDyckWord 1 (tableQ u))
    {h : ℤ} (hh : -1 ≤ h ∧ h ≤ 2) (u : Fin s → ZMod 2) :
    IsBoundedDyckWord h (dyckLayerTable tableP tableQ h u) := by
  rw [dyckLayerTable]
  split_ifs with h2 h1 h0
  · subst h2
    exact htableP u
  · subst h1
    exact htableQ u
  · subst h0
    exact (isBoundedDyckWord_complementWord_iff 1 (tableQ u)).mpr (htableQ u)
  · have hm1 : h = -1 := by omega
    subst hm1
    exact (isBoundedDyckWord_complementWord_iff 2 (tableP u)).mpr (htableP u)

private lemma dyckLayerTable_injective {s m : ℕ}
    {tableP tableQ : (Fin s → ZMod 2) → (Fin m → ZMod 2)}
    (hinjP : Function.Injective tableP) (hinjQ : Function.Injective tableQ) (h : ℤ) :
    Function.Injective (dyckLayerTable tableP tableQ h) := by
  rw [dyckLayerTable]
  split_ifs
  · exact hinjP
  · exact hinjQ
  · intro u₁ u₂ hu
    exact hinjQ (by simpa using congr_arg complementWord hu)
  · intro u₁ u₂ hu
    exact hinjP (by simpa using congr_arg complementWord hu)

/-- Sequential bounded-Dyck block encoder over `k` blocks of length `s` into blocks of length
`m`. -/
def seqDyckEncode {s m : ℕ}
    (tableP tableQ : (Fin s → ZMod 2) → (Fin m → ZMod 2)) :
    ∀ k : ℕ, (Fin (s * k) → ZMod 2) → (Fin (m * k) → ZMod 2)
  | 0, _ => fun i ↦ Fin.elim0 i
  | k + 1, x =>
      let pref := seqDyckEncode tableP tableQ k (prefixBits x)
      let h := Coding.rdsPrefixSum pref (m * k)
      let blk := dyckLayerTable tableP tableQ h (lastBits x)
      Fin.append pref blk

/-- Sequential bounded-Dyck block decoder inverting `seqDyckEncode` block by block using the
observed running digital sum at each block boundary. -/
def seqDyckDecode {s m : ℕ}
    (invLayer : ℤ → (Fin m → ZMod 2) → (Fin s → ZMod 2)) :
    ∀ k : ℕ, (Fin (m * k) → ZMod 2) → (Fin (s * k) → ZMod 2)
  | 0, _ => fun i ↦ Fin.elim0 i
  | k + 1, y =>
      let prefY := prefixBits y
      let blkY := lastBits y
      let h := Coding.rdsPrefixSum prefY (m * k)
      Fin.append (seqDyckDecode invLayer k prefY) (invLayer h blkY)

private lemma rdsSeq_seqDyckEncode_mem_Icc {s m : ℕ}
    {tableP tableQ : (Fin s → ZMod 2) → (Fin m → ZMod 2)}
    (htableP : ∀ u, IsBoundedDyckWord 2 (tableP u))
    (htableQ : ∀ u, IsBoundedDyckWord 1 (tableQ u))
    (k : ℕ) (x : Fin (s * k) → ZMod 2) :
    ∀ i : Fin (m * k + 1),
      -1 ≤ Coding.rdsSeq (seqDyckEncode tableP tableQ k x) i ∧
        Coding.rdsSeq (seqDyckEncode tableP tableQ k x) i ≤ 2 := by
  induction k with
  | zero =>
      intro i
      simp [Coding.rdsSeq_apply]
  | succ k ih =>
      intro i
      rw [Coding.rdsSeq_apply, seqDyckEncode]
      set pref := seqDyckEncode tableP tableQ k (prefixBits x)
      set h := Coding.rdsPrefixSum pref (m * k)
      set blk := dyckLayerTable tableP tableQ h (lastBits x)
      have hh : -1 ≤ h ∧ h ≤ 2 := by
        simpa [Coding.rdsSeq_apply, h] using ih (prefixBits x) ⟨m * k, Nat.lt_succ_self _⟩
      have hblk := isBoundedDyckWord_dyckLayerTable htableP htableQ hh (lastBits x)
      by_cases him : i.1 ≤ m * k
      · rw [Coding.rdsPrefixSum_append_left pref blk i.1 him]
        simpa [Coding.rdsSeq_apply] using ih (prefixBits x) ⟨i.1, Nat.lt_succ_of_le him⟩
      · have hi2 : i.1 ≤ m * k + m := Nat.lt_succ_iff.mp i.2
        have hir : i.1 - m * k ≤ m := by omega
        have hieq : i.1 = m * k + (i.1 - m * k) := by omega
        rw [hieq, Coding.rdsPrefixSum_append_right pref blk (i.1 - m * k) hir]
        have hstep := (isBoundedDyckWord_iff h blk).mp hblk ⟨i.1 - m * k, Nat.lt_succ_of_le hir⟩
        simpa [Coding.rdsSeq_apply, h] using hstep

private lemma rdsDiscrepancy_seqDyckEncode_le {s m : ℕ}
    {tableP tableQ : (Fin s → ZMod 2) → (Fin m → ZMod 2)}
    (htableP : ∀ u, IsBoundedDyckWord 2 (tableP u))
    (htableQ : ∀ u, IsBoundedDyckWord 1 (tableQ u))
    (k : ℕ) (x : Fin (s * k) → ZMod 2) :
    Coding.rdsDiscrepancy (seqDyckEncode tableP tableQ k x) ≤ 3 := by
  have h := Coding.rdsDiscrepancy_le_of_mem_Icc (seqDyckEncode tableP tableQ k x)
    (rdsSeq_seqDyckEncode_mem_Icc htableP htableQ k x)
  omega

private lemma seqDyckEncode_mem_stronglyLocallyBalancedWords {s m : ℕ}
    {tableP tableQ : (Fin s → ZMod 2) → (Fin m → ZMod 2)}
    (htableP : ∀ u, IsBoundedDyckWord 2 (tableP u))
    (htableQ : ∀ u, IsBoundedDyckWord 1 (tableQ u))
    (k : ℕ) (x : Fin (s * k) → ZMod 2) :
    seqDyckEncode tableP tableQ k x ∈ Coding.stronglyLocallyBalancedWords (m * k) 4 1 := by
  rw [Coding.mem_stronglyLocallyBalancedWords]
  refine Coding.isStronglyLocallyBalanced_of_rdsDiscrepancy_le (ℓ := 4) (δ := 1) ?_
  have h := rdsDiscrepancy_seqDyckEncode_le htableP htableQ k x
  omega

private lemma seqDyckDecode_seqDyckEncode {s m : ℕ}
    (tableP tableQ : (Fin s → ZMod 2) → (Fin m → ZMod 2))
    (invLayer : ℤ → (Fin m → ZMod 2) → (Fin s → ZMod 2))
    (hinv : ∀ h u, invLayer h (dyckLayerTable tableP tableQ h u) = u)
    (k : ℕ) (x : Fin (s * k) → ZMod 2) :
    seqDyckDecode invLayer k (seqDyckEncode tableP tableQ k x) = x := by
  induction k with
  | zero =>
      ext i
      exact Fin.elim0 i
  | succ k ih =>
      rw [seqDyckEncode, seqDyckDecode]
      rw [prefixBits_append, lastBits_append, ih (prefixBits x), hinv]
      exact append_prefixBits_lastBits x

/-- Noncomputable injection from `Fin s → ZMod 2` into a finset `S` of cardinality at least
`2 ^ s`. -/
noncomputable def dyckTableOfCardLe {s m : ℕ} (S : Finset (Fin m → ZMod 2))
    (hle : 2 ^ s ≤ S.card) (u : Fin s → ZMod 2) : Fin m → ZMod 2 :=
  let e1 : (Fin s → ZMod 2) ≃ Fin (2 ^ s) :=
    Fintype.equivFinOfCardEq (by simp)
  let e2 : { w : Fin m → ZMod 2 // w ∈ S } ≃ Fin S.card :=
    Fintype.equivFinOfCardEq (Fintype.card_coe S)
  (e2.symm (Fin.castLE hle (e1 u))).1

private lemma dyckTableOfCardLe_mem {s m : ℕ} (S : Finset (Fin m → ZMod 2))
    (hle : 2 ^ s ≤ S.card) (u : Fin s → ZMod 2) :
    dyckTableOfCardLe S hle u ∈ S :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe S) |>.symm
    (Fin.castLE hle (Fintype.equivFinOfCardEq (by simp) u))).2

private lemma dyckTableOfCardLe_inj {s m : ℕ} (S : Finset (Fin m → ZMod 2))
    (hle : 2 ^ s ≤ S.card) :
    Function.Injective (dyckTableOfCardLe S hle) := by
  let e1 : (Fin s → ZMod 2) ≃ Fin (2 ^ s) := Fintype.equivFinOfCardEq (by simp)
  let e2 : { w : Fin m → ZMod 2 // w ∈ S } ≃ Fin S.card :=
    Fintype.equivFinOfCardEq (Fintype.card_coe S)
  exact Subtype.coe_injective.comp
    (e2.symm.injective.comp ((Fin.castLE_injective hle).comp e1.injective))

end SequentialDyckEngine

section RateThreeFifthsScheme

/-- Explicit list of the `8` length-`5` bounded Dyck words starting at layer `2`. -/
def dyckThreeFiveWordsP : Fin 8 → (Fin 5 → ZMod 2)
  | 0 => ![0, 1, 0, 1, 0]
  | 1 => ![0, 1, 0, 0, 1]
  | 2 => ![0, 1, 0, 0, 0]
  | 3 => ![0, 0, 1, 1, 0]
  | 4 => ![0, 0, 1, 0, 1]
  | 5 => ![0, 0, 1, 0, 0]
  | 6 => ![0, 0, 0, 1, 1]
  | 7 => ![0, 0, 0, 1, 0]

/-- Each of the `8` exhibited words belongs to `boundedDyckWords 2 5`. -/
theorem dyckThreeFiveWordsP_mem (i : Fin 8) :
    dyckThreeFiveWordsP i ∈ boundedDyckWords 2 5 := by
  revert i
  decide

/-- The `8` exhibited length-`5` bounded Dyck words starting at layer `2` are pairwise distinct. -/
theorem dyckThreeFiveWordsP_injective : Function.Injective dyckThreeFiveWordsP := by
  decide

/-- Exact enumeration of `boundedDyckWords 2 5` as the `8` exhibited words. -/
theorem boundedDyckWords_two_five_eq :
    boundedDyckWords 2 5 =
      {![0, 1, 0, 1, 0], ![0, 1, 0, 0, 1], ![0, 1, 0, 0, 0], ![0, 0, 1, 1, 0],
       ![0, 0, 1, 0, 1], ![0, 0, 1, 0, 0], ![0, 0, 0, 1, 1], ![0, 0, 0, 1, 0]} := by
  decide

/-- Exact count `p(5) = 8`. -/
theorem dyckCountP_five : dyckCountP 5 = 8 := by
  rw [dyckCountP_eq_fib 5 (by decide)]
  decide

/-- Exact count `q(5) = 13`. -/
theorem dyckCountQ_five : dyckCountQ 5 = 13 := by
  rw [dyckCountQ_eq_fib 5 (by decide)]
  decide

/-- Eight length-`5` bounded Dyck words starting at layer `1`. -/
def dyckThreeFiveWordsQ : Fin 8 → (Fin 5 → ZMod 2)
  | 0 => ![1, 0, 1, 0, 1]
  | 1 => ![1, 0, 1, 0, 0]
  | 2 => ![1, 0, 0, 1, 1]
  | 3 => ![1, 0, 0, 1, 0]
  | 4 => ![1, 0, 0, 0, 1]
  | 5 => ![0, 1, 1, 0, 1]
  | 6 => ![0, 1, 1, 0, 0]
  | 7 => ![0, 1, 0, 1, 1]

/-- Canonical index in `Fin 8` of a `3`-bit word `u : Fin 3 → ZMod 2`. -/
def bitsToFin3 (u : Fin 3 → ZMod 2) : Fin 8 :=
  ⟨(u 0).val * 4 + (u 1).val * 2 + (u 2).val, by
    have h0 := Coding.zmod_two_val_le_one (u 0)
    have h1 := Coding.zmod_two_val_le_one (u 1)
    have h2 := Coding.zmod_two_val_le_one (u 2)
    omega⟩

/-- Canonical `3`-bit word corresponding to an index `i : Fin 8`. -/
def fin3ToBits (i : Fin 8) : Fin 3 → ZMod 2 :=
  ![((i.1 / 4 : ℕ) : ZMod 2), (((i.1 / 2) % 2 : ℕ) : ZMod 2), ((i.1 % 2 : ℕ) : ZMod 2)]

private lemma fin3ToBits_bitsToFin3 (u : Fin 3 → ZMod 2) : fin3ToBits (bitsToFin3 u) = u := by
  revert u
  decide

/-- Layer-`2` encoding table for the `3k → 5k` scheme. -/
def dyckThreeFiveTableP (u : Fin 3 → ZMod 2) : Fin 5 → ZMod 2 :=
  dyckThreeFiveWordsP (bitsToFin3 u)

/-- Definitional unfolding of `dyckThreeFiveTableP`. -/
lemma dyckThreeFiveTableP_def (u : Fin 3 → ZMod 2) :
    dyckThreeFiveTableP u = dyckThreeFiveWordsP (bitsToFin3 u) := by
  rfl

/-- Layer-`1` encoding table for the `3k → 5k` scheme. -/
def dyckThreeFiveTableQ (u : Fin 3 → ZMod 2) : Fin 5 → ZMod 2 :=
  dyckThreeFiveWordsQ (bitsToFin3 u)

/-- Definitional unfolding of `dyckThreeFiveTableQ`. -/
lemma dyckThreeFiveTableQ_def (u : Fin 3 → ZMod 2) :
    dyckThreeFiveTableQ u = dyckThreeFiveWordsQ (bitsToFin3 u) := by
  rfl

private lemma isBoundedDyckWord_dyckThreeFiveTableP (u : Fin 3 → ZMod 2) :
    IsBoundedDyckWord 2 (dyckThreeFiveTableP u) := by
  revert u
  decide

private lemma isBoundedDyckWord_dyckThreeFiveTableQ (u : Fin 3 → ZMod 2) :
    IsBoundedDyckWord 1 (dyckThreeFiveTableQ u) := by
  revert u
  decide

private lemma dyckThreeFiveTableP_injective : Function.Injective dyckThreeFiveTableP := by
  decide

private lemma dyckThreeFiveTableQ_injective : Function.Injective dyckThreeFiveTableQ := by
  decide

/-- Layer-dependent block decoder for the `3k → 5k` scheme. -/
def invBlock35 (h : ℤ) (v : Fin 5 → ZMod 2) : Fin 3 → ZMod 2 :=
  let f := dyckLayerTable dyckThreeFiveTableP dyckThreeFiveTableQ h
  let S := Finset.univ.filter (fun i : Fin 8 ↦ f (fin3ToBits i) = v)
  fin3ToBits (if hne : S.Nonempty then S.min' hne else 0)

private lemma invBlock35_leftInverse (h : ℤ) (u : Fin 3 → ZMod 2) :
    invBlock35 h (dyckLayerTable dyckThreeFiveTableP dyckThreeFiveTableQ h u) = u := by
  dsimp only [invBlock35]
  set f := dyckLayerTable dyckThreeFiveTableP dyckThreeFiveTableQ h
  set S := Finset.univ.filter (fun i : Fin 8 ↦ f (fin3ToBits i) = f u)
  have hmem : bitsToFin3 u ∈ S := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by rw [fin3ToBits_bitsToFin3]⟩
  split_ifs with hne
  · have hmin_mem : S.min' hne ∈ S := Finset.min'_mem S hne
    rw [Finset.mem_filter] at hmin_mem
    exact dyckLayerTable_injective dyckThreeFiveTableP_injective dyckThreeFiveTableQ_injective h
      hmin_mem.2
  · exact False.elim (hne ⟨bitsToFin3 u, hmem⟩)

/-- Explicit rate-`0.6` (`3k → 5k`) sequential bounded-Dyck encoder. -/
def dyckThreeFiveEncode {k : ℕ} (x : Fin (3 * k) → ZMod 2) : Fin (5 * k) → ZMod 2 :=
  seqDyckEncode dyckThreeFiveTableP dyckThreeFiveTableQ k x

/-- Definitional unfolding of `dyckThreeFiveEncode`. -/
lemma dyckThreeFiveEncode_def {k : ℕ} (x : Fin (3 * k) → ZMod 2) :
    dyckThreeFiveEncode x = seqDyckEncode dyckThreeFiveTableP dyckThreeFiveTableQ k x := by
  rfl

/-- Explicit rate-`0.6` (`5k → 3k`) sequential bounded-Dyck decoder. -/
def dyckThreeFiveDecode {k : ℕ} (y : Fin (5 * k) → ZMod 2) : Fin (3 * k) → ZMod 2 :=
  seqDyckDecode invBlock35 k y

/-- Definitional unfolding of `dyckThreeFiveDecode`. -/
lemma dyckThreeFiveDecode_def {k : ℕ} (y : Fin (5 * k) → ZMod 2) :
    dyckThreeFiveDecode y = seqDyckDecode invBlock35 k y := by
  rfl

/-- `dyckThreeFiveDecode` is a left inverse to `dyckThreeFiveEncode`. -/
theorem dyckThreeFiveDecode_dyckThreeFiveEncode {k : ℕ} (x : Fin (3 * k) → ZMod 2) :
    dyckThreeFiveDecode (dyckThreeFiveEncode x) = x :=
  seqDyckDecode_seqDyckEncode dyckThreeFiveTableP dyckThreeFiveTableQ invBlock35
    invBlock35_leftInverse k x

/-- Every entry of `RDS(dyckThreeFiveEncode x)` lies in `[-1, 2]`. -/
theorem rdsSeq_dyckThreeFiveEncode_mem_Icc {k : ℕ} (x : Fin (3 * k) → ZMod 2) :
    ∀ i : Fin (5 * k + 1),
      -1 ≤ Coding.rdsSeq (dyckThreeFiveEncode x) i ∧
        Coding.rdsSeq (dyckThreeFiveEncode x) i ≤ 2 :=
  rdsSeq_seqDyckEncode_mem_Icc isBoundedDyckWord_dyckThreeFiveTableP
    isBoundedDyckWord_dyckThreeFiveTableQ k x

/-- The running digital sum discrepancy of `dyckThreeFiveEncode x` is at most `3`. -/
theorem rdsDiscrepancy_dyckThreeFiveEncode_le {k : ℕ} (x : Fin (3 * k) → ZMod 2) :
    Coding.rdsDiscrepancy (dyckThreeFiveEncode x) ≤ 3 :=
  rdsDiscrepancy_seqDyckEncode_le isBoundedDyckWord_dyckThreeFiveTableP
    isBoundedDyckWord_dyckThreeFiveTableQ k x

/-- For every `x`, `dyckThreeFiveEncode x` is strongly `(4, 1)`-locally balanced. -/
theorem dyckThreeFiveEncode_mem_stronglyLocallyBalancedWords {k : ℕ}
    (x : Fin (3 * k) → ZMod 2) :
    dyckThreeFiveEncode x ∈ Coding.stronglyLocallyBalancedWords (5 * k) 4 1 :=
  seqDyckEncode_mem_stronglyLocallyBalancedWords isBoundedDyckWord_dyckThreeFiveTableP
    isBoundedDyckWord_dyckThreeFiveTableQ k x

end RateThreeFifthsScheme

section GeneralDyckSchemeAndTable

/-- For every `s : ℕ`, there exists a positive block length `m` with `2^s ≤ p(m)` and
`2^s ≤ q(m)`. -/
theorem exists_dyckCount_ge (s : ℕ) :
    ∃ m : ℕ, 0 < m ∧ 2 ^ s ≤ dyckCountP m ∧ 2 ^ s ≤ dyckCountQ m := by
  refine ⟨max 4 (2 ^ s), by omega, ?_, ?_⟩
  · have hpos : 0 < max 4 (2 ^ s) := by omega
    rw [dyckCountP_eq_fib _ hpos]
    have hfive : 5 ≤ max 4 (2 ^ s) + 1 := by omega
    have hfib := Nat.le_fib_self hfive
    omega
  · have hpos : 0 < max 4 (2 ^ s) := by omega
    rw [dyckCountQ_eq_fib _ hpos]
    have hfive : 5 ≤ max 4 (2 ^ s) + 2 := by omega
    have hfib := Nat.le_fib_self hfive
    omega

/-- Minimum positive block length `m` such that `p(m) ≥ 2^s` and `q(m) ≥ 2^s`. -/
def dyckMinBlockLen (s : ℕ) : ℕ :=
  Nat.find (exists_dyckCount_ge s)

/-- Definitional unfolding of `dyckMinBlockLen`. -/
lemma dyckMinBlockLen_def (s : ℕ) :
    dyckMinBlockLen s = Nat.find (exists_dyckCount_ge s) := by
  rfl

/-- For every `s : ℕ`, there exists a positive integer `m` with `2^s ≤ F_{m+1}`. -/
theorem exists_fib_succ_ge (s : ℕ) : ∃ m : ℕ, 0 < m ∧ 2 ^ s ≤ Nat.fib (m + 1) := by
  refine ⟨max 4 (2 ^ s), by omega, ?_⟩
  have hfib := Nat.le_fib_self (n := max 4 (2 ^ s) + 1) (by omega)
  omega

/-- `dyckMinBlockLen s` equals the smallest positive `m` such that `2^s ≤ F_{m+1}`. -/
theorem dyckMinBlockLen_eq_find_fib (s : ℕ) :
    dyckMinBlockLen s = Nat.find (exists_fib_succ_ge s) := by
  rw [dyckMinBlockLen_def, Nat.find_eq_iff]
  set m := Nat.find (exists_fib_succ_ge s)
  have hm : 0 < m ∧ 2 ^ s ≤ Nat.fib (m + 1) := Nat.find_spec (exists_fib_succ_ge s)
  refine ⟨⟨hm.1, ?_, ?_⟩, ?_⟩
  · rw [dyckCountP_eq_fib m hm.1]
    exact hm.2
  · rw [dyckCountQ_eq_fib m hm.1]
    exact le_trans hm.2 Nat.fib_le_fib_succ
  · intro n hn ⟨hn_pos, hnP, _⟩
    rw [dyckCountP_eq_fib n hn_pos] at hnP
    exact Nat.find_min (exists_fib_succ_ge s) hn ⟨hn_pos, hnP⟩

/-- `dyckMinBlockLen s` is strictly positive. -/
theorem dyckMinBlockLen_pos (s : ℕ) : 0 < dyckMinBlockLen s := by
  exact (Nat.find_spec (exists_dyckCount_ge s)).1

/-- At block length `dyckMinBlockLen s`, `2^s ≤ p(dyckMinBlockLen s)`. -/
theorem two_pow_le_dyckCountP_dyckMinBlockLen (s : ℕ) :
    2 ^ s ≤ dyckCountP (dyckMinBlockLen s) := by
  exact (Nat.find_spec (exists_dyckCount_ge s)).2.1

/-- At block length `dyckMinBlockLen s`, `2^s ≤ q(dyckMinBlockLen s)`. -/
theorem two_pow_le_dyckCountQ_dyckMinBlockLen (s : ℕ) :
    2 ^ s ≤ dyckCountQ (dyckMinBlockLen s) := by
  exact (Nat.find_spec (exists_dyckCount_ge s)).2.2

/-- Layer-`2` encoding table of block length `dyckMinBlockLen s` for input block length `s`. -/
noncomputable def dyckPathTableP (s : ℕ) :
    (Fin s → ZMod 2) → (Fin (dyckMinBlockLen s) → ZMod 2) :=
  dyckTableOfCardLe (boundedDyckWords 2 (dyckMinBlockLen s))
    (two_pow_le_dyckCountP_dyckMinBlockLen s)

/-- Layer-`1` encoding table of block length `dyckMinBlockLen s` for input block length `s`. -/
noncomputable def dyckPathTableQ (s : ℕ) :
    (Fin s → ZMod 2) → (Fin (dyckMinBlockLen s) → ZMod 2) :=
  dyckTableOfCardLe (boundedDyckWords 1 (dyckMinBlockLen s))
    (two_pow_le_dyckCountQ_dyckMinBlockLen s)

private lemma isBoundedDyckWord_dyckPathTableP (s : ℕ) (u : Fin s → ZMod 2) :
    IsBoundedDyckWord 2 (dyckPathTableP s u) :=
  (mem_boundedDyckWords).mp (dyckTableOfCardLe_mem _ _ u)

private lemma isBoundedDyckWord_dyckPathTableQ (s : ℕ) (u : Fin s → ZMod 2) :
    IsBoundedDyckWord 1 (dyckPathTableQ s u) :=
  (mem_boundedDyckWords).mp (dyckTableOfCardLe_mem _ _ u)

private lemma dyckPathTableP_injective (s : ℕ) : Function.Injective (dyckPathTableP s) :=
  dyckTableOfCardLe_inj _ _

private lemma dyckPathTableQ_injective (s : ℕ) : Function.Injective (dyckPathTableQ s) :=
  dyckTableOfCardLe_inj _ _

/-- General sequential bounded-Dyck encoder mapping `s * k` bits to `dyckMinBlockLen s * k`
bits. -/
noncomputable def dyckPathEncode (s k : ℕ) (x : Fin (s * k) → ZMod 2) :
    Fin (dyckMinBlockLen s * k) → ZMod 2 :=
  seqDyckEncode (dyckPathTableP s) (dyckPathTableQ s) k x

/-- Definitional unfolding of `dyckPathEncode`. -/
lemma dyckPathEncode_def (s k : ℕ) (x : Fin (s * k) → ZMod 2) :
    dyckPathEncode s k x = seqDyckEncode (dyckPathTableP s) (dyckPathTableQ s) k x := by
  rfl

/-- General sequential bounded-Dyck decoder inverting `dyckPathEncode s k`. -/
noncomputable def dyckPathDecode (s k : ℕ) (y : Fin (dyckMinBlockLen s * k) → ZMod 2) :
    Fin (s * k) → ZMod 2 :=
  seqDyckDecode
    (fun h ↦ Function.invFun (dyckLayerTable (dyckPathTableP s) (dyckPathTableQ s) h)) k y

/-- Definitional unfolding of `dyckPathDecode`. -/
lemma dyckPathDecode_def (s k : ℕ) (y : Fin (dyckMinBlockLen s * k) → ZMod 2) :
    dyckPathDecode s k y =
      seqDyckDecode
        (fun h ↦ Function.invFun (dyckLayerTable (dyckPathTableP s) (dyckPathTableQ s) h)) k y := by
  rfl

/-- `dyckPathDecode s k` is a left inverse to `dyckPathEncode s k`. -/
theorem dyckPathDecode_dyckPathEncode (s k : ℕ) (x : Fin (s * k) → ZMod 2) :
    dyckPathDecode s k (dyckPathEncode s k x) = x := by
  refine seqDyckDecode_seqDyckEncode (dyckPathTableP s) (dyckPathTableQ s)
    (fun h ↦ Function.invFun (dyckLayerTable (dyckPathTableP s) (dyckPathTableQ s) h)) ?_ k x
  intro h u
  exact Function.leftInverse_invFun
    (dyckLayerTable_injective (dyckPathTableP_injective s) (dyckPathTableQ_injective s) h) u

/-- Every entry of `RDS(dyckPathEncode s k x)` lies in `[-1, 2]`. -/
theorem rdsSeq_dyckPathEncode_mem_Icc (s k : ℕ) (x : Fin (s * k) → ZMod 2) :
    ∀ i : Fin (dyckMinBlockLen s * k + 1),
      -1 ≤ Coding.rdsSeq (dyckPathEncode s k x) i ∧
        Coding.rdsSeq (dyckPathEncode s k x) i ≤ 2 :=
  rdsSeq_seqDyckEncode_mem_Icc (isBoundedDyckWord_dyckPathTableP s)
    (isBoundedDyckWord_dyckPathTableQ s) k x

/-- The running digital sum discrepancy of `dyckPathEncode s k x` is at most `3`. -/
theorem rdsDiscrepancy_dyckPathEncode_le (s k : ℕ) (x : Fin (s * k) → ZMod 2) :
    Coding.rdsDiscrepancy (dyckPathEncode s k x) ≤ 3 :=
  rdsDiscrepancy_seqDyckEncode_le (isBoundedDyckWord_dyckPathTableP s)
    (isBoundedDyckWord_dyckPathTableQ s) k x

/-- For every `x`, `dyckPathEncode s k x` is strongly `(4, 1)`-locally balanced. -/
theorem dyckPathEncode_mem_stronglyLocallyBalancedWords (s k : ℕ) (x : Fin (s * k) → ZMod 2) :
    dyckPathEncode s k x ∈ Coding.stronglyLocallyBalancedWords (dyckMinBlockLen s * k) 4 1 :=
  seqDyckEncode_mem_stronglyLocallyBalancedWords (isBoundedDyckWord_dyckPathTableP s)
    (isBoundedDyckWord_dyckPathTableQ s) k x

/-- Minimal block length `m = 4` for `s = 2`. -/
theorem dyckMinBlockLen_two : dyckMinBlockLen 2 = 4 := by
  rw [dyckMinBlockLen_eq_find_fib, Nat.find_eq_iff]
  decide

/-- Minimal block length `m = 5` for `s = 3`. -/
theorem dyckMinBlockLen_three : dyckMinBlockLen 3 = 5 := by
  rw [dyckMinBlockLen_eq_find_fib, Nat.find_eq_iff]
  decide

/-- Minimal block length `m = 7` for `s = 4`. -/
theorem dyckMinBlockLen_four : dyckMinBlockLen 4 = 7 := by
  rw [dyckMinBlockLen_eq_find_fib, Nat.find_eq_iff]
  decide

/-- Minimal block length `m = 8` for `s = 5`. -/
theorem dyckMinBlockLen_five : dyckMinBlockLen 5 = 8 := by
  rw [dyckMinBlockLen_eq_find_fib, Nat.find_eq_iff]
  decide

/-- Minimal block length `m = 10` for `s = 6`. -/
theorem dyckMinBlockLen_six : dyckMinBlockLen 6 = 10 := by
  rw [dyckMinBlockLen_eq_find_fib, Nat.find_eq_iff]
  decide

/-- Minimal block length `m = 11` for `s = 7`. -/
theorem dyckMinBlockLen_seven : dyckMinBlockLen 7 = 11 := by
  rw [dyckMinBlockLen_eq_find_fib, Nat.find_eq_iff]
  decide

/-- Minimal block length `m = 13` for `s = 8`. -/
theorem dyckMinBlockLen_eight : dyckMinBlockLen 8 = 13 := by
  rw [dyckMinBlockLen_eq_find_fib, Nat.find_eq_iff]
  decide

/-- Minimal block length `m = 14` for `s = 9`. -/
theorem dyckMinBlockLen_nine : dyckMinBlockLen 9 = 14 := by
  rw [dyckMinBlockLen_eq_find_fib, Nat.find_eq_iff]
  decide

/-- Minimal block length `m = 16` for `s = 10`. -/
theorem dyckMinBlockLen_ten : dyckMinBlockLen 10 = 16 := by
  rw [dyckMinBlockLen_eq_find_fib, Nat.find_eq_iff]
  decide

/-- Minimal block length `m = 17` for `s = 11`. -/
theorem dyckMinBlockLen_eleven : dyckMinBlockLen 11 = 17 := by
  rw [dyckMinBlockLen_eq_find_fib, Nat.find_eq_iff]
  decide

/-- Minimal block length `m = 18` for `s = 12`. -/
theorem dyckMinBlockLen_twelve : dyckMinBlockLen 12 = 18 := by
  rw [dyckMinBlockLen_eq_find_fib, Nat.find_eq_iff]
  decide

/-- Minimal block length `m = 20` for `s = 13`. -/
theorem dyckMinBlockLen_thirteen : dyckMinBlockLen 13 = 20 := by
  rw [dyckMinBlockLen_eq_find_fib, Nat.find_eq_iff]
  decide

/-- Minimal block length `m = 21` for `s = 14`. -/
theorem dyckMinBlockLen_fourteen : dyckMinBlockLen 14 = 21 := by
  rw [dyckMinBlockLen_eq_find_fib, Nat.find_eq_iff]
  decide

/-- Minimal block length `m = 23` for `s = 15`. -/
theorem dyckMinBlockLen_fifteen : dyckMinBlockLen 15 = 23 := by
  rw [dyckMinBlockLen_eq_find_fib, Nat.find_eq_iff]
  decide

/-- Verification of all `14` entries `(s, m)` for `2 ≤ s ≤ 15` in the minimal block-length
table. -/
theorem dyckMinBlockLen_table_two :
    dyckMinBlockLen 2 = 4 ∧ dyckMinBlockLen 3 = 5 ∧ dyckMinBlockLen 4 = 7 ∧
      dyckMinBlockLen 5 = 8 ∧ dyckMinBlockLen 6 = 10 ∧ dyckMinBlockLen 7 = 11 ∧
      dyckMinBlockLen 8 = 13 ∧ dyckMinBlockLen 9 = 14 ∧ dyckMinBlockLen 10 = 16 ∧
      dyckMinBlockLen 11 = 17 ∧ dyckMinBlockLen 12 = 18 ∧ dyckMinBlockLen 13 = 20 ∧
      dyckMinBlockLen 14 = 21 ∧ dyckMinBlockLen 15 = 23 :=
  ⟨dyckMinBlockLen_two, dyckMinBlockLen_three, dyckMinBlockLen_four, dyckMinBlockLen_five,
   dyckMinBlockLen_six, dyckMinBlockLen_seven, dyckMinBlockLen_eight, dyckMinBlockLen_nine,
   dyckMinBlockLen_ten, dyckMinBlockLen_eleven, dyckMinBlockLen_twelve, dyckMinBlockLen_thirteen,
   dyckMinBlockLen_fourteen, dyckMinBlockLen_fifteen⟩

private lemma fib_upper_goldenRatio (n : ℕ) : (Nat.fib n : ℝ) ≤ Real.goldenRatio ^ n := by
  have hlt : |Real.goldenConj| < 1 := by
    rw [abs_lt]
    exact ⟨Real.neg_one_lt_goldenConj, lt_trans Real.goldenConj_neg (by norm_num)⟩
  have hpow : |Real.goldenConj ^ n| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) hlt.le
  have hconj_ge : -(1 : ℝ) ≤ Real.goldenConj ^ n := (abs_le.mp hpow).1
  have hphi_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hfib := Real.coe_fib_eq n
  have hsq5 : (2 : ℝ) ≤ √5 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have hphi_ge1 : (1 : ℝ) ≤ Real.goldenRatio ^ n := one_le_pow₀ Real.one_lt_goldenRatio.le
  rw [hfib, div_le_iff₀ (by positivity)]
  nlinarith

private lemma fib_lower_goldenRatio (n : ℕ) (hn : 2 ≤ n) :
    Real.goldenRatio ^ n / 6 ≤ (Nat.fib n : ℝ) := by
  have hphi : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  have hpsi_abs : |Real.goldenConj| < 1 := by
    rw [abs_lt]
    exact ⟨Real.neg_one_lt_goldenConj, lt_trans Real.goldenConj_neg (by norm_num)⟩
  have hpow_psi : Real.goldenConj ^ n ≤ 1 := (abs_le.mp (by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hpsi_abs.le)).2
  have hphi_sq : (2 : ℝ) ≤ Real.goldenRatio ^ 2 := by
    rw [Real.goldenRatio_sq]
    linarith [Real.one_lt_goldenRatio]
  have hphi_n : (2 : ℝ) ≤ Real.goldenRatio ^ n := by
    calc (2 : ℝ) ≤ Real.goldenRatio ^ 2 := hphi_sq
      _ ≤ Real.goldenRatio ^ n := pow_le_pow_right₀ Real.one_lt_goldenRatio.le hn
  have hsq5 : √5 ≤ (3 : ℝ) := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hphi_nonneg : 0 ≤ Real.goldenRatio ^ n := pow_nonneg Real.goldenRatio_pos.le n
  have hfib := Real.coe_fib_eq n
  rw [hfib, div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith

private lemma dyckMinBlockLen_at_least_tendsto :
    Filter.Tendsto dyckMinBlockLen Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro M
  refine ⟨M + 2, fun s hs ↦ ?_⟩
  have hpow := two_pow_le_dyckCountP_dyckMinBlockLen s
  rw [dyckCountP_eq_fib _ (dyckMinBlockLen_pos s)] at hpow
  have hcast : (2 : ℝ) ^ s ≤ (Nat.fib (dyckMinBlockLen s + 1) : ℝ) := by exact_mod_cast hpow
  have hfib := fib_upper_goldenRatio (dyckMinBlockLen s + 1)
  have hle : (2 : ℝ) ^ s ≤ (2 : ℝ) ^ (dyckMinBlockLen s + 1) := by
    calc (2 : ℝ) ^ s ≤ Real.goldenRatio ^ (dyckMinBlockLen s + 1) := le_trans hcast hfib
      _ ≤ (2 : ℝ) ^ (dyckMinBlockLen s + 1) :=
          pow_le_pow_left₀ Real.goldenRatio_pos.le Real.goldenRatio_lt_two.le _
  have hnat : 2 ^ s ≤ 2 ^ (dyckMinBlockLen s + 1) := by exact_mod_cast hle
  have hs_le : s ≤ dyckMinBlockLen s + 1 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hnat
  omega

/-- The rate `s / dyckMinBlockLen s` of the sequential bounded-Dyck scheme converges to
`logb 2 Real.goldenRatio` (approximately `0.694`) as `s → ∞`. -/
theorem dyckMinBlockLen_rate_tendsto :
    Filter.Tendsto (fun s : ℕ ↦ (s : ℝ) / (dyckMinBlockLen s : ℝ))
      Filter.atTop (nhds (Real.logb 2 Real.goldenRatio)) := by
  set L := Real.logb 2 Real.goldenRatio
  have hphi_gt1 : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm_tend : Filter.Tendsto dyckMinBlockLen Filter.atTop Filter.atTop :=
    dyckMinBlockLen_at_least_tendsto
  have hlower : ∀ᶠ s : ℕ in Filter.atTop,
      L - (Real.logb 2 6 + 1) / (dyckMinBlockLen s : ℝ) ≤ (s : ℝ) / (dyckMinBlockLen s : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 2,
      hm_tend.eventually (Filter.eventually_ge_atTop 2)] with s hs2 hm2
    have hm_pos : 0 < dyckMinBlockLen s := dyckMinBlockLen_pos s
    have hmin_not : ¬ (2 ^ s ≤ dyckCountP (dyckMinBlockLen s - 1)) := by
      intro hle
      have hmin := Nat.find_min (exists_dyckCount_ge s)
        (Nat.sub_lt hm_pos (by decide : 0 < 1))
      have hm2' : 2 ≤ Nat.find (exists_dyckCount_ge s) := hm2
      exact hmin ⟨by omega, hle, le_trans hle (dyckCountP_le_dyckCountQ _)⟩
    have hlt : Nat.fib (dyckMinBlockLen s) < 2 ^ s := by
      have hfib : dyckCountP (dyckMinBlockLen s - 1) = Nat.fib (dyckMinBlockLen s) := by
        rw [(dyckCountP_and_Q_eq_fib (dyckMinBlockLen s - 1)).1, Nat.sub_add_cancel (by omega)]
      rw [← hfib]
      exact lt_of_not_ge hmin_not
    have hfib_low := fib_lower_goldenRatio (dyckMinBlockLen s) hm2
    have hlt_real : Real.goldenRatio ^ (dyckMinBlockLen s) / 6 < (2 : ℝ) ^ s :=
      lt_of_le_of_lt hfib_low (by exact_mod_cast hlt)
    have hlog := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) hlt_real
    have hlogL : Real.logb 2 (Real.goldenRatio ^ (dyckMinBlockLen s) / 6) =
        (dyckMinBlockLen s : ℝ) * L - Real.logb 2 6 := by
      rw [Real.logb_div (by positivity) (by norm_num), Real.logb_pow]
    have hlogR : Real.logb 2 ((2 : ℝ) ^ s) = (s : ℝ) := by
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    rw [hlogL, hlogR] at hlog
    have hm_real_pos : (0 : ℝ) < (dyckMinBlockLen s : ℝ) := by positivity
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hm_real_pos]
    linarith
  have hupper : ∀ᶠ s : ℕ in Filter.atTop,
      (s : ℝ) / (dyckMinBlockLen s : ℝ) ≤ L + L / (dyckMinBlockLen s : ℝ) := by
    filter_upwards [hm_tend.eventually (Filter.eventually_ge_atTop 1)] with s hm1
    have hpow := two_pow_le_dyckCountP_dyckMinBlockLen s
    rw [dyckCountP_eq_fib _ hm1] at hpow
    have hfib_up := fib_upper_goldenRatio (dyckMinBlockLen s + 1)
    have hle_real : (2 : ℝ) ^ s ≤ Real.goldenRatio ^ (dyckMinBlockLen s + 1) :=
      le_trans (by exact_mod_cast hpow) hfib_up
    have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hle_real
    have hlogL : Real.logb 2 ((2 : ℝ) ^ s) = (s : ℝ) := by
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    have hlogR : Real.logb 2 (Real.goldenRatio ^ (dyckMinBlockLen s + 1)) =
        ((dyckMinBlockLen s + 1 : ℕ) : ℝ) * L := by
      rw [Real.logb_pow]
    rw [hlogL, hlogR] at hlog
    have hm_real_pos : (0 : ℝ) < (dyckMinBlockLen s : ℝ) := by positivity
    rw [div_le_iff₀ hm_real_pos]
    push_cast at hlog
    have hm_ne : (dyckMinBlockLen s : ℝ) ≠ 0 := hm_real_pos.ne'
    calc (s : ℝ) ≤ ((dyckMinBlockLen s : ℝ) + 1) * L := hlog
      _ = (L + L / (dyckMinBlockLen s : ℝ)) * (dyckMinBlockLen s : ℝ) := by
          field_simp [hm_ne]
  have hm_real : Filter.Tendsto (fun s : ℕ ↦ (dyckMinBlockLen s : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp hm_tend
  have hlow_t : Filter.Tendsto
      (fun s : ℕ ↦ L - (Real.logb 2 6 + 1) / (dyckMinBlockLen s : ℝ))
      Filter.atTop (nhds L) := by
    have h0 := (tendsto_const_nhds (x := Real.logb 2 6 + 1)).div_atTop hm_real
    simpa using tendsto_const_nhds.sub h0
  have hupp_t : Filter.Tendsto
      (fun s : ℕ ↦ L + L / (dyckMinBlockLen s : ℝ)) Filter.atTop (nhds L) := by
    have h0 := (tendsto_const_nhds (x := L)).div_atTop hm_real
    simpa using tendsto_const_nhds.add h0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_t hupp_t hlower hupper

private lemma boundedDyckWords_zero_subset_rdsWords_three (n : ℕ) :
    boundedDyckWords 0 n ⊆ Coding.rdsWords n 3 := by
  intro w hw
  rw [mem_boundedDyckWords, isBoundedDyckWord_iff] at hw
  rw [Coding.mem_rdsWords, Coding.isRDSWord_def]
  have hmem : ∀ i : Fin (n + 1), (-1 : ℤ) ≤ Coding.rdsSeq w i ∧ Coding.rdsSeq w i ≤ 2 := by
    intro i
    have hi := hw i
    omega
  simpa using Coding.rdsDiscrepancy_le_of_mem_Icc w hmem

private lemma fib_le_card_rdsWords_three (n : ℕ) (hn : 1 ≤ n) :
    Nat.fib (n + 2) ≤ (Coding.rdsWords n 3).card := by
  rw [← dyckCountQ_eq_fib n hn, ← card_boundedDyckWords_zero n]
  exact Finset.card_le_card (boundedDyckWords_zero_subset_rdsWords_three n)

private lemma rdsWords_three_subset_union_boundedDyckWords (n : ℕ) :
    Coding.rdsWords n 3 ⊆
      (boundedDyckWords (-1) n ∪ boundedDyckWords 0 n) ∪
        (boundedDyckWords 1 n ∪ boundedDyckWords 2 n) := by
  intro w hw
  rw [Coding.mem_rdsWords, Coding.isRDSWord_def, Coding.rdsDiscrepancy_def] at hw
  have h0 := Coding.rdsMin_le_rdsSeq_le_rdsMax w 0
  simp only [Coding.rdsSeq_apply, Fin.val_zero, Coding.rdsPrefixSum_zero] at h0
  set h : ℤ := -1 - Coding.rdsMin w
  have hbd : IsBoundedDyckWord h w := by
    rw [isBoundedDyckWord_iff]
    intro i
    have hi := Coding.rdsMin_le_rdsSeq_le_rdsMax w i
    omega
  have hh : h = -1 ∨ h = 0 ∨ h = 1 ∨ h = 2 := by omega
  rcases hh with heq | heq | heq | heq <;>
    rw [heq] at hbd <;>
    simp only [Finset.mem_union, mem_boundedDyckWords, hbd, true_or, or_true]

private lemma card_rdsWords_three_le_four_mul_fib (n : ℕ) (hn : 1 ≤ n) :
    (Coding.rdsWords n 3).card ≤ 4 * Nat.fib (n + 2) := by
  have hsub := Finset.card_le_card (rdsWords_three_subset_union_boundedDyckWords n)
  have hu1 := Finset.card_union_le (boundedDyckWords (-1) n ∪ boundedDyckWords 0 n)
    (boundedDyckWords 1 n ∪ boundedDyckWords 2 n)
  have hu2 := Finset.card_union_le (boundedDyckWords (-1) n) (boundedDyckWords 0 n)
  have hu3 := Finset.card_union_le (boundedDyckWords 1 n) (boundedDyckWords 2 n)
  rw [card_boundedDyckWords_neg_one, card_boundedDyckWords_zero] at hu2
  rw [← dyckCountQ_def, ← dyckCountP_def] at hu3
  have hpq := dyckCountP_le_dyckCountQ n
  have hq := dyckCountQ_eq_fib n hn
  omega

private lemma tendsto_logb_card_rdsWords_three_div :
    Filter.Tendsto
      (fun n : ℕ ↦ Real.logb 2 ((Coding.rdsWords n 3).card : ℝ) / (n : ℝ))
      Filter.atTop (nhds (Real.logb 2 Real.goldenRatio)) := by
  set L := Real.logb 2 Real.goldenRatio
  have hlower : ∀ᶠ n : ℕ in Filter.atTop,
      L + (2 * L - Real.logb 2 6) / (n : ℝ) ≤
        Real.logb 2 ((Coding.rdsWords n 3).card : ℝ) / (n : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hfib_low := fib_lower_goldenRatio (n + 2) (by omega)
    have hcard_low : (Nat.fib (n + 2) : ℝ) ≤ ((Coding.rdsWords n 3).card : ℝ) := by
      exact_mod_cast fib_le_card_rdsWords_three n hn
    have hle_real : Real.goldenRatio ^ (n + 2) / 6 ≤ ((Coding.rdsWords n 3).card : ℝ) :=
      le_trans hfib_low hcard_low
    have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hle_real
    have hlogL : Real.logb 2 (Real.goldenRatio ^ (n + 2) / 6) =
        ((n : ℝ) + 2) * L - Real.logb 2 6 := by
      rw [Real.logb_div (by positivity) (by norm_num), Real.logb_pow]
      push_cast
      rfl
    rw [hlogL] at hlog
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    rw [le_div_iff₀ hn_pos]
    calc (L + (2 * L - Real.logb 2 6) / (n : ℝ)) * (n : ℝ)
        = ((n : ℝ) + 2) * L - Real.logb 2 6 := by field_simp [hn_ne]; ring
      _ ≤ Real.logb 2 ((Coding.rdsWords n 3).card : ℝ) := hlog
  have hupper : ∀ᶠ n : ℕ in Filter.atTop,
      Real.logb 2 ((Coding.rdsWords n 3).card : ℝ) / (n : ℝ) ≤
        L + (2 + 2 * L) / (n : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hpos_nat : 1 ≤ (Coding.rdsWords n 3).card := by
      have hfib_pos : 0 < Nat.fib (n + 2) := Nat.fib_pos.mpr (by omega)
      exact le_trans hfib_pos (fib_le_card_rdsWords_three n hn)
    have hpos : (0 : ℝ) < ((Coding.rdsWords n 3).card : ℝ) := by exact_mod_cast hpos_nat
    have hcard_up : ((Coding.rdsWords n 3).card : ℝ) ≤ 4 * (Nat.fib (n + 2) : ℝ) := by
      exact_mod_cast card_rdsWords_three_le_four_mul_fib n hn
    have hfib_up := fib_upper_goldenRatio (n + 2)
    have hle_real : ((Coding.rdsWords n 3).card : ℝ) ≤ 4 * Real.goldenRatio ^ (n + 2) :=
      le_trans hcard_up (by linarith)
    have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) hpos hle_real
    have hlog4 : Real.logb 2 4 = 2 := by
      have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [h4, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
      norm_num
    have hlogR : Real.logb 2 (4 * Real.goldenRatio ^ (n + 2)) = 2 + ((n : ℝ) + 2) * L := by
      rw [Real.logb_mul (by norm_num) (by positivity), hlog4, Real.logb_pow]
      push_cast
      rfl
    rw [hlogR] at hlog
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    rw [div_le_iff₀ hn_pos]
    calc Real.logb 2 ((Coding.rdsWords n 3).card : ℝ)
        ≤ 2 + ((n : ℝ) + 2) * L := hlog
      _ = (L + (2 + 2 * L) / (n : ℝ)) * (n : ℝ) := by field_simp [hn_ne]; ring
  have hlow_t : Filter.Tendsto
      (fun n : ℕ ↦ L + (2 * L - Real.logb 2 6) / (n : ℝ)) Filter.atTop (nhds L) := by
    have h0 := (tendsto_const_nhds (x := 2 * L - Real.logb 2 6)).div_atTop
      tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.add h0
  have hupp_t : Filter.Tendsto
      (fun n : ℕ ↦ L + (2 + 2 * L) / (n : ℝ)) Filter.atTop (nhds L) := by
    have h0 := (tendsto_const_nhds (x := 2 + 2 * L)).div_atTop tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.add h0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_t hupp_t hlower hupper

/-- Exact `3`-RDS capacity `ℂ_RDS(3) = logb 2 Real.goldenRatio` (`≈ 0.694`, Section II line 130). -/
theorem rdsCapacity_three : Coding.rdsCapacity 3 = Real.logb 2 Real.goldenRatio := by
  rw [Coding.rdsCapacity_def]
  exact tendsto_logb_card_rdsWords_three_div.limsup_eq

/-- Exact `δ = 1` strongly locally balanced capacity `ℂ(≥ ℓ, 1) = logb 2 Real.goldenRatio`
for every positive even window length `ℓ` (Section II line 130). -/
theorem stronglyLocallyBalancedCapacity_one {ℓ : ℕ} (hℓ_pos : 0 < ℓ) (hℓ_even : Even ℓ) :
    Coding.stronglyLocallyBalancedCapacity ℓ 1 = Real.logb 2 Real.goldenRatio := by
  rw [stronglyLocallyBalancedCapacity_eq_rdsCapacity hℓ_pos hℓ_even (by decide)]
  simpa using rdsCapacity_three

/-- Asymptotic optimality of Construction 1: its code rate
`s / dyckMinBlockLen s` converges to the capacity `ℂ(≥ 4, 1)` as `s → ∞`. -/
theorem dyckMinBlockLen_rate_tendsto_capacity :
    Filter.Tendsto (fun s : ℕ ↦ (s : ℝ) / (dyckMinBlockLen s : ℝ))
      Filter.atTop (nhds (Coding.stronglyLocallyBalancedCapacity 4 1)) := by
  rw [stronglyLocallyBalancedCapacity_one (by decide) (by decide)]
  exact dyckMinBlockLen_rate_tendsto

end GeneralDyckSchemeAndTable

end Papers.arxiv_2201_12238
