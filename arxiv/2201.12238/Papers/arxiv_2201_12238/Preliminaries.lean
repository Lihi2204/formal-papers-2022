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

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Max
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preliminaries on Locally Balanced Constraints and Running Digital Sums

This module formalizes Section II of Wang, Lu, Lan, Ge, and Zhang,
*Coding schemes for locally balanced constraints* (`arXiv:2201.12238v1`).

## Main declarations

- Re-exported Section II definitions on binary words (`Fin n → ZMod 2`):
  `IsLocallyBalanced`, `IsStronglyLocallyBalanced`, `locallyBalancedWords`,
  `stronglyLocallyBalancedWords`, `locallyBalancedCapacity`, `stronglyLocallyBalancedCapacity`,
  `rdsSeq`, `rdsDiscrepancy`, `IsRDSWord`, `rdsWords`, `rdsCapacity`, and
  `locallyBalancedDeBruijnDigraph`.
- De Bruijn subgraph vertex/edge characterizations and alternating non-vacuity witnesses:
  `locallyBalancedDeBruijnDigraph_vertex_iff`,
  `locallyBalancedDeBruijnDigraph_adj_iff_drop_eq_take`,
  `locallyBalancedDeBruijnDigraph_adj_iff_coord`, `alternatingDeBruijnVertex`,
  `shiftedAlternatingDeBruijnVertex`, and `alternatingDeBruijnVertex_adj_shifted`.
- Worked RDS example: `exampleRDSWord`, `rdsSeq_exampleRDSWord`,
  `rdsDiscrepancy_exampleRDSWord`.
- Exact capacity entry for $(4, 2)$-locally balanced words:
  `isLocallyBalanced_four_two`, `locallyBalancedWords_four_two`,
  `card_locallyBalancedWords_four_two`, `locallyBalancedCapacity_four_two`.
- Parity bridge and capacity equality between strongly $(\ell, \delta)$-locally balanced words and
  $(2\delta + 1)$-RDS words: `rdsWords_subset_stronglyLocallyBalancedWords`,
  `rdsCapacity_le_stronglyLocallyBalancedCapacity`, and
  `stronglyLocallyBalancedCapacity_eq_rdsCapacity`.

## Source correspondence

Corresponds to Section II (Definitions 1–5 and Table 1, lines 80–131) of
`Coding-for-locally-balanced-ISIT.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_12238

section SectionIIDefinitions

/-- A vertex `u` of the binary de Bruijn digraph of order `ℓ` belongs to
`locallyBalancedDeBruijnDigraph ℓ δ` iff its tuple representation lies in
`locallyBalancedWords ℓ ℓ δ`. -/
theorem locallyBalancedDeBruijnDigraph_vertex_iff {ℓ δ : ℕ} (u : DeBruijnVertex (ZMod 2) ℓ) :
    Coding.IsLocallyBalanced ℓ δ (DeBruijnVertex.equivTuple (ZMod 2) ℓ u) ↔
      DeBruijnVertex.equivTuple (ZMod 2) ℓ u ∈ Coding.locallyBalancedWords ℓ ℓ δ :=
  Coding.mem_locallyBalancedWords.symm

/-- For `1 ≤ ℓ`, directed edges in `locallyBalancedDeBruijnDigraph ℓ δ` are characterized by
`u.1.val.drop 1 = v.1.val.take (ℓ - 1)`. -/
theorem locallyBalancedDeBruijnDigraph_adj_iff_drop_eq_take {ℓ δ : ℕ} (hℓ : 1 ≤ ℓ)
    (u v : { u : DeBruijnVertex (ZMod 2) ℓ //
      Coding.IsLocallyBalanced ℓ δ (DeBruijnVertex.equivTuple (ZMod 2) ℓ u) }) :
    (Coding.locallyBalancedDeBruijnDigraph ℓ δ).Adj u v ↔
      u.1.val.drop 1 = v.1.val.take (ℓ - 1) := by
  rw [Coding.locallyBalancedDeBruijnDigraph_adj, deBruijnAdj_iff_drop_eq_take hℓ]

/-- For `1 ≤ ℓ`, directed edges in `locallyBalancedDeBruijnDigraph ℓ δ` shift coordinates by one
position. -/
theorem locallyBalancedDeBruijnDigraph_adj_iff_coord {ℓ δ : ℕ} (hℓ : 1 ≤ ℓ)
    (u v : { u : DeBruijnVertex (ZMod 2) ℓ //
      Coding.IsLocallyBalanced ℓ δ (DeBruijnVertex.equivTuple (ZMod 2) ℓ u) }) :
    (Coding.locallyBalancedDeBruijnDigraph ℓ δ).Adj u v ↔
      ∀ i : Fin (ℓ - 1),
        DeBruijnVertex.equivTuple (ZMod 2) ℓ u ⟨i.1 + 1, by omega⟩ =
          DeBruijnVertex.equivTuple (ZMod 2) ℓ v ⟨i.1, by omega⟩ := by
  rw [locallyBalancedDeBruijnDigraph_adj_iff_drop_eq_take hℓ]
  constructor
  · intro heq i
    have hget := congr_arg (fun l : List (ZMod 2) ↦ l[i.1]?) heq
    have hu_len : i.1 < (u.1.val.drop 1).length := by
      simp only [List.length_drop, u.1.length_val]
      omega
    have hv_len : i.1 < (v.1.val.take (ℓ - 1)).length := by
      simp only [List.length_take, v.1.length_val]
      omega
    rw [List.getElem?_eq_getElem hu_len, List.getElem?_eq_getElem hv_len] at hget
    have hget' := Option.some.inj hget
    simp only [List.getElem_drop, List.getElem_take] at hget'
    simpa [DeBruijnVertex.equivTuple_apply, Nat.add_comm] using hget'
  · intro hcoord
    refine List.ext_getElem ?_ fun i hi1 hi2 ↦ ?_
    · simp only [List.length_drop, List.length_take, u.1.length_val, v.1.length_val]
      omega
    · have hi_lt : i < ℓ - 1 := by
        simp only [List.length_take, v.1.length_val] at hi2
        omega
      have hc := hcoord ⟨i, hi_lt⟩
      simp only [DeBruijnVertex.equivTuple_apply] at hc
      simp only [List.getElem_drop, List.getElem_take]
      simpa [Nat.add_comm] using hc

/-- Canonical alternating vertex `(0, 1, 0, 1, ...)` in `locallyBalancedDeBruijnDigraph ℓ δ` when
`ℓ` is even and `0 < δ`. -/
def alternatingDeBruijnVertex {ℓ δ : ℕ} (_hℓ : Even ℓ) (hδ : 0 < δ) :
    { u : DeBruijnVertex (ZMod 2) ℓ //
      Coding.IsLocallyBalanced ℓ δ (DeBruijnVertex.equivTuple (ZMod 2) ℓ u) } :=
  ⟨(DeBruijnVertex.equivTuple (ZMod 2) ℓ).symm (Coding.alternatingWord ℓ), by
    rw [Equiv.apply_symm_apply]
    exact Coding.mem_locallyBalancedWords.mp
      (Coding.alternatingWord_mem_locallyBalancedWords hδ ℓ ℓ)⟩

/-- Tuple coordinates of `alternatingDeBruijnVertex`. -/
@[simp, grind =]
lemma alternatingDeBruijnVertex_equivTuple {ℓ δ : ℕ} (hℓ : Even ℓ) (hδ : 0 < δ) :
    DeBruijnVertex.equivTuple (ZMod 2) ℓ (alternatingDeBruijnVertex hℓ hδ).1 =
      Coding.alternatingWord ℓ :=
  Equiv.apply_symm_apply (DeBruijnVertex.equivTuple (ZMod 2) ℓ) (Coding.alternatingWord ℓ)

/-- Nonemptiness of the vertex set of `locallyBalancedDeBruijnDigraph ℓ δ` for even `ℓ` and
`0 < δ`. -/
theorem nonempty_locallyBalancedDeBruijnVertex {ℓ δ : ℕ} (hℓ : Even ℓ) (hδ : 0 < δ) :
    Nonempty { u : DeBruijnVertex (ZMod 2) ℓ //
      Coding.IsLocallyBalanced ℓ δ (DeBruijnVertex.equivTuple (ZMod 2) ℓ u) } :=
  ⟨alternatingDeBruijnVertex hℓ hδ⟩

/-- Shifted alternating binary word `(1, 0, 1, 0, ...)` of length `n`. -/
def shiftedAlternatingWord (n : ℕ) : Fin n → ZMod 2 :=
  fun i ↦ 1 - Coding.alternatingWord n i

@[simp, grind =]
lemma shiftedAlternatingWord_apply (n : ℕ) (i : Fin n) :
    shiftedAlternatingWord n i = 1 - Coding.alternatingWord n i := by
  rfl

private lemma rdsPrefixSum_flip {n : ℕ} (w : Fin n → ZMod 2) (i : ℕ) :
    Coding.rdsPrefixSum (fun j ↦ 1 - w j) i = - Coding.rdsPrefixSum w i := by
  rw [Coding.rdsPrefixSum_def, Coding.rdsPrefixSum_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases Coding.zmod_two_eq_zero_or_one (w j) with h | h <;> simp [h] <;> split_ifs <;> ring

private lemma rdsDiscrepancy_shiftedAlternatingWord_le_one (n : ℕ) :
    Coding.rdsDiscrepancy (shiftedAlternatingWord n) ≤ 1 := by
  have h := Coding.rdsDiscrepancy_le_of_mem_Icc (shiftedAlternatingWord n) (a := 0) (b := 1)
    fun i ↦ by
      rw [Coding.rdsSeq_apply]
      change 0 ≤ Coding.rdsPrefixSum (fun j ↦ 1 - Coding.alternatingWord n j) i.1 ∧
        Coding.rdsPrefixSum (fun j ↦ 1 - Coding.alternatingWord n j) i.1 ≤ 1
      rw [rdsPrefixSum_flip, Coding.rdsPrefixSum_alternatingWord n i.1 (by omega)]
      split_ifs <;> omega
  omega

/-- Shifted alternating vertex `(1, 0, 1, 0, ...)` in `locallyBalancedDeBruijnDigraph ℓ δ` when
`ℓ` is even and `0 < δ`. -/
def shiftedAlternatingDeBruijnVertex {ℓ δ : ℕ} (hℓ : Even ℓ) (hδ : 0 < δ) :
    { u : DeBruijnVertex (ZMod 2) ℓ //
      Coding.IsLocallyBalanced ℓ δ (DeBruijnVertex.equivTuple (ZMod 2) ℓ u) } :=
  ⟨(DeBruijnVertex.equivTuple (ZMod 2) ℓ).symm (shiftedAlternatingWord ℓ), by
    have hslb : Coding.IsStronglyLocallyBalanced ℓ δ (shiftedAlternatingWord ℓ) :=
      Coding.isStronglyLocallyBalanced_of_rdsDiscrepancy_le
        (le_trans (rdsDiscrepancy_shiftedAlternatingWord_le_one ℓ) (by omega))
    rw [Equiv.apply_symm_apply]
    exact hslb.isLocallyBalanced hℓ⟩

/-- Tuple coordinates of `shiftedAlternatingDeBruijnVertex`. -/
@[simp, grind =]
lemma shiftedAlternatingDeBruijnVertex_equivTuple {ℓ δ : ℕ} (hℓ : Even ℓ) (hδ : 0 < δ) :
    DeBruijnVertex.equivTuple (ZMod 2) ℓ (shiftedAlternatingDeBruijnVertex hℓ hδ).1 =
      shiftedAlternatingWord ℓ :=
  Equiv.apply_symm_apply (DeBruijnVertex.equivTuple (ZMod 2) ℓ) (shiftedAlternatingWord ℓ)

/-- For positive even `ℓ` and `0 < δ`, `locallyBalancedDeBruijnDigraph ℓ δ` has an explicit
directed edge from `alternatingDeBruijnVertex` to `shiftedAlternatingDeBruijnVertex`. -/
theorem alternatingDeBruijnVertex_adj_shifted {ℓ δ : ℕ} (hℓ_pos : 0 < ℓ) (hℓ : Even ℓ)
    (hδ : 0 < δ) :
    (Coding.locallyBalancedDeBruijnDigraph ℓ δ).Adj
      (alternatingDeBruijnVertex hℓ hδ) (shiftedAlternatingDeBruijnVertex hℓ hδ) := by
  rw [locallyBalancedDeBruijnDigraph_adj_iff_coord hℓ_pos]
  intro i
  rw [alternatingDeBruijnVertex_equivTuple, shiftedAlternatingDeBruijnVertex_equivTuple,
    shiftedAlternatingWord_apply, Coding.alternatingWord_apply, Coding.alternatingWord_apply]
  by_cases hev : Even i.1
  · have hodd : ¬ Even (i.1 + 1) := by
      rcases hev with ⟨k, hk⟩
      intro ⟨m, hm⟩
      omega
    simp [hev, hodd]
  · have hodd : Odd i.1 := Nat.not_even_iff_odd.mp hev
    have hev1 : Even (i.1 + 1) := hodd.add_one
    simp [hev, hev1]

end SectionIIDefinitions

section WorkedRDSExample

/-- Worked binary word `x = (1, 0, 0, 0, 0, 1)` from Section II. -/
def exampleRDSWord : Fin 6 → ZMod 2 :=
  ![1, 0, 0, 0, 0, 1]

/-- Running digital sum sequence `RDS(1, 0, 0, 0, 0, 1) = (0, 1, 0, -1, -2, -3, -2)`. -/
theorem rdsSeq_exampleRDSWord :
    Coding.rdsSeq exampleRDSWord = ![0, 1, 0, -1, -2, -3, -2] := by
  decide

/-- Running digital sum discrepancy `dis(1, 0, 0, 0, 0, 1) = 4`. -/
theorem rdsDiscrepancy_exampleRDSWord :
    Coding.rdsDiscrepancy exampleRDSWord = 4 := by
  decide

end WorkedRDSExample

section TableOneFourTwo

/-- Every binary word of length `n` is `(4, 2)`-locally balanced, since every length-`4` subword
has Hamming weight in `[0, 4] = [4 / 2 - 2, 4 / 2 + 2]`. -/
theorem isLocallyBalanced_four_two (n : ℕ) (x : Fin n → ZMod 2) :
    Coding.IsLocallyBalanced 4 2 x := by
  rw [Coding.isLocallyBalanced_iff_two_mul_int]
  intro i h
  have hle : hammingNorm (Coding.wordSlice x i 4 h) ≤ 4 :=
    Coding.hammingNorm_binary_le _
  omega

/-- Every binary word of length `n` belongs to `locallyBalancedWords n 4 2`. -/
theorem locallyBalancedWords_four_two (n : ℕ) :
    Coding.locallyBalancedWords n 4 2 = Finset.univ := by
  ext x
  simp [Coding.mem_locallyBalancedWords, isLocallyBalanced_four_two]

/-- Cardinality `|Σ^n(4, 2)| = 2 ^ n` for all `n`. -/
theorem card_locallyBalancedWords_four_two (n : ℕ) :
    (Coding.locallyBalancedWords n 4 2).card = 2 ^ n := by
  rw [locallyBalancedWords_four_two]
  simp

/-- Exact Table 1 capacity value `ℂ(4, 2) = 1`. -/
theorem locallyBalancedCapacity_four_two :
    Coding.locallyBalancedCapacity 4 2 = 1 := by
  rw [Coding.locallyBalancedCapacity_def]
  have hev : (fun n : ℕ ↦
      Real.logb 2 ((Coding.locallyBalancedWords n 4 2).card : ℝ) / (n : ℝ)) =ᶠ[Filter.atTop]
      fun _ : ℕ ↦ (1 : ℝ) := by
    refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    dsimp only
    rw [card_locallyBalancedWords_four_two n]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    rw [← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num), div_self hn_ne]
  rw [Filter.limsup_congr hev, Filter.limsup_const]

end TableOneFourTwo

section ParityBridgeAndCapacity

/-- Every `(2δ + 1)`-RDS word of length `n` is strongly `(ℓ, δ)`-locally balanced. -/
theorem rdsWords_subset_stronglyLocallyBalancedWords {n ℓ δ : ℕ} :
    Coding.rdsWords n (2 * (δ : ℤ) + 1) ⊆ Coding.stronglyLocallyBalancedWords n ℓ δ := by
  intro x hx
  rw [Coding.mem_rdsWords, Coding.isRDSWord_def] at hx
  rw [Coding.mem_stronglyLocallyBalancedWords]
  exact Coding.isStronglyLocallyBalanced_of_rdsDiscrepancy_le hx

private lemma one_le_card_rdsWords_odd (n δ : ℕ) :
    1 ≤ (Coding.rdsWords n (2 * (δ : ℤ) + 1)).card := by
  refine Finset.card_pos.mpr ⟨Coding.alternatingWord n, ?_⟩
  rw [Coding.mem_rdsWords, Coding.isRDSWord_def]
  have h1 := Coding.rdsDiscrepancy_alternatingWord_le_one n
  omega

/-- Lower capacity inequality `ℂ_RDS(2δ + 1) ≤ ℂ(≥ ℓ, δ)`. -/
theorem rdsCapacity_le_stronglyLocallyBalancedCapacity {ℓ δ : ℕ} :
    Coding.rdsCapacity (2 * (δ : ℤ) + 1) ≤ Coding.stronglyLocallyBalancedCapacity ℓ δ := by
  rw [Coding.rdsCapacity_def, Coding.stronglyLocallyBalancedCapacity_def]
  refine Filter.limsup_le_limsup ?_ ?_ ?_
  · refine Filter.Eventually.of_forall fun n ↦ ?_
    have hcard : (Coding.rdsWords n (2 * (δ : ℤ) + 1)).card ≤
        (Coding.stronglyLocallyBalancedWords n ℓ δ).card :=
      Finset.card_le_card rdsWords_subset_stronglyLocallyBalancedWords
    have hpos : (0 : ℝ) < ((Coding.rdsWords n (2 * (δ : ℤ) + 1)).card : ℝ) := by
      exact_mod_cast one_le_card_rdsWords_odd n δ
    have hle : ((Coding.rdsWords n (2 * (δ : ℤ) + 1)).card : ℝ) ≤
        ((Coding.stronglyLocallyBalancedWords n ℓ δ).card : ℝ) := by
      exact_mod_cast hcard
    exact div_le_div_of_nonneg_right (Real.logb_le_logb_of_le (by norm_num) hpos hle)
      (Nat.cast_nonneg n)
  · refine Filter.isCoboundedUnder_le_of_le Filter.atTop (x := (0 : ℝ)) fun n ↦ ?_
    have h1 : (1 : ℝ) ≤ ((Coding.rdsWords n (2 * (δ : ℤ) + 1)).card : ℝ) := by
      exact_mod_cast one_le_card_rdsWords_odd n δ
    have hlog : 0 ≤ Real.logb 2 ((Coding.rdsWords n (2 * (δ : ℤ) + 1)).card : ℝ) :=
      Real.logb_nonneg (by norm_num) h1
    positivity
  · refine ⟨(1 : ℝ), Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    change Real.logb 2 ((Coding.stronglyLocallyBalancedWords n ℓ δ).card : ℝ) / (n : ℝ) ≤ 1
    rw [div_le_one hn_pos]
    have hpos : (0 : ℝ) < ((Coding.stronglyLocallyBalancedWords n ℓ δ).card : ℝ) := by
      exact_mod_cast Coding.one_le_card_stronglyLocallyBalancedWords n ℓ δ
    have hle : ((Coding.stronglyLocallyBalancedWords n ℓ δ).card : ℝ) ≤ (2 : ℝ) ^ n := by
      exact_mod_cast Coding.card_stronglyLocallyBalancedWords_le_two_pow n ℓ δ
    calc Real.logb 2 ((Coding.stronglyLocallyBalancedWords n ℓ δ).card : ℝ)
        ≤ Real.logb 2 ((2 : ℝ) ^ n) := Real.logb_le_logb_of_le (by norm_num) hpos hle
      _ = Real.logb 2 ((2 : ℝ) ^ (n : ℝ)) := by rw [Real.rpow_natCast]
      _ = n := Real.logb_rpow (by norm_num) (by norm_num)

private lemma rdsPrefixSum_sub_le_of_slb {n ℓ δ : ℕ} (hℓ_even : Even ℓ)
    {x : Fin n → ZMod 2} (hx : Coding.IsStronglyLocallyBalanced ℓ δ x)
    {u v : ℕ} (huv : u ≤ v) (hvn : v ≤ n) (hlen : ℓ ≤ v - u) :
    -(2 * (δ : ℤ) + 1) ≤ Coding.rdsPrefixSum x v - Coding.rdsPrefixSum x u ∧
      Coding.rdsPrefixSum x v - Coding.rdsPrefixSum x u ≤ 2 * (δ : ℤ) + 1 := by
  by_cases hev : Even (v - u)
  · have hlb := hx (v - u) hlen hev
    rw [Coding.isLocallyBalanced_iff_two_mul_int] at hlb
    have hsub : u + (v - u) ≤ n := by omega
    obtain ⟨h1, h2⟩ := hlb u hsub
    have hrds := Coding.rdsPrefixSum_sub_rdsPrefixSum x u (v - u) hsub
    have huv_eq : u + (v - u) = v := by omega
    rw [huv_eq] at hrds
    omega
  · rcases Nat.not_even_iff_odd.mp hev with ⟨m, hm⟩
    rcases hℓ_even with ⟨k, rfl⟩
    have hle_even : k + k ≤ 2 * m := by omega
    have hlb := hx (2 * m) hle_even ⟨m, by omega⟩
    rw [Coding.isLocallyBalanced_iff_two_mul_int] at hlb
    have hsub : u + 2 * m ≤ n := by omega
    obtain ⟨h1, h2⟩ := hlb u hsub
    have hrds := Coding.rdsPrefixSum_sub_rdsPrefixSum x u (2 * m) hsub
    have huk : u + 2 * m = v - 1 := by omega
    rw [huk] at hrds
    have hsucc := Coding.rdsPrefixSum_succ x (v - 1) (by omega)
    have hv1 : v - 1 + 1 = v := by omega
    rw [hv1] at hsucc
    split_ifs at hsucc <;> omega

private def boundedPathUp (d k : ℕ) : Fin d → ZMod 2 :=
  fun j ↦ if j.1 < k then 1 else if Even (j.1 - k) then 0 else 1

private lemma rdsPrefixSum_boundedPathUp_le (d k i : ℕ) (hik : i ≤ k) (hid : i ≤ d) :
    Coding.rdsPrefixSum (boundedPathUp d k) i = (i : ℤ) := by
  induction i with
  | zero => simp
  | succ i ih =>
      rw [Coding.rdsPrefixSum_succ _ i (by omega), ih (by omega) (by omega)]
      have hilt : i < k := by omega
      have hval : boundedPathUp d k ⟨i, by omega⟩ = 1 := by
        simp [boundedPathUp, hilt]
      rw [hval]
      simp

private lemma rdsPrefixSum_boundedPathUp_ge (d k r : ℕ) (hrd : k + r ≤ d) :
    Coding.rdsPrefixSum (boundedPathUp d k) (k + r) =
      (k : ℤ) - (if Even r then 0 else 1) := by
  induction r with
  | zero =>
      simp [rdsPrefixSum_boundedPathUp_le d k k le_rfl (by omega)]
  | succ r ih =>
      rw [← Nat.add_assoc, Coding.rdsPrefixSum_succ _ (k + r) (by omega), ih (by omega)]
      have hnlt : ¬ (k + r < k) := by omega
      have hsub : k + r - k = r := by omega
      have hval : boundedPathUp d k ⟨k + r, by omega⟩ = if Even r then 0 else 1 := by
        simp [boundedPathUp, hnlt, hsub]
      rw [hval]
      by_cases hev : Even r
      · have hodd : ¬ Even (r + 1) := by
          rcases hev with ⟨m, hm⟩
          intro ⟨t, ht⟩
          omega
        simp [hev, hodd]
        ring
      · have hev1 : Even (r + 1) := (Nat.not_even_iff_odd.mp hev).add_one
        simp [hev, hev1]

private lemma rdsPrefixSum_boundedPathUp_self (d k : ℕ) (hk : k ≤ d) (heven : Even (d - k)) :
    Coding.rdsPrefixSum (boundedPathUp d k) d = (k : ℤ) := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hk
  have h1 := rdsPrefixSum_boundedPathUp_ge d k r (by omega)
  have hkr : k + r = d := hr.symm
  have hr_eq : r = d - k := by omega
  rw [hkr, hr_eq] at h1
  simpa [heven] using h1

private lemma rdsPrefixSum_boundedPathUp_bounds (d k i : ℕ) (hid : i ≤ d) :
    (if k = 0 then (-1 : ℤ) else 0) ≤ Coding.rdsPrefixSum (boundedPathUp d k) i ∧
      Coding.rdsPrefixSum (boundedPathUp d k) i ≤ (k : ℤ) := by
  by_cases hik : i ≤ k
  · rw [rdsPrefixSum_boundedPathUp_le d k i hik hid]
    split_ifs <;> omega
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ i by omega)
    rw [rdsPrefixSum_boundedPathUp_ge d k r hid]
    split_ifs <;> omega

private def boundedPathDown (d k : ℕ) : Fin d → ZMod 2 :=
  fun j ↦ 1 - boundedPathUp d k j

private lemma rdsPrefixSum_boundedPathDown_self (d k : ℕ) (hk : k ≤ d) (heven : Even (d - k)) :
    Coding.rdsPrefixSum (boundedPathDown d k) d = -(k : ℤ) := by
  change Coding.rdsPrefixSum (fun j ↦ 1 - boundedPathUp d k j) d = -(k : ℤ)
  rw [rdsPrefixSum_flip, rdsPrefixSum_boundedPathUp_self d k hk heven]

private lemma rdsPrefixSum_boundedPathDown_bounds (d k i : ℕ) (hid : i ≤ d) :
    -(k : ℤ) ≤ Coding.rdsPrefixSum (boundedPathDown d k) i ∧
      Coding.rdsPrefixSum (boundedPathDown d k) i ≤ (if k = 0 then (1 : ℤ) else 0) := by
  change -(k : ℤ) ≤ Coding.rdsPrefixSum (fun j ↦ 1 - boundedPathUp d k j) i ∧
    Coding.rdsPrefixSum (fun j ↦ 1 - boundedPathUp d k j) i ≤ _
  rw [rdsPrefixSum_flip]
  have hb := rdsPrefixSum_boundedPathUp_bounds d k i hid
  split_ifs at hb ⊢ <;> omega

private def spliceWindow {n : ℕ} (x : Fin n → ZMod 2) (p q : ℕ)
    (u : Fin (q - p) → ZMod 2) : Fin n → ZMod 2 :=
  fun i ↦
    if _ : i.1 < p then x i
    else if h2 : i.1 < q then u ⟨i.1 - p, by omega⟩
    else x i

private lemma rdsPrefixSum_spliceWindow_le {n : ℕ} (x : Fin n → ZMod 2) (p q : ℕ)
    (hqn : q ≤ n) (u : Fin (q - p) → ZMod 2) (i : ℕ) (hip : i ≤ p) (hpq : p ≤ q) :
    Coding.rdsPrefixSum (spliceWindow x p q u) i = Coding.rdsPrefixSum x i := by
  induction i with
  | zero => simp
  | succ i ih =>
      rw [Coding.rdsPrefixSum_succ _ i (by omega), Coding.rdsPrefixSum_succ x i (by omega),
        ih (by omega)]
      have hilt : i < p := by omega
      have hval : spliceWindow x p q u ⟨i, by omega⟩ = x ⟨i, by omega⟩ := by
        simp [spliceWindow, hilt]
      rw [hval]

private lemma rdsPrefixSum_spliceWindow_mid {n : ℕ} (x : Fin n → ZMod 2) (p q : ℕ)
    (hpq : p ≤ q) (hqn : q ≤ n) (u : Fin (q - p) → ZMod 2) (r : ℕ) (hr : p + r ≤ q) :
    Coding.rdsPrefixSum (spliceWindow x p q u) (p + r) =
      Coding.rdsPrefixSum x p + Coding.rdsPrefixSum u r := by
  induction r with
  | zero =>
      simp [rdsPrefixSum_spliceWindow_le x p q hqn u p le_rfl hpq]
  | succ r ih =>
      rw [← Nat.add_assoc, Coding.rdsPrefixSum_succ _ (p + r) (by omega), ih (by omega),
        Coding.rdsPrefixSum_succ u r (by omega)]
      have hval : spliceWindow x p q u ⟨p + r, by omega⟩ = u ⟨r, by omega⟩ := by
        simp only [spliceWindow]
        split_ifs
        · omega
        · congr 1
          ext
          simp
        · omega
      rw [hval]
      ring

private lemma rdsPrefixSum_spliceWindow_ge {n : ℕ} (x : Fin n → ZMod 2) (p q : ℕ)
    (hpq : p ≤ q) (hqn : q ≤ n) (u : Fin (q - p) → ZMod 2)
    (hu : Coding.rdsPrefixSum u (q - p) = Coding.rdsPrefixSum x q - Coding.rdsPrefixSum x p)
    (r : ℕ) (hr : q + r ≤ n) :
    Coding.rdsPrefixSum (spliceWindow x p q u) (q + r) = Coding.rdsPrefixSum x (q + r) := by
  induction r with
  | zero =>
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hpq
      have h1 := rdsPrefixSum_spliceWindow_mid x p q hpq hqn u d (by omega)
      have hpd : p + d = q := hd.symm
      have hd_eq : d = q - p := by omega
      rw [hpd, hd_eq, hu] at h1
      simpa using h1
  | succ r ih =>
      rw [← Nat.add_assoc, Coding.rdsPrefixSum_succ _ (q + r) (by omega), ih (by omega),
        Coding.rdsPrefixSum_succ x (q + r) (by omega)]
      have hnltp : ¬ (q + r < p) := by omega
      have hnltq : ¬ (q + r < q) := by omega
      have hval : spliceWindow x p q u ⟨q + r, by omega⟩ = x ⟨q + r, by omega⟩ := by
        simp [spliceWindow, hnltp, hnltq]
      rw [hval]

private lemma natAbs_rdsPrefixSum_sub_le_and_even {n : ℕ} (x : Fin n → ZMod 2)
    (p q : ℕ) (hpq : p ≤ q) (hqn : q ≤ n) :
    (Coding.rdsPrefixSum x q - Coding.rdsPrefixSum x p).natAbs ≤ q - p ∧
      Even ((q - p) - (Coding.rdsPrefixSum x q - Coding.rdsPrefixSum x p).natAbs) := by
  have hsub : p + (q - p) ≤ n := by omega
  have hrds := Coding.rdsPrefixSum_sub_rdsPrefixSum x p (q - p) hsub
  have hpq_eq : p + (q - p) = q := by omega
  rw [hpq_eq] at hrds
  have hwt : hammingNorm (Coding.wordSlice x p (q - p) hsub) ≤ q - p :=
    Coding.hammingNorm_binary_le _
  set w := hammingNorm (Coding.wordSlice x p (q - p) hsub)
  set Δ := Coding.rdsPrefixSum x q - Coding.rdsPrefixSum x p
  by_cases hnonneg : 0 ≤ Δ
  · have habs : (Δ.natAbs : ℤ) = Δ := Int.natAbs_of_nonneg hnonneg
    refine ⟨by omega, ⟨q - p - w, by omega⟩⟩
  · have habs : (Δ.natAbs : ℤ) = -Δ := Int.ofNat_natAbs_of_nonpos (by omega)
    refine ⟨by omega, ⟨w, by omega⟩⟩

private lemma exists_rdsWord_splice {n δ : ℕ} (_hδ : 0 < δ) (x : Fin n → ZMod 2)
    (p q : ℕ) (hpq : p ≤ q) (hqn : q ≤ n) (lo hi : ℤ)
    (hwidth : hi - lo ≤ 2 * (δ : ℤ))
    (hA : lo ≤ Coding.rdsPrefixSum x p ∧ Coding.rdsPrefixSum x p ≤ hi)
    (hB : lo ≤ Coding.rdsPrefixSum x q ∧ Coding.rdsPrefixSum x q ≤ hi)
    (hout : ∀ i ≤ n, (i ≤ p ∨ q ≤ i) →
      lo ≤ Coding.rdsPrefixSum x i ∧ Coding.rdsPrefixSum x i ≤ hi) :
    ∃ u : Fin (q - p) → ZMod 2,
      spliceWindow x p q u ∈ Coding.rdsWords n (2 * (δ : ℤ) + 1) := by
  obtain ⟨hk_le, hk_even⟩ := natAbs_rdsPrefixSum_sub_le_and_even x p q hpq hqn
  set A := Coding.rdsPrefixSum x p
  set B := Coding.rdsPrefixSum x q
  set k := (B - A).natAbs
  have hmem_of : ∀ (u : Fin (q - p) → ZMod 2) (Lb Rb : ℤ),
      Rb - Lb ≤ 2 * (δ : ℤ) + 1 → Lb ≤ lo → hi ≤ Rb →
      Coding.rdsPrefixSum u (q - p) = B - A →
      (∀ j ≤ q - p, Lb ≤ A + Coding.rdsPrefixSum u j ∧ A + Coding.rdsPrefixSum u j ≤ Rb) →
      spliceWindow x p q u ∈ Coding.rdsWords n (2 * (δ : ℤ) + 1) := by
    intro u Lb Rb hRbLb hLb hRb hu_end hu_mid
    rw [Coding.mem_rdsWords, Coding.isRDSWord_def]
    have hdis := Coding.rdsDiscrepancy_le_of_mem_Icc (spliceWindow x p q u) (a := Lb) (b := Rb)
      fun i ↦ by
        rw [Coding.rdsSeq_apply]
        by_cases hip : i.1 ≤ p
        · rw [rdsPrefixSum_spliceWindow_le x p q hqn u i.1 hip hpq]
          have ho := hout i.1 (by omega) (Or.inl hip)
          omega
        · by_cases hiq : i.1 ≤ q
          · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (show p ≤ i.1 by omega)
            have hr_eq : r = i.1 - p := by omega
            have hmid := rdsPrefixSum_spliceWindow_mid x p q hpq hqn u r (by omega)
            rw [← hr, hr_eq] at hmid
            rw [hmid]
            exact hu_mid (i.1 - p) (by omega)
          · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (show q ≤ i.1 by omega)
            have hge := rdsPrefixSum_spliceWindow_ge x p q hpq hqn u hu_end r (by omega)
            rw [← hr] at hge
            rw [hge]
            have ho := hout i.1 (by omega) (Or.inr (by omega))
            omega
    omega
  by_cases hAB : A < B
  · have hk_ne : k ≠ 0 := by omega
    have hk_eq : (k : ℤ) = B - A := Int.natAbs_of_nonneg (by omega)
    refine ⟨boundedPathUp (q - p) k, hmem_of _ lo hi (by omega) le_rfl le_rfl ?_ ?_⟩
    · rw [rdsPrefixSum_boundedPathUp_self (q - p) k hk_le hk_even, hk_eq]
    · intro j hj
      have hb := rdsPrefixSum_boundedPathUp_bounds (q - p) k j hj
      simp only [hk_ne, ↓reduceIte] at hb
      omega
  · by_cases hBA : B < A
    · have hk_ne : k ≠ 0 := by omega
      have hk_eq : (k : ℤ) = -(B - A) := Int.ofNat_natAbs_of_nonpos (by omega)
      have hRbLb : hi - lo ≤ 2 * (δ : ℤ) + 1 := by omega
      refine ⟨boundedPathDown (q - p) k, hmem_of _ lo hi hRbLb le_rfl le_rfl ?_ ?_⟩
      · rw [rdsPrefixSum_boundedPathDown_self (q - p) k hk_le hk_even, hk_eq]
        ring
      · intro j hj
        have hb := rdsPrefixSum_boundedPathDown_bounds (q - p) k j hj
        simp only [hk_ne, ↓reduceIte] at hb
        omega
    · have hAB_eq : A = B := by omega
      have hk0 : k = 0 := by omega
      have heven0 : Even (q - p - 0) := hk0 ▸ hk_even
      by_cases hAhi : A < hi
      · refine ⟨boundedPathDown (q - p) 0, hmem_of _ lo hi (by omega) le_rfl le_rfl ?_ ?_⟩
        · rw [rdsPrefixSum_boundedPathDown_self (q - p) 0 (Nat.zero_le _) heven0]
          omega
        · intro j hj
          have hb := rdsPrefixSum_boundedPathDown_bounds (q - p) 0 j hj
          simp only [↓reduceIte] at hb
          omega
      · by_cases hloA : lo < A
        · refine ⟨boundedPathUp (q - p) 0, hmem_of _ lo hi (by omega) le_rfl le_rfl ?_ ?_⟩
          · rw [rdsPrefixSum_boundedPathUp_self (q - p) 0 (Nat.zero_le _) heven0]
            omega
          · intro j hj
            have hb := rdsPrefixSum_boundedPathUp_bounds (q - p) 0 j hj
            simp only [↓reduceIte] at hb
            omega
        · have hlohi : lo = hi := by omega
          refine ⟨boundedPathDown (q - p) 0,
            hmem_of _ lo (lo + 1) (by omega) le_rfl (by omega) ?_ ?_⟩
          · rw [rdsPrefixSum_boundedPathDown_self (q - p) 0 (Nat.zero_le _) heven0]
            omega
          · intro j hj
            have hb := rdsPrefixSum_boundedPathDown_bounds (q - p) 0 j hj
            simp only [↓reduceIte] at hb
            omega

private lemma exists_rdsWord_prefix {n δ : ℕ} (_hδ : 0 < δ) (x : Fin n → ZMod 2)
    (q : ℕ) (hqn : q ≤ n) (lo hi : ℤ)
    (hwidth : hi - lo ≤ 2 * (δ : ℤ))
    (hlo_le : -lo ≤ 2 * (δ : ℤ) + 1)
    (hhi_le : hi ≤ 2 * (δ : ℤ) + 1)
    (hB : lo ≤ Coding.rdsPrefixSum x q ∧ Coding.rdsPrefixSum x q ≤ hi)
    (hzero_or_hi : Coding.rdsPrefixSum x q = 0 → hi ≤ 2 * (δ : ℤ))
    (hout : ∀ i ≤ n, q ≤ i → lo ≤ Coding.rdsPrefixSum x i ∧ Coding.rdsPrefixSum x i ≤ hi) :
    ∃ u : Fin (q - 0) → ZMod 2,
      spliceWindow x 0 q u ∈ Coding.rdsWords n (2 * (δ : ℤ) + 1) := by
  obtain ⟨hk_le, hk_even⟩ := natAbs_rdsPrefixSum_sub_le_and_even x 0 q (Nat.zero_le q) hqn
  rw [Coding.rdsPrefixSum_zero, sub_zero] at hk_le hk_even
  set B := Coding.rdsPrefixSum x q
  set k := B.natAbs
  have hmem_of : ∀ (u : Fin (q - 0) → ZMod 2) (Lb Rb : ℤ),
      Rb - Lb ≤ 2 * (δ : ℤ) + 1 → Lb ≤ lo → hi ≤ Rb →
      Coding.rdsPrefixSum u (q - 0) = B →
      (∀ j ≤ q - 0, Lb ≤ Coding.rdsPrefixSum u j ∧ Coding.rdsPrefixSum u j ≤ Rb) →
      spliceWindow x 0 q u ∈ Coding.rdsWords n (2 * (δ : ℤ) + 1) := by
    intro u Lb Rb hRbLb hLb hRb hu_end hu_mid
    rw [Coding.mem_rdsWords, Coding.isRDSWord_def]
    have hu_end' : Coding.rdsPrefixSum u (q - 0) = B - Coding.rdsPrefixSum x 0 := by
      rw [Coding.rdsPrefixSum_zero, sub_zero]
      exact hu_end
    have hdis := Coding.rdsDiscrepancy_le_of_mem_Icc (spliceWindow x 0 q u) (a := Lb) (b := Rb)
      fun i ↦ by
        rw [Coding.rdsSeq_apply]
        by_cases hiq : i.1 ≤ q
        · have hmid := rdsPrefixSum_spliceWindow_mid x 0 q (Nat.zero_le q) hqn u i.1
            (by omega)
          rw [zero_add, Coding.rdsPrefixSum_zero, zero_add] at hmid
          rw [hmid]
          exact hu_mid i.1 (by omega)
        · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (show q ≤ i.1 by omega)
          have hge := rdsPrefixSum_spliceWindow_ge x 0 q (Nat.zero_le q) hqn u hu_end' r
            (by omega)
          rw [← hr] at hge
          rw [hge]
          have ho := hout i.1 (by omega) (by omega)
          omega
    omega
  by_cases hBpos : 0 < B
  · have hk_ne : k ≠ 0 := by omega
    have hk_eq : (k : ℤ) = B := Int.natAbs_of_nonneg (by omega)
    refine ⟨boundedPathUp (q - 0) k,
      hmem_of _ (min 0 lo) hi (by omega) (min_le_right _ _) le_rfl ?_ ?_⟩
    · rw [rdsPrefixSum_boundedPathUp_self (q - 0) k hk_le hk_even, hk_eq]
    · intro j hj
      have hb := rdsPrefixSum_boundedPathUp_bounds (q - 0) k j hj
      simp only [hk_ne, ↓reduceIte] at hb
      omega
  · by_cases hB0 : B = 0
    · have hk0 : k = 0 := by omega
      have heven0 : Even (q - 0 - 0) := hk0 ▸ hk_even
      have hhi2 : hi ≤ 2 * (δ : ℤ) := hzero_or_hi hB0
      refine ⟨boundedPathUp (q - 0) 0,
        hmem_of _ (min (-1) lo) hi (by omega) (min_le_right _ _) le_rfl ?_ ?_⟩
      · rw [rdsPrefixSum_boundedPathUp_self (q - 0) 0 (Nat.zero_le _) heven0]
        omega
      · intro j hj
        have hb := rdsPrefixSum_boundedPathUp_bounds (q - 0) 0 j hj
        simp only [↓reduceIte] at hb
        omega
    · have hBneg : B < 0 := by omega
      have hk_ne : k ≠ 0 := by omega
      have hk_eq : (k : ℤ) = -B := Int.ofNat_natAbs_of_nonpos (by omega)
      refine ⟨boundedPathDown (q - 0) k,
        hmem_of _ lo (max 0 hi) (by omega) le_rfl (le_max_right _ _) ?_ ?_⟩
      · rw [rdsPrefixSum_boundedPathDown_self (q - 0) k hk_le hk_even]
        omega
      · intro j hj
        have hb := rdsPrefixSum_boundedPathDown_bounds (q - 0) k j hj
        simp only [hk_ne, ↓reduceIte] at hb
        omega

private lemma exists_rdsWord_suffix {n δ : ℕ} (hδ : 0 < δ) (x : Fin n → ZMod 2)
    (p : ℕ) (hpn : p ≤ n) (lo hi : ℤ)
    (hwidth : hi - lo ≤ 2 * (δ : ℤ))
    (hA : lo ≤ Coding.rdsPrefixSum x p ∧ Coding.rdsPrefixSum x p ≤ hi)
    (hout : ∀ i ≤ n, i ≤ p → lo ≤ Coding.rdsPrefixSum x i ∧ Coding.rdsPrefixSum x i ≤ hi) :
    ∃ u : Fin (n - p) → ZMod 2,
      spliceWindow x p n u ∈ Coding.rdsWords n (2 * (δ : ℤ) + 1) := by
  set A := Coding.rdsPrefixSum x p
  have hmem_of : ∀ (u : Fin (n - p) → ZMod 2) (Lb Rb : ℤ),
      Rb - Lb ≤ 2 * (δ : ℤ) + 1 → Lb ≤ lo → hi ≤ Rb →
      (∀ j ≤ n - p, Lb ≤ A + Coding.rdsPrefixSum u j ∧ A + Coding.rdsPrefixSum u j ≤ Rb) →
      spliceWindow x p n u ∈ Coding.rdsWords n (2 * (δ : ℤ) + 1) := by
    intro u Lb Rb hRbLb hLb hRb hu_mid
    rw [Coding.mem_rdsWords, Coding.isRDSWord_def]
    have hdis := Coding.rdsDiscrepancy_le_of_mem_Icc (spliceWindow x p n u) (a := Lb) (b := Rb)
      fun i ↦ by
        rw [Coding.rdsSeq_apply]
        by_cases hip : i.1 ≤ p
        · rw [rdsPrefixSum_spliceWindow_le x p n le_rfl u i.1 hip hpn]
          have ho := hout i.1 (by omega) hip
          omega
        · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (show p ≤ i.1 by omega)
          have hr_eq : r = i.1 - p := by omega
          have hmid := rdsPrefixSum_spliceWindow_mid x p n hpn le_rfl u r (by omega)
          rw [← hr, hr_eq] at hmid
          rw [hmid]
          exact hu_mid (i.1 - p) (by omega)
    omega
  by_cases hAhi : A < hi
  · refine ⟨boundedPathDown (n - p) 0, hmem_of _ lo hi (by omega) le_rfl le_rfl ?_⟩
    intro j hj
    have hb := rdsPrefixSum_boundedPathDown_bounds (n - p) 0 j hj
    simp only [↓reduceIte] at hb
    omega
  · refine ⟨boundedPathUp (n - p) 0,
      hmem_of _ (min (hi - 1) lo) hi (by omega) (min_le_right _ _) le_rfl ?_⟩
    intro j hj
    have hb := rdsPrefixSum_boundedPathUp_bounds (n - p) 0 j hj
    simp only [↓reduceIte] at hb
    omega

private def decodeSLB (n ℓ : ℕ)
    (z : (Fin n → ZMod 2) × Fin 5 × Fin (n + 1) × Fin (n + 1) × (Fin (3 * ℓ) → ZMod 2)) :
    Fin n → ZMod 2 :=
  let (y, tag, p, q, patch) := z
  match tag with
  | ⟨0, _⟩ => y
  | ⟨1, _⟩ => fun i ↦ if h : i.1 < 3 * ℓ then patch ⟨i.1, h⟩ else y i
  | ⟨2, _⟩ => fun i ↦ if h : i.1 < q.1 ∧ i.1 < 3 * ℓ then patch ⟨i.1, h.2⟩ else y i
  | ⟨3, _⟩ => fun i ↦ if h : p.1 ≤ i.1 ∧ i.1 - p.1 < 3 * ℓ then patch ⟨i.1 - p.1, h.2⟩ else y i
  | ⟨4, _⟩ => fun i ↦
      if h : p.1 ≤ i.1 ∧ i.1 < q.1 ∧ i.1 - p.1 < 3 * ℓ then patch ⟨i.1 - p.1, h.2.2⟩ else y i

private lemma card_stronglyLocallyBalancedWords_le {ℓ δ : ℕ}
    (hℓ_even : Even ℓ) (hδ : 0 < δ) (n : ℕ) :
    (Coding.stronglyLocallyBalancedWords n ℓ δ).card ≤
      (Coding.rdsWords n (2 * (δ : ℤ) + 1)).card * (5 * (n + 1) ^ 2 * 2 ^ (3 * ℓ)) := by
  let S : Finset ((Fin n → ZMod 2) × Fin 5 × Fin (n + 1) × Fin (n + 1) ×
      (Fin (3 * ℓ) → ZMod 2)) :=
    Coding.rdsWords n (2 * (δ : ℤ) + 1) ×ˢ
      (Finset.univ : Finset (Fin 5)) ×ˢ
      (Finset.univ : Finset (Fin (n + 1))) ×ˢ
      (Finset.univ : Finset (Fin (n + 1))) ×ˢ
      (Finset.univ : Finset (Fin (3 * ℓ) → ZMod 2))
  have hS_card : S.card =
      (Coding.rdsWords n (2 * (δ : ℤ) + 1)).card * (5 * (n + 1) ^ 2 * 2 ^ (3 * ℓ)) := by
    simp only [S, Finset.card_product, Finset.card_univ, Fintype.card_fin, Fintype.card_fun,
      ZMod.card]
    ring
  rw [← hS_card]
  refine le_trans (Finset.card_le_card (t := S.image (decodeSLB n ℓ)) ?_) Finset.card_image_le
  intro x hx
  rw [Coding.mem_stronglyLocallyBalancedWords] at hx
  rw [Finset.mem_image]
  by_cases hdis : Coding.rdsDiscrepancy x ≤ 2 * (δ : ℤ) + 1
  · refine ⟨(x, ⟨0, by decide⟩, 0, 0, fun _ ↦ 0), ?_, rfl⟩
    simp [S, Coding.mem_rdsWords, Coding.isRDSWord_def, hdis]
  · obtain ⟨a₀, _, ha₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (Coding.rdsSeq x)
    obtain ⟨b₀, _, hb₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (Coding.rdsSeq x)
    set m := Finset.univ.inf' Finset.univ_nonempty (Coding.rdsSeq x)
    set M := Finset.univ.sup' Finset.univ_nonempty (Coding.rdsSeq x)
    have hdis_le : Coding.rdsDiscrepancy x ≤ M - m :=
      Coding.rdsDiscrepancy_le_of_mem_Icc x (a := m) (b := M) fun i ↦
        ⟨Finset.inf'_le _ (Finset.mem_univ i), Finset.le_sup' _ (Finset.mem_univ i)⟩
    have hdis_ge : M - m ≤ Coding.rdsDiscrepancy x := by
      have hsub := Coding.rdsSeq_sub_le_rdsDiscrepancy x b₀ a₀
      rw [← ha₀, ← hb₀] at hsub
      exact hsub
    have hm_le0 : m ≤ 0 := by
      have h0 := Finset.inf'_le (Coding.rdsSeq x) (Finset.mem_univ (0 : Fin (n + 1)))
      simp only [Coding.rdsSeq_apply, Fin.val_zero, Coding.rdsPrefixSum_zero] at h0
      exact h0
    have h0_leM : 0 ≤ M := by
      have h0 := Finset.le_sup' (Coding.rdsSeq x) (Finset.mem_univ (0 : Fin (n + 1)))
      simp only [Coding.rdsSeq_apply, Fin.val_zero, Coding.rdsPrefixSum_zero] at h0
      exact h0
    have ha₀_eq : Coding.rdsPrefixSum x a₀.1 = m := by
      simpa [Coding.rdsSeq_apply] using ha₀.symm
    have hb₀_eq : Coding.rdsPrefixSum x b₀.1 = M := by
      simpa [Coding.rdsSeq_apply] using hb₀.symm
    set L := min a₀.1 b₀.1
    set R := max a₀.1 b₀.1
    have hRL : R - L < ℓ := by
      by_contra hnlt
      have hlen : ℓ ≤ R - L := by omega
      have hbound := rdsPrefixSum_sub_le_of_slb hℓ_even hx (show L ≤ R by omega)
        (by omega) hlen
      rcases le_total a₀.1 b₀.1 with hab | hba
      · have hL_eq : L = a₀.1 := min_eq_left hab
        have hR_eq : R = b₀.1 := max_eq_right hab
        rw [hL_eq, hR_eq, ha₀_eq, hb₀_eq] at hbound
        omega
      · have hL_eq : L = b₀.1 := min_eq_right hba
        have hR_eq : R = a₀.1 := max_eq_left hba
        rw [hL_eq, hR_eq, ha₀_eq, hb₀_eq] at hbound
        omega
    set lo : ℤ := M - (2 * (δ : ℤ) + 1)
    set hi : ℤ := m + (2 * (δ : ℤ) + 1)
    have hwidth : hi - lo ≤ 2 * (δ : ℤ) := by omega
    have hout_all : ∀ i ≤ n, (i + ℓ ≤ L ∨ R + ℓ ≤ i) →
        lo ≤ Coding.rdsPrefixSum x i ∧ Coding.rdsPrefixSum x i ≤ hi := by
      intro i hin hLR
      rcases hLR with hiL | hRi
      · have ha_bound := rdsPrefixSum_sub_le_of_slb hℓ_even hx (show i ≤ a₀.1 by omega)
          (by omega) (by omega)
        have hb_bound := rdsPrefixSum_sub_le_of_slb hℓ_even hx (show i ≤ b₀.1 by omega)
          (by omega) (by omega)
        rw [ha₀_eq] at ha_bound
        rw [hb₀_eq] at hb_bound
        omega
      · have ha_bound := rdsPrefixSum_sub_le_of_slb hℓ_even hx (show a₀.1 ≤ i by omega)
          hin (by omega)
        have hb_bound := rdsPrefixSum_sub_le_of_slb hℓ_even hx (show b₀.1 ≤ i by omega)
          hin (by omega)
        rw [ha₀_eq] at ha_bound
        rw [hb₀_eq] at hb_bound
        omega
    by_cases hL : L < ℓ <;> by_cases hR : n < R + ℓ
    · have hn3 : n < 3 * ℓ := by omega
      let patch : Fin (3 * ℓ) → ZMod 2 := fun j ↦ if h : j.1 < n then x ⟨j.1, h⟩ else 0
      refine ⟨(Coding.alternatingWord n, ⟨1, by decide⟩, 0, 0, patch), ?_, ?_⟩
      · simp only [S, Finset.mem_product, Finset.mem_univ, and_true, Coding.mem_rdsWords,
          Coding.isRDSWord_def]
        have h1 := Coding.rdsDiscrepancy_alternatingWord_le_one n
        omega
      · ext i
        have hi3 : i.1 < 3 * ℓ := by omega
        simp [decodeSLB, patch, hi3]
    · set q_val := R + ℓ
      have hqn : q_val ≤ n := by omega
      have hq3 : q_val < 3 * ℓ := by omega
      have hB : lo ≤ Coding.rdsPrefixSum x q_val ∧ Coding.rdsPrefixSum x q_val ≤ hi :=
        hout_all q_val hqn (Or.inr le_rfl)
      have hzero_or_hi : Coding.rdsPrefixSum x q_val = 0 → hi ≤ 2 * (δ : ℤ) := by
        intro hq0
        omega
      obtain ⟨u, hu⟩ := exists_rdsWord_prefix hδ x q_val hqn lo hi hwidth (by omega) (by omega)
        hB hzero_or_hi fun i hin hiq ↦ hout_all i hin (Or.inr hiq)
      let patch : Fin (3 * ℓ) → ZMod 2 := fun j ↦ if h : j.1 < q_val then x ⟨j.1, by omega⟩ else 0
      refine ⟨(spliceWindow x 0 q_val u, ⟨2, by decide⟩, 0, ⟨q_val, by omega⟩, patch), ?_, ?_⟩
      · simp [S, hu]
      · ext i
        simp only [decodeSLB, Fin.val_mk]
        split_ifs with hcond
        · simp [patch, hcond.1]
        · have hnlt0 : ¬ (i.1 < 0) := by omega
          have hiq : ¬ (i.1 < q_val) := by omega
          simp [spliceWindow, hnlt0, hiq]
    · set p_val := L - ℓ
      have hpn : p_val ≤ n := by omega
      have hnp3 : n - p_val < 3 * ℓ := by omega
      have hA : lo ≤ Coding.rdsPrefixSum x p_val ∧ Coding.rdsPrefixSum x p_val ≤ hi :=
        hout_all p_val hpn (Or.inl (by omega))
      obtain ⟨u, hu⟩ := exists_rdsWord_suffix hδ x p_val hpn lo hi hwidth hA
        fun i hin hip ↦ hout_all i hin (Or.inl (by omega))
      let patch : Fin (3 * ℓ) → ZMod 2 :=
        fun j ↦ if h : p_val + j.1 < n then x ⟨p_val + j.1, h⟩ else 0
      refine ⟨(spliceWindow x p_val n u, ⟨3, by decide⟩, ⟨p_val, by omega⟩, 0, patch), ?_, ?_⟩
      · simp [S, hu]
      · ext i
        simp only [decodeSLB]
        split_ifs with hcond
        · simp only [patch]
          split_ifs
          · exact congrArg x (Fin.ext (by dsimp only; omega))
          · omega
        · have hilt : i.1 < p_val := by omega
          simp [spliceWindow, hilt]
    · set p_val := L - ℓ
      set q_val := R + ℓ
      have hpq : p_val ≤ q_val := by omega
      have hqn : q_val ≤ n := by omega
      have hqp3 : q_val - p_val < 3 * ℓ := by omega
      have hA : lo ≤ Coding.rdsPrefixSum x p_val ∧ Coding.rdsPrefixSum x p_val ≤ hi :=
        hout_all p_val (by omega) (Or.inl (by omega))
      have hB : lo ≤ Coding.rdsPrefixSum x q_val ∧ Coding.rdsPrefixSum x q_val ≤ hi :=
        hout_all q_val hqn (Or.inr le_rfl)
      obtain ⟨u, hu⟩ := exists_rdsWord_splice hδ x p_val q_val hpq hqn lo hi hwidth hA hB
        fun i hin hLR ↦ hout_all i hin (by rcases hLR with hip | hiq <;> [left; right] <;> omega)
      let patch : Fin (3 * ℓ) → ZMod 2 :=
        fun j ↦ if h : p_val + j.1 < q_val then x ⟨p_val + j.1, by omega⟩ else 0
      refine ⟨(spliceWindow x p_val q_val u, ⟨4, by decide⟩,
          ⟨p_val, by omega⟩, ⟨q_val, by omega⟩, patch), ?_, ?_⟩
      · simp [S, hu]
      · ext i
        simp only [decodeSLB]
        split_ifs with hcond
        · simp only [patch]
          split_ifs
          · exact congrArg x (Fin.ext (by dsimp only; omega))
          · omega
        · by_cases hip : i.1 < p_val
          · simp [spliceWindow, hip]
          · have hiq : ¬ (i.1 < q_val) := by
              intro hlt
              exact hcond ⟨by omega, hlt, by omega⟩
            simp [spliceWindow, hip, hiq]

private lemma tendsto_logb_poly_div_zero (ℓ : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦
        Real.logb 2 ((5 * (n + 1) ^ 2 * 2 ^ (3 * ℓ) : ℕ) : ℝ) / (n : ℝ))
      Filter.atTop (nhds 0) := by
  have hlog_div : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ))
      Filter.atTop (nhds 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hlogb_div : Filter.Tendsto (fun n : ℕ ↦ Real.logb 2 (n : ℝ) / (n : ℝ))
      Filter.atTop (nhds 0) := by
    have heq : (fun n : ℕ ↦ Real.logb 2 (n : ℝ) / (n : ℝ)) =
        fun n : ℕ ↦ (Real.log (n : ℝ) / (n : ℝ)) / Real.log 2 := by
      ext n
      rw [← Real.log_div_log]
      ring
    rw [heq]
    simpa using hlog_div.div_const (Real.log 2)
  have hconst_div : Filter.Tendsto (fun n : ℕ ↦ ((3 * ℓ + 5 : ℕ) : ℝ) / (n : ℝ))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hupper : Filter.Tendsto
      (fun n : ℕ ↦ ((3 * ℓ + 5 : ℕ) : ℝ) / (n : ℝ) + 2 * (Real.logb 2 (n : ℝ) / (n : ℝ)))
      Filter.atTop (nhds 0) := by
    simpa using hconst_div.add (hlogb_div.const_mul 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · refine Filter.Eventually.of_forall fun n ↦ ?_
    have hnat_pos : 0 < 5 * (n + 1) ^ 2 * 2 ^ (3 * ℓ) := by positivity
    have h1 : (1 : ℝ) ≤ ((5 * (n + 1) ^ 2 * 2 ^ (3 * ℓ) : ℕ) : ℝ) := by
      exact_mod_cast (hnat_pos : 1 ≤ 5 * (n + 1) ^ 2 * 2 ^ (3 * ℓ))
    have hlog : 0 ≤ Real.logb 2 ((5 * (n + 1) ^ 2 * 2 ^ (3 * ℓ) : ℕ) : ℝ) :=
      Real.logb_nonneg (by norm_num) h1
    exact div_nonneg hlog (Nat.cast_nonneg n)
  · refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hnat : 5 * (n + 1) ^ 2 * 2 ^ (3 * ℓ) ≤ 2 ^ (3 * ℓ + 5) * n ^ 2 := by
      have h1 : n + 1 ≤ 2 * n := by omega
      calc 5 * (n + 1) ^ 2 * 2 ^ (3 * ℓ)
          ≤ 8 * (2 * n) ^ 2 * 2 ^ (3 * ℓ) := by gcongr; omega
        _ = 2 ^ (3 * ℓ + 5) * n ^ 2 := by rw [pow_add]; ring
    have hpos_lhs : (0 : ℝ) < ((5 * (n + 1) ^ 2 * 2 ^ (3 * ℓ) : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < 5 * (n + 1) ^ 2 * 2 ^ (3 * ℓ) by positivity)
    have hle_real : ((5 * (n + 1) ^ 2 * 2 ^ (3 * ℓ) : ℕ) : ℝ) ≤
        (2 : ℝ) ^ (3 * ℓ + 5) * (n : ℝ) ^ 2 := by
      exact_mod_cast hnat
    have hlog_le : Real.logb 2 ((5 * (n + 1) ^ 2 * 2 ^ (3 * ℓ) : ℕ) : ℝ) ≤
        ((3 * ℓ + 5 : ℕ) : ℝ) + 2 * Real.logb 2 (n : ℝ) := by
      calc Real.logb 2 ((5 * (n + 1) ^ 2 * 2 ^ (3 * ℓ) : ℕ) : ℝ)
          ≤ Real.logb 2 ((2 : ℝ) ^ (3 * ℓ + 5) * (n : ℝ) ^ 2) :=
            Real.logb_le_logb_of_le (by norm_num) hpos_lhs hle_real
        _ = Real.logb 2 ((2 : ℝ) ^ (3 * ℓ + 5)) + Real.logb 2 ((n : ℝ) ^ 2) :=
            Real.logb_mul (by positivity) (by positivity)
        _ = ((3 * ℓ + 5 : ℕ) : ℝ) + 2 * Real.logb 2 (n : ℝ) := by
            rw [← Real.rpow_natCast (2 : ℝ) (3 * ℓ + 5),
              Real.logb_rpow (by norm_num) (by norm_num), Real.logb_pow 2 (n : ℝ) 2]
            push_cast
            ring
    calc Real.logb 2 ((5 * (n + 1) ^ 2 * 2 ^ (3 * ℓ) : ℕ) : ℝ) / (n : ℝ)
        ≤ (((3 * ℓ + 5 : ℕ) : ℝ) + 2 * Real.logb 2 (n : ℝ)) / (n : ℝ) :=
          div_le_div_of_nonneg_right hlog_le (Nat.cast_nonneg n)
      _ = ((3 * ℓ + 5 : ℕ) : ℝ) / (n : ℝ) + 2 * (Real.logb 2 (n : ℝ) / (n : ℝ)) := by ring

/-- Capacity equality `ℂ(≥ ℓ, δ) = ℂ_RDS(2δ + 1)` for every positive even `ℓ` and positive `δ`. -/
theorem stronglyLocallyBalancedCapacity_eq_rdsCapacity {ℓ δ : ℕ}
    (_hℓ_pos : 0 < ℓ) (hℓ_even : Even ℓ) (hδ : 0 < δ) :
    Coding.stronglyLocallyBalancedCapacity ℓ δ = Coding.rdsCapacity (2 * (δ : ℤ) + 1) := by
  refine le_antisymm ?_ rdsCapacity_le_stronglyLocallyBalancedCapacity
  rw [Coding.stronglyLocallyBalancedCapacity_def, Coding.rdsCapacity_def]
  set f : ℕ → ℝ := fun n ↦
    Real.logb 2 ((Coding.stronglyLocallyBalancedWords n ℓ δ).card : ℝ) / (n : ℝ)
  set g : ℕ → ℝ := fun n ↦
    Real.logb 2 ((Coding.rdsWords n (2 * (δ : ℤ) + 1)).card : ℝ) / (n : ℝ)
  set h : ℕ → ℝ := fun n ↦
    Real.logb 2 ((5 * (n + 1) ^ 2 * 2 ^ (3 * ℓ) : ℕ) : ℝ) / (n : ℝ)
  have hf_cobdd : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop f := by
    refine Filter.isCoboundedUnder_le_of_le Filter.atTop (x := (0 : ℝ)) fun n ↦ ?_
    have h1 : (1 : ℝ) ≤ ((Coding.stronglyLocallyBalancedWords n ℓ δ).card : ℝ) := by
      exact_mod_cast Coding.one_le_card_stronglyLocallyBalancedWords n ℓ δ
    have hlog : 0 ≤ Real.logb 2 ((Coding.stronglyLocallyBalancedWords n ℓ δ).card : ℝ) :=
      Real.logb_nonneg (by norm_num) h1
    positivity
  have hg_bdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop g := by
    refine ⟨(1 : ℝ), Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    change Real.logb 2 ((Coding.rdsWords n (2 * (δ : ℤ) + 1)).card : ℝ) / (n : ℝ) ≤ 1
    rw [div_le_one hn_pos]
    have hpos : (0 : ℝ) < ((Coding.rdsWords n (2 * (δ : ℤ) + 1)).card : ℝ) := by
      exact_mod_cast one_le_card_rdsWords_odd n δ
    have hcard : (Coding.rdsWords n (2 * (δ : ℤ) + 1)).card ≤ 2 ^ n :=
      le_trans (Finset.card_le_card rdsWords_subset_stronglyLocallyBalancedWords)
        (Coding.card_stronglyLocallyBalancedWords_le_two_pow n ℓ δ)
    have hle : ((Coding.rdsWords n (2 * (δ : ℤ) + 1)).card : ℝ) ≤ (2 : ℝ) ^ n := by
      exact_mod_cast hcard
    calc Real.logb 2 ((Coding.rdsWords n (2 * (δ : ℤ) + 1)).card : ℝ)
        ≤ Real.logb 2 ((2 : ℝ) ^ n) := Real.logb_le_logb_of_le (by norm_num) hpos hle
      _ = Real.logb 2 ((2 : ℝ) ^ (n : ℝ)) := by rw [Real.rpow_natCast]
      _ = n := Real.logb_rpow (by norm_num) (by norm_num)
  have hfg : ∀ᶠ n in Filter.atTop, f n ≤ g n + h n := by
    refine Filter.eventually_atTop.mpr ⟨1, fun n _ ↦ ?_⟩
    have hcard := card_stronglyLocallyBalancedWords_le hℓ_even hδ n
    have hpos_slb : (0 : ℝ) < ((Coding.stronglyLocallyBalancedWords n ℓ δ).card : ℝ) := by
      exact_mod_cast Coding.one_le_card_stronglyLocallyBalancedWords n ℓ δ
    have hpos_rds : (0 : ℝ) < ((Coding.rdsWords n (2 * (δ : ℤ) + 1)).card : ℝ) := by
      exact_mod_cast one_le_card_rdsWords_odd n δ
    have hpos_poly : (0 : ℝ) < ((5 * (n + 1) ^ 2 * 2 ^ (3 * ℓ) : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < 5 * (n + 1) ^ 2 * 2 ^ (3 * ℓ) by positivity)
    have hle_real : ((Coding.stronglyLocallyBalancedWords n ℓ δ).card : ℝ) ≤
        ((Coding.rdsWords n (2 * (δ : ℤ) + 1)).card : ℝ) *
          ((5 * (n + 1) ^ 2 * 2 ^ (3 * ℓ) : ℕ) : ℝ) := by
      exact_mod_cast hcard
    have hlog_le : Real.logb 2 ((Coding.stronglyLocallyBalancedWords n ℓ δ).card : ℝ) ≤
        Real.logb 2 ((Coding.rdsWords n (2 * (δ : ℤ) + 1)).card : ℝ) +
          Real.logb 2 ((5 * (n + 1) ^ 2 * 2 ^ (3 * ℓ) : ℕ) : ℝ) := by
      calc Real.logb 2 ((Coding.stronglyLocallyBalancedWords n ℓ δ).card : ℝ)
          ≤ Real.logb 2 (((Coding.rdsWords n (2 * (δ : ℤ) + 1)).card : ℝ) *
              ((5 * (n + 1) ^ 2 * 2 ^ (3 * ℓ) : ℕ) : ℝ)) :=
            Real.logb_le_logb_of_le (by norm_num) hpos_slb hle_real
        _ = Real.logb 2 ((Coding.rdsWords n (2 * (δ : ℤ) + 1)).card : ℝ) +
              Real.logb 2 ((5 * (n + 1) ^ 2 * 2 ^ (3 * ℓ) : ℕ) : ℝ) :=
            Real.logb_mul hpos_rds.ne' hpos_poly.ne'
    calc f n
        ≤ (Real.logb 2 ((Coding.rdsWords n (2 * (δ : ℤ) + 1)).card : ℝ) +
            Real.logb 2 ((5 * (n + 1) ^ 2 * 2 ^ (3 * ℓ) : ℕ) : ℝ)) / (n : ℝ) :=
          div_le_div_of_nonneg_right hlog_le (Nat.cast_nonneg n)
      _ = g n + h n := by simp [g, h, add_div]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hg_lt : ∀ᶠ n in Filter.atTop, g n < Filter.limsup g Filter.atTop + ε / 2 :=
    Filter.eventually_lt_of_limsup_lt (by linarith) hg_bdd
  have hh_lt : ∀ᶠ n in Filter.atTop, h n < ε / 2 :=
    (tendsto_order.1 (tendsto_logb_poly_div_zero ℓ)).2 (ε / 2) (by positivity)
  refine Filter.limsup_le_of_le hf_cobdd ?_
  filter_upwards [hfg, hg_lt, hh_lt] with n hn1 hn2 hn3
  linarith

end ParityBridgeAndCapacity

end Papers.arxiv_2201_12238
