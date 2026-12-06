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

public import Papers.arxiv_2201_12238.OutCorePeeling

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Suffix-Class Reduction for Concatenation-Digraph Out-Cores

This module formalizes the closed-form `(ℓ, δ) = (4, 2)` analysis and the `(ℓ - 1)`-bit
suffix-class reduction for Algorithm 1 and Construction 3 from Wang, Lu, Lan, Ge, and Zhang
(`arXiv:2201.12238v1`) under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2201_12238.concatLocallyBalancedDigraph_four_two_adj`,
  `Papers.arxiv_2201_12238.outCore_four_two_eq_univ`,
  `Papers.arxiv_2201_12238.algorithm1OutDegExp_four_two`,
  `Papers.arxiv_2201_12238.algorithm1OutDegExp_four_two_three`,
  `Papers.arxiv_2201_12238.graphSearchRate_four_two_optimal`:
  closed-form analysis of `(ℓ, δ) = (4, 2)` showing `s(m) = m` and global rate `1`.
- `Papers.arxiv_2201_12238.concatLocallyBalancedDigraph_adj_iff`,
  `Papers.arxiv_2201_12238.abstractSuffixOutDeg`,
  `Papers.arxiv_2201_12238.abstractSuffixPeel`,
  `Papers.arxiv_2201_12238.abstractSuffixCore`,
  `Papers.arxiv_2201_12238.liftSuffixSet`:
  exact reduction of concatenation-digraph peeling from `2 ^ m` length-`m` words to `2 ^ (ℓ - 1)`
  suffix equivalence classes.
- `Papers.arxiv_2201_12238.bitsToNat`,
  `Papers.arxiv_2201_12238.natToBits`,
  `Papers.arxiv_2201_12238.popcountBits`:
  little-endian binary encoding/decoding and population count on `(ℓ - 1)`-bit suffixes.

## Source correspondence

Corresponds to Section IV (Algorithm 1, Construction 3, and Table 4, lines 256–302) of
`Coding-for-locally-balanced-ISIT.tex`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2201_12238

section SuffixClassReduction

private lemma iterate_succ_eq_of_subset {α : Type*}
    (f : Finset α → Finset α) (hf : ∀ S, f S ⊆ S) (U : Finset α) :
    ∀ k : ℕ, f^[k + 1] U = f^[k] U ∨ (f^[k + 1] U).card + (k + 1) ≤ U.card
  | 0 => by
      by_cases h : f U = U
      · exact Or.inl h
      · right
        have hlt : (f U).card < U.card :=
          Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hf U, h⟩)
        simpa using hlt
  | k + 1 => by
      rcases iterate_succ_eq_of_subset f hf U k with heq | hcard
      · left
        rw [Function.iterate_succ_apply' f (k + 1) U, heq, ← Function.iterate_succ_apply' f k U]
        exact heq
      · by_cases h : f^[k + 2] U = f^[k + 1] U
        · exact Or.inl h
        · right
          have hsub : f^[k + 2] U ⊆ f^[k + 1] U := by
            rw [Function.iterate_succ_apply']
            exact hf _
          have hlt : (f^[k + 2] U).card < (f^[k + 1] U).card :=
            Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hsub, h⟩)
          have hle : (f^[k + 2] U).card + (k + 2) ≤ U.card := by omega
          exact hle

/-- If `f^[k + 1] x = f^[k] x`, all subsequent iterates `f^[k + d] x` remain equal to `f^[k] x`. -/
lemma iterate_add_eq_of_succ_eq {α : Type*} (f : α → α) {k : ℕ} {x : α}
    (h : f^[k + 1] x = f^[k] x) :
    ∀ d : ℕ, f^[k + d] x = f^[k] x
  | 0 => rfl
  | d + 1 => by
      rw [← add_assoc, Function.iterate_succ_apply' f (k + d) x,
        iterate_add_eq_of_succ_eq f h d, ← Function.iterate_succ_apply' f k x, h]

/-- For `(ℓ, δ) = (4, 2)`, every pair of length-`m` binary words is adjacent in
`Coding.concatLocallyBalancedDigraph 4 2 m`. -/
theorem concatLocallyBalancedDigraph_four_two_adj (m : ℕ) (u v : Fin m → ZMod 2) :
    (Coding.concatLocallyBalancedDigraph 4 2 m).Adj u v := by
  rw [Coding.concatLocallyBalancedDigraph_adj, Coding.isLocallyBalanced_iff_two_mul_int]
  intro i h
  have hle : hammingNorm (Coding.wordSlice (Fin.append u v) i 4 h) ≤ 4 :=
    Coding.hammingNorm_binary_le _
  omega

/-- For `(ℓ, δ) = (4, 2)` and `s ≤ m`, `outCore 4 2 m s` equals `Finset.univ`. -/
theorem outCore_four_two_eq_univ (m s : ℕ) (hs : s ≤ m) :
    outCore 4 2 m s = Finset.univ := by
  refine le_antisymm (Finset.subset_univ _)
    (subset_outCore_of_minOutDegree_ge 4 2 m s Finset.univ fun u _ ↦ ?_)
  have hfilt : (Finset.univ.filter fun v : Fin m → ZMod 2 ↦
      (Coding.concatLocallyBalancedDigraph 4 2 m).Adj u v) = Finset.univ := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact concatLocallyBalancedDigraph_four_two_adj m u v
  rw [hfilt]
  simpa using (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mpr hs

/-- For `(ℓ, δ) = (4, 2)`, `algorithm1OutDegExp 4 2 m = m` for all `m`. -/
theorem algorithm1OutDegExp_four_two (m : ℕ) : algorithm1OutDegExp 4 2 m = m := by
  refine le_antisymm (algorithm1OutDegExp_le 4 2 m) ?_
  have hmax := (algorithm1OutDegExp_isMax (ℓ := 4) (δ := 2) (by decide) (by decide) m).2 m
  refine hmax ⟨Finset.univ, Finset.univ_nonempty, fun u _ ↦ ?_⟩
  have hfilt : (Finset.univ.filter fun v : Fin m → ZMod 2 ↦
      (Coding.concatLocallyBalancedDigraph 4 2 m).Adj u v) = Finset.univ := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact concatLocallyBalancedDigraph_four_two_adj m u v
  rw [hfilt]
  simp

/-- Exact Table 4 value `algorithm1OutDegExp 4 2 3 = 3` (rate `1`). -/
theorem algorithm1OutDegExp_four_two_three : algorithm1OutDegExp 4 2 3 = 3 :=
  algorithm1OutDegExp_four_two 3

/-- Global optimality of `(s', m') = (3, 3)` (rate `1`) for `(ℓ, δ) = (4, 2)` across all `m ≥ 3`. -/
theorem graphSearchRate_four_two_optimal (m : ℕ) (hm : 3 ≤ m) :
    (algorithm1OutDegExp 4 2 m : ℝ) / (m : ℝ) ≤
      (algorithm1OutDegExp 4 2 3 : ℝ) / (3 : ℝ) := by
  rw [algorithm1OutDegExp_four_two m, algorithm1OutDegExp_four_two 3]
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  simp [hm0]

/-- First `p` bits of a length-`m` binary word (`p ≤ m`). -/
def prefixWord (p m : ℕ) (_hp : p ≤ m) (v : Fin m → ZMod 2) : Fin p → ZMod 2 :=
  fun j ↦ v ⟨j.1, by omega⟩

/-- Coordinate evaluation of `prefixWord`. -/
@[simp]
lemma prefixWord_apply (p m : ℕ) (hp : p ≤ m) (v : Fin m → ZMod 2) (j : Fin p) :
    prefixWord p m hp v j = v ⟨j.1, by omega⟩ := by
  rfl

/-- Last `p` bits of a length-`m` binary word (`p ≤ m`). -/
def suffixWord (p m : ℕ) (_hp : p ≤ m) (u : Fin m → ZMod 2) : Fin p → ZMod 2 :=
  fun j ↦ u ⟨m - p + j.1, by omega⟩

/-- Coordinate evaluation of `suffixWord`. -/
@[simp]
lemma suffixWord_apply (p m : ℕ) (hp : p ≤ m) (u : Fin m → ZMod 2) (j : Fin p) :
    suffixWord p m hp u j = u ⟨m - p + j.1, by omega⟩ := by
  rfl

private lemma append_suffixWord_prefixWord_eq_wordSlice (p m : ℕ) (hp : p ≤ m)
    (u v : Fin m → ZMod 2) :
    Fin.append (suffixWord p m hp u) (prefixWord p m hp v) =
      Coding.wordSlice (Fin.append u v) (m - p) (p + p) (by omega) := by
  ext r
  rw [Coding.wordSlice_apply]
  refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) r
  · rw [Fin.append_left]
    have hidx : (⟨m - p + (Fin.castAdd p a).1, by omega⟩ : Fin (m + m)) =
        Fin.castAdd m ⟨m - p + a.1, by omega⟩ := by ext; simp
    rw [hidx, Fin.append_left]
    rfl
  · rw [Fin.append_right]
    have hidx : (⟨m - p + (Fin.natAdd p b).1, by omega⟩ : Fin (m + m)) =
        Fin.natAdd m ⟨b.1, by omega⟩ := by ext; simp; omega
    rw [hidx, Fin.append_right]
    rfl

/-- Exact decomposition of adjacency in `Coding.concatLocallyBalancedDigraph ℓ δ m` into local
balance of both endpoints and local balance across their `(ℓ - 1)`-bit boundary. -/
theorem concatLocallyBalancedDigraph_adj_iff (ℓ δ m : ℕ) (hℓ : 1 ≤ ℓ) (hp : ℓ - 1 ≤ m)
    (u v : Fin m → ZMod 2) :
    (Coding.concatLocallyBalancedDigraph ℓ δ m).Adj u v ↔
      Coding.IsLocallyBalanced ℓ δ u ∧ Coding.IsLocallyBalanced ℓ δ v ∧
        Coding.IsLocallyBalanced ℓ δ
          (Fin.append (suffixWord (ℓ - 1) m hp u) (prefixWord (ℓ - 1) m hp v)) := by
  rw [Coding.concatLocallyBalancedDigraph_adj]
  set p := ℓ - 1
  constructor
  · intro hadj
    refine ⟨Coding.isLocallyBalanced_left_of_append hadj,
      Coding.isLocallyBalanced_right_of_append hadj, ?_⟩
    rw [append_suffixWord_prefixWord_eq_wordSlice p m hp u v]
    exact hadj.wordSlice (m - p) (p + p) (by omega)
  · rintro ⟨hu, hv, hcross⟩ i hi
    by_cases hi1 : i + ℓ ≤ m
    · rw [Coding.wordSlice_append_left u v i ℓ hi1]
      exact hu i hi1
    · by_cases hi2 : m ≤ i
      · rw [Coding.wordSlice_append_right u v i ℓ hi2 hi]
        exact hv (i - m) (by omega)
      · have hslice :
            Coding.wordSlice (Fin.append u v) i ℓ hi =
              Coding.wordSlice (Fin.append (suffixWord p m hp u) (prefixWord p m hp v))
                (i - (m - p)) ℓ (by omega) := by
          rw [append_suffixWord_prefixWord_eq_wordSlice p m hp u v, Coding.wordSlice_wordSlice]
          congr 1; omega
        rw [hslice]
        exact hcross (i - (m - p)) (by omega)

/-- Out-degree of suffix class `σ` into words whose `(ℓ - 1)`-bit suffix lies in `S`. -/
def abstractSuffixOutDeg (ℓ δ m : ℕ) (hp : ℓ - 1 ≤ m)
    (S : Finset (Fin (ℓ - 1) → ZMod 2)) (σ : Fin (ℓ - 1) → ZMod 2) : ℕ :=
  ((Coding.locallyBalancedWords m ℓ δ).filter fun v ↦
    suffixWord (ℓ - 1) m hp v ∈ S ∧
      Coding.IsLocallyBalanced ℓ δ
        (Fin.append σ (prefixWord (ℓ - 1) m hp v))).card

/-- Definitional unfolding of `abstractSuffixOutDeg`. -/
lemma abstractSuffixOutDeg_def (ℓ δ m : ℕ) (hp : ℓ - 1 ≤ m)
    (S : Finset (Fin (ℓ - 1) → ZMod 2)) (σ : Fin (ℓ - 1) → ZMod 2) :
    abstractSuffixOutDeg ℓ δ m hp S σ =
      ((Coding.locallyBalancedWords m ℓ δ).filter fun v ↦
        suffixWord (ℓ - 1) m hp v ∈ S ∧
          Coding.IsLocallyBalanced ℓ δ
            (Fin.append σ (prefixWord (ℓ - 1) m hp v))).card := by
  rfl

/-- One suffix-class peeling step over `Finset (Fin (ℓ - 1) → ZMod 2)`. -/
def abstractSuffixPeel (ℓ δ m s : ℕ) (hp : ℓ - 1 ≤ m)
    (S : Finset (Fin (ℓ - 1) → ZMod 2)) : Finset (Fin (ℓ - 1) → ZMod 2) :=
  S.filter fun σ ↦ 2 ^ s ≤ abstractSuffixOutDeg ℓ δ m hp S σ

/-- Definitional unfolding of `abstractSuffixPeel`. -/
lemma abstractSuffixPeel_def (ℓ δ m s : ℕ) (hp : ℓ - 1 ≤ m)
    (S : Finset (Fin (ℓ - 1) → ZMod 2)) :
    abstractSuffixPeel ℓ δ m s hp S =
      S.filter fun σ ↦ 2 ^ s ≤ abstractSuffixOutDeg ℓ δ m hp S σ := by
  rfl

/-- Membership characterization for `abstractSuffixPeel`. -/
@[simp]
lemma mem_abstractSuffixPeel (ℓ δ m s : ℕ) (hp : ℓ - 1 ≤ m)
    (S : Finset (Fin (ℓ - 1) → ZMod 2)) (σ : Fin (ℓ - 1) → ZMod 2) :
    σ ∈ abstractSuffixPeel ℓ δ m s hp S ↔
      σ ∈ S ∧ 2 ^ s ≤ abstractSuffixOutDeg ℓ δ m hp S σ := by
  rw [abstractSuffixPeel, Finset.mem_filter]

/-- Suffix-class out-core obtained by `2 ^ (ℓ - 1)` peeling steps from `Finset.univ`. -/
def abstractSuffixCore (ℓ δ m s : ℕ) (hp : ℓ - 1 ≤ m) : Finset (Fin (ℓ - 1) → ZMod 2) :=
  (abstractSuffixPeel ℓ δ m s hp)^[2 ^ (ℓ - 1)] Finset.univ

/-- Definitional unfolding of `abstractSuffixCore`. -/
lemma abstractSuffixCore_def (ℓ δ m s : ℕ) (hp : ℓ - 1 ≤ m) :
    abstractSuffixCore ℓ δ m s hp =
      (abstractSuffixPeel ℓ δ m s hp)^[2 ^ (ℓ - 1)] Finset.univ := by
  rfl

/-- Lift of a suffix-class subset `S` to `(ℓ, δ)`-locally balanced words of length `m`. -/
def liftSuffixSet (ℓ δ m : ℕ) (hp : ℓ - 1 ≤ m)
    (S : Finset (Fin (ℓ - 1) → ZMod 2)) : Finset (Fin m → ZMod 2) :=
  (Coding.locallyBalancedWords m ℓ δ).filter fun u ↦ suffixWord (ℓ - 1) m hp u ∈ S

private lemma filter_liftSuffixSet_adj (ℓ δ m : ℕ) (hℓ : 1 ≤ ℓ) (hp : ℓ - 1 ≤ m)
    (S : Finset (Fin (ℓ - 1) → ZMod 2)) {u : Fin m → ZMod 2}
    (hu : Coding.IsLocallyBalanced ℓ δ u) :
    ((liftSuffixSet ℓ δ m hp S).filter fun v ↦
      (Coding.concatLocallyBalancedDigraph ℓ δ m).Adj u v) =
    ((Coding.locallyBalancedWords m ℓ δ).filter fun v ↦
      suffixWord (ℓ - 1) m hp v ∈ S ∧
        Coding.IsLocallyBalanced ℓ δ
          (Fin.append (suffixWord (ℓ - 1) m hp u) (prefixWord (ℓ - 1) m hp v))) := by
  ext v
  simp only [liftSuffixSet, Finset.mem_filter, Coding.mem_locallyBalancedWords]
  rw [concatLocallyBalancedDigraph_adj_iff ℓ δ m hℓ hp u v]
  tauto

private lemma peelStep_liftSuffixSet (ℓ δ m s : ℕ) (hℓ : 1 ≤ ℓ) (hp : ℓ - 1 ≤ m)
    (S : Finset (Fin (ℓ - 1) → ZMod 2)) :
    peelStep ℓ δ m s (liftSuffixSet ℓ δ m hp S) =
      liftSuffixSet ℓ δ m hp (abstractSuffixPeel ℓ δ m s hp S) := by
  ext u
  simp only [mem_peelStep, liftSuffixSet, abstractSuffixPeel, Finset.mem_filter]
  constructor
  · rintro ⟨⟨hu, hsu⟩, hdeg⟩
    have hadj := congr_arg Finset.card
      (filter_liftSuffixSet_adj ℓ δ m hℓ hp S (Coding.mem_locallyBalancedWords.mp hu))
    dsimp only [liftSuffixSet] at hadj
    exact ⟨hu, hsu, by dsimp only [abstractSuffixOutDeg]; rw [← hadj]; exact hdeg⟩
  · rintro ⟨hu, hsu, hdeg⟩
    have hadj := congr_arg Finset.card
      (filter_liftSuffixSet_adj ℓ δ m hℓ hp S (Coding.mem_locallyBalancedWords.mp hu))
    dsimp only [liftSuffixSet] at hadj
    exact ⟨⟨hu, hsu⟩, by rw [hadj]; exact hdeg⟩

private lemma peelStep_univ_eq_liftSuffixSet (ℓ δ m s : ℕ) (hℓ : 1 ≤ ℓ) (hp : ℓ - 1 ≤ m) :
    peelStep ℓ δ m s Finset.univ =
      liftSuffixSet ℓ δ m hp (abstractSuffixPeel ℓ δ m s hp Finset.univ) := by
  have huniv : liftSuffixSet ℓ δ m hp Finset.univ = Coding.locallyBalancedWords m ℓ δ := by
    ext u; simp [liftSuffixSet]
  ext u
  simp only [mem_peelStep, Finset.mem_univ, true_and, liftSuffixSet, abstractSuffixPeel,
    Finset.mem_filter]
  have hsub : ∀ hu : Coding.IsLocallyBalanced ℓ δ u,
      (Finset.univ.filter fun v ↦ (Coding.concatLocallyBalancedDigraph ℓ δ m).Adj u v) =
      ((liftSuffixSet ℓ δ m hp Finset.univ).filter fun v ↦
        (Coding.concatLocallyBalancedDigraph ℓ δ m).Adj u v) := fun hu ↦ by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, huniv,
      Coding.mem_locallyBalancedWords]
    rw [concatLocallyBalancedDigraph_adj_iff ℓ δ m hℓ hp u v]
    tauto
  constructor
  · intro hdeg
    have hpos : 0 < (Finset.univ.filter fun v ↦
        (Coding.concatLocallyBalancedDigraph ℓ δ m).Adj u v).card := by
      have h1 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
      omega
    rcases Finset.card_pos.mp hpos with ⟨v₀, hv₀⟩
    have hu : Coding.IsLocallyBalanced ℓ δ u :=
      ((concatLocallyBalancedDigraph_adj_iff ℓ δ m hℓ hp u v₀).mp
        (Finset.mem_filter.mp hv₀).2).1
    have hadj := congr_arg Finset.card (filter_liftSuffixSet_adj ℓ δ m hℓ hp Finset.univ hu)
    refine ⟨Coding.mem_locallyBalancedWords.mpr hu, ?_⟩
    dsimp only [abstractSuffixOutDeg]
    rw [← hadj, ← hsub hu]
    exact hdeg
  · rintro ⟨hu, hdeg⟩
    have hu' := Coding.mem_locallyBalancedWords.mp hu
    have hadj := congr_arg Finset.card (filter_liftSuffixSet_adj ℓ δ m hℓ hp Finset.univ hu')
    rw [hsub hu', hadj]
    exact hdeg

private lemma iterate_peelStep_eq_liftSuffixSet (ℓ δ m s : ℕ) (hℓ : 1 ≤ ℓ) (hp : ℓ - 1 ≤ m) :
    ∀ k : ℕ,
      (peelStep ℓ δ m s)^[k + 1] Finset.univ =
        liftSuffixSet ℓ δ m hp ((abstractSuffixPeel ℓ δ m s hp)^[k + 1] Finset.univ)
  | 0 => peelStep_univ_eq_liftSuffixSet ℓ δ m s hℓ hp
  | k + 1 => by
      rw [Function.iterate_succ_apply' (peelStep ℓ δ m s) (k + 1) Finset.univ,
        iterate_peelStep_eq_liftSuffixSet ℓ δ m s hℓ hp k,
        peelStep_liftSuffixSet ℓ δ m s hℓ hp,
        ← Function.iterate_succ_apply' (abstractSuffixPeel ℓ δ m s hp) (k + 1) Finset.univ]

/-- `abstractSuffixCore` is a fixed point of `abstractSuffixPeel`. -/
theorem abstractSuffixPeel_abstractSuffixCore_eq (ℓ δ m s : ℕ) (hp : ℓ - 1 ≤ m) :
    abstractSuffixPeel ℓ δ m s hp (abstractSuffixCore ℓ δ m s hp) =
      abstractSuffixCore ℓ δ m s hp := by
  have hstab := iterate_succ_eq_of_subset (abstractSuffixPeel ℓ δ m s hp)
    (fun S ↦ Finset.filter_subset _ S)
    (Finset.univ : Finset (Fin (ℓ - 1) → ZMod 2)) (2 ^ (ℓ - 1))
  have hcard : (Finset.univ : Finset (Fin (ℓ - 1) → ZMod 2)).card = 2 ^ (ℓ - 1) := by simp
  rcases hstab with heq | hle
  · rw [Function.iterate_succ_apply'] at heq
    exact heq
  · omega

/-- Nonemptiness of `outCore ℓ δ m s` is equivalent to nonemptiness of
`abstractSuffixCore ℓ δ m s hp`. -/
theorem outCore_nonempty_iff_abstractSuffixCore_nonempty (ℓ δ m s : ℕ) (hℓ : 1 ≤ ℓ)
    (hp : ℓ - 1 ≤ m) :
    (outCore ℓ δ m s).Nonempty ↔ (abstractSuffixCore ℓ δ m s hp).Nonempty := by
  have h1 : (peelStep ℓ δ m s)^[2 ^ m + 1] Finset.univ =
      (peelStep ℓ δ m s)^[2 ^ m] Finset.univ := by
    rw [Function.iterate_succ_apply', ← outCore_def]
    exact peelStep_outCore_eq ℓ δ m s
  have h2 : (abstractSuffixPeel ℓ δ m s hp)^[2 ^ (ℓ - 1) + 1] Finset.univ =
      (abstractSuffixPeel ℓ δ m s hp)^[2 ^ (ℓ - 1)] Finset.univ := by
    rw [Function.iterate_succ_apply']
    exact abstractSuffixPeel_abstractSuffixCore_eq ℓ δ m s hp
  have hout :
      outCore ℓ δ m s = liftSuffixSet ℓ δ m hp (abstractSuffixCore ℓ δ m s hp) := by
    have hL : outCore ℓ δ m s = (peelStep ℓ δ m s)^[2 ^ m + (2 ^ (ℓ - 1) + 1)] Finset.univ := by
      rw [outCore_def]
      exact (iterate_add_eq_of_succ_eq (peelStep ℓ δ m s) h1 (2 ^ (ℓ - 1) + 1)).symm
    have hR : abstractSuffixCore ℓ δ m s hp =
        (abstractSuffixPeel ℓ δ m s hp)^[2 ^ (ℓ - 1) + (2 ^ m + 1)] Finset.univ :=
      (iterate_add_eq_of_succ_eq (abstractSuffixPeel ℓ δ m s hp) h2 (2 ^ m + 1)).symm
    have hidx : 2 ^ m + (2 ^ (ℓ - 1) + 1) = (2 ^ m + 2 ^ (ℓ - 1)) + 1 := by omega
    have hidx2 : 2 ^ (ℓ - 1) + (2 ^ m + 1) = (2 ^ m + 2 ^ (ℓ - 1)) + 1 := by omega
    rw [hL, hidx, iterate_peelStep_eq_liftSuffixSet ℓ δ m s hℓ hp (2 ^ m + 2 ^ (ℓ - 1)),
      ← hidx2, ← hR]
  rw [hout]
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨suffixWord (ℓ - 1) m hp u, (Finset.mem_filter.mp hu).2⟩
  · rintro ⟨σ, hσ⟩
    have hfix : σ ∈ abstractSuffixPeel ℓ δ m s hp (abstractSuffixCore ℓ δ m s hp) := by
      rwa [abstractSuffixPeel_abstractSuffixCore_eq]
    have hdeg := (Finset.mem_filter.mp hfix).2
    have hpos : 0 < abstractSuffixOutDeg ℓ δ m hp (abstractSuffixCore ℓ δ m s hp) σ := by
      have h1pow : 1 ≤ 2 ^ s := Nat.one_le_two_pow
      omega
    rcases Finset.card_pos.mp hpos with ⟨v, hv⟩
    rw [Finset.mem_filter] at hv
    exact ⟨v, Finset.mem_filter.mpr ⟨hv.1, hv.2.1⟩⟩

/-- Any nonempty suffix-class post-fixed point `S ⊆ abstractSuffixPeel ℓ δ m s hp S` lifts to a
nonempty vertex set of minimum induced out-degree at least `2 ^ s`. -/
theorem liftSuffixSet_nonempty_of_abstractSuffixPeel_sub (ℓ δ m s : ℕ)
    (hp : ℓ - 1 ≤ m) (S : Finset (Fin (ℓ - 1) → ZMod 2)) (hSne : S.Nonempty)
    (hsub : S ⊆ abstractSuffixPeel ℓ δ m s hp S) :
    (liftSuffixSet ℓ δ m hp S).Nonempty ∧
      ∀ u ∈ liftSuffixSet ℓ δ m hp S,
        2 ^ s ≤
          ((liftSuffixSet ℓ δ m hp S).filter fun v ↦
            (Coding.concatLocallyBalancedDigraph ℓ δ m).Adj u v).card := by
  refine ⟨?_, fun u hu ↦ ?_⟩
  · rcases hSne with ⟨σ, hσ⟩
    have hdeg := (Finset.mem_filter.mp (hsub hσ)).2
    have hpos : 0 < abstractSuffixOutDeg ℓ δ m hp S σ := by
      have h1pow : 1 ≤ 2 ^ s := Nat.one_le_two_pow
      omega
    rcases Finset.card_pos.mp hpos with ⟨v, hv⟩
    rw [Finset.mem_filter] at hv
    exact ⟨v, Finset.mem_filter.mpr ⟨hv.1, hv.2.1⟩⟩
  · by_cases hℓ : 1 ≤ ℓ
    · have hmem : u ∈ peelStep ℓ δ m s (liftSuffixSet ℓ δ m hp S) := by
        rw [peelStep_liftSuffixSet ℓ δ m s hℓ hp S]
        rw [liftSuffixSet, Finset.mem_filter] at hu ⊢
        exact ⟨hu.1, hsub hu.2⟩
      exact ((mem_peelStep ℓ δ m s _ u).mp hmem).2
    · have hℓ0 : ℓ = 0 := by omega
      subst hℓ0
      rw [liftSuffixSet, Finset.mem_filter] at hu
      have hdeg := (Finset.mem_filter.mp (hsub hu.2)).2
      have hcard_eq :
          ((liftSuffixSet 0 δ m hp S).filter fun v ↦
            (Coding.concatLocallyBalancedDigraph 0 δ m).Adj u v).card =
          abstractSuffixOutDeg 0 δ m hp S (suffixWord 0 m hp u) := by
        dsimp only [abstractSuffixOutDeg]
        congr 1
        ext v
        simp only [liftSuffixSet, Finset.mem_filter, Coding.concatLocallyBalancedDigraph_adj,
          Coding.mem_locallyBalancedWords]
        have hall1 : Coding.IsLocallyBalanced 0 δ (Fin.append u v) := fun _ _ ↦ by
          simp [hammingNorm]
        have hall2 : Coding.IsLocallyBalanced 0 δ v := fun _ _ ↦ by
          simp [hammingNorm]
        have hall3 : Coding.IsLocallyBalanced 0 δ
            (Fin.append (suffixWord 0 m hp u) (prefixWord 0 m hp v)) := fun _ _ ↦ by
          simp [hammingNorm]
        simp [hall1, hall2, hall3]
      rwa [hcard_eq]

/-- Little-endian binary encoding of a word `u : Fin p → ZMod 2` into a natural number `< 2 ^ p`. -/
def bitsToNat : ∀ {p : ℕ}, (Fin p → ZMod 2) → ℕ
  | 0, _ => 0
  | p + 1, u => bitsToNat (fun i : Fin p ↦ u i.castSucc) + (u (Fin.last p)).val * 2 ^ p

/-- Little-endian binary decoding of a natural number into `Fin p → ZMod 2`. -/
def natToBits (p n : ℕ) : Fin p → ZMod 2 :=
  fun i ↦ (((n / 2 ^ i.1) % 2 : ℕ) : ZMod 2)

/-- Coordinate evaluation of `natToBits`. -/
@[simp]
lemma natToBits_apply (p n : ℕ) (i : Fin p) :
    natToBits p n i = (((n / 2 ^ i.1) % 2 : ℕ) : ZMod 2) := by
  rfl

/-- `bitsToNat u` lies strictly below `2 ^ p`. -/
lemma bitsToNat_lt : ∀ {p : ℕ} (u : Fin p → ZMod 2), bitsToNat u < 2 ^ p
  | 0, _ => by simp [bitsToNat]
  | p + 1, u => by
      have ih := bitsToNat_lt (fun i : Fin p ↦ u i.castSucc)
      have hlast : (u (Fin.last p)).val ≤ 1 := Coding.zmod_two_val_le_one _
      rw [bitsToNat, Nat.pow_succ']
      nlinarith

/-- `natToBits p` is a left inverse to `bitsToNat`. -/
lemma natToBits_bitsToNat :
    ∀ {p : ℕ} (u : Fin p → ZMod 2), natToBits p (bitsToNat u) = u
  | 0, u => by ext i; exact Fin.elim0 i
  | p + 1, u => by
      ext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [natToBits_apply, bitsToNat, Fin.val_last]
        have hlt : bitsToNat (fun r : Fin p ↦ u r.castSucc) < 2 ^ p := bitsToNat_lt _
        have hpos : 0 < 2 ^ p := by positivity
        rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlt, zero_add]
        have hval : (u (Fin.last p)).val ≤ 1 := Coding.zmod_two_val_le_one _
        rw [Nat.mod_eq_of_lt (by omega)]
        exact ZMod.natCast_zmod_val _
      · have ih := congr_fun (natToBits_bitsToNat (fun r : Fin p ↦ u r.castSucc)) j
        simp only [natToBits_apply, bitsToNat, Fin.val_castSucc] at ih ⊢
        obtain ⟨d, hd⟩ : ∃ d : ℕ, p = j.1 + (d + 1) := ⟨p - j.1 - 1, by omega⟩
        have hpow : 2 ^ p = 2 ^ j.1 * (2 * 2 ^ d) := by
          calc 2 ^ p = 2 ^ (j.1 + (d + 1)) := congr_arg (2 ^ ·) hd
            _ = 2 ^ j.1 * (2 * 2 ^ d) := by rw [pow_add, pow_succ']
        have hpos : 0 < 2 ^ j.1 := by positivity
        have hmul : (u (Fin.last p)).val * 2 ^ p =
            ((u (Fin.last p)).val * (2 * 2 ^ d)) * 2 ^ j.1 := by rw [hpow]; ring
        rw [hmul, Nat.add_mul_div_right _ _ hpos]
        have hmod : (bitsToNat (fun r : Fin p ↦ u r.castSucc) / 2 ^ j.1 +
            (u (Fin.last p)).val * (2 * 2 ^ d)) % 2 =
            (bitsToNat (fun r : Fin p ↦ u r.castSucc) / 2 ^ j.1) % 2 := by
          have h2 : (u (Fin.last p)).val * (2 * 2 ^ d) =
              2 * ((u (Fin.last p)).val * 2 ^ d) := by ring
          rw [h2]; omega
        rwa [hmod]

/-- `bitsToNat` is a left inverse to `natToBits p` on `0 ..< 2 ^ p`. -/
lemma bitsToNat_natToBits :
    ∀ (p n : ℕ), n < 2 ^ p → bitsToNat (natToBits p n) = n
  | 0, n, hn => by simp [bitsToNat]; omega
  | p + 1, n, hn => by
      have hpow_pos : 0 < 2 ^ p := by positivity
      have hsub : (fun i : Fin p ↦ natToBits (p + 1) n i.castSucc) = natToBits p (n % 2 ^ p) := by
        ext i
        simp only [natToBits_apply, Fin.val_castSucc]
        obtain ⟨d, hd⟩ : ∃ d : ℕ, p = i.1 + (d + 1) := ⟨p - i.1 - 1, by omega⟩
        have hpow : 2 ^ p = 2 ^ i.1 * (2 * 2 ^ d) := by
          calc 2 ^ p = 2 ^ (i.1 + (d + 1)) := congr_arg (2 ^ ·) hd
            _ = 2 ^ i.1 * (2 * 2 ^ d) := by rw [pow_add, pow_succ']
        have hi_pos : 0 < 2 ^ i.1 := by positivity
        have hdiv : n = (n % 2 ^ p) + ((n / 2 ^ p) * (2 * 2 ^ d)) * 2 ^ i.1 := by
          calc n = (n % 2 ^ p) + 2 ^ p * (n / 2 ^ p) := (Nat.mod_add_div n (2 ^ p)).symm
            _ = (n % 2 ^ p) + ((n / 2 ^ p) * (2 * 2 ^ d)) * 2 ^ i.1 := by rw [hpow]; ring
        have hdiv_eq : n / 2 ^ i.1 = (n % 2 ^ p) / 2 ^ i.1 + (n / 2 ^ p) * (2 * 2 ^ d) := by
          conv_lhs => rw [hdiv]
          exact Nat.add_mul_div_right _ _ hi_pos
        rw [hdiv_eq]
        have hmod : ((n % 2 ^ p) / 2 ^ i.1 + (n / 2 ^ p) * (2 * 2 ^ d)) % 2 =
            ((n % 2 ^ p) / 2 ^ i.1) % 2 := by
          have h2 : (n / 2 ^ p) * (2 * 2 ^ d) = 2 * ((n / 2 ^ p) * 2 ^ d) := by ring
          rw [h2]; omega
        rw [hmod]
      rw [bitsToNat, hsub, bitsToNat_natToBits p (n % 2 ^ p) (Nat.mod_lt n hpow_pos)]
      simp only [natToBits_apply, Fin.val_last]
      have hdiv2 : n / 2 ^ p < 2 := by
        rw [Nat.pow_succ] at hn
        exact Nat.div_lt_of_lt_mul hn
      rw [Nat.mod_eq_of_lt hdiv2, ZMod.val_natCast, Nat.mod_eq_of_lt hdiv2,
        mul_comm (n / 2 ^ p), Nat.mod_add_div]

/-- Structural `p`-bit population count (Hamming weight of lower `p` bits). -/
@[expose] def popcountBits : ℕ → ℕ → ℕ
  | 0, _ => 0
  | p + 1, x => x % 2 + popcountBits p (x / 2)

/-- Zero-bit `popcountBits` is `0`. -/
@[simp]
lemma popcountBits_zero (x : ℕ) : popcountBits 0 x = 0 := by
  rfl

/-- Successor step of `popcountBits`. -/
@[simp]
lemma popcountBits_succ (p x : ℕ) : popcountBits (p + 1) x = x % 2 + popcountBits p (x / 2) := by
  rfl

private lemma popcountBits_add_mul_two_pow :
    ∀ (p a c : ℕ), a < 2 ^ p → c ≤ 1 →
      popcountBits (p + 1) (a + c * 2 ^ p) = popcountBits p a + c
  | 0, a, c, ha, hc => by
      simp only [pow_zero, mul_one] at ha ⊢
      have ha0 : a = 0 := by omega
      subst ha0
      rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl <;> decide
  | p + 1, a, c, ha, hc => by
      rw [popcountBits]
      have h1 : a + c * 2 ^ (p + 1) = a + (c * 2 ^ p) * 2 := by rw [Nat.pow_succ']; ring
      have hmod : (a + c * 2 ^ (p + 1)) % 2 = a % 2 := by rw [h1, Nat.add_mul_mod_self_right]
      have hdiv : (a + c * 2 ^ (p + 1)) / 2 = a / 2 + c * 2 ^ p := by
        rw [h1, Nat.add_mul_div_right _ _ (by decide)]
      have ha2 : a / 2 < 2 ^ p := by rw [Nat.pow_succ'] at ha; omega
      rw [hmod, hdiv, popcountBits_add_mul_two_pow p (a / 2) c ha2 hc, popcountBits]
      omega

/-- `popcountBits p (bitsToNat u)` equals the Hamming weight `hammingNorm u`. -/
lemma popcountBits_bitsToNat :
    ∀ {p : ℕ} (u : Fin p → ZMod 2), popcountBits p (bitsToNat u) = hammingNorm u
  | 0, u => by simp [popcountBits, hammingNorm]
  | p + 1, u => by
      rw [bitsToNat, popcountBits_add_mul_two_pow p _ _ (bitsToNat_lt _)
        (Coding.zmod_two_val_le_one _), popcountBits_bitsToNat]
      have hwt : (hammingNorm u : ℤ) =
          (hammingNorm (fun i : Fin p ↦ u i.castSucc) : ℤ) +
            ((u (Fin.last p)).val : ℤ) := by
        rw [Coding.hammingNorm_eq_sum_ite, Coding.hammingNorm_eq_sum_ite, Fin.sum_univ_castSucc]
        congr 1
        rcases Coding.zmod_two_eq_zero_or_one (u (Fin.last p)) with hb | hb
        · simp [hb]
        · rw [hb]; decide
      omega

end SuffixClassReduction

end Papers.arxiv_2201_12238
