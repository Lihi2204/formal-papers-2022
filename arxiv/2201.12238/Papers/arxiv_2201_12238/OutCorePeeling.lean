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

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Graph-Search Out-Core Peeling and Walk Coding Scheme

This module formalizes the concatenation-digraph out-core peeling algorithm and variable-length
walk-based block encoder and decoder for $(\ell, \delta)$-locally balanced binary constraints
from
Wang, Lu, Lan, Ge, and Zhang (`arXiv:2201.12238v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2201_12238.stronglyLocallyBalancedWords_subset_locallyBalancedWords_of_even`:
  compatibility of strongly $(4, 1)$-locally balanced codes with $(\ell, 1)$-locally balanced
  constraints for every even $\ell$.
- `Papers.arxiv_2201_12238.peelStep`, `Papers.arxiv_2201_12238.outCore`,
  `Papers.arxiv_2201_12238.peelStep_outCore_eq`,
  `Papers.arxiv_2201_12238.outCore_minOutDegree_ge`,
  `Papers.arxiv_2201_12238.subset_outCore_of_minOutDegree_ge`,
  `Papers.arxiv_2201_12238.outCore_nonempty_iff`,
  `Papers.arxiv_2201_12238.outCore_zero_nonempty`,
  `Papers.arxiv_2201_12238.outCore_nonempty_le`,
  `Papers.arxiv_2201_12238.algorithm1OutDegExp`,
  `Papers.arxiv_2201_12238.algorithm1OutDegExp_isMax`:
  iterative out-degree peeling on `Coding.concatLocallyBalancedDigraph ℓ δ m`, fixed-point
  universality of `outCore ℓ δ m s`, and the maximum feasible out-degree exponent `s(m)`.
- `Papers.arxiv_2201_12238.graphSearchEncode`,
  `Papers.arxiv_2201_12238.graphSearchDecode`,
  `Papers.arxiv_2201_12238.graphSearchDecode_graphSearchEncode`,
  `Papers.arxiv_2201_12238.graphSearchEncode_injective`,
  `Papers.arxiv_2201_12238.graphSearchEncode_mem_locallyBalancedWords`:
  walk-based sequential block encoder and decoder mapping `k * algorithm1OutDegExp ℓ δ m` bits
  injectively into `(ℓ, δ)`-locally balanced words of length `k * m`.

## Source correspondence

Corresponds to Section IV (Algorithm 1 and Construction 3, lines 256–287) of
`Coding-for-locally-balanced-ISIT.tex`.

## Formalization Notes

None in this module (the unbounded search-horizon remark in Construction 3 is formalized in
`GraphSearchRateLimit.lean`).
-/

public section

namespace Papers.arxiv_2201_12238

section OutCorePeeling

/-- Every strongly `(4, 1)`-locally balanced word of length `n` is `(ℓ, 1)`-locally balanced
for every even `ℓ`. -/
theorem stronglyLocallyBalancedWords_subset_locallyBalancedWords_of_even {n ℓ : ℕ}
    (hℓ : Even ℓ) :
    Coding.stronglyLocallyBalancedWords n 4 1 ⊆ Coding.locallyBalancedWords n ℓ 1 := by
  intro x hx
  rw [Coding.mem_locallyBalancedWords]
  by_cases h4 : 4 ≤ ℓ
  · exact (Coding.mem_stronglyLocallyBalancedWords.mp hx) ℓ h4 hℓ
  · rcases hℓ with ⟨k, rfl⟩
    rw [Coding.isLocallyBalanced_iff_two_mul_int]
    intro i hi
    have hle := Coding.hammingNorm_binary_le (Coding.wordSlice x i (k + k) hi)
    omega

/-- One peeling pass removing vertices of `V` whose out-degree inside `V` in
`Coding.concatLocallyBalancedDigraph ℓ δ m` is strictly less than `2 ^ s`. -/
def peelStep (ℓ δ m s : ℕ) (V : Finset (Fin m → ZMod 2)) : Finset (Fin m → ZMod 2) :=
  V.filter fun u ↦
    2 ^ s ≤ (V.filter fun v ↦ (Coding.concatLocallyBalancedDigraph ℓ δ m).Adj u v).card

/-- Definitional unfolding of `peelStep`. -/
lemma peelStep_def (ℓ δ m s : ℕ) (V : Finset (Fin m → ZMod 2)) :
    peelStep ℓ δ m s V =
      V.filter fun u ↦
        2 ^ s ≤ (V.filter fun v ↦ (Coding.concatLocallyBalancedDigraph ℓ δ m).Adj u v).card := by
  rfl

/-- Membership characterization for `peelStep`. -/
@[simp, grind =]
lemma mem_peelStep (ℓ δ m s : ℕ) (V : Finset (Fin m → ZMod 2)) (u : Fin m → ZMod 2) :
    u ∈ peelStep ℓ δ m s V ↔
      u ∈ V ∧
        2 ^ s ≤ (V.filter fun v ↦ (Coding.concatLocallyBalancedDigraph ℓ δ m).Adj u v).card := by
  simp [peelStep]

/-- `peelStep` returns a subset of its input vertex set. -/
theorem peelStep_subset (ℓ δ m s : ℕ) (V : Finset (Fin m → ZMod 2)) :
    peelStep ℓ δ m s V ⊆ V := by
  exact Finset.filter_subset _ V

/-- `peelStep` is monotone with respect to set inclusion. -/
theorem peelStep_mono (ℓ δ m s : ℕ) {S V : Finset (Fin m → ZMod 2)} (hSV : S ⊆ V) :
    peelStep ℓ δ m s S ⊆ peelStep ℓ δ m s V := by
  intro u hu
  rw [mem_peelStep] at hu ⊢
  refine ⟨hSV hu.1, le_trans hu.2 (Finset.card_le_card ?_)⟩
  intro v hv
  rw [Finset.mem_filter] at hv ⊢
  exact ⟨hSV hv.1, hv.2⟩

/-- Maximal induced subgraph `outCore ℓ δ m s` of `Coding.concatLocallyBalancedDigraph ℓ δ m`
with minimum out-degree at least `2 ^ s`, obtained by `2 ^ m` peeling passes from `Finset.univ`. -/
def outCore (ℓ δ m s : ℕ) : Finset (Fin m → ZMod 2) :=
  (peelStep ℓ δ m s)^[2 ^ m] Finset.univ

/-- Definitional unfolding of `outCore`. -/
lemma outCore_def (ℓ δ m s : ℕ) :
    outCore ℓ δ m s = (peelStep ℓ δ m s)^[2 ^ m] Finset.univ := by
  rfl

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

/-- `outCore ℓ δ m s` is a fixed point of `peelStep ℓ δ m s`. -/
theorem peelStep_outCore_eq (ℓ δ m s : ℕ) :
    peelStep ℓ δ m s (outCore ℓ δ m s) = outCore ℓ δ m s := by
  have hstab := iterate_succ_eq_of_subset (peelStep ℓ δ m s) (peelStep_subset ℓ δ m s)
    (Finset.univ : Finset (Fin m → ZMod 2)) (2 ^ m)
  have hcard : (Finset.univ : Finset (Fin m → ZMod 2)).card = 2 ^ m := by simp
  rcases hstab with heq | hle
  · rw [Function.iterate_succ_apply'] at heq
    exact heq
  · omega

/-- Every vertex in `outCore ℓ δ m s` has at least `2 ^ s` out-neighbors in `outCore ℓ δ m s`. -/
theorem outCore_minOutDegree_ge (ℓ δ m s : ℕ) :
    ∀ u ∈ outCore ℓ δ m s,
      2 ^ s ≤
        ((outCore ℓ δ m s).filter fun v ↦
          (Coding.concatLocallyBalancedDigraph ℓ δ m).Adj u v).card := by
  intro u hu
  rw [← peelStep_outCore_eq, mem_peelStep] at hu
  exact hu.2

/-- Any vertex subset `S` whose induced subgraph has minimum out-degree at least `2 ^ s` is
contained in `outCore ℓ δ m s`. -/
theorem subset_outCore_of_minOutDegree_ge (ℓ δ m s : ℕ) (S : Finset (Fin m → ZMod 2))
    (hS : ∀ u ∈ S,
      2 ^ s ≤ (S.filter fun v ↦ (Coding.concatLocallyBalancedDigraph ℓ δ m).Adj u v).card) :
    S ⊆ outCore ℓ δ m s := by
  have hfix : S ⊆ peelStep ℓ δ m s S := fun u hu ↦ (mem_peelStep ℓ δ m s S u).mpr ⟨hu, hS u hu⟩
  have hiter : ∀ k : ℕ, S ⊆ (peelStep ℓ δ m s)^[k] Finset.univ := by
    intro k
    induction k with
    | zero => exact Finset.subset_univ S
    | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact Finset.Subset.trans hfix (peelStep_mono ℓ δ m s ih)
  exact hiter (2 ^ m)

/-- `outCore ℓ δ m s` is nonempty if and only if there exists a nonempty vertex subset of minimum
out-degree at least `2 ^ s`. -/
theorem outCore_nonempty_iff (ℓ δ m s : ℕ) :
    (outCore ℓ δ m s).Nonempty ↔
      ∃ S : Finset (Fin m → ZMod 2), S.Nonempty ∧
        ∀ u ∈ S,
          2 ^ s ≤ (S.filter fun v ↦ (Coding.concatLocallyBalancedDigraph ℓ δ m).Adj u v).card := by
  constructor
  · intro hne
    exact ⟨outCore ℓ δ m s, hne, outCore_minOutDegree_ge ℓ δ m s⟩
  · rintro ⟨S, hSne, hSdeg⟩
    exact hSne.mono (subset_outCore_of_minOutDegree_ge ℓ δ m s S hSdeg)

/-- For `Even ℓ` and `0 < δ`, `outCore ℓ δ m 0` is nonempty, witnessed by the self-loop on
`Coding.alternatingWord m`. -/
theorem outCore_zero_nonempty {ℓ δ : ℕ} (hℓ : Even ℓ) (hδ : 0 < δ) (m : ℕ) :
    (outCore ℓ δ m 0).Nonempty := by
  rw [outCore_nonempty_iff]
  refine ⟨{Coding.alternatingWord m}, Finset.singleton_nonempty _, fun u hu ↦ ?_⟩
  rw [Finset.mem_singleton] at hu
  subst hu
  have hadj := Coding.alternatingWord_adj_concatLocallyBalancedDigraph hℓ hδ m
  have hmem : Coding.alternatingWord m ∈
      ({Coding.alternatingWord m} : Finset (Fin m → ZMod 2)).filter
        fun v ↦ (Coding.concatLocallyBalancedDigraph ℓ δ m).Adj (Coding.alternatingWord m) v :=
    Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hadj⟩
  simpa using Finset.card_pos.mpr ⟨Coding.alternatingWord m, hmem⟩

/-- If `outCore ℓ δ m s` is nonempty, then `s ≤ m`. -/
theorem outCore_nonempty_le {ℓ δ m s : ℕ} (hne : (outCore ℓ δ m s).Nonempty) : s ≤ m := by
  rcases hne with ⟨u, hu⟩
  have hdeg := outCore_minOutDegree_ge ℓ δ m s u hu
  have hle : 2 ^ s ≤ 2 ^ m := by
    calc 2 ^ s
        ≤ ((outCore ℓ δ m s).filter fun v ↦
            (Coding.concatLocallyBalancedDigraph ℓ δ m).Adj u v).card := hdeg
      _ ≤ (Finset.univ : Finset (Fin m → ZMod 2)).card := Finset.card_le_univ _
      _ = 2 ^ m := by simp
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle

/-- Largest integer `s ∈ [0, m]` such that `outCore ℓ δ m s` is nonempty. -/
def algorithm1OutDegExp (ℓ δ m : ℕ) : ℕ :=
  (Finset.Icc 0 m).sup fun s ↦ if (outCore ℓ δ m s).Nonempty then s else 0

/-- Definitional unfolding of `algorithm1OutDegExp`. -/
lemma algorithm1OutDegExp_def (ℓ δ m : ℕ) :
    algorithm1OutDegExp ℓ δ m =
      (Finset.Icc 0 m).sup fun s ↦ if (outCore ℓ δ m s).Nonempty then s else 0 := by
  rfl

/-- For `Even ℓ` and `0 < δ`, `outCore ℓ δ m (algorithm1OutDegExp ℓ δ m)` is nonempty. -/
theorem outCore_algorithm1OutDegExp_nonempty {ℓ δ : ℕ} (hℓ : Even ℓ) (hδ : 0 < δ) (m : ℕ) :
    (outCore ℓ δ m (algorithm1OutDegExp ℓ δ m)).Nonempty := by
  let S := (Finset.Icc 0 m).filter fun s ↦ (outCore ℓ δ m s).Nonempty
  have h0 : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.left_mem_Icc.mpr (Nat.zero_le m),
    outCore_zero_nonempty hℓ hδ m⟩
  have hSne : S.Nonempty := ⟨0, h0⟩
  have heq : algorithm1OutDegExp ℓ δ m = S.max' hSne := by
    rw [algorithm1OutDegExp_def]
    refine le_antisymm ?_ ?_
    · refine Finset.sup_le fun s hs ↦ ?_
      split_ifs with hne
      · exact Finset.le_max' S s (Finset.mem_filter.mpr ⟨hs, hne⟩)
      · exact Nat.zero_le _
    · have hmax_mem : S.max' hSne ∈ S := Finset.max'_mem S hSne
      rw [Finset.mem_filter] at hmax_mem
      have hle := Finset.le_sup (f := fun s ↦ if (outCore ℓ δ m s).Nonempty then s else 0)
        hmax_mem.1
      simpa [hmax_mem.2] using hle
  rw [heq]
  exact (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2

/-- `algorithm1OutDegExp ℓ δ m` is at most `m`. -/
theorem algorithm1OutDegExp_le (ℓ δ m : ℕ) : algorithm1OutDegExp ℓ δ m ≤ m := by
  rw [algorithm1OutDegExp_def]
  refine Finset.sup_le fun s hs ↦ ?_
  split_ifs
  · exact (Finset.mem_Icc.mp hs).2
  · exact Nat.zero_le m

/-- Optimality of `algorithm1OutDegExp ℓ δ m`: it achieves a nonempty subgraph of minimum
out-degree `≥ 2 ^ s` and dominates every `s` admitting such a nonempty subgraph. -/
theorem algorithm1OutDegExp_isMax {ℓ δ : ℕ} (hℓ : Even ℓ) (hδ : 0 < δ) (m : ℕ) :
    (∃ V : Finset (Fin m → ZMod 2), V.Nonempty ∧
      ∀ u ∈ V,
        2 ^ algorithm1OutDegExp ℓ δ m ≤
          (V.filter fun v ↦ (Coding.concatLocallyBalancedDigraph ℓ δ m).Adj u v).card) ∧
    ∀ s : ℕ,
      (∃ V : Finset (Fin m → ZMod 2), V.Nonempty ∧
        ∀ u ∈ V,
          2 ^ s ≤ (V.filter fun v ↦ (Coding.concatLocallyBalancedDigraph ℓ δ m).Adj u v).card) →
      s ≤ algorithm1OutDegExp ℓ δ m := by
  refine ⟨⟨outCore ℓ δ m (algorithm1OutDegExp ℓ δ m),
    outCore_algorithm1OutDegExp_nonempty hℓ hδ m,
    outCore_minOutDegree_ge ℓ δ m (algorithm1OutDegExp ℓ δ m)⟩, ?_⟩
  intro s hs
  have hne : (outCore ℓ δ m s).Nonempty := (outCore_nonempty_iff ℓ δ m s).mpr hs
  have hsm : s ≤ m := outCore_nonempty_le hne
  have hle := Finset.le_sup (f := fun t ↦ if (outCore ℓ δ m t).Nonempty then t else 0)
    (Finset.mem_Icc.mpr ⟨Nat.zero_le s, hsm⟩)
  simpa [algorithm1OutDegExp_def, hne] using hle

end OutCorePeeling

section WalkEncoderDecoder

/-- Canonical injective encoding of `Fin s → ZMod 2` into a finset `S` of cardinality `≥ 2 ^ s`. -/
noncomputable def tableOfCardLe {s m : ℕ} (S : Finset (Fin m → ZMod 2))
    (hle : 2 ^ s ≤ S.card) (b : Fin s → ZMod 2) : Fin m → ZMod 2 :=
  let e1 : (Fin s → ZMod 2) ≃ Fin (2 ^ s) := Fintype.equivFinOfCardEq (by simp)
  let e2 : { w : Fin m → ZMod 2 // w ∈ S } ≃ Fin S.card :=
    Fintype.equivFinOfCardEq (Fintype.card_coe S)
  (e2.symm (Fin.castLE hle (e1 b))).1

/-- Every image of `tableOfCardLe S hle` belongs to `S`. -/
lemma tableOfCardLe_mem {s m : ℕ} (S : Finset (Fin m → ZMod 2))
    (hle : 2 ^ s ≤ S.card) (b : Fin s → ZMod 2) :
    tableOfCardLe S hle b ∈ S := by
  exact (Fintype.equivFinOfCardEq (Fintype.card_coe S) |>.symm
    (Fin.castLE hle (Fintype.equivFinOfCardEq (by simp) b))).2

/-- Left inverse to `tableOfCardLe S hle`. -/
noncomputable def untableOfCardLe {s m : ℕ} (S : Finset (Fin m → ZMod 2))
    (w : Fin m → ZMod 2) : Fin s → ZMod 2 :=
  let e1 : (Fin s → ZMod 2) ≃ Fin (2 ^ s) := Fintype.equivFinOfCardEq (by simp)
  let e2 : { u : Fin m → ZMod 2 // u ∈ S } ≃ Fin S.card :=
    Fintype.equivFinOfCardEq (Fintype.card_coe S)
  if hw : w ∈ S then
    let idx := e2 ⟨w, hw⟩
    if hlt : idx.1 < 2 ^ s then e1.symm ⟨idx.1, hlt⟩ else 0
  else 0

private lemma untableOfCardLe_tableOfCardLe {s m : ℕ} (S : Finset (Fin m → ZMod 2))
    (hle : 2 ^ s ≤ S.card) (b : Fin s → ZMod 2) :
    untableOfCardLe S (tableOfCardLe S hle b) = b := by
  dsimp only [untableOfCardLe, tableOfCardLe]
  set e1 : (Fin s → ZMod 2) ≃ Fin (2 ^ s) := Fintype.equivFinOfCardEq (by simp)
  set e2 : { u : Fin m → ZMod 2 // u ∈ S } ≃ Fin S.card :=
    Fintype.equivFinOfCardEq (Fintype.card_coe S)
  set u := e2.symm (Fin.castLE hle (e1 b))
  have hu : u.1 ∈ S := u.2
  have he2 : e2 ⟨u.1, hu⟩ = Fin.castLE hle (e1 b) := by
    have hsub : (⟨u.1, hu⟩ : { v : Fin m → ZMod 2 // v ∈ S }) = u := Subtype.ext rfl
    rw [hsub]
    exact e2.apply_symm_apply _
  split_ifs with hlt
  · have hfin : (⟨(e2 ⟨u.1, hu⟩).1, hlt⟩ : Fin (2 ^ s)) = e1 b := by
      ext
      simp [he2]
    rw [hfin]
    exact e1.symm_apply_apply b
  · exact False.elim (hlt (by rw [he2]; exact (e1 b).2))

/-- Split a concatenated binary word of length `k * n` into `k` blocks of length `n`. -/
def splitBlocks (k n : ℕ) (x : Fin (k * n) → ZMod 2) : Fin k → (Fin n → ZMod 2) :=
  fun t ↦
    Coding.wordSlice x (t.1 * n) n
      (by
        calc t.1 * n + n = (t.1 + 1) * n := (Nat.succ_mul t.1 n).symm
          _ ≤ k * n := Nat.mul_le_mul_right n t.2)

private lemma splitBlocks_concatWords (k n : ℕ) (w : Fin k → (Fin n → ZMod 2)) :
    splitBlocks k n (Coding.concatWords k w) = w := by
  ext t j
  exact congr_fun (Coding.wordSlice_concatWords_block w t) j

private lemma concatWords_splitBlocks (k n : ℕ) (x : Fin (k * n) → ZMod 2) :
    Coding.concatWords k (splitBlocks k n x) = x := by
  induction k with
  | zero =>
      ext i
      exact Fin.elim0 (i.cast (Nat.zero_mul n))
  | succ k ih =>
      ext i
      by_cases hi : i.1 < k * n
      · rw [Coding.concatWords_succ_lt _ _ hi]
        have hkm : k * n ≤ (k + 1) * n := Nat.mul_le_mul_right n (Nat.le_succ k)
        have hsub : (fun j : Fin k ↦ splitBlocks (k + 1) n x j.castSucc) =
            splitBlocks k n (fun r : Fin (k * n) ↦ x ⟨r.1, lt_of_lt_of_le r.2 hkm⟩) := by
          ext j r; rfl
        rw [hsub]
        exact congr_fun (ih (fun r : Fin (k * n) ↦ x ⟨r.1, lt_of_lt_of_le r.2 hkm⟩)) ⟨i.1, hi⟩
      · rw [Coding.concatWords_succ_ge _ _ hi]
        dsimp only [splitBlocks, Coding.wordSlice_apply]
        congr 1; ext; simp; omega

/-- Out-neighbors of `u` inside a vertex subset `C` of `Coding.concatLocallyBalancedDigraph`. -/
def outNeighborsIn (ℓ δ m : ℕ) (C : Finset (Fin m → ZMod 2))
    (u : Fin m → ZMod 2) : Finset (Fin m → ZMod 2) :=
  C.filter fun v ↦ (Coding.concatLocallyBalancedDigraph ℓ δ m).Adj u v

/-- Cardinality of `outCore ℓ δ m (algorithm1OutDegExp ℓ δ m)` is at least
`2 ^ algorithm1OutDegExp ℓ δ m`. -/
lemma two_pow_algorithm1OutDegExp_le_card_outCore {ℓ δ : ℕ} (hℓ : Even ℓ) (hδ : 0 < δ)
    (m : ℕ) :
    2 ^ algorithm1OutDegExp ℓ δ m ≤
      (outCore ℓ δ m (algorithm1OutDegExp ℓ δ m)).card := by
  have hne := outCore_algorithm1OutDegExp_nonempty hℓ hδ m
  rcases hne with ⟨u₀, hu₀⟩
  have hdeg := outCore_minOutDegree_ge ℓ δ m (algorithm1OutDegExp ℓ δ m) u₀ hu₀
  exact le_trans hdeg (Finset.card_le_card (Finset.filter_subset _ _))

/-- Initial vertex map from `s`-bit blocks into `outCore ℓ δ m (algorithm1OutDegExp ℓ δ m)`. -/
noncomputable def initVertex (ℓ δ m : ℕ) (hℓ : Even ℓ) (hδ : 0 < δ)
    (b : Fin (algorithm1OutDegExp ℓ δ m) → ZMod 2) :
    { u : Fin m → ZMod 2 // u ∈ outCore ℓ δ m (algorithm1OutDegExp ℓ δ m) } :=
  let s := algorithm1OutDegExp ℓ δ m
  let C := outCore ℓ δ m s
  let hle := two_pow_algorithm1OutDegExp_le_card_outCore hℓ hδ m
  ⟨tableOfCardLe C hle b, tableOfCardLe_mem C hle b⟩

/-- Transition step map from `s`-bit blocks into out-neighbors of `u` inside `outCore`. -/
noncomputable def stepVertex (ℓ δ m : ℕ)
    (u : { u : Fin m → ZMod 2 // u ∈ outCore ℓ δ m (algorithm1OutDegExp ℓ δ m) })
    (b : Fin (algorithm1OutDegExp ℓ δ m) → ZMod 2) :
    { v : Fin m → ZMod 2 // v ∈ outCore ℓ δ m (algorithm1OutDegExp ℓ δ m) } :=
  let s := algorithm1OutDegExp ℓ δ m
  let C := outCore ℓ δ m s
  let hdeg := outCore_minOutDegree_ge ℓ δ m s u.1 u.2
  ⟨tableOfCardLe (outNeighborsIn ℓ δ m C u.1) hdeg b,
    (Finset.mem_filter.mp (tableOfCardLe_mem (outNeighborsIn ℓ δ m C u.1) hdeg b)).1⟩

/-- Inductive `k`-vertex walk generator in `outCore ℓ δ m (algorithm1OutDegExp ℓ δ m)`. -/
noncomputable def walkEncodeAux (ℓ δ m : ℕ) (hℓ : Even ℓ) (hδ : 0 < δ) :
    ∀ k : ℕ, (Fin k → (Fin (algorithm1OutDegExp ℓ δ m) → ZMod 2)) →
      Fin k → { u : Fin m → ZMod 2 // u ∈ outCore ℓ δ m (algorithm1OutDegExp ℓ δ m) }
  | 0, _ => fun i ↦ Fin.elim0 i
  | 1, b => fun _ ↦ initVertex ℓ δ m hℓ hδ (b 0)
  | k + 2, b =>
      let prev := walkEncodeAux ℓ δ m hℓ hδ (k + 1) (fun j ↦ b j.castSucc)
      Fin.snoc prev (stepVertex ℓ δ m (prev (Fin.last k)) (b (Fin.last (k + 1))))

private lemma walkEncodeAux_zero (ℓ δ m : ℕ) (hℓ : Even ℓ) (hδ : 0 < δ)
    (k : ℕ) (hk : 0 < k) (b : Fin k → (Fin (algorithm1OutDegExp ℓ δ m) → ZMod 2)) :
    walkEncodeAux ℓ δ m hℓ hδ k b ⟨0, hk⟩ = initVertex ℓ δ m hℓ hδ (b ⟨0, hk⟩) := by
  induction k with
  | zero => omega
  | succ k ih =>
      cases k with
      | zero => rfl
      | succ k' =>
          have hcast : (⟨0, hk⟩ : Fin (k' + 2)) = (⟨0, by omega⟩ : Fin (k' + 1)).castSucc := rfl
          rw [hcast, walkEncodeAux, Fin.snoc_castSucc]
          exact ih (by omega) (fun j ↦ b j.castSucc)

private lemma walkEncodeAux_succ (ℓ δ m : ℕ) (hℓ : Even ℓ) (hδ : 0 < δ)
    (k r : ℕ) (hr : r + 1 < k) (b : Fin k → (Fin (algorithm1OutDegExp ℓ δ m) → ZMod 2)) :
    walkEncodeAux ℓ δ m hℓ hδ k b ⟨r + 1, hr⟩ =
      stepVertex ℓ δ m (walkEncodeAux ℓ δ m hℓ hδ k b ⟨r, by omega⟩) (b ⟨r + 1, hr⟩) := by
  induction k with
  | zero => omega
  | succ k ih =>
      cases k with
      | zero => omega
      | succ k' =>
          by_cases hlt : r + 1 < k' + 1
          · have h1 : (⟨r + 1, hr⟩ : Fin (k' + 2)) =
                (⟨r + 1, hlt⟩ : Fin (k' + 1)).castSucc := rfl
            have h0 : (⟨r, by omega⟩ : Fin (k' + 2)) =
                (⟨r, by omega⟩ : Fin (k' + 1)).castSucc := rfl
            rw [h1, h0]
            change walkEncodeAux ℓ δ m hℓ hδ (k' + 2) b _ = _
            rw [walkEncodeAux, Fin.snoc_castSucc, Fin.snoc_castSucc]
            exact ih hlt (fun j ↦ b j.castSucc)
          · have hrk : r = k' := by omega
            subst hrk
            have h1 : (⟨r + 1, hr⟩ : Fin (r + 2)) = Fin.last (r + 1) := rfl
            have h0 : (⟨r, by omega⟩ : Fin (r + 2)) = (Fin.last r).castSucc := rfl
            rw [h1, h0]
            change walkEncodeAux ℓ δ m hℓ hδ (r + 2) b _ = _
            rw [walkEncodeAux, Fin.snoc_last, Fin.snoc_castSucc]

/-- Block-level decoder inverting `walkEncodeAux` on `k` blocks of length `m`. -/
noncomputable def walkDecodeBlocks (ℓ δ m k : ℕ) (w : Fin k → (Fin m → ZMod 2)) :
    Fin k → (Fin (algorithm1OutDegExp ℓ δ m) → ZMod 2) :=
  let s := algorithm1OutDegExp ℓ δ m
  let C := outCore ℓ δ m s
  fun t ↦
    match t with
    | ⟨0, ht⟩ => untableOfCardLe C (w ⟨0, ht⟩)
    | ⟨r + 1, hr⟩ => untableOfCardLe (outNeighborsIn ℓ δ m C (w ⟨r, by omega⟩)) (w ⟨r + 1, hr⟩)

/-- Graph-search walk-based variable-length encoder mapping `k * algorithm1OutDegExp ℓ δ m`
information bits to a `(k * m)`-bit codeword formed by concatenating a `k`-vertex walk in
`outCore ℓ δ m (algorithm1OutDegExp ℓ δ m)`. -/
noncomputable def graphSearchEncode (ℓ δ m : ℕ) (hℓ : Even ℓ) (hδ : 0 < δ) (k : ℕ)
    (x : Fin (k * algorithm1OutDegExp ℓ δ m) → ZMod 2) : Fin (k * m) → ZMod 2 :=
  Coding.concatWords k
    (fun t ↦
      (walkEncodeAux ℓ δ m hℓ hδ k (splitBlocks k (algorithm1OutDegExp ℓ δ m) x) t).1)

/-- Graph-search block-walk decoder recovering the `k * algorithm1OutDegExp ℓ δ m` information
bits from the `(k * m)`-bit codeword produced by `graphSearchEncode`. -/
noncomputable def graphSearchDecode (ℓ δ m : ℕ) (_hℓ : Even ℓ) (_hδ : 0 < δ) (k : ℕ)
    (y : Fin (k * m) → ZMod 2) : Fin (k * algorithm1OutDegExp ℓ δ m) → ZMod 2 :=
  Coding.concatWords k (walkDecodeBlocks ℓ δ m k (splitBlocks k m y))

/-- `graphSearchDecode` is a left inverse to `graphSearchEncode` for every block count `k`. -/
theorem graphSearchDecode_graphSearchEncode (ℓ δ m : ℕ) (hℓ : Even ℓ) (hδ : 0 < δ) (k : ℕ)
    (x : Fin (k * algorithm1OutDegExp ℓ δ m) → ZMod 2) :
    graphSearchDecode ℓ δ m hℓ hδ k (graphSearchEncode ℓ δ m hℓ hδ k x) = x := by
  dsimp only [graphSearchDecode, graphSearchEncode]
  rw [splitBlocks_concatWords]
  set b := splitBlocks k (algorithm1OutDegExp ℓ δ m) x
  have hwalk :
      walkDecodeBlocks ℓ δ m k (fun t ↦ (walkEncodeAux ℓ δ m hℓ hδ k b t).1) = b := by
    ext t j
    rcases t with ⟨_ | r, ht⟩
    · dsimp only [walkDecodeBlocks]
      rw [walkEncodeAux_zero ℓ δ m hℓ hδ k ht b]
      exact congr_fun
        (untableOfCardLe_tableOfCardLe (outCore ℓ δ m (algorithm1OutDegExp ℓ δ m))
          (two_pow_algorithm1OutDegExp_le_card_outCore hℓ hδ m) (b ⟨0, ht⟩)) j
    · dsimp only [walkDecodeBlocks]
      rw [walkEncodeAux_succ ℓ δ m hℓ hδ k r ht b]
      dsimp only [stepVertex]
      exact congr_fun
        (untableOfCardLe_tableOfCardLe
          (outNeighborsIn ℓ δ m (outCore ℓ δ m (algorithm1OutDegExp ℓ δ m))
            (walkEncodeAux ℓ δ m hℓ hδ k b ⟨r, by omega⟩).1)
          (outCore_minOutDegree_ge ℓ δ m (algorithm1OutDegExp ℓ δ m)
            (walkEncodeAux ℓ δ m hℓ hδ k b ⟨r, by omega⟩).1
            (walkEncodeAux ℓ δ m hℓ hδ k b ⟨r, by omega⟩).2)
          (b ⟨r + 1, ht⟩)) j
  rw [hwalk]
  exact concatWords_splitBlocks k (algorithm1OutDegExp ℓ δ m) x

/-- `graphSearchEncode` is injective for every block count `k`. -/
theorem graphSearchEncode_injective (ℓ δ m : ℕ) (hℓ : Even ℓ) (hδ : 0 < δ) (k : ℕ) :
    Function.Injective (graphSearchEncode ℓ δ m hℓ hδ k) :=
  Function.LeftInverse.injective (graphSearchDecode_graphSearchEncode ℓ δ m hℓ hδ k)

/-- Every codeword produced by `graphSearchEncode` for `ℓ ≤ m + 1` and arbitrary `k` belongs to
`Coding.locallyBalancedWords (k * m) ℓ δ`. -/
theorem graphSearchEncode_mem_locallyBalancedWords (ℓ δ m : ℕ) (hℓ : Even ℓ) (hδ : 0 < δ)
    (hm : ℓ ≤ m + 1) (k : ℕ)
    (x : Fin (k * algorithm1OutDegExp ℓ δ m) → ZMod 2) :
    graphSearchEncode ℓ δ m hℓ hδ k x ∈ Coding.locallyBalancedWords (k * m) ℓ δ := by
  rw [Coding.mem_locallyBalancedWords]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · by_cases hℓ_pos : 0 < ℓ
    · exact Coding.isLocallyBalanced_of_lt (by simpa using hℓ_pos) _
    · have hℓ0 : ℓ = 0 := by omega
      subst hℓ0
      rw [Coding.isLocallyBalanced_iff_two_mul_int]
      intro i hi
      have hwt :
          hammingNorm (Coding.wordSlice (graphSearchEncode 0 δ m hℓ hδ 0 x) i 0 hi) = 0 := by
        simp [hammingNorm]
      omega
  · dsimp only [graphSearchEncode]
    set b := splitBlocks k (algorithm1OutDegExp ℓ δ m) x
    set w : Fin k → (Fin m → ZMod 2) := fun t ↦ (walkEncodeAux ℓ δ m hℓ hδ k b t).1
    refine Coding.isLocallyBalanced_concatWords_of_adj hm hk w ?_ ?_
    · intro t ht
      have hsucc := walkEncodeAux_succ ℓ δ m hℓ hδ k t ht b
      have hw : w ⟨t + 1, ht⟩ =
          (stepVertex ℓ δ m (walkEncodeAux ℓ δ m hℓ hδ k b ⟨t, by omega⟩) (b ⟨t + 1, ht⟩)).1 :=
        congr_arg Subtype.val hsucc
      rw [hw]
      dsimp only [stepVertex]
      have hmem := tableOfCardLe_mem
        (outNeighborsIn ℓ δ m (outCore ℓ δ m (algorithm1OutDegExp ℓ δ m))
          (walkEncodeAux ℓ δ m hℓ hδ k b ⟨t, by omega⟩).1)
        (outCore_minOutDegree_ge ℓ δ m (algorithm1OutDegExp ℓ δ m)
          (walkEncodeAux ℓ δ m hℓ hδ k b ⟨t, by omega⟩).1
          (walkEncodeAux ℓ δ m hℓ hδ k b ⟨t, by omega⟩).2)
        (b ⟨t + 1, ht⟩)
      exact (Finset.mem_filter.mp hmem).2
    · have hmemC : w ⟨k - 1, by omega⟩ ∈ outCore ℓ δ m (algorithm1OutDegExp ℓ δ m) :=
        (walkEncodeAux ℓ δ m hℓ hδ k b ⟨k - 1, by omega⟩).2
      have hdeg := outCore_minOutDegree_ge ℓ δ m (algorithm1OutDegExp ℓ δ m) _ hmemC
      have hpos : 0 < ((outCore ℓ δ m (algorithm1OutDegExp ℓ δ m)).filter
          fun v ↦ (Coding.concatLocallyBalancedDigraph ℓ δ m).Adj
            (w ⟨k - 1, by omega⟩) v).card := by
        have h1 : 1 ≤ 2 ^ algorithm1OutDegExp ℓ δ m := Nat.one_le_two_pow
        omega
      rcases Finset.card_pos.mp hpos with ⟨v, hv⟩
      exact ⟨v, (Finset.mem_filter.mp hv).2⟩

end WalkEncoderDecoder

end Papers.arxiv_2201_12238
