module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristóf Bérczi, Bence Mátravölgyi, Tamás
   Schwarcz, "Weighted exchange distance of basis pairs", arXiv:2211.12750 (v1),
   https://arxiv.org/abs/2211.12750. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_12750.SplitDetour

import Mathlib.Basic.ENNReal.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.TautoSet

/-!
# Weighted Exchange Bound for Split and Paving Matroids

This module completes the formalization of Section 3.2 of Kristóf Bérczi, Bence Mátravölgyi,
and Tamás Schwarcz, *Weighted exchange distance of basis pairs* (`arXiv:2211.12750v1`), under
standard Lean axioms.

Building on `SplitMatroids` (hyperedge tightness, uniform direct sums, and the stuck-pair
four-hyperedge obstruction) and `SplitDetour` (the alternating detour and common-color cardinality
lower bound), we establish backward propagation of `Obstruction4` along a maximum-length strictly
monotone sequence, prove the simultaneous length, weight, and multiplicity bound for elementary
split matroids, lift it to arbitrary split matroids and finite paving matroids, deduce the weighted
Hamidoune, Hamidoune, White, and Gabow conjectures, and exhibit a concrete stuck rank-3 sharpness
witness on `Fin 6`.

## Main declarations

- `Papers.arxiv_2211_12750.IsElementarySplitMatroid.exists_isExchangeSeq_length_weight_le`:
  weighted exchange bound for elementary split matroids.
- `Papers.arxiv_2211_12750.IsSplitMatroid.exists_isExchangeSeq_length_weight_le`:
  simultaneous length, weight, and multiplicity bound for arbitrary split matroids.
- `Papers.arxiv_2211_12750.IsSplitMatroid.weightedExchangeDist_le`,
  `Papers.arxiv_2211_12750.IsSplitMatroid.exchangeDist_le`,
  `Papers.arxiv_2211_12750.IsSplitMatroid.weightedHamidouneConjecture`,
  `Papers.arxiv_2211_12750.IsSplitMatroid.hamidouneConjecture`,
  `Papers.arxiv_2211_12750.IsSplitMatroid.whiteConjecture`,
  `Papers.arxiv_2211_12750.IsSplitMatroid.gabowConjecture`:
  distance bounds and conjectures for split matroids.
- `Papers.arxiv_2211_12750.Matroid.IsPaving.exists_isExchangeSeq_length_weight_le`,
  `Papers.arxiv_2211_12750.Matroid.IsPaving.weightedHamidouneConjecture`,
  `Papers.arxiv_2211_12750.Matroid.IsPaving.hamidouneConjecture`,
  `Papers.arxiv_2211_12750.Matroid.IsPaving.whiteConjecture`,
  `Papers.arxiv_2211_12750.Matroid.IsPaving.gabowConjecture`:
  weighted exchange bound and conjectures for finite paving matroids.
- `Papers.arxiv_2211_12750.exists_isExchangeSeq_split_fin6_witness`:
  concrete non-vacuity and sharpness witness on a rank-3 elementary split matroid over `Fin 6`
  where no strictly monotone exchange sequence exists and exchange distance attains `3`.

## Source correspondence

In `weighted.tex`:
- Section 3.2 (, lines 251–303):
  `IsElementarySplitMatroid.exists_isExchangeSeq_length_weight_le`,
  `IsSplitMatroid.exists_isExchangeSeq_length_weight_le`,
  `IsSplitMatroid.weightedExchangeDist_le`, `IsSplitMatroid.weightedHamidouneConjecture`,
  `Matroid.IsPaving.exists_isExchangeSeq_length_weight_le`, and conjecture corollaries.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_12750

open Set Matroid
open scoped ENNReal

/-! ### 1. Hyperedge deduplication and backward propagation of `Obstruction4` -/

section BackwardPropagation

variable {α : Type*}

private lemma elementarySplit_exists_injective {M : Matroid α}
    (hM : IsElementarySplitMatroid M) :
    ∃ (S : Set α) (hS : S.Finite) (r q : ℕ) (H : Fin q → Set α) (rkBound : Fin q → ℕ)
      (hrS : r ≤ S.ncard) (hHS : ∀ i, H i ⊆ S)
      (hinter : ∀ i j, i ≠ j → (H i ∩ H j).ncard + r ≤ rkBound i + rkBound j)
      (hcompl : ∀ i, r ≤ (S \ H i).ncard + rkBound i),
      Function.Injective H ∧ M = elementarySplitMatroid S hS r H rkBound hrS hHS hinter hcompl := by
  obtain ⟨S, hS, r, q₀, H₀, rkb₀, hrS, hHS₀, hinter₀, hcompl₀, rfl⟩ := hM
  suffices ∀ (q : ℕ) (H : Fin q → Set α) (rkb : Fin q → ℕ) (hHS : ∀ i, H i ⊆ S)
      (hinter : ∀ i j, i ≠ j → (H i ∩ H j).ncard + r ≤ rkb i + rkb j)
      (hcompl : ∀ i, r ≤ (S \ H i).ncard + rkb i),
      ∃ (q' : ℕ) (H' : Fin q' → Set α) (rkb' : Fin q' → ℕ) (hHS' : ∀ i, H' i ⊆ S)
        (hinter' : ∀ i j, i ≠ j → (H' i ∩ H' j).ncard + r ≤ rkb' i + rkb' j)
        (hcompl' : ∀ i, r ≤ (S \ H' i).ncard + rkb' i),
        Function.Injective H' ∧
          elementarySplitMatroid S hS r H rkb hrS hHS hinter hcompl =
            elementarySplitMatroid S hS r H' rkb' hrS hHS' hinter' hcompl' by
    obtain ⟨q', H', rkb', hHS', hinter', hcompl', hinj, hEq⟩ :=
      this q₀ H₀ rkb₀ hHS₀ hinter₀ hcompl₀
    exact ⟨S, hS, r, q', H', rkb', hrS, hHS', hinter', hcompl', hinj, hEq⟩
  intro q
  induction q with
  | zero =>
    intro H rkb hHS hinter hcompl
    exact ⟨0, H, rkb, hHS, hinter, hcompl, fun i ↦ i.elim0, rfl⟩
  | succ q ih =>
    intro H rkb hHS hinter hcompl
    by_cases hinj : Function.Injective H
    · exact ⟨q + 1, H, rkb, hHS, hinter, hcompl, hinj, rfl⟩
    · simp only [Function.Injective, not_forall, exists_prop] at hinj
      obtain ⟨a, b, hHab, hab⟩ := hinj
      have hex : ∃ i₀ j₀ : Fin (q + 1), i₀ ≠ j₀ ∧ H i₀ = H j₀ ∧ rkb i₀ ≤ rkb j₀ := by
        rcases le_total (rkb a) (rkb b) with hle | hle
        · exact ⟨a, b, hab, hHab, hle⟩
        · exact ⟨b, a, Ne.symm hab, hHab.symm, hle⟩
      obtain ⟨i₀, j₀, hij, hEqH, hlerk⟩ := hex
      let f : Fin q → Fin (q + 1) := j₀.succAbove
      have hf_inj : Function.Injective f := Fin.succAbove_right_injective
      obtain ⟨k₀, hk₀⟩ : ∃ k₀, f k₀ = i₀ := Fin.exists_succAbove_eq hij
      have hStep : elementarySplitMatroid S hS r H rkb hrS hHS hinter hcompl =
          elementarySplitMatroid S hS r (H ∘ f) (rkb ∘ f) hrS (fun k ↦ hHS (f k))
            (fun k₁ k₂ hne ↦ hinter (f k₁) (f k₂) (hf_inj.ne hne))
            (fun k ↦ hcompl (f k)) := by
        refine ext_indep rfl fun X _ ↦ ?_
        simp only [elementarySplitMatroid_indep_iff, Function.comp_apply]
        refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun k ↦ h3 (f k)⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, ?_⟩⟩
        intro idx
        rcases eq_or_ne idx j₀ with rfl | hidx
        · rw [← hEqH, ← hk₀]
          exact (h3 k₀).trans (congr_arg rkb hk₀ ▸ hlerk)
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hidx; exact h3 k
      obtain ⟨q', H', rkb', hHS', hinter', hcompl', hinj', hEq'⟩ :=
        ih (H ∘ f) (rkb ∘ f) (fun k ↦ hHS (f k))
          (fun k₁ k₂ hne ↦ hinter (f k₁) (f k₂) (hf_inj.ne hne)) (fun k ↦ hcompl (f k))
      exact ⟨q', H', rkb', hHS', hinter', hcompl', hinj', hStep.trans hEq'⟩

private noncomputable def memInd (H : Set α) (x : α) : ℕ := by
  classical exact if x ∈ H then 1 else 0

private lemma memInd_of_mem {H : Set α} {x : α} (hx : x ∈ H) : memInd H x = 1 := by
  classical simp [memInd, hx]

private lemma memInd_of_notMem {H : Set α} {x : α} (hx : x ∉ H) : memInd H x = 0 := by
  classical simp [memInd, hx]

private lemma ncard_insert_sdiff_inter_add_ind {X H : Set α} (hX : X.Finite) {u v : α}
    (hu : u ∈ X) (hv : v ∉ X) :
    (insert v (X \ {u}) ∩ H).ncard + memInd H u = (X ∩ H).ncard + memInd H v := by
  have hv' : v ∉ X \ {u} := fun h ↦ hv h.1
  by_cases huH : u ∈ H
  · have hs : ((X \ {u}) ∩ H).ncard + 1 = (X ∩ H).ncard := by
      have hEq : (X \ {u}) ∩ H = (X ∩ H) \ {u} := by tauto_set
      rw [hEq]
      exact ncard_sdiff_singleton_add_one ⟨hu, huH⟩ (hX.subset inter_subset_left)
    by_cases hvH : v ∈ H
    · have hEq : insert v (X \ {u}) ∩ H = insert v ((X \ {u}) ∩ H) := by
        ext z; simp only [mem_inter_iff, mem_insert_iff, mem_sdiff, mem_singleton_iff]; grind
      rw [hEq, ncard_insert_of_notMem (fun (h : v ∈ (X \ {u}) ∩ H) ↦ hv' h.1)
        ((hX.subset sdiff_subset).subset inter_subset_left),
        memInd_of_mem huH, memInd_of_mem hvH]
      omega
    · have hEq : insert v (X \ {u}) ∩ H = (X \ {u}) ∩ H := by
        ext z; simp only [mem_inter_iff, mem_insert_iff, mem_sdiff, mem_singleton_iff]; grind
      rw [hEq, memInd_of_mem huH, memInd_of_notMem hvH]
      omega
  · have hEq0 : (X \ {u}) ∩ H = X ∩ H := by
      ext z; simp only [mem_inter_iff, mem_sdiff, mem_singleton_iff]; grind
    by_cases hvH : v ∈ H
    · have hEq : insert v (X \ {u}) ∩ H = insert v (X ∩ H) := by
        rw [← hEq0]
        ext z; simp only [mem_inter_iff, mem_insert_iff, mem_sdiff, mem_singleton_iff]; grind
      have hvnot : v ∉ X ∩ H := fun h ↦ hv h.1
      rw [hEq, ncard_insert_of_notMem hvnot (hX.subset inter_subset_left),
        memInd_of_notMem huH, memInd_of_mem hvH]
    · have hEq : insert v (X \ {u}) ∩ H = X ∩ H := by
        rw [← hEq0]
        ext z; simp only [mem_inter_iff, mem_insert_iff, mem_sdiff, mem_singleton_iff]; grind
      rw [hEq, memInd_of_notMem huH, memInd_of_notMem hvH]

private lemma ncard_insert_sdiff_inter_eq_of_iff {X H : Set α} (hX : X.Finite) {u v : α}
    (hu : u ∈ X) (hv : v ∉ X) (hiff : u ∈ H ↔ v ∈ H) :
    (insert v (X \ {u}) ∩ H).ncard = (X ∩ H).ncard := by
  have h := ncard_insert_sdiff_inter_add_ind (H := H) hX hu hv
  by_cases huH : u ∈ H
  · rw [memInd_of_mem huH, memInd_of_mem (hiff.mp huH)] at h; omega
  · rw [memInd_of_notMem huH, memInd_of_notMem (mt hiff.mpr huH)] at h; omega

private lemma mem_iff_of_ncard_insert_sdiff_inter_eq {X H : Set α} (hX : X.Finite) {u v : α}
    (hu : u ∈ X) (hv : v ∉ X) (hEq : (insert v (X \ {u}) ∩ H).ncard = (X ∩ H).ncard) :
    u ∈ H ↔ v ∈ H := by
  have h := ncard_insert_sdiff_inter_add_ind (H := H) hX hu hv
  by_cases huH : u ∈ H <;> by_cases hvH : v ∈ H
  · exact iff_of_true huH hvH
  · rw [memInd_of_mem huH, memInd_of_notMem hvH] at h; omega
  · rw [memInd_of_notMem huH, memInd_of_mem hvH] at h; omega
  · exact iff_of_false huH hvH

private lemma Obstruction4.rot180 {q : ℕ} {H : Fin q → Set α} {rkBound : Fin q → ℕ}
    {P P' P₂ : Set α × Set α} {i₁ i₂ i₃ i₄ : Fin q}
    (obs : Obstruction4 H rkBound P P' P₂ i₁ i₂ i₃ i₄) :
    Obstruction4 H rkBound P P' P₂ i₃ i₄ i₁ i₂ where
  ne12 := obs.ne34
  ne13 := obs.ne13.symm
  ne14 := obs.ne23.symm
  ne23 := obs.ne14.symm
  ne24 := obs.ne24.symm
  ne34 := obs.ne12
  tightP_1 := obs.tightP_3
  tightP_3 := obs.tightP_1
  tightP'_1 := obs.tightP'_3
  tightP'_3 := obs.tightP'_1
  tightP₂_1 := obs.tightP₂_3
  tightP₂_3 := obs.tightP₂_1
  tightP_2 := obs.tightP_4
  tightP_4 := obs.tightP_2
  tightP'_2 := obs.tightP'_4
  tightP'_4 := obs.tightP'_2
  tightP₂_2 := obs.tightP₂_4
  tightP₂_4 := obs.tightP₂_2
  sub_symmDiff := fun _ hx ↦ by
    rw [symmDiff_comm (H i₃) (H i₁), symmDiff_comm (H i₄) (H i₂)]
    exact obs.sub_symmDiff hx
  quad12 := obs.quad34
  quad34 := obs.quad12
  quad14 := by obtain ⟨x, hx⟩ := obs.quad23; exact ⟨x, ⟨⟨hx.1.1, hx.2⟩, hx.1.2⟩⟩
  quad23 := by obtain ⟨x, hx⟩ := obs.quad14; exact ⟨x, ⟨⟨hx.1.1, hx.2⟩, hx.1.2⟩⟩

private lemma symmExchange_comm_disjoint {R : Set α × Set α} (hdj : Disjoint R.1 R.2)
    {u v a b : α} (hu : u ∈ R.1) (hv : v ∈ R.2) (ha : a ∈ R.1) (hb : b ∈ R.2)
    (hbu : b ≠ u) (hav : a ≠ v) :
    symmExchange (symmExchange R u v) a b = symmExchange (symmExchange R a b) u v := by
  have huv : u ≠ v := fun h ↦ hdj.notMem_of_mem_left hu (h ▸ hv)
  have hab : a ≠ b := fun h ↦ hdj.notMem_of_mem_left ha (h ▸ hb)
  ext x <;> simp only [symmExchange_fst, symmExchange_snd, mem_insert_iff, mem_sdiff,
    mem_singleton_iff] <;> grind

/-- Replaying a hyperedge-invariant strictly monotone sequence `rest` after an auxiliary swap
`(u, v)` disjoint from all steps of `rest`. -/
private lemma replay_symmExchange
    {S : Set α} {hS : S.Finite} {r q : ℕ} {H : Fin q → Set α} {rkBound : Fin q → ℕ}
    {hrS : r ≤ S.ncard} {hHS : ∀ i, H i ⊆ S}
    {hinter : ∀ i j, i ≠ j → (H i ∩ H j).ncard + r ≤ rkBound i + rkBound j}
    {hcompl : ∀ i, r ≤ (S \ H i).ncard + rkBound i}
    {P₂ R P' : Set α × Set α} {rest : List (α × α)} {iA iB : Fin q} {u v : α}
    (hrest : IsStrictlyMonotoneSeq
      (elementarySplitMatroid S hS r H rkBound hrS hHS hinter hcompl) P₂ R rest P')
    (hinvA : ∀ p ∈ rest, p.1 ∈ H iA ↔ p.2 ∈ H iA)
    (hinvB : ∀ p ∈ rest, p.1 ∈ H iB ↔ p.2 ∈ H iB)
    (huR : u ∈ R.1) (hvR : v ∈ R.2)
    (hu0 : elemUseCount rest u = 0) (hv0 : elemUseCount rest v = 0)
    (hT : IsBasisPair (elementarySplitMatroid S hS r H rkBound hrS hHS hinter hcompl)
      (symmExchange R u v))
    (htA : IsHyperedgeTight (symmExchange R u v).1 (H iA) (rkBound iA))
    (htB : IsHyperedgeTight (symmExchange R u v).2 (H iB) (rkBound iB)) :
    IsStrictlyMonotoneSeq
      (elementarySplitMatroid S hS r H rkBound hrS hHS hinter hcompl) P₂
      (symmExchange R u v) rest (symmExchange P' u v) ∧ u ∈ P'.1 ∧ v ∈ P'.2 := by
  induction hrest with
  | nil => exact ⟨.nil hT, huR, hvR⟩
  | @cons R Q' a b tail hR hf ha hb htail ih =>
    have hau : a ≠ u := fun h ↦ by
      rw [elemUseCount_cons_of_eq_or_eq (Or.inl h)] at hu0; omega
    have hbu : b ≠ u := fun h ↦ by
      rw [elemUseCount_cons_of_eq_or_eq (Or.inr h)] at hu0; omega
    have hav : a ≠ v := fun h ↦ by
      rw [elemUseCount_cons_of_eq_or_eq (Or.inl h)] at hv0; omega
    have hbv : b ≠ v := fun h ↦ by
      rw [elemUseCount_cons_of_eq_or_eq (Or.inr h)] at hv0; omega
    rw [elemUseCount_cons_of_ne (p := (a, b)) hau hbu] at hu0
    rw [elemUseCount_cons_of_ne (p := (a, b)) hav hbv] at hv0
    have hinvA_ab : a ∈ H iA ↔ b ∈ H iA := hinvA (a, b) List.mem_cons_self
    have hinvB_ab : a ∈ H iB ↔ b ∈ H iB := hinvB (a, b) List.mem_cons_self
    have haT : a ∈ (symmExchange R u v).1 := Or.inr ⟨hf.mem_fst, hau⟩
    have hbT : b ∈ (symmExchange R u v).2 := Or.inr ⟨hf.mem_snd, hbv⟩
    have htA' : IsHyperedgeTight (insert b ((symmExchange R u v).1 \ {a}))
        (H iA) (rkBound iA) := by
      rw [isHyperedgeTight_iff, ncard_insert_sdiff_inter_eq_of_iff hT.finite_fst haT
        (hT.disjoint.notMem_of_mem_right hbT) hinvA_ab]
      exact htA
    have htB' : IsHyperedgeTight (insert a ((symmExchange R u v).2 \ {b}))
        (H iB) (rkBound iB) := by
      rw [isHyperedgeTight_iff, ncard_insert_sdiff_inter_eq_of_iff hT.finite_snd hbT
        (hT.disjoint.notMem_of_mem_left haT) hinvB_ab.symm]
      exact htB
    have hfT : IsFeasibleExchange
        (elementarySplitMatroid S hS r H rkBound hrS hHS hinter hcompl)
        (symmExchange R u v) a b :=
      isFeasibleExchange_elementarySplit_of_tight hT haT hbT ⟨iA, htA'⟩ ⟨iB, htB'⟩
    have hcomm : symmExchange (symmExchange R u v) a b =
        symmExchange (symmExchange R a b) u v :=
      symmExchange_comm_disjoint hR.disjoint huR hvR hf.mem_fst hf.mem_snd hbu hav
    have hT' : IsBasisPair (elementarySplitMatroid S hS r H rkBound hrS hHS hinter hcompl)
        (symmExchange (symmExchange R a b) u v) :=
      hcomm ▸ hfT.isBasisPair_symmExchange hT
    obtain ⟨hseq_tail, huP', hvP'⟩ := ih
      (fun p hp ↦ hinvA p (List.mem_cons_of_mem _ hp))
      (fun p hp ↦ hinvB p (List.mem_cons_of_mem _ hp))
      (Or.inr ⟨huR, hau.symm⟩) (Or.inr ⟨hvR, hbv.symm⟩) hu0 hv0 hT'
      (hcomm ▸ htA') (hcomm ▸ htB')
    exact ⟨.cons hT hfT ⟨haT, ha.2⟩ ⟨hbT, hb.2⟩ (hcomm.symm ▸ hseq_tail), huP', hvP'⟩

/-- Generic contradiction builder for maximality of `(e, f) :: rest` via a modified first step,
replaying `rest`, and appending a final strictly monotone step `(x', y')`. -/
private lemma contradict_max_by_replay
    {S : Set α} {hS : S.Finite} {r q : ℕ} {H : Fin q → Set α} {rkBound : Fin q → ℕ}
    {hrS : r ≤ S.ncard} {hHS : ∀ i, H i ⊆ S}
    {hinter : ∀ i j, i ≠ j → (H i ∩ H j).ncard + r ≤ rkBound i + rkBound j}
    {hcompl : ∀ i, r ≤ (S \ H i).ncard + rkBound i}
    {P₂ Q P' : Set α × Set α} {e f : α} {rest : List (α × α)}
    (hQ : IsBasisPair (elementarySplitMatroid S hS r H rkBound hrS hHS hinter hcompl) Q)
    (hrest : IsStrictlyMonotoneSeq
      (elementarySplitMatroid S hS r H rkBound hrS hHS hinter hcompl) P₂
      (symmExchange Q e f) rest P')
    (hmax : ∀ s R, IsStrictlyMonotoneSeq
      (elementarySplitMatroid S hS r H rkBound hrS hHS hinter hcompl) P₂ Q s R →
      s.length ≤ rest.length + 1)
    {a₁ b₁ u v x' y' : α} {iA iB iC iD : Fin q}
    (hinvA : ∀ p ∈ rest, p.1 ∈ H iA ↔ p.2 ∈ H iA)
    (hinvB : ∀ p ∈ rest, p.1 ∈ H iB ↔ p.2 ∈ H iB)
    (ha₁ : a₁ ∈ Q.1 \ P₂.1) (hb₁ : b₁ ∈ Q.2 ∩ P₂.1)
    (hQ₁eq : symmExchange Q a₁ b₁ = symmExchange (symmExchange Q e f) u v)
    (huQ : u ∈ (symmExchange Q e f).1) (hvQ : v ∈ (symmExchange Q e f).2)
    (hu0 : elemUseCount rest u = 0) (hv0 : elemUseCount rest v = 0)
    (htA : IsHyperedgeTight (symmExchange (symmExchange Q e f) u v).1 (H iA) (rkBound iA))
    (htB : IsHyperedgeTight (symmExchange (symmExchange Q e f) u v).2 (H iB) (rkBound iB))
    (hx' : x' ∈ (symmExchange P' u v).1 \ P₂.1) (hy' : y' ∈ (symmExchange P' u v).2 ∩ P₂.1)
    (htC : IsHyperedgeTight (insert y' ((symmExchange P' u v).1 \ {x'})) (H iC) (rkBound iC))
    (htD : IsHyperedgeTight (insert x' ((symmExchange P' u v).2 \ {y'})) (H iD) (rkBound iD)) :
    False := by
  have hf1 : IsFeasibleExchange
      (elementarySplitMatroid S hS r H rkBound hrS hHS hinter hcompl) Q a₁ b₁ :=
    isFeasibleExchange_elementarySplit_of_tight hQ ha₁.1 hb₁.1
      ⟨iA, by rw [← symmExchange_fst, hQ₁eq]; exact htA⟩
      ⟨iB, by rw [← symmExchange_snd, hQ₁eq]; exact htB⟩
  have hT : IsBasisPair (elementarySplitMatroid S hS r H rkBound hrS hHS hinter hcompl)
      (symmExchange (symmExchange Q e f) u v) :=
    hQ₁eq ▸ hf1.isBasisPair_symmExchange hQ
  obtain ⟨hrep, _, _⟩ := replay_symmExchange hrest hinvA hinvB huQ hvQ hu0 hv0 hT htA htB
  have hP'' : IsBasisPair (elementarySplitMatroid S hS r H rkBound hrS hHS hinter hcompl)
      (symmExchange P' u v) := hrep.isExchangeSeq.isBasisPair_right
  have hf2 : IsFeasibleExchange
      (elementarySplitMatroid S hS r H rkBound hrS hHS hinter hcompl)
      (symmExchange P' u v) x' y' :=
    isFeasibleExchange_elementarySplit_of_tight hP'' hx'.1 hy'.1 ⟨iC, htC⟩ ⟨iD, htD⟩
  have hbig : IsStrictlyMonotoneSeq
      (elementarySplitMatroid S hS r H rkBound hrS hHS hinter hcompl) P₂ Q
      ((a₁, b₁) :: (rest ++ [(x', y')])) (symmExchange (symmExchange P' u v) x' y') :=
    .cons hQ hf1 ha₁ hb₁ (hQ₁eq.symm ▸ (hrep.append (.single hP'' hf2 hx' hy')))
  have hle := hmax _ _ hbig
  simp only [List.length_cons, List.length_append] at hle
  omega

/-- Single-hyperedge backward tightness step: along a maximal strictly monotone sequence
`(e, f) :: rest` from `Q` to `P'`, if `symmExchange Q e f` satisfies `Obstruction4`, then `Q.1`
must already be `H i₁`-tight. -/
private lemma backward_tight_fst_1
    {S : Set α} {hS : S.Finite} {r q : ℕ} {H : Fin q → Set α} {rkBound : Fin q → ℕ}
    {hrS : r ≤ S.ncard} {hHS : ∀ i, H i ⊆ S}
    {hinter : ∀ i j, i ≠ j → (H i ∩ H j).ncard + r ≤ rkBound i + rkBound j}
    {hcompl : ∀ i, r ≤ (S \ H i).ncard + rkBound i}
    {P₂ Q P' : Set α × Set α} {e f : α} {rest : List (α × α)} {i₁ i₂ i₃ i₄ : Fin q}
    (hQ : IsBasisPair (elementarySplitMatroid S hS r H rkBound hrS hHS hinter hcompl) Q)
    (hP₂ : IsBasisPair (elementarySplitMatroid S hS r H rkBound hrS hHS hinter hcompl) P₂)
    (hc : AreCompatible Q P₂)
    (hf : IsFeasibleExchange
      (elementarySplitMatroid S hS r H rkBound hrS hHS hinter hcompl) Q e f)
    (he : e ∈ Q.1 \ P₂.1) (hf_mem : f ∈ Q.2 ∩ P₂.1)
    (hrest : IsStrictlyMonotoneSeq
      (elementarySplitMatroid S hS r H rkBound hrS hHS hinter hcompl) P₂
      (symmExchange Q e f) rest P')
    (hmax : ∀ s R, IsStrictlyMonotoneSeq
      (elementarySplitMatroid S hS r H rkBound hrS hHS hinter hcompl) P₂ Q s R →
      s.length ≤ rest.length + 1)
    (obs : Obstruction4 H rkBound (symmExchange Q e f) P' P₂ i₁ i₂ i₃ i₄)
    (hinv : ∀ p ∈ rest, ∀ k, k = i₁ ∨ k = i₂ ∨ k = i₃ ∨ k = i₄ → (p.1 ∈ H k ↔ p.2 ∈ H k)) :
    IsHyperedgeTight Q.1 (H i₁) (rkBound i₁) := by
  set M := elementarySplitMatroid S hS r H rkBound hrS hHS hinter hcompl
  set Qn := symmExchange Q e f
  have hQn : IsBasisPair M Qn := hf.isBasisPair_symmExchange hQ
  have hP' : IsBasisPair M P' := hrest.isExchangeSeq.isBasisPair_right
  have hcQn : AreCompatible Qn P₂ := hf.areCompatible_symmExchange.symm.trans hc
  have hB1 := elementarySplitMatroid_isBase_iff.mp hQ.isBase_fst
  have hB₂1 := elementarySplitMatroid_isBase_iff.mp hP₂.isBase_fst
  have hB₂2 := elementarySplitMatroid_isBase_iff.mp hP₂.isBase_snd
  have he_int : e ∈ Q.1 ∩ P₂.2 := hc.fst_sdiff_fst hQ hP₂ ▸ he
  have htr := isStrictlyMonotoneSeq_track hP₂ hcQn hrest
  obtain ⟨hsubR, hsubB, _, _, _, _, hcnt0⟩ := htr
  have hQ1_eq : Q.1 = insert e (Qn.1 \ {f}) := congr_arg Prod.fst hf.symmExchange_cancel.symm
  have hfQn1 : f ∈ Qn.1 := mem_insert f _
  have henotQn1 : e ∉ Qn.1 := by simp [Qn, hf.ne]
  have heQn2 : e ∈ Qn.2 := mem_insert e _
  have hfnotQn2 : f ∉ Qn.2 := by simp [Qn, hf.ne.symm]
  have hdP₂2 := isHyperedgeTight_double (hS.subset hB₂2.1)
    ((hS.subset (hHS i₂)).subset inter_subset_left) hB₂2.2.1.le (hinter i₂ i₄ obs.ne24)
    obs.tightP₂_2 obs.tightP₂_4
  by_contra hnt1
  have hcnt1 := ncard_insert_sdiff_inter_add_ind (H := H i₁) hQn.finite_fst hfQn1 henotQn1
  rw [← hQ1_eq, obs.tightP_1] at hcnt1
  have hle1 : (Q.1 ∩ H i₁).ncard ≤ rkBound i₁ := hB1.2.2 i₁
  have hne1 : (Q.1 ∩ H i₁).ncard ≠ rkBound i₁ := hnt1
  have hf1 : f ∈ H i₁ := by
    by_contra hf1; rw [memInd_of_notMem hf1] at hcnt1
    by_cases he1 : e ∈ H i₁
    · rw [memInd_of_mem he1] at hcnt1; omega
    · rw [memInd_of_notMem he1] at hcnt1; omega
  have he1 : e ∉ H i₁ := by
    intro he1; rw [memInd_of_mem hf1, memInd_of_mem he1] at hcnt1; omega
  obtain ⟨x₁₂, hx₁₂⟩ := obs.quad12
  obtain ⟨x₃₄, hx₃₄⟩ := obs.quad34
  obtain ⟨y₁₄, hy₁₄⟩ := obs.quad14
  obtain ⟨y₂₃, hy₂₃⟩ := obs.quad23
  have hx₁₂_sd := obs.sub_symmDiff (Or.inl (hsubR hx₁₂.1.1))
  have hx₃₄_sd := obs.sub_symmDiff (Or.inl (hsubR hx₃₄.1.1))
  have hy₁₄_sd := obs.sub_symmDiff (Or.inr (hsubB hy₁₄.1.1))
  have hy₂₃_sd := obs.sub_symmDiff (Or.inr (hsubB hy₂₃.1.1))
  have hx₁₂_n3 : x₁₂ ∉ H i₃ := (hx₁₂_sd.1.resolve_right fun h ↦ h.2 hx₁₂.1.2).2
  have hx₁₂_n4 : x₁₂ ∉ H i₄ := (hx₁₂_sd.2.resolve_right fun h ↦ h.2 hx₁₂.2).2
  have hx₃₄_n1 : x₃₄ ∉ H i₁ := (hx₃₄_sd.1.resolve_left fun h ↦ h.2 hx₃₄.1.2).2
  have hx₃₄_n2 : x₃₄ ∉ H i₂ := (hx₃₄_sd.2.resolve_left fun h ↦ h.2 hx₃₄.2).2
  have hy₁₄_n3 : y₁₄ ∉ H i₃ := (hy₁₄_sd.1.resolve_right fun h ↦ h.2 hy₁₄.1.2).2
  have hy₁₄_n2 : y₁₄ ∉ H i₂ := (hy₁₄_sd.2.resolve_left fun h ↦ h.2 hy₁₄.2).2
  have hy₂₃_n1 : y₂₃ ∉ H i₁ := (hy₂₃_sd.1.resolve_left fun h ↦ h.2 hy₂₃.2).2
  have hy₂₃_n4 : y₂₃ ∉ H i₄ := (hy₂₃_sd.2.resolve_right fun h ↦ h.2 hy₂₃.1.2).2
  have hinv_k : ∀ k, k = i₁ ∨ k = i₂ ∨ k = i₃ ∨ k = i₄ →
      ∀ p ∈ rest, p.1 ∈ H k ↔ p.2 ∈ H k := fun k hk p hp ↦ hinv p hp k hk
  have hx_use0 : ∀ x ∈ P'.1 ∩ P₂.2, elemUseCount rest x = 0 := fun x hx ↦
    hcnt0 x fun h ↦ h.elim (fun h1 ↦ h1.2 hx)
      (fun h2 ↦ hP₂.disjoint.notMem_of_mem_left h2.1.2 hx.2)
  have hy_use0 : ∀ y ∈ P'.2 ∩ P₂.1, elemUseCount rest y = 0 := fun y hy ↦
    hcnt0 y fun h ↦ h.elim (fun h1 ↦ hP₂.disjoint.notMem_of_mem_left hy.2 h1.1.2)
      (fun h2 ↦ h2.2 hy)
  have he_use0 : elemUseCount rest e = 0 :=
    hcnt0 e fun h ↦ h.elim (fun h1 ↦ henotQn1 h1.1.1)
      (fun h2 ↦ hP₂.disjoint.notMem_of_mem_left h2.1.2 he_int.2)
  have hf_use0 : elemUseCount rest f = 0 :=
    hcnt0 f fun h ↦ h.elim (fun h1 ↦ hP₂.disjoint.notMem_of_mem_left hf_mem.2 h1.1.2)
      (fun h2 ↦ hfnotQn2 h2.1.1)
  have hsymm_A : ∀ x ∈ P'.1 ∩ P₂.2, x ∈ Q.1 \ P₂.1 ∧
      symmExchange Q x f = symmExchange Qn x e := fun x hx ↦ by
    have hxQn : x ∈ Qn.1 := (hsubR hx).1
    have hxf : x ≠ f := fun h ↦ hP₂.disjoint.notMem_of_mem_left hf_mem.2 (h ▸ hx.2)
    have hxe : x ≠ e := fun h ↦ henotQn1 (h ▸ hxQn)
    have hxQ1 : x ∈ Q.1 := by
      rcases hxQn with rfl | ⟨hx1, _⟩
      · exact absurd rfl hxf
      · exact hx1
    refine ⟨⟨hxQ1, hP₂.disjoint.notMem_of_mem_right hx.2⟩, ?_⟩
    ext z <;> simp only [Qn, symmExchange_fst, symmExchange_snd, mem_insert_iff, mem_sdiff,
      mem_singleton_iff] <;> grind [hf.mem_fst, hf.notMem_fst, hf.mem_snd, hf.notMem_snd, hf.ne]
  have hsymm_B : ∀ y ∈ P'.2 ∩ P₂.1, y ∈ Q.2 ∩ P₂.1 ∧
      symmExchange Q e y = symmExchange Qn f y := fun y hy ↦ by
    have hyQn : y ∈ Qn.2 := (hsubB hy).1
    have hye : y ≠ e := fun h ↦ hP₂.disjoint.notMem_of_mem_left hy.2 (h ▸ he_int.2)
    have hyf : y ≠ f := fun h ↦ hfnotQn2 (h ▸ hyQn)
    have hyQ2 : y ∈ Q.2 := by
      rcases hyQn with rfl | ⟨hy2, _⟩
      · exact absurd rfl hye
      · exact hy2
    refine ⟨⟨hyQ2, hy.2⟩, ?_⟩
    ext z <;> simp only [Qn, symmExchange_fst, symmExchange_snd, mem_insert_iff, mem_sdiff,
      mem_singleton_iff] <;> grind [hf.mem_fst, hf.notMem_fst, hf.mem_snd, hf.notMem_snd, hf.ne]
  have hstep_tight_drop : ∀ {X : Set α} (hX : X.Finite) {k : Fin q} {u v a b : α},
      u ∈ X → v ∉ X → a ∈ X → a ≠ u → b ∉ X → b ≠ v →
      IsHyperedgeTight X (H k) (rkBound k) →
      u ∈ H k → v ∉ H k → a ∉ H k → b ∈ H k →
      IsHyperedgeTight (insert b ((insert v (X \ {u})) \ {a})) (H k) (rkBound k) := by
    intro X hX k u v a b hu hv ha hau hb hbv ht huH hvH haH hbH
    have h1 := ncard_insert_sdiff_inter_add_ind (H := H k) hX hu hv
    rw [ht, memInd_of_mem huH, memInd_of_notMem hvH] at h1
    have ha' : a ∈ insert v (X \ {u}) := Or.inr ⟨ha, hau⟩
    have hb' : b ∉ insert v (X \ {u}) := fun h ↦ h.elim hbv fun h' ↦ hb h'.1
    have h2 := ncard_insert_sdiff_inter_add_ind (H := H k)
      ((hX.subset sdiff_subset).insert v) ha' hb'
    rw [memInd_of_notMem haH, memInd_of_mem hbH] at h2
    rw [isHyperedgeTight_iff]; omega
  have hstep_tight_keep : ∀ {X : Set α} (hX : X.Finite) {k : Fin q} {u v a b : α},
      u ∈ X → v ∉ X → a ∈ X → a ≠ u → b ∉ X → b ≠ v →
      IsHyperedgeTight X (H k) (rkBound k) →
      (u ∈ H k ↔ v ∈ H k) → (a ∈ H k ↔ b ∈ H k) →
      IsHyperedgeTight (insert b ((insert v (X \ {u})) \ {a})) (H k) (rkBound k) := by
    intro X hX k u v a b hu hv ha hau hb hbv ht huv hab
    have h1 := ncard_insert_sdiff_inter_eq_of_iff hX hu hv huv
    have ha' : a ∈ insert v (X \ {u}) := Or.inr ⟨ha, hau⟩
    have hb' : b ∉ insert v (X \ {u}) := fun h ↦ h.elim hbv fun h' ↦ hb h'.1
    have h2 := ncard_insert_sdiff_inter_eq_of_iff ((hX.subset sdiff_subset).insert v) ha' hb' hab
    rw [isHyperedgeTight_iff, h2, h1]; exact ht
  have hx12_ne_x34 : x₁₂ ≠ x₃₄ := fun h ↦ hx₃₄_n1 (h ▸ hx₁₂.1.2)
  have hy14_ne_y23 : y₁₄ ≠ y₂₃ := fun h ↦ hy₂₃_n1 (h ▸ hy₁₄.1.2)
  have hx12_ne_f : x₁₂ ≠ f := fun h ↦ hP₂.disjoint.notMem_of_mem_left hf_mem.2 (h ▸ hx₁₂.1.1.2)
  have hx34_ne_f : x₃₄ ≠ f := fun h ↦ hP₂.disjoint.notMem_of_mem_left hf_mem.2 (h ▸ hx₃₄.1.1.2)
  have hy14_ne_e : y₁₄ ≠ e := fun h ↦ hP₂.disjoint.notMem_of_mem_left hy₁₄.1.1.2 (h ▸ he_int.2)
  have hy23_ne_e : y₂₃ ≠ e := fun h ↦ hP₂.disjoint.notMem_of_mem_left hy₂₃.1.1.2 (h ▸ he_int.2)
  have heP'2 : e ∈ P'.2 := by
    have hev := hrest.isExchangeSeq.even_elemUseCount_iff.mp (by rw [he_use0]; exact ⟨0, rfl⟩)
    have hne1 : e ∉ P'.1 := mt hev.mpr henotQn1
    have hmem : e ∈ P'.1 ∪ P'.2 := hrest.isExchangeSeq.areCompatible ▸ Or.inr heQn2
    exact hmem.resolve_left hne1
  have hfP'1 : f ∈ P'.1 :=
    (hrest.isExchangeSeq.even_elemUseCount_iff.mp (by rw [hf_use0]; exact ⟨0, rfl⟩)).mp hfQn1
  by_cases he3 : e ∈ H i₃
  · have hcnt3 := ncard_insert_sdiff_inter_add_ind (H := H i₃) hQn.finite_fst hfQn1 henotQn1
    rw [← hQ1_eq, obs.tightP_3, memInd_of_mem he3] at hcnt3
    have hle3 : (Q.1 ∩ H i₃).ncard ≤ rkBound i₃ := hB1.2.2 i₃
    have hf3 : f ∈ H i₃ := by
      by_contra hf3; rw [memInd_of_notMem hf3] at hcnt3; omega
    have hfnot24 : ¬ (f ∈ H i₂ ∧ f ∈ H i₄) := fun h ↦
      hP₂.disjoint.notMem_of_mem_left hf_mem.2 (hdP₂2.2.1 h)
    by_cases hf2 : f ∈ H i₂
    · have hf4 : f ∉ H i₄ := fun h4 ↦ hfnot24 ⟨hf2, h4⟩
      obtain ⟨hy23_Q, hQ1eq⟩ := hsymm_B y₂₃ hy₂₃.1.1
      exact contradict_max_by_replay hQ hrest hmax
        (hinv_k i₃ (Or.inr (Or.inr (Or.inl rfl)))) (hinv_k i₄ (Or.inr (Or.inr (Or.inr rfl))))
        he hy23_Q hQ1eq hfQn1 (hsubB hy₂₃.1.1).1 hf_use0 (hy_use0 y₂₃ hy₂₃.1.1)
        (by rw [symmExchange_fst, isHyperedgeTight_iff,
              ncard_insert_sdiff_inter_eq_of_iff hQn.finite_fst hfQn1
                (hQn.disjoint.notMem_of_mem_right (hsubB hy₂₃.1.1).1) (iff_of_true hf3 hy₂₃.2)]
            exact obs.tightP_3)
        (by rw [symmExchange_snd, isHyperedgeTight_iff,
              ncard_insert_sdiff_inter_eq_of_iff hQn.finite_snd (hsubB hy₂₃.1.1).1
                hfnotQn2 (iff_of_false hy₂₃_n4 hf4)]
            exact obs.tightP_4)
        ⟨Or.inr ⟨hx₃₄.1.1.1, hx34_ne_f⟩, hP₂.disjoint.notMem_of_mem_right hx₃₄.1.1.2⟩
        ⟨Or.inr ⟨hy₁₄.1.1.1, hy14_ne_y23⟩, hy₁₄.1.1.2⟩
        (hstep_tight_drop hP'.finite_fst hfP'1 (hP'.disjoint.notMem_of_mem_right hy₂₃.1.1.1)
          hx₃₄.1.1.1 hx34_ne_f (hP'.disjoint.notMem_of_mem_right hy₁₄.1.1.1) hy14_ne_y23
          obs.tightP'_1 hf1 hy₂₃_n1 hx₃₄_n1 hy₁₄.1.2)
        (hstep_tight_keep hP'.finite_snd hy₂₃.1.1.1 (hP'.disjoint.notMem_of_mem_left hfP'1)
          hy₁₄.1.1.1 hy14_ne_y23 (hP'.disjoint.notMem_of_mem_left hx₃₄.1.1.1) hx34_ne_f
          obs.tightP'_4 (iff_of_false hy₂₃_n4 hf4) (iff_of_true hy₁₄.2 hx₃₄.2))
    · obtain ⟨hy14_Q, hQ1eq⟩ := hsymm_B y₁₄ hy₁₄.1.1
      exact contradict_max_by_replay hQ hrest hmax
        (hinv_k i₁ (Or.inl rfl)) (hinv_k i₂ (Or.inr (Or.inl rfl)))
        he hy14_Q hQ1eq hfQn1 (hsubB hy₁₄.1.1).1 hf_use0 (hy_use0 y₁₄ hy₁₄.1.1)
        (by rw [symmExchange_fst, isHyperedgeTight_iff,
              ncard_insert_sdiff_inter_eq_of_iff hQn.finite_fst hfQn1
                (hQn.disjoint.notMem_of_mem_right (hsubB hy₁₄.1.1).1) (iff_of_true hf1 hy₁₄.1.2)]
            exact obs.tightP_1)
        (by rw [symmExchange_snd, isHyperedgeTight_iff,
              ncard_insert_sdiff_inter_eq_of_iff hQn.finite_snd (hsubB hy₁₄.1.1).1
                hfnotQn2 (iff_of_false hy₁₄_n2 hf2)]
            exact obs.tightP_2)
        ⟨Or.inr ⟨hx₁₂.1.1.1, hx12_ne_f⟩, hP₂.disjoint.notMem_of_mem_right hx₁₂.1.1.2⟩
        ⟨Or.inr ⟨hy₂₃.1.1.1, hy14_ne_y23.symm⟩, hy₂₃.1.1.2⟩
        (hstep_tight_drop hP'.finite_fst hfP'1 (hP'.disjoint.notMem_of_mem_right hy₁₄.1.1.1)
          hx₁₂.1.1.1 hx12_ne_f (hP'.disjoint.notMem_of_mem_right hy₂₃.1.1.1) hy14_ne_y23.symm
          obs.tightP'_3 hf3 hy₁₄_n3 hx₁₂_n3 hy₂₃.2)
        (hstep_tight_keep hP'.finite_snd hy₁₄.1.1.1 (hP'.disjoint.notMem_of_mem_left hfP'1)
          hy₂₃.1.1.1 hy14_ne_y23.symm (hP'.disjoint.notMem_of_mem_left hx₁₂.1.1.1) hx12_ne_f
          obs.tightP'_2 (iff_of_false hy₁₄_n2 hf2) (iff_of_true hy₂₃.1.2 hx₁₂.2))
  · rcases hdP₂2.2.2 he_int.2 with he2 | he4
    · obtain ⟨hx12_Q, hQ1eq⟩ := hsymm_A x₁₂ hx₁₂.1.1
      exact contradict_max_by_replay hQ hrest hmax
        (hinv_k i₃ (Or.inr (Or.inr (Or.inl rfl)))) (hinv_k i₂ (Or.inr (Or.inl rfl)))
        hx12_Q hf_mem hQ1eq (hsubR hx₁₂.1.1).1 heQn2 (hx_use0 x₁₂ hx₁₂.1.1) he_use0
        (by rw [symmExchange_fst, isHyperedgeTight_iff,
              ncard_insert_sdiff_inter_eq_of_iff hQn.finite_fst (hsubR hx₁₂.1.1).1
                henotQn1 (iff_of_false hx₁₂_n3 he3)]
            exact obs.tightP_3)
        (by rw [symmExchange_snd, isHyperedgeTight_iff,
              ncard_insert_sdiff_inter_eq_of_iff hQn.finite_snd heQn2
                (hQn.disjoint.notMem_of_mem_left (hsubR hx₁₂.1.1).1) (iff_of_true he2 hx₁₂.2)]
            exact obs.tightP_2)
        ⟨Or.inr ⟨hx₃₄.1.1.1, hx12_ne_x34.symm⟩, hP₂.disjoint.notMem_of_mem_right hx₃₄.1.1.2⟩
        ⟨Or.inr ⟨hy₁₄.1.1.1, hy14_ne_e⟩, hy₁₄.1.1.2⟩
        (hstep_tight_drop hP'.finite_fst hx₁₂.1.1.1 (hP'.disjoint.notMem_of_mem_right heP'2)
          hx₃₄.1.1.1 hx12_ne_x34.symm (hP'.disjoint.notMem_of_mem_right hy₁₄.1.1.1) hy14_ne_e
          obs.tightP'_1 hx₁₂.1.2 he1 hx₃₄_n1 hy₁₄.1.2)
        (hstep_tight_keep hP'.finite_snd heP'2 (hP'.disjoint.notMem_of_mem_left hx₁₂.1.1.1)
          hy₁₄.1.1.1 hy14_ne_e (hP'.disjoint.notMem_of_mem_left hx₃₄.1.1.1) hx12_ne_x34.symm
          obs.tightP'_2 (iff_of_true he2 hx₁₂.2) (iff_of_false hy₁₄_n2 hx₃₄_n2))
    · obtain ⟨hx34_Q, hQ1eq⟩ := hsymm_A x₃₄ hx₃₄.1.1
      exact contradict_max_by_replay hQ hrest hmax
        (hinv_k i₁ (Or.inl rfl)) (hinv_k i₄ (Or.inr (Or.inr (Or.inr rfl))))
        hx34_Q hf_mem hQ1eq (hsubR hx₃₄.1.1).1 heQn2 (hx_use0 x₃₄ hx₃₄.1.1) he_use0
        (by rw [symmExchange_fst, isHyperedgeTight_iff,
              ncard_insert_sdiff_inter_eq_of_iff hQn.finite_fst (hsubR hx₃₄.1.1).1
                henotQn1 (iff_of_false hx₃₄_n1 he1)]
            exact obs.tightP_1)
        (by rw [symmExchange_snd, isHyperedgeTight_iff,
              ncard_insert_sdiff_inter_eq_of_iff hQn.finite_snd heQn2
                (hQn.disjoint.notMem_of_mem_left (hsubR hx₃₄.1.1).1) (iff_of_true he4 hx₃₄.2)]
            exact obs.tightP_4)
        ⟨Or.inr ⟨hx₁₂.1.1.1, hx12_ne_x34⟩, hP₂.disjoint.notMem_of_mem_right hx₁₂.1.1.2⟩
        ⟨Or.inr ⟨hy₂₃.1.1.1, hy23_ne_e⟩, hy₂₃.1.1.2⟩
        (hstep_tight_drop hP'.finite_fst hx₃₄.1.1.1 (hP'.disjoint.notMem_of_mem_right heP'2)
          hx₁₂.1.1.1 hx12_ne_x34 (hP'.disjoint.notMem_of_mem_right hy₂₃.1.1.1) hy23_ne_e
          obs.tightP'_3 hx₃₄.1.2 he3 hx₁₂_n3 hy₂₃.2)
        (hstep_tight_keep hP'.finite_snd heP'2 (hP'.disjoint.notMem_of_mem_left hx₃₄.1.1.1)
          hy₂₃.1.1.1 hy23_ne_e (hP'.disjoint.notMem_of_mem_left hx₁₂.1.1.1) hx12_ne_x34
          obs.tightP'_4 (iff_of_true he4 hx₃₄.2) (iff_of_false hy₂₃_n4 hx₁₂_n4))

/-- Backward propagation of `Obstruction4` along a maximum-length strictly monotone sequence
from `Q` to a stuck endpoint `P'`. -/
private lemma obstruction4_backward
    {S : Set α} {hS : S.Finite} {r q : ℕ} {H : Fin q → Set α} {rkBound : Fin q → ℕ}
    {hrS : r ≤ S.ncard} {hHS : ∀ i, H i ⊆ S}
    {hinter : ∀ i j, i ≠ j → (H i ∩ H j).ncard + r ≤ rkBound i + rkBound j}
    {hcompl : ∀ i, r ≤ (S \ H i).ncard + rkBound i}
    {P₂ Q P' : Set α × Set α} {seq : List (α × α)} {i₁ i₂ i₃ i₄ : Fin q}
    (hP₂ : IsBasisPair (elementarySplitMatroid S hS r H rkBound hrS hHS hinter hcompl) P₂)
    (hc : AreCompatible Q P₂)
    (hseq : IsStrictlyMonotoneSeq
      (elementarySplitMatroid S hS r H rkBound hrS hHS hinter hcompl) P₂ Q seq P')
    (hmax : ∀ s R, IsStrictlyMonotoneSeq
      (elementarySplitMatroid S hS r H rkBound hrS hHS hinter hcompl) P₂ Q s R →
      s.length ≤ seq.length)
    (obs' : Obstruction4 H rkBound P' P' P₂ i₁ i₂ i₃ i₄) :
    Obstruction4 H rkBound Q P' P₂ i₁ i₂ i₃ i₄ ∧
      ∀ p ∈ seq, ∀ k, k = i₁ ∨ k = i₂ ∨ k = i₃ ∨ k = i₄ → (p.1 ∈ H k ↔ p.2 ∈ H k) := by
  induction hseq with
  | nil => exact ⟨obs', fun _ hp ↦ absurd hp List.not_mem_nil⟩
  | @cons Q Q' e f rest hQ hf he hf_mem hrest ih =>
    have hcQn : AreCompatible (symmExchange Q e f) P₂ :=
      hf.areCompatible_symmExchange.symm.trans hc
    have hmax_rest : ∀ s R, IsStrictlyMonotoneSeq
        (elementarySplitMatroid S hS r H rkBound hrS hHS hinter hcompl) P₂
        (symmExchange Q e f) s R → s.length ≤ rest.length := fun s R hs ↦ by
      have hle := hmax ((e, f) :: s) R (.cons hQ hf he hf_mem hs)
      simp only [List.length_cons] at hle; omega
    obtain ⟨obs_n, hinv_rest⟩ := ih hcQn hmax_rest obs'
    have ht1 : IsHyperedgeTight Q.1 (H i₁) (rkBound i₁) :=
      backward_tight_fst_1 hQ hP₂ hc hf he hf_mem hrest hmax obs_n hinv_rest
    have ht3 : IsHyperedgeTight Q.1 (H i₃) (rkBound i₃) :=
      backward_tight_fst_1 hQ hP₂ hc hf he hf_mem hrest hmax obs_n.rot180
        (fun p hp k hk ↦ hinv_rest p hp k (by tauto))
    have hrest_sw : IsStrictlyMonotoneSeq
        (elementarySplitMatroid S hS r H rkBound hrS hHS hinter hcompl) P₂.swap
        (symmExchange Q.swap f e) (rest.map Prod.swap) Q'.swap :=
      hrest.swap_colors hP₂ hcQn
    have hmax_sw : ∀ s R, IsStrictlyMonotoneSeq
        (elementarySplitMatroid S hS r H rkBound hrS hHS hinter hcompl) P₂.swap Q.swap s R →
        s.length ≤ (rest.map Prod.swap).length + 1 := fun s R hs ↦ by
      have hback : IsStrictlyMonotoneSeq
          (elementarySplitMatroid S hS r H rkBound hrS hHS hinter hcompl) P₂ Q
          (s.map Prod.swap) R.swap := hs.swap_colors hP₂.swap hc.swap
      have hle := hmax _ R.swap hback
      simpa using hle
    have hinv_sw : ∀ p ∈ rest.map Prod.swap, ∀ k, k = i₄ ∨ k = i₁ ∨ k = i₂ ∨ k = i₃ →
        (p.1 ∈ H k ↔ p.2 ∈ H k) := by
      intro p hp k hk
      obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hp
      exact (hinv_rest q₀ hq₀ k (by tauto)).symm
    have hf_sw_e : f ∈ Q.swap.1 \ P₂.swap.1 :=
      ⟨hf_mem.1, hP₂.disjoint.notMem_of_mem_left hf_mem.2⟩
    have he_sw_f : e ∈ Q.swap.2 ∩ P₂.swap.1 := ⟨he.1, (hc.fst_sdiff_fst hQ hP₂ ▸ he).2⟩
    have obs_n_sw : Obstruction4 H rkBound (symmExchange Q.swap f e) Q'.swap P₂.swap
        i₄ i₁ i₂ i₃ := obs_n.swap
    have ht4 : IsHyperedgeTight Q.2 (H i₄) (rkBound i₄) :=
      backward_tight_fst_1 hQ.swap hP₂.swap hc.swap hf.swap_colors hf_sw_e he_sw_f
        hrest_sw hmax_sw obs_n_sw hinv_sw
    have ht2 : IsHyperedgeTight Q.2 (H i₂) (rkBound i₂) :=
      backward_tight_fst_1 hQ.swap hP₂.swap hc.swap hf.swap_colors hf_sw_e he_sw_f
        hrest_sw hmax_sw obs_n_sw.rot180 (fun p hp k hk ↦ hinv_sw p hp k (by tauto))
    have hB1 := elementarySplitMatroid_isBase_iff.mp hQ.isBase_fst
    have hB2 := elementarySplitMatroid_isBase_iff.mp hQ.isBase_snd
    have hB₂1 := elementarySplitMatroid_isBase_iff.mp hP₂.isBase_fst
    have hB₂2 := elementarySplitMatroid_isBase_iff.mp hP₂.isBase_snd
    have hdQ1 := isHyperedgeTight_double (hS.subset hB1.1)
      ((hS.subset (hHS i₁)).subset inter_subset_left) hB1.2.1.le (hinter i₁ i₃ obs_n.ne13) ht1 ht3
    have hdQ2 := isHyperedgeTight_double (hS.subset hB2.1)
      ((hS.subset (hHS i₂)).subset inter_subset_left) hB2.2.1.le (hinter i₂ i₄ obs_n.ne24) ht2 ht4
    have hdP₂1 := isHyperedgeTight_double (hS.subset hB₂1.1)
      ((hS.subset (hHS i₁)).subset inter_subset_left) hB₂1.2.1.le (hinter i₁ i₃ obs_n.ne13)
      obs_n.tightP₂_1 obs_n.tightP₂_3
    have hdP₂2 := isHyperedgeTight_double (hS.subset hB₂2.1)
      ((hS.subset (hHS i₂)).subset inter_subset_left) hB₂2.2.1.le (hinter i₂ i₄ obs_n.ne24)
      obs_n.tightP₂_2 obs_n.tightP₂_4
    have he_int : e ∈ Q.1 ∩ P₂.2 := hc.fst_sdiff_fst hQ hP₂ ▸ he
    have he_sd : e ∈ symmDiff (H i₁) (H i₃) ∩ symmDiff (H i₂) (H i₄) := by
      refine ⟨?_, ?_⟩
      · rw [symmDiff_def]
        have hni : e ∉ H i₁ ∩ H i₃ := fun h ↦ hP₂.disjoint.notMem_of_mem_left (hdP₂1.2.1 h) he_int.2
        exact (hdQ1.2.2 he_int.1).elim (fun h1 ↦ Or.inl ⟨h1, fun h3 ↦ hni ⟨h1, h3⟩⟩)
          (fun h3 ↦ Or.inr ⟨h3, fun h1 ↦ hni ⟨h1, h3⟩⟩)
      · rw [symmDiff_def]
        have hni : e ∉ H i₂ ∩ H i₄ := fun h ↦ hQ.disjoint.notMem_of_mem_left he_int.1 (hdQ2.2.1 h)
        exact (hdP₂2.2.2 he_int.2).elim (fun h2 ↦ Or.inl ⟨h2, fun h4 ↦ hni ⟨h2, h4⟩⟩)
          (fun h4 ↦ Or.inr ⟨h4, fun h2 ↦ hni ⟨h2, h4⟩⟩)
    have hf_sd : f ∈ symmDiff (H i₁) (H i₃) ∩ symmDiff (H i₂) (H i₄) := by
      refine ⟨?_, ?_⟩
      · rw [symmDiff_def]
        have hni : f ∉ H i₁ ∩ H i₃ := fun h ↦ hQ.disjoint.notMem_of_mem_left (hdQ1.2.1 h) hf_mem.1
        exact (hdP₂1.2.2 hf_mem.2).elim (fun h1 ↦ Or.inl ⟨h1, fun h3 ↦ hni ⟨h1, h3⟩⟩)
          (fun h3 ↦ Or.inr ⟨h3, fun h1 ↦ hni ⟨h1, h3⟩⟩)
      · rw [symmDiff_def]
        have hni : f ∉ H i₂ ∩ H i₄ := fun h ↦ hP₂.disjoint.notMem_of_mem_left hf_mem.2 (hdP₂2.2.1 h)
        exact (hdQ2.2.2 hf_mem.1).elim (fun h2 ↦ Or.inl ⟨h2, fun h4 ↦ hni ⟨h2, h4⟩⟩)
          (fun h4 ↦ Or.inr ⟨h4, fun h2 ↦ hni ⟨h2, h4⟩⟩)
    have hsub_sd : (Q.1 ∩ P₂.2) ∪ (Q.2 ∩ P₂.1) ⊆
        symmDiff (H i₁) (H i₃) ∩ symmDiff (H i₂) (H i₄) := by
      rintro x (⟨hx1, hx2⟩ | ⟨hx1, hx2⟩)
      · by_cases hxe : x = e
        · exact hxe ▸ he_sd
        · exact obs_n.sub_symmDiff (Or.inl ⟨Or.inr ⟨hx1, hxe⟩, hx2⟩)
      · by_cases hxf : x = f
        · exact hxf ▸ hf_sd
        · exact obs_n.sub_symmDiff (Or.inr ⟨Or.inr ⟨hx1, hxf⟩, hx2⟩)
    have hobs_Q : Obstruction4 H rkBound Q Q' P₂ i₁ i₂ i₃ i₄ :=
      ⟨obs_n.ne12, obs_n.ne13, obs_n.ne14, obs_n.ne23, obs_n.ne24, obs_n.ne34,
        ht1, ht3, obs_n.tightP'_1, obs_n.tightP'_3, obs_n.tightP₂_1, obs_n.tightP₂_3,
        ht2, ht4, obs_n.tightP'_2, obs_n.tightP'_4, obs_n.tightP₂_2, obs_n.tightP₂_4,
        hsub_sd, obs_n.quad12, obs_n.quad34, obs_n.quad14, obs_n.quad23⟩
    refine ⟨hobs_Q, fun p hp k hk ↦ ?_⟩
    rcases List.mem_cons.mp hp with rfl | hp'
    · rcases hk with rfl | rfl | rfl | rfl
      · exact mem_iff_of_ncard_insert_sdiff_inter_eq hQ.finite_fst hf.mem_fst hf.notMem_fst
          (obs_n.tightP_1.trans ht1.symm)
      · exact (mem_iff_of_ncard_insert_sdiff_inter_eq hQ.finite_snd hf.mem_snd hf.notMem_snd
          (obs_n.tightP_2.trans ht2.symm)).symm
      · exact mem_iff_of_ncard_insert_sdiff_inter_eq hQ.finite_fst hf.mem_fst hf.notMem_fst
          (obs_n.tightP_3.trans ht3.symm)
      · exact (mem_iff_of_ncard_insert_sdiff_inter_eq hQ.finite_snd hf.mem_snd hf.notMem_snd
          (obs_n.tightP_4.trans ht4.symm)).symm
    · exact hinv_rest p hp' k hk

end BackwardPropagation

/-! ### 2. Weighted exchange bound for elementary split matroids -/

section ElementarySplitMain

variable {α : Type*}

/-- Every elementary split matroid satisfies the simultaneous length, weight, and multiplicity
bound: for any compatible basis pairs `P₁`, `P₂` and nonnegative weights on `P₁.1 ∪ P₁.2`, there
exists an exchange sequence from `P₁` to `P₂` of length at most
`min M.rank (M.rank - (P₁.1 ∩ P₂.1).ncard + 1)`, total weight at most `setWeight w (P₁.1 ∪ P₁.2)`,
and using each element at most twice. -/
theorem IsElementarySplitMatroid.exists_isExchangeSeq_length_weight_le {M : Matroid α}
    (hM : IsElementarySplitMatroid M) {P₁ P₂ : Set α × Set α}
    (h₁ : IsBasisPair M P₁) (h₂ : IsBasisPair M P₂) (hc : AreCompatible P₁ P₂)
    {w : α → ℝ} (hw : ∀ x ∈ P₁.1 ∪ P₁.2, 0 ≤ w x) :
    ∃ seq, IsExchangeSeq M P₁ seq P₂ ∧
      seq.length ≤ min M.rank (M.rank - (P₁.1 ∩ P₂.1).ncard + 1) ∧
      seqWeight w seq ≤ setWeight w (P₁.1 ∪ P₁.2) ∧
      ∀ x, elemUseCount seq x ≤ 2 := by
  obtain ⟨S, hS, r, q, H, rkBound, hrS, hHS, hinter, hcompl, hHinj, rfl⟩ :=
    elementarySplit_exists_injective hM
  set M := elementarySplitMatroid S hS r H rkBound hrS hHS hinter hcompl
  obtain ⟨seq₀, P', hseq₀, hmax⟩ := exists_max_isStrictlyMonotoneSeq h₁ h₂ hc
  by_cases hEq : P' = P₂
  · subst hEq
    refine ⟨seq₀, hseq₀.isExchangeSeq, ?_, hseq₀.seqWeight_le_setWeight_union hw,
      hseq₀.elemUseCount_le_two⟩
    rw [hseq₀.length_eq]; omega
  · have hP' : IsBasisPair M P' := hseq₀.isExchangeSeq.isBasisPair_right
    have hc' : AreCompatible P' P₂ := hseq₀.isExchangeSeq.areCompatible.symm.trans hc
    have hstuck : ∀ e ∈ P'.1 ∩ P₂.2, ∀ f ∈ P'.2 ∩ P₂.1, ¬ IsFeasibleExchange M P' e f := by
      intro e he f hf hfeas
      have he' : e ∈ P'.1 \ P₂.1 := (hc'.fst_sdiff_fst hP' h₂).symm ▸ he
      have hlong := hseq₀.append (.single hP' hfeas he' hf)
      have hle := hmax _ _ hlong
      simp only [List.length_append, List.length_singleton] at hle; omega
    obtain ⟨i₁, i₂, i₃, i₄, obs'⟩ := stuck_pair_four_hyperedges hHinj hP' h₂ hc' hEq hstuck
    obtain ⟨obs, _⟩ := obstruction4_backward h₂ hc hseq₀ hmax obs'
    obtain ⟨hsubR, hsubB, hsubIR, hsubIB, hlen₀, hcnt₀_1, hcnt₀_0⟩ :=
      isStrictlyMonotoneSeq_track h₂ hc hseq₀
    obtain ⟨h2Z, h1_inter⟩ := obs.two_le_ncard_inter_sdiff h₁ h₂ hc hsubB
    let C : Set α := (P₁.1 ∩ P₂.1) ∪ (P₁.2 ∩ P₂.2)
    let D : Set α := (P₁.1 ∩ P₂.2) ∪ (P₁.2 ∩ P₂.1)
    let Z : Set α := C \ (symmDiff (H i₁) (H i₃) ∩ symmDiff (H i₂) (H i₄))
    have hCsub : C ⊆ P₁.1 ∪ P₁.2 :=
      union_subset (inter_subset_left.trans subset_union_left)
        (inter_subset_left.trans subset_union_right)
    have hDsub : D ⊆ P₁.1 ∪ P₁.2 :=
      union_subset (inter_subset_left.trans subset_union_left)
        (inter_subset_left.trans subset_union_right)
    have hCfin : C.Finite := h₁.finite_union.subset hCsub
    have hDfin : D.Finite := h₁.finite_union.subset hDsub
    have hZfin : Z.Finite := hCfin.subset sdiff_subset
    have h1lt : 1 < Z.ncard := by change 2 ≤ Z.ncard at h2Z; omega
    obtain ⟨z₁, hz₁, z₂, hz₂, hne12⟩ := (one_lt_ncard hZfin).mp h1lt
    have hex_z : ∃ z ∈ Z, 2 * w z ≤ setWeight w C := by
      have hsub12 : ({z₁, z₂} : Set α) ⊆ C := pair_subset hz₁.1 hz₂.1
      have hle_C : setWeight w {z₁, z₂} ≤ setWeight w C :=
        setWeight_mono hsub12 hCfin fun x hx ↦ hw x (hCsub hx)
      have hpair : setWeight w {z₁, z₂} = w z₁ + w z₂ := by
        rw [setWeight_insert (by simp [hne12]) (finite_singleton z₂), setWeight_singleton]
      rcases le_total (w z₁) (w z₂) with hle | hle
      · exact ⟨z₁, hz₁, by linarith⟩
      · exact ⟨z₂, hz₂, by linarith⟩
    obtain ⟨z, hz, hwz⟩ := hex_z
    have hz' : z ∈ ((P'.1 ∩ P₂.1) ∪ (P'.2 ∩ P₂.2)) \
        (symmDiff (H i₁) (H i₃) ∩ symmDiff (H i₂) (H i₄)) :=
      ⟨hz.1.elim (fun h ↦ Or.inl (hsubIR h)) (fun h ↦ Or.inr (hsubIB h)), hz.2⟩
    obtain ⟨seq₁, hseq₁, hlen₁, hcz₁, hc₁_1, hc₁_0⟩ :=
      obs.exists_detour_isExchangeSeq hP' h₂ hc' hsubR hsubB hstuck hz'
    let seq := seq₀ ++ seq₁
    have hseq : IsExchangeSeq M P₁ seq P₂ := hseq₀.isExchangeSeq.append hseq₁
    have hdjCD : Disjoint D C := by
      refine disjoint_left.mpr fun x hxD hxC ↦ ?_
      rcases hxD with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;> rcases hxC with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩
      · exact h₂.disjoint.notMem_of_mem_left hy2 hx2
      · exact h₁.disjoint.notMem_of_mem_left hx1 hy1
      · exact h₁.disjoint.notMem_of_mem_left hy1 hx1
      · exact h₂.disjoint.notMem_of_mem_left hx2 hy2
    have hUC : P₁.1 ∪ P₁.2 = D ∪ C := by
      ext x; constructor
      · intro hx
        have hx₂ : x ∈ P₂.1 ∪ P₂.2 := hc ▸ hx
        rcases hx with hx1 | hx1 <;> rcases hx₂ with hx2 | hx2
        · exact Or.inr (Or.inl ⟨hx1, hx2⟩)
        · exact Or.inl (Or.inl ⟨hx1, hx2⟩)
        · exact Or.inl (Or.inr ⟨hx1, hx2⟩)
        · exact Or.inr (Or.inr ⟨hx1, hx2⟩)
      · exact fun h ↦ h.elim (fun hD ↦ hDsub hD) (fun hC ↦ hCsub hC)
    have hcount_z : elemUseCount seq z = 2 := by
      have hznotD : z ∉ D := hdjCD.notMem_of_mem_right hz.1
      have hz0 : elemUseCount seq₀ z = 0 :=
        hcnt₀_0 z fun h ↦ hznotD (h.elim (fun h1 ↦ Or.inl h1.1) (fun h2 ↦ Or.inr h2.1))
      rw [elemUseCount_append, hz0, hcz₁]
    have hcount_D : ∀ x ∈ D, elemUseCount seq x = 1 := fun x hx ↦ by
      have hxz : x ≠ z := fun h ↦ hdjCD.notMem_of_mem_left hx (h ▸ hz.1)
      by_cases hx' : x ∈ (P'.1 ∩ P₂.2) ∪ (P'.2 ∩ P₂.1)
      · have h0 : elemUseCount seq₀ x = 0 := hcnt₀_0 x fun h ↦ h.elim
          (fun h1 ↦ hx'.elim (fun h' ↦ h1.2 h')
            (fun h' ↦ h₁.disjoint.notMem_of_mem_left h1.1.1 (hsubB h').1))
          (fun h2 ↦ hx'.elim
            (fun h' ↦ h₁.disjoint.notMem_of_mem_left (hsubR h').1 h2.1.1)
            (fun h' ↦ h2.2 h'))
        rw [elemUseCount_append, h0, hc₁_1 x hx']
      · have h1 : elemUseCount seq₀ x = 1 := hcnt₀_1 x (hx.elim
          (fun h1 ↦ Or.inl ⟨h1, fun h' ↦ hx' (Or.inl h')⟩)
          (fun h2 ↦ Or.inr ⟨h2, fun h' ↦ hx' (Or.inr h')⟩))
        rw [elemUseCount_append, h1, hc₁_0 x hxz hx']
    have hcount_out : ∀ x, x ≠ z → x ∉ D → elemUseCount seq x = 0 := fun x hxz hxD ↦ by
      have hx0 : elemUseCount seq₀ x = 0 :=
        hcnt₀_0 x fun h ↦ hxD (h.elim (fun h1 ↦ Or.inl h1.1) (fun h2 ↦ Or.inr h2.1))
      have hx' : x ∉ (P'.1 ∩ P₂.2) ∪ (P'.2 ∩ P₂.1) := fun h ↦
        hxD (h.elim (fun h1 ↦ Or.inl (hsubR h1)) (fun h2 ↦ Or.inr (hsubB h2)))
      rw [elemUseCount_append, hx0, hc₁_0 x hxz hx']
    refine ⟨seq, hseq, ?_, ?_, fun x ↦ ?_⟩
    · have hcardD1 : (P₁.1 ∩ P₂.2).ncard = M.rank - (P₁.1 ∩ P₂.1).ncard := by
        rw [← hc.fst_sdiff_fst h₁ h₂, hc.ncard_sdiff_fst_eq_rank_sub h₁ h₂]
      have hlen_eq : seq.length = M.rank - (P₁.1 ∩ P₂.1).ncard + 1 := by
        simp only [seq, List.length_append, hlen₁]; omega
      rw [hlen_eq, le_min_iff]
      refine ⟨?_, le_rfl⟩
      have hle_r : (P₁.1 ∩ P₂.1).ncard ≤ M.rank :=
        h₁.ncard_fst ▸ ncard_le_ncard inter_subset_left h₁.finite_fst
      omega
    · rw [seqWeight_eq_finsum_elemUseCount w hseq, hUC, finsum_mem_union hdjCD hDfin hCfin]
      have hsumD : (∑ᶠ x ∈ D, (elemUseCount seq x : ℝ) * w x) = setWeight w D := by
        rw [setWeight_def]
        exact finsum_mem_congr rfl fun x hx ↦ by rw [hcount_D x hx, Nat.cast_one, one_mul]
      have hsumC : (∑ᶠ x ∈ C, (elemUseCount seq x : ℝ) * w x) = 2 * w z := by
        rw [← finsum_mem_add_sdiff (singleton_subset_iff.mpr hz.1) hCfin, finsum_mem_singleton,
          hcount_z, Nat.cast_ofNat]
        have hzero : (∑ᶠ x ∈ C \ {z}, (elemUseCount seq x : ℝ) * w x) = 0 :=
          (finsum_mem_congr rfl fun x hx ↦ by
            rw [hcount_out x hx.2 (hdjCD.notMem_of_mem_right hx.1),
              Nat.cast_zero, zero_mul]).trans (finsum_mem_zero _)
        rw [hzero, add_zero]
      rw [hsumD, hsumC, setWeight_union hdjCD hDfin hCfin]
      linarith
    · by_cases hxz : x = z
      · rw [hxz, hcount_z]
      · by_cases hxD : x ∈ D
        · rw [hcount_D x hxD]; omega
        · rw [hcount_out x hxz hxD]; omega

end ElementarySplitMain

/-! ### 3. Main theorem for split matroids, paving matroids, and conjectures -/

section SplitAndPaving

variable {α : Type*}

/-- **Weighted exchange bound for split matroids**: for any compatible basis pairs `P₁`, `P₂` of a
split matroid `M` and any weight function `w : α → ℝ` nonnegative on `P₁.1 ∪ P₁.2`, there exists a
valid symmetric exchange sequence transforming `P₁` into `P₂` of length at most
`min M.rank (M.rank - (P₁.1 ∩ P₂.1).ncard + 1)`, total weight at most `setWeight w (P₁.1 ∪ P₁.2)`,
and using each element at most twice. -/
theorem IsSplitMatroid.exists_isExchangeSeq_length_weight_le {M : Matroid α}
    (hM : IsSplitMatroid M) {P₁ P₂ : Set α × Set α}
    (h₁ : IsBasisPair M P₁) (h₂ : IsBasisPair M P₂) (hc : AreCompatible P₁ P₂)
    {w : α → ℝ} (hw : ∀ x ∈ P₁.1 ∪ P₁.2, 0 ≤ w x) :
    ∃ seq, IsExchangeSeq M P₁ seq P₂ ∧
      seq.length ≤ min M.rank (M.rank - (P₁.1 ∩ P₂.1).ncard + 1) ∧
      seqWeight w seq ≤ setWeight w (P₁.1 ∪ P₁.2) ∧
      ∀ x, elemUseCount seq x ≤ 2 := by
  obtain ⟨M₀, N, hd, hM₀, hN, rfl⟩ := hM
  have := hM₀.rankFinite
  have := hN.rankFinite
  let Q₁ : Set α × Set α := (P₁.1 ∩ M₀.E, P₁.2 ∩ M₀.E)
  let Q₂ : Set α × Set α := (P₂.1 ∩ M₀.E, P₂.2 ∩ M₀.E)
  let R₁ : Set α × Set α := (P₁.1 ∩ N.E, P₁.2 ∩ N.E)
  let R₂ : Set α × Set α := (P₂.1 ∩ N.E, P₂.2 ∩ N.E)
  have hQ₁ : IsBasisPair M₀ Q₁ := isBasisPair_inter_left h₁
  have hQ₂ : IsBasisPair M₀ Q₂ := isBasisPair_inter_left h₂
  have hR₁ : IsBasisPair N R₁ := isBasisPair_inter_right h₁
  have hR₂ : IsBasisPair N R₂ := isBasisPair_inter_right h₂
  have hcQ : AreCompatible Q₁ Q₂ := areCompatible_inter hc M₀.E
  have hcR : AreCompatible R₁ R₂ := areCompatible_inter hc N.E
  have hQU_sub : Q₁.1 ∪ Q₁.2 ⊆ P₁.1 ∪ P₁.2 :=
    union_subset_union inter_subset_left inter_subset_left
  have hRU_sub : R₁.1 ∪ R₁.2 ⊆ P₁.1 ∪ P₁.2 :=
    union_subset_union inter_subset_left inter_subset_left
  obtain ⟨s₀, hs₀, hlen₀, hw₀, huse₀⟩ :=
    hM₀.exists_isExchangeSeq_length_weight_le hQ₁ hQ₂ hcQ fun x hx ↦ hw x (hQU_sub hx)
  obtain ⟨s₁, hs₁⟩ := hN.exists_isStrictlyMonotoneSeq hR₁ hR₂ hcR
  have hl₀ := isExchangeSeq_disjointSum_left (hd := hd) hs₀ hR₁
  have hl₁ := isExchangeSeq_disjointSum_right (hd := hd) hQ₂ hs₁.isExchangeSeq
  have hseq : IsExchangeSeq (M₀.disjointSum N hd) P₁ (s₀ ++ s₁) P₂ := by
    have h := hl₀.append hl₁
    rwa [← disjointSum_pair_eq h₁, ← disjointSum_pair_eq h₂] at h
  refine ⟨s₀ ++ s₁, hseq, ?_, ?_, fun x ↦ ?_⟩
  · have hlen₁ : s₁.length = N.rank - (R₁.1 ∩ R₂.1).ncard := hs₁.length_eq
    have hrk := disjointSum_rank M₀ N hd
    have hint : (P₁.1 ∩ P₂.1).ncard = (Q₁.1 ∩ Q₂.1).ncard + (R₁.1 ∩ R₂.1).ncard :=
      disjointSum_ncard_inter_fst (P₂ := P₂) h₁
    have hleQ : (Q₁.1 ∩ Q₂.1).ncard ≤ M₀.rank :=
      hQ₁.ncard_fst ▸ ncard_le_ncard inter_subset_left hQ₁.finite_fst
    have hleR : (R₁.1 ∩ R₂.1).ncard ≤ N.rank :=
      hR₁.ncard_fst ▸ ncard_le_ncard inter_subset_left hR₁.finite_fst
    rw [List.length_append, hrk]
    change s₀.length + s₁.length ≤
      min (M₀.rank + N.rank) (M₀.rank + N.rank - (P₁.1 ∩ P₂.1).ncard + 1)
    omega
  · have hw₁ : seqWeight w s₁ ≤ setWeight w (R₁.1 ∪ R₁.2) :=
      hs₁.seqWeight_le_setWeight_union fun x hx ↦ hw x (hRU_sub hx)
    have hdj : Disjoint (Q₁.1 ∪ Q₁.2) (R₁.1 ∪ R₁.2) :=
      hd.mono hQ₁.union_subset_ground hR₁.union_subset_ground
    have hunion : (Q₁.1 ∪ Q₁.2) ∪ (R₁.1 ∪ R₁.2) = P₁.1 ∪ P₁.2 := by
      have hsub : P₁.1 ∪ P₁.2 ⊆ M₀.E ∪ N.E := by
        rw [← disjointSum_ground_eq (h := hd)]; exact h₁.union_subset_ground
      ext x; refine ⟨fun h ↦ h.elim (fun hx ↦ hQU_sub hx) (fun hx ↦ hRU_sub hx), fun hx ↦ ?_⟩
      rcases hsub hx with hxM | hxN
      · exact Or.inl (hx.elim (fun h ↦ Or.inl ⟨h, hxM⟩) (fun h ↦ Or.inr ⟨h, hxM⟩))
      · exact Or.inr (hx.elim (fun h ↦ Or.inl ⟨h, hxN⟩) (fun h ↦ Or.inr ⟨h, hxN⟩))
    rw [seqWeight_append, ← hunion, setWeight_union hdj hQ₁.finite_union hR₁.finite_union]
    linarith
  · rw [elemUseCount_append]
    by_cases hxM : x ∈ M₀.E
    · have hxnotR : x ∉ R₁.1 ∪ R₁.2 := fun h ↦
        hd.notMem_of_mem_left hxM (hR₁.union_subset_ground h)
      rw [elemUseCount_eq_zero_of_notMem_union hs₁.isExchangeSeq hxnotR, add_zero]
      exact huse₀ x
    · have hxnotQ : x ∉ Q₁.1 ∪ Q₁.2 := fun h ↦ hxM (hQ₁.union_subset_ground h)
      rw [elemUseCount_eq_zero_of_notMem_union hs₀ hxnotQ, zero_add]
      exact hs₁.elemUseCount_le_two x

/-- In a split matroid `M`, the weighted exchange distance between compatible basis pairs `P₁` and
`P₂` under nonnegative weights on `P₁.1 ∪ P₁.2` is at most
`ENNReal.ofReal (setWeight w (P₁.1 ∪ P₁.2))`. -/
theorem IsSplitMatroid.weightedExchangeDist_le {M : Matroid α} (hM : IsSplitMatroid M)
    {P₁ P₂ : Set α × Set α} (h₁ : IsBasisPair M P₁) (h₂ : IsBasisPair M P₂)
    (hc : AreCompatible P₁ P₂) {w : α → ℝ} (hw : ∀ x ∈ P₁.1 ∪ P₁.2, 0 ≤ w x) :
    weightedExchangeDist M w P₁ P₂ ≤ ENNReal.ofReal (setWeight w (P₁.1 ∪ P₁.2)) := by
  obtain ⟨seq, hseq, _, hw_le, _⟩ := hM.exists_isExchangeSeq_length_weight_le h₁ h₂ hc hw
  exact (weightedExchangeDist_le_of_isExchangeSeq w hseq).trans (ENNReal.ofReal_le_ofReal hw_le)

/-- In a split matroid `M`, the unweighted exchange distance between compatible basis pairs `P₁`
and `P₂` is at most `min M.rank (M.rank - (P₁.1 ∩ P₂.1).ncard + 1)`. -/
theorem IsSplitMatroid.exchangeDist_le {M : Matroid α} (hM : IsSplitMatroid M)
    {P₁ P₂ : Set α × Set α} (h₁ : IsBasisPair M P₁) (h₂ : IsBasisPair M P₂)
    (hc : AreCompatible P₁ P₂) :
    exchangeDist M P₁ P₂ ≤ (min M.rank (M.rank - (P₁.1 ∩ P₂.1).ncard + 1) : ℕ) := by
  obtain ⟨seq, hseq, hlen, _, _⟩ :=
    hM.exists_isExchangeSeq_length_weight_le h₁ h₂ hc (w := fun _ ↦ 0) (fun _ _ ↦ le_rfl)
  exact (exchangeDist_le_of_isExchangeSeq hseq).trans (by exact_mod_cast hlen)

/-- The weighted Hamidoune conjecture holds for every split matroid. -/
theorem IsSplitMatroid.weightedHamidouneConjecture {M : Matroid α} (hM : IsSplitMatroid M) :
    WeightedHamidouneConjecture M :=
  weightedHamidouneConjecture_iff.mpr fun _ _ _ h₁ h₂ hc hw ↦
    hM.weightedExchangeDist_le h₁ h₂ hc fun x hx ↦ hw x (h₁.union_subset_ground hx)

/-- Hamidoune's conjecture holds for every split matroid. -/
theorem IsSplitMatroid.hamidouneConjecture {M : Matroid α} (hM : IsSplitMatroid M) :
    HamidouneConjecture M :=
  have := hM.rankFinite
  hM.weightedHamidouneConjecture.hamidouneConjecture

/-- White's conjecture holds for every split matroid. -/
theorem IsSplitMatroid.whiteConjecture {M : Matroid α} (hM : IsSplitMatroid M) :
    WhiteConjecture M :=
  hM.hamidouneConjecture.whiteConjecture

/-- Gabow's conjecture holds for every split matroid. -/
theorem IsSplitMatroid.gabowConjecture {M : Matroid α} (hM : IsSplitMatroid M) :
    GabowConjecture M :=
  have := hM.rankFinite
  hM.hamidouneConjecture.gabowConjecture

/-- **Weighted exchange bound for finite paving matroids**: every finite paving matroid is a split
matroid and therefore satisfies the simultaneous length, weight, and multiplicity bound. -/
theorem Matroid.IsPaving.exists_isExchangeSeq_length_weight_le {M : Matroid α} [M.Finite]
    (hP : M.IsPaving) {P₁ P₂ : Set α × Set α}
    (h₁ : IsBasisPair M P₁) (h₂ : IsBasisPair M P₂) (hc : AreCompatible P₁ P₂)
    {w : α → ℝ} (hw : ∀ x ∈ P₁.1 ∪ P₁.2, 0 ≤ w x) :
    ∃ seq, IsExchangeSeq M P₁ seq P₂ ∧
      seq.length ≤ min M.rank (M.rank - (P₁.1 ∩ P₂.1).ncard + 1) ∧
      seqWeight w seq ≤ setWeight w (P₁.1 ∪ P₁.2) ∧
      ∀ x, elemUseCount seq x ≤ 2 :=
  (IsSplitMatroid.of_isPaving hP).exists_isExchangeSeq_length_weight_le h₁ h₂ hc hw

/-- The weighted Hamidoune conjecture holds for every finite paving matroid. -/
theorem Matroid.IsPaving.weightedHamidouneConjecture {M : Matroid α} [M.Finite]
    (hP : M.IsPaving) : WeightedHamidouneConjecture M :=
  (IsSplitMatroid.of_isPaving hP).weightedHamidouneConjecture

/-- Hamidoune's conjecture holds for every finite paving matroid. -/
theorem Matroid.IsPaving.hamidouneConjecture {M : Matroid α} [M.Finite]
    (hP : M.IsPaving) : HamidouneConjecture M :=
  (IsSplitMatroid.of_isPaving hP).hamidouneConjecture

/-- White's conjecture holds for every finite paving matroid. -/
theorem Matroid.IsPaving.whiteConjecture {M : Matroid α} [M.Finite]
    (hP : M.IsPaving) : WhiteConjecture M :=
  (IsSplitMatroid.of_isPaving hP).whiteConjecture

/-- Gabow's conjecture holds for every finite paving matroid. -/
theorem Matroid.IsPaving.gabowConjecture {M : Matroid α} [M.Finite]
    (hP : M.IsPaving) : GabowConjecture M :=
  (IsSplitMatroid.of_isPaving hP).gabowConjecture

end SplitAndPaving

/-! ### 4. Concrete non-vacuity and sharpness witness on `Fin 6` -/

section NonVacuity

private def splitFin6HF : Fin 4 → Finset (Fin 6) :=
  ![{0, 1, 2}, {2, 4, 5}, {1, 3, 5}, {0, 3, 4}]

private def splitFin6H (i : Fin 4) : Set (Fin 6) :=
  (splitFin6HF i : Set (Fin 6))

private lemma splitFin6_hrS : 3 ≤ (Set.univ : Set (Fin 6)).ncard := by
  simp [ncard_univ]

private lemma splitFin6_hHS : ∀ i, splitFin6H i ⊆ (Set.univ : Set (Fin 6)) :=
  fun _ ↦ subset_univ _

private lemma splitFin6_hinter :
    ∀ i j : Fin 4, i ≠ j → (splitFin6H i ∩ splitFin6H j).ncard + 3 ≤ 2 + 2 := by
  intro i j hij
  rw [splitFin6H, splitFin6H, ← Finset.coe_inter, ncard_coe_finset]
  fin_cases i <;> fin_cases j <;> simp_all [splitFin6HF]

private lemma splitFin6_hcompl :
    ∀ i : Fin 4, 3 ≤ ((Set.univ : Set (Fin 6)) \ splitFin6H i).ncard + 2 := by
  intro i
  rw [splitFin6H, ← Finset.coe_univ, ← Finset.coe_sdiff, ncard_coe_finset]
  fin_cases i <;> decide +revert

/-- Rank-3 elementary split (and paving) matroid on `Fin 6` defined by the four 3-element
hyperedges `{0, 1, 2}`, `{2, 4, 5}`, `{1, 3, 5}`, `{0, 3, 4}` of capacity `2`. -/
def splitFin6Matroid : Matroid (Fin 6) :=
  elementarySplitMatroid Set.univ finite_univ 3 splitFin6H (fun _ ↦ 2)
    splitFin6_hrS splitFin6_hHS splitFin6_hinter splitFin6_hcompl

private lemma splitFin6_isBase_of_finset (f : Finset (Fin 6))
    (hcard : f.card = 3) (hle : ∀ i : Fin 4, (f ∩ splitFin6HF i).card ≤ 2) :
    splitFin6Matroid.IsBase (f : Set (Fin 6)) := by
  rw [splitFin6Matroid, elementarySplitMatroid_isBase_iff]
  refine ⟨subset_univ _, by rw [ncard_coe_finset, hcard], fun i ↦ ?_⟩
  rw [splitFin6H, ← Finset.coe_inter, ncard_coe_finset]
  exact hle i

private lemma splitFin6_not_isBase_hyperedge (i : Fin 4) :
    ¬ splitFin6Matroid.IsBase (splitFin6H i) := by
  rw [splitFin6Matroid, elementarySplitMatroid_isBase_iff]
  rintro ⟨_, _, hle⟩
  have hi := hle i
  rw [inter_self, splitFin6H, ncard_coe_finset] at hi
  fin_cases i <;> simp [splitFin6HF] at hi

/-- Non-vacuity and sharpness witness on the rank-3 elementary split matroid `splitFin6Matroid`
over `Fin 6` with weights `![1, 2, 3, 5, 7, 11]`: the compatible basis pairs
`({0, 1, 5}, {2, 3, 4})` and `({1, 2, 3}, {0, 4, 5})` admit no strictly monotone exchange
sequence, satisfy `(3 : ℕ∞) ≤ exchangeDist M P₁ P₂`, and admit an exchange sequence attaining
length `3 = min M.rank (M.rank - (P₁.1 ∩ P₂.1).ncard + 1)`, total weight at most
`setWeight w (P₁.1 ∪ P₁.2)`, and element multiplicity at most `2`. -/
theorem exists_isExchangeSeq_split_fin6_witness :
    let M := splitFin6Matroid
    let P₁ : Set (Fin 6) × Set (Fin 6) := ({0, 1, 5}, {2, 3, 4})
    let P₂ : Set (Fin 6) × Set (Fin 6) := ({1, 2, 3}, {0, 4, 5})
    let w : Fin 6 → ℝ := ![1, 2, 3, 5, 7, 11]
    IsSplitMatroid M ∧ M.rank = 3 ∧
      IsBasisPair M P₁ ∧ IsBasisPair M P₂ ∧ AreCompatible P₁ P₂ ∧
      (¬ ∃ seq, IsStrictlyMonotoneSeq M P₂ P₁ seq P₂) ∧
      (3 : ℕ∞) ≤ exchangeDist M P₁ P₂ ∧
      ∃ seq, IsExchangeSeq M P₁ seq P₂ ∧
        seq.length = min M.rank (M.rank - (P₁.1 ∩ P₂.1).ncard + 1) ∧
        seq.length = 3 ∧
        seqWeight w seq ≤ setWeight w (P₁.1 ∪ P₁.2) ∧
        ∀ x, elemUseCount seq x ≤ 2 := by
  intro M P₁ P₂ w
  have hElem : IsElementarySplitMatroid M :=
    ⟨Set.univ, finite_univ, 3, 4, splitFin6H, fun _ ↦ 2,
      splitFin6_hrS, splitFin6_hHS, splitFin6_hinter, splitFin6_hcompl, rfl⟩
  have hSplit : IsSplitMatroid M := hElem.isSplitMatroid
  have hrk : M.rank = 3 := elementarySplitMatroid_rank ..
  have hB11 : M.IsBase P₁.1 := by
    have hEq : P₁.1 = (({0, 1, 5} : Finset (Fin 6)) : Set (Fin 6)) := by
      ext x; fin_cases x <;> simp [P₁]
    rw [hEq]; exact splitFin6_isBase_of_finset _ (by decide) (by intro i; fin_cases i <;> decide)
  have hB12 : M.IsBase P₁.2 := by
    have hEq : P₁.2 = (({2, 3, 4} : Finset (Fin 6)) : Set (Fin 6)) := by
      ext x; fin_cases x <;> simp [P₁]
    rw [hEq]; exact splitFin6_isBase_of_finset _ (by decide) (by intro i; fin_cases i <;> decide)
  have hB21 : M.IsBase P₂.1 := by
    have hEq : P₂.1 = (({1, 2, 3} : Finset (Fin 6)) : Set (Fin 6)) := by
      ext x; fin_cases x <;> simp [P₂]
    rw [hEq]; exact splitFin6_isBase_of_finset _ (by decide) (by intro i; fin_cases i <;> decide)
  have hB22 : M.IsBase P₂.2 := by
    have hEq : P₂.2 = (({0, 4, 5} : Finset (Fin 6)) : Set (Fin 6)) := by
      ext x; fin_cases x <;> simp [P₂]
    rw [hEq]; exact splitFin6_isBase_of_finset _ (by decide) (by intro i; fin_cases i <;> decide)
  have hP₁ : IsBasisPair M P₁ :=
    ⟨hB11, hB12, disjoint_left.mpr fun x h1 h2 ↦ by fin_cases x <;> simp [P₁] at h1 h2⟩
  have hP₂ : IsBasisPair M P₂ :=
    ⟨hB21, hB22, disjoint_left.mpr fun x h1 h2 ↦ by fin_cases x <;> simp [P₂] at h1 h2⟩
  have hc : AreCompatible P₁ P₂ := by
    rw [areCompatible_iff]; ext x; fin_cases x <;> simp [P₁, P₂]
  have hinter1 : (P₁.1 ∩ P₂.1).ncard = 1 := by
    have hEq : P₁.1 ∩ P₂.1 = (({1} : Finset (Fin 6)) : Set (Fin 6)) := by
      ext x; fin_cases x <;> simp [P₁, P₂]
    rw [hEq, ncard_coe_finset]; decide
  have hno_step : ∀ e ∈ P₁.1 \ P₂.1, ∀ f ∈ P₁.2 ∩ P₂.1, ¬ IsFeasibleExchange M P₁ e f := by
    intro e he f hf hfeas
    have he' : e = 0 ∨ e = 5 := by fin_cases e <;> simp [P₁, P₂] at he ⊢
    have hf' : f = 2 ∨ f = 3 := by fin_cases f <;> simp [P₁, P₂] at hf ⊢
    rcases he' with rfl | rfl <;> rcases hf' with rfl | rfl
    · have hEq : insert (0 : Fin 6) (P₁.2 \ {2}) = splitFin6H 3 := by
        ext x; fin_cases x <;> simp [P₁, splitFin6H, splitFin6HF]
      exact splitFin6_not_isBase_hyperedge 3 (hEq ▸ hfeas.isBase_snd)
    · have hEq : insert (3 : Fin 6) (P₁.1 \ {0}) = splitFin6H 2 := by
        ext x; fin_cases x <;> simp [P₁, splitFin6H, splitFin6HF]
      exact splitFin6_not_isBase_hyperedge 2 (hEq ▸ hfeas.isBase_fst)
    · have hEq : insert (2 : Fin 6) (P₁.1 \ {5}) = splitFin6H 0 := by
        ext x; fin_cases x <;> simp [P₁, splitFin6H, splitFin6HF]
      exact splitFin6_not_isBase_hyperedge 0 (hEq ▸ hfeas.isBase_fst)
    · have hEq : insert (5 : Fin 6) (P₁.2 \ {3}) = splitFin6H 1 := by
        ext x; fin_cases x <;> simp [P₁, splitFin6H, splitFin6HF]
      exact splitFin6_not_isBase_hyperedge 1 (hEq ▸ hfeas.isBase_snd)
  have hno_mono : ¬ ∃ seq, IsStrictlyMonotoneSeq M P₂ P₁ seq P₂ := by
    rintro ⟨seq, hseq⟩
    have haux : ∀ Q, IsStrictlyMonotoneSeq M P₂ P₁ seq Q → Q = P₂ → False := by
      intro Q hq hQeq
      cases hq with
      | nil =>
        have h0 : (0 : Fin 6) ∈ P₁.1 := by simp [P₁]
        rw [hQeq] at h0
        simp [P₂] at h0
      | cons _ hf he hf_mem _ => exact hno_step _ he _ hf_mem hf
    exact haux P₂ hseq rfl
  have hge3 : ∀ seq, IsExchangeSeq M P₁ seq P₂ → 3 ≤ seq.length := fun seq hseq ↦ by
    have := hSplit.rankFinite
    have hlb := rank_sub_ncard_inter_le_length hseq
    rw [hrk, hinter1] at hlb
    by_contra hlt
    have hlen2 : seq.length = M.rank - (P₁.1 ∩ P₂.1).ncard := by omega
    exact hno_mono ⟨seq, isStrictlyMonotoneSeq_iff_length_eq.mpr ⟨hseq, hlen2⟩⟩
  have hdist_ge : (3 : ℕ∞) ≤ exchangeDist M P₁ P₂ :=
    le_iInf₂ fun seq hseq ↦ by exact_mod_cast hge3 seq hseq
  have hw : ∀ x ∈ P₁.1 ∪ P₁.2, 0 ≤ w x := fun x _ ↦ by fin_cases x <;> norm_num [w]
  obtain ⟨seq, hseq, hlen_le, hw_le, huse⟩ :=
    hSplit.exists_isExchangeSeq_length_weight_le hP₁ hP₂ hc hw
  have hmin3 : min M.rank (M.rank - (P₁.1 ∩ P₂.1).ncard + 1) = 3 := by
    rw [hrk, hinter1]; decide
  have hlen3 : seq.length = 3 := le_antisymm (hmin3 ▸ hlen_le) (hge3 seq hseq)
  exact ⟨hSplit, hrk, hP₁, hP₂, hc, hno_mono, hdist_ge,
    seq, hseq, hlen3.trans hmin3.symm, hlen3, hw_le, huse⟩

end NonVacuity

end Papers.arxiv_2211_12750
