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

public import PaperLib.Combinatorics.Matroid.SymmetricExchangeConjecture
public import Papers.arxiv_2211_12750.StronglyBaseOrderable
public import Papers.arxiv_2211_12750.SplitExchange
public import Papers.arxiv_2211_12750.WheelMain
public import Papers.arxiv_2211_12750.SpikeExchange

import Mathlib.Combinatorics.Matroid.Minor.Contract

/-!
# Bridges Between Paper Conjecture Predicates and Shared Matroid Open Conjectures

This module bridges the list-based symmetric basis exchange definitions and conjecture predicates of
`Papers.arxiv_2211_12750.Defs` (`arXiv:2211.12750v1`) with the canonical path-indexed matroid
conjecture predicates in `PaperLib.Combinatorics.Matroid.SymmetricExchangeConjecture`
(`Matroid.IsSymmExchangeStep`, `Matroid.IsSymmExchangeSeq`, `Matroid.GabowConjectureOn`,
`Matroid.WhiteConjectureOn`, `Matroid.HamidouneConjectureOn`, and their global `.{u}` forms), and
instantiates `Matroid.GabowConjectureOn` for every matroid class proved in the paper, under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2211_12750.isSymmExchangeStep_iff_exists_isFeasibleExchange`: exact equivalence
  between `Matroid.IsSymmExchangeStep` and `IsFeasibleExchange`.
- `Papers.arxiv_2211_12750.exchangePath`,
  `Papers.arxiv_2211_12750.exists_isExchangeSeq_length_iff_exists_isSymmExchangeSeq`,
  `Papers.arxiv_2211_12750.exists_isExchangeSeq_iff_exists_isSymmExchangeSeq`: equivalence between
  `IsExchangeSeq` and `Matroid.IsSymmExchangeSeq` starting at any disjoint basis pair.
- `Papers.arxiv_2211_12750.gabowConjectureOn_iff_gabowConjecture`,
  `Papers.arxiv_2211_12750.whiteConjecture_of_whiteConjectureOn`,
  `Papers.arxiv_2211_12750.hamidouneConjecture_of_hamidouneConjectureOn`: per-matroid conjecture
  bridges.
- `Papers.arxiv_2211_12750.matroid_gabowConjecture_iff`,
  `Papers.arxiv_2211_12750.matroid_whiteConjecture_iff`,
  `Papers.arxiv_2211_12750.matroid_hamidouneConjecture_iff`: global universe-polymorphic
  equivalences via contraction of the common basis intersection.
- `Papers.arxiv_2211_12750.IsStronglyBaseOrderable.matroid_gabowConjectureOn`,
  `Papers.arxiv_2211_12750.IsSplitMatroid.matroid_gabowConjectureOn`,
  `Papers.arxiv_2211_12750.Matroid.IsPaving.matroid_gabowConjectureOn`,
  `Papers.arxiv_2211_12750.gabowConjectureOn_graphicMatroid_of_isWheel`,
  `Papers.arxiv_2211_12750.gabowConjectureOn_wheelMatroid`,
  `Papers.arxiv_2211_12750.IsSpike.matroid_gabowConjectureOn`: `Matroid.GabowConjectureOn`
  consequences for all classes proved in `arXiv:2211.12750v1`.

## Source correspondence

In `weighted.tex`:
- Section 1 (, lines 111–126): reconciles the paper's notions of feasible
  exchange, exchange sequence, White's conjecture, Gabow's conjecture, and Hamidoune's conjecture
  with `PaperLib.Combinatorics.Matroid.SymmetricExchangeConjecture`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_12750

open Set
open scoped _root_.Matroid

/-! ### 1. Step and path equivalences between `IsExchangeSeq` and `Matroid.IsSymmExchangeSeq` -/

section SequenceBridge

variable {α : Type*} {M : _root_.Matroid α} {P Q P₁ P₂ : Set α × Set α}

/-- A single `Matroid.IsSymmExchangeStep` between pairs `P` and `Q` holds iff
`Q = symmExchange P e f` for some feasible exchange `(e, f)` on `P`. -/
theorem isSymmExchangeStep_iff_exists_isFeasibleExchange :
    M.IsSymmExchangeStep P.1 P.2 Q.1 Q.2 ↔
      ∃ e f, IsFeasibleExchange M P e f ∧ Q = symmExchange P e f := by
  constructor
  · rintro ⟨e, he, f, hf, hQ1, hQ2, hb1, hb2⟩
    exact ⟨e, f, ⟨he, hf, hQ1 ▸ hb1, hQ2 ▸ hb2⟩, Prod.ext hQ1 hQ2⟩
  · rintro ⟨e, f, ⟨he, hf, hb1, hb2⟩, rfl⟩
    exact ⟨e, he, f, hf, rfl, rfl, hb1, hb2⟩

/-- State obtained after executing the first `k` steps of `seq` starting from `P`. -/
private def tracePair (P : Set α × Set α) : List (α × α) → ℕ → Set α × Set α
  | [], _ => P
  | _, 0 => P
  | (e, f) :: rest, k + 1 => tracePair (symmExchange P e f) rest k

private lemma tracePair_zero (P : Set α × Set α) (seq : List (α × α)) :
    tracePair P seq 0 = P := by
  cases seq <;> rfl

private lemma tracePair_length {seq : List (α × α)} (h : IsExchangeSeq M P₁ seq P₂) :
    tracePair P₁ seq seq.length = P₂ := by
  induction h with
  | nil => rfl
  | cons _ _ _ ih => exact ih

/-- Path of basis pairs `Fin (seq.length + 1) → Set α × Set α` traced by executing an exchange list
`seq` starting from `P`. -/
def exchangePath (P : Set α × Set α) (seq : List (α × α)) :
    Fin (seq.length + 1) → Set α × Set α :=
  fun k ↦ tracePair P seq k.1

@[simp]
lemma exchangePath_zero (P : Set α × Set α) (seq : List (α × α)) :
    exchangePath P seq 0 = P := by
  simpa [exchangePath] using tracePair_zero P seq

lemma IsExchangeSeq.exchangePath_last {seq : List (α × α)} (h : IsExchangeSeq M P₁ seq P₂) :
    exchangePath P₁ seq (Fin.last seq.length) = P₂ := by
  simpa [exchangePath] using tracePair_length h

private lemma IsExchangeSeq.tracePair_step {seq : List (α × α)} (h : IsExchangeSeq M P₁ seq P₂) :
    ∀ k < seq.length,
      M.IsSymmExchangeStep (tracePair P₁ seq k).1 (tracePair P₁ seq k).2
        (tracePair P₁ seq (k + 1)).1 (tracePair P₁ seq (k + 1)).2 := by
  induction h with
  | nil => intro k hk; simp at hk
  | @cons P Q e f rest hP hf hrest ih =>
    intro k hk
    rcases k with _ | k
    · change M.IsSymmExchangeStep P.1 P.2 (tracePair (symmExchange P e f) rest 0).1
        (tracePair (symmExchange P e f) rest 0).2
      rw [tracePair_zero]
      exact isSymmExchangeStep_iff_exists_isFeasibleExchange.mpr ⟨e, f, hf, rfl⟩
    · exact ih k (Nat.lt_of_succ_lt_succ hk)

/-- Any valid list-based `IsExchangeSeq` yields a `Matroid.IsSymmExchangeSeq` via
`exchangePath`. -/
theorem IsExchangeSeq.isSymmExchangeSeq {seq : List (α × α)} (h : IsExchangeSeq M P₁ seq P₂) :
    M.IsSymmExchangeSeq P₁.1 P₁.2 P₂.1 P₂.2 (exchangePath P₁ seq) :=
  ⟨exchangePath_zero P₁ seq, h.exchangePath_last, fun i ↦ h.tracePair_step i.1 i.2⟩

private lemma exists_isExchangeSeq_of_isSymmExchangeSeq_aux :
    ∀ (q : ℕ) {Q₁ : Set α × Set α} (_ : IsBasisPair M Q₁)
      {P : Fin (q + 1) → Set α × Set α} (_ : M.IsSymmExchangeSeq Q₁.1 Q₁.2 P₂.1 P₂.2 P),
      ∃ seq : List (α × α), IsExchangeSeq M Q₁ seq P₂ ∧ seq.length = q
  | 0, Q₁, hQ₁, P, hP => by
      have h0 : P 0 = P (Fin.last 0) := rfl
      have hEq : Q₁ = P₂ := by
        rw [← Prod.eta Q₁, ← Prod.eta P₂, ← hP.head_eq, h0, hP.last_eq]
      subst hEq
      exact ⟨[], .nil hQ₁, rfl⟩
  | n + 1, Q₁, hQ₁, P, hP => by
      have hstep0 := hP.step 0
      change M.IsSymmExchangeStep (P 0).1 (P 0).2 (P (Fin.succ 0)).1 (P (Fin.succ 0)).2 at hstep0
      rw [hP.head_eq, Prod.eta Q₁] at hstep0
      obtain ⟨e, f, hf, hsucc⟩ := isSymmExchangeStep_iff_exists_isFeasibleExchange.mp hstep0
      let Q' : Set α × Set α := symmExchange Q₁ e f
      have hQ' : IsBasisPair M Q' := hf.isBasisPair_symmExchange hQ₁
      have hP' : M.IsSymmExchangeSeq Q'.1 Q'.2 P₂.1 P₂.2 (fun k : Fin (n + 1) ↦ P k.succ) := by
        refine ⟨?_, ?_, fun j ↦ hP.step j.succ⟩
        · dsimp only
          rw [hsucc]
        · dsimp only
          have hlast : (Fin.last n).succ = Fin.last (n + 1) := by ext; simp
          rw [hlast, hP.last_eq]
      obtain ⟨rest, hrest, hlen⟩ := exists_isExchangeSeq_of_isSymmExchangeSeq_aux n hQ' hP'
      exact ⟨(e, f) :: rest, .cons hQ₁ hf hrest, by simp [hlen]⟩

/-- From a disjoint basis pair `P₁`, a length-`q` `IsExchangeSeq` to `P₂` exists iff a length-`q`
`Matroid.IsSymmExchangeSeq` from `P₁` to `P₂` exists. -/
theorem exists_isExchangeSeq_length_iff_exists_isSymmExchangeSeq {q : ℕ}
    (hP₁ : IsBasisPair M P₁) :
    (∃ seq, IsExchangeSeq M P₁ seq P₂ ∧ seq.length = q) ↔
      ∃ P : Fin (q + 1) → Set α × Set α, M.IsSymmExchangeSeq P₁.1 P₁.2 P₂.1 P₂.2 P := by
  constructor
  · rintro ⟨seq, hseq, rfl⟩
    exact ⟨exchangePath P₁ seq, hseq.isSymmExchangeSeq⟩
  · rintro ⟨P, hP⟩
    exact exists_isExchangeSeq_of_isSymmExchangeSeq_aux q hP₁ hP

/-- From a disjoint basis pair `P₁`, an exchange sequence `IsExchangeSeq` to `P₂` exists iff a
`Matroid.IsSymmExchangeSeq` from `P₁` to `P₂` exists. -/
theorem exists_isExchangeSeq_iff_exists_isSymmExchangeSeq (hP₁ : IsBasisPair M P₁) :
    (∃ seq, IsExchangeSeq M P₁ seq P₂) ↔
      ∃ (q : ℕ) (P : Fin (q + 1) → Set α × Set α),
        M.IsSymmExchangeSeq P₁.1 P₁.2 P₂.1 P₂.2 P := by
  constructor
  · rintro ⟨seq, hseq⟩
    exact ⟨seq.length, exchangePath P₁ seq, hseq.isSymmExchangeSeq⟩
  · rintro ⟨q, P, hP⟩
    obtain ⟨seq, hseq, _⟩ := exists_isExchangeSeq_of_isSymmExchangeSeq_aux q hP₁ hP
    exact ⟨seq, hseq⟩

end SequenceBridge

/-! ### 2. Per-matroid and global bridges for Gabow, White, and Hamidoune conjectures -/

section ConjectureBridges

universe u

variable {α : Type*}

/-- On every matroid `M`, `Matroid.GabowConjectureOn M` is equivalent to
`M.RankFinite → GabowConjecture M`. -/
theorem gabowConjectureOn_iff_gabowConjecture (M : _root_.Matroid α) :
    M.GabowConjectureOn ↔ (M.RankFinite → GabowConjecture M) := by
  refine ⟨fun h hfin R B hRB ↦ ?_, fun h hfin R B hR hB hdj ↦ ?_⟩
  · obtain ⟨P, hP⟩ := h hfin R B hRB.isBase_fst hRB.isBase_snd hRB.disjoint
    exact (exists_isExchangeSeq_length_iff_exists_isSymmExchangeSeq hRB).mpr ⟨P, hP⟩
  · have hRB : IsBasisPair M (R, B) := ⟨hR, hB, hdj⟩
    exact (exists_isExchangeSeq_length_iff_exists_isSymmExchangeSeq hRB).mp (h hfin R B hRB)

/-- `Matroid.WhiteConjectureOn M` implies `WhiteConjecture M` on any finite-rank matroid `M`. -/
theorem whiteConjecture_of_whiteConjectureOn {M : _root_.Matroid α} [M.RankFinite]
    (h : M.WhiteConjectureOn) : WhiteConjecture M := by
  intro P₁ P₂ hP₁ hP₂
  refine ⟨AreEquivalent.areCompatible, fun hc ↦ ?_⟩
  have hcomp : M.CompatibleBasePairs P₁.1 P₁.2 P₂.1 P₂.2 :=
    ⟨hP₁.isBase_fst, hP₁.isBase_snd, hP₂.isBase_fst, hP₂.isBase_snd,
      hP₁.disjoint.inter_eq.trans hP₂.disjoint.inter_eq.symm, hc⟩
  obtain ⟨q, P, hP⟩ := h ‹M.RankFinite› P₁.1 P₁.2 P₂.1 P₂.2 hcomp
  exact areEquivalent_iff_exists_isExchangeSeq.mpr
    ((exists_isExchangeSeq_iff_exists_isSymmExchangeSeq hP₁).mpr ⟨q, P, hP⟩)

/-- `Matroid.HamidouneConjectureOn M` implies `HamidouneConjecture M` on any finite-rank matroid
`M`. -/
theorem hamidouneConjecture_of_hamidouneConjectureOn {M : _root_.Matroid α} [M.RankFinite]
    (h : M.HamidouneConjectureOn) : HamidouneConjecture M := by
  intro P₁ P₂ hP₁ hP₂ hc
  have hcomp : M.CompatibleBasePairs P₁.1 P₁.2 P₂.1 P₂.2 :=
    ⟨hP₁.isBase_fst, hP₁.isBase_snd, hP₂.isBase_fst, hP₂.isBase_snd,
      hP₁.disjoint.inter_eq.trans hP₂.disjoint.inter_eq.symm, hc⟩
  obtain ⟨q, hq, P, hP⟩ := h ‹M.RankFinite› P₁.1 P₁.2 P₂.1 P₂.2 hcomp
  obtain ⟨seq, hseq, hlen⟩ :=
    (exists_isExchangeSeq_length_iff_exists_isSymmExchangeSeq hP₁).mpr ⟨P, hP⟩
  exact (exchangeDist_le_of_isExchangeSeq hseq).trans (by exact_mod_cast hlen ▸ hq)

private lemma diff_union_inter_eq {X Y : Set α} (h : Y ⊆ X) : (X \ Y) ∪ Y = X :=
  sdiff_union_of_subset h

private lemma compatibleBasePairs_contract_inter {M : _root_.Matroid α} {A B A' B' : Set α}
    (hcomp : M.CompatibleBasePairs A B A' B') :
    let I := A ∩ B
    M.Indep I ∧
      IsBasisPair (M ／ I) (A \ I, B \ I) ∧
      IsBasisPair (M ／ I) (A' \ I, B' \ I) ∧
      AreCompatible (A \ I, B \ I) (A' \ I, B' \ I) := by
  obtain ⟨hA, hB, hA', hB', hinter, hunion⟩ := hcomp
  let I := A ∩ B
  have hI : M.Indep I := hA.indep.subset inter_subset_left
  have hIA : I ⊆ A := inter_subset_left
  have hIB : I ⊆ B := inter_subset_right
  have hIA' : I ⊆ A' := by dsimp only [I]; rw [hinter]; exact inter_subset_left
  have hIB' : I ⊆ B' := by dsimp only [I]; rw [hinter]; exact inter_subset_right
  have hcA : (M ／ I).IsBase (A \ I) :=
    hI.contract_isBase_iff.mpr ⟨by rwa [diff_union_inter_eq hIA], disjoint_sdiff_left⟩
  have hcB : (M ／ I).IsBase (B \ I) :=
    hI.contract_isBase_iff.mpr ⟨by rwa [diff_union_inter_eq hIB], disjoint_sdiff_left⟩
  have hcA' : (M ／ I).IsBase (A' \ I) :=
    hI.contract_isBase_iff.mpr ⟨by rwa [diff_union_inter_eq hIA'], disjoint_sdiff_left⟩
  have hcB' : (M ／ I).IsBase (B' \ I) :=
    hI.contract_isBase_iff.mpr ⟨by rwa [diff_union_inter_eq hIB'], disjoint_sdiff_left⟩
  have hdj₁ : Disjoint (A \ I) (B \ I) :=
    disjoint_left.mpr fun x ⟨hxA, hxn⟩ ⟨hxB, _⟩ ↦ hxn ⟨hxA, hxB⟩
  have hdj₂ : Disjoint (A' \ I) (B' \ I) :=
    disjoint_left.mpr fun x ⟨hxA', hxn⟩ ⟨hxB', _⟩ ↦
      hxn (by dsimp only [I]; rw [hinter]; exact ⟨hxA', hxB'⟩)
  have hc : AreCompatible (A \ I, B \ I) (A' \ I, B' \ I) := by
    change (A \ I) ∪ (B \ I) = (A' \ I) ∪ (B' \ I)
    rw [← union_sdiff_distrib, ← union_sdiff_distrib, hunion]
  exact ⟨hI, ⟨hcA, hcB, hdj₁⟩, ⟨hcA', hcB', hdj₂⟩, hc⟩

private lemma isExchangeSeq_contract_lift {M : _root_.Matroid α} {I : Set α} (hI : M.Indep I)
    {Q₁ Q₂ : Set α × Set α} {seq : List (α × α)} (hseq : IsExchangeSeq (M ／ I) Q₁ seq Q₂) :
    ∃ P : Fin (seq.length + 1) → Set α × Set α,
      M.IsSymmExchangeSeq (Q₁.1 ∪ I) (Q₁.2 ∪ I) (Q₂.1 ∪ I) (Q₂.2 ∪ I) P := by
  have hPseq := hseq.isSymmExchangeSeq
  have hQ₁ := hseq.isBasisPair_left
  let P : Fin (seq.length + 1) → Set α × Set α :=
    fun k ↦ ((exchangePath Q₁ seq k).1 ∪ I, (exchangePath Q₁ seq k).2 ∪ I)
  refine ⟨P, ?_, ?_, fun i ↦ ?_⟩
  · simp [P]
  · simp [P, hseq.exchangePath_last]
  · have hstep := hPseq.step i
    obtain ⟨e, he, f, hf, hR'1, hR'2, hb1, hb2⟩ := hstep
    have hbR := hPseq.isBase_apply hQ₁.isBase_fst hQ₁.isBase_snd i.castSucc
    have hdjR1 : Disjoint (exchangePath Q₁ seq i.castSucc).1 I :=
      (hI.contract_isBase_iff.mp hbR.1).2
    have hdjR2 : Disjoint (exchangePath Q₁ seq i.castSucc).2 I :=
      (hI.contract_isBase_iff.mp hbR.2).2
    have heI : e ∉ I := hdjR1.notMem_of_mem_left he.1
    have hfI : f ∉ I := hdjR2.notMem_of_mem_left hf.1
    have hef : e ≠ f := fun heq ↦ hf.2 (heq ▸ he.1)
    have hB1' : M.IsBase ((exchangePath Q₁ seq i.succ).1 ∪ I) :=
      (hI.contract_isBase_iff.mp hb1).1
    have hB2' : M.IsBase ((exchangePath Q₁ seq i.succ).2 ∪ I) :=
      (hI.contract_isBase_iff.mp hb2).1
    refine ⟨e, ⟨Or.inl he.1, fun h ↦ h.elim he.2 heI⟩,
      f, ⟨Or.inl hf.1, fun h ↦ h.elim hf.2 hfI⟩, ?_, ?_, hB1', hB2'⟩
    · ext x
      by_cases hxe : x = e <;> by_cases hxf : x = f <;>
        simp [P, hR'1, hxe, hxf, heI, hfI, hef]
    · ext x
      by_cases hxe : x = e <;> by_cases hxf : x = f <;>
        simp [P, hR'2, hxe, hxf, heI, hfI, hef, hef.symm]

/-- Global equivalence in universe `u` for Gabow's conjecture. -/
theorem matroid_gabowConjecture_iff :
    _root_.Matroid.GabowConjecture.{u} ↔
      ∀ (α : Type u) (M : _root_.Matroid α), M.RankFinite → GabowConjecture M :=
  ⟨fun h α M ↦ (gabowConjectureOn_iff_gabowConjecture M).mp (h α M),
    fun h α M ↦ (gabowConjectureOn_iff_gabowConjecture M).mpr (h α M)⟩

/-- Global equivalence in universe `u` for White's conjecture, via contraction of `A ∩ B`. -/
theorem matroid_whiteConjecture_iff :
    _root_.Matroid.WhiteConjecture.{u} ↔
      ∀ (α : Type u) (M : _root_.Matroid α), M.RankFinite → WhiteConjecture M := by
  refine ⟨fun h α M _ ↦ whiteConjecture_of_whiteConjectureOn (h α M),
    fun h α M hfin A B A' B' hcomp ↦ ?_⟩
  obtain ⟨hI, hP₁, hP₂, hc⟩ := compatibleBasePairs_contract_inter hcomp
  obtain ⟨seq, hseq⟩ := areEquivalent_iff_exists_isExchangeSeq.mp
    ((h α (M ／ (A ∩ B)) (@_root_.Matroid.contract_rankFinite _ _ _ hfin) _ _ hP₁ hP₂).mpr hc)
  obtain ⟨P, hP⟩ := isExchangeSeq_contract_lift hI hseq
  have hA : (A \ (A ∩ B)) ∪ (A ∩ B) = A := diff_union_inter_eq inter_subset_left
  have hB : (B \ (A ∩ B)) ∪ (A ∩ B) = B := diff_union_inter_eq inter_subset_right
  have hA' : (A' \ (A ∩ B)) ∪ (A ∩ B) = A' :=
    diff_union_inter_eq (by rw [hcomp.2.2.2.2.1]; exact inter_subset_left)
  have hB' : (B' \ (A ∩ B)) ∪ (A ∩ B) = B' :=
    diff_union_inter_eq (by rw [hcomp.2.2.2.2.1]; exact inter_subset_right)
  rw [hA, hB, hA', hB'] at hP
  exact ⟨seq.length, P, hP⟩

/-- Global equivalence in universe `u` for Hamidoune's conjecture, via contraction of `A ∩ B`. -/
theorem matroid_hamidouneConjecture_iff :
    _root_.Matroid.HamidouneConjecture.{u} ↔
      ∀ (α : Type u) (M : _root_.Matroid α), M.RankFinite → HamidouneConjecture M := by
  refine ⟨fun h α M _ ↦ hamidouneConjecture_of_hamidouneConjectureOn (h α M),
    fun h α M hfin A B A' B' hcomp ↦ ?_⟩
  obtain ⟨hI, hP₁, hP₂, hc⟩ := compatibleBasePairs_contract_inter hcomp
  have hcfin : (M ／ (A ∩ B)).RankFinite := @_root_.Matroid.contract_rankFinite _ _ _ hfin
  have hdist := h α (M ／ (A ∩ B)) hcfin _ _ hP₁ hP₂ hc
  obtain ⟨seq, hseq, hlen⟩ := exists_isExchangeSeq_length_eq_exchangeDist
    (hdist.trans_lt (ENat.natCast_lt_top (M ／ (A ∩ B)).rank))
  have hlen_le : seq.length ≤ (M ／ (A ∩ B)).rank := by
    exact_mod_cast hlen ▸ hdist
  have hrk_le : (M ／ (A ∩ B)).rank ≤ M.rank := by
    rw [← hP₁.ncard_fst, ← hcomp.1.ncard_eq_rank]
    exact ncard_le_ncard sdiff_subset hcomp.1.finite
  obtain ⟨P, hP⟩ := isExchangeSeq_contract_lift hI hseq
  have hA : (A \ (A ∩ B)) ∪ (A ∩ B) = A := diff_union_inter_eq inter_subset_left
  have hB : (B \ (A ∩ B)) ∪ (A ∩ B) = B := diff_union_inter_eq inter_subset_right
  have hA' : (A' \ (A ∩ B)) ∪ (A ∩ B) = A' :=
    diff_union_inter_eq (by rw [hcomp.2.2.2.2.1]; exact inter_subset_left)
  have hB' : (B' \ (A ∩ B)) ∪ (A ∩ B) = B' :=
    diff_union_inter_eq (by rw [hcomp.2.2.2.2.1]; exact inter_subset_right)
  rw [hA, hB, hA', hB'] at hP
  exact ⟨seq.length, hlen_le.trans hrk_le, P, hP⟩

end ConjectureBridges

/-! ### 3. `Matroid.GabowConjectureOn` consequences for the paper's matroid classes -/

section GabowInstances

variable {α : Type*} {V : Type*}

/-- Strongly base-orderable matroids satisfy `Matroid.GabowConjectureOn`. -/
theorem IsStronglyBaseOrderable.matroid_gabowConjectureOn {M : _root_.Matroid α}
    (hM : M.IsStronglyBaseOrderable) : M.GabowConjectureOn :=
  (gabowConjectureOn_iff_gabowConjecture M).mpr fun hfin ↦
    @IsStronglyBaseOrderable.gabowConjecture _ _ hfin hM

/-- Split matroids satisfy `Matroid.GabowConjectureOn`. -/
theorem IsSplitMatroid.matroid_gabowConjectureOn {M : _root_.Matroid α} (hM : IsSplitMatroid M) :
    M.GabowConjectureOn :=
  (gabowConjectureOn_iff_gabowConjecture M).mpr fun _ ↦ hM.gabowConjecture

/-- Finite paving matroids satisfy `Matroid.GabowConjectureOn`. -/
theorem Matroid.IsPaving.matroid_gabowConjectureOn {M : _root_.Matroid α} [M.Finite]
    (hP : M.IsPaving) : M.GabowConjectureOn :=
  (gabowConjectureOn_iff_gabowConjecture M).mpr fun _ ↦ Matroid.IsPaving.gabowConjecture hP

/-- The graphic matroid of every wheel graph satisfies `Matroid.GabowConjectureOn`. -/
theorem gabowConjectureOn_graphicMatroid_of_isWheel {G : SimpleGraph V} (hG : G.IsWheel) :
    G.graphicMatroid.GabowConjectureOn :=
  (gabowConjectureOn_iff_gabowConjecture G.graphicMatroid).mpr fun _ ↦
    gabowConjecture_graphicMatroid_of_isWheel hG

/-- Every canonical wheel matroid `wheelMatroid m` (`3 ≤ m`) satisfies `Matroid.GabowConjectureOn`.
-/
theorem gabowConjectureOn_wheelMatroid {m : ℕ} (hm : 3 ≤ m) :
    (wheelMatroid m).GabowConjectureOn :=
  (gabowConjectureOn_iff_gabowConjecture (wheelMatroid m)).mpr fun _ ↦
    gabowConjecture_wheelMatroid hm

/-- Every spike matroid satisfies `Matroid.GabowConjectureOn`. -/
theorem IsSpike.matroid_gabowConjectureOn {M : _root_.Matroid α} (hM : IsSpike M) :
    M.GabowConjectureOn :=
  (gabowConjectureOn_iff_gabowConjecture M).mpr fun _ ↦ hM.gabowConjecture

end GabowInstances

end Papers.arxiv_2211_12750
