module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Ikenmeyer, Igor Pak, Greta
   Panova, "Positivity of the Symmetric Group Characters Is as Hard as the Polynomial Time
   Hierarchy", arXiv:2207.05423, https://arxiv.org/abs/2207.05423, DOI:
   https://doi.org/10.1093/imrn/rnad273. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_05423.CharEncoding
public import Papers.arxiv_2207_05423.ModifiedSetPartition
public import PaperLib.Computability.CountingComplexity.CountingProblems

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.CountingComplexity.ParsimoniousCookLevin
import all Papers.arxiv_2207_05423.CharEncoding

/-!
# Polynomial-Time Character-Difference Reduction and `C_=P`/`PP` Hardness

Formalizes the polynomial-time computability of the full character-difference reduction pipeline
from `#3DM` (and `#P`/`GapP`) to symmetric group character inputs in unary and binary, together
with the resulting `C_=P`-hardness and `PP`-hardness of character vanishing and nonnegativity and
the parsimonious reduction from `#SetPartition` to unary character computation of Ikenmeyer, Pak,
and Panova (`arXiv:2207.05423`).

## Main declarations

* **Bridge from `Computability.ThreeDMHypergraph` to `MatchingGadgets`**:
  `threeDMInstance_covers_iff`, `countThreeDM_eq_countThreeDMatching`.
* **Composed character inputs**: `joinCharPartitionInput`, `joinCharPermInput`,
  `charPartitionVal_joinCharPartitionInput`, `charPermVal_joinCharPermInput`.
* **Polynomial-time computability of the character-difference reduction**:
  `computableInPolyTime_joinCharPartitionInput_unary`,
  `computableInPolyTime_joinCharPartitionInput_binary`,
  `computableInPolyTime_joinCharPermInput_unary`.
* **General `GapP` reduction and hardness**: `exists_gapP_to_charPartition_reduction`,
  `charZeroPermLang_isCeqPHard_unary`, `charZeroPartitionLang_isCeqPHard_unary`,
  `charZeroPartitionLang_isCeqPHard_binary`, `charNonnegPermLang_isPPHard_unary`,
  `charNonnegPartitionLang_isPPHard_unary`, `charNonnegPartitionLang_isPPHard_binary`
  (and their universal cross-encoding counterparts).
* **Parsimonious `#SetPartition → ComputeCharUnary` (`main.tex:1080-1087`)**:
  `SetPartitionInput`, `encodeSetPartitionUnary`, `encodeSetPartitionUnary_injective`,
  `setPartitionCount`, `setPartitionToCharInput`, `charPartitionVal_setPartitionToCharInput`,
  `computableInPolyTime_setPartitionToCharInput`, `setPartition_parsimoniousReducible_charUnary`.

## Source correspondence

* Section 4.5 (`main.tex:923-948`): polynomial-time reduction from pairs of `#3DM` instances to
  unary/binary `CharPartitionInput` and unary `CharPermInput`.
* Sections 5.1–5.2 (`main.tex:965-1031`): `GapP` reduction and `C_=P`-hardness / `PP`-hardness for
  `charZero*` and `charNonneg*`.
* Section 5.3 (`main.tex:1080-1087`): parsimonious reduction from `#SetPartition` to
  `ComputeCharUnary`.
-/

public section

namespace Papers.arxiv_2207_05423

open Computability Finset

/-! ### Section 1: Bridge Between `ThreeDMHypergraph` and `MatchingGadgets` -/

section ThreeDMBridge

/-- Covering of `E : Computability.ThreeDMHypergraph` coincides with `CoversThreeD E.edges`. -/
theorem threeDMInstance_covers_iff (E : Computability.ThreeDMHypergraph) :
    E.Covers ↔ CoversThreeD E.edges := by
  rw [Computability.ThreeDMHypergraph.covers_iff, coversThreeD_def]

/-- The `#3DM` count `Computability.countThreeDM E` equals `countThreeDMatching E.edges`. -/
theorem countThreeDM_eq_countThreeDMatching (E : Computability.ThreeDMHypergraph) :
    Computability.countThreeDM E = countThreeDMatching E.edges := by
  rw [Computability.countThreeDM_def, countThreeDMatching_def]
  congr 1

end ThreeDMBridge

/-! ### Section 2: `joinCharPartitionInput` and `joinCharPermInput` -/

section JoinInputs

/-- Map a pair of `#3DM` instances `(E₁, E₂)` to the `CharPartitionInput` produced by
`joinCharLists E₁.edges E₂.edges` when `(1 ≤ E₁.k ∨ 1 ≤ E₂.k) ∧ CoversThreeD E₁.edges`, and to
the empty partition input otherwise. -/
def joinCharPartitionInput (E₁ E₂ : Computability.ThreeDMHypergraph) : CharPartitionInput :=
  if h : (1 ≤ E₁.k ∨ 1 ≤ E₂.k) ∧ CoversThreeD E₁.edges then
    let res := joinCharLists E₁.edges E₂.edges
    ⟨res.1.sum,
      partitionOfPosList res.1 (joinCharLists_fst_pos h.1 E₁.edges E₂.edges h.2),
      (joinCharLists_sum_eq h.1 E₁.edges E₂.edges h.2) ▸
        partitionOfPosList res.2 (joinCharLists_snd_pos h.1 E₁.edges E₂.edges h.2)⟩
  else
    ⟨0, partitionOfPosList [] (by decide), partitionOfPosList [] (by decide)⟩

/-- Permutation-form character input corresponding to `joinCharPartitionInput E₁ E₂`. -/
def joinCharPermInput (E₁ E₂ : Computability.ThreeDMHypergraph) : CharPermInput :=
  toPermInput (joinCharPartitionInput E₁ E₂)

/-- Character-difference evaluation of `joinCharPartitionInput E₁ E₂` when `1 ≤ E₁.k ∨ 1 ≤ E₂.k`
and `E₁.Covers`. -/
theorem charPartitionVal_joinCharPartitionInput {E₁ E₂ : Computability.ThreeDMHypergraph}
    (hk : 1 ≤ E₁.k ∨ 1 ≤ E₂.k) (hcov : E₁.Covers) :
    charPartitionVal (joinCharPartitionInput E₁ E₂) =
      (deltaFactor (joinHypergraph E₁.edges E₂.edges) : ℤ) *
        ((Computability.countThreeDM E₁ : ℤ) - (Computability.countThreeDM E₂ : ℤ)) := by
  have hcov' : CoversThreeD E₁.edges := (threeDMInstance_covers_iff E₁).mp hcov
  have hcond : (1 ≤ E₁.k ∨ 1 ≤ E₂.k) ∧ CoversThreeD E₁.edges := ⟨hk, hcov'⟩
  change TauCeti.spechtCharValue (joinCharPartitionInput E₁ E₂).lam
    (joinCharPartitionInput E₁ E₂).mu = _
  dsimp only [joinCharPartitionInput]
  rw [dite_eq_left hcond, spechtCharValue_joinCharLists hk E₁.edges E₂.edges hcov',
    countThreeDM_eq_countThreeDMatching E₁, countThreeDM_eq_countThreeDMatching E₂]

/-- Character-difference evaluation of `joinCharPermInput E₁ E₂` when `1 ≤ E₁.k ∨ 1 ≤ E₂.k` and
`E₁.Covers`. -/
theorem charPermVal_joinCharPermInput {E₁ E₂ : Computability.ThreeDMHypergraph}
    (hk : 1 ≤ E₁.k ∨ 1 ≤ E₂.k) (hcov : E₁.Covers) :
    charPermVal (joinCharPermInput E₁ E₂) =
      (deltaFactor (joinHypergraph E₁.edges E₂.edges) : ℤ) *
        ((Computability.countThreeDM E₁ : ℤ) - (Computability.countThreeDM E₂ : ℤ)) :=
  (charPermVal_toPermInput _).trans (charPartitionVal_joinCharPartitionInput hk hcov)

end JoinInputs

/-! ### Section 3: Polynomial-Time Combinators and Unary Rank-Sort -/

section PolyTimeHelpers

private abbrev BoolList : List Bool → List Bool := id

private lemma finRange_map_val (n : ℕ) : (List.finRange n).map Fin.val = List.range n :=
  List.ext_getElem (by simp) fun i hi _ ↦ by simp

section Comb
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private abbrev PTime := @ComputableInPolyTime
private lemma pfst [Finite αΓ] [Finite βΓ] : PTime (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] : PTime (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (ea : α → List αΓ) (eb : β → List βΓ) (b : β) :
    PTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma padd {f g : α → ℕ} (hf : PTime ea unaryUnit f) (hg : PTime ea unaryUnit g) :
    PTime ea unaryUnit (fun x ↦ f x + g x) := (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma pmul {f g : α → ℕ} (hf : PTime ea unaryUnit f) (hg : PTime ea unaryUnit g) :
    PTime ea unaryUnit (fun x ↦ f x * g x) := (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma psub {f g : α → ℕ} (hf : PTime ea unaryUnit f) (hg : PTime ea unaryUnit g) :
    PTime ea unaryUnit (fun x ↦ f x - g x) := (hf.prodMk hg).comp computableInPolyTime_sub_unary
private lemma pdiv {f g : α → ℕ} (hf : PTime ea unaryUnit f) (hg : PTime ea unaryUnit g) :
    PTime ea unaryUnit (fun x ↦ f x / g x) := (hf.prodMk hg).comp computableInPolyTime_div_unary
private lemma pmod {f g : α → ℕ} (hf : PTime ea unaryUnit f) (hg : PTime ea unaryUnit g) :
    PTime ea unaryUnit (fun x ↦ f x % g x) := (hf.prodMk hg).comp computableInPolyTime_mod_unary
private lemma ple {f g : α → ℕ} (hf : PTime ea unaryUnit f) (hg : PTime ea unaryUnit g) :
    PTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary
private lemma plt {f g : α → ℕ} (hf : PTime ea unaryUnit f) (hg : PTime ea unaryUnit g) :
    PTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma peq {f g : α → ℕ} (hf : PTime ea unaryUnit f) (hg : PTime ea unaryUnit g) :
    PTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma pmax {f g : α → ℕ} (hf : PTime ea unaryUnit f) (hg : PTime ea unaryUnit g) :
    PTime ea unaryUnit (fun x ↦ max (f x) (g x)) :=
  (ComputableInPolyTime.ite (ple hf hg) hg hf).of_eq fun x ↦ by
    by_cases h : f x ≤ g x <;> simp [h, max_eq_left (Nat.le_of_not_le _)]
private lemma ppow [Finite αΓ] {f : α → ℕ} (hf : PTime ea unaryUnit f) :
    ∀ k : ℕ, PTime ea unaryUnit (fun x ↦ (f x) ^ k)
  | 0 => (pconst ea unaryUnit 1).of_eq fun _ ↦ rfl
  | k + 1 => (pmul (ppow hf k) hf).of_eq fun _ ↦ rfl
private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : PTime ea BoolList f)
    (hg : PTime ea unaryUnit g) : PTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
private lemma papp {f g : α → List Bool} (hf : PTime ea BoolList f) (hg : PTime ea BoolList g) :
    PTime ea BoolList (fun x ↦ f x ++ g x) := (hf.prodMk hg).comp computableInPolyTime_list_append
private lemma petok {f : α → ℕ} (hf : PTime ea unaryUnit f) :
    PTime ea BoolList (fun x ↦ encodeUnaryToken (f x)) :=
  hf.comp computableInPolyTime_encodeUnaryToken
private lemma pnthTok {f : α → List Bool} {g : α → ℕ} (hf : PTime ea BoolList f)
    (hg : PTime ea unaryUnit g) : PTime ea unaryUnit (fun x ↦ nthUnaryTok (f x) (g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_nthUnaryTok
private lemma pof_encode_eq {f : α → β} {g : α → List βΓ}
    (hg : PTime ea (id : List βΓ → List βΓ) g) (heq : ∀ x, eb (f x) = g x) : PTime ea eb f := by
  rcases computableInPolyTime_iff.mp hg with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ M with outputsFun := fun a ↦ by simpa [heq a] using M.outputsFun a }⟩
end Comb

private lemma encUnaryTok_eq_encodeUnaryToken : encUnaryTok = encodeUnaryToken :=
  funext fun _ ↦ (encodeUnaryToken_def _).symm
private lemma encUnaryList_eq_flatMap (xs : List ℕ) :
    encUnaryList xs = (xs.length :: xs).flatMap encodeUnaryToken := by
  change encUnaryTok xs.length ++ xs.flatMap encUnaryTok = _
  simp only [List.flatMap_cons, encUnaryTok_eq_encodeUnaryToken]
private lemma encodeCharPartitionUnary_eq (x : CharPartitionInput) :
    encodeCharPartitionUnary x =
      encUnaryList (partitionPartsList x.lam) ++ encUnaryList (partitionPartsList x.mu) := rfl
private lemma nthUnaryTok_encUnaryList_zero (xs : List ℕ) :
    nthUnaryTok (encUnaryList xs) 0 = xs.length := by
  rw [encUnaryList_eq_flatMap, nthUnaryTok_flatMap_encodeUnaryToken]; rfl
private lemma nthUnaryTok_encUnaryList_succ (xs : List ℕ) (i : ℕ) :
    nthUnaryTok (encUnaryList xs) (i + 1) = xs.getD i 0 := by
  rw [encUnaryList_eq_flatMap, nthUnaryTok_flatMap_encodeUnaryToken]; rfl
private def rankUnary (L : List Bool) (N i : ℕ) : ℕ :=
  ((List.range N).filter fun j ↦
    decide (nthUnaryTok L (i + 1) < nthUnaryTok L (j + 1)) ||
    (decide (nthUnaryTok L (j + 1) = nthUnaryTok L (i + 1)) && decide (j < i))).length
private def sortUnaryList (L : List Bool) : List Bool :=
  let N := nthUnaryTok L 0
  encodeUnaryToken N ++ (List.range N).flatMap fun r ↦ (List.range N).flatMap fun i ↦
    if decide (rankUnary L N i = r) then encodeUnaryToken (nthUnaryTok L (i + 1)) else []
private lemma computableInPolyTime_sortUnaryList : PTime BoolList BoolList sortUnaryList := by
  have hN : PTime BoolList unaryUnit (fun L ↦ nthUnaryTok L 0) :=
    pnthTok (computableInPolyTime_id BoolList) (pconst BoolList unaryUnit 0)
  let encLR := encodeProdList BoolList unaryUnit
  let encLRI := encodeProdList encLR unaryUnit; let encLRIJ := encodeProdList encLRI unaryUnit
  have hL3 : PTime encLRIJ BoolList (fun q : ((List Bool × ℕ) × ℕ) × ℕ ↦ q.1.1.1) :=
    (pfst.comp pfst).comp pfst
  have hi3 : PTime encLRIJ unaryUnit (fun q : ((List Bool × ℕ) × ℕ) × ℕ ↦ q.1.2) := pfst.comp psnd
  have hj3 : PTime encLRIJ unaryUnit (fun q : ((List Bool × ℕ) × ℕ) × ℕ ↦ q.2) := psnd
  have hvi3 := pnthTok hL3 (padd hi3 (pconst _ unaryUnit 1))
  have hvj3 := pnthTok hL3 (padd hj3 (pconst _ unaryUnit 1))
  have hrank : PTime encLRI unaryUnit
      (fun q : (List Bool × ℕ) × ℕ ↦ rankUnary q.1.1 (nthUnaryTok q.1.1 0) q.2) :=
    ((pfst.comp pfst).comp hN).count_lt ((plt hvi3 hvj3).or ((peq hvj3 hvi3).and (plt hj3 hi3)))
  have hcell := ComputableInPolyTime.ite (peq hrank (pfst.comp psnd))
    (petok (pnthTok (pfst.comp pfst) (padd psnd (pconst _ unaryUnit 1))))
    (pconst encLRI BoolList [])
  exact (papp (petok hN) (hN.build_flatMap_bool ((pfst.comp hN).build_flatMap_bool hcell))).of_eq
    fun _ ↦ rfl
private lemma list_range_filter_length_eq_card_fin (N : ℕ) (P : ℕ → Bool) :
    ((List.range N).filter P).length = (Finset.univ.filter fun j : Fin N ↦ P j.1 = true).card := by
  rw [← finRange_map_val N, List.filter_map, List.length_map,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange N).filter _)]
  congr 1; ext j; simp

private lemma list_range_flatMap_unique {γ : Type*} (N : ℕ) (k : Fin N) (v : List γ) :
    ((List.range N).flatMap fun i ↦ if i = k.1 then v else []) = v := by
  have h : ∀ m : ℕ, (List.range m).flatMap (fun i ↦ if i = k.1 then v else []) =
      if k.1 < m then v else [] := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.flatMap_append, ih, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      split_ifs <;> simp_all <;> omega
  rw [h N, ite_eq_left k.isLt]

private lemma sortUnaryList_encUnaryList (xs : List ℕ) :
    sortUnaryList (encUnaryList xs) = encUnaryList (xs.mergeSort (· ≥ ·)) := by
  let N := xs.length
  let ltIdx : Fin N → Fin N → Prop := fun j i ↦ xs[i] < xs[j] ∨ (xs[j] = xs[i] ∧ j.1 < i.1)
  have hirr : ∀ i, ¬ ltIdx i i := fun i h ↦ by dsimp only [ltIdx] at h; omega
  have htr : ∀ {a b c}, ltIdx a b → ltIdx b c → ltIdx a c := fun h1 h2 ↦ by
    dsimp only [ltIdx] at h1 h2 ⊢; omega
  have htri : ∀ {a b}, a ≠ b → ltIdx a b ∨ ltIdx b a := fun {a b} hne ↦ by
    have : a.1 ≠ b.1 := fun h ↦ hne (Fin.ext h); dsimp only [ltIdx]; omega
  let rCard (i : Fin N) : ℕ := (Finset.univ.filter fun j : Fin N ↦ ltIdx j i).card
  have hrLt : ∀ i : Fin N, rCard i < N := fun i ↦ by
    have hss : (Finset.univ.filter fun j : Fin N ↦ ltIdx j i) ⊂ Finset.univ :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h ↦ by
        have hmem : i ∈ Finset.univ.filter (fun j : Fin N ↦ ltIdx j i) := h.symm ▸ Finset.mem_univ i
        exact hirr i (Finset.mem_filter.mp hmem).2⟩
    simpa [rCard] using Finset.card_lt_card hss
  let rankFin : Fin N → Fin N := fun i ↦ ⟨rCard i, hrLt i⟩
  have hmono : ∀ {j i}, ltIdx j i → (rankFin j).1 < (rankFin i).1 := fun {j i} hji ↦ by
    have hsub : (Finset.univ.filter fun k : Fin N ↦ ltIdx k j) ⊆
        Finset.univ.filter fun k : Fin N ↦ ltIdx k i := fun k hk ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, htr (Finset.mem_filter.mp hk).2 hji⟩
    exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr
      ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji⟩,
        fun hj ↦ hirr j (Finset.mem_filter.mp hj).2⟩)
  have hinj : Function.Injective rankFin := fun a b hab ↦ by
    by_contra hne
    rcases htri hne with h | h
    · exact Nat.ne_of_lt (hmono h) (congrArg Fin.val hab)
    · exact Nat.ne_of_gt (hmono h) (congrArg Fin.val hab)
  let e : Fin N ≃ Fin N := Equiv.ofBijective rankFin
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, rfl⟩)
  have hrank_eq : ∀ i : Fin N, rankUnary (encUnaryList xs) N i.1 = (e i).1 := fun i ↦ by
    rw [rankUnary, list_range_filter_length_eq_card_fin]
    change (Finset.univ.filter fun j : Fin N ↦ _).card = rCard i
    congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, nthUnaryTok_encUnaryList_succ, List.getD_eq_getElem xs 0 i.isLt,
      List.getD_eq_getElem xs 0 j.isLt, Fin.getElem_fin, ltIdx]
  let ys : List ℕ := List.ofFn fun r : Fin N ↦ xs[e.symm r]
  have hsort_eq : sortUnaryList (encUnaryList xs) = encUnaryList ys := by
    rw [sortUnaryList, nthUnaryTok_encUnaryList_zero]
    conv_rhs => rw [encUnaryList_eq_flatMap, List.flatMap_cons]
    have hlen : ys.length = N := List.length_ofFn
    rw [hlen]; congr 1
    have hys_fm : ys.flatMap encodeUnaryToken =
        (List.finRange N).flatMap fun r ↦ encodeUnaryToken xs[e.symm r] := by
      have hof : ys = (List.finRange N).map fun r : Fin N ↦ xs[e.symm r] :=
        List.ext_getElem (by simp [ys]) fun i hi _ ↦ by simp [ys]
      rw [hof, List.flatMap_map]
    rw [hys_fm]; conv_lhs => arg 2; rw [← finRange_map_val N]
    rw [List.flatMap_map]
    refine List.flatMap_congr fun r _ ↦ ?_
    have hinner : (List.range N).flatMap (fun i ↦
        if decide (rankUnary (encUnaryList xs) N i = r.1) then
          encodeUnaryToken (nthUnaryTok (encUnaryList xs) (i + 1)) else []) =
        (List.range N).flatMap fun i ↦
          if i = (e.symm r).1 then encodeUnaryToken xs[e.symm r] else [] := by
      refine List.flatMap_congr fun i hi ↦ ?_
      have hilt : i < N := List.mem_range.mp hi
      have hr_iff : rankUnary (encUnaryList xs) N i = r.1 ↔ i = (e.symm r).1 := by
        rw [hrank_eq ⟨i, hilt⟩]
        exact ⟨fun h ↦ congrArg Fin.val (e.eq_symm_apply.mpr (Fin.ext h)), fun h ↦ by
          have hi' : (⟨i, hilt⟩ : Fin N) = e.symm r := Fin.ext h; rw [hi', e.apply_symm_apply]⟩
      by_cases h : i = (e.symm r).1
      · rw [ite_eq_left (decide_eq_true (hr_iff.mpr h)), ite_eq_left h,
          nthUnaryTok_encUnaryList_succ, List.getD_eq_getElem xs 0 hilt]
        congr 2
      · rw [ite_eq_right (by simp [hr_iff, h]), ite_eq_right h]
    exact hinner.trans (list_range_flatMap_unique N (e.symm r) _)
  have hperm : ys.Perm xs := by
    rw [List.perm_iff_count]; intro v
    have hcnt : ∀ (f : Fin N → ℕ),
        (List.ofFn f).count v = (Finset.univ.filter fun i : Fin N ↦ f i = v).card := fun f ↦ by
      have hof : List.ofFn f = (List.finRange N).map f :=
        List.ext_getElem (by simp) fun i hi _ ↦ by simp
      rw [hof, List.count_eq_length_filter, List.filter_map, List.length_map,
        ← List.toFinset_card_of_nodup ((List.nodup_finRange N).filter _)]
      congr 1; ext i
      simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
        Function.comp_def, beq_iff_eq, Finset.mem_filter, Finset.mem_univ]
    have hxs_ofFn : xs = List.ofFn fun i : Fin N ↦ xs[i] :=
      List.ext_getElem (by simp [N]) fun i hi _ ↦ by simp
    conv_rhs => rw [hxs_ofFn]
    rw [hcnt, hcnt]
    exact Finset.card_bij (fun r _ ↦ e.symm r)
      (fun r hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩)
      (fun _ _ _ _ h ↦ e.symm.injective h)
      (fun i hi ↦ ⟨e i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa using (Finset.mem_filter.mp hi).2⟩, e.symm_apply_apply i⟩)
  have hpw : ys.Pairwise (· ≥ ·) := by
    rw [List.pairwise_iff_getElem]; intro a b ha hb hab
    simp only [ys, List.length_ofFn] at ha hb
    simp only [ys, List.getElem_ofFn, ge_iff_le]
    by_contra hlt
    have hm := hmono (Or.inl (Nat.lt_of_not_ge hlt))
    change (e (e.symm ⟨b, hb⟩)).1 < (e (e.symm ⟨a, ha⟩)).1 at hm
    rw [e.apply_symm_apply, e.apply_symm_apply] at hm; exact Nat.not_lt_of_gt hab hm
  rw [hsort_eq, (hperm.trans (List.mergeSort_perm xs _).symm).eq_of_pairwise' hpw
    (mergeSort_ge_pairwise xs)]

end PolyTimeHelpers

/-! ### Section 4: Weight Closed Forms, `ThreeDM` Extractors, and Key-Indexed Join -/

section JoinPolyPrep

private def betaCoeffNat (j : ℕ) : ℕ := if j < 3 then 4 else 0
private def vertW (r i j c : ℕ) : ℕ :=
  (if j = 0 then r else if j = 1 then r ^ 2 else if j = 2 then r ^ 3 else r ^ 4) +
  (i + 1) * (if j = 0 then r ^ 6 else if j = 1 then r ^ 7 else if j = 2 then r ^ 8 else r ^ 9) +
  c * r ^ 10
private abbrev realW (r i j : ℕ) : ℕ := vertW r i j 3
private abbrev dumW (r i j : ℕ) : ℕ := vertW r i j (betaCoeffNat j)
private def keyCoord (u key j : ℕ) : ℕ :=
  if j = 0 then key / (u * u * u) % u else if j = 1 then key / (u * u) % u
  else if j = 2 then key / u % u else key % u
private def hyperedgeWeightNat (u r key : ℕ) : ℕ :=
  r ^ 5 + (u - (keyCoord u key 0 + 1)) * r ^ 6 + (u - (keyCoord u key 1 + 1)) * r ^ 7 +
    (u - (keyCoord u key 2 + 1)) * r ^ 8 + (u - (keyCoord u key 3 + 1)) * r ^ 9
private def binWeightNat (u r : ℕ) : ℕ :=
  r + r ^ 2 + r ^ 3 + r ^ 4 + r ^ 5 + u * (r ^ 6 + r ^ 7 + r ^ 8 + r ^ 9) + 12 * r ^ 10
private lemma fin10_sum_expand (f : Fin 10 → ℕ) :
    ∑ k : Fin 10, f k = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + f 9)))))))) = _; omega
private lemma realVertexWeight_eq_realW (u r : ℕ) (i : Fin u) (j : Fin 4) :
    realVertexWeight u r i j = realW r i.1 j.1 := by
  rw [realVertexWeight_def, radixPack_def, fin10_sum_expand]
  fin_cases j <;> simp [realVertexVec_def, vertW]
private lemma dummyVertexWeight_eq_dumW (u r : ℕ) (i : Fin u) (j : Fin 4) :
    dummyVertexWeight u r i j = dumW r i.1 j.1 := by
  rw [dummyVertexWeight_def, radixPack_def, fin10_sum_expand]
  fin_cases j <;> simp [dummyVertexVec_def, vertW, betaCoeffNat]
private lemma keyCoord_lt {u : ℕ} (hu : 0 < u) (key j : ℕ) : keyCoord u key j < u := by
  unfold keyCoord; split_ifs <;> exact Nat.mod_lt _ hu
private lemma keyCoord_fourTupleKey {u : ℕ} (e : Fin u × Fin u × Fin u × Fin u) :
    keyCoord u (fourTupleKey u e) 0 = e.1.1 ∧ keyCoord u (fourTupleKey u e) 1 = e.2.1.1 ∧
    keyCoord u (fourTupleKey u e) 2 = e.2.2.1.1 ∧ keyCoord u (fourTupleKey u e) 3 = e.2.2.2.1 := by
  rcases e with ⟨w, x, y, z⟩
  have hu : 0 < u := Nat.pos_of_ne_zero fun h ↦ by subst h; exact Fin.elim0 w
  set k := fourTupleKey u (w, x, y, z)
  have hkdef : k = ((w.1 * u + x.1) * u + y.1) * u + z.1 := fourTupleKey_def u (w, x, y, z)
  have hd1 : k / u = (w.1 * u + x.1) * u + y.1 := by
    rw [hkdef, Nat.mul_comm _ u, Nat.mul_add_div hu, Nat.div_eq_of_lt z.isLt, add_zero]
  have hd2 : k / (u * u) = w.1 * u + x.1 := by
    rw [← Nat.div_div_eq_div_mul, hd1, Nat.mul_comm _ u, Nat.mul_add_div hu,
      Nat.div_eq_of_lt y.isLt, add_zero]
  have hd3 : k / (u * u * u) = w.1 := by
    rw [← Nat.div_div_eq_div_mul, hd2, Nat.mul_comm _ u, Nat.mul_add_div hu,
      Nat.div_eq_of_lt x.isLt, add_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [keyCoord, ↓reduceIte, hd3, Nat.mod_eq_of_lt w.isLt]
  · simp only [keyCoord, Nat.one_ne_zero, ↓reduceIte, hd2, Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt x.isLt]
  · simp only [keyCoord, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte, hd1,
      Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt y.isLt]
  · simp only [keyCoord, show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega,
      show (3 : ℕ) ≠ 2 by omega, ↓reduceIte, hkdef, Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt z.isLt]
private lemma hyperedgeWeight_eq_nat (u r : ℕ) (e : Fin u × Fin u × Fin u × Fin u) :
    hyperedgeWeight u r e = hyperedgeWeightNat u r (fourTupleKey u e) := by
  have hc := keyCoord_fourTupleKey e
  rw [hyperedgeWeight_def, radixPack_def, fin10_sum_expand]
  simp [hyperedgeVec_def, hyperedgeWeightNat, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2]
private lemma binWeight_eq_nat (u r : ℕ) : binWeight u r = binWeightNat u r := by
  rw [binWeight_def, radixPack_def, fin10_sum_expand]; simp [binVec_def, binWeightNat]; ring
private lemma realVertexWeight_add_one_le_binWeight {u r : ℕ} (hr : 1 ≤ r)
    (i : Fin u) (j : Fin 4) : realVertexWeight u r i j + 1 ≤ binWeight u r := by
  rw [realVertexWeight_def, binWeight_def, radixPack_def, radixPack_def,
    fin10_sum_expand, fin10_sum_expand]
  have h10 : 1 ≤ r ^ 10 := Nat.one_le_pow 10 r hr
  have hir6 : (i.1 + 1) * r ^ 6 ≤ u * r ^ 6 := Nat.mul_le_mul_right _ i.isLt
  have hir7 : (i.1 + 1) * r ^ 7 ≤ u * r ^ 7 := Nat.mul_le_mul_right _ i.isLt
  have hir8 : (i.1 + 1) * r ^ 8 ≤ u * r ^ 8 := Nat.mul_le_mul_right _ i.isLt
  have hir9 : (i.1 + 1) * r ^ 9 ≤ u * r ^ 9 := Nat.mul_le_mul_right _ i.isLt
  fin_cases j <;> simp [realVertexVec_def, binVec_def] <;> omega
private lemma dummyVertexWeight_le_binWeight {u r : ℕ} (i : Fin u) (j : Fin 4) :
    dummyVertexWeight u r i j ≤ binWeight u r := by
  rw [dummyVertexWeight_def, binWeight_def, radixPack_def, radixPack_def]
  refine Finset.sum_le_sum fun k _ ↦ Nat.mul_le_mul_right _ ?_
  rw [dummyVertexVec_def, binVec_def]
  have hb : betaCoeff j ≤ 4 := by fin_cases j <;> decide
  have hi : i.1 + 1 ≤ u := i.isLt; split_ifs <;> omega
private lemma hyperedgeWeight_le_binWeight {u r : ℕ} (e : Fin u × Fin u × Fin u × Fin u) :
    hyperedgeWeight u r e ≤ binWeight u r := by
  rw [hyperedgeWeight_def, binWeight_def, radixPack_def, radixPack_def]
  refine Finset.sum_le_sum fun k _ ↦ Nat.mul_le_mul_right _ ?_
  rw [hyperedgeVec_def, binVec_def]; split_ifs <;> omega
private lemma foldl_max_le_of_forall {l : List ℕ} {B init : ℕ}
    (hinit : init ≤ B) (hl : ∀ x ∈ l, x ≤ B) : l.foldl max init ≤ B := by
  induction l generalizing init with
  | nil => exact hinit
  | cons a as ih =>
    exact ih (max_le hinit (hl a (List.mem_cons_self ..))) fun x hx ↦
      hl x (List.mem_cons_of_mem _ hx)
private lemma foldl_max_replicate {n v : ℕ} (hn : 1 ≤ n) :
    (List.replicate n v).foldl max 0 = v := by
  rcases n with _ | n'; · omega
  rw [List.replicate_succ, List.foldl_cons, Nat.zero_max]
  induction n' with | zero => rfl | succ m ih => simp [List.replicate_succ, ih]

private lemma charDiffLists_mod_eq {u : ℕ} (J : Finset (Fin u × Fin u × Fin u × Fin u))
    (H H' : Fin u × Fin u × Fin u × Fin u) (hJ : 1 ≤ J.card) :
    let r := auxRadix u J.card; let bw := binWeight u r; let m := bw + 5; let p := J.card + 3
    (charDiffLists (modItemList J H H') (modBinList J)).1 =
      (p * (m + 4)) :: (p * (m + 1)) :: List.replicate J.card (p * bw) ∧
    (charDiffLists (modItemList J H H') (modBinList J)).2 =
      (p * 2 + 1) :: (p * m - 1) :: (p * (m - 3)) :: (modItemList J H H').map (p * ·) := by
  intro r bw m p
  have hr16 : 16 ≤ r := sixteen_le_auxRadix u J.card
  have hbw_mem : bw ∈ auxBinList J := by
    rw [auxBinList_def, List.mem_replicate]; exact ⟨by omega, rfl⟩
  have hbw_pos : 0 < bw := auxBinList_pos J hbw_mem
  have hbw16 : 16 ≤ bw := le_trans hr16 (auxRadix_le_mem_auxBinList J hbw_mem)
  have hdPos : ((modBinList J).filter (fun x ↦ decide (0 < x))).mergeSort (· ≥ ·) =
      List.replicate J.card bw := by
    have hf : (modBinList J).filter (fun x ↦ decide (0 < x)) = List.replicate J.card bw := by
      rw [modBinList_def, auxBinList_def]
      refine List.filter_eq_self.mpr fun x hx ↦ ?_
      rw [List.mem_replicate] at hx; rw [hx.2]; exact decide_eq_true hbw_pos
    rw [hf]
    exact (List.mergeSort_perm _ _).eq_of_pairwise' (mergeSort_ge_pairwise _)
      (List.pairwise_replicate.mpr (Or.inr le_rfl))
  have hmod_le : ∀ x ∈ modItemList J H H', x ≤ bw := by
    intro x hx; rw [modItemList_def] at hx; dsimp only at hx
    rcases List.mem_cons.mp hx with rfl | hx; · omega
    rcases List.mem_cons.mp hx with rfl | hx; · omega
    rcases List.mem_cons.mp hx with rfl | hx; · omega
    rcases List.mem_cons.mp hx with rfl | hx; · omega
    rcases List.mem_cons.mp hx with rfl | hx
    · have h0 : (auxItemList J H H')[0]'(by have := three_le_auxItemList_length J H H'; omega) =
          realVertexWeight u r ⟨u - 1, Nat.sub_lt H.1.pos Nat.one_pos⟩ (3 : Fin 4) := by
        simp only [auxItemList_def, List.getElem_cons_zero]; rfl
      rw [h0]; exact realVertexWeight_add_one_le_binWeight (by omega) _ _
    rcases List.mem_cons.mp hx with rfl | hx
    · have h1 : (auxItemList J H H')[1]'(by have := three_le_auxItemList_length J H H'; omega) =
          hyperedgeWeight u r H := by
        simp only [auxItemList_def, List.getElem_cons_succ, List.getElem_cons_zero]; rfl
      rw [h1]; exact (Nat.sub_le _ _).trans (hyperedgeWeight_le_binWeight H)
    rcases List.mem_cons.mp hx with rfl | hx
    · have h2 : (auxItemList J H H')[2]'(by have := three_le_auxItemList_length J H H'; omega) =
          hyperedgeWeight u r H' := by
        simp only [auxItemList_def, List.getElem_cons_succ, List.getElem_cons_zero]; rfl
      rw [h2]; exact (Nat.sub_le _ _).trans (hyperedgeWeight_le_binWeight H')
    · rw [auxItemList_def] at hx
      simp only [List.drop_succ_cons, List.drop_zero, List.mem_append, List.mem_map,
        List.mem_flatMap] at hx
      rcases hx with (⟨q, _, rfl⟩ | ⟨q, _, _, _, rfl⟩) | ⟨e, _, rfl⟩
      · exact (Nat.le_succ _).trans (realVertexWeight_add_one_le_binWeight (by omega) q.1 q.2)
      · exact dummyVertexWeight_le_binWeight q.1 q.2
      · exact hyperedgeWeight_le_binWeight e
  have hc_le : (modItemList J H H').foldl max 0 ≤ bw :=
    foldl_max_le_of_forall (Nat.zero_le _) hmod_le
  have hm_eq : max ((modItemList J H H').foldl max 0) ((List.replicate J.card bw).foldl max 0) + 5 =
      m := by rw [foldl_max_replicate hJ, max_eq_right hc_le]
  rw [charDiffLists_def]; dsimp only; rw [hdPos, hm_eq]
  have hp_eq : ((m + 4) :: (m + 1) :: List.replicate J.card bw).length + 1 = p := by
    simp only [List.length_cons, List.length_replicate, p]
  rw [hp_eq]; exact ⟨by simp only [List.map_cons, List.map_replicate], rfl⟩

/-! #### `ThreeDMHypergraph` polynomial-time extractors -/

private lemma threeDM_encode_id : PTime encodeThreeDMHypergraph BoolList encodeThreeDMHypergraph :=
  (computableInPolyTime_id BoolList).reencode fun _ ↦ rfl

private lemma pthreeDM_k : PTime encodeThreeDMHypergraph unaryUnit (fun E ↦ E.k) :=
  (pnthTok threeDM_encode_id (pconst encodeThreeDMHypergraph unaryUnit 0)).of_eq fun E ↦ by
    rw [encodeThreeDMHypergraph_def, nthUnaryTok_encodeUnaryToken_append]

private def memThreeDM (E : ThreeDMHypergraph) (x y z : ℕ) : Bool :=
  if h : x < E.k ∧ y < E.k ∧ z < E.k then decide ((⟨x, h.1⟩, ⟨y, h.2.1⟩, ⟨z, h.2.2⟩) ∈ E.edges)
  else false

private lemma memThreeDM_eq_getD (E : ThreeDMHypergraph) (x y z : ℕ) :
    memThreeDM E x y z =
      if decide (x < E.k) && decide (y < E.k) && decide (z < E.k) then
        (encodeThreeDMHypergraph E).getD (E.k + 1 + ((x * E.k + y) * E.k + z)) false
      else false := by
  by_cases h : x < E.k ∧ y < E.k ∧ z < E.k
  · have hcond : (decide (x < E.k) && decide (y < E.k) && decide (z < E.k)) = true := by
      simp [h.1, h.2.1, h.2.2]
    rw [memThreeDM, dite_eq_left h, ite_eq_left hcond, encodeThreeDMHypergraph_def]
    have hk0 : E.k ≠ 0 := by omega
    have hkpos : 0 < E.k := by omega
    set idx := (x * E.k + y) * E.k + z
    have hxy : x * E.k + y < E.k * E.k := by nlinarith
    have hlt : idx < E.k * E.k * E.k := by dsimp only [idx]; nlinarith [hxy, h.2.2]
    have hdiv1 : idx / E.k = x * E.k + y := by
      dsimp only [idx]; rw [Nat.mul_comm _ E.k, Nat.mul_add_div hkpos, Nat.div_eq_of_lt h.2.2,
        add_zero]
    have hdiv2 : idx / (E.k * E.k) = x := by
      rw [← Nat.div_div_eq_div_mul, hdiv1, Nat.mul_comm _ E.k, Nat.mul_add_div hkpos,
        Nat.div_eq_of_lt h.2.1, add_zero]
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by rw [length_encodeUnaryToken]; omega),
      length_encodeUnaryToken, Nat.add_sub_cancel_left, List.getElem?_map,
      List.getElem?_eq_getElem (by simpa using hlt)]
    simp only [List.getElem_range, Option.map_some, Option.getD_some, hk0, ↓reduceDIte]
    have hx : (⟨idx / (E.k * E.k) % E.k, Nat.mod_lt _ hkpos⟩ : Fin E.k) = ⟨x, h.1⟩ :=
      Fin.ext (by dsimp only; rw [hdiv2, Nat.mod_eq_of_lt h.1])
    have hy : (⟨idx / E.k % E.k, Nat.mod_lt _ hkpos⟩ : Fin E.k) = ⟨y, h.2.1⟩ :=
      Fin.ext (by dsimp only; rw [hdiv1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h.2.1])
    have hz : (⟨idx % E.k, Nat.mod_lt _ hkpos⟩ : Fin E.k) = ⟨z, h.2.2⟩ :=
      Fin.ext (by dsimp only [idx]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h.2.2])
    rw [hx, hy, hz]
  · have hcond : (decide (x < E.k) && decide (y < E.k) && decide (z < E.k)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; tauto
    rw [memThreeDM, dite_eq_right h, hcond]; rfl
private lemma pmemThreeDM {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fE : α → ThreeDMHypergraph} {fx fy fz : α → ℕ} (hE : PTime ea encodeThreeDMHypergraph fE)
    (hx : PTime ea unaryUnit fx) (hy : PTime ea unaryUnit fy) (hz : PTime ea unaryUnit fz) :
    PTime ea encodeBool (fun a ↦ memThreeDM (fE a) (fx a) (fy a) (fz a)) := by
  have hk := hE.comp pthreeDM_k
  have hcond := ((plt hx hk).and (plt hy hk)).and (plt hz hk)
  have hidx := padd (padd hk (pconst ea unaryUnit 1)) (padd (pmul (padd (pmul hx hk) hy) hk) hz)
  exact (ComputableInPolyTime.ite hcond (pgetD (hE.comp threeDM_encode_id) hidx)
    (pconst ea encodeBool false)).of_eq fun a ↦
      (memThreeDM_eq_getD (fE a) (fx a) (fy a) (fz a)).symm
private lemma pcoversThreeD :
    PTime encodeThreeDMHypergraph encodeBool (fun E ↦ decide (CoversThreeD E.edges)) := by
  let enc1 := encodeProdList encodeThreeDMHypergraph unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit; let enc3 := encodeProdList enc2 unaryUnit
  have hE3 :
      PTime enc3 encodeThreeDMHypergraph (fun q : ((ThreeDMHypergraph × ℕ) × ℕ) × ℕ ↦ q.1.1.1) :=
    (pfst.comp pfst).comp pfst
  have hk2 : PTime enc1 unaryUnit (fun q : ThreeDMHypergraph × ℕ ↦ q.1.k) := pfst.comp pthreeDM_k
  have hk3 : PTime enc2 unaryUnit (fun q : (ThreeDMHypergraph × ℕ) × ℕ ↦ q.1.1.k) :=
    (pfst.comp pfst).comp pthreeDM_k
  have h1 := pthreeDM_k.forall_lt (hk2.exists_lt (hk3.exists_lt
    (pmemThreeDM hE3 ((pfst.comp pfst).comp psnd) (pfst.comp psnd) psnd)))
  have h2 := pthreeDM_k.forall_lt (hk2.exists_lt (hk3.exists_lt
    (pmemThreeDM hE3 (pfst.comp psnd) ((pfst.comp pfst).comp psnd) psnd)))
  have h3 := pthreeDM_k.forall_lt (hk2.exists_lt (hk3.exists_lt
    (pmemThreeDM hE3 (pfst.comp psnd) psnd ((pfst.comp pfst).comp psnd))))
  refine ((h1.and h2).and h3).of_eq fun E ↦ Bool.eq_iff_iff.mpr ?_
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range,
    decide_eq_true_eq, coversThreeD_def]
  have hmem : ∀ x y z : ℕ, memThreeDM E x y z = true ↔
      ∃ (hx : x < E.k) (hy : y < E.k) (hz : z < E.k), (⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩) ∈ E.edges := by
    intro x y z; rw [memThreeDM]
    by_cases h : x < E.k ∧ y < E.k ∧ z < E.k
    · rw [dite_eq_left h]; simp [h.1, h.2.1, h.2.2]
    · rw [dite_eq_right h]; simp only [Bool.false_eq_true, false_iff, not_exists]
      exact fun hx hy hz _ ↦ h ⟨hx, hy, hz⟩
  constructor
  · rintro ⟨⟨hc1, hc2⟩, hc3⟩; refine ⟨fun x ↦ ?_, fun y ↦ ?_, fun z ↦ ?_⟩
    · obtain ⟨y, _, z, _, hm⟩ := hc1 x.1 x.isLt; obtain ⟨_, _, _, he⟩ := (hmem x.1 y z).mp hm
      exact ⟨_, he, rfl⟩
    · obtain ⟨x, _, z, _, hm⟩ := hc2 y.1 y.isLt; obtain ⟨_, _, _, he⟩ := (hmem x y.1 z).mp hm
      exact ⟨_, he, rfl⟩
    · obtain ⟨x, _, y, _, hm⟩ := hc3 z.1 z.isLt; obtain ⟨_, _, _, he⟩ := (hmem x y z.1).mp hm
      exact ⟨_, he, rfl⟩
  · rintro ⟨hc1, hc2, hc3⟩; refine ⟨⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩, fun z hz ↦ ?_⟩
    · obtain ⟨⟨a, b, c⟩, he, rfl⟩ := hc1 ⟨x, hx⟩
      exact ⟨b.1, b.isLt, c.1, c.isLt, (hmem _ _ _).mpr ⟨hx, b.isLt, c.isLt, he⟩⟩
    · obtain ⟨⟨a, b, c⟩, he, rfl⟩ := hc2 ⟨y, hy⟩
      exact ⟨a.1, a.isLt, c.1, c.isLt, (hmem _ _ _).mpr ⟨a.isLt, hy, c.isLt, he⟩⟩
    · obtain ⟨⟨a, b, c⟩, he, rfl⟩ := hc3 ⟨z, hz⟩
      exact ⟨a.1, a.isLt, b.1, b.isLt, (hmem _ _ _).mpr ⟨a.isLt, b.isLt, hz, he⟩⟩
/-! #### Key-indexed membership, cardinality, multiplicity, and edge order for `joinHypergraph` -/
private def memJoinKey (E₁ E₂ : ThreeDMHypergraph) (key : ℕ) : Bool :=
  let u := joinSize E₁.k E₂.k
  let w := keyCoord u key 0; let x := keyCoord u key 1
  let y := keyCoord u key 2; let z := keyCoord u key 3
  let pad1 := memThreeDM E₁ x y z || (decide (E₁.k ≤ x) && decide (x = y) && decide (y = z))
  let pad2 := memThreeDM E₂ x y z || (decide (E₂.k ≤ x) && decide (x = y) && decide (y = z))
  (decide (w = x) && pad1) || (decide (w = (x + 1) % u) && pad2)
private lemma fourTupleKey_lt {u : ℕ} (e : Fin u × Fin u × Fin u × Fin u) :
    fourTupleKey u e < u ^ 4 := by
  rcases e with ⟨w, x, y, z⟩; rw [fourTupleKey_def]
  have h1 : w.1 * u + x.1 < u * u := by nlinarith [w.isLt, x.isLt]
  have h2 : (w.1 * u + x.1) * u + y.1 < u * u * u := by nlinarith [h1, y.isLt]
  have h3 : ((w.1 * u + x.1) * u + y.1) * u + z.1 < u * u * u * u := by nlinarith [h2, z.isLt]
  simpa [pow_succ, mul_assoc] using h3
private def ofFourTupleKey {u : ℕ} (hu : 0 < u) (key : ℕ) : Fin u × Fin u × Fin u × Fin u :=
  (⟨keyCoord u key 0, keyCoord_lt hu key 0⟩, ⟨keyCoord u key 1, keyCoord_lt hu key 1⟩,
   ⟨keyCoord u key 2, keyCoord_lt hu key 2⟩, ⟨keyCoord u key 3, keyCoord_lt hu key 3⟩)
private lemma fourTupleKey_ofFourTupleKey {u : ℕ} (hu : 0 < u) {key : ℕ} (hkey : key < u ^ 4) :
    fourTupleKey u (ofFourTupleKey hu key) = key := by
  have hk3 : key / (u * u * u) < u :=
    Nat.div_lt_of_lt_mul (by simpa [pow_succ, mul_assoc] using hkey)
  have hmod3 : key / (u * u * u) % u = key / (u * u * u) := Nat.mod_eq_of_lt hk3
  have hd2 : key / (u * u * u) * u + key / (u * u) % u = key / (u * u) := by
    rw [← Nat.div_div_eq_div_mul, Nat.mul_comm _ u, Nat.div_add_mod]
  have hd1 : (key / (u * u)) * u + key / u % u = key / u := by
    rw [← Nat.div_div_eq_div_mul, Nat.mul_comm _ u, Nat.div_add_mod]
  have hd0 : (key / u) * u + key % u = key := by rw [Nat.mul_comm _ u, Nat.div_add_mod]
  rw [fourTupleKey_def]; dsimp only [ofFourTupleKey]
  simp only [keyCoord, ↓reduceIte, Nat.one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
    show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega,
    hmod3, hd2, hd1, hd0]
private lemma ofFourTupleKey_fourTupleKey {u : ℕ} (hu : 0 < u)
    (e : Fin u × Fin u × Fin u × Fin u) : ofFourTupleKey hu (fourTupleKey u e) = e := by
  have hc := keyCoord_fourTupleKey e
  exact Prod.ext (Fin.ext hc.1) (Prod.ext (Fin.ext hc.2.1) (Prod.ext (Fin.ext hc.2.2.1)
    (Fin.ext hc.2.2.2)))
private def fourTupleKeyEquiv {u : ℕ} (hu : 0 < u) :
    (Fin u × Fin u × Fin u × Fin u) ≃ Fin (u ^ 4) where
  toFun e := ⟨fourTupleKey u e, fourTupleKey_lt e⟩
  invFun k := ofFourTupleKey hu k.1
  left_inv e := ofFourTupleKey_fourTupleKey hu e
  right_inv k := Fin.ext (fourTupleKey_ofFourTupleKey hu k.isLt)
private lemma memPad_iff_bool {u : ℕ} (E : ThreeDMHypergraph) (hku : E.k ≤ u) (x y z : Fin u) :
    (x, y, z) ∈ padThreeD E.edges u hku ↔
      (memThreeDM E x.1 y.1 z.1 ||
        (decide (E.k ≤ x.1) && decide (x.1 = y.1) && decide (y.1 = z.1))) = true := by
  rw [mem_padThreeD_iff]; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro (⟨⟨a, b, c⟩, he, hEq⟩ | ⟨a, hka, hEq⟩)
    · rcases Prod.mk.inj hEq with ⟨hx', h2⟩; rcases Prod.mk.inj h2 with ⟨hy', hz'⟩
      have hx : a.1 = x.1 := congrArg Fin.val hx'; have hy : b.1 = y.1 := congrArg Fin.val hy'
      have hz : c.1 = z.1 := congrArg Fin.val hz'
      have hlt : x.1 < E.k ∧ y.1 < E.k ∧ z.1 < E.k := ⟨hx ▸ a.isLt, hy ▸ b.isLt, hz ▸ c.isLt⟩
      left; rw [memThreeDM, dite_eq_left hlt]
      exact decide_eq_true (by
        convert he using 1
        exact Prod.ext (Fin.ext hx.symm) (Prod.ext (Fin.ext hy.symm) (Fin.ext hz.symm)))
    · rcases Prod.mk.inj hEq with ⟨hx', h2⟩; rcases Prod.mk.inj h2 with ⟨hy', hz'⟩
      right; have := congrArg Fin.val hx'; have := congrArg Fin.val hy'
      have := congrArg Fin.val hz'; omega
  · rintro (hm | ⟨⟨hka, hxy⟩, hyz⟩)
    · left; rw [memThreeDM] at hm
      by_cases hlt : x.1 < E.k ∧ y.1 < E.k ∧ z.1 < E.k
      · rw [dite_eq_left hlt, decide_eq_true_eq] at hm
        exact ⟨(⟨x.1, hlt.1⟩, ⟨y.1, hlt.2.1⟩, ⟨z.1, hlt.2.2⟩), hm, rfl⟩
      · rw [dite_eq_right hlt] at hm; cases hm
    · right
      exact ⟨x, hka, Prod.ext rfl (Prod.ext (Fin.ext hxy.symm) (Fin.ext (hxy.trans hyz).symm))⟩
private lemma memJoinKey_iff (E₁ E₂ : ThreeDMHypergraph)
    (e : Fin (joinSize E₁.k E₂.k) × Fin (joinSize E₁.k E₂.k) ×
      Fin (joinSize E₁.k E₂.k) × Fin (joinSize E₁.k E₂.k)) :
    memJoinKey E₁ E₂ (fourTupleKey (joinSize E₁.k E₂.k) e) = true ↔
      e ∈ joinHypergraph E₁.edges E₂.edges := by
  rcases e with ⟨w, x, y, z⟩; have hc := keyCoord_fourTupleKey (w, x, y, z)
  rw [memJoinKey, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, mem_joinHypergraph_iff]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    ← memPad_iff_bool E₁ (left_le_joinSize E₁.k E₂.k) x y z,
    ← memPad_iff_bool E₂ (right_le_joinSize E₁.k E₂.k) x y z]
  constructor
  · rintro (⟨hwx, hp1⟩ | ⟨hwx, hp2⟩)
    · exact Or.inl ⟨(x, y, z), hp1, Prod.ext (Fin.ext hwx.symm) rfl⟩
    · exact Or.inr ⟨(x, y, z), hp2, Prod.ext (Fin.ext hwx.symm) rfl⟩
  · rintro (⟨⟨a, b, c⟩, hp1, hEq⟩ | ⟨⟨a, b, c⟩, hp2, hEq⟩)
    · rcases Prod.mk.inj hEq with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, h3⟩
      rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, hp1⟩
    · rcases Prod.mk.inj hEq with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, h3⟩
      rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, hp2⟩
private lemma card_joinHypergraph_eq_filter (E₁ E₂ : ThreeDMHypergraph) :
    (joinHypergraph E₁.edges E₂.edges).card =
      ((List.range (joinSize E₁.k E₂.k ^ 4)).filter (memJoinKey E₁ E₂)).length := by
  let u := joinSize E₁.k E₂.k; have hu : 0 < u := one_le_joinSize E₁.k E₂.k
  rw [list_range_filter_length_eq_card_fin]
  refine Finset.card_bij (fun e _ ↦ fourTupleKeyEquiv hu e)
    (fun e he ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (memJoinKey_iff E₁ E₂ e).mpr he⟩)
    (fun _ _ _ _ h ↦ (fourTupleKeyEquiv hu).injective h) fun k hk ↦ ?_
  refine ⟨(fourTupleKeyEquiv hu).symm k, (memJoinKey_iff E₁ E₂ _).mp ?_,
    (fourTupleKeyEquiv hu).apply_symm_apply k⟩
  have hk' := (Finset.mem_filter.mp hk).2
  change memJoinKey E₁ E₂ (fourTupleKey u (ofFourTupleKey hu k.1)) = true
  rwa [fourTupleKey_ofFourTupleKey hu k.isLt]
private lemma vertexMult_join_eq_filter (E₁ E₂ : ThreeDMHypergraph)
    (i : Fin (joinSize E₁.k E₂.k)) (j : Fin 4) :
    vertexMult (joinHypergraph E₁.edges E₂.edges) i j =
      ((List.range (joinSize E₁.k E₂.k ^ 4)).filter fun key ↦
        memJoinKey E₁ E₂ key && decide (keyCoord (joinSize E₁.k E₂.k) key j.1 = i.1)).length := by
  let u := joinSize E₁.k E₂.k; have hu : 0 < u := one_le_joinSize E₁.k E₂.k
  rw [vertexMult_def, list_range_filter_length_eq_card_fin]
  have hfc : ∀ e : Fin u × Fin u × Fin u × Fin u,
      keyCoord u (fourTupleKey u e) j.1 = (fourTupleCoord e j).1 := fun e ↦ by
    have hc := keyCoord_fourTupleKey e; fin_cases j <;> simp [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2]
  refine Finset.card_bij (fun e _ ↦ fourTupleKeyEquiv hu e) ?_
    (fun _ _ _ _ h ↦ (fourTupleKeyEquiv hu).injective h) ?_
  · intro e he; rcases Finset.mem_filter.mp he with ⟨heJ, hej⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.and_eq_true _ _ |>.mpr
      ⟨(memJoinKey_iff E₁ E₂ e).mpr heJ, decide_eq_true ?_⟩⟩
    change keyCoord u (fourTupleKey u e) j.1 = i.1; rw [hfc e, hej]
  · intro k hk; have hk' := (Finset.mem_filter.mp hk).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hk'
    let e := (fourTupleKeyEquiv hu).symm k
    have hek : fourTupleKey u e = k.1 := fourTupleKey_ofFourTupleKey hu k.isLt
    refine ⟨e, Finset.mem_filter.mpr ⟨(memJoinKey_iff E₁ E₂ e).mp (hek.symm ▸ hk'.1),
      Fin.ext (by rw [← hfc e, hek]; exact hk'.2)⟩, (fourTupleKeyEquiv hu).apply_symm_apply k⟩
private lemma sort_erase_join_eq_filterMap (E₁ E₂ : ThreeDMHypergraph) :
    let u := joinSize E₁.k E₂.k; let hu : 0 < u := one_le_joinSize E₁.k E₂.k
    let J := joinHypergraph E₁.edges E₂.edges
    let kH := fourTupleKey u (joinFirstEdge E₁.k E₂.k)
    let kH' := fourTupleKey u (joinSecondEdge E₁.k E₂.k)
    ((J.erase (joinFirstEdge E₁.k E₂.k)).erase (joinSecondEdge E₁.k E₂.k)).sort (fourTupleLE u) =
      (List.range (u ^ 4)).flatMap fun key ↦
        if memJoinKey E₁ E₂ key && decide (key ≠ kH) && decide (key ≠ kH') then
          [ofFourTupleKey hu key] else [] := by
  intro u hu J kH kH'
  let S := (J.erase (joinFirstEdge E₁.k E₂.k)).erase (joinSecondEdge E₁.k E₂.k)
  let P : ℕ → Bool := fun key ↦ memJoinKey E₁ E₂ key && decide (key ≠ kH) && decide (key ≠ kH')
  let rhs := (List.range (u ^ 4)).flatMap fun key ↦ if P key then [ofFourTupleKey hu key] else []
  have hrhs_eq : rhs = ((List.range (u ^ 4)).filter P).map (ofFourTupleKey hu) := by
    have hgen : ∀ (l : List ℕ), (l.flatMap fun k ↦ if P k then [ofFourTupleKey hu k] else []) =
        (l.filter P).map (ofFourTupleKey hu) := fun l ↦ by
      induction l with | nil => simp | cons a as ih => cases hpa : P a <;> simp [hpa, ih]
    exact hgen _
  have hrhs_pw : rhs.Pairwise (fourTupleLE u) := by
    rw [hrhs_eq, List.pairwise_map]
    refine (List.pairwise_lt_range.filter _).imp_of_mem fun {a b} ha hb hab ↦ ?_
    rw [fourTupleLE_def,
      fourTupleKey_ofFourTupleKey hu (List.mem_range.mp (List.mem_filter.mp ha).1),
      fourTupleKey_ofFourTupleKey hu (List.mem_range.mp (List.mem_filter.mp hb).1)]
    exact Nat.le_of_lt hab
  have hrhs_nodup : rhs.Nodup := by
    rw [hrhs_eq]
    refine ((List.nodup_range (n := u ^ 4)).filter _).map_on fun a ha b hb hEq ↦ ?_
    rw [← fourTupleKey_ofFourTupleKey hu (List.mem_range.mp (List.mem_filter.mp ha).1),
      ← fourTupleKey_ofFourTupleKey hu (List.mem_range.mp (List.mem_filter.mp hb).1), hEq]
  have hmem_iff : ∀ e, e ∈ S.sort (fourTupleLE u) ↔ e ∈ rhs := fun e ↦ by
    rw [Finset.mem_sort, hrhs_eq, List.mem_map]
    constructor
    · intro he; have he1 := Finset.mem_erase.mp he; have he2 := Finset.mem_erase.mp he1.2
      refine ⟨fourTupleKey u e, List.mem_filter.mpr ⟨List.mem_range.mpr (fourTupleKey_lt e), ?_⟩,
        ofFourTupleKey_fourTupleKey hu e⟩
      simp only [P, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨(memJoinKey_iff E₁ E₂ e).mpr he2.2, fun h ↦ he2.1 (by
        have h' := congrArg (ofFourTupleKey hu) h
        rwa [ofFourTupleKey_fourTupleKey, ofFourTupleKey_fourTupleKey] at h')⟩,
        fun h ↦ he1.1 (by
          have h' := congrArg (ofFourTupleKey hu) h
          rwa [ofFourTupleKey_fourTupleKey, ofFourTupleKey_fourTupleKey] at h')⟩
    · rintro ⟨key, hkey, rfl⟩; rcases List.mem_filter.mp hkey with ⟨hkr, hkp⟩
      simp only [P, Bool.and_eq_true, decide_eq_true_eq] at hkp
      have hek : fourTupleKey u (ofFourTupleKey hu key) = key :=
        fourTupleKey_ofFourTupleKey hu (List.mem_range.mp hkr)
      refine Finset.mem_erase.mpr ⟨fun h ↦ hkp.2 (by rw [← hek, h]),
        Finset.mem_erase.mpr ⟨fun h ↦ hkp.1.2 (by rw [← hek, h]),
          (memJoinKey_iff E₁ E₂ _).mp (by rw [hek]; exact hkp.1.1)⟩⟩
  exact ((List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) hrhs_nodup).mpr hmem_iff
    ).eq_of_pairwise' (Finset.pairwise_sort _ _) hrhs_pw

end JoinPolyPrep

/-! ### Section 5: Polynomial-Time Computability of `joinCharPartitionInput` -/

section JoinPolyTime

private abbrev ThreeDMPair := ThreeDMHypergraph × ThreeDMHypergraph
private abbrev encThreeDMPair : ThreeDMPair → List (Bool ⊕ Bool) :=
  encodeProdList encodeThreeDMHypergraph encodeThreeDMHypergraph

private lemma pkeyCoord {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fu fkey fj : α → ℕ} (hu : PTime ea unaryUnit fu) (hkey : PTime ea unaryUnit fkey)
    (hj : PTime ea unaryUnit fj) :
    PTime ea unaryUnit (fun a ↦ keyCoord (fu a) (fkey a) (fj a)) := by
  have hu2 := pmul hu hu; have hu3 := pmul hu2 hu
  exact (ComputableInPolyTime.ite (peq hj (pconst ea unaryUnit 0)) (pmod (pdiv hkey hu3) hu)
    (ComputableInPolyTime.ite (peq hj (pconst ea unaryUnit 1)) (pmod (pdiv hkey hu2) hu)
      (ComputableInPolyTime.ite (peq hj (pconst ea unaryUnit 2)) (pmod (pdiv hkey hu) hu)
        (pmod hkey hu)))).of_eq fun a ↦ by simp only [keyCoord, decide_eq_true_eq]
private lemma pmemJoinKey {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fE₁ fE₂ : α → ThreeDMHypergraph} {fkey : α → ℕ} (hE₁ : PTime ea encodeThreeDMHypergraph fE₁)
    (hE₂ : PTime ea encodeThreeDMHypergraph fE₂) (hkey : PTime ea unaryUnit fkey) :
    PTime ea encodeBool (fun a ↦ memJoinKey (fE₁ a) (fE₂ a) (fkey a)) := by
  let c (n : ℕ) := pconst ea unaryUnit n
  have hk₁ := hE₁.comp pthreeDM_k; have hk₂ := hE₂.comp pthreeDM_k
  have hu : PTime ea unaryUnit (fun a ↦ joinSize (fE₁ a).k (fE₂ a).k) :=
    (padd (pmax hk₁ hk₂) (c 1)).of_eq fun _ ↦ rfl
  have hw := pkeyCoord hu hkey (c 0); have hx := pkeyCoord hu hkey (c 1)
  have hy := pkeyCoord hu hkey (c 2); have hz := pkeyCoord hu hkey (c 3)
  have hpad1 := (pmemThreeDM hE₁ hx hy hz).or (((ple hk₁ hx).and (peq hx hy)).and (peq hy hz))
  have hpad2 := (pmemThreeDM hE₂ hx hy hz).or (((ple hk₂ hx).and (peq hx hy)).and (peq hy hz))
  exact (((peq hw hx).and hpad1).or
    ((peq hw (pmod (padd hx (c 1)) hu)).and hpad2)).of_eq fun _ ↦ rfl
private lemma pvertW {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fr fi fj fc : α → ℕ} (hr : PTime ea unaryUnit fr) (hi : PTime ea unaryUnit fi)
    (hj : PTime ea unaryUnit fj) (hc : PTime ea unaryUnit fc) :
    PTime ea unaryUnit (fun a ↦ vertW (fr a) (fi a) (fj a) (fc a)) := by
  let c (n : ℕ) := pconst ea unaryUnit n
  have hp1 := ComputableInPolyTime.ite (peq hj (c 0)) hr (ComputableInPolyTime.ite (peq hj (c 1))
    (ppow hr 2) (ComputableInPolyTime.ite (peq hj (c 2)) (ppow hr 3) (ppow hr 4)))
  have hp6 := ComputableInPolyTime.ite (peq hj (c 0)) (ppow hr 6) (ComputableInPolyTime.ite
    (peq hj (c 1)) (ppow hr 7) (ComputableInPolyTime.ite (peq hj (c 2)) (ppow hr 8) (ppow hr 9)))
  exact (padd (padd hp1 (pmul (padd hi (c 1)) hp6)) (pmul hc (ppow hr 10))).of_eq fun a ↦ by
    simp only [vertW, decide_eq_true_eq]
private lemma phyperedgeWeightNat {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fu fr fkey : α → ℕ} (hu : PTime ea unaryUnit fu) (hr : PTime ea unaryUnit fr)
    (hkey : PTime ea unaryUnit fkey) :
    PTime ea unaryUnit (fun a ↦ hyperedgeWeightNat (fu a) (fr a) (fkey a)) := by
  let c (n : ℕ) := pconst ea unaryUnit n
  have hc0 := pkeyCoord hu hkey (c 0); have hc1 := pkeyCoord hu hkey (c 1)
  have hc2 := pkeyCoord hu hkey (c 2); have hc3 := pkeyCoord hu hkey (c 3)
  exact (padd (padd (padd (padd (ppow hr 5) (pmul (psub hu (padd hc0 (c 1))) (ppow hr 6)))
    (pmul (psub hu (padd hc1 (c 1))) (ppow hr 7))) (pmul (psub hu (padd hc2 (c 1))) (ppow hr 8)))
    (pmul (psub hu (padd hc3 (c 1))) (ppow hr 9))).of_eq fun _ ↦ rfl
private lemma pbinWeightNat {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fu fr : α → ℕ} (hu : PTime ea unaryUnit fu) (hr : PTime ea unaryUnit fr) :
    PTime ea unaryUnit (fun a ↦ binWeightNat (fu a) (fr a)) :=
  (padd (padd (padd (padd (padd (padd hr (ppow hr 2)) (ppow hr 3)) (ppow hr 4)) (ppow hr 5))
    (pmul hu (padd (padd (padd (ppow hr 6) (ppow hr 7)) (ppow hr 8)) (ppow hr 9))))
    (pmul (pconst ea unaryUnit 12) (ppow hr 10))).of_eq fun _ ↦ rfl

private def jU (p : ThreeDMPair) : ℕ := joinSize p.1.k p.2.k
private def jCard (p : ThreeDMPair) : ℕ := (joinHypergraph p.1.edges p.2.edges).card
private def jRadix (p : ThreeDMPair) : ℕ := auxRadix (jU p) (jCard p)
private def jBinW (p : ThreeDMPair) : ℕ := binWeight (jU p) (jRadix p)
private def jM (p : ThreeDMPair) : ℕ := jBinW p + 5
private def jScale (p : ThreeDMPair) : ℕ := jCard p + 3
private def jKeyH (p : ThreeDMPair) : ℕ :=
  let u := jU p; let m := u - 1; (((m * u + m) * u + m) * u + m)
private def jKeyH' (p : ThreeDMPair) : ℕ :=
  let u := jU p; let m := u - 1; (((0 * u + m) * u + m) * u + m)
private def jVMult (p : ThreeDMPair) (i j : ℕ) : ℕ :=
  ((List.range (jU p ^ 4)).filter fun key ↦
    memJoinKey p.1 p.2 key && decide (keyCoord (jU p) key j = i)).length
private def jLamEnc (p : ThreeDMPair) : List Bool :=
  encodeUnaryToken (jCard p + 2) ++ encodeUnaryToken (jScale p * (jM p + 4)) ++
  encodeUnaryToken (jScale p * (jM p + 1)) ++
  (List.range (jCard p)).flatMap fun _ ↦ encodeUnaryToken (jScale p * jBinW p)
private def jRemVertsEnc (p : ThreeDMPair) : List Bool :=
  (List.range (jU p)).flatMap fun i ↦ (List.range 4).flatMap fun j ↦
    if decide (i = jU p - 1) && decide (j = 3) then []
    else encodeUnaryToken (jScale p * realW (jRadix p) i j)
private def jDummyVertsEnc (p : ThreeDMPair) : List Bool :=
  (List.range (jU p)).flatMap fun i ↦ (List.range 4).flatMap fun j ↦
    (List.range (jVMult p i j - 1)).flatMap fun _ ↦
      encodeUnaryToken (jScale p * dumW (jRadix p) i j)
private def jRemEdgesEnc (p : ThreeDMPair) : List Bool :=
  (List.range (jU p ^ 4)).flatMap fun key ↦
    if memJoinKey p.1 p.2 key && decide (key ≠ jKeyH p) && decide (key ≠ jKeyH' p) then
      encodeUnaryToken (jScale p * hyperedgeWeightNat (jU p) (jRadix p) key)
    else []
private def jAlphaHeadEnc (p : ThreeDMPair) : List Bool :=
  let s := jScale p; let m := jM p; let a0 := realW (jRadix p) (jU p - 1) 3
  let a1 := hyperedgeWeightNat (jU p) (jRadix p) (jKeyH p)
  let a2 := hyperedgeWeightNat (jU p) (jRadix p) (jKeyH' p)
  (encodeUnaryToken (5 * jCard p + 7) ++ encodeUnaryToken (s * 2 + 1) ++
    encodeUnaryToken (s * m - 1) ++ encodeUnaryToken (s * (m - 3)) ++
    encodeUnaryToken (s * 1) ++ encodeUnaryToken (s * 2)) ++
  (encodeUnaryToken (s * 4) ++ encodeUnaryToken (s * 5) ++
    encodeUnaryToken (s * (a0 + 1)) ++ encodeUnaryToken (s * (a1 - 2)) ++
    encodeUnaryToken (s * (a2 - 5)))
private def jAlphaEnc (p : ThreeDMPair) : List Bool :=
  jAlphaHeadEnc p ++ jRemVertsEnc p ++ jDummyVertsEnc p ++ jRemEdgesEnc p
private def jFullEnc (p : ThreeDMPair) : List Bool :=
  if ((decide (1 ≤ p.1.k) || decide (1 ≤ p.2.k)) && decide (CoversThreeD p.1.edges)) = true then
    jLamEnc p ++ sortUnaryList (jAlphaEnc p)
  else [false, false]

private lemma pjU : PTime encThreeDMPair unaryUnit jU :=
  (padd (pmax (pfst.comp pthreeDM_k) (psnd.comp pthreeDM_k))
    (pconst _ unaryUnit 1)).of_eq fun _ ↦ rfl
private lemma pjCard : PTime encThreeDMPair unaryUnit jCard :=
  ((ppow pjU 4).count_lt (pmemJoinKey (pfst.comp pfst) (pfst.comp psnd) psnd)).of_eq fun p ↦
    (card_joinHypergraph_eq_filter p.1 p.2).symm
private lemma pjRadix : PTime encThreeDMPair unaryUnit jRadix :=
  (pmul (pconst _ unaryUnit 16) (padd (pmul (pmax (pconst _ unaryUnit 4) pjU)
    (pmul (pconst _ unaryUnit 5) pjCard)) (pconst _ unaryUnit 1))).of_eq fun _ ↦ rfl
private lemma pjBinW : PTime encThreeDMPair unaryUnit jBinW :=
  (pbinWeightNat pjU pjRadix).of_eq fun p ↦ (binWeight_eq_nat (jU p) (jRadix p)).symm
private lemma pjM : PTime encThreeDMPair unaryUnit jM := padd pjBinW (pconst _ unaryUnit 5)
private lemma pjScale : PTime encThreeDMPair unaryUnit jScale := padd pjCard (pconst _ unaryUnit 3)
private lemma pjKeyH : PTime encThreeDMPair unaryUnit jKeyH := by
  have hm := psub pjU (pconst _ unaryUnit 1)
  exact (padd (pmul (padd (pmul (padd (pmul hm pjU) hm) pjU) hm) pjU) hm).of_eq fun _ ↦ rfl
private lemma pjKeyH' : PTime encThreeDMPair unaryUnit jKeyH' := by
  have hm := psub pjU (pconst _ unaryUnit 1)
  exact (padd (pmul (padd (pmul (padd (pmul (pconst _ unaryUnit 0) pjU) hm) pjU) hm) pjU) hm).of_eq
    fun _ ↦ rfl
private lemma pjLamEnc : PTime encThreeDMPair BoolList jLamEnc :=
  papp (papp (papp (petok (padd pjCard (pconst _ unaryUnit 2)))
    (petok (pmul pjScale (padd pjM (pconst _ unaryUnit 4)))))
    (petok (pmul pjScale (padd pjM (pconst _ unaryUnit 1)))))
    (pjCard.build_flatMap_bool (petok (pmul (pfst.comp pjScale) (pfst.comp pjBinW))))
private lemma pjRemVertsEnc : PTime encThreeDMPair BoolList jRemVertsEnc := by
  let encPI := encodeProdList encThreeDMPair unaryUnit
  let encPIJ := encodeProdList encPI unaryUnit
  have hp3 : PTime encPIJ encThreeDMPair (fun q : (ThreeDMPair × ℕ) × ℕ ↦ q.1.1) := pfst.comp pfst
  have hi3 : PTime encPIJ unaryUnit (fun q : (ThreeDMPair × ℕ) × ℕ ↦ q.1.2) := pfst.comp psnd
  have hj3 : PTime encPIJ unaryUnit (fun q : (ThreeDMPair × ℕ) × ℕ ↦ q.2) := psnd
  have hcell := ComputableInPolyTime.ite
    ((peq hi3 (psub (hp3.comp pjU) (pconst encPIJ unaryUnit 1))).and
      (peq hj3 (pconst _ unaryUnit 3)))
    (pconst encPIJ BoolList [])
    (petok (pmul (hp3.comp pjScale) (pvertW (hp3.comp pjRadix) hi3 hj3 (pconst _ unaryUnit 3))))
  exact pjU.build_flatMap_bool ((pconst encPI unaryUnit 4).build_flatMap_bool hcell)
private lemma pjDummyVertsEnc : PTime encThreeDMPair BoolList jDummyVertsEnc := by
  let encPI := encodeProdList encThreeDMPair unaryUnit
  let encPIJ := encodeProdList encPI unaryUnit
  let encPIJK := encodeProdList encPIJ unaryUnit
  have hp3 : PTime encPIJ encThreeDMPair (fun q : (ThreeDMPair × ℕ) × ℕ ↦ q.1.1) := pfst.comp pfst
  have hi3 : PTime encPIJ unaryUnit (fun q : (ThreeDMPair × ℕ) × ℕ ↦ q.1.2) := pfst.comp psnd
  have hj3 : PTime encPIJ unaryUnit (fun q : (ThreeDMPair × ℕ) × ℕ ↦ q.2) := psnd
  have hvM : PTime encPIJ unaryUnit (fun q : (ThreeDMPair × ℕ) × ℕ ↦ jVMult q.1.1 q.1.2 q.2) :=
    (hp3.comp (ppow pjU 4)).count_lt
      ((pmemJoinKey ((pfst.comp hp3).comp pfst) ((pfst.comp hp3).comp psnd) psnd).and
        (peq (pkeyCoord ((pfst.comp hp3).comp pjU) psnd (pfst.comp hj3)) (pfst.comp hi3)))
  have hbeta : PTime encPIJK unaryUnit (fun q : ((ThreeDMPair × ℕ) × ℕ) × ℕ ↦ betaCoeffNat q.1.2) :=
    (ComputableInPolyTime.ite (plt (pfst.comp hj3) (pconst encPIJK unaryUnit 3))
      (pconst encPIJK unaryUnit 4) (pconst encPIJK unaryUnit 0)).of_eq
        fun _ ↦ by simp [betaCoeffNat]
  have hcell := (psub hvM (pconst encPIJ unaryUnit 1)).build_flatMap_bool
    (petok (pmul ((pfst.comp hp3).comp pjScale)
      (pvertW ((pfst.comp hp3).comp pjRadix) (pfst.comp hi3) (pfst.comp hj3) hbeta)))
  exact pjU.build_flatMap_bool ((pconst encPI unaryUnit 4).build_flatMap_bool hcell)
private lemma pjRemEdgesEnc : PTime encThreeDMPair BoolList jRemEdgesEnc := by
  let encPK := encodeProdList encThreeDMPair unaryUnit
  have hcond : PTime encPK encodeBool (fun q : ThreeDMPair × ℕ ↦
      memJoinKey q.1.1 q.1.2 q.2 && decide (q.2 ≠ jKeyH q.1) && decide (q.2 ≠ jKeyH' q.1)) :=
    ((pmemJoinKey (pfst.comp pfst) (pfst.comp psnd) psnd).and
      ((peq psnd (pfst.comp pjKeyH)).not.of_eq fun _ ↦ by simp)).and
      ((peq psnd (pfst.comp pjKeyH')).not.of_eq fun _ ↦ by simp)
  exact (ppow pjU 4).build_flatMap_bool (ComputableInPolyTime.ite hcond
    (petok (pmul (pfst.comp pjScale)
      (phyperedgeWeightNat (pfst.comp pjU) (pfst.comp pjRadix) psnd)))
    (pconst encPK BoolList []))
private lemma pjAlphaHeadEnc : PTime encThreeDMPair BoolList jAlphaHeadEnc := by
  let c (n : ℕ) := pconst encThreeDMPair unaryUnit n
  have ha0 := pvertW pjRadix (psub pjU (c 1)) (c 3) (c 3)
  have ha1 := phyperedgeWeightNat pjU pjRadix pjKeyH
  have ha2 := phyperedgeWeightNat pjU pjRadix pjKeyH'
  have hp1 := papp (papp (papp (papp (papp (petok (padd (pmul (c 5) pjCard) (c 7)))
    (petok (padd (pmul pjScale (c 2)) (c 1)))) (petok (psub (pmul pjScale pjM) (c 1))))
    (petok (pmul pjScale (psub pjM (c 3))))) (petok (pmul pjScale (c 1))))
    (petok (pmul pjScale (c 2)))
  have hp2 := papp (papp (papp (papp (petok (pmul pjScale (c 4))) (petok (pmul pjScale (c 5))))
    (petok (pmul pjScale (padd ha0 (c 1))))) (petok (pmul pjScale (psub ha1 (c 2)))))
    (petok (pmul pjScale (psub ha2 (c 5))))
  exact (papp hp1 hp2).of_eq fun _ ↦ rfl
private lemma pjFullEnc : PTime encThreeDMPair BoolList jFullEnc := by
  have hvalid := ((ple (pconst encThreeDMPair unaryUnit 1) (pfst.comp pthreeDM_k)).or
    (ple (pconst encThreeDMPair unaryUnit 1) (psnd.comp pthreeDM_k))).and (pfst.comp pcoversThreeD)
  have halpha : PTime encThreeDMPair BoolList jAlphaEnc :=
    papp (papp (papp pjAlphaHeadEnc pjRemVertsEnc) pjDummyVertsEnc) pjRemEdgesEnc
  have hsort : PTime encThreeDMPair BoolList (sortUnaryList ∘ jAlphaEnc) :=
    ComputableInPolyTime.comp halpha computableInPolyTime_sortUnaryList
  exact (ComputableInPolyTime.ite hvalid (papp pjLamEnc hsort)
    (pconst encThreeDMPair BoolList [false, false])).of_eq fun p ↦ by unfold jFullEnc; rfl

private lemma partitionPartsList_cast {n m : ℕ} (h : n = m) (p : n.Partition) :
    partitionPartsList (h ▸ p) = partitionPartsList p := by subst h; rfl

private lemma flatMap_range_const_eq_replicate {γ : Type*} (k x : ℕ) (f : ℕ → List γ) :
    ((List.range k).flatMap fun _ ↦ f x) = (List.replicate k x).flatMap f := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.range_succ, List.flatMap_append, ih, List.replicate_succ',
      List.flatMap_append]; simp

private lemma jFullEnc_eq (E₁ E₂ : ThreeDMHypergraph) :
    encodeCharPartitionUnary (joinCharPartitionInput E₁ E₂) = jFullEnc (E₁, E₂) := by
  by_cases hcond : (1 ≤ E₁.k ∨ 1 ≤ E₂.k) ∧ CoversThreeD E₁.edges
  · have hb : ((decide (1 ≤ E₁.k) || decide (1 ≤ E₂.k)) &&
        decide (CoversThreeD E₁.edges)) = true := by simp [hcond.1, hcond.2]
    rw [encodeCharPartitionUnary_eq]; dsimp only [joinCharPartitionInput, jFullEnc]
    rw [dite_eq_left hcond, ite_eq_left hb]
    let J := joinHypergraph E₁.edges E₂.edges
    let H := joinFirstEdge E₁.k E₂.k; let H' := joinSecondEdge E₁.k E₂.k
    let u := joinSize E₁.k E₂.k
    have hu_pos : 0 < u := one_le_joinSize E₁.k E₂.k
    have hJ_pos : 1 ≤ J.card := Finset.one_le_card.mpr ⟨H, joinFirstEdge_mem_joinHypergraph _ _⟩
    have hcovJ : CoversFourD J := coversFourD_joinHypergraph E₂.edges hcond.2
    have hH_mem : H ∈ J := joinFirstEdge_mem_joinHypergraph E₁.edges E₂.edges
    have hH'_mem : H' ∈ J := joinSecondEdge_mem_joinHypergraph E₁.edges E₂.edges
    have hH_ne : H ≠ H' := joinFirstEdge_ne_joinSecondEdge hcond.1
    have hres_eq := charDiffLists_mod_eq J H H' hJ_pos
    obtain ⟨_, _, _, hlam_pw, _, _, _, _⟩ := spechtCharValue_charDiffLists (modItemList J H H')
      (modBinList J) (modItemList_pos J H H') (modItemList_sum hcovJ hH_mem hH'_mem hH_ne)
    rw [partitionPartsList_partitionOfPosList_of_pairwise _ _
        (by rw [joinCharLists_def]; exact hlam_pw),
      partitionPartsList_cast, partitionPartsList_partitionOfPosList_eq_mergeSort]
    have hlam_eq : encUnaryList (joinCharLists E₁.edges E₂.edges).1 = jLamEnc (E₁, E₂) := by
      rw [joinCharLists_def, hres_eq.1, encUnaryList_eq_flatMap]
      dsimp only [jLamEnc, jScale, jM, jBinW, jRadix, jCard, jU]
      simp only [List.length_cons, List.length_replicate, List.flatMap_cons,
        flatMap_range_const_eq_replicate, List.append_assoc]; rfl
    have hkeyH_eq : jKeyH (E₁, E₂) = fourTupleKey u H := by
      have hH_val : H = (Fin.last (max E₁.k E₂.k), Fin.last (max E₁.k E₂.k),
          Fin.last (max E₁.k E₂.k), Fin.last (max E₁.k E₂.k)) := rfl
      rw [fourTupleKey_def, hH_val]; dsimp only [jKeyH, jU, u]; simp [Fin.last, joinSize_def]
    have hkeyH'_eq : jKeyH' (E₁, E₂) = fourTupleKey u H' := by
      have hH'_val : H' = (0, Fin.last (max E₁.k E₂.k),
          Fin.last (max E₁.k E₂.k), Fin.last (max E₁.k E₂.k)) := rfl
      rw [fourTupleKey_def, hH'_val]; dsimp only [jKeyH', jU, u]; simp [Fin.last, joinSize_def]
    have halpha_eq : encUnaryList (joinCharLists E₁.edges E₂.edges).2 = jAlphaEnc (E₁, E₂) := by
      have hlen_alpha :
          ((jScale (E₁, E₂) * 2 + 1) :: (jScale (E₁, E₂) * jM (E₁, E₂) - 1) ::
            (jScale (E₁, E₂) * (jM (E₁, E₂) - 3)) ::
            (modItemList J H H').map (jScale (E₁, E₂) * ·)).length = 5 * jCard (E₁, E₂) + 7 := by
        have hlen_aux := auxItemList_length hcovJ hH_mem hH'_mem hH_ne
        have h3 := three_le_auxItemList_length J H H'
        simp only [List.length_cons, List.length_map, modItemList_def, List.length_drop]
        change (auxItemList J H H').length - 3 + 7 + 3 = 5 * J.card + 7; omega
      rw [joinCharLists_def, hres_eq.2, encUnaryList_eq_flatMap]
      change (((jScale (E₁, E₂) * 2 + 1) :: (jScale (E₁, E₂) * jM (E₁, E₂) - 1) ::
        (jScale (E₁, E₂) * (jM (E₁, E₂) - 3)) ::
        (modItemList J H H').map (jScale (E₁, E₂) * ·)).length ::
        (jScale (E₁, E₂) * 2 + 1) :: (jScale (E₁, E₂) * jM (E₁, E₂) - 1) ::
        (jScale (E₁, E₂) * (jM (E₁, E₂) - 3)) ::
        (modItemList J H H').map (jScale (E₁, E₂) * ·)).flatMap encodeUnaryToken =
        jAlphaEnc (E₁, E₂)
      rw [hlen_alpha]
      have hmod_expand : modItemList J H H' =
          1 :: 2 :: 4 :: 5 :: (realW (jRadix (E₁, E₂)) (jU (E₁, E₂) - 1) 3 + 1) ::
          (hyperedgeWeightNat (jU (E₁, E₂)) (jRadix (E₁, E₂)) (jKeyH (E₁, E₂)) - 2) ::
          (hyperedgeWeightNat (jU (E₁, E₂)) (jRadix (E₁, E₂)) (jKeyH' (E₁, E₂)) - 5) ::
          (auxItemList J H H').drop 3 := by
        rw [modItemList_def]; dsimp only
        have h0 : (auxItemList J H H')[0]'(by have := three_le_auxItemList_length J H H'; omega) =
            realW (jRadix (E₁, E₂)) (jU (E₁, E₂) - 1) 3 := by
          simp only [auxItemList_def, List.getElem_cons_zero]
          exact realVertexWeight_eq_realW u (jRadix (E₁, E₂)) _ _
        have h1 : (auxItemList J H H')[1]'(by have := three_le_auxItemList_length J H H'; omega) =
            hyperedgeWeightNat (jU (E₁, E₂)) (jRadix (E₁, E₂)) (jKeyH (E₁, E₂)) := by
          simp only [auxItemList_def, List.getElem_cons_succ, List.getElem_cons_zero]
          rw [hyperedgeWeight_eq_nat, ← hkeyH_eq]; rfl
        have h2 : (auxItemList J H H')[2]'(by have := three_le_auxItemList_length J H H'; omega) =
            hyperedgeWeightNat (jU (E₁, E₂)) (jRadix (E₁, E₂)) (jKeyH' (E₁, E₂)) := by
          simp only [auxItemList_def, List.getElem_cons_succ, List.getElem_cons_zero]
          rw [hyperedgeWeight_eq_nat, ← hkeyH'_eq]; rfl
        rw [h0, h1, h2]
      rw [hmod_expand]
      have hdrop_aux : (((auxItemList J H H').drop 3).map (jScale (E₁, E₂) * ·)).flatMap
          encodeUnaryToken =
          jRemVertsEnc (E₁, E₂) ++ jDummyVertsEnc (E₁, E₂) ++ jRemEdgesEnc (E₁, E₂) := by
        have hd3 : (auxItemList J H H').drop 3 =
            (((List.finRange u).flatMap fun i ↦ (List.finRange 4).map fun j ↦ (i, j)).filter
              fun q ↦ decide (q ≠ (⟨u - 1, Nat.sub_lt H.1.pos Nat.one_pos⟩, (3 : Fin 4)))).map
              (fun q ↦ realVertexWeight u (jRadix (E₁, E₂)) q.1 q.2) ++
            (((List.finRange u).flatMap fun i ↦ (List.finRange 4).map fun j ↦ (i, j)).flatMap
              fun q ↦ (List.finRange (vertexMult J q.1 q.2 - 1)).map
                fun _ ↦ dummyVertexWeight u (jRadix (E₁, E₂)) q.1 q.2) ++
            (((J.erase H).erase H').sort (fourTupleLE u)).map
              (hyperedgeWeight u (jRadix (E₁, E₂))) := by rw [auxItemList_def]; rfl
        rw [hd3, List.map_append, List.map_append, List.flatMap_append, List.flatMap_append]
        refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) ?_ ?_) ?_
        · rw [List.flatMap_map, List.flatMap_map]
          have hfl : ∀ {α' β' : Type} (l : List α') (P : α' → Bool) (f : α' → List β'),
              (l.filter P).flatMap f = l.flatMap fun a ↦ if P a then f a else [] := fun l P f ↦ by
            induction l with | nil => simp | cons a as ih => cases h : P a <;> simp [h, ih]
          rw [hfl, List.flatMap_assoc]; dsimp only [jRemVertsEnc]
          rw [show jU (E₁, E₂) = u from rfl, ← finRange_map_val u, List.flatMap_map]
          refine List.flatMap_congr fun i _ ↦ ?_
          rw [List.flatMap_map, ← finRange_map_val 4, List.flatMap_map]
          refine List.flatMap_congr fun j _ ↦ ?_
          dsimp only [Function.comp_def]
          split_ifs with h1 h2 h2
          · simp only [decide_eq_true_eq, Bool.and_eq_true] at h1 h2
            exact absurd (Prod.ext (Fin.ext h2.1) (Fin.ext h2.2)) h1
          · rw [realVertexWeight_eq_realW]
          · rfl
          · simp only [decide_eq_true_eq, not_not, Bool.and_eq_true] at h1 h2
            exact absurd ⟨congrArg (fun p ↦ p.1.1) h1, congrArg (fun p ↦ p.2.1) h1⟩ h2
        · rw [List.flatMap_map, List.flatMap_assoc, List.flatMap_assoc]
          dsimp only [jDummyVertsEnc, jU]
          rw [← finRange_map_val u, List.flatMap_map]
          refine List.flatMap_congr fun i _ ↦ ?_
          rw [List.flatMap_map, ← finRange_map_val 4, List.flatMap_map]
          refine List.flatMap_congr fun j _ ↦ ?_
          dsimp only [Function.comp_def]
          have hvm : jVMult (E₁, E₂) i.1 j.1 = vertexMult J i j :=
            (vertexMult_join_eq_filter E₁ E₂ i j).symm
          rw [hvm, List.flatMap_map, ← finRange_map_val (vertexMult J i j - 1), List.flatMap_map]
          refine List.flatMap_congr fun _ _ ↦ by rw [dummyVertexWeight_eq_dumW]
        · rw [List.flatMap_map, List.flatMap_map, sort_erase_join_eq_filterMap E₁ E₂,
            List.flatMap_assoc]; dsimp only [jRemEdgesEnc, jU]; rw [hkeyH_eq, hkeyH'_eq]
          refine List.flatMap_congr fun key hkey ↦ ?_
          split_ifs
          · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
            rw [hyperedgeWeight_eq_nat, fourTupleKey_ofFourTupleKey hu_pos (List.mem_range.mp hkey)]
          · rfl
      simp only [List.map_cons, List.flatMap_cons, hdrop_aux, jAlphaEnc, jAlphaHeadEnc,
        List.append_assoc]
    rw [hlam_eq, ← halpha_eq, sortUnaryList_encUnaryList]
  · have hb : ((decide (1 ≤ E₁.k) || decide (1 ≤ E₂.k)) &&
        decide (CoversThreeD E₁.edges)) = false := by
      simp only [Bool.and_eq_false_iff, Bool.or_eq_false_iff, decide_eq_false_iff_not]; tauto
    rw [encodeCharPartitionUnary_eq]; dsimp only [joinCharPartitionInput, jFullEnc]
    rw [dite_eq_right hcond, ite_eq_right (by simp [hb])]
    change encUnaryList (partitionPartsList (partitionOfPosList [] (by decide))) ++
      encUnaryList (partitionPartsList (partitionOfPosList [] (by decide))) = [false, false]
    rw [partitionPartsList_partitionOfPosList_of_pairwise [] (by decide) .nil]; rfl

/-- **Main unary reduction theorem**: mapping `(E₁, E₂)` to `joinCharPartitionInput E₁ E₂` is
computable in polynomial time in unary. -/
theorem computableInPolyTime_joinCharPartitionInput_unary :
    ComputableInPolyTime (encodeProdList encodeThreeDMHypergraph encodeThreeDMHypergraph)
      encodeCharPartitionUnary
      (fun p ↦ joinCharPartitionInput p.1 p.2) :=
  pof_encode_eq pjFullEnc fun ⟨E₁, E₂⟩ ↦ jFullEnc_eq E₁ E₂

/-- Mapping `(E₁, E₂)` to `joinCharPartitionInput E₁ E₂` is computable in polynomial time in
binary. -/
theorem computableInPolyTime_joinCharPartitionInput_binary :
    ComputableInPolyTime (encodeProdList encodeThreeDMHypergraph encodeThreeDMHypergraph)
      encodeCharPartitionBinary
      (fun p ↦ joinCharPartitionInput p.1 p.2) :=
  computableInPolyTime_joinCharPartitionInput_unary.comp
    computableInPolyTime_partitionUnary_to_binary

/-- Mapping `(E₁, E₂)` to `joinCharPermInput E₁ E₂` is computable in polynomial time in unary. -/
theorem computableInPolyTime_joinCharPermInput_unary :
    ComputableInPolyTime (encodeProdList encodeThreeDMHypergraph encodeThreeDMHypergraph)
      encodeCharPermUnary
      (fun p ↦ joinCharPermInput p.1 p.2) :=
  computableInPolyTime_joinCharPartitionInput_unary.comp computableInPolyTime_toPermInput

end JoinPolyTime

/-! ### Section 6: General `GapP` Reduction and `C_=P`/`PP` Hardness -/

section GapPHardness

/-- **General `GapP` reduction to Specht character values**: every `g ∈ GapP` reduces in polynomial
time to `joinCharPartitionInput (r₁ x) (r₂ x)` (in unary partition, binary partition, and unary
permutation encodings simultaneously), whose Specht character value equals `δ(x) · g(x)` for the
positive multiplicity factor `δ(x) = deltaFactor (joinHypergraph (r₁ x).edges (r₂ x).edges)`. -/
theorem exists_gapP_to_charPartition_reduction {α αΓ : Type} {ea : α → List αΓ}
    {g : α → ℤ} (hg : Computability.InExactGapP ea g) :
    ∃ r₁ r₂ : α → Computability.ThreeDMHypergraph,
      ComputableInPolyTime ea encodeThreeDMHypergraph r₁ ∧
      ComputableInPolyTime ea encodeThreeDMHypergraph r₂ ∧
      (∀ x, 1 ≤ (r₁ x).k ∧ (r₁ x).Covers) ∧
      ComputableInPolyTime ea encodeCharPartitionUnary
        (fun x ↦ joinCharPartitionInput (r₁ x) (r₂ x)) ∧
      ComputableInPolyTime ea encodeCharPartitionBinary
        (fun x ↦ joinCharPartitionInput (r₁ x) (r₂ x)) ∧
      ComputableInPolyTime ea encodeCharPermUnary
        (fun x ↦ joinCharPermInput (r₁ x) (r₂ x)) ∧
      ∀ x, charPartitionVal (joinCharPartitionInput (r₁ x) (r₂ x)) =
        (deltaFactor (joinHypergraph (r₁ x).edges (r₂ x).edges) : ℤ) * g x := by
  obtain ⟨f₁, f₂, hf₁, hf₂, hg_eq⟩ := Computability.inExactGapP_iff.mp hg
  obtain ⟨r₁, hr₁P, hr₁k, hr₁cov, hr₁cnt⟩ :=
    Computability.inSharpP_parsimoniousReducible_covering_threeDM hf₁
  obtain ⟨r₂, hr₂P, _, _, hr₂cnt⟩ :=
    Computability.inSharpP_parsimoniousReducible_covering_threeDM hf₂
  have hU : ComputableInPolyTime ea encodeCharPartitionUnary
      (fun x ↦ joinCharPartitionInput (r₁ x) (r₂ x)) :=
    (hr₁P.prodMk hr₂P).comp computableInPolyTime_joinCharPartitionInput_unary
  refine ⟨r₁, r₂, hr₁P, hr₂P, fun x ↦ ⟨hr₁k x, hr₁cov x⟩, hU,
    hU.comp computableInPolyTime_partitionUnary_to_binary,
    hU.comp computableInPolyTime_toPermInput, fun x ↦ ?_⟩
  rw [charPartitionVal_joinCharPartitionInput (Or.inl (hr₁k x)) (hr₁cov x),
    ← hr₁cnt x, ← hr₂cnt x, ← hg_eq x]

/-- Universal cross-encoding `C_=P`-hardness of character vanishing in unary partition form. -/
theorem charZeroPartitionLang_isUniversalCeqPHard_unary :
    Computability.IsUniversalCeqPHard encodeCharPartitionUnary charZeroPartitionLang := by
  refine Computability.isUniversalCeqPHard_iff.mpr fun eb L hL ↦ ?_
  obtain ⟨g, hg, hLg⟩ := Computability.inCeqP_iff.mp hL
  obtain ⟨r₁, r₂, _, _, _, hU, _, _, hval⟩ := exists_gapP_to_charPartition_reduction hg
  refine Computability.polyTimeManyOneReducible_iff.mpr
    ⟨fun x ↦ joinCharPartitionInput (r₁ x) (r₂ x), hU, fun x ↦ ?_⟩
  have hpos : (deltaFactor (joinHypergraph (r₁ x).edges (r₂ x).edges) : ℤ) ≠ 0 :=
    Int.natCast_ne_zero.mpr (Nat.ne_of_gt (deltaFactor_pos _))
  change x ∈ L ↔ charPartitionVal (joinCharPartitionInput (r₁ x) (r₂ x)) = 0
  rw [hLg x, hval x, mul_eq_zero, or_iff_right hpos]

/-- `C_=P`-hardness of character vanishing in unary partition form. -/
theorem charZeroPartitionLang_isCeqPHard_unary :
    Computability.IsCeqPHard encodeCharPartitionUnary charZeroPartitionLang :=
  charZeroPartitionLang_isUniversalCeqPHard_unary.isCeqPHard

/-- Universal cross-encoding `C_=P`-hardness of character vanishing in binary partition form. -/
theorem charZeroPartitionLang_isUniversalCeqPHard_binary :
    Computability.IsUniversalCeqPHard encodeCharPartitionBinary charZeroPartitionLang :=
  isUniversalCeqPHard_iff.mpr fun eb L hL ↦ by
    obtain ⟨r, hr, hiff⟩ := polyTimeManyOneReducible_iff.mp
      (isUniversalCeqPHard_iff.mp charZeroPartitionLang_isUniversalCeqPHard_unary eb L hL)
    exact polyTimeManyOneReducible_iff.mpr
      ⟨r, hr.comp computableInPolyTime_partitionUnary_to_binary, hiff⟩

/-- `C_=P`-hardness of character vanishing in binary partition form. -/
theorem charZeroPartitionLang_isCeqPHard_binary :
    Computability.IsCeqPHard encodeCharPartitionBinary charZeroPartitionLang :=
  charZeroPartitionLang_isUniversalCeqPHard_binary.isCeqPHard

/-- Universal cross-encoding `C_=P`-hardness of character vanishing in unary permutation form. -/
theorem charZeroPermLang_isUniversalCeqPHard_unary :
    Computability.IsUniversalCeqPHard encodeCharPermUnary charZeroPermLang :=
  isUniversalCeqPHard_iff.mpr fun eb L hL ↦ by
    obtain ⟨r, hr, hiff⟩ := polyTimeManyOneReducible_iff.mp
      (isUniversalCeqPHard_iff.mp charZeroPartitionLang_isUniversalCeqPHard_unary eb L hL)
    exact polyTimeManyOneReducible_iff.mpr
      ⟨toPermInput ∘ r, hr.comp computableInPolyTime_toPermInput, fun x ↦ by
        change x ∈ L ↔ charPermVal (toPermInput (r x)) = 0
        rw [charPermVal_toPermInput]; exact hiff x⟩

/-- `C_=P`-hardness of character vanishing in unary permutation form. -/
theorem charZeroPermLang_isCeqPHard_unary :
    Computability.IsCeqPHard encodeCharPermUnary charZeroPermLang :=
  charZeroPermLang_isUniversalCeqPHard_unary.isCeqPHard

/-- Universal cross-encoding `PP`-hardness of character nonnegativity in unary partition form. -/
theorem charNonnegPartitionLang_isUniversalPPHard_unary :
    Computability.IsUniversalPPHard encodeCharPartitionUnary charNonnegPartitionLang :=
  isUniversalPPHard_iff.mpr fun eb L hL ↦ by
    obtain ⟨g, hg, hLg⟩ := inPP_iff.mp hL
    obtain ⟨r₁, r₂, _, _, _, hU, _, _, hval⟩ := exists_gapP_to_charPartition_reduction hg
    refine polyTimeManyOneReducible_iff.mpr
      ⟨fun x ↦ joinCharPartitionInput (r₁ x) (r₂ x), hU, fun x ↦ ?_⟩
    have hpos : (0 : ℤ) < (deltaFactor (joinHypergraph (r₁ x).edges (r₂ x).edges) : ℤ) :=
      Int.natCast_pos.mpr (deltaFactor_pos _)
    change x ∈ L ↔ 0 ≤ charPartitionVal (joinCharPartitionInput (r₁ x) (r₂ x))
    rw [hLg x, hval x, mul_nonneg_iff_of_pos_left hpos]

/-- `PP`-hardness of character nonnegativity in unary partition form. -/
theorem charNonnegPartitionLang_isPPHard_unary :
    Computability.IsPPHard encodeCharPartitionUnary charNonnegPartitionLang :=
  charNonnegPartitionLang_isUniversalPPHard_unary.isPPHard

/-- Universal cross-encoding `PP`-hardness of character nonnegativity in binary partition form. -/
theorem charNonnegPartitionLang_isUniversalPPHard_binary :
    Computability.IsUniversalPPHard encodeCharPartitionBinary charNonnegPartitionLang :=
  isUniversalPPHard_iff.mpr fun eb L hL ↦ by
    obtain ⟨r, hr, hiff⟩ := polyTimeManyOneReducible_iff.mp
      (isUniversalPPHard_iff.mp charNonnegPartitionLang_isUniversalPPHard_unary eb L hL)
    exact polyTimeManyOneReducible_iff.mpr
      ⟨r, hr.comp computableInPolyTime_partitionUnary_to_binary, hiff⟩

/-- `PP`-hardness of character nonnegativity in binary partition form. -/
theorem charNonnegPartitionLang_isPPHard_binary :
    Computability.IsPPHard encodeCharPartitionBinary charNonnegPartitionLang :=
  charNonnegPartitionLang_isUniversalPPHard_binary.isPPHard

/-- Universal cross-encoding `PP`-hardness of character nonnegativity in unary permutation form. -/
theorem charNonnegPermLang_isUniversalPPHard_unary :
    Computability.IsUniversalPPHard encodeCharPermUnary charNonnegPermLang :=
  isUniversalPPHard_iff.mpr fun eb L hL ↦ by
    obtain ⟨r, hr, hiff⟩ := polyTimeManyOneReducible_iff.mp
      (isUniversalPPHard_iff.mp charNonnegPartitionLang_isUniversalPPHard_unary eb L hL)
    exact polyTimeManyOneReducible_iff.mpr
      ⟨toPermInput ∘ r, hr.comp computableInPolyTime_toPermInput, fun x ↦ by
        change x ∈ L ↔ 0 ≤ charPermVal (toPermInput (r x))
        rw [charPermVal_toPermInput]; exact hiff x⟩

/-- `PP`-hardness of character nonnegativity in unary permutation form. -/
theorem charNonnegPermLang_isPPHard_unary :
    Computability.IsPPHard encodeCharPermUnary charNonnegPermLang :=
  charNonnegPermLang_isUniversalPPHard_unary.isPPHard

end GapPHardness

/-! ### Section 7: Parsimonious `#SetPartition → ComputeCharUnary` (`main.tex:1080-1087`) -/

section SetPartitionParsimonious

/-- An instance of `#SetPartition`: two positive integer lists `a` (items) and `b` (bins) with
equal sum `a.sum = b.sum`. -/
@[ext] structure SetPartitionInput where
  /-- Positive item sizes. -/
  a : List ℕ
  /-- Positive bin sizes. -/
  b : List ℕ
  /-- Every item size is positive. -/
  ha : ∀ x ∈ a, 0 < x
  /-- Every bin size is positive. -/
  hb : ∀ x ∈ b, 0 < x
  /-- Item and bin sizes have equal total sum. -/
  hsum : a.sum = b.sum

/-- Canonical unary encoding of `SetPartitionInput` as `encUnaryList x.a ++ encUnaryList x.b`. -/
def encodeSetPartitionUnary (x : SetPartitionInput) : List Bool :=
  encUnaryList x.a ++ encUnaryList x.b

/-- `encodeSetPartitionUnary` is injective. -/
theorem encodeSetPartitionUnary_injective : Function.Injective encodeSetPartitionUnary := by
  intro x₁ x₂ h
  obtain ⟨ha, hb_nil⟩ := encUnaryList_append_injective h
  obtain ⟨hb, _⟩ := encUnaryList_append_injective (r₁ := []) (r₂ := []) (by simpa using hb_nil)
  exact SetPartitionInput.ext ha hb

/-- Number of ordered set partitions of `x : SetPartitionInput`. -/
def setPartitionCount (x : SetPartitionInput) : ℕ :=
  orderedSetPartitionCount x.a (x.b.map Int.ofNat)

private lemma sum_map_mul_local (l : List ℕ) (p : ℕ) : (l.map (p * ·)).sum = p * l.sum := by
  induction l with | nil => simp | cons x xs ih => simp [ih, Nat.mul_add]

/-- Explicit parsimonious reduction mapping a `#SetPartition` instance `(a, b)` to the unary
character input `(p · sort(b), p · a)` with `p = b.length + 1` (`main.tex:1082-1087`). -/
def setPartitionToCharInput (x : SetPartitionInput) : CharPartitionInput :=
  let p := x.b.length + 1; let lamList := (x.b.mergeSort (· ≥ ·)).map (p * ·)
  let alphaList := x.a.map (p * ·)
  have hlamPos : ∀ z ∈ lamList, 0 < z := fun z hz ↦ by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
    exact Nat.mul_pos (Nat.succ_pos _) (x.hb y ((List.mergeSort_perm x.b _).mem_iff.mp hy))
  have halphaPos : ∀ z ∈ alphaList, 0 < z := fun z hz ↦ by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz; exact Nat.mul_pos (Nat.succ_pos _) (x.ha y hy)
  have hsumScaled : alphaList.sum = lamList.sum := by
    rw [sum_map_mul_local, sum_map_mul_local, x.hsum, (List.mergeSort_perm x.b _).sum_eq]
  ⟨lamList.sum, partitionOfPosList lamList hlamPos,
    hsumScaled ▸ partitionOfPosList alphaList halphaPos⟩

/-- Exact character-value identity `χ^{p · sort(b)}(p · a) = P(a, b)` (`main.tex:1084`). -/
theorem charPartitionVal_setPartitionToCharInput (x : SetPartitionInput) :
    charPartitionVal (setPartitionToCharInput x) = (setPartitionCount x : ℤ) :=
  spechtCharValue_scaled_eq_orderedSetPartitionCount x.a x.b x.ha x.hb x.hsum

/-- `setPartitionToCharInput` is computable in polynomial time in unary. -/
theorem computableInPolyTime_setPartitionToCharInput :
    ComputableInPolyTime encodeSetPartitionUnary encodeCharPartitionUnary
      setPartitionToCharInput := by
  let hL : PTime BoolList BoolList id := computableInPolyTime_id BoolList
  have hna : PTime BoolList unaryUnit (fun L ↦ nthUnaryTok L 0) :=
    pnthTok hL (pconst BoolList unaryUnit 0)
  have hnb : PTime BoolList unaryUnit (fun L ↦ nthUnaryTok L (nthUnaryTok L 0 + 1)) :=
    pnthTok hL (padd hna (pconst BoolList unaryUnit 1))
  have hp := padd hnb (pconst BoolList unaryUnit 1)
  let encB (L : List Bool) : List Bool :=
    let na := nthUnaryTok L 0; let nb := nthUnaryTok L (na + 1); let p := nb + 1
    encodeUnaryToken nb ++ (List.range nb).flatMap fun j ↦
      encodeUnaryToken (p * nthUnaryTok L (na + 2 + j))
  let encA (L : List Bool) : List Bool :=
    let na := nthUnaryTok L 0; let nb := nthUnaryTok L (na + 1); let p := nb + 1
    encodeUnaryToken na ++ (List.range na).flatMap fun i ↦
      encodeUnaryToken (p * nthUnaryTok L (i + 1))
  have hencB : PTime BoolList BoolList encB :=
    papp (petok hnb) (hnb.build_flatMap_bool (petok (pmul (pfst.comp hp)
      (pnthTok pfst (padd (padd (pfst.comp hna) (pconst _ unaryUnit 2)) psnd)))))
  have hencA : PTime BoolList BoolList encA :=
    papp (petok hna) (hna.build_flatMap_bool
      (petok (pmul (pfst.comp hp) (pnthTok pfst (padd psnd (pconst _ unaryUnit 1))))))
  have hfP : PTime BoolList BoolList (fun L ↦ sortUnaryList (encB L) ++ sortUnaryList (encA L)) :=
    papp (hencB.comp computableInPolyTime_sortUnaryList)
      (hencA.comp computableInPolyTime_sortUnaryList)
  refine hfP.reencode fun x ↦ ?_
  let L := encodeSetPartitionUnary x
  have hL_fm : L = ((x.a.length :: x.a) ++ (x.b.length :: x.b)).flatMap encodeUnaryToken := by
    simp [L, encodeSetPartitionUnary, encUnaryList_eq_flatMap, List.flatMap_append]
  have hna_eq : nthUnaryTok L 0 = x.a.length := by
    rw [hL_fm, nthUnaryTok_flatMap_encodeUnaryToken]; rfl
  have ha_get : ∀ i < x.a.length, nthUnaryTok L (i + 1) = x.a.getD i 0 := fun i hi ↦ by
    rw [hL_fm, nthUnaryTok_flatMap_encodeUnaryToken, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by simp; omega), List.getElem?_cons_succ,
      List.getD_eq_getElem?_getD]
  have hnb_eq : nthUnaryTok L (x.a.length + 1) = x.b.length := by
    rw [hL_fm, nthUnaryTok_flatMap_encodeUnaryToken, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by simp)]; simp
  have hb_get : ∀ j < x.b.length, nthUnaryTok L (x.a.length + 2 + j) = x.b.getD j 0 :=
    fun j hj ↦ by
    rw [hL_fm, nthUnaryTok_flatMap_encodeUnaryToken, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by simp; omega)]
    simp only [List.length_cons, show x.a.length + 2 + j - (x.a.length + 1) = j + 1 by omega,
      List.getElem?_cons_succ, List.getD_eq_getElem?_getD]
  have hrange_fm : ∀ (l : List ℕ) (p : ℕ),
      ((List.range l.length).flatMap fun i ↦ encodeUnaryToken (p * l.getD i 0)) =
        (l.map (p * ·)).flatMap encodeUnaryToken := fun l p ↦ by
    have hof : l = (List.finRange l.length).map fun i : Fin l.length ↦ l[i] :=
      List.ext_getElem (by simp) fun i hi _ ↦ by simp
    conv_rhs => rw [hof]
    rw [← finRange_map_val l.length, List.flatMap_map, List.map_map, List.flatMap_map]
    exact List.flatMap_congr fun i _ ↦ by
      dsimp only [Function.comp_def]; rw [List.getD_eq_getElem l 0 i.isLt]; rfl
  have hencB_eq : encB L = encUnaryList (x.b.map ((x.b.length + 1) * ·)) := by
    dsimp only [encB]; rw [hna_eq, hnb_eq, encUnaryList_eq_flatMap, List.flatMap_cons,
      List.length_map]; congr 1; rw [← hrange_fm x.b (x.b.length + 1)]
    exact List.flatMap_congr fun j hj ↦ by rw [hb_get j (List.mem_range.mp hj)]
  have hencA_eq : encA L = encUnaryList (x.a.map ((x.b.length + 1) * ·)) := by
    dsimp only [encA]; rw [hna_eq, hnb_eq, encUnaryList_eq_flatMap, List.flatMap_cons,
      List.length_map]; congr 1; rw [← hrange_fm x.a (x.b.length + 1)]
    exact List.flatMap_congr fun i hi ↦ by rw [ha_get i (List.mem_range.mp hi)]
  have hsort_mul :
      (x.b.map ((x.b.length + 1) * ·)).mergeSort (· ≥ ·) =
        (x.b.mergeSort (· ≥ ·)).map ((x.b.length + 1) * ·) :=
    ((List.mergeSort_perm _ _).trans ((List.mergeSort_perm x.b _).symm.map _)).eq_of_pairwise'
      (mergeSort_ge_pairwise _)
      (List.pairwise_map.mpr ((mergeSort_ge_pairwise x.b).imp fun h ↦ Nat.mul_le_mul_left _ h))
  rw [encodeCharPartitionUnary_eq]; dsimp only [setPartitionToCharInput]
  rw [partitionPartsList_partitionOfPosList_of_pairwise _ _
      (List.pairwise_map.mpr ((mergeSort_ge_pairwise x.b).imp fun h ↦ Nat.mul_le_mul_left _ h)),
    partitionPartsList_cast, partitionPartsList_partitionOfPosList_eq_mergeSort,
    hencB_eq, hencA_eq, sortUnaryList_encUnaryList, sortUnaryList_encUnaryList, hsort_mul]
/-- **Parsimonious reduction `#SetPartition → ComputeCharUnary` (`main.tex:1080-1087`)**:
`setPartitionCount` parsimoniously reduces in polynomial time to unary Specht character
evaluation via exact integer equality `(setPartitionCount x : ℤ) = charPartitionVal (r x)`. -/
theorem setPartition_parsimoniousReducible_charUnary :
    ∃ r : SetPartitionInput → CharPartitionInput,
      ComputableInPolyTime encodeSetPartitionUnary encodeCharPartitionUnary r ∧
      ∀ x : SetPartitionInput, (setPartitionCount x : ℤ) = charPartitionVal (r x) :=
  ⟨setPartitionToCharInput, computableInPolyTime_setPartitionToCharInput,
    fun x ↦ (charPartitionVal_setPartitionToCharInput x).symm⟩
/-- Concrete non-vacuity check for `SetPartitionInput` and `setPartitionToCharInput`: for
`a = [1, 2]` and `b = [1, 2]`, `charPartitionVal (setPartitionToCharInput x) = 1`. -/
theorem concrete_setPartitionToCharInput_val :
    let x : SetPartitionInput := ⟨[1, 2], [1, 2], by decide, by decide, rfl⟩
    charPartitionVal (setPartitionToCharInput x) = 1 := by
  intro x; rw [charPartitionVal_setPartitionToCharInput, setPartitionCount,
    orderedSetPartitionCount_eq_card_filter]; decide
/-- Concrete non-vacuity check for `joinCharPartitionInput`: on `E₁ = {(0,0,0)}` (`#3DM = 1`)
and `E₂ = {(0,0,0), (1,1,1), (0,1,1), (1,0,0)}` (`#3DM = 2`), the composed character input has
strictly negative Specht character value. -/
theorem concrete_joinCharPartitionInput_neg :
    let E₁ : Computability.ThreeDMHypergraph := ⟨1, {(0, 0, 0)}⟩
    let E₂ : Computability.ThreeDMHypergraph := ⟨2, {(0, 0, 0), (1, 1, 1), (0, 1, 1), (1, 0, 0)}⟩
    charPartitionVal (joinCharPartitionInput E₁ E₂) < 0 := by
  intro E₁ E₂
  rw [charPartitionVal_joinCharPartitionInput (Or.inl le_rfl) (by decide)]
  have h1 : countThreeDM E₁ = 1 := by rw [countThreeDM_eq_countThreeDMatching]; decide
  have h2 : countThreeDM E₂ = 2 := by rw [countThreeDM_eq_countThreeDMatching]; decide
  have hpos := deltaFactor_pos (joinHypergraph E₁.edges E₂.edges); rw [h1, h2]; omega
end SetPartitionParsimonious
end Papers.arxiv_2207_05423
