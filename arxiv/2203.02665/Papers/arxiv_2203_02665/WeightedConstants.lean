module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santanu Mondal, Krishnendu Paul, Shameek
   Paul, "On unit-weighted zero-sum constants of $\mathbb Z_n$", arXiv:2203.02665v2,
   https://arxiv.org/abs/2203.02665v2. Original paper copyright © 2022 Santanu Mondal, Krishnendu
   Paul, Shameek Paul, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.WeightedZeroSum
public import Mathlib.Data.List.Infix
public import Mathlib.Data.Set.Prod

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Action.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Ring

/-!
# Weighted Zero-Sum Constants and Product-Module Lower Bounds (`arXiv:2203.02665`, Sections 1–2)

This module formalizes the foundational weighted zero-sum definitions, inequalities, extremal
sequence predicates, and direct-product lower bounds from Sections 1 and 2 of Santanu Mondal,
Krishnendu Paul, and Shameek Paul, *On unit-weighted zero-sum constants of $\mathbb Z_n$*
(`arXiv:2203.02665`), building directly on the canonical definitions `List.IsWeightedZeroSum`,
`List.HasWeightedZeroSumSubseq`, `List.HasWeightedConsecZeroSum`, `Module.weightedDavenport`,
and `Module.weightedConsecZeroSum` from `PaperLib.Combinatorics.Additive.WeightedZeroSum`.

## Main declarations

- **Fixed-length weighted zero-sum subsequences & Gao's constant (`E_A(M)`)**:
  `HasWeightedZeroSumSubseqOfLength`, `weightedGao` (`_def`, `_pos`, `_le_iff`,
  `lt_weightedGao_iff`, `_eq_iff`, `exists_not_hasWeightedZeroSumSubseqOfLength_sub_one`,
  `_congr_linearEquiv`, `_congr_addEquiv`, `_antitone`).
- **Basic inequalities & extremal sequence predicates**:
  `weightedDavenport_le_weightedConsecZeroSum_le_card`,
  `weightedDavenport_add_card_sub_one_le_weightedGao`, `IsEExtremal`, `IsCExtremal`,
  `IsDExtremal`.
- **Product-module lower bounds**:
  `instSMulProd`, `instModuleProd`, `weightedConsecZeroSum_prod_ge_mul`,
  `weightedConsecZeroSum_prod_same_ge_mul`, `weightedDavenport_prod_ge_add_sub_one`,
  `weightedDavenport_prod_same_ge_add_sub_one`.

## Source correspondence

Corresponds to `main.tex`, Sections 1–2:
- Section 1 (`\label{0}`, Definitions 1.1–1.4, Remark 1.5, Definition 1.6, lines 72–105):
  `List.IsWeightedZeroSum`, `List.HasWeightedZeroSumSubseq`, `List.HasWeightedConsecZeroSum`,
  `Module.weightedDavenport`, `Module.weightedConsecZeroSum`,
  `HasWeightedZeroSumSubseqOfLength`, `weightedGao`,
  `weightedDavenport_le_weightedConsecZeroSum_le_card`,
  `weightedDavenport_add_card_sub_one_le_weightedGao`, `IsEExtremal`, `IsCExtremal`,
  together with `IsDExtremal` supporting Remark 6.2 (lines 454–456; see also lines 463, 663).
- Section 2 (Theorems 2.1–2.4, `\label{proc}`, `\label{sumd}`, lines 146–181):
  `instModuleProd`, `weightedConsecZeroSum_prod_ge_mul`,
  `weightedConsecZeroSum_prod_same_ge_mul`, `weightedDavenport_prod_ge_add_sub_one`,
  `weightedDavenport_prod_same_ge_add_sub_one`.
-/

@[expose] public section

open scoped BigOperators List

namespace Papers.arxiv_2203_02665

section Helpers

private lemma exists_sublist_of_sublist_map {α β : Type*} (f : α → β) :
    ∀ {S : List α} {T' : List β}, T' <+ S.map f → ∃ T, T <+ S ∧ T.map f = T'
  | [], _, h => by obtain rfl := List.sublist_nil.mp h; exact ⟨[], List.Sublist.refl [], rfl⟩
  | _ :: _, [], _ => ⟨[], List.nil_sublist _, rfl⟩
  | a :: S, _ :: _, h => by
    rw [List.map_cons] at h
    cases h with
    | cons _ h_drop =>
      rcases exists_sublist_of_sublist_map f h_drop with ⟨T, hTS, hmap⟩
      exact ⟨T, List.Sublist.cons a hTS, hmap⟩
    | cons_cons _ h_keep =>
      rcases exists_sublist_of_sublist_map f h_keep with ⟨T, hTS, hmap⟩
      exact ⟨a :: T, List.Sublist.cons_cons a hTS, by simp [hmap]⟩

private lemma exists_infix_of_infix_map {α β : Type*} (f : α → β) {S : List α} {T' : List β}
    (h : T' <:+: S.map f) : ∃ T, T <:+: S ∧ T.map f = T' := by
  rcases h with ⟨L', R', hLR⟩
  refine ⟨(S.drop L'.length).take T'.length, ?_, ?_⟩
  · exact List.infix_iff_prefix_suffix.mpr
      ⟨S.drop L'.length, List.take_prefix _ _, List.drop_suffix _ _⟩
  · rw [List.map_take, List.map_drop, ← hLR, List.append_assoc, List.drop_left, List.take_left]

private lemma replicate_sublist_of_le_card_filter {α : Type*} [DecidableEq α] (x : α) :
    ∀ {n : ℕ} {S : List α},
      n ≤ (Finset.univ.filter fun i : Fin S.length ↦ S[i] = x).card → List.replicate n x <+ S
  | 0, _, _ => List.nil_sublist _
  | _ + 1, [], h => by simp at h
  | n + 1, a :: tl, h => by
    rw [Finset.card_filter] at h
    change n + 1 ≤ ∑ i : Fin (tl.length + 1), (if (a :: tl)[i] = x then 1 else 0) at h
    rw [Fin.sum_univ_succ] at h
    change n + 1 ≤ (if a = x then 1 else 0) + ∑ i : Fin tl.length, (if tl[i] = x then 1 else 0) at h
    rw [← Finset.card_filter] at h
    by_cases hax : a = x
    · subst hax
      simp only [↓reduceIte] at h
      exact List.Sublist.cons_cons a (replicate_sublist_of_le_card_filter a (by omega))
    · simp only [hax, ↓reduceIte, zero_add] at h
      exact List.Sublist.cons a (replicate_sublist_of_le_card_filter x h)

private lemma exists_replicate_sublist_of_card_mul_lt {M : Type*} [Finite M] {n : ℕ}
    {S : List M} (hlen : Nat.card M * (n - 1) < S.length) :
    ∃ x : M, List.replicate n x <+ S := by
  classical
  have instF : Fintype M := Fintype.ofFinite M
  have hsum : ∑ x : M, (Finset.univ.filter fun i : Fin S.length ↦ S[i] = x).card = S.length := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := fun i : Fin S.length ↦ S[i])
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  by_contra hno
  push Not at hno
  have hle : ∀ x : M, (Finset.univ.filter fun i : Fin S.length ↦ S[i] = x).card ≤ n - 1 := by
    intro x
    by_contra hgt
    exact hno x (replicate_sublist_of_le_card_filter x (by omega))
  have hbound : ∑ x : M, (Finset.univ.filter fun i : Fin S.length ↦ S[i] = x).card ≤
      Nat.card M * (n - 1) := by
    calc
      ∑ x : M, (Finset.univ.filter fun i : Fin S.length ↦ S[i] = x).card
          ≤ ∑ _x : M, (n - 1) := Finset.sum_le_sum fun x _ ↦ hle x
      _ = Nat.card M * (n - 1) := by
          rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul]
  omega

private def taggedInterleave {M : Type*} (G₁ : List M) : List M → List (M ⊕ M)
  | [] => G₁.map Sum.inl
  | y :: ys => G₁.map Sum.inl ++ [Sum.inr y] ++ taggedInterleave G₁ ys

private lemma taggedInterleave_length_add_one {M : Type*} (G₁ S₂ : List M) :
    (taggedInterleave G₁ S₂).length + 1 = (S₂.length + 1) * (G₁.length + 1) := by
  induction S₂ with
  | nil => simp [taggedInterleave]
  | cons y ys ih =>
    simp only [taggedInterleave, List.length_append, List.length_map, List.length_cons]
    calc
      G₁.length + 1 + (taggedInterleave G₁ ys).length + 1
          = (G₁.length + 1) + ((taggedInterleave G₁ ys).length + 1) := by omega
      _ = (G₁.length + 1) + (ys.length + 1) * (G₁.length + 1) := by rw [ih]
      _ = (ys.length + 1 + 1) * (G₁.length + 1) := by ring

private lemma filterMap_taggedInterleave_getRight {M : Type*} (G₁ S₂ : List M) :
    (taggedInterleave G₁ S₂).filterMap (@Sum.getRight? M M) = S₂ := by
  induction S₂ with
  | nil => simp [taggedInterleave, List.filterMap_map]
  | cons y ys ih =>
    simp only [taggedInterleave, List.filterMap_append, List.filterMap_map]
    have hnone : G₁.filterMap (@Sum.getRight? M M ∘ Sum.inl) = [] := by
      simp [Function.comp_def]
    simp [hnone, ih]

private lemma mem_inl_taggedInterleave {M : Type*} {G₁ : List M} :
    ∀ {S₂ : List M} {z : M}, Sum.inl z ∈ taggedInterleave G₁ S₂ → z ∈ G₁
  | [], _, hz => by simpa [taggedInterleave] using hz
  | _ :: _, _, hz => by
    simp only [taggedInterleave, List.mem_append, List.mem_map, List.mem_singleton,
      Sum.inl.injEq, exists_eq_right, reduceCtorEq] at hz
    rcases hz with (hz | hbad) | hz
    · exact hz
    · exact False.elim hbad
    · exact mem_inl_taggedInterleave hz

private lemma infix_taggedInterleave_of_no_inr {M : Type*} (G₁ : List M) :
    ∀ {S₂ : List M} {T : List (M ⊕ M)},
      T <:+: taggedInterleave G₁ S₂ → (∀ y, Sum.inr y ∉ T) → T <:+: G₁.map Sum.inl
  | [], _, hinf, _ => hinf
  | y :: ys, T, hinf, hno => by
    simp only [taggedInterleave] at hinf
    rcases hinf with ⟨L, R, hLR⟩
    set G := G₁.map (Sum.inl : M → M ⊕ M)
    by_cases h1 : L.length + T.length ≤ G.length
    · refine ⟨L, R.take (G.length - (L.length + T.length)), ?_⟩
      have hs : (G ++ [Sum.inr y] ++ taggedInterleave G₁ ys).take G.length = G := by
        rw [List.append_assoc, List.take_left]
      have hlt : (L ++ T).length ≤ G.length := by simpa [List.length_append] using h1
      conv_rhs => rw [← hs, ← hLR, List.take_append, List.take_of_length_le hlt, List.length_append]
    · by_cases h2 : G.length + 1 ≤ L.length
      · refine infix_taggedInterleave_of_no_inr G₁ (S₂ := ys)
          ⟨L.drop (G.length + 1), R, ?_⟩ hno
        have hs : (G ++ [Sum.inr y] ++ taggedInterleave G₁ ys).drop (G.length + 1) =
            taggedInterleave G₁ ys := by
          have hlen : (G ++ [Sum.inr y]).length = G.length + 1 := by simp
          rw [← hlen, List.drop_left]
        rw [← hs, ← hLR, List.append_assoc L T R, List.drop_append_of_le_length h2,
          List.append_assoc]
      · exfalso
        have hpos : G.length - L.length < T.length := by omega
        have hLle : L.length ≤ G.length := by omega
        have hget : (G ++ [Sum.inr y] ++ taggedInterleave G₁ ys)[G.length]? = some (Sum.inr y) := by
          simp [List.append_assoc]
        have hget' : (L ++ T ++ R)[G.length]? = some (T[G.length - L.length]'hpos) := by
          rw [List.append_assoc, List.getElem?_append_right hLle,
            List.getElem?_append_left (by omega), List.getElem?_eq_getElem hpos]
        have heq_opt : some (T[G.length - L.length]'hpos) = some (Sum.inr y) := by
          rw [← hget', hLR, hget]
        exact hno y (Option.some.inj heq_opt ▸ List.getElem_mem hpos)

end Helpers

/-! ### 1. Fixed-Length Weighted Zero-Sum Subsequences and Gao's Constant -/

section WeightedGao

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- A list `S` over an `R`-module `M` **has an `A`-weighted zero-sum subsequence of length `m`**
if some sublist `T <+ S` of length `m` is `A`-weighted zero-sum. -/
def HasWeightedZeroSumSubseqOfLength (A : Set R) (m : ℕ) (S : List M) : Prop :=
  ∃ T : List M, T.length = m ∧ T <+ S ∧ T.IsWeightedZeroSum A

theorem hasWeightedZeroSumSubseqOfLength_def (A : Set R) (m : ℕ) (S : List M) :
    HasWeightedZeroSumSubseqOfLength A m S =
      (∃ T : List M, T.length = m ∧ T <+ S ∧ T.IsWeightedZeroSum A) := rfl

@[grind =]
theorem hasWeightedZeroSumSubseqOfLength_iff {A : Set R} {m : ℕ} {S : List M} :
    HasWeightedZeroSumSubseqOfLength A m S ↔
      ∃ T : List M, T.length = m ∧ T <+ S ∧ T.IsWeightedZeroSum A := Iff.rfl

@[simp]
theorem hasWeightedZeroSumSubseqOfLength_zero (A : Set R) (S : List M) :
    HasWeightedZeroSumSubseqOfLength A 0 S :=
  ⟨[], rfl, List.nil_sublist S, List.isWeightedZeroSum_nil A⟩

theorem HasWeightedZeroSumSubseqOfLength.le_length {A : Set R} {m : ℕ} {S : List M}
    (h : HasWeightedZeroSumSubseqOfLength A m S) : m ≤ S.length := by
  rcases h with ⟨T, rfl, hsub, _⟩
  exact hsub.length_le

theorem HasWeightedZeroSumSubseqOfLength.mono {A : Set R} {m : ℕ} {S₁ S₂ : List M}
    (hS₁ : HasWeightedZeroSumSubseqOfLength A m S₁) (h : S₁ <+ S₂) :
    HasWeightedZeroSumSubseqOfLength A m S₂ :=
  let ⟨T, hlen, hsub, hT⟩ := hS₁; ⟨T, hlen, hsub.trans h, hT⟩

theorem HasWeightedZeroSumSubseqOfLength.mono_weights {A₁ A₂ : Set R} (hA : A₁ ⊆ A₂)
    {m : ℕ} {S : List M} (hS : HasWeightedZeroSumSubseqOfLength A₁ m S) :
    HasWeightedZeroSumSubseqOfLength A₂ m S :=
  let ⟨T, hlen, hsub, hT⟩ := hS; ⟨T, hlen, hsub, hT.mono hA⟩

theorem HasWeightedZeroSumSubseqOfLength.hasWeightedZeroSumSubseq {A : Set R} {m : ℕ}
    (hm : 0 < m) {S : List M} (h : HasWeightedZeroSumSubseqOfLength A m S) :
    S.HasWeightedZeroSumSubseq A :=
  let ⟨T, hlen, hsub, hT⟩ := h
  ⟨T, List.length_pos_iff.mp (hlen ▸ hm), hsub, hT⟩

theorem hasWeightedZeroSumSubseqOfLength_map_linearEquiv_iff {N : Type*} [AddCommMonoid N]
    [Module R N] (e : M ≃ₗ[R] N) {A : Set R} {m : ℕ} {S : List M} :
    HasWeightedZeroSumSubseqOfLength A m (S.map e) ↔ HasWeightedZeroSumSubseqOfLength A m S := by
  constructor
  · rintro ⟨T', hlen, hsub, hT'⟩
    obtain ⟨T, hTS, rfl⟩ := exists_sublist_of_sublist_map e hsub
    exact ⟨T, by simpa using hlen, hTS, (List.isWeightedZeroSum_map_linearEquiv_iff e).mp hT'⟩
  · rintro ⟨T, hlen, hsub, hT⟩
    exact ⟨T.map e, by simpa using hlen, hsub.map e,
      (List.isWeightedZeroSum_map_linearEquiv_iff e).mpr hT⟩

theorem hasWeightedZeroSumSubseqOfLength_map_addEquiv_iff {G H : Type*} [AddCommGroup G]
    [AddCommGroup H] (e : G ≃+ H) {A : Set ℤ} {m : ℕ} {S : List G} :
    HasWeightedZeroSumSubseqOfLength A m (S.map e) ↔ HasWeightedZeroSumSubseqOfLength A m S :=
  hasWeightedZeroSumSubseqOfLength_map_linearEquiv_iff e.toIntLinearEquiv

end WeightedGao

section WeightedGaoCore

variable (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M]

/-- The **`A`-weighted Gao constant** `E_A(M)` of an `R`-module `M`, defined as the least
positive integer `k` such that every sequence of length `k` in `M` has an `A`-weighted zero-sum
subsequence of length `Nat.card M`. -/
noncomputable def weightedGao (A : Set R) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ ∀ S : List M, S.length = k →
    HasWeightedZeroSumSubseqOfLength A (Nat.card M) S}

theorem weightedGao_def (A : Set R) :
    weightedGao R M A =
      sInf {k : ℕ | 0 < k ∧ ∀ S : List M, S.length = k →
        HasWeightedZeroSumSubseqOfLength A (Nat.card M) S} := rfl

end WeightedGaoCore

section WeightedGaoFiniteMonoid

variable (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M] [Finite M]

@[simp]
theorem weightedGao_empty : weightedGao R M (∅ : Set R) = 0 := by
  have hpos : 0 < Nat.card M := Nat.card_pos
  have hempty :
      {k : ℕ | 0 < k ∧ ∀ S : List M, S.length = k →
        HasWeightedZeroSumSubseqOfLength (∅ : Set R) (Nat.card M) S} = ∅ := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_forall]
    refine fun _ ↦ ⟨List.replicate k 0, List.length_replicate, ?_⟩
    rintro ⟨T, hlen, _, hT⟩
    have hTnil : T = [] := List.isWeightedZeroSum_empty.mp hT
    subst hTnil
    simp at hlen
    omega
  rw [weightedGao_def, hempty, Nat.sInf_empty]

end WeightedGaoFiniteMonoid

section WeightedGaoEquiv

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

theorem weightedGao_congr_linearEquiv {N : Type*} [AddCommMonoid N] [Module R N]
    (e : M ≃ₗ[R] N) (A : Set R) :
    weightedGao R M A = weightedGao R N A := by
  have hcard : Nat.card M = Nat.card N := Nat.card_congr e.toEquiv
  have hset :
      {k : ℕ | 0 < k ∧ ∀ S : List M, S.length = k →
        HasWeightedZeroSumSubseqOfLength A (Nat.card M) S} =
      {k : ℕ | 0 < k ∧ ∀ S : List N, S.length = k →
        HasWeightedZeroSumSubseqOfLength A (Nat.card N) S} := by
    ext k
    rw [hcard]
    refine and_congr_right fun _ ↦ ⟨fun h S hS ↦ ?_, fun h S hS ↦ ?_⟩
    · have hfwd := (hasWeightedZeroSumSubseqOfLength_map_linearEquiv_iff e).mpr
        (h (S.map e.symm) (by simpa using hS))
      simpa [List.map_map, Function.comp_def] using hfwd
    · rw [← hasWeightedZeroSumSubseqOfLength_map_linearEquiv_iff e]
      exact h (S.map e) (by simpa using hS)
  simp only [weightedGao_def, hset]

theorem weightedGao_congr_addEquiv {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) (A : Set ℤ) :
    weightedGao ℤ G A = weightedGao ℤ H A :=
  weightedGao_congr_linearEquiv e.toIntLinearEquiv A

end WeightedGaoEquiv

section WeightedGaoFinite

variable {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M] [Finite M]

private lemma weightedGaoSet_nonempty {A : Set R} (hA : A.Nonempty) :
    {k : ℕ | 0 < k ∧ ∀ S : List M, S.length = k →
      HasWeightedZeroSumSubseqOfLength A (Nat.card M) S}.Nonempty := by
  rcases hA with ⟨a, ha⟩
  let n := Nat.card M
  refine ⟨n * (n - 1) + 1, Nat.succ_pos _, fun S hS ↦ ?_⟩
  obtain ⟨x, hx⟩ := exists_replicate_sublist_of_card_mul_lt (M := M) (n := n) (S := S)
    (by rw [hS]; exact Nat.lt_succ_self _)
  have hsum : ∑ i : Fin (List.replicate n x).length, a • (List.replicate n x)[i] = 0 := by
    have hconst : ∀ i : Fin (List.replicate n x).length, a • (List.replicate n x)[i] = a • x := by
      intro i
      simp
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, List.length_replicate]
    exact card_nsmul_eq_zero'
  exact ⟨List.replicate n x, List.length_replicate, hx, fun _ ↦ a, fun _ ↦ ha, hsum⟩

private lemma weightedGao_spec {A : Set R} (hA : A.Nonempty) :
    0 < weightedGao R M A ∧
      ∀ S : List M, S.length = weightedGao R M A →
        HasWeightedZeroSumSubseqOfLength A (Nat.card M) S :=
  weightedGao_def R M A ▸ Nat.sInf_mem (weightedGaoSet_nonempty (R := R) (M := M) hA)

variable (R M) in
theorem weightedGao_pos {A : Set R} (hA : A.Nonempty) : 0 < weightedGao R M A :=
  (weightedGao_spec (R := R) (M := M) hA).1

variable (R M) in
theorem one_le_weightedGao {A : Set R} (hA : A.Nonempty) : 1 ≤ weightedGao R M A :=
  weightedGao_pos R M hA

theorem hasWeightedZeroSumSubseqOfLength_of_weightedGao_le {A : Set R} (hA : A.Nonempty)
    {S : List M} (h : weightedGao R M A ≤ S.length) :
    HasWeightedZeroSumSubseqOfLength A (Nat.card M) S :=
  ((weightedGao_spec (R := R) (M := M) hA).2 _ (List.length_take_of_le h)).mono
    (List.take_sublist _ _)

theorem weightedGao_le_iff {A : Set R} (hA : A.Nonempty) {k : ℕ} :
    weightedGao R M A ≤ k ↔
      0 < k ∧ ∀ S : List M, S.length = k → HasWeightedZeroSumSubseqOfLength A (Nat.card M) S :=
  ⟨fun h ↦ ⟨(weightedGao_pos R M hA).trans_le h, fun _ hS ↦
    hasWeightedZeroSumSubseqOfLength_of_weightedGao_le hA (h.trans_eq hS.symm)⟩,
   fun h ↦ weightedGao_def R M A ▸ Nat.sInf_le h⟩

theorem lt_weightedGao_iff {A : Set R} (hA : A.Nonempty) {k : ℕ} :
    k < weightedGao R M A ↔
      ∃ S : List M, S.length = k ∧ ¬ HasWeightedZeroSumSubseqOfLength A (Nat.card M) S := by
  rcases eq_or_ne k 0 with rfl | hk
  · refine ⟨fun _ ↦ ⟨[], rfl, fun h ↦ ?_⟩, fun _ ↦ weightedGao_pos R M hA⟩
    have hle := h.le_length
    have hpos : 0 < Nat.card M := Nat.card_pos
    simp at hle
    omega
  · rw [← not_le, weightedGao_le_iff hA]; push Not
    exact ⟨fun h ↦ h (Nat.pos_of_ne_zero hk), fun h _ ↦ h⟩

theorem weightedGao_eq_iff {A : Set R} (hA : A.Nonempty) {k : ℕ} :
    weightedGao R M A = k ↔
      0 < k ∧ (∀ S : List M, S.length = k → HasWeightedZeroSumSubseqOfLength A (Nat.card M) S) ∧
        (∃ S : List M, S.length = k - 1 ∧ ¬ HasWeightedZeroSumSubseqOfLength A (Nat.card M) S) := by
  refine ⟨?_, fun ⟨hk, hall, hex⟩ ↦ ?_⟩
  · rintro rfl
    refine ⟨weightedGao_pos R M hA,
      fun _ hS ↦ hasWeightedZeroSumSubseqOfLength_of_weightedGao_le hA hS.ge, ?_⟩
    rw [← lt_weightedGao_iff hA]; have hpos := weightedGao_pos R M hA; omega
  · have hle := (weightedGao_le_iff hA).mpr ⟨hk, hall⟩
    have hlt := (lt_weightedGao_iff hA).mpr hex
    omega

variable (R M) in
theorem exists_not_hasWeightedZeroSumSubseqOfLength_sub_one {A : Set R} (hA : A.Nonempty) :
    ∃ S : List M, S.length = weightedGao R M A - 1 ∧
      ¬ HasWeightedZeroSumSubseqOfLength A (Nat.card M) S :=
  ((weightedGao_eq_iff (R := R) (M := M) hA).mp rfl).2.2

variable (R M) in
theorem weightedGao_antitone {A₁ A₂ : Set R} (hA₁ : A₁.Nonempty) (hsub : A₁ ⊆ A₂) :
    weightedGao R M A₂ ≤ weightedGao R M A₁ := by
  rw [weightedGao_le_iff (hA₁.mono hsub)]
  exact ⟨weightedGao_pos R M hA₁, fun S hS ↦
    ((weightedGao_spec (R := R) (M := M) hA₁).2 S hS).mono_weights hsub⟩

variable (R M) in
/-- Basic chain of inequalities `D_A(M) ≤ C_A(M) ≤ |M|` for any finite `R`-module `M` and
nonempty weight set `A ⊆ R`. -/
theorem weightedDavenport_le_weightedConsecZeroSum_le_card {A : Set R} (hA : A.Nonempty) :
    Module.weightedDavenport R M A ≤ Module.weightedConsecZeroSum R M A ∧
      Module.weightedConsecZeroSum R M A ≤ Nat.card M :=
  ⟨Module.weightedDavenport_le_weightedConsecZeroSum R M hA,
   Module.weightedConsecZeroSum_le_card R M hA⟩

variable (R M) in
/-- Lower bound `D_A(M) + |M| - 1 ≤ E_A(M)` relating the `A`-weighted Davenport and Gao
constants of any finite `R`-module `M` for nonempty `A ⊆ R`. -/
theorem weightedDavenport_add_card_sub_one_le_weightedGao {A : Set R} (hA : A.Nonempty) :
    Module.weightedDavenport R M A + Nat.card M - 1 ≤ weightedGao R M A := by
  have hd_pos : 0 < Module.weightedDavenport R M A := Module.weightedDavenport_pos R M hA
  have hn_pos : 0 < Nat.card M := Nat.card_pos
  obtain ⟨S₀, hS₀_len, hS₀_not⟩ := Module.exists_not_hasWeightedZeroSumSubseq_sub_one R M hA
  let Z : List M := List.replicate (Nat.card M - 1) 0
  let S : List M := S₀ ++ Z
  have hS_len : S.length = Module.weightedDavenport R M A + Nat.card M - 2 := by
    simp only [S, Z, List.length_append, hS₀_len, List.length_replicate]
    omega
  suffices hnot : ¬ HasWeightedZeroSumSubseqOfLength A (Nat.card M) S by
    have hlt := (lt_weightedGao_iff (R := R) (M := M) hA).mpr ⟨S, hS_len, hnot⟩
    omega
  rintro ⟨T, hT_len, hT_sub, a, ha, hsum⟩
  obtain ⟨T₀, T₁, hT_eq, hT₀, hT₁⟩ := List.sublist_append_iff.mp hT_sub
  have hT₁_le : T₁.length ≤ Nat.card M - 1 := by
    simpa [Z] using hT₁.length_le
  have hT₀_pos : 0 < T₀.length := by
    have hlen_sum : T₀.length + T₁.length = Nat.card M := by
      rw [← List.length_append, ← hT_eq, hT_len]
    omega
  have hT₁_zero : ∀ j : Fin T₁.length, T₁[j.1] = 0 := fun j ↦
    List.eq_of_mem_replicate (hT₁.subset (List.getElem_mem j.2))
  let a₀ : Fin T₀.length → R := fun i ↦
    a ⟨i.1, by rw [hT_eq, List.length_append]; omega⟩
  have ha₀ : ∀ i, a₀ i ∈ A := fun i ↦ ha _
  have hsum₀ : ∑ i : Fin T₀.length, a₀ i • T₀[i] = 0 := by
    have hcast :
        ∑ i : Fin (T₀ ++ T₁).length,
          a (i.cast (by rw [hT_eq])) • (T₀ ++ T₁)[i] = 0 := by
      refine (Fintype.sum_equiv (finCongr (by rw [hT_eq])) _ _ fun i ↦ ?_).trans hsum
      simp [hT_eq]
    have hsplit :
        ∑ i : Fin (T₀.length + T₁.length),
          a (i.cast (by rw [hT_eq, List.length_append])) • (T₀ ++ T₁)[i.1] = 0 := by
      refine (Fintype.sum_equiv (finCongr List.length_append.symm) _ _ fun i ↦ ?_).trans hcast
      simp
    rw [Fin.sum_univ_add] at hsplit
    have hright :
        ∑ j : Fin T₁.length,
          a ((Fin.natAdd T₀.length j).cast (by rw [hT_eq, List.length_append])) •
            (T₀ ++ T₁)[(Fin.natAdd T₀.length j).1] = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hge : T₀.length ≤ T₀.length + j.1 := Nat.le_add_right _ _
      simp [List.getElem_append_right hge, hT₁_zero j]
    have hleft :
        ∑ i : Fin T₀.length,
          a ((Fin.castAdd T₁.length i).cast (by rw [hT_eq, List.length_append])) •
            (T₀ ++ T₁)[(Fin.castAdd T₁.length i).1] =
        ∑ i : Fin T₀.length, a₀ i • T₀[i] := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Fin.getElem_fin, Fin.val_castAdd, List.getElem_append_left i.2, a₀]
      congr 2
    rw [hleft, hright, add_zero] at hsplit
    exact hsplit
  exact hS₀_not ⟨T₀, List.length_pos_iff.mp hT₀_pos, hT₀, a₀, ha₀, hsum₀⟩

end WeightedGaoFinite

section ExtremalPredicates

/-- A sequence `S` in `ZMod n` is **`E`-extremal for `A`** if it has length `E_A(n) - 1` and
contains no `A`-weighted zero-sum subsequence of length `n`. -/
def IsEExtremal (n : ℕ) (A : Set (ZMod n)) (S : List (ZMod n)) : Prop :=
  S.length = weightedGao (ZMod n) (ZMod n) A - 1 ∧
    ¬ HasWeightedZeroSumSubseqOfLength A n S

theorem isEExtremal_def (n : ℕ) (A : Set (ZMod n)) (S : List (ZMod n)) :
    IsEExtremal n A S =
      (S.length = weightedGao (ZMod n) (ZMod n) A - 1 ∧
        ¬ HasWeightedZeroSumSubseqOfLength A n S) := rfl

@[grind =]
theorem isEExtremal_iff {n : ℕ} {A : Set (ZMod n)} {S : List (ZMod n)} :
    IsEExtremal n A S ↔
      S.length = weightedGao (ZMod n) (ZMod n) A - 1 ∧
        ¬ HasWeightedZeroSumSubseqOfLength A n S := Iff.rfl

/-- A sequence `S` in `ZMod n` is **`C`-extremal for `A`** if it has length `C_A(n) - 1` and
contains no consecutive `A`-weighted zero-sum subsequence. -/
def IsCExtremal (n : ℕ) (A : Set (ZMod n)) (S : List (ZMod n)) : Prop :=
  S.length = Module.weightedConsecZeroSum (ZMod n) (ZMod n) A - 1 ∧
    ¬ S.HasWeightedConsecZeroSum A

theorem isCExtremal_def (n : ℕ) (A : Set (ZMod n)) (S : List (ZMod n)) :
    IsCExtremal n A S =
      (S.length = Module.weightedConsecZeroSum (ZMod n) (ZMod n) A - 1 ∧
        ¬ S.HasWeightedConsecZeroSum A) := rfl

@[grind =]
theorem isCExtremal_iff {n : ℕ} {A : Set (ZMod n)} {S : List (ZMod n)} :
    IsCExtremal n A S ↔
      S.length = Module.weightedConsecZeroSum (ZMod n) (ZMod n) A - 1 ∧
        ¬ S.HasWeightedConsecZeroSum A := Iff.rfl

/-- A sequence `S` in `ZMod n` is **`D`-extremal for `A`** if it has length `D_A(n) - 1` and
contains no `A`-weighted zero-sum subsequence. -/
def IsDExtremal (n : ℕ) (A : Set (ZMod n)) (S : List (ZMod n)) : Prop :=
  S.length = Module.weightedDavenport (ZMod n) (ZMod n) A - 1 ∧
    ¬ S.HasWeightedZeroSumSubseq A

theorem isDExtremal_def (n : ℕ) (A : Set (ZMod n)) (S : List (ZMod n)) :
    IsDExtremal n A S =
      (S.length = Module.weightedDavenport (ZMod n) (ZMod n) A - 1 ∧
        ¬ S.HasWeightedZeroSumSubseq A) := rfl

@[grind =]
theorem isDExtremal_iff {n : ℕ} {A : Set (ZMod n)} {S : List (ZMod n)} :
    IsDExtremal n A S ↔
      S.length = Module.weightedDavenport (ZMod n) (ZMod n) A - 1 ∧
        ¬ S.HasWeightedZeroSumSubseq A := Iff.rfl

end ExtremalPredicates

/-! ### 2. Product-Module Lower Bounds for `C_A` and `D_A` -/

section ProductModules

/-- Componentwise scalar action of `R × R'` on `M × N`. -/
scoped instance instSMulProd {R R' M N : Type*}
    [SMul R M] [SMul R' N] : SMul (R × R') (M × N) where
  smul r x := (r.1 • x.1, r.2 • x.2)

/-- Product module structure on `M × N` over the product semiring `R × R'`. -/
scoped instance instModuleProd {R R' M N : Type*}
    [Semiring R] [Semiring R'] [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R' N] :
    Module (R × R') (M × N) where
  one_smul _ := Prod.ext (one_smul _ _) (one_smul _ _)
  mul_smul _ _ _ := Prod.ext (mul_smul _ _ _) (mul_smul _ _ _)
  smul_zero _ := Prod.ext (smul_zero _) (smul_zero _)
  smul_add _ _ _ := Prod.ext (smul_add _ _ _) (smul_add _ _ _)
  add_smul _ _ _ := Prod.ext (add_smul _ _ _) (add_smul _ _ _)
  zero_smul _ := Prod.ext (zero_smul _ _) (zero_smul _ _)

open scoped Papers.arxiv_2203_02665

private lemma fst_sum_fin {M N : Type*} [AddCommMonoid M] [AddCommMonoid N] {k : ℕ}
    (f : Fin k → M × N) : (∑ i : Fin k, f i).1 = ∑ i : Fin k, (f i).1 :=
  map_sum (AddMonoidHom.fst M N) f Finset.univ

private lemma snd_sum_fin {M N : Type*} [AddCommMonoid M] [AddCommMonoid N] {k : ℕ}
    (f : Fin k → M × N) : (∑ i : Fin k, f i).2 = ∑ i : Fin k, (f i).2 :=
  map_sum (AddMonoidHom.snd M N) f Finset.univ

private lemma map_zero_mk_filterMap_sum_elim {M N : Type*} [Zero M] :
    ∀ {L : List ((M × N) ⊕ (M × N))}, (∀ p, Sum.inr p ∈ L → p.1 = 0) →
      ((L.map (Sum.elim (fun p ↦ Sum.inl p.1) (fun p ↦ Sum.inr p.2))).filterMap
        (@Sum.getRight? M N)).map (fun y : N ↦ ((0 : M), y)) =
        L.filterMap (@Sum.getRight? (M × N) (M × N))
  | [], _ => rfl
  | Sum.inl _ :: zs, h => by
    simp only [List.map_cons, Sum.elim_inl, List.filterMap_cons, Sum.getRight?_inl]
    exact map_zero_mk_filterMap_sum_elim fun p hp ↦ h p (List.mem_cons_of_mem _ hp)
  | Sum.inr p :: zs, h => by
    have hp0 : p.1 = 0 := h p (List.mem_cons_self ..)
    have hp_eq : ((0 : M), p.2) = p := Prod.ext hp0.symm rfl
    simp only [List.map_cons, Sum.elim_inr, List.filterMap_cons, Sum.getRight?_inr,
      List.map_cons, hp_eq]
    congr 1
    exact map_zero_mk_filterMap_sum_elim fun q hq ↦ h q (List.mem_cons_of_mem _ hq)

private lemma isWeightedZeroSum_congr {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {A : Set R} {S₁ S₂ : List M} (h : S₁ = S₂) (hS : S₁.IsWeightedZeroSum A) :
    S₂.IsWeightedZeroSum A := h ▸ hS

private lemma getElem_map_fin {α β : Type*} (f : α → β) (l : List α) (i : Fin (l.map f).length) :
    (l.map f)[i] = f l[i.1] := List.getElem_map _

private lemma filterMap_getRight_inl {M N : Type*} :
    ∀ (L : List M), (L.map (@Sum.inl M N)).filterMap (@Sum.getRight? M N) = []
  | [] => rfl
  | _ :: xs => filterMap_getRight_inl xs

private lemma filterMap_getRight_inr {M N : Type*} :
    ∀ (L : List N), (L.map (@Sum.inr M N)).filterMap (@Sum.getRight? M N) = L
  | [] => rfl
  | y :: ys => by simp [filterMap_getRight_inr ys]

private lemma fst_isWeightedZeroSum_of_tagged {R R' M N : Type*} [Semiring R] [Semiring R']
    [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R' N]
    {A : Set R} {B : Set R'} {U : List M}
    (hU : (U.map (fun x : M ↦ (x, (0 : N)))).IsWeightedZeroSum (A ×ˢ B)) :
    U.IsWeightedZeroSum A := by
  rcases hU with ⟨w, hw, hzero⟩
  have hlen : (U.map fun x : M ↦ (x, (0 : N))).length = U.length := List.length_map _
  refine ⟨fun i ↦ (w (i.cast hlen.symm)).1, fun i ↦ (hw _).1, ?_⟩
  have hfst := congrArg Prod.fst hzero
  rw [fst_sum_fin] at hfst
  refine (Fintype.sum_equiv (finCongr hlen).symm _ _ fun i ↦ ?_).trans hfst
  rw [getElem_map_fin]
  rfl

private lemma snd_isWeightedZeroSum_of_filterMap {R R' M N : Type*} [Semiring R] [Semiring R']
    [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R' N]
    {A : Set R} {B : Set R'} {L : List (M ⊕ N)}
    (hL : (L.map (Sum.elim (fun x ↦ (x, (0 : N))) (fun y ↦ ((0 : M), y)))).IsWeightedZeroSum
      (A ×ˢ B)) :
    (L.filterMap (@Sum.getRight? M N)).IsWeightedZeroSum B := by
  rcases hL with ⟨w, hw, hzero⟩
  have hsnd := congrArg Prod.snd hzero
  rw [snd_sum_fin] at hsnd
  have aux : ∀ {K : List (M ⊕ N)} (a : Fin K.length → R × R'),
      (∀ i, a i ∈ A ×ˢ B) →
      ∃ b : Fin (K.filterMap (@Sum.getRight? M N)).length → R',
        (∀ j, b j ∈ B) ∧
        (∑ j : Fin (K.filterMap (@Sum.getRight? M N)).length,
          b j • (K.filterMap (@Sum.getRight? M N))[j]) =
        ∑ i : Fin K.length, (a i).2 • (Sum.elim (fun _ : M ↦ (0 : N)) id K[i]) := by
    intro K
    induction K with
    | nil =>
      intro _ _
      exact ⟨Fin.elim0, fun j ↦ (Nat.not_lt_zero j.1 j.2).elim,
        (Finset.sum_eq_zero fun j _ ↦ (Nat.not_lt_zero j.1 j.2).elim).trans
          (Finset.sum_eq_zero fun i _ ↦ (Nat.not_lt_zero i.1 i.2).elim).symm⟩
    | cons z zs ih =>
      intro a ha
      obtain ⟨b, hb, hbsum⟩ := ih (fun i ↦ a i.succ) (fun i ↦ ha i.succ)
      cases z with
      | inl x =>
        refine ⟨b, hb, hbsum.trans ?_⟩
        simp only [List.length_cons]
        rw [Fin.sum_univ_succ]
        change _ = (a 0).2 • (0 : N) + _
        rw [smul_zero, zero_add]
        rfl
      | inr y =>
        let b' : Fin ((zs.filterMap (@Sum.getRight? M N)).length + 1) → R' :=
          Fin.cases (motive := fun _ ↦ R') (a 0).2 b
        refine ⟨b', Fin.cases (motive := fun _ ↦ _ ∈ B) (ha 0).2 hb, ?_⟩
        change ∑ j : Fin ((zs.filterMap (@Sum.getRight? M N)).length + 1),
          b' j • (y :: zs.filterMap (@Sum.getRight? M N))[j] =
          ∑ i : Fin (zs.length + 1),
            (a i).2 • (Sum.elim (fun _ : M ↦ (0 : N)) id (Sum.inr y :: zs)[i])
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
        change (a 0).2 • y + ∑ i : Fin (zs.filterMap (@Sum.getRight? M N)).length,
          b i • (zs.filterMap (@Sum.getRight? M N))[i] = (a 0).2 • y + _
        rw [hbsum]
        rfl
  let a : Fin L.length → R × R' := fun i ↦ w (i.cast (List.length_map _).symm)
  obtain ⟨b, hb, hbsum⟩ := aux a (fun i ↦ hw _)
  refine ⟨b, hb, hbsum.trans ?_⟩
  have heqv : (L.map (Sum.elim (fun x ↦ (x, (0 : N))) (fun y ↦ ((0 : M), y)))).length =
      L.length := List.length_map _
  refine (Fintype.sum_equiv (Equiv.symm (finCongr heqv)) _ _ fun i ↦ ?_).trans hsnd
  simp only [a, Fin.getElem_fin, List.getElem_map]
  have hcongr : w (i.cast heqv.symm) = w ((finCongr heqv).symm i) := by congr 1
  rw [hcongr]
  change (w ((finCongr heqv).symm i)).2 • Sum.elim (fun _ : M ↦ (0 : N)) id L[i.1] =
    (w ((finCongr heqv).symm i) • Sum.elim (fun x : M ↦ (x, (0 : N)))
      (fun y : N ↦ ((0 : M), y)) L[i.1]).2
  cases hL_i : L[i.1] <;> rfl

/-- Supermultiplicativity of `C_A` for products of modules over distinct rings:
`C_{A × B}(M × N) ≥ C_A(M) * C_B(N)`. -/
theorem weightedConsecZeroSum_prod_ge_mul {R R' M N : Type*} [Semiring R] [Semiring R']
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R' N] [Finite M] [Finite N]
    {A : Set R} {B : Set R'} :
    Module.weightedConsecZeroSum R M A * Module.weightedConsecZeroSum R' N B ≤
      Module.weightedConsecZeroSum (R × R') (M × N) (A ×ˢ B) := by
  by_cases hA : A.Nonempty
  · by_cases hB : B.Nonempty
    · have hAB : (A ×ˢ B).Nonempty := hA.prod hB
      set k := Module.weightedConsecZeroSum R M A
      set l := Module.weightedConsecZeroSum R' N B
      have hk_pos : 0 < k := Module.weightedConsecZeroSum_pos R M hA
      have hl_pos : 0 < l := Module.weightedConsecZeroSum_pos R' N hB
      obtain ⟨S₁, hS₁_len, hno₁⟩ := Module.exists_not_hasWeightedConsecZeroSum_sub_one R M hA
      obtain ⟨S₂, hS₂_len, hno₂⟩ := Module.exists_not_hasWeightedConsecZeroSum_sub_one R' N hB
      let Tseq : List ((M × N) ⊕ (M × N)) :=
        taggedInterleave (S₁.map fun x ↦ (x, 0)) (S₂.map fun y ↦ (0, y))
      let S : List (M × N) := Tseq.map (Sum.elim id id)
      have hS_len : S.length = k * l - 1 := by
        have h1 := taggedInterleave_length_add_one (S₁.map fun x : M ↦ (x, (0 : N)))
          (S₂.map fun y : N ↦ ((0 : M), y))
        simp only [List.length_map, hS₁_len, hS₂_len] at h1
        have hS1 : S.length + 1 = k * l := by
          calc
            S.length + 1 = Tseq.length + 1 := by simp [S]
            _ = (l - 1 + 1) * (k - 1 + 1) := h1
            _ = l * k := by rw [Nat.sub_add_cancel hl_pos, Nat.sub_add_cancel hk_pos]
            _ = k * l := mul_comm l k
        omega
      suffices hnot : ¬ S.HasWeightedConsecZeroSum (A ×ˢ B) by
        have hlt := (Module.lt_weightedConsecZeroSum_iff (R := R × R') (M := M × N) hAB).mpr
          ⟨S, hS_len, hnot⟩
        omega
      rintro ⟨T, hTne, hTinf, hTsum⟩
      obtain ⟨T_tag, hT_inf_tag, hT_map⟩ := exists_infix_of_infix_map (Sum.elim id id) hTinf
      by_cases hinr : ∃ y, Sum.inr y ∈ T_tag
      · rcases hinr with ⟨y, hy⟩
        let U := T_tag.filterMap (@Sum.getRight? (M × N) (M × N))
        have hUne : U ≠ [] := List.ne_nil_of_mem (List.mem_filterMap.mpr ⟨Sum.inr y, hy, rfl⟩)
        have hUinf : U <:+: S₂.map (fun y : N ↦ ((0 : M), y)) := by
          rcases hT_inf_tag with ⟨L, R_l, hLR⟩
          refine ⟨L.filterMap (@Sum.getRight? (M × N) (M × N)),
            R_l.filterMap (@Sum.getRight? (M × N) (M × N)), ?_⟩
          rw [← List.filterMap_append, ← List.filterMap_append, hLR]
          exact filterMap_taggedInterleave_getRight _ _
        obtain ⟨U₂, hU₂_inf, hU₂_map⟩ :=
          exists_infix_of_infix_map (fun y : N ↦ ((0 : M), y)) hUinf
        have hU₂_ne : U₂ ≠ [] := fun h ↦ hUne (by rw [← hU₂_map, h, List.map_nil])
        let T_mn : List (M ⊕ N) := T_tag.map (Sum.elim (fun p ↦ Sum.inl p.1) (fun p ↦ Sum.inr p.2))
        have hinr_zero : ∀ p : M × N, Sum.inr p ∈ T_tag → p.1 = 0 := by
          intro p hp
          have hq_mem : Sum.inr p ∈ Tseq := hT_inf_tag.subset hp
          have hq_fm : p ∈ Tseq.filterMap (@Sum.getRight? (M × N) (M × N)) :=
            List.mem_filterMap.mpr ⟨Sum.inr p, hq_mem, rfl⟩
          rw [filterMap_taggedInterleave_getRight] at hq_fm
          rcases List.mem_map.mp hq_fm with ⟨y', _, rfl⟩
          rfl
        have hT_mn_map :
            T_mn.map (Sum.elim (fun x : M ↦ (x, (0 : N))) (fun y : N ↦ ((0 : M), y))) = T := by
          rw [← hT_map]
          simp only [T_mn, List.map_map]
          refine List.map_congr_left fun z hz ↦ ?_
          cases z with
          | inl p =>
            have hp : p ∈ S₁.map (fun x : M ↦ (x, (0 : N))) :=
              mem_inl_taggedInterleave (hT_inf_tag.subset hz)
            rcases List.mem_map.mp hp with ⟨x, _, rfl⟩
            rfl
          | inr q =>
            exact Prod.ext (hinr_zero q hz).symm rfl
        have hfm_eq : T_mn.filterMap (@Sum.getRight? M N) = U₂ := by
          have h1 : (T_mn.filterMap (@Sum.getRight? M N)).map (fun y : N ↦ ((0 : M), y)) = U :=
            map_zero_mk_filterMap_sum_elim hinr_zero
          have hinj : Function.Injective (fun y : N ↦ ((0 : M), y)) := fun _ _ h ↦ (Prod.mk.inj h).2
          exact List.map_injective_iff.mpr hinj (h1.trans hU₂_map.symm)
        have hU₂_wzs : U₂.IsWeightedZeroSum B := by
          rw [← hfm_eq]
          exact snd_isWeightedZeroSum_of_filterMap (isWeightedZeroSum_congr hT_mn_map.symm hTsum)
        exact hno₂ ⟨U₂, hU₂_ne, hU₂_inf, hU₂_wzs⟩
      · push Not at hinr
        have hT_G1 : T_tag <:+: (S₁.map fun x : M ↦ (x, (0 : N))).map Sum.inl :=
          infix_taggedInterleave_of_no_inr _ hT_inf_tag hinr
        obtain ⟨U₀, hU₀_inf, hU₀_map⟩ := exists_infix_of_infix_map Sum.inl hT_G1
        have hTU₀ : T = U₀ := by
          rw [← hT_map, ← hU₀_map, List.map_map]
          simp
        have hU₀_ne : U₀ ≠ [] := hTU₀ ▸ hTne
        obtain ⟨U₁, hU₁_inf, hU₁_map⟩ :=
          exists_infix_of_infix_map (fun x : M ↦ (x, (0 : N))) hU₀_inf
        have hU₁_ne : U₁ ≠ [] := fun h ↦ hU₀_ne (by rw [← hU₁_map, h, List.map_nil])
        have hU₁_wzs : U₁.IsWeightedZeroSum A :=
          fst_isWeightedZeroSum_of_tagged
            (isWeightedZeroSum_congr (hTU₀.trans hU₁_map.symm) hTsum)
        exact hno₁ ⟨U₁, hU₁_ne, hU₁_inf, hU₁_wzs⟩
    · have hB_eq : B = ∅ := Set.not_nonempty_iff_eq_empty.mp hB
      subst hB_eq
      simp
  · have hA_eq : A = ∅ := Set.not_nonempty_iff_eq_empty.mp hA
    subst hA_eq
    simp

/-- Supermultiplicativity of `C_A` for products of modules over the same ring:
`C_A(M × N) ≥ C_A(M) * C_A(N)`. -/
theorem weightedConsecZeroSum_prod_same_ge_mul {R M N : Type*} [Semiring R] [AddCommGroup M]
    [AddCommGroup N] [Module R M] [Module R N] [Finite M] [Finite N] {A : Set R} :
    Module.weightedConsecZeroSum R M A * Module.weightedConsecZeroSum R N A ≤
      Module.weightedConsecZeroSum R (M × N) A := by
  by_cases hA : A.Nonempty
  · have hdiag :
        Module.weightedConsecZeroSum (R × R) (M × N) (A ×ˢ A) ≤
          Module.weightedConsecZeroSum R (M × N) A := by
      rw [Module.weightedConsecZeroSum_le_iff (hA.prod hA)]
      refine ⟨Module.weightedConsecZeroSum_pos R (M × N) hA, fun S hS ↦ ?_⟩
      obtain ⟨T, hTne, hTinf, a, ha, hsum⟩ :=
        Module.hasWeightedConsecZeroSum_of_weightedConsecZeroSum_le hA hS.ge
      refine ⟨T, hTne, hTinf, fun i ↦ (a i, a i), fun i ↦ ⟨ha i, ha i⟩, ?_⟩
      have hpt : ∀ i : Fin T.length, (a i, a i) • T[i] = a i • T[i] := fun _ ↦ rfl
      simpa only [hpt] using hsum
    exact (weightedConsecZeroSum_prod_ge_mul (R := R) (R' := R) (M := M) (N := N)
      (A := A) (B := A)).trans hdiag
  · have hA_eq : A = ∅ := Set.not_nonempty_iff_eq_empty.mp hA
    subst hA_eq
    simp

/-- Superadditivity of `D_A` for products of modules over distinct rings:
`D_{A × B}(M × N) ≥ D_A(M) + D_B(N) - 1`. -/
theorem weightedDavenport_prod_ge_add_sub_one {R R' M N : Type*} [Semiring R] [Semiring R']
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R' N] [Finite M] [Finite N]
    {A : Set R} {B : Set R'} (hA : A.Nonempty) (hB : B.Nonempty) :
    Module.weightedDavenport R M A + Module.weightedDavenport R' N B - 1 ≤
      Module.weightedDavenport (R × R') (M × N) (A ×ˢ B) := by
  have hAB : (A ×ˢ B).Nonempty := hA.prod hB
  set k := Module.weightedDavenport R M A
  set l := Module.weightedDavenport R' N B
  have hk_pos : 0 < k := Module.weightedDavenport_pos R M hA
  have hl_pos : 0 < l := Module.weightedDavenport_pos R' N hB
  obtain ⟨S₁, hS₁_len, hno₁⟩ := Module.exists_not_hasWeightedZeroSumSubseq_sub_one R M hA
  obtain ⟨S₂, hS₂_len, hno₂⟩ := Module.exists_not_hasWeightedZeroSumSubseq_sub_one R' N hB
  let S : List (M × N) := S₁.map (fun x ↦ (x, 0)) ++ S₂.map (fun y ↦ (0, y))
  have hS_len : S.length = k + l - 2 := by
    simp only [S, List.length_append, List.length_map, hS₁_len, hS₂_len]
    omega
  suffices hnot : ¬ S.HasWeightedZeroSumSubseq (A ×ˢ B) by
    have hlt := (Module.lt_weightedDavenport_iff (R := R × R') (M := M × N) hAB).mpr
      ⟨S, hS_len, hnot⟩
    omega
  rintro ⟨T, hTne, hTsub, w, hw, hsum⟩
  obtain ⟨T₁', T₂', hT_eq, hT₁', hT₂'⟩ := List.sublist_append_iff.mp hTsub
  obtain ⟨U₁, hU₁, rfl⟩ := exists_sublist_of_sublist_map (fun x : M ↦ (x, (0 : N))) hT₁'
  obtain ⟨U₂, hU₂, rfl⟩ := exists_sublist_of_sublist_map (fun y : N ↦ ((0 : M), y)) hT₂'
  by_cases hU₂_nil : U₂ = []
  · subst hU₂_nil
    simp only [List.map_nil, List.append_nil] at hT_eq
    have hU₁_ne : U₁ ≠ [] := fun h ↦ hTne (by rw [hT_eq, h, List.map_nil])
    exact hno₁ ⟨U₁, hU₁_ne, hU₁,
      fst_isWeightedZeroSum_of_tagged (isWeightedZeroSum_congr hT_eq ⟨w, hw, hsum⟩)⟩
  · let L : List (M ⊕ N) := U₁.map Sum.inl ++ U₂.map Sum.inr
    have hL_map :
        L.map (Sum.elim (fun x : M ↦ (x, (0 : N))) (fun y : N ↦ ((0 : M), y))) = T := by
      rw [hT_eq]
      simp [L, List.map_append, List.map_map, Function.comp_def]
    have hfm : L.filterMap (@Sum.getRight? M N) = U₂ := by
      dsimp only [L]
      rw [List.filterMap_append, filterMap_getRight_inl, filterMap_getRight_inr, List.nil_append]
    have hU₂_wzs : U₂.IsWeightedZeroSum B := by
      rw [← hfm]
      exact snd_isWeightedZeroSum_of_filterMap (isWeightedZeroSum_congr hL_map.symm ⟨w, hw, hsum⟩)
    exact hno₂ ⟨U₂, hU₂_nil, hU₂, hU₂_wzs⟩

/-- Superadditivity of `D_A` for products of modules over the same ring:
`D_A(M × N) ≥ D_A(M) + D_A(N) - 1`. -/
theorem weightedDavenport_prod_same_ge_add_sub_one {R M N : Type*} [Semiring R] [AddCommGroup M]
    [AddCommGroup N] [Module R M] [Module R N] [Finite M] [Finite N] {A : Set R}
    (hA : A.Nonempty) :
    Module.weightedDavenport R M A + Module.weightedDavenport R N A - 1 ≤
      Module.weightedDavenport R (M × N) A := by
  have hdiag :
      Module.weightedDavenport (R × R) (M × N) (A ×ˢ A) ≤
        Module.weightedDavenport R (M × N) A := by
    rw [Module.weightedDavenport_le_iff (hA.prod hA)]
    refine ⟨Module.weightedDavenport_pos R (M × N) hA, fun S hS ↦ ?_⟩
    obtain ⟨T, hTne, hTsub, a, ha, hsum⟩ :=
      Module.hasWeightedZeroSumSubseq_of_weightedDavenport_le hA hS.ge
    refine ⟨T, hTne, hTsub, fun i ↦ (a i, a i), fun i ↦ ⟨ha i, ha i⟩, ?_⟩
    have hpt : ∀ i : Fin T.length, (a i, a i) • T[i] = a i • T[i] := fun _ ↦ rfl
    simpa only [hpt] using hsum
  exact (weightedDavenport_prod_ge_add_sub_one (R := R) (R' := R) (M := M) (N := N) hA hA).trans
    hdiag

end ProductModules

end Papers.arxiv_2203_02665

end
