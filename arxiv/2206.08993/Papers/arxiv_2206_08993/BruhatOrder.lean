module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianping Pan, Tianyi Yu, "A Bijection
   Between K-Kohnert Diagrams and Reverse Set-Valued Tableaux", arXiv:2206.08993,
   https://arxiv.org/abs/2206.08993, DOI: https://doi.org/10.37236/11434. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.KeyPolynomial.KKohnert
public import PaperLib.Combinatorics.KeyPolynomial.Lascoux
import PaperLib.Combinatorics.KeyPolynomial.KohnertPlacement

/-!
# Bruhat Order on Weak Compositions

This module formalizes Subsection 4.1 (*Bruhat order*,
`main.tex`, lines 962–1370) of Jianping Pan and Tianyi Yu,
*A bijection between $K$-Kohnert diagrams and reverse set-valued tableaux* (`arXiv:2206.08993`).

We define the Bruhat partial order on weak compositions `Fin n → ℕ` via entrywise comparison of
key tableaux (`CompBruhatLe`), the induced subset Bruhat order (`SubsetBruhatLe`), the greedy
extremal algorithms `compMinAboveOpt` ($m(\alpha, S)$) and `compMaxBelowOpt` ($M(\alpha, S)$),
their existence and optimality characterizations, and their peel-shift duality.

## Main declarations

- `CompBruhatLe`, `compBruhatLe_refl`, `compBruhatLe_trans`, `compBruhatLe_antisymm`,
  `compBruhatLe_iff_galeNatLe`: Bruhat partial order on weak compositions.
- `indicatorComp`, `compSupport`, `peelComp`, `SubsetBruhatLe`, `subsetBruhatLe_tfae`,
  `topSubset`, `botSubset`: indicators, supports, column-`0` peel, subset Bruhat order, and its
  three-way characterization.
- `compMinAboveOpt`, `compMinAbove`, `colSet_keyTableau_compMinAbove`, `compMinAboveOpt_spec`,
  `compMinAboveOpt_isSome_tfae`, `compMinAboveOpt_isSome_iff`: the $m(\alpha, S)$ algorithm,
  `leftKeyStep` column formula, correctness,
  and existence.
- `compMaxBelowOpt`, `compMaxBelow`, `compMaxBelowOpt_spec`, `compMaxBelowOpt_isSome_tfae`,
  `compMaxBelowOpt_isSome_iff`, `compMinAboveOpt_add_iff_compMaxBelowOpt_peel`: the $M(\alpha, S)$
  algorithm, existence, and peel-shift duality.

## Source correspondence

Complete coverage of Subsection 4.1 (`\label{subsection.bruhat}`, lines 962–1370) of
`main.tex` inside `namespace Papers.arxiv_2206_08993`:
- Definitions of Bruhat order, $\mathbbm{1}_S$, $\mathrm{supp}(\alpha)$, and subset Bruhat order
  (lines 969–999): `CompBruhatLe`, `indicatorComp`, `compSupport`, `SubsetBruhatLe`.
- `\label{lem:subset_order}` (lines 1004–1039): `subsetBruhatLe_tfae`.
- `\label{lem:algorithm_lhd}` (lines 1093–1139): `colSet_keyTableau_compMinAbove`.
- Equivalence lemma on $m(\alpha, S)$ termination (lines 1145–1240) and `\label{C: m exists}`
  (lines 1285–1300): `compMinAboveOpt_isSome_tfae`, `compMinAboveOpt_isSome_iff`.
- `\label{m_algorithm}` (lines 1245–1283): `compMinAboveOpt_spec`.
- `\label{C: M exists}` (lines 1312–1327): `compMaxBelowOpt_spec`, `compMaxBelowOpt_isSome_tfae`,
  `compMaxBelowOpt_isSome_iff`.
- `\label{L: m and M}` (lines 1337–1369): `compMinAboveOpt_add_iff_compMaxBelowOpt_peel`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2206_08993

open KeyPolynomial

/-! ### Auxiliary Order, Partition-Count, and Gale Helpers -/

section GaleHelpers

private lemma card_filter_lt_add_ge {n : ℕ} (A : Finset (Fin n)) (m : ℕ) :
    (A.filter fun x : Fin n ↦ x.1 < m).card +
      (A.filter fun x : Fin n ↦ m ≤ x.1).card = A.card := by
  have hd : Disjoint (A.filter fun x : Fin n ↦ x.1 < m)
      (A.filter fun x : Fin n ↦ m ≤ x.1) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ not_le_of_gt h1 h2
  have hu : (A.filter fun x : Fin n ↦ x.1 < m) ∪ (A.filter fun x : Fin n ↦ m ≤ x.1) = A := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun hx ↦ (lt_or_ge x.1 m).elim (fun h ↦ Or.inl ⟨hx, h⟩) fun h ↦ Or.inr ⟨hx, h⟩⟩
  rw [← Finset.card_union_of_disjoint hd, hu]

private lemma descGet_mem {S : Finset ℕ} {i : ℕ} (hi : i < S.card) :
    ReverseSemistandardTableau.descGet S i ∈ S := by
  induction i generalizing S with
  | zero =>
    have hne : S.Nonempty := Finset.card_pos.mp hi
    rw [ReverseSemistandardTableau.descGet_zero, dite_eq_left hne]; exact Finset.max'_mem S hne
  | succ i ih =>
    have hne : S.Nonempty := Finset.card_pos.mp (Nat.zero_lt_of_lt hi)
    rw [ReverseSemistandardTableau.descGet_succ, dite_eq_left hne]
    exact Finset.mem_of_mem_erase
      (ih (by rw [Finset.card_erase_of_mem (Finset.max'_mem S hne)]; omega))

private lemma injOn_descGet (S : Finset ℕ) :
    Set.InjOn (ReverseSemistandardTableau.descGet S) (Finset.range S.card : Set ℕ) := by
  intro i₁ hi₁ i₂ hi₂ heq
  rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
  · exact absurd heq
      (ReverseSemistandardTableau.descGet_strictAnti hlt (Finset.mem_range.mp hi₂)).ne'
  · rfl
  · exact absurd heq
      (ReverseSemistandardTableau.descGet_strictAnti hgt (Finset.mem_range.mp hi₁)).ne

private lemma image_descGet_range (S : Finset ℕ) :
    (Finset.range S.card).image (ReverseSemistandardTableau.descGet S) = S :=
  Finset.eq_of_subset_of_card_le
    (fun _ hx ↦ let ⟨_, hi, h⟩ := Finset.mem_image.mp hx; h ▸ descGet_mem (Finset.mem_range.mp hi))
    (by rw [Finset.card_image_of_injOn (injOn_descGet S), Finset.card_range])

private lemma descGet_le_iff_galeNatLe {A B : Finset ℕ} (hcard : A.card = B.card) :
    (∀ i < A.card, ReverseSemistandardTableau.descGet A i ≤
        ReverseSemistandardTableau.descGet B i) ↔ GaleNatLe A B := by
  have hcnt : ∀ (S : Finset ℕ) (m : ℕ), (S.filter (m ≤ ·)).card =
      ((Finset.range S.card).filter
        fun i ↦ m ≤ ReverseSemistandardTableau.descGet S i).card := by
    intro S m; conv_lhs => rw [← image_descGet_range S]
    rw [Finset.filter_image, Finset.card_image_of_injOn
      ((injOn_descGet S).mono fun _ h ↦ (Finset.mem_filter.mp h).1)]
  refine ⟨fun hle m ↦ ?_, fun hgale i hi ↦ ?_⟩
  · rw [hcnt A m, hcnt B m, ← hcard]
    exact Finset.card_le_card fun i hi ↦ let ⟨hr, hm⟩ := Finset.mem_filter.mp hi
      Finset.mem_filter.mpr ⟨hr, hm.trans (hle i (Finset.mem_range.mp hr))⟩
  · set a := ReverseSemistandardTableau.descGet A i
    have hA_eq : (Finset.range A.card).filter
        (fun j ↦ a ≤ ReverseSemistandardTableau.descGet A j) = Finset.range (i + 1) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨fun ⟨hj, haj⟩ ↦ by_contra fun h ↦ absurd haj (not_le_of_gt
        (ReverseSemistandardTableau.descGet_strictAnti (by omega) hj)), fun hj ↦ ⟨by omega, ?_⟩⟩
      exact (Nat.lt_succ_iff.mp hj).eq_or_lt.elim (fun h ↦ h ▸ le_rfl) fun h ↦
        (ReverseSemistandardTableau.descGet_strictAnti h hi).le
    have hge : i + 1 ≤ ((Finset.range B.card).filter
        fun j ↦ a ≤ ReverseSemistandardTableau.descGet B j).card := by
      have h1 := hgale a; rw [hcnt A a, hA_eq, Finset.card_range, hcnt B a] at h1; exact h1
    by_contra hlt; push Not at hlt
    have hsub : (Finset.range B.card).filter
        (fun j ↦ a ≤ ReverseSemistandardTableau.descGet B j) ⊆ Finset.range i := fun j hj ↦ by
      rcases Finset.mem_filter.mp hj with ⟨hjB, hja⟩
      refine Finset.mem_range.mpr (by_contra fun hij ↦ ?_)
      have hle' : ReverseSemistandardTableau.descGet B j ≤
          ReverseSemistandardTableau.descGet B i :=
        (Nat.le_of_not_lt hij).eq_or_lt.elim (fun h ↦ h ▸ le_rfl) fun h ↦
          (ReverseSemistandardTableau.descGet_strictAnti h (Finset.mem_range.mp hjB)).le
      exact not_lt_of_ge (hja.trans hle') hlt
    have := (Finset.card_le_card hsub).trans_eq (Finset.card_range i); omega

private lemma galeNatLe_iff_forall_mem (A B : Finset ℕ) :
    GaleNatLe A B ↔ ∀ a ∈ A, (A.filter (a ≤ ·)).card ≤ (B.filter (a ≤ ·)).card := by
  refine ⟨fun h a _ ↦ h a, fun h m ↦ ?_⟩
  by_cases hne : (A.filter (m ≤ ·)).Nonempty
  · set a := (A.filter (m ≤ ·)).min' hne
    have ha := Finset.mem_filter.mp (Finset.min'_mem _ hne)
    have hA : A.filter (m ≤ ·) = A.filter (a ≤ ·) := by
      ext x; simp only [Finset.mem_filter]
      exact ⟨fun hx ↦ ⟨hx.1, Finset.min'_le _ x (Finset.mem_filter.mpr hx)⟩,
        fun ⟨hx, hax⟩ ↦ ⟨hx, ha.2.trans hax⟩⟩
    rw [hA]
    exact (h a ha.1).trans (Finset.card_le_card fun x hx ↦
      let ⟨hxB, hax⟩ := Finset.mem_filter.mp hx; Finset.mem_filter.mpr ⟨hxB, ha.2.trans hax⟩)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _

private lemma galeNatLe_map_val_iff_galeSetLe {n : ℕ} (V S : Finset (Fin n)) :
    GaleNatLe (V.map Fin.valEmbedding) (S.map Fin.valEmbedding) ↔ GaleSetLe V S := by
  have hmap : ∀ (A : Finset (Fin n)) (m : ℕ), ((A.map Fin.valEmbedding).filter (m ≤ ·)).card =
      (A.filter fun x : Fin n ↦ m ≤ x.1).card := fun A m ↦ by
    rw [Finset.filter_map, Finset.card_map]; rfl
  rw [galeNatLe_def, galeSetLe_def]
  refine ⟨fun h m ↦ ?_, fun h m ↦ ?_⟩
  · have h1 := h m.1; simp only [hmap V m.1, hmap S m.1] at h1; exact h1
  · rw [hmap V m, hmap S m]
    by_cases hm : m < n
    · exact h ⟨m, hm⟩
    · have h0 : ∀ A : Finset (Fin n), (A.filter fun x : Fin n ↦ m ≤ x.1) = ∅ := fun A ↦
        Finset.filter_eq_empty_iff.mpr fun x _ hmx ↦ absurd (x.2.trans_le' hmx) hm
      simp [h0]

private lemma card_image_rev_filter_le {n : ℕ} (S : Finset (Fin n)) (m : Fin n) :
    ((S.image Fin.rev).filter (m ≤ ·)).card = (S.filter (· ≤ Fin.rev m)).card := by
  have h1 : (S.image Fin.rev).filter (m ≤ ·) = (S.filter (· ≤ Fin.rev m)).image Fin.rev := by
    ext x; simp only [Finset.mem_filter, Finset.mem_image]
    exact ⟨by rintro ⟨⟨y, hy, rfl⟩, hmy⟩
              exact ⟨y, ⟨hy, by rw [← Fin.rev_rev m, Fin.rev_le_rev] at hmy; exact hmy⟩, rfl⟩,
      by rintro ⟨y, ⟨hy, hym⟩, rfl⟩
         exact ⟨⟨y, hy, rfl⟩, by rw [← Fin.rev_rev m, Fin.rev_le_rev]; exact hym⟩⟩
  rw [h1, Finset.card_image_of_injective _ Fin.rev_injective]

private lemma galeSetLe_image_rev_of {n : ℕ} {A B : Finset (Fin n)} (hcard : A.card = B.card)
    (h : GaleSetLe A B) : GaleSetLe (B.image Fin.rev) (A.image Fin.rev) := by
  intro m
  rw [card_image_rev_filter_le B m, card_image_rev_filter_le A m]
  have h1 : ∀ S : Finset (Fin n), (S.filter (· ≤ Fin.rev m)).card =
      (S.filter fun x : Fin n ↦ x.1 < (Fin.rev m).1 + 1).card := fun S ↦
    congrArg Finset.card (Finset.filter_congr fun x _ ↦ by simp only [Fin.le_def]; omega)
  rw [h1 B, h1 A]
  have hA := card_filter_lt_add_ge A ((Fin.rev m).1 + 1)
  have hB := card_filter_lt_add_ge B ((Fin.rev m).1 + 1)
  by_cases hm : (Fin.rev m).1 + 1 < n
  · have hge := h ⟨(Fin.rev m).1 + 1, hm⟩
    change (A.filter fun x : Fin n ↦ (Fin.rev m).1 + 1 ≤ x.1).card ≤
      (B.filter fun x : Fin n ↦ (Fin.rev m).1 + 1 ≤ x.1).card at hge; omega
  · have h0 : ∀ S : Finset (Fin n), (S.filter fun x : Fin n ↦ (Fin.rev m).1 + 1 ≤ x.1) = ∅ :=
      fun S ↦ Finset.filter_eq_empty_iff.mpr fun x _ hx ↦ by omega
    rw [h0 A, Finset.card_empty] at hA; rw [h0 B, Finset.card_empty] at hB; omega

end GaleHelpers

/-! ### Bruhat Order, Indicator Compositions, Supports, and Subset Order -/

section BruhatOrderBasics

variable {n : ℕ}

/-- The Bruhat partial order on weak compositions `Fin n → ℕ`: `CompBruhatLe α γ`
($\alpha \le \gamma$) holds iff `keyTableau α ≤ keyTableau γ` (equal sorted shape and
entrywise `≤`). -/
def CompBruhatLe (α γ : Fin n → ℕ) : Prop :=
  keyTableau α ≤ keyTableau γ

theorem compBruhatLe_def (α γ : Fin n → ℕ) :
    CompBruhatLe α γ ↔ keyTableau α ≤ keyTableau γ := Iff.rfl

/-- Computable decidability of `CompBruhatLe`. -/
instance instDecidableRelCompBruhatLe : DecidableRel (CompBruhatLe (n := n)) :=
  fun α γ ↦ inferInstanceAs (Decidable (keyTableau α ≤ keyTableau γ))

@[simp] theorem compBruhatLe_refl (α : Fin n → ℕ) : CompBruhatLe α α := le_rfl

theorem compBruhatLe_trans {α β γ : Fin n → ℕ}
    (h₁ : CompBruhatLe α β) (h₂ : CompBruhatLe β γ) : CompBruhatLe α γ := le_trans h₁ h₂

theorem compBruhatLe_antisymm {α γ : Fin n → ℕ}
    (h₁ : CompBruhatLe α γ) (h₂ : CompBruhatLe γ α) : α = γ :=
  keyTableau_injective (le_antisymm h₁ h₂)

/-- Weak compositions comparable under `CompBruhatLe` have equal sorted partition shape. -/
theorem CompBruhatLe.compShape_eq {α γ : Fin n → ℕ} (h : CompBruhatLe α γ) :
    compShape α = compShape γ := by
  have hsh := (ReverseSemistandardTableau.le_def.mp h).1
  rwa [keyTableau_shape, keyTableau_shape] at hsh

theorem CompBruhatLe.sum_eq {α γ : Fin n → ℕ} (h : CompBruhatLe α γ) :
    ∑ r : Fin n, α r = ∑ r : Fin n, γ r := by
  rw [← card_compShape α, ← card_compShape γ, h.compShape_eq]

/-- Characterization of `CompBruhatLe α γ` via equal column cardinalities and columnwise
`GaleNatLe`. -/
theorem compBruhatLe_iff_galeNatLe {α γ : Fin n → ℕ} :
    CompBruhatLe α γ ↔
      (∀ c : ℕ, ((keyTableau α).colSet c).card = ((keyTableau γ).colSet c).card ∧
        GaleNatLe ((keyTableau α).colSet c) ((keyTableau γ).colSet c)) := by
  constructor
  · intro h c
    have hcard : ((keyTableau α).colSet c).card = ((keyTableau γ).colSet c).card := by
      rw [ReverseSemistandardTableau.card_colSet, ReverseSemistandardTableau.card_colSet,
        keyTableau_shape, keyTableau_shape, h.compShape_eq]
    refine ⟨hcard, (descGet_le_iff_galeNatLe hcard).mp fun i _ ↦ ?_⟩
    rw [← ReverseSemistandardTableau.entry_eq_descGet_colSet,
      ← ReverseSemistandardTableau.entry_eq_descGet_colSet]
    exact (ReverseSemistandardTableau.le_def.mp h).2 i c
  · intro h
    rw [compBruhatLe_def, ReverseSemistandardTableau.le_def]
    refine ⟨?_, fun i c ↦ ?_⟩
    · rw [keyTableau_shape, keyTableau_shape]
      refine YoungDiagram.eq_of_colLen_eq fun c ↦ ?_
      rw [← keyTableau_shape α, ← keyTableau_shape γ,
        ← ReverseSemistandardTableau.card_colSet, ← ReverseSemistandardTableau.card_colSet]
      exact (h c).1
    · rw [ReverseSemistandardTableau.entry_eq_descGet_colSet,
        ReverseSemistandardTableau.entry_eq_descGet_colSet]
      by_cases hi : i < ((keyTableau α).colSet c).card
      · exact (descGet_le_iff_galeNatLe (h c).1).mpr (h c).2 i hi
      · rw [ReverseSemistandardTableau.descGet_of_not_lt hi,
          ReverseSemistandardTableau.descGet_of_not_lt ((h c).1 ▸ hi)]

private lemma compBruhatLe_comp_rev_of {α γ : Fin n → ℕ} (h : CompBruhatLe γ α) :
    CompBruhatLe (α ∘ Fin.rev) (γ ∘ Fin.rev) := by
  rw [compBruhatLe_iff_galeNatLe] at h ⊢; intro c
  have hcol : ∀ β : Fin n → ℕ, (Finset.univ.filter fun r : Fin n ↦ c < (β ∘ Fin.rev) r) =
      (Finset.univ.filter fun r : Fin n ↦ c < β r).image Fin.rev := fun β ↦ by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Function.comp_apply]
    exact ⟨fun hr ↦ ⟨Fin.rev r, hr, Fin.rev_rev r⟩, by rintro ⟨s, hs, rfl⟩; simpa using hs⟩
  have hc := h c
  rw [colSet_keyTableau, colSet_keyTableau, Finset.card_map, Finset.card_map,
    galeNatLe_map_val_iff_galeSetLe] at hc ⊢
  rw [hcol α, hcol γ, Finset.card_image_of_injective _ Fin.rev_injective,
    Finset.card_image_of_injective _ Fin.rev_injective]
  exact ⟨hc.1.symm, galeSetLe_image_rev_of hc.1 hc.2⟩

/-- Reversing index order reverses `CompBruhatLe`. -/
theorem compBruhatLe_comp_rev_iff {α γ : Fin n → ℕ} :
    CompBruhatLe (α ∘ Fin.rev) (γ ∘ Fin.rev) ↔ CompBruhatLe γ α :=
  ⟨fun h ↦ by
    have h' := compBruhatLe_comp_rev_of h
    have hα : (α ∘ Fin.rev) ∘ Fin.rev = α := by ext i; simp
    have hγ : (γ ∘ Fin.rev) ∘ Fin.rev = γ := by ext i; simp
    rwa [hα, hγ] at h',
   compBruhatLe_comp_rev_of⟩

/-- Indicator weak composition $\mathbbm{1}_S : \mathrm{Fin}\,n \to \mathbb{N}$. -/
def indicatorComp (S : Finset (Fin n)) : Fin n → ℕ :=
  fun i ↦ if i ∈ S then 1 else 0

theorem indicatorComp_def (S : Finset (Fin n)) :
    indicatorComp S = fun i ↦ if i ∈ S then 1 else 0 := rfl

@[simp, grind =] theorem indicatorComp_apply (S : Finset (Fin n)) (i : Fin n) :
    indicatorComp S i = if i ∈ S then 1 else 0 := rfl

theorem indicatorComp_injective : Function.Injective (indicatorComp (n := n)) := fun S₁ S₂ h ↦ by
  ext i; have hi := congrFun h i; simp only [indicatorComp_apply] at hi
  by_cases h1 : i ∈ S₁ <;> by_cases h2 : i ∈ S₂ <;> simp_all

/-- Support `{i | 0 < α i}` of a weak composition `α : Fin n → ℕ`. -/
def compSupport (α : Fin n → ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ 0 < α i

theorem compSupport_def (α : Fin n → ℕ) :
    compSupport α = Finset.univ.filter fun i ↦ 0 < α i := rfl

@[simp, grind =] theorem mem_compSupport_iff {α : Fin n → ℕ} {i : Fin n} :
    i ∈ compSupport α ↔ 0 < α i := by simp [compSupport_def]

@[simp] theorem compSupport_indicatorComp (S : Finset (Fin n)) :
    compSupport (indicatorComp S) = S := by
  ext i; simp only [mem_compSupport_iff, indicatorComp_apply]; split_ifs <;> simp_all

@[simp] theorem compSupport_comp_rev (α : Fin n → ℕ) :
    compSupport (α ∘ Fin.rev) = (compSupport α).image Fin.rev := by
  ext i; simp only [mem_compSupport_iff, Function.comp_apply, Finset.mem_image]
  exact ⟨fun h ↦ ⟨Fin.rev i, h, Fin.rev_rev i⟩, by rintro ⟨j, hj, rfl⟩; simpa using hj⟩

theorem colSet_keyTableau_zero (α : Fin n → ℕ) :
    (keyTableau α).colSet 0 = (compSupport α).map Fin.valEmbedding := by
  rw [colSet_keyTableau, compSupport_def]

@[simp] theorem colSet_keyTableau_indicatorComp_succ (S : Finset (Fin n)) (c : ℕ) :
    (keyTableau (indicatorComp S)).colSet (c + 1) = ∅ := by
  rw [colSet_keyTableau]; ext x; simp only [Finset.mem_map, Finset.notMem_empty, iff_false]
  rintro ⟨r, hr, _⟩; have hlt := (Finset.mem_filter.mp hr).2
  simp only [indicatorComp_apply] at hlt; split_ifs at hlt <;> omega

/-- Column-`0` peel $\overline{\alpha}$ decreasing every positive entry of `α` by `1`. -/
def peelComp (α : Fin n → ℕ) : Fin n → ℕ :=
  fun r ↦ α r - 1

theorem peelComp_def (α : Fin n → ℕ) : peelComp α = fun r ↦ α r - 1 := rfl

@[simp, grind =] theorem peelComp_apply (α : Fin n → ℕ) (r : Fin n) : peelComp α r = α r - 1 := rfl

@[simp] theorem keyTableau_peelComp (α : Fin n → ℕ) :
    keyTableau (peelComp α) = (keyTableau α).shiftLeft := (shiftLeft_keyTableau α).symm

theorem colSet_keyTableau_peelComp (α : Fin n → ℕ) (c : ℕ) :
    (keyTableau (peelComp α)).colSet c = (keyTableau α).colSet (c + 1) := by
  rw [keyTableau_peelComp, ReverseSemistandardTableau.colSet_shiftLeft]

theorem compSupport_peelComp_subset (α : Fin n → ℕ) :
    compSupport (peelComp α) ⊆ compSupport α := fun _ hr ↦ by
  simp only [mem_compSupport_iff, peelComp_apply] at hr ⊢; omega

/-- Bruhat partial order on subsets of `Fin n`: `SubsetBruhatLe S S'` iff
`CompBruhatLe (indicatorComp S) (indicatorComp S')`. -/
def SubsetBruhatLe (S S' : Finset (Fin n)) : Prop :=
  CompBruhatLe (indicatorComp S) (indicatorComp S')

theorem subsetBruhatLe_def (S S' : Finset (Fin n)) :
    SubsetBruhatLe S S' ↔ CompBruhatLe (indicatorComp S) (indicatorComp S') := Iff.rfl

/-- Computable decidability of `SubsetBruhatLe`. -/
instance instDecidableRelSubsetBruhatLe : DecidableRel (SubsetBruhatLe (n := n)) :=
  fun S S' ↦ inferInstanceAs (Decidable (CompBruhatLe (indicatorComp S) (indicatorComp S')))

@[simp] theorem subsetBruhatLe_refl (S : Finset (Fin n)) : SubsetBruhatLe S S := compBruhatLe_refl _

theorem subsetBruhatLe_trans {A B C : Finset (Fin n)}
    (h₁ : SubsetBruhatLe A B) (h₂ : SubsetBruhatLe B C) : SubsetBruhatLe A C :=
  compBruhatLe_trans h₁ h₂

theorem subsetBruhatLe_antisymm {S S' : Finset (Fin n)}
    (h₁ : SubsetBruhatLe S S') (h₂ : SubsetBruhatLe S' S) : S = S' :=
  indicatorComp_injective (compBruhatLe_antisymm h₁ h₂)

/-- Characterization of `SubsetBruhatLe S S'` via equal cardinality and `GaleSetLe S S'`. -/
theorem subsetBruhatLe_iff_galeSetLe {S S' : Finset (Fin n)} :
    SubsetBruhatLe S S' ↔ S.card = S'.card ∧ GaleSetLe S S' := by
  rw [subsetBruhatLe_def, compBruhatLe_iff_galeNatLe]
  refine ⟨fun h ↦ ?_, fun ⟨hc, hg⟩ c ↦ ?_⟩
  · have h0 := h 0
    rwa [colSet_keyTableau_zero, colSet_keyTableau_zero, compSupport_indicatorComp,
      compSupport_indicatorComp, Finset.card_map, Finset.card_map,
      galeNatLe_map_val_iff_galeSetLe] at h0
  · cases c with
    | zero =>
      rw [colSet_keyTableau_zero, colSet_keyTableau_zero, compSupport_indicatorComp,
        compSupport_indicatorComp, Finset.card_map, Finset.card_map,
        galeNatLe_map_val_iff_galeSetLe]
      exact ⟨hc, hg⟩
    | succ c =>
      rw [colSet_keyTableau_indicatorComp_succ, colSet_keyTableau_indicatorComp_succ]
      exact ⟨rfl, galeNatLe_refl _⟩

theorem subsetBruhatLe_image_rev_iff {S S' : Finset (Fin n)} :
    SubsetBruhatLe (S.image Fin.rev) (S'.image Fin.rev) ↔ SubsetBruhatLe S' S := by
  have hind : ∀ A : Finset (Fin n),
      indicatorComp (A.image Fin.rev) = indicatorComp A ∘ Fin.rev := by
    intro A; ext i; simp only [indicatorComp_apply, Function.comp_apply, Finset.mem_image]
    by_cases h : Fin.rev i ∈ A
    · have h' : ∃ a ∈ A, Fin.rev a = i := ⟨Fin.rev i, h, Fin.rev_rev i⟩
      rw [ite_eq_left h', ite_eq_left h]
    · have h' : ¬ ∃ a ∈ A, Fin.rev a = i := by rintro ⟨a, ha, rfl⟩; exact h (by simpa using ha)
      rw [ite_eq_right h', ite_eq_right h]
  rw [subsetBruhatLe_def, subsetBruhatLe_def, hind S, hind S', compBruhatLe_comp_rev_iff]

/-- Three-way characterization of the subset Bruhat order via indicator compositions, descending
column comparisons, and suffix cardinalities. -/
theorem subsetBruhatLe_tfae (S S' : Finset (Fin n)) :
    List.TFAE
      [SubsetBruhatLe S S',
       S.card = S'.card ∧ ∀ j : Fin S.card,
         ReverseSemistandardTableau.descGet (S.map Fin.valEmbedding) j.1 ≤
           ReverseSemistandardTableau.descGet (S'.map Fin.valEmbedding) j.1,
       S.card = S'.card ∧ ∀ s ∈ S, (S.filter (s ≤ ·)).card ≤ (S'.filter (s ≤ ·)).card] := by
  have h13 : SubsetBruhatLe S S' ↔
      S.card = S'.card ∧ ∀ s ∈ S, (S.filter (s ≤ ·)).card ≤ (S'.filter (s ≤ ·)).card := by
    rw [subsetBruhatLe_iff_galeSetLe, ← galeNatLe_map_val_iff_galeSetLe, galeNatLe_iff_forall_mem]
    refine and_congr_right fun _ ↦ ?_
    have hmap : ∀ (A : Finset (Fin n)) (s : Fin n),
        ((A.map Fin.valEmbedding).filter (s.1 ≤ ·)).card = (A.filter (s ≤ ·)).card := fun A s ↦ by
      rw [Finset.filter_map, Finset.card_map]; rfl
    simp only [Finset.mem_map, Fin.valEmbedding_apply, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, hmap]
  have h12 : SubsetBruhatLe S S' ↔ S.card = S'.card ∧ ∀ j : Fin S.card,
      ReverseSemistandardTableau.descGet (S.map Fin.valEmbedding) j.1 ≤
        ReverseSemistandardTableau.descGet (S'.map Fin.valEmbedding) j.1 := by
    rw [subsetBruhatLe_iff_galeSetLe, ← galeNatLe_map_val_iff_galeSetLe]
    refine and_congr_right fun hcard ↦ ?_
    rw [← descGet_le_iff_galeNatLe (by simp [hcard] : (S.map Fin.valEmbedding).card =
      (S'.map Fin.valEmbedding).card), Finset.card_map]
    exact ⟨fun h j ↦ h j.1 j.2, fun h i hi ↦ h ⟨i, hi⟩⟩
  tfae_have 1 ↔ 2 := h12
  tfae_have 1 ↔ 3 := h13
  tfae_finish

/-- Full column-`0` + peel decomposition of `CompBruhatLe`. -/
theorem compBruhatLe_iff_support_and_peelComp {α γ : Fin n → ℕ} :
    CompBruhatLe α γ ↔
      SubsetBruhatLe (compSupport α) (compSupport γ) ∧
        CompBruhatLe (peelComp α) (peelComp γ) := by
  rw [compBruhatLe_iff_galeNatLe, compBruhatLe_iff_galeNatLe, subsetBruhatLe_iff_galeSetLe]
  refine ⟨fun h ↦ ⟨?_, fun c ↦ ?_⟩, fun ⟨hs, hp⟩ c ↦ ?_⟩
  · have h0 := h 0
    rwa [colSet_keyTableau_zero, colSet_keyTableau_zero, Finset.card_map, Finset.card_map,
      galeNatLe_map_val_iff_galeSetLe] at h0
  · rw [colSet_keyTableau_peelComp, colSet_keyTableau_peelComp]; exact h (c + 1)
  · cases c with
    | zero =>
      rw [colSet_keyTableau_zero, colSet_keyTableau_zero, Finset.card_map, Finset.card_map,
        galeNatLe_map_val_iff_galeSetLe]; exact hs
    | succ c => rw [← colSet_keyTableau_peelComp, ← colSet_keyTableau_peelComp]; exact hp c

theorem CompBruhatLe.subsetBruhatLe_support {α γ : Fin n → ℕ} (h : CompBruhatLe α γ) :
    SubsetBruhatLe (compSupport α) (compSupport γ) :=
  (compBruhatLe_iff_support_and_peelComp.mp h).1

theorem CompBruhatLe.peelComp {α γ : Fin n → ℕ} (h : CompBruhatLe α γ) :
    CompBruhatLe (peelComp α) (peelComp γ) :=
  (compBruhatLe_iff_support_and_peelComp.mp h).2

/-- The subset of `S` consisting of its `min k S.card` largest elements. -/
def topSubset (S : Finset (Fin n)) (k : ℕ) : Finset (Fin n) :=
  S.filter fun x ↦ (S.filter (x ≤ ·)).card ≤ k

theorem topSubset_def (S : Finset (Fin n)) (k : ℕ) :
    topSubset S k = S.filter fun x ↦ (S.filter (x ≤ ·)).card ≤ k := rfl

/-- The subset of `S` consisting of its `min k S.card` smallest elements. -/
def botSubset (S : Finset (Fin n)) (k : ℕ) : Finset (Fin n) :=
  S.filter fun x ↦ (S.filter (· ≤ x)).card ≤ k

theorem botSubset_def (S : Finset (Fin n)) (k : ℕ) :
    botSubset S k = S.filter fun x ↦ (S.filter (· ≤ x)).card ≤ k := rfl

private lemma card_topSubset_of_le {S : Finset (Fin n)} {k : ℕ} (hk : k ≤ S.card) :
    (topSubset S k).card = k := by
  have hfilt : ∀ r : Fin S.card, (S.filter (S.orderEmbOfFin rfl r ≤ ·)).card = S.card - r.1 := by
    intro r
    have h1 : S.filter (S.orderEmbOfFin rfl r ≤ ·) =
        (Finset.Ici r).image (S.orderEmbOfFin rfl) := by
      ext y; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Ici]
      refine ⟨fun ⟨hy, hry⟩ ↦ ?_, fun ⟨r', hr', h⟩ ↦ h ▸ ⟨Finset.orderEmbOfFin_mem S rfl r',
        (S.orderEmbOfFin rfl).monotone hr'⟩⟩
      rcases (Finset.range_orderEmbOfFin S rfl ▸ hy : y ∈ Set.range (S.orderEmbOfFin rfl)) with
        ⟨r', rfl⟩
      exact ⟨r', (S.orderEmbOfFin rfl).le_iff_le.mp hry, rfl⟩
    rw [h1, Finset.card_image_of_injective _ (S.orderEmbOfFin rfl).injective, Fin.card_Ici]
  let f : Fin k → Fin n := fun i ↦ S.orderEmbOfFin rfl ⟨S.card - 1 - i.1, by omega⟩
  have heq : topSubset S k = Finset.univ.image f := by
    ext x
    simp only [topSubset_def, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, f]
    refine ⟨fun ⟨hx, hc⟩ ↦ ?_, fun ⟨i, h⟩ ↦ h ▸ ⟨Finset.orderEmbOfFin_mem S rfl _, by
      rw [hfilt ⟨S.card - 1 - i.1, by omega⟩]; dsimp only; omega⟩⟩
    rcases (Finset.range_orderEmbOfFin S rfl ▸ hx : x ∈ Set.range (S.orderEmbOfFin rfl)) with
      ⟨r, rfl⟩
    rw [hfilt r] at hc
    exact ⟨⟨S.card - 1 - r.1, by omega⟩, congrArg _ (Fin.ext (by dsimp only; omega))⟩
  rw [heq, Finset.card_image_of_injective, Finset.card_fin]
  intro i₁ i₂ h; have hv := congrArg Fin.val ((S.orderEmbOfFin rfl).injective h)
  dsimp only at hv; exact Fin.ext (by omega)

private lemma galeSetLe_iff_le_topSubset (V S : Finset (Fin n)) :
    GaleSetLe V S ↔ V.card ≤ S.card ∧ SubsetBruhatLe V (topSubset S V.card) := by
  refine ⟨fun hg ↦ ?_, fun ⟨_, hs⟩ m ↦ ((subsetBruhatLe_iff_galeSetLe.mp hs).2 m).trans
    (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _)))⟩
  have hcard : V.card ≤ S.card := by
    rcases V.eq_empty_or_nonempty with rfl | ⟨v₀, _⟩
    · simp
    · let z : Fin n := ⟨0, Nat.zero_lt_of_lt v₀.2⟩
      have h0 : ∀ A : Finset (Fin n), A.filter (z ≤ ·) = A := fun A ↦
        Finset.filter_true_of_mem fun _ _ ↦ Fin.le_def.mpr (Nat.zero_le _)
      simpa [h0 V, h0 S] using hg z
  refine ⟨hcard, subsetBruhatLe_iff_galeSetLe.mpr ⟨(card_topSubset_of_le hcard).symm, fun m ↦ ?_⟩⟩
  by_cases hle : (S.filter (m ≤ ·)).card ≤ V.card
  · have hsub : S.filter (m ≤ ·) ⊆ (topSubset S V.card).filter (m ≤ ·) := fun x hx ↦ by
      rcases Finset.mem_filter.mp hx with ⟨hxS, hmx⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨hxS, (Finset.card_le_card fun y hy ↦ ?_).trans hle⟩, hmx⟩
      rcases Finset.mem_filter.mp hy with ⟨hyS, hxy⟩
      exact Finset.mem_filter.mpr ⟨hyS, hmx.trans hxy⟩
    exact (hg m).trans (Finset.card_le_card hsub)
  · have hsub : topSubset S V.card ⊆ S.filter (m ≤ ·) := fun x hx ↦ by
      rcases Finset.mem_filter.mp hx with ⟨hxS, hxk⟩
      by_contra hnot
      have hlt : x < m := lt_of_not_ge fun hm ↦ hnot (Finset.mem_filter.mpr ⟨hxS, hm⟩)
      have hinc : S.filter (m ≤ ·) ⊆ S.filter (x ≤ ·) := fun y hy ↦
        let ⟨hyS, hmy⟩ := Finset.mem_filter.mp hy; Finset.mem_filter.mpr ⟨hyS, hlt.le.trans hmy⟩
      exact hle ((Finset.card_le_card hinc).trans hxk)
    have hfilt : (topSubset S V.card).filter (m ≤ ·) = topSubset S V.card :=
      Finset.filter_true_of_mem fun x hx ↦ (Finset.mem_filter.mp (hsub hx)).2
    rw [hfilt, card_topSubset_of_le hcard]; exact Finset.card_filter_le V _

private lemma galeSetLe_rev_iff_botSubset_le (V S : Finset (Fin n)) :
    GaleSetLe (V.image Fin.rev) (S.image Fin.rev) ↔
      V.card ≤ S.card ∧ SubsetBruhatLe (botSubset S V.card) V := by
  have htop : topSubset (S.image Fin.rev) V.card = (botSubset S V.card).image Fin.rev := by
    ext x; simp only [topSubset_def, botSubset_def, Finset.mem_filter, Finset.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨y, hy, rfl⟩, hc⟩
      have h := card_image_rev_filter_le S (Fin.rev y); rw [Fin.rev_rev] at h
      exact ⟨y, ⟨hy, h ▸ hc⟩, rfl⟩
    · rintro ⟨y, ⟨hy, hc⟩, rfl⟩
      have h := card_image_rev_filter_le S (Fin.rev y); rw [Fin.rev_rev] at h
      exact ⟨⟨y, hy, rfl⟩, h.symm ▸ hc⟩
  rw [galeSetLe_iff_le_topSubset, Finset.card_image_of_injective _ Fin.rev_injective,
    Finset.card_image_of_injective _ Fin.rev_injective, htop, subsetBruhatLe_image_rev_iff]

end BruhatOrderBasics

/-! ### Extremal Compositions $m(\alpha, S)$ and $M(\alpha, S)$ -/

section MinAboveMaxBelow

variable {n : ℕ}

/-- Insert `x : ℕ` into a weakly decreasing list while preserving descending order. -/
def bagInsert (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if y ≤ x then x :: y :: ys else y :: bagInsert x ys

theorem bagInsert_nil (x : ℕ) : bagInsert x [] = [x] := rfl

theorem bagInsert_cons (x y : ℕ) (ys : List ℕ) :
    bagInsert x (y :: ys) = if y ≤ x then x :: y :: ys else y :: bagInsert x ys := rfl

theorem perm_bagInsert (x : ℕ) (l : List ℕ) : (bagInsert x l).Perm (x :: l) := by
  induction l with
  | nil => simp [bagInsert]
  | cons y ys ih =>
    simp only [bagInsert]; split_ifs
    · exact List.Perm.refl _
    · exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)

theorem sortedGE_bagInsert {x : ℕ} {l : List ℕ} (hl : l.SortedGE) :
    (bagInsert x l).SortedGE := by
  induction l with
  | nil => simp [bagInsert, List.sortedGE_cons, List.sortedGE_nil]
  | cons y ys ih =>
    simp only [bagInsert]; split_ifs with hyx
    · rw [List.sortedGE_cons]
      exact ⟨fun z hz ↦ (List.mem_cons.mp hz).elim (· ▸ hyx) fun h ↦
        ((List.sortedGE_cons.mp hl).1 z h).trans hyx, hl⟩
    · rw [List.sortedGE_cons] at hl ⊢
      exact ⟨fun z hz ↦ ((perm_bagInsert x ys).mem_iff.mp hz |> List.mem_cons.mp).elim
        (· ▸ Nat.le_of_not_ge hyx) (hl.1 z), ih hl.2⟩

/-- Single index step of the $m(\alpha, S)$ greedy algorithm at `i : Fin n`. -/
def minAboveStep (α : Fin n → ℕ) (S : Finset (Fin n)) (i : Fin n)
    (st : List ℕ × (Fin n → ℕ)) : List ℕ × (Fin n → ℕ) :=
  let bag₁ := if 0 < α i then bagInsert (α i) st.1 else st.1
  if i ∈ S then
    match bag₁ with
    | [] => ([], st.2)
    | x :: rest => (rest, Function.update st.2 i x)
  else (bag₁, st.2)

theorem minAboveStep_mem {α : Fin n → ℕ} {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S)
    (st : List ℕ × (Fin n → ℕ)) :
    minAboveStep α S i st =
      match (if 0 < α i then bagInsert (α i) st.1 else st.1) with
      | [] => ([], st.2)
      | x :: rest => (rest, Function.update st.2 i x) := by
  simp [minAboveStep, hi]

theorem minAboveStep_notMem {α : Fin n → ℕ} {S : Finset (Fin n)} {i : Fin n} (hi : i ∉ S)
    (st : List ℕ × (Fin n → ℕ)) :
    minAboveStep α S i st =
      (if 0 < α i then bagInsert (α i) st.1 else st.1, st.2) := by
  simp [minAboveStep, hi]

/-- Prefix state `(bag, σ)` after processing indices `0, …, m - 1` of the $m(\alpha, S)$
algorithm. -/
def minAboveState (α : Fin n → ℕ) (S : Finset (Fin n)) : ℕ → List ℕ × (Fin n → ℕ)
  | 0 => ([], 0)
  | m + 1 => if hm : m < n then minAboveStep α S ⟨m, hm⟩ (minAboveState α S m)
      else minAboveState α S m

theorem minAboveState_zero (α : Fin n → ℕ) (S : Finset (Fin n)) :
    minAboveState α S 0 = ([], 0) := rfl

theorem minAboveState_succ (α : Fin n → ℕ) (S : Finset (Fin n)) {m : ℕ} (hm : m < n) :
    minAboveState α S (m + 1) = minAboveStep α S ⟨m, hm⟩ (minAboveState α S m) :=
  dite_eq_left hm

theorem minAboveState_succ_of_not_lt (α : Fin n → ℕ) (S : Finset (Fin n)) {m : ℕ} (hm : ¬ m < n) :
    minAboveState α S (m + 1) = minAboveState α S m :=
  dite_eq_right hm

/-- Greedy algorithm computing $m(\alpha, S)$, returning `some σ` iff the bag finishes empty. -/
def compMinAboveOpt (α : Fin n → ℕ) (S : Finset (Fin n)) : Option (Fin n → ℕ) :=
  let st := minAboveState α S n
  if st.1.isEmpty then some st.2 else none

theorem compMinAboveOpt_def (α : Fin n → ℕ) (S : Finset (Fin n)) :
    compMinAboveOpt α S =
      let st := minAboveState α S n; if st.1.isEmpty then some st.2 else none := rfl

theorem compMinAboveOpt_eq_some_iff {α σ : Fin n → ℕ} {S : Finset (Fin n)} :
    compMinAboveOpt α S = some σ ↔
      (minAboveState α S n).1 = [] ∧ (minAboveState α S n).2 = σ := by
  rw [compMinAboveOpt_def]; dsimp only
  cases h : (minAboveState α S n).1 <;> simp [eq_comm]

/-- Totalized value of $m(\alpha, S)$, returning `0` when `compMinAboveOpt α S = none`. -/
def compMinAbove (α : Fin n → ℕ) (S : Finset (Fin n)) : Fin n → ℕ :=
  (compMinAboveOpt α S).getD 0

theorem compMinAbove_def (α : Fin n → ℕ) (S : Finset (Fin n)) :
    compMinAbove α S = (compMinAboveOpt α S).getD 0 := rfl

theorem minAboveState_invariants (α : Fin n → ℕ) (S : Finset (Fin n)) (m : ℕ) :
    (minAboveState α S m).1.SortedGE ∧
    (∀ x ∈ (minAboveState α S m).1, 0 < x) ∧
    (∀ c : ℕ, (minAboveState α S m).1.countP (fun v ↦ decide (c < v)) =
      greedyMatchDebt (Finset.univ.filter fun r : Fin n ↦ c < α r) S m) ∧
    (∀ i : Fin n, m ≤ i.1 → (minAboveState α S m).2 i = 0) ∧
    (∀ (c : ℕ) (i : Fin n), i.1 < m →
      (c < (minAboveState α S m).2 i ↔
        i ∈ greedyMatch (Finset.univ.filter fun r : Fin n ↦ c < α r) S)) := by
  induction m with
  | zero =>
    exact ⟨List.sortedGE_nil, by simp [minAboveState], fun _ ↦ by simp [minAboveState],
      fun _ _ ↦ rfl, fun _ _ h ↦ absurd h (Nat.not_lt_zero _)⟩
  | succ m ih =>
    rcases ih with ⟨hsort, hpos, hdebt, hzero, hmatch⟩
    by_cases hm : m < n
    · have hst : minAboveState α S (m + 1) = minAboveStep α S ⟨m, hm⟩ (minAboveState α S m) := by
        simp [minAboveState, hm]
      rw [hst]
      set i : Fin n := ⟨m, hm⟩
      set bag := (minAboveState α S m).1
      set bag₁ := if 0 < α i then bagInsert (α i) bag else bag
      have hsort₁ : bag₁.SortedGE := by
        dsimp only [bag₁]; split_ifs with hα
        · exact sortedGE_bagInsert hsort
        · exact hsort
      have hpos₁ : ∀ x ∈ bag₁, 0 < x := fun x hx ↦ by
        dsimp only [bag₁] at hx; split_ifs at hx with hα
        · exact ((perm_bagInsert (α i) bag).mem_iff.mp hx |> List.mem_cons.mp).elim
            (· ▸ hα) (hpos x)
        · exact hpos x hx
      have hcnt₁ : ∀ c : ℕ, bag₁.countP (fun v ↦ decide (c < v)) =
          greedyMatchDebt (Finset.univ.filter fun r : Fin n ↦ c < α r) S m +
            if i ∈ Finset.univ.filter (fun r : Fin n ↦ c < α r) then 1 else 0 := fun c ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, bag₁]
        by_cases hα : 0 < α i
        · simp only [hα, ite_true]
          rw [(perm_bagInsert (α i) bag).countP_eq, List.countP_cons, hdebt c]
          by_cases hc : c < α i <;> simp [hc]
        · have hc : ¬ c < α i := by omega
          simp [hα, hc, hdebt c]
      by_cases hiS : i ∈ S
      · rw [minAboveStep_mem hiS]
        cases hbag₁_c :
            (if 0 < α i then bagInsert (α i) (minAboveState α S m).1
              else (minAboveState α S m).1) with
        | nil =>
          have hbag₁ : bag₁ = [] := hbag₁_c
          refine ⟨List.sortedGE_nil, by simp, fun c ↦ ?_, fun j hj ↦ hzero j (by omega),
            fun c j hj ↦ ?_⟩
          · have h0 := hcnt₁ c; rw [hbag₁, List.countP_nil] at h0
            rw [greedyMatchDebt_step hm]; dsimp only; rw [← h0]; simp
          · rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with heq | hlt
            · have hji : j = i := Fin.ext heq; subst hji
              have h0 := hcnt₁ c; rw [hbag₁, List.countP_nil] at h0
              rw [hzero i le_rfl, mem_greedyMatch_iff]
              simp only [Nat.not_lt_zero, false_iff, not_and]; intro _
              change ¬ 0 < greedyMatchDebt _ S m + if i ∈ _ then 1 else 0; omega
            · exact hmatch c j hlt
        | cons x rest =>
          dsimp only
          have hbag₁ : bag₁ = x :: rest := hbag₁_c
          have hsc : (x :: rest).SortedGE := hbag₁ ▸ hsort₁
          have hcp : ∀ c, (0 < (x :: rest).countP (fun v ↦ decide (c < v)) ↔ c < x) ∧
              (c < x → rest.countP (fun v ↦ decide (c < v)) =
                (x :: rest).countP (fun v ↦ decide (c < v)) - 1) := fun c ↦ by
            by_cases hcx : c < x
            · simp [hcx]
            · have h0 : rest.countP (fun v ↦ decide (c < v)) = 0 :=
                List.countP_eq_zero.mpr fun y hy ↦ by
                  have := (List.sortedGE_cons.mp hsc).1 y hy; simp only [decide_eq_true_eq]; omega
              simp [hcx, h0]
          refine ⟨(List.sortedGE_cons.mp hsc).2,
            fun y hy ↦ hpos₁ y (hbag₁ ▸ List.mem_cons_of_mem x hy), fun c ↦ ?_,
            fun j hj ↦ by
              rw [Function.update_of_ne (fun h ↦ by
                have := congrArg Fin.val h; dsimp only [i] at this; omega)]
              exact hzero j (by omega),
            fun c j hj ↦ ?_⟩
          · have hc := hcnt₁ c; rw [hbag₁] at hc
            rw [greedyMatchDebt_step hm]; dsimp only; rw [← hc]
            by_cases hcx : c < x
            · rw [ite_eq_left ⟨hiS, (hcp c).1.mpr hcx⟩]; exact (hcp c).2 hcx
            · have h0 : (x :: rest).countP (fun v ↦ decide (c < v)) = 0 :=
                Nat.eq_zero_of_not_pos (mt (hcp c).1.mp hcx)
              have hr0 : rest.countP (fun v ↦ decide (c < v)) = 0 := by
                rw [List.countP_cons] at h0; omega
              rw [h0, ite_eq_right (by simp), hr0]
          · rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with heq | hlt
            · have hji : j = i := Fin.ext heq; subst hji
              have hc := hcnt₁ c; rw [hbag₁] at hc
              rw [Function.update_self, mem_greedyMatch_iff, and_iff_right hiS]
              change c < x ↔ 0 < greedyMatchDebt _ S i.1 + _; rw [← hc, (hcp c).1]
            · rw [Function.update_of_ne (fun h ↦ by
                have := congrArg Fin.val h; dsimp only [i] at this; omega)]
              exact hmatch c j hlt
      · rw [minAboveStep_notMem hiS]
        refine ⟨hsort₁, hpos₁, fun c ↦ ?_, fun j hj ↦ hzero j (by omega), fun c j hj ↦ ?_⟩
        · rw [greedyMatchDebt_step hm]; dsimp only
          change bag₁.countP (fun v ↦ decide (c < v)) = _
          rw [← hcnt₁ c, ite_eq_right (fun h ↦ hiS h.1)]
        · rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with heq | hlt
          · have hji : j = i := Fin.ext heq; subst hji
            rw [hzero i le_rfl, mem_greedyMatch_iff]; simp [hiS]
          · exact hmatch c j hlt
    · simp only [minAboveState, hm, dite_false]
      refine ⟨hsort, hpos,
        fun c ↦ by rw [greedyMatchDebt_step_of_le (Nat.le_of_not_lt hm)]; exact hdebt c,
        fun j hj ↦ hzero j (by omega),
        fun c j _ ↦ hmatch c j (lt_of_lt_of_le j.2 (Nat.le_of_not_lt hm))⟩

/-- `compMinAboveOpt α S` succeeds if and only if `GaleSetLe (compSupport α) S`. -/
theorem compMinAboveOpt_isSome_iff_galeSetLe (α : Fin n → ℕ) (S : Finset (Fin n)) :
    (compMinAboveOpt α S).isSome ↔ GaleSetLe (compSupport α) S := by
  have ⟨_, hpos, hdebt, _, _⟩ := minAboveState_invariants α S n
  have hd0 := hdebt 0
  rw [List.countP_eq_length.mpr fun x hx ↦ decide_eq_true (hpos x hx), ← compSupport_def] at hd0
  rw [compMinAboveOpt_def, ← greedyMatchDebt_eq_zero_iff_galeSetLe, ← hd0]
  dsimp only; cases (minAboveState α S n).1 <;> simp

private lemma greedyMatch_min_of_subset {V T S : Finset (Fin n)}
    (hTS : T ⊆ S) (hcard : T.card = V.card) (hVT : GaleSetLe V T) :
    GaleSetLe (greedyMatch V S) T := by
  have hMcard : (greedyMatch V S).card = V.card :=
    card_greedyMatch (galeSetLe_of_subset_right hTS hVT)
  intro m
  let Z : Finset ℕ := (Finset.range (m.1 + 1)).filter fun k ↦ greedyMatchDebt V S k = 0
  have hZne : Z.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _), rfl⟩⟩
  let k := Z.max' hZne
  have hk_mem := Finset.mem_filter.mp (Finset.max'_mem Z hZne)
  have hk_le : k ≤ m.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem.1)
  have hk_lt : k < n := lt_of_le_of_lt hk_le m.2
  have hpre_k := greedyMatchDebt_add_card_lt V S (le_of_lt hk_lt)
  rw [hk_mem.2, Nat.zero_add] at hpre_k
  have hT_lt_k : (T.filter fun x : Fin n ↦ x.1 < k).card ≤
      (V.filter fun x : Fin n ↦ x.1 < k).card := by
    have := hVT ⟨k, hk_lt⟩; have := card_filter_lt_add_ge V k; have := card_filter_lt_add_ge T k
    change (V.filter fun x : Fin n ↦ k ≤ x.1).card ≤ (T.filter fun x : Fin n ↦ k ≤ x.1).card at *
    omega
  have hseg_sub : (T.filter fun x : Fin n ↦ k ≤ x.1 ∧ x.1 < m.1) ⊆
      ((greedyMatch V S).filter fun x : Fin n ↦ k ≤ x.1 ∧ x.1 < m.1) := fun x hx ↦ by
    rcases Finset.mem_filter.mp hx with ⟨hxT, hkx, hxm⟩
    refine Finset.mem_filter.mpr ⟨mem_greedyMatch_iff.mpr ⟨hTS hxT, ?_⟩, hkx, hxm⟩
    rcases hkx.eq_or_lt with hEq | hLt
    · by_contra hnot
      have hd1 : greedyMatchDebt V S (k + 1) = 0 := by
        rw [greedyMatchDebt_step hk_lt]
        have hx_eq : (⟨k, hk_lt⟩ : Fin n) = x := Fin.ext hEq
        have h0 : greedyMatchDebt V S k + (if x ∈ V then 1 else 0) = 0 := by rw [hEq]; omega
        rw [hx_eq]; dsimp only; rw [h0]; simp
      exact not_lt_of_ge (Finset.le_max' Z (k + 1)
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hd1⟩)) (Nat.lt_succ_self k)
    · by_contra hnot
      exact not_lt_of_ge (Finset.le_max' Z x.1
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩)) hLt
  have hsplit_km : ∀ A : Finset (Fin n), (A.filter fun x : Fin n ↦ x.1 < m.1).card =
      (A.filter fun x : Fin n ↦ x.1 < k).card +
        (A.filter fun x : Fin n ↦ k ≤ x.1 ∧ x.1 < m.1).card := fun A ↦ by
    have hd : Disjoint (A.filter fun x : Fin n ↦ x.1 < k)
        (A.filter fun x : Fin n ↦ k ≤ x.1 ∧ x.1 < m.1) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ not_le_of_gt h1 h2.1
    have hu : (A.filter fun x : Fin n ↦ x.1 < k) ∪ (A.filter fun x : Fin n ↦ k ≤ x.1 ∧ x.1 < m.1) =
        A.filter fun x : Fin n ↦ x.1 < m.1 := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h ↦ h.elim (fun ⟨hx, hxk⟩ ↦ ⟨hx, lt_of_lt_of_le hxk hk_le⟩)
          fun ⟨hx, _, hxm⟩ ↦ ⟨hx, hxm⟩,
        fun ⟨hx, hxm⟩ ↦ (lt_or_ge x.1 k).elim (fun h ↦ Or.inl ⟨hx, h⟩) fun h ↦ Or.inr ⟨hx, h, hxm⟩⟩
    rw [← hu, Finset.card_union_of_disjoint hd]
  have := Finset.card_le_card hseg_sub; have := hsplit_km T; have := hsplit_km (greedyMatch V S)
  have := card_filter_lt_add_ge T m.1; have := card_filter_lt_add_ge (greedyMatch V S) m.1
  change ((greedyMatch V S).filter fun x : Fin n ↦ m.1 ≤ x.1).card ≤
    (T.filter fun x : Fin n ↦ m.1 ≤ x.1).card; omega

/-- Column formula for $m(\alpha, S)$ via `leftKeyStep` at each column `c`. -/
theorem colSet_keyTableau_compMinAbove {α σ : Fin n → ℕ} {S : Finset (Fin n)}
    (h : compMinAboveOpt α S = some σ) (c : ℕ) :
    (keyTableau σ).colSet c = leftKeyStep (S.map Fin.valEmbedding) ((keyTableau α).colSet c) := by
  have hgale : GaleSetLe (Finset.univ.filter fun r : Fin n ↦ c < α r) S :=
    galeSetLe_of_subset_left (fun r hr ↦ mem_compSupport_iff.mpr
      (Nat.zero_lt_of_lt (Finset.mem_filter.mp hr).2))
      ((compMinAboveOpt_isSome_iff_galeSetLe α S).mp (by simp [h]))
  rw [colSet_keyTableau σ c, colSet_keyTableau α c, leftKeyStep_eq_greedyMatch hgale]
  congr 1; ext i
  have hσ : σ = (minAboveState α S n).2 := by
    rw [compMinAboveOpt_def] at h; dsimp only at h; split_ifs at h; exact (Option.some.inj h).symm
  rw [hσ, Finset.mem_filter]
  simpa only [Finset.mem_univ, true_and] using (minAboveState_invariants α S n).2.2.2.2 c i i.2

/-- Correctness and unique-minimum characterization of `compMinAboveOpt`. -/
theorem compMinAboveOpt_spec {α σ : Fin n → ℕ} {S : Finset (Fin n)}
    (h : compMinAboveOpt α S = some σ) :
    CompBruhatLe α σ ∧ compSupport σ ⊆ S ∧
      ∀ γ : Fin n → ℕ, CompBruhatLe α γ → compSupport γ ⊆ S → CompBruhatLe σ γ := by
  have hgale0 := (compMinAboveOpt_isSome_iff_galeSetLe α S).mp (by simp [h])
  have hgale_c : ∀ c, GaleSetLe (Finset.univ.filter fun r : Fin n ↦ c < α r) S := fun c ↦
    galeSetLe_of_subset_left (fun r hr ↦ mem_compSupport_iff.mpr
      (Nat.zero_lt_of_lt (Finset.mem_filter.mp hr).2)) hgale0
  have hcol : ∀ c, Finset.univ.filter (fun r : Fin n ↦ c < σ r) =
      greedyMatch (Finset.univ.filter fun r : Fin n ↦ c < α r) S := fun c ↦ by
    have hc := colSet_keyTableau_compMinAbove h c
    rw [colSet_keyTableau σ c, colSet_keyTableau α c, leftKeyStep_eq_greedyMatch (hgale_c c)] at hc
    exact Finset.map_injective Fin.valEmbedding hc
  have hle : CompBruhatLe α σ := compBruhatLe_iff_galeNatLe.mpr fun c ↦ by
    rw [colSet_keyTableau α c, colSet_keyTableau σ c, hcol c, Finset.card_map, Finset.card_map,
      galeNatLe_map_val_iff_galeSetLe]
    refine ⟨(card_greedyMatch (hgale_c c)).symm, fun m ↦ ?_⟩
    have := greedyMatchDebt_add_card_lt
      (Finset.univ.filter fun r : Fin n ↦ c < α r) S (le_of_lt m.2)
    have := card_filter_lt_add_ge (Finset.univ.filter fun r : Fin n ↦ c < α r) m.1
    have := card_filter_lt_add_ge (greedyMatch (Finset.univ.filter fun r : Fin n ↦ c < α r) S) m.1
    have := card_greedyMatch (hgale_c c)
    change ((Finset.univ.filter fun r : Fin n ↦ c < α r).filter fun x : Fin n ↦ m.1 ≤ x.1).card ≤
      ((greedyMatch _ S).filter fun x : Fin n ↦ m.1 ≤ x.1).card; omega
  refine ⟨hle, by rw [compSupport_def, hcol 0]; exact greedyMatch_subset _ _, fun γ hαγ hγS ↦ ?_⟩
  rw [compBruhatLe_iff_galeNatLe]; intro c
  have hαγ_c := (compBruhatLe_iff_galeNatLe.mp hαγ) c
  refine ⟨((compBruhatLe_iff_galeNatLe.mp hle) c).1.symm.trans hαγ_c.1, ?_⟩
  rw [colSet_keyTableau σ c, colSet_keyTableau γ c, hcol c, galeNatLe_map_val_iff_galeSetLe]
  rw [colSet_keyTableau α c, colSet_keyTableau γ c, Finset.card_map, Finset.card_map,
    galeNatLe_map_val_iff_galeSetLe] at hαγ_c
  exact greedyMatch_min_of_subset
    (fun r hr ↦ hγS (mem_compSupport_iff.mpr (Nat.zero_lt_of_lt (Finset.mem_filter.mp hr).2)))
    hαγ_c.1.symm hαγ_c.2

/-- Three-way existence characterization for $m(\alpha, S)$. -/
theorem compMinAboveOpt_isSome_tfae (α : Fin n → ℕ) (S : Finset (Fin n)) :
    List.TFAE
      [(compSupport α).card ≤ S.card ∧
         SubsetBruhatLe (compSupport α) (topSubset S (compSupport α).card),
       (compMinAboveOpt α S).isSome,
       ∃ γ : Fin n → ℕ, CompBruhatLe α γ ∧ compSupport γ ⊆ S] := by
  tfae_have 1 ↔ 2 := by rw [compMinAboveOpt_isSome_iff_galeSetLe, galeSetLe_iff_le_topSubset]
  tfae_have 2 ↔ 3 :=
    ⟨fun hs ↦ let ⟨σ, hσ⟩ := Option.isSome_iff_exists.mp hs
      ⟨σ, (compMinAboveOpt_spec hσ).1, (compMinAboveOpt_spec hσ).2.1⟩,
     fun ⟨γ, hαγ, hγS⟩ ↦ (compMinAboveOpt_isSome_iff_galeSetLe α S).mpr
      (galeSetLe_of_subset_right hγS
        (subsetBruhatLe_iff_galeSetLe.mp hαγ.subsetBruhatLe_support).2)⟩
  tfae_finish

/-- Existence criterion for $m(\alpha, S)$ in terms of `topSubset`. -/
theorem compMinAboveOpt_isSome_iff (α : Fin n → ℕ) (S : Finset (Fin n)) :
    (compMinAboveOpt α S).isSome ↔
      (compSupport α).card ≤ S.card ∧
        SubsetBruhatLe (compSupport α) (topSubset S (compSupport α).card) :=
  (compMinAboveOpt_isSome_tfae α S).out 2 1

theorem compMinAboveOpt_eq_none_iff (α : Fin n → ℕ) (S : Finset (Fin n)) :
    compMinAboveOpt α S = none ↔ ¬ ∃ γ : Fin n → ℕ, CompBruhatLe α γ ∧ compSupport γ ⊆ S := by
  have h : (compMinAboveOpt α S).isSome ↔ ∃ γ : Fin n → ℕ, CompBruhatLe α γ ∧ compSupport γ ⊆ S :=
    (compMinAboveOpt_isSome_tfae α S).out 2 3
  rw [← Option.not_isSome_iff_eq_none, h]

/-- Greedy algorithm computing $M(\alpha, S)$ (dual to `compMinAboveOpt` under `Fin.rev`). -/
def compMaxBelowOpt (α : Fin n → ℕ) (S : Finset (Fin n)) : Option (Fin n → ℕ) :=
  (compMinAboveOpt (α ∘ Fin.rev) (S.image Fin.rev)).map (· ∘ Fin.rev)

theorem compMaxBelowOpt_def (α : Fin n → ℕ) (S : Finset (Fin n)) :
    compMaxBelowOpt α S =
      (compMinAboveOpt (α ∘ Fin.rev) (S.image Fin.rev)).map (· ∘ Fin.rev) := rfl

/-- Totalized value of $M(\alpha, S)$, returning `0` when `compMaxBelowOpt α S = none`. -/
def compMaxBelow (α : Fin n → ℕ) (S : Finset (Fin n)) : Fin n → ℕ :=
  (compMaxBelowOpt α S).getD 0

theorem compMaxBelow_def (α : Fin n → ℕ) (S : Finset (Fin n)) :
    compMaxBelow α S = (compMaxBelowOpt α S).getD 0 := rfl

theorem compMaxBelowOpt_eq_some_iff {α σ : Fin n → ℕ} {S : Finset (Fin n)} :
    compMaxBelowOpt α S = some σ ↔
      compMinAboveOpt (α ∘ Fin.rev) (S.image Fin.rev) = some (σ ∘ Fin.rev) := by
  rw [compMaxBelowOpt_def, Option.map_eq_some_iff]
  refine ⟨?_, fun h ↦ ⟨σ ∘ Fin.rev, h, by ext i; simp⟩⟩
  rintro ⟨τ, hτ, rfl⟩
  have heq : (τ ∘ Fin.rev) ∘ Fin.rev = τ := by ext i; simp
  rw [heq]; exact hτ

/-- Correctness and unique-maximum characterization of `compMaxBelowOpt`. -/
theorem compMaxBelowOpt_spec {α σ : Fin n → ℕ} {S : Finset (Fin n)}
    (h : compMaxBelowOpt α S = some σ) :
    CompBruhatLe σ α ∧ compSupport σ ⊆ S ∧
      ∀ γ : Fin n → ℕ, CompBruhatLe γ α → compSupport γ ⊆ S → CompBruhatLe γ σ := by
  rcases compMinAboveOpt_spec (compMaxBelowOpt_eq_some_iff.mp h) with ⟨hle, hsupp, hmin⟩
  refine ⟨compBruhatLe_comp_rev_iff.mp hle, fun r hr ↦ ?_, fun γ hγα hγS ↦ ?_⟩
  · have hr' : Fin.rev r ∈ compSupport (σ ∘ Fin.rev) := by
      rw [compSupport_comp_rev]; exact Finset.mem_image_of_mem _ hr
    rcases Finset.mem_image.mp (hsupp hr') with ⟨s, hs, hsr⟩; exact (Fin.rev_injective hsr) ▸ hs
  · exact compBruhatLe_comp_rev_iff.mp (hmin (γ ∘ Fin.rev) (compBruhatLe_comp_rev_iff.mpr hγα)
      (by rw [compSupport_comp_rev]; exact Finset.image_subset_image hγS))

/-- Three-way existence characterization for $M(\alpha, S)$. -/
theorem compMaxBelowOpt_isSome_tfae (α : Fin n → ℕ) (S : Finset (Fin n)) :
    List.TFAE
      [(compSupport α).card ≤ S.card ∧
         SubsetBruhatLe (botSubset S (compSupport α).card) (compSupport α),
       (compMaxBelowOpt α S).isSome,
       ∃ γ : Fin n → ℕ, CompBruhatLe γ α ∧ compSupport γ ⊆ S] := by
  tfae_have 1 ↔ 2 := by
    rw [compMaxBelowOpt_def, Option.isSome_map, compMinAboveOpt_isSome_iff_galeSetLe,
      compSupport_comp_rev, galeSetLe_rev_iff_botSubset_le]
  tfae_have 2 ↔ 3 :=
    ⟨fun hs ↦ let ⟨σ, hσ⟩ := Option.isSome_iff_exists.mp hs
      ⟨σ, (compMaxBelowOpt_spec hσ).1, (compMaxBelowOpt_spec hσ).2.1⟩,
     fun ⟨γ, hγα, hγS⟩ ↦ by
      rw [compMaxBelowOpt_def, Option.isSome_map, compMinAboveOpt_isSome_iff_galeSetLe,
        compSupport_comp_rev]
      have hsup := (compBruhatLe_comp_rev_iff.mpr hγα).subsetBruhatLe_support
      rw [compSupport_comp_rev, compSupport_comp_rev, subsetBruhatLe_iff_galeSetLe] at hsup
      exact galeSetLe_of_subset_right (Finset.image_subset_image hγS) hsup.2⟩
  tfae_finish

/-- Existence criterion for $M(\alpha, S)$ in terms of `botSubset`. -/
theorem compMaxBelowOpt_isSome_iff (α : Fin n → ℕ) (S : Finset (Fin n)) :
    (compMaxBelowOpt α S).isSome ↔
      (compSupport α).card ≤ S.card ∧
        SubsetBruhatLe (botSubset S (compSupport α).card) (compSupport α) :=
  (compMaxBelowOpt_isSome_tfae α S).out 2 1

theorem compMaxBelowOpt_eq_none_iff (α : Fin n → ℕ) (S : Finset (Fin n)) :
    compMaxBelowOpt α S = none ↔ ¬ ∃ γ : Fin n → ℕ, CompBruhatLe γ α ∧ compSupport γ ⊆ S := by
  have h : (compMaxBelowOpt α S).isSome ↔ ∃ γ : Fin n → ℕ, CompBruhatLe γ α ∧ compSupport γ ⊆ S :=
    (compMaxBelowOpt_isSome_tfae α S).out 2 3
  rw [← Option.not_isSome_iff_eq_none, h]

/-- Peel-shift duality between $m(\gamma, S)$ and $M(\alpha, S)$ when
`S.card = (compSupport α).card`. -/
theorem compMinAboveOpt_add_iff_compMaxBelowOpt_peel {α γ : Fin n → ℕ} {S : Finset (Fin n)}
    (hcard : S.card = (compSupport α).card) :
    (∃ m : Fin n → ℕ, compMinAboveOpt γ S = some m ∧ CompBruhatLe (indicatorComp S + m) α) ↔
      (∃ M : Fin n → ℕ, compMaxBelowOpt α S = some M ∧ CompBruhatLe γ (peelComp M)) := by
  have hsupp_add : ∀ m : Fin n → ℕ, compSupport m ⊆ S →
      compSupport (indicatorComp S + m) = S ∧ peelComp (indicatorComp S + m) = m := fun m hm ↦ by
    have hz : ∀ i, i ∉ S → m i = 0 := fun i hi ↦
      by_contra fun hne ↦ hi (hm (mem_compSupport_iff.mpr (Nat.pos_of_ne_zero hne)))
    refine ⟨by ext i; by_cases hi : i ∈ S <;> simp [hi, hz i],
      by ext i; by_cases hi : i ∈ S <;> simp [hi, hz i]⟩
  constructor
  · rintro ⟨m, hm, hle⟩
    rcases compMinAboveOpt_spec hm with ⟨hγm, hmS, _⟩
    rcases hsupp_add m hmS with ⟨hsupp, hpeel⟩
    have hM_iff : (compMaxBelowOpt α S).isSome ↔ ∃ δ, CompBruhatLe δ α ∧ compSupport δ ⊆ S :=
      (compMaxBelowOpt_isSome_tfae α S).out 2 3
    rcases Option.isSome_iff_exists.mp (hM_iff.mpr ⟨indicatorComp S + m, hle, hsupp.subset⟩) with
      ⟨M, hM⟩
    refine ⟨M, hM, compBruhatLe_trans hγm ?_⟩
    simpa only [hpeel] using ((compMaxBelowOpt_spec hM).2.2 _ hle hsupp.subset).peelComp
  · rintro ⟨M, hM, hγM⟩
    rcases compMaxBelowOpt_spec hM with ⟨hMα, hMS, _⟩
    have hpeel_sub : compSupport (peelComp M) ⊆ S := (compSupport_peelComp_subset M).trans hMS
    have hm_iff : (compMinAboveOpt γ S).isSome ↔ ∃ δ, CompBruhatLe γ δ ∧ compSupport δ ⊆ S :=
      (compMinAboveOpt_isSome_tfae γ S).out 2 3
    rcases Option.isSome_iff_exists.mp (hm_iff.mpr ⟨peelComp M, hγM, hpeel_sub⟩) with ⟨m, hm⟩
    rcases compMinAboveOpt_spec hm with ⟨_, hmS, hm_min⟩
    rcases hsupp_add m hmS with ⟨hsupp, hpeel⟩
    have hMsupp : compSupport M = S := Finset.eq_of_subset_of_card_le hMS (by
      rw [hcard, ← (subsetBruhatLe_iff_galeSetLe.mp hMα.subsetBruhatLe_support).1])
    exact ⟨m, hm, compBruhatLe_trans (compBruhatLe_iff_support_and_peelComp.mpr
      ⟨by rw [hsupp, hMsupp]; exact subsetBruhatLe_refl S,
        by rw [hpeel]; exact hm_min _ hγM hpeel_sub⟩) hMα⟩

end MinAboveMaxBelow

end Papers.arxiv_2206_08993
