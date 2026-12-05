module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Spiro, Sam Adriaensen, Sam Mattheus,
   "Incidence-free sets and edge domination in incidence graphs", arXiv:2211.14339,
   https://arxiv.org/abs/2211.14339, DOI: https://doi.org/10.1002/jcd.21925. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Configuration.IncidenceStructure
public import PaperLib.Combinatorics.Configuration.BlockDesign
public import PaperLib.Combinatorics.Configuration.LeviGraph
public import PaperLib.Combinatorics.Domination.EdgeDomination
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General Edge-Domination and Incidence-Free Bounds for Incidence Structures

Formalizes Section 2 and Section 3 (Definition 3.1 and Lemmas 3.2–3.3) of
*Incidence-free sets and edge domination in incidence graphs*
(`arXiv:2211.14339v1`, `main.tex`, lines 135–315) on canonical
`Configuration` carriers `(P, L)` with `[Membership P L]` and their Levi incidence graphs
`Configuration.leviGraph P L`.

## Main declarations

- **Paper edge-domination shorthand**: `Papers.arxiv_2211_14339.edgeDominationNumber`.
- **Incidence-free extraction**:
  `Papers.arxiv_2211_14339.exists_isIncidenceFree_of_edgeDominationNumber`,
  `Papers.arxiv_2211_14339.exists_isIncidenceFree_add_of_edgeDominationNumber`,
  `Papers.arxiv_2211_14339.exists_isIncidenceFree_card_eq_sub`,
  `Papers.arxiv_2211_14339.card_sub_maxEquinumerousIncidenceFree_le_edgeDominationNumber`.
- **Biregular matching**:
  `Papers.arxiv_2211_14339.exists_matching_covering_left_of_biregular`.
- **Trivial upper bound and design tightness**:
  `Papers.arxiv_2211_14339.edgeDominationNumber_le_card_points`,
  `Papers.arxiv_2211_14339.edgeDominationNumber_eq_card_points_iff`.
- **Second-moment intersecting-block lower bound**:
  `Papers.arxiv_2211_14339.card_blocksIntersecting_mul_ge_of_isIncidenceType`,
  `Papers.arxiv_2211_14339.card_blocksIntersecting_ge_of_isIncidenceType`,
  `Papers.arxiv_2211_14339.lemBlocksThroughPoints_equality_false_at_empty`,
  `Papers.arxiv_2211_14339.card_blocksIntersecting_eq_iff_isMaximalArc`.
- **Linear intersecting-block lower bound for small sets**:
  `Papers.arxiv_2211_14339.card_blocksIntersecting_ge_linear_of_isIncidenceType`,
  `Papers.arxiv_2211_14339.card_blocksIntersecting_ge_linear_real_of_isIncidenceType`,
  `Papers.arxiv_2211_14339.card_blocksIntersecting_eq_linear_iff_no_three_collinear`.

## Source correspondence

Corresponds to `main.tex`, Section 2 and Section 3 (lines 187–315):
- `\label{EdgeDomToIncidenceFree}` (lines 191–198):
  `exists_isIncidenceFree_of_edgeDominationNumber`,
  `exists_isIncidenceFree_add_of_edgeDominationNumber`,
  `exists_isIncidenceFree_card_eq_sub`,
  `card_sub_maxEquinumerousIncidenceFree_le_edgeDominationNumber`.
- `\label{LmBiregular}` (lines 205–207): `exists_matching_covering_left_of_biregular`.
- `\label{LmLargeRepNumber}` (lines 211–225):
  `edgeDominationNumber_le_card_points`, `edgeDominationNumber_eq_card_points_iff`.
- `\label{LemBlocksThroughPoints}` (lines 260–286):
  `card_blocksIntersecting_mul_ge_of_isIncidenceType`,
  `card_blocksIntersecting_ge_of_isIncidenceType`,
  `lemBlocksThroughPoints_equality_false_at_empty`,
  `card_blocksIntersecting_eq_iff_isMaximalArc`.
- `\label{LmIneqCap}` (lines 291–310):
  `card_blocksIntersecting_ge_linear_of_isIncidenceType`,
  `card_blocksIntersecting_ge_linear_real_of_isIncidenceType`,
  `card_blocksIntersecting_eq_linear_iff_no_three_collinear`.

## Formalization Notes

- In `\label{LemBlocksThroughPoints}` (`main.tex:264`), the equality characterization omits the
  hypothesis `S ≠ ∅`: for `S = ∅`, both sides equal `0` while maximal arcs are required to be
  nonempty (`main.tex:243`). `lemBlocksThroughPoints_equality_false_at_empty` witnesses this
  failure on the cyclic Fano plane, and `card_blocksIntersecting_eq_iff_isMaximalArc` states the
  repaired equivalence for nonempty `S`.
-/

@[expose] public section

namespace Papers.arxiv_2211_14339

open Configuration SimpleGraph

/-- The edge domination number $\gamma_e(D)$ of an incidence structure `(P, L)`, defined as the
edge domination number of its Levi incidence graph `Configuration.leviGraph P L`. -/
noncomputable abbrev edgeDominationNumber (P L : Type*) [Membership P L] : ℕ :=
  (Configuration.leviGraph P L).edgeDominationNumber

/-! ### Section 2: Preliminaries -/

section Preliminaries

variable {P L : Type*} [Membership P L]

private lemma card_covered_points_le [Fintype P]
    {Γ : Finset (Sym2 (P ⊕ L))} (hΓ : (Γ : Set (Sym2 (P ⊕ L))) ⊆ (leviGraph P L).edgeSet)
    [DecidablePred fun p : P ↦ ∃ e ∈ Γ, (Sum.inl p : P ⊕ L) ∈ e] :
    (Finset.univ.filter fun p : P ↦ ∃ e ∈ Γ, (Sum.inl p : P ⊕ L) ∈ e).card ≤ Γ.card := by
  classical
  let cov : Finset P := Finset.univ.filter fun p : P ↦ ∃ e ∈ Γ, (Sum.inl p : P ⊕ L) ∈ e
  have hex : ∀ p ∈ cov, ∃ e ∈ Γ, (Sum.inl p : P ⊕ L) ∈ e := fun p hp ↦ (Finset.mem_filter.mp hp).2
  choose f hfΓ hfp using hex
  have hinj : Set.InjOn (fun p : P ↦ if h : p ∈ cov then f p h else s(Sum.inl p, Sum.inl p))
      (cov : Set P) := by
    intro p₁ hp₁ p₂ hp₂ heq
    have hp₁' : p₁ ∈ cov := Finset.mem_coe.mp hp₁
    have hp₂' : p₂ ∈ cov := Finset.mem_coe.mp hp₂
    simp only [hp₁', hp₂', dite_true] at heq
    have hedge : f p₁ hp₁' ∈ (leviGraph P L).edgeSet := hΓ (hfΓ p₁ hp₁')
    have h1 : (Sum.inl p₁ : P ⊕ L) ∈ f p₁ hp₁' := hfp p₁ hp₁'
    have h2 : (Sum.inl p₂ : P ⊕ L) ∈ f p₁ hp₁' := heq ▸ hfp p₂ hp₂'
    induction hfe : f p₁ hp₁' using Sym2.ind with | _ u v =>
    rw [hfe] at hedge h1 h2
    have hadj : (leviGraph P L).Adj u v := hedge
    rcases Sym2.mem_iff.mp h1 with hu | hv <;> rcases Sym2.mem_iff.mp h2 with hu' | hv'
    · exact Sum.inl.inj (hu.trans hu'.symm)
    · rw [← hu, ← hv'] at hadj; exact False.elim hadj
    · rw [← hu', ← hv] at hadj; exact False.elim hadj
    · exact Sum.inl.inj (hv.trans hv'.symm)
  have hsub : cov.image (fun p : P ↦ if h : p ∈ cov then f p h else s(Sum.inl p, Sum.inl p)) ⊆
      Γ := by
    intro e he
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    simpa [hp] using hfΓ p hp
  calc cov.card
      = (cov.image fun p : P ↦ if h : p ∈ cov then f p h else s(Sum.inl p, Sum.inl p)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ Γ.card := Finset.card_le_card hsub

private lemma card_covered_lines_le [Fintype L]
    {Γ : Finset (Sym2 (P ⊕ L))} (hΓ : (Γ : Set (Sym2 (P ⊕ L))) ⊆ (leviGraph P L).edgeSet)
    [DecidablePred fun l : L ↦ ∃ e ∈ Γ, (Sum.inr l : P ⊕ L) ∈ e] :
    (Finset.univ.filter fun l : L ↦ ∃ e ∈ Γ, (Sum.inr l : P ⊕ L) ∈ e).card ≤ Γ.card := by
  classical
  let eIso := leviGraphDualIso P L
  let Γ' : Finset (Sym2 (Dual L ⊕ Dual P)) := Γ.image (Sym2.map eIso)
  have hΓ' : (Γ' : Set (Sym2 (Dual L ⊕ Dual P))) ⊆ (leviGraph (Dual L) (Dual P)).edgeSet := by
    rintro _ hx
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    exact eIso.map_mem_edgeSet_iff.mpr (hΓ (Finset.mem_coe.mp hf))
  let covL : Finset L := Finset.univ.filter fun l : L ↦ ∃ e ∈ Γ, (Sum.inr l : P ⊕ L) ∈ e
  let covD : Finset (Dual L) := Finset.univ.filter fun l : Dual L ↦
    ∃ e ∈ Γ', (Sum.inl l : Dual L ⊕ Dual P) ∈ e
  have hcard_eq : covL.card = covD.card := by
    refine Finset.card_bij (fun l _ ↦ Dual.toDual l) (fun l hl ↦ ?_)
      (fun _ _ _ _ h ↦ Dual.toDual.injective h) (fun d hd ↦ ?_)
    · obtain ⟨e, heΓ, hle⟩ := (Finset.mem_filter.mp hl).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.map eIso e,
        Finset.mem_image.mpr ⟨e, heΓ, rfl⟩,
        Sym2.mem_map.mpr ⟨Sum.inr l, hle, rfl⟩⟩
    · obtain ⟨e', he'Γ', hde'⟩ := (Finset.mem_filter.mp hd).2
      obtain ⟨e, heΓ, rfl⟩ := Finset.mem_image.mp he'Γ'
      obtain ⟨v, hve, hv_eq⟩ := Sym2.mem_map.mp hde'
      refine ⟨Dual.ofDual d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, heΓ, ?_⟩,
        Dual.toDual_ofDual d⟩
      have hvin : v = Sum.inr (Dual.ofDual d) :=
        eIso.injective (hv_eq.trans (by simp [eIso]))
      exact hvin ▸ hve
  exact hcard_eq.trans_le ((card_covered_points_le hΓ').trans Finset.card_image_le)

/-- **Incidence-free extraction (`ℕ`-addition form)**: every finite incidence structure `(P, L)`
admits an incidence-free pair `(X, Y)` with `|P| ≤ |X| + γ_e(P, L)` and `|L| ≤ |Y| + γ_e(P, L)`. -/
theorem exists_isIncidenceFree_add_of_edgeDominationNumber [Fintype P] [Fintype L] :
    ∃ (X : Finset P) (Y : Finset L),
      IsIncidenceFree P L (X : Set P) (Y : Set L) ∧
        Fintype.card P ≤ X.card + edgeDominationNumber P L ∧
        Fintype.card L ≤ Y.card + edgeDominationNumber P L := by
  classical
  obtain ⟨Γ, hΓ, hΓcard⟩ :=
    (leviGraph P L).exists_isEdgeDominatingSet_card_eq_edgeDominationNumber
  let covP : Finset P := Finset.univ.filter fun p : P ↦ ∃ e ∈ Γ, (Sum.inl p : P ⊕ L) ∈ e
  let covL : Finset L := Finset.univ.filter fun l : L ↦ ∃ e ∈ Γ, (Sum.inr l : P ⊕ L) ∈ e
  let X : Finset P := Finset.univ.filter fun p : P ↦ ¬ ∃ e ∈ Γ, (Sum.inl p : P ⊕ L) ∈ e
  let Y : Finset L := Finset.univ.filter fun l : L ↦ ¬ ∃ e ∈ Γ, (Sum.inr l : P ⊕ L) ∈ e
  refine ⟨X, Y, fun p hp l hl hpl ↦ ?_, ?_, ?_⟩
  · have hpX : ¬ ∃ e ∈ Γ, (Sum.inl p : P ⊕ L) ∈ e := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
    have hlY : ¬ ∃ e ∈ Γ, (Sum.inr l : P ⊕ L) ∈ e := (Finset.mem_filter.mp (Finset.mem_coe.mp hl)).2
    obtain ⟨e', he', v, hv1, hv2⟩ := hΓ.2 s(Sum.inl p, Sum.inr l) hpl
    rcases Sym2.mem_iff.mp hv1 with rfl | rfl
    · exact hpX ⟨e', Finset.mem_coe.mp he', hv2⟩
    · exact hlY ⟨e', Finset.mem_coe.mp he', hv2⟩
  · have hpart : covP.card + X.card = Fintype.card P := by
      simpa [covP, X] using Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset P)) (p := fun p : P ↦ ∃ e ∈ Γ, (Sum.inl p : P ⊕ L) ∈ e)
    have hcov : covP.card ≤ Γ.card := card_covered_points_le hΓ.1
    change Fintype.card P ≤ X.card + (leviGraph P L).edgeDominationNumber
    omega
  · have hpart : covL.card + Y.card = Fintype.card L := by
      simpa [covL, Y] using Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset L)) (p := fun l : L ↦ ∃ e ∈ Γ, (Sum.inr l : P ⊕ L) ∈ e)
    have hcov : covL.card ≤ Γ.card := card_covered_lines_le hΓ.1
    change Fintype.card L ≤ Y.card + (leviGraph P L).edgeDominationNumber
    omega

/-- **Incidence-free extraction**: every finite incidence structure `(P, L)` admits an
incidence-free pair `(X, Y)` with `|P| - γ_e(P, L) ≤ |X|` and `|L| - γ_e(P, L) ≤ |Y|`. -/
theorem exists_isIncidenceFree_of_edgeDominationNumber [Fintype P] [Fintype L] :
    ∃ (X : Finset P) (Y : Finset L),
      IsIncidenceFree P L (X : Set P) (Y : Set L) ∧
        Fintype.card P - edgeDominationNumber P L ≤ X.card ∧
        Fintype.card L - edgeDominationNumber P L ≤ Y.card := by
  obtain ⟨X, Y, hXY, hX, hY⟩ :=
    exists_isIncidenceFree_add_of_edgeDominationNumber (P := P) (L := L)
  exact ⟨X, Y, hXY, by omega, by omega⟩

/-- **Exact-size incidence-free extraction**: every finite incidence structure `(P, L)` admits an
incidence-free pair `(X, Y)` with `|X| = |P| - γ_e(P, L)` and `|Y| = |L| - γ_e(P, L)`. -/
theorem exists_isIncidenceFree_card_eq_sub [Fintype P] [Fintype L] :
    ∃ (X : Finset P) (Y : Finset L),
      IsIncidenceFree P L (X : Set P) (Y : Set L) ∧
        X.card = Fintype.card P - edgeDominationNumber P L ∧
        Y.card = Fintype.card L - edgeDominationNumber P L := by
  obtain ⟨X, Y, hXY, hX, hY⟩ := exists_isIncidenceFree_of_edgeDominationNumber (P := P) (L := L)
  obtain ⟨X', hX'sub, hX'card⟩ := Finset.exists_subset_card_eq hX
  obtain ⟨Y', hY'sub, hY'card⟩ := Finset.exists_subset_card_eq hY
  exact ⟨X', Y', hXY.mono (Finset.coe_subset.mpr hX'sub) (Finset.coe_subset.mpr hY'sub),
    hX'card, hY'card⟩

/-- When `|P| = |L|`, the edge domination number satisfies
`|P| - maxEquinumerousIncidenceFree P L ≤ edgeDominationNumber P L`. -/
theorem card_sub_maxEquinumerousIncidenceFree_le_edgeDominationNumber [Fintype P] [Fintype L]
    (hcard : Fintype.card P = Fintype.card L) :
    Fintype.card P - maxEquinumerousIncidenceFree P L ≤ edgeDominationNumber P L := by
  obtain ⟨X, Y, hXY, hXcard, hYcard⟩ := exists_isIncidenceFree_card_eq_sub (P := P) (L := L)
  have heq : IsEquinumerousIncidenceFree X Y := ⟨hXY, by rw [hXcard, hYcard, hcard]⟩
  have hle : X.card ≤ maxEquinumerousIncidenceFree P L := le_maxEquinumerousIncidenceFree heq
  omega

/-- **Biregular matching lemma**: a finite biregular bipartite relation on `(U, W)` with
`|U| ≤ |W|` and left degree `dU ≥ 1` admits an injective matching covering `U`. -/
theorem exists_matching_covering_left_of_biregular {U W : Type*} [Fintype U] [Fintype W]
    {adj : U → W → Prop} [DecidableRel adj] {dU dW : ℕ}
    (hdU : 1 ≤ dU) (hcard : Fintype.card U ≤ Fintype.card W)
    (hregU : ∀ u : U, (Finset.univ.filter (adj u)).card = dU)
    (hregW : ∀ w : W, (Finset.univ.filter fun u ↦ adj u w).card = dW) :
    ∃ f : U → W, Function.Injective f ∧ ∀ u, adj u (f u) :=
  SimpleGraph.exists_inj_of_biregular hdU hcard hregU hregW

/-- **Trivial upper bound**: for every incidence structure `(P, L)` with finite point set,
`edgeDominationNumber P L ≤ Fintype.card P`. -/
theorem edgeDominationNumber_le_card_points [Fintype P] :
    edgeDominationNumber P L ≤ Fintype.card P := by
  classical
  let P' : Finset P := Finset.univ.filter fun p : P ↦ ∃ l : L, p ∈ l
  have hex : ∀ p : P', ∃ l : L, p.1 ∈ l := fun p ↦ (Finset.mem_filter.mp p.2).2
  choose f hf using hex
  let Γ : Finset (Sym2 (P ⊕ L)) := P'.attach.image fun p ↦ s(Sum.inl p.1, Sum.inr (f p))
  have hdom : (leviGraph P L).IsEdgeDominatingSet (Γ : Set (Sym2 (P ⊕ L))) := by
    refine ⟨?_, fun e he ↦ ?_⟩
    · intro e he
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
      exact hf p
    · induction e using Sym2.ind with | _ u v =>
      have hadj : (leviGraph P L).Adj u v := he
      rcases u with p | l <;> rcases v with p' | l'
      · exact False.elim hadj
      · have hp' : p ∈ P' := Finset.mem_filter.mpr ⟨Finset.mem_univ p, ⟨l', hadj⟩⟩
        refine ⟨s(Sum.inl p, Sum.inr (f ⟨p, hp'⟩)), ?_, Sum.inl p, by simp, by simp⟩
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨p, hp'⟩, Finset.mem_attach _ _, rfl⟩)
      · have hp' : p' ∈ P' := Finset.mem_filter.mpr ⟨Finset.mem_univ p', ⟨l, hadj⟩⟩
        refine ⟨s(Sum.inl p', Sum.inr (f ⟨p', hp'⟩)), ?_, Sum.inl p', by simp, by simp⟩
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨p', hp'⟩, Finset.mem_attach _ _, rfl⟩)
      · exact False.elim hadj
  calc edgeDominationNumber P L
      ≤ Γ.card := (leviGraph P L).edgeDominationNumber_le_of_isEdgeDominatingSet hdom
    _ ≤ P'.attach.card := Finset.card_image_le
    _ = P'.card := Finset.card_attach
    _ ≤ Fintype.card P := Finset.card_le_univ P'

/-- **Tightness of the trivial upper bound in block designs**: in a finite `(k, lam)`-block design
with `2 ≤ |P|` and `1 ≤ lam`, `edgeDominationNumber P L = |P|` if and only if
`|P| ≤ replicationNumber P k lam`. -/
theorem edgeDominationNumber_eq_card_points_iff [Fintype P] [Finite L] {k lam : ℕ}
    [IsBlockDesign P L k lam] (hP : 2 ≤ Fintype.card P) (hlam : 1 ≤ lam) :
    edgeDominationNumber P L = Fintype.card P ↔
      Fintype.card P ≤ replicationNumber P k lam := by
  classical
  cases nonempty_fintype L
  have hk₂ : 2 ≤ k := IsBlockDesign.two_le_of_two_le_card (L := L)
    (by rwa [Nat.card_eq_fintype_card]) hlam
  have hreg : IsPointRegular P L (replicationNumber P k lam) := IsBlockDesign.isPointRegular hk₂
  set r := replicationNumber P k lam
  constructor
  · intro heq
    by_contra hlt
    push Not at hlt
    have : Nonempty P := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨p₀⟩ := ‹Nonempty P›
    let L₀ := {l : L // p₀ ∈ l}
    let P₀ := {q : P // q ≠ p₀}
    have hcardL₀ : Fintype.card L₀ = r := by
      rw [← Nat.card_eq_fintype_card, ← lineCount]
      exact hreg.lineCount_eq p₀
    have hcardP₀ : Fintype.card P₀ = Fintype.card P - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have hregL₀ : ∀ l : L₀, (Finset.univ.filter fun q : P₀ ↦ q.1 ∈ l.1).card = k - 1 := by
      intro l
      have hcard_l : (Finset.univ.filter fun q : P ↦ q ∈ l.1).card = k := by
        rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← pointCount]
        exact IsLineRegular.pointCount_eq (P := P) (k := k) l.1
      have he : {q : P₀ // q.1 ∈ l.1} ≃ {q : P // q ∈ (Finset.univ.filter (· ∈ l.1)).erase p₀} :=
        { toFun := fun x ↦ ⟨x.1.1, Finset.mem_erase.mpr ⟨x.1.2, by simp [x.2]⟩⟩
          invFun := fun y ↦ ⟨⟨y.1, (Finset.mem_erase.mp y.2).1⟩,
            (Finset.mem_filter.mp (Finset.mem_erase.mp y.2).2).2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [← Fintype.card_subtype, Fintype.card_congr he, Fintype.card_coe,
        Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ p₀, l.2⟩), hcard_l]
    have hregP₀ : ∀ q : P₀, (Finset.univ.filter fun l : L₀ ↦ q.1 ∈ l.1).card = lam := by
      intro q
      have he : {l : L₀ // q.1 ∈ l.1} ≃ {l : L // p₀ ∈ l ∧ q.1 ∈ l} :=
        ⟨fun x ↦ ⟨x.1.1, x.1.2, x.2⟩, fun y ↦ ⟨⟨y.1, y.2.1⟩, y.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [← Fintype.card_subtype, Fintype.card_congr he, ← Nat.card_eq_fintype_card,
        ← pairLineCount_def]
      exact IsPairwiseBalanced.pairLineCount_eq (m := lam) q.2.symm
    obtain ⟨f, hf_inj, hf_mem⟩ := exists_matching_covering_left_of_biregular
      (adj := fun (l : L₀) (q : P₀) ↦ q.1 ∈ l.1) (dU := k - 1) (dW := lam)
      (by omega) (by omega) hregL₀ hregP₀
    have hex_line : ∀ q : P₀, ∃ l : L, q.1 ∈ l := fun q ↦ by
      have hpos : 0 < Nat.card {l : L // p₀ ∈ l ∧ q.1 ∈ l} := by
        rw [← pairLineCount_def, IsPairwiseBalanced.pairLineCount_eq (m := lam) q.2.symm]
        exact hlam
      obtain ⟨⟨l, _, hql⟩⟩ := (Nat.card_pos_iff.mp hpos).1
      exact ⟨l, hql⟩
    choose g hg using hex_line
    let matchL : P₀ → L := fun q ↦
      if h : ∃ l : L₀, f l = q then (Classical.choose h).1 else g q
    have hmatch_mem : ∀ q : P₀, q.1 ∈ matchL q := fun q ↦ by
      dsimp only [matchL]
      split_ifs with h
      · have hmem := hf_mem (Classical.choose h)
        rwa [Classical.choose_spec h] at hmem
      · exact hg q
    let Γ : Finset (Sym2 (P ⊕ L)) :=
      Finset.univ.image fun q : P₀ ↦ s(Sum.inl q.1, Sum.inr (matchL q))
    have hdom : (leviGraph P L).IsEdgeDominatingSet (Γ : Set (Sym2 (P ⊕ L))) := by
      refine ⟨?_, fun e he ↦ ?_⟩
      · intro e he
        obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
        exact hmatch_mem q
      · induction e using Sym2.ind with | _ u v =>
        have hadj : (leviGraph P L).Adj u v := he
        have hstep : ∀ (p : P) (l : L), p ∈ l →
            ∃ e' ∈ (Γ : Set (Sym2 (P ⊕ L))),
              ∃ w : P ⊕ L, w ∈ s(Sum.inl p, Sum.inr l) ∧ w ∈ e' := by
          intro p l hpl
          by_cases hp : p = p₀
          · subst hp
            let l₀ : L₀ := ⟨l, hpl⟩
            let q : P₀ := f l₀
            have hq_ex : ∃ l' : L₀, f l' = q := ⟨l₀, rfl⟩
            have hchoose : Classical.choose hq_ex = l₀ := hf_inj (Classical.choose_spec hq_ex)
            have hm : matchL q = l := by simp [matchL, hq_ex, hchoose, l₀]
            refine ⟨s(Sum.inl q.1, Sum.inr (matchL q)), ?_, Sum.inr l, by simp, by simp [hm]⟩
            exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨q, Finset.mem_univ q, rfl⟩)
          · let q : P₀ := ⟨p, hp⟩
            refine ⟨s(Sum.inl q.1, Sum.inr (matchL q)), ?_, Sum.inl p, by simp, by simp [q]⟩
            exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨q, Finset.mem_univ q, rfl⟩)
        rcases u with p | l <;> rcases v with p' | l'
        · exact False.elim hadj
        · exact hstep p l' hadj
        · obtain ⟨e', he', w, hw1, hw2⟩ := hstep p' l hadj
          exact ⟨e', he', w, Sym2.eq_swap ▸ hw1, hw2⟩
        · exact False.elim hadj
    have hle : edgeDominationNumber P L ≤ Fintype.card P - 1 :=
      ((leviGraph P L).edgeDominationNumber_le_of_isEdgeDominatingSet hdom).trans
        (Finset.card_image_le.trans (by simp [hcardP₀]))
    omega
  · intro hr
    refine le_antisymm edgeDominationNumber_le_card_points ?_
    obtain ⟨Γ, hΓ, hΓcard⟩ :=
      (leviGraph P L).exists_isEdgeDominatingSet_card_eq_edgeDominationNumber
    change Fintype.card P ≤ (leviGraph P L).edgeDominationNumber
    rw [← hΓcard]
    let covP : Finset P := Finset.univ.filter fun p : P ↦ ∃ e ∈ Γ, (Sum.inl p : P ⊕ L) ∈ e
    by_cases hall : covP = Finset.univ
    · have hcov : covP.card ≤ Γ.card := card_covered_points_le hΓ.1
      have hcard : covP.card = Fintype.card P := by rw [hall, Finset.card_univ]
      omega
    · have hex : ∃ p : P, p ∉ covP := by
        by_contra hno; push Not at hno
        exact hall (Finset.eq_univ_iff_forall.mpr hno)
      obtain ⟨p, hp⟩ := hex
      have hp_not : ¬ ∃ e ∈ Γ, (Sum.inl p : P ⊕ L) ∈ e := fun h ↦
        hp (Finset.mem_filter.mpr ⟨Finset.mem_univ p, h⟩)
      let Lp : Finset L := Finset.univ.filter (p ∈ ·)
      let covL : Finset L := Finset.univ.filter fun l : L ↦ ∃ e ∈ Γ, (Sum.inr l : P ⊕ L) ∈ e
      have hsub : Lp ⊆ covL := by
        intro l hl
        have hpl : p ∈ l := (Finset.mem_filter.mp hl).2
        obtain ⟨e', he', v, hv1, hv2⟩ := hΓ.2 s(Sum.inl p, Sum.inr l) hpl
        rcases Sym2.mem_iff.mp hv1 with rfl | rfl
        · exact False.elim (hp_not ⟨e', Finset.mem_coe.mp he', hv2⟩)
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ l, ⟨e', Finset.mem_coe.mp he', hv2⟩⟩
      have hLp_card : Lp.card = r := by
        rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← lineCount]
        exact hreg.lineCount_eq p
      have hcovL : covL.card ≤ Γ.card := card_covered_lines_le hΓ.1
      have hle_cov : r ≤ covL.card := hLp_card ▸ Finset.card_le_card hsub
      omega

end Preliminaries

/-! ### Section 3: Lower Bounds on Intersecting Blocks, Incidence-Free Sets, and Edge Domination -/

section MomentIdentities

variable {P L : Type*} [Membership P L]

private noncomputable def interCard (S : Finset P) (l : L) : ℕ := by
  classical exact (S.filter (· ∈ l)).card

private lemma interCard_eq_card_filter [∀ p : P, ∀ l : L, Decidable (p ∈ l)] (S : Finset P)
    (l : L) : interCard S l = (S.filter (· ∈ l)).card := by
  classical
  dsimp only [interCard]
  congr 1; ext p; simp

private lemma interCard_eq_natCard (S : Finset P) (l : L) :
    interCard S l = Nat.card {p : P // p ∈ (S : Set P) ∧ p ∈ l} := by
  classical
  dsimp only [interCard]
  have he : {p : P // p ∈ S.filter (· ∈ l)} ≃ {p : P // p ∈ (S : Set P) ∧ p ∈ l} :=
    ⟨fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).1, (Finset.mem_filter.mp x.2).2⟩,
      fun y ↦ ⟨y.1, Finset.mem_filter.mpr ⟨y.2.1, y.2.2⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr he]

private lemma interCard_eq_zero_of_notMem [Fintype L] {S : Finset P} {l : L}
    (hl : l ∉ blocksIntersecting L S) : interCard S l = 0 := by
  classical
  rw [interCard_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp hpl
  exact hl (mem_blocksIntersecting.mpr ⟨p, hp, hpl⟩)

private lemma sum_interCard_eq [Fintype L] {r : ℕ} [IsPointRegular P L r] (S : Finset P) :
    ∑ l ∈ blocksIntersecting L S, interCard S l = r * S.card := by
  classical
  calc ∑ l ∈ blocksIntersecting L S, interCard S l
      = ∑ l : L, interCard S l :=
        Finset.sum_subset (Finset.subset_univ _) fun l _ hl ↦ interCard_eq_zero_of_notMem hl
    _ = ∑ l : L, ∑ p ∈ S, if p ∈ l then 1 else 0 :=
        Finset.sum_congr rfl fun l _ ↦ by rw [interCard_eq_card_filter, Finset.card_filter]
    _ = ∑ p ∈ S, ∑ l : L, if p ∈ l then 1 else 0 := Finset.sum_comm
    _ = ∑ p ∈ S, (Finset.univ.filter (p ∈ · : L → Prop)).card :=
        Finset.sum_congr rfl fun _ _ ↦ (Finset.card_filter _ _).symm
    _ = ∑ _p ∈ S, r := Finset.sum_congr rfl fun p _ ↦ by
        rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← lineCount]
        exact IsPointRegular.lineCount_eq (L := L) (r := r) p
    _ = r * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

private lemma sum_interCard_sq_eq [Fintype L] (S : Finset P) :
    ∑ l ∈ blocksIntersecting L S, interCard S l ^ 2 =
      ∑ p ∈ S, ∑ q ∈ S, pairLineCount L p q := by
  classical
  calc ∑ l ∈ blocksIntersecting L S, interCard S l ^ 2
      = ∑ l : L, interCard S l ^ 2 :=
        Finset.sum_subset (Finset.subset_univ _) fun l _ hl ↦ by
          simp [interCard_eq_zero_of_notMem hl]
    _ = ∑ l : L, ∑ p ∈ S, ∑ q ∈ S, if p ∈ l ∧ q ∈ l then 1 else 0 := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [interCard_eq_card_filter, sq, Finset.card_filter, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        by_cases hp : p ∈ l <;> by_cases hq : q ∈ l <;> simp [hp, hq]
    _ = ∑ p ∈ S, ∑ l : L, ∑ q ∈ S, if p ∈ l ∧ q ∈ l then 1 else 0 := Finset.sum_comm
    _ = ∑ p ∈ S, ∑ q ∈ S, ∑ l : L, if p ∈ l ∧ q ∈ l then 1 else 0 :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ p ∈ S, ∑ q ∈ S, pairLineCount L p q := by
        refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
        rw [← Finset.card_filter, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
          ← pairLineCount_def]

private lemma sum_interCard_sq_le [Fintype L] {v b k r lam : ℕ}
    [IsIncidenceType P L v b k r lam] (S : Finset P) :
    ∑ l ∈ blocksIntersecting L S, interCard S l ^ 2 ≤
      S.card * r + S.card * (S.card - 1) * lam := by
  classical
  have ht : IsTactical P L r k := IsIncidenceType.isTactical (v := v) (b := b) (lam := lam)
  rw [sum_interCard_sq_eq]
  have hinner : ∀ p ∈ S, ∑ q ∈ S, pairLineCount L p q ≤ r + (S.card - 1) * lam := fun p hp ↦ by
    rw [← Finset.add_sum_erase S (fun q ↦ pairLineCount L p q) hp, pairLineCount_self,
      ht.lineCount_eq p]
    have hrest : ∑ q ∈ S.erase p, pairLineCount L p q ≤ (S.card - 1) * lam := by
      calc ∑ q ∈ S.erase p, pairLineCount L p q
          ≤ ∑ _q ∈ S.erase p, lam := Finset.sum_le_sum fun q hq ↦
            IsIncidenceType.pairLineCount_le (v := v) (b := b) (k := k) (r := r)
              (Finset.mem_erase.mp hq).1.symm
        _ = (S.erase p).card * lam := by rw [Finset.sum_const, smul_eq_mul]
        _ = (S.card - 1) * lam := by rw [Finset.card_erase_of_mem hp]
    omega
  calc ∑ p ∈ S, ∑ q ∈ S, pairLineCount L p q
      ≤ ∑ _p ∈ S, (r + (S.card - 1) * lam) := Finset.sum_le_sum hinner
    _ = S.card * (r + (S.card - 1) * lam) := by rw [Finset.sum_const, smul_eq_mul]
    _ = S.card * r + S.card * (S.card - 1) * lam := by ring

private lemma sum_interCard_sq_eq_of_pairwiseBalanced [Fintype L] {r lam : ℕ}
    [IsPointRegular P L r] [IsPairwiseBalanced P L lam] (S : Finset P) :
    ∑ l ∈ blocksIntersecting L S, interCard S l ^ 2 =
      S.card * r + S.card * (S.card - 1) * lam := by
  classical
  rw [sum_interCard_sq_eq]
  have hinner : ∀ p ∈ S, ∑ q ∈ S, pairLineCount L p q = r + (S.card - 1) * lam := fun p hp ↦ by
    rw [← Finset.add_sum_erase S (fun q ↦ pairLineCount L p q) hp, pairLineCount_self,
      IsPointRegular.lineCount_eq (L := L) (r := r) p]
    have hrest : ∑ q ∈ S.erase p, pairLineCount L p q = (S.card - 1) * lam := by
      calc ∑ q ∈ S.erase p, pairLineCount L p q
          = ∑ _q ∈ S.erase p, lam := Finset.sum_congr rfl fun q hq ↦
            IsPairwiseBalanced.pairLineCount_eq (m := lam) (Finset.mem_erase.mp hq).1.symm
        _ = (S.erase p).card * lam := by rw [Finset.sum_const, smul_eq_mul]
        _ = (S.card - 1) * lam := by rw [Finset.card_erase_of_mem hp]
    rw [hrest]
  calc ∑ p ∈ S, ∑ q ∈ S, pairLineCount L p q
      = ∑ _p ∈ S, (r + (S.card - 1) * lam) := Finset.sum_congr rfl hinner
    _ = S.card * (r + (S.card - 1) * lam) := by rw [Finset.sum_const, smul_eq_mul]
    _ = S.card * r + S.card * (S.card - 1) * lam := by ring

private lemma sq_sum_le_card_mul_sum_sq_real {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) f
  simpa using h

private lemma linear_sum_expand_int {α : Type*} (s : Finset α) (f : α → ℤ) :
    ∑ l ∈ s, (f l - 1) * (f l - 2) =
      (∑ l ∈ s, f l ^ 2) - 3 * (∑ l ∈ s, f l) + 2 * (s.card : ℤ) := by
  calc ∑ l ∈ s, (f l - 1) * (f l - 2)
      = ∑ l ∈ s, (f l ^ 2 - 3 * f l + 2) := Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = (∑ l ∈ s, f l ^ 2) - 3 * (∑ l ∈ s, f l) + 2 * (s.card : ℤ) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, nsmul_eq_mul]
        ring

private lemma two_mul_choose_two_int (n : ℕ) :
    2 * (n.choose 2 : ℤ) = (n : ℤ) * ((n - 1 : ℕ) : ℤ) := by
  have hnat : n.choose 2 * 2 = n * (n - 1) := by
    rw [Nat.choose_two_right, Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd]
  have hcast : ((n.choose 2 * 2 : ℕ) : ℤ) = ((n * (n - 1) : ℕ) : ℤ) := by exact_mod_cast hnat
  push_cast at hcast
  linarith

end MomentIdentities

/-! ### Lemma 3.2: Second-Moment Bound on Intersecting Blocks and Erratum -/

section BlocksThroughPoints

variable {P L : Type*} [Membership P L]

/-- **Cleared-denominator intersecting-block bound**: in an incidence structure of type
`(v, b, k, r, lam)` with finite line set, every finite point set `S : Finset P` satisfies
`r^2 * |S| ≤ |blocksIntersecting L S| * (r + (|S| - 1) * lam)`. -/
theorem card_blocksIntersecting_mul_ge_of_isIncidenceType [Fintype L]
    {v b k r lam : ℕ} [IsIncidenceType P L v b k r lam] (S : Finset P) :
    (r : ℝ) ^ 2 * (S.card : ℝ) ≤
      ((blocksIntersecting L S).card : ℝ) * ((r : ℝ) + ((S.card : ℝ) - 1) * (lam : ℝ)) := by
  have ht : IsTactical P L r k := IsIncidenceType.isTactical (v := v) (b := b) (lam := lam)
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simp
  · have hS1_nat : 1 ≤ S.card := Finset.one_le_card.mpr hSne
    have hsum1 : ∑ l ∈ blocksIntersecting L S, (interCard S l : ℝ) = (r : ℝ) * (S.card : ℝ) := by
      exact_mod_cast sum_interCard_eq (P := P) (L := L) (r := r) S
    have hsum2 : ∑ l ∈ blocksIntersecting L S, (interCard S l : ℝ) ^ 2 ≤
        (S.card : ℝ) * ((r : ℝ) + ((S.card : ℝ) - 1) * (lam : ℝ)) := by
      have hcast : ((∑ l ∈ blocksIntersecting L S, interCard S l ^ 2 : ℕ) : ℝ) ≤
          ((S.card * r + S.card * (S.card - 1) * lam : ℕ) : ℝ) := by
        exact_mod_cast sum_interCard_sq_le (P := P) (L := L) (v := v) (b := b) (k := k) (r := r)
          (lam := lam) S
      push_cast [Nat.cast_sub hS1_nat] at hcast
      linarith
    have hcs :=
      sq_sum_le_card_mul_sum_sq_real (blocksIntersecting L S) (fun l ↦ (interCard S l : ℝ))
    rw [hsum1] at hcs
    have hmul : ((r : ℝ) * (S.card : ℝ)) ^ 2 ≤
        ((blocksIntersecting L S).card : ℝ) *
          ((S.card : ℝ) * ((r : ℝ) + ((S.card : ℝ) - 1) * (lam : ℝ))) :=
      hcs.trans (mul_le_mul_of_nonneg_left hsum2 (Nat.cast_nonneg _))
    have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast (show 0 < S.card by omega)
    nlinarith

/-- **Second-moment intersecting-block lower bound**: in an incidence structure of type
`(v, b, k, r, lam)` with finite line set, every finite point set `S : Finset P` satisfies
`r^2 * |S| / (r + (|S| - 1) * lam) ≤ |blocksIntersecting L S|`. -/
theorem card_blocksIntersecting_ge_of_isIncidenceType [Fintype L]
    {v b k r lam : ℕ} [IsIncidenceType P L v b k r lam] (S : Finset P) :
    (r : ℝ) ^ 2 * (S.card : ℝ) / ((r : ℝ) + ((S.card : ℝ) - 1) * (lam : ℝ)) ≤
      ((blocksIntersecting L S).card : ℝ) := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simp
  · have hmul := card_blocksIntersecting_mul_ge_of_isIncidenceType (P := P) (L := L)
      (v := v) (b := b) (k := k) (r := r) (lam := lam) S
    have hlam : (1 : ℝ) ≤ (lam : ℝ) := by
      exact_mod_cast IsIncidenceType.lam_pos (P := P) (L := L) (v := v) (b := b) (k := k) (r := r)
    have hS1 : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast Finset.one_le_card.mpr hSne
    have hr_pos : 0 < (r : ℝ) := by
      obtain ⟨p₁, p₂, _, heq⟩ := IsIncidenceType.exists_pairLineCount_eq (P := P) (L := L)
        (v := v) (b := b) (k := k) (r := r) (lam := lam)
      have ht : IsTactical P L r k := IsIncidenceType.isTactical (v := v) (b := b) (lam := lam)
      have hlam_nat : 1 ≤ lam := IsIncidenceType.lam_pos (P := P) (L := L) (v := v) (b := b)
        (k := k) (r := r)
      have hle : lam ≤ r := by
        rw [← heq, ← ht.lineCount_eq p₁, pairLineCount_def, lineCount,
          Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        exact Fintype.card_le_of_injective
          (fun l : {l : L // p₁ ∈ l ∧ p₂ ∈ l} ↦ (⟨l.1, l.2.1⟩ : {l : L // p₁ ∈ l}))
          (fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : {l : L // p₁ ∈ l} → L) h))
      exact_mod_cast (show 0 < r by omega)
    have hden_pos : 0 < (r : ℝ) + ((S.card : ℝ) - 1) * (lam : ℝ) := by nlinarith
    exact (div_le_iff₀ hden_pos).mpr hmul

/-- On the cyclic Fano plane `(ZMod 7, FanoCyclicLine)`, the empty set `S = ∅` achieves equality in
the second-moment intersecting-block lower bound (`0 = 0`), yet `S` is not a maximal `n`-arc for
any `n : ℕ` because maximal arcs are nonempty by definition. -/
theorem lemBlocksThroughPoints_equality_false_at_empty :
    let S : Finset (ZMod 7) := ∅
    let r : ℕ := replicationNumber (ZMod 7) 3 1
    ((blocksIntersecting FanoCyclicLine S).card : ℝ) =
        (r : ℝ) ^ 2 * (S.card : ℝ) / ((r : ℝ) + ((S.card : ℝ) - 1) * (1 : ℝ)) ∧
      ¬ ∃ n : ℕ, IsMaximalArc (ZMod 7) FanoCyclicLine (S : Set (ZMod 7)) n := by
  refine ⟨by simp, ?_⟩
  rintro ⟨n, hne, -⟩
  simp at hne

/-- **Equality characterization for the second-moment intersecting-block bound**: in a finite
`(k, lam)`-block design with `2 ≤ |P|` and `1 ≤ lam`, a **nonempty** point set `S : Finset P`
achieves equality in the second-moment intersecting-block lower bound if and only if `S` is a
maximal `n`-arc of order `n = 1 + (|S| - 1) / r * lam`. -/
theorem card_blocksIntersecting_eq_iff_isMaximalArc [Fintype P] [Fintype L] {k lam : ℕ}
    [IsBlockDesign P L k lam] (hP : 2 ≤ Fintype.card P) (hlam : 1 ≤ lam)
    {S : Finset P} (hSne : S.Nonempty) :
    let r := replicationNumber P k lam
    ((blocksIntersecting L S).card : ℝ) =
        (r : ℝ) ^ 2 * (S.card : ℝ) / ((r : ℝ) + ((S.card : ℝ) - 1) * (lam : ℝ)) ↔
      ∃ n : ℕ, (n : ℝ) = 1 + ((S.card : ℝ) - 1) / (r : ℝ) * (lam : ℝ) ∧
        IsMaximalArc P L (S : Set P) n := by
  have hk₂ : 2 ≤ k := IsBlockDesign.two_le_of_two_le_card (L := L)
    (by rwa [Nat.card_eq_fintype_card]) hlam
  have hreg : IsPointRegular P L (replicationNumber P k lam) := IsBlockDesign.isPointRegular hk₂
  set r := replicationNumber P k lam
  have hr_pos_nat : 0 < r := by
    have : Nonempty P := Fintype.card_pos_iff.mp (by omega)
    have hmul := IsBlockDesign.replicationNumber_mul_pred_eq (P := P) (L := L) (k := k) (m := lam)
      hk₂
    rw [Nat.card_eq_fintype_card] at hmul
    exact Nat.pos_of_mul_pos_right (hmul.symm ▸ Nat.mul_pos (by omega) (by omega))
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos_nat
  have hS1_nat : 1 ≤ S.card := Finset.one_le_card.mpr hSne
  have hS1 : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS1_nat
  have hlam_pos : (1 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlam
  have hden_pos : 0 < (r : ℝ) + ((S.card : ℝ) - 1) * (lam : ℝ) := by nlinarith
  set μ : ℝ := 1 + ((S.card : ℝ) - 1) / (r : ℝ) * (lam : ℝ)
  have hμ_eq : μ = ((r : ℝ) + ((S.card : ℝ) - 1) * (lam : ℝ)) / (r : ℝ) := by
    dsimp only [μ]; field_simp [hr_pos.ne']
  have hμ_pos : 0 < μ := by rw [hμ_eq]; exact div_pos hden_pos hr_pos
  have hsum1 : ∑ l ∈ blocksIntersecting L S, (interCard S l : ℝ) = (r : ℝ) * (S.card : ℝ) := by
    exact_mod_cast sum_interCard_eq (P := P) (L := L) (r := r) S
  have hsum2 : ∑ l ∈ blocksIntersecting L S, (interCard S l : ℝ) ^ 2 =
      (S.card : ℝ) * ((r : ℝ) + ((S.card : ℝ) - 1) * (lam : ℝ)) := by
    have hcast : ((∑ l ∈ blocksIntersecting L S, interCard S l ^ 2 : ℕ) : ℝ) =
        ((S.card * r + S.card * (S.card - 1) * lam : ℕ) : ℝ) := by
      exact_mod_cast sum_interCard_sq_eq_of_pairwiseBalanced (P := P) (L := L) (r := r) (lam := lam)
        S
    push_cast [Nat.cast_sub hS1_nat] at hcast
    linarith
  have hsq_id : ∑ l ∈ blocksIntersecting L S, ((interCard S l : ℝ) - μ) ^ 2 =
      μ ^ 2 * ((blocksIntersecting L S).card : ℝ) -
        (S.card : ℝ) * ((r : ℝ) + ((S.card : ℝ) - 1) * (lam : ℝ)) := by
    calc ∑ l ∈ blocksIntersecting L S, ((interCard S l : ℝ) - μ) ^ 2
        = ∑ l ∈ blocksIntersecting L S,
            (((interCard S l : ℝ) ^ 2 - 2 * μ * (interCard S l : ℝ)) + μ ^ 2) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (∑ l ∈ blocksIntersecting L S, (interCard S l : ℝ) ^ 2) -
            2 * μ * (∑ l ∈ blocksIntersecting L S, (interCard S l : ℝ)) +
            ((blocksIntersecting L S).card : ℝ) * μ ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            Finset.sum_const, nsmul_eq_mul]
      _ = μ ^ 2 * ((blocksIntersecting L S).card : ℝ) -
            (S.card : ℝ) * ((r : ℝ) + ((S.card : ℝ) - 1) * (lam : ℝ)) := by
          rw [hsum1, hsum2, hμ_eq]; field_simp [hr_pos.ne']; ring
  constructor
  · intro heq
    have hzero : ∑ l ∈ blocksIntersecting L S, ((interCard S l : ℝ) - μ) ^ 2 = 0 := by
      rw [hsq_id, heq, hμ_eq]
      field_simp [hr_pos.ne', hden_pos.ne']
      ring
    have hall : ∀ l ∈ blocksIntersecting L S, (interCard S l : ℝ) = μ := by
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ ↦ sq_nonneg _)).mp hzero
      intro l hl
      linarith [sq_eq_zero_iff.mp (hterm l hl)]
    obtain ⟨p₀, hp₀⟩ := hSne
    have hl_ex : ∃ l : L, p₀ ∈ l := by
      have hpos : 0 < Nat.card {l : L // p₀ ∈ l} := by
        rw [← lineCount, hreg.lineCount_eq p₀]; exact hr_pos_nat
      obtain ⟨⟨l, hl⟩⟩ := (Nat.card_pos_iff.mp hpos).1
      exact ⟨l, hl⟩
    obtain ⟨l₀, hl₀⟩ := hl_ex
    have hl₀_mem : l₀ ∈ blocksIntersecting L S := mem_blocksIntersecting.mpr ⟨p₀, hp₀, hl₀⟩
    let n : ℕ := interCard S l₀
    have hn_eq : (n : ℝ) = μ := hall l₀ hl₀_mem
    refine ⟨n, hn_eq, Finset.coe_nonempty.mpr ⟨p₀, hp₀⟩, fun l ↦ ?_⟩
    rw [← interCard_eq_natCard]
    by_cases hl : l ∈ blocksIntersecting L S
    · right
      exact Nat.cast_injective (R := ℝ) ((hall l hl).trans hn_eq.symm)
    · left
      exact interCard_eq_zero_of_notMem hl
  · rintro ⟨n, hn_eq, hma⟩
    have hall : ∀ l ∈ blocksIntersecting L S, (interCard S l : ℝ) = μ := by
      intro l hl
      obtain ⟨p, hpS, hpl⟩ := mem_blocksIntersecting.mp hl
      have hnat : interCard S l = n :=
        (interCard_eq_natCard S l).trans (hma.card_inter_eq_of_mem (Finset.mem_coe.mpr hpS) hpl)
      rw [hnat, hn_eq]
    have hzero : ∑ l ∈ blocksIntersecting L S, ((interCard S l : ℝ) - μ) ^ 2 = 0 :=
      Finset.sum_eq_zero fun l hl ↦ by rw [hall l hl, sub_self, zero_pow (by decide)]
    rw [hsq_id] at hzero
    have hmul_eq : μ ^ 2 * ((blocksIntersecting L S).card : ℝ) =
        (S.card : ℝ) * ((r : ℝ) + ((S.card : ℝ) - 1) * (lam : ℝ)) := by linarith
    apply mul_left_cancel₀ (pow_ne_zero 2 hμ_pos.ne')
    rw [hmul_eq, hμ_eq]
    field_simp [hr_pos.ne', hden_pos.ne']

end BlocksThroughPoints

/-! ### Lemma 3.3: Linear Intersecting-Block Bound for Small Point Sets -/

section LinearBlockBound

variable {P L : Type*} [Membership P L]

/-- **Linear intersecting-block lower bound (`ℤ` form)**: in an incidence structure of type
`(v, b, k, r, lam)` with finite line set, every finite point set `S : Finset P` satisfies
`r * |S| - lam * C(|S|, 2) ≤ |blocksIntersecting L S|`. -/
theorem card_blocksIntersecting_ge_linear_of_isIncidenceType [Fintype L]
    {v b k r lam : ℕ} [IsIncidenceType P L v b k r lam] (S : Finset P) :
    (r : ℤ) * (S.card : ℤ) - (lam : ℤ) * (S.card.choose 2 : ℤ) ≤
      ((blocksIntersecting L S).card : ℤ) := by
  have ht : IsTactical P L r k := IsIncidenceType.isTactical (v := v) (b := b) (lam := lam)
  have hsum1 : ∑ l ∈ blocksIntersecting L S, (interCard S l : ℤ) = (r : ℤ) * (S.card : ℤ) := by
    exact_mod_cast sum_interCard_eq (P := P) (L := L) (r := r) S
  have hsum2 : ∑ l ∈ blocksIntersecting L S, (interCard S l : ℤ) ^ 2 ≤
      (S.card : ℤ) * (r : ℤ) + (S.card : ℤ) * ((S.card - 1 : ℕ) : ℤ) * (lam : ℤ) := by
    exact_mod_cast sum_interCard_sq_le (P := P) (L := L) (v := v) (b := b) (k := k) (r := r)
      (lam := lam) S
  have hnonneg : (0 : ℤ) ≤ ∑ l ∈ blocksIntersecting L S,
      ((interCard S l : ℤ) - 1) * ((interCard S l : ℤ) - 2) := by
    refine Finset.sum_nonneg fun l _ ↦ ?_
    rcases (show (interCard S l : ℤ) = 0 ∨ (interCard S l : ℤ) = 1 ∨
        2 ≤ (interCard S l : ℤ) by omega) with h | h | h
    · rw [h]; norm_num
    · rw [h]; norm_num
    · nlinarith
  have hexpand := linear_sum_expand_int (blocksIntersecting L S) (fun l ↦ (interCard S l : ℤ))
  have hchoose := two_mul_choose_two_int S.card
  rw [hexpand, hsum1] at hnonneg
  nlinarith

/-- **Linear intersecting-block lower bound (`ℝ` form)**: in an incidence structure of type
`(v, b, k, r, lam)` with finite line set, every finite point set `S : Finset P` satisfies
`r * |S| - lam * C(|S|, 2) ≤ |blocksIntersecting L S|`. -/
theorem card_blocksIntersecting_ge_linear_real_of_isIncidenceType [Fintype L]
    {v b k r lam : ℕ} [IsIncidenceType P L v b k r lam] (S : Finset P) :
    (r : ℝ) * (S.card : ℝ) - (lam : ℝ) * (S.card.choose 2 : ℝ) ≤
      ((blocksIntersecting L S).card : ℝ) := by
  exact_mod_cast card_blocksIntersecting_ge_linear_of_isIncidenceType (P := P) (L := L)
    (v := v) (b := b) (k := k) (r := r) (lam := lam) S

/-- **Equality characterization for the linear intersecting-block bound**: in a finite
`(k, lam)`-block design with `2 ≤ |P|` and `1 ≤ lam`, a point set `S : Finset P` satisfies
`|blocksIntersecting L S| = r * |S| - lam * C(|S|, 2)` if and only if no block contains three or
more points of `S`. -/
theorem card_blocksIntersecting_eq_linear_iff_no_three_collinear [Fintype P] [Fintype L]
    {k lam : ℕ} [IsBlockDesign P L k lam] (hP : 2 ≤ Fintype.card P) (hlam : 1 ≤ lam)
    (S : Finset P) :
    let r := replicationNumber P k lam
    ((blocksIntersecting L S).card : ℤ) =
        (r : ℤ) * (S.card : ℤ) - (lam : ℤ) * (S.card.choose 2 : ℤ) ↔
      ∀ l : L, Nat.card {p : P // p ∈ (S : Set P) ∧ p ∈ l} ≤ 2 := by
  have hk₂ : 2 ≤ k := IsBlockDesign.two_le_of_two_le_card (L := L)
    (by rwa [Nat.card_eq_fintype_card]) hlam
  have hreg : IsPointRegular P L (replicationNumber P k lam) := IsBlockDesign.isPointRegular hk₂
  set r := replicationNumber P k lam
  have hsum1 : ∑ l ∈ blocksIntersecting L S, (interCard S l : ℤ) = (r : ℤ) * (S.card : ℤ) := by
    exact_mod_cast sum_interCard_eq (P := P) (L := L) (r := r) S
  have hsum2 : ∑ l ∈ blocksIntersecting L S, (interCard S l : ℤ) ^ 2 =
      (S.card : ℤ) * (r : ℤ) + (S.card : ℤ) * ((S.card - 1 : ℕ) : ℤ) * (lam : ℤ) := by
    exact_mod_cast sum_interCard_sq_eq_of_pairwiseBalanced (P := P) (L := L) (r := r) (lam := lam) S
  have hchoose := two_mul_choose_two_int S.card
  have hterm_nonneg : ∀ l ∈ blocksIntersecting L S,
      (0 : ℤ) ≤ ((interCard S l : ℤ) - 1) * ((interCard S l : ℤ) - 2) := by
    intro l _
    rcases (show (interCard S l : ℤ) = 0 ∨ (interCard S l : ℤ) = 1 ∨
        2 ≤ (interCard S l : ℤ) by omega) with h | h | h
    · rw [h]; norm_num
    · rw [h]; norm_num
    · nlinarith
  have hid : ∑ l ∈ blocksIntersecting L S,
      ((interCard S l : ℤ) - 1) * ((interCard S l : ℤ) - 2) =
      2 * (((blocksIntersecting L S).card : ℤ) -
        ((r : ℤ) * (S.card : ℤ) - (lam : ℤ) * (S.card.choose 2 : ℤ))) := by
    rw [linear_sum_expand_int, hsum1, hsum2]
    nlinarith
  constructor
  · intro heq l
    rw [← interCard_eq_natCard]
    have hzero : ∑ l' ∈ blocksIntersecting L S,
        ((interCard S l' : ℤ) - 1) * ((interCard S l' : ℤ) - 2) = 0 := by
      rw [hid, heq, sub_self, mul_zero]
    by_cases hl : l ∈ blocksIntersecting L S
    · have hterm := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hzero l hl
      rcases mul_eq_zero.mp hterm with h1 | h2 <;> omega
    · rw [interCard_eq_zero_of_notMem hl]; omega
  · intro hle2
    have hzero : ∑ l ∈ blocksIntersecting L S,
        ((interCard S l : ℤ) - 1) * ((interCard S l : ℤ) - 2) = 0 := by
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      obtain ⟨p, hp, hpl⟩ := mem_blocksIntersecting.mp hl
      have hpos : 1 ≤ interCard S l := by
        rw [interCard_eq_natCard]
        exact @Nat.card_pos _ ⟨⟨p, Finset.mem_coe.mpr hp, hpl⟩⟩ inferInstance
      have hle : interCard S l ≤ 2 := (interCard_eq_natCard S l).symm ▸ hle2 l
      rcases (show interCard S l = 1 ∨ interCard S l = 2 by omega) with h | h <;> simp [h]
    rw [hid] at hzero
    linarith

end LinearBlockBound

end Papers.arxiv_2211_14339

end
