module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xianzhang Wu, Minquan Cheng, Li Chen,
   Congduan Li, Zifan Shi, "Design of Coded Caching Schemes with Linear Subpacketizations Based
   on Injective Arc Coloring of Regular Digraphs", arXiv:2207.09690 (v1),
   https://arxiv.org/abs/2207.09690. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.ExpanderMixing
public import PaperLib.Combinatorics.EdgeColoring.Criticality
public import PaperLib.Combinatorics.EdgeColoring.Vizing
public import PaperLib.Combinatorics.SimpleGraph.Degeneracy
public import PaperLib.Combinatorics.SimpleGraph.InducedMatching
public import PaperLib.Combinatorics.SimpleGraph.StrongClique
public import Mathlib.Data.ZMod.Basic
public import Mathlib.InformationTheory.Hamming

import PaperLib.Combinatorics.SimpleGraph.StrongMatching.Defs
import Mathlib.Tactic

/-!
# Injective Arc Colorings of Regular Digraphs and Mixed-Radix Hamming Digraphs

This module formalizes the graph- and digraph-coloring theory and the mixed-radix and uniform
Hamming digraph constructions from Sections III, IV, and V-A of Wu, Cheng, Chen, Li, and Shi,
*Design of Coded Caching Schemes with Linear Subpacketizations Based on Injective Arc Coloring of
Regular Digraphs* (`arXiv:2207.09690v1`), under standard Lean axioms.

## Main declarations

- **Section III & Section V-A**: `isRegularOfDegree_toDigraph_iff`, `chromaticIndex`,
  `chromaticIndex_eq_toNat_chromaticNumber_lineGraph`, `IsStrongEdgeColoring`,
  `isStrongEdgeColoring_iff_forall_isInducedMatching`,
  `isStrongEdgeColoring_iff_no_length_three_walk`, `strongChromaticIndex`,
  `IsInjectiveEdgeColoring`, `injectiveChromaticIndex`,
  `IsStrongEdgeColoring.isInjectiveEdgeColoring`,
  `exists_isInjectiveEdgeColoring_not_isStrongEdgeColoring`, `IsInjectiveArcColoring`,
  `IsInjectiveArcColoring.ne_fst_of_eq`, `IsInjectiveArcColoring.ne_snd_of_eq`,
  `IsInjectiveArcColoring.not_adj_cross`, `isInjectiveArcColoring_of_not_adj_cross`,
  `digraphInjectiveChromaticIndex`, `arcColoringOfEdgeLabeling`,
  `isInjectiveArcColoring_of_isStrongEdgeColoring`,
  `digraphInjectiveChromaticIndex_toDigraph_le_strongChromaticIndex`.
- **Section IV**: `BlockCoord`, `MixedVertex`, `card_mixedVertex`, `mixedHammingDigraph`,
  `mixedSphereCard`, `isRegularOfDegree_mixedHammingDigraph`, `diffCoords`, `MixedArcColor`,
  `mixedArcColoring`, `surjective_mixedArcColoring`, `prop1_hammingDist_gt_w_of_same_color`,
  `prop1_isInjectiveArcColoring_mixedArcColoring`, `example4_card_mixedVertex`,
  `example4_mixedSphereCard`, `example4_isRegularOfDegree`, `example4_card_mixedArcColor`,
  `card_mixedArcColor`, `card_mixedArcColor_eq_sum_powersetCard`,
  `theorem2_injectiveChromaticIndex_mixedHammingDigraph_le`, `uniformHammingDigraph`,
  `uniformHammingDigraphIso`, `isRegularOfDegree_uniformHammingDigraph`,
  `corollary1_injectiveChromaticIndex_uniformHammingDigraph_le`,
  `lemma2_hammingDist_lt_w_of_merged`, `binaryMergedArcColoring`,
  `isInjectiveArcColoring_binaryMergedArcColoring`, `surjective_binaryMergedArcColoring`,
  `lemma2_isInjectiveArcColoring_of_code_partition`,
  `lemma2_isInjectiveArcColoring_of_uniform_code_partition`,
  `theorem3_injectiveChromaticIndex_binary_eq`, `theorem3_injectiveChromaticIndex_binary_lt`,
  `theorem3_injectiveChromaticIndex_binary_le`.

## Source correspondence

- `PDA_1_.tex`: Sections III, IV, and V-A (lines 387–728, 817–825).

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function

namespace Papers.arxiv_2207_09690

open scoped Papers.arxiv_2207_09690

/-! ### Combinatorial Helper: Surjective Refinement of Colorings -/

private theorem exists_surjective_refinement_aux {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq Y] : ∀ (k : ℕ) (c : X → Y), #(Finset.univ \ Finset.univ.image c) = k →
      Fintype.card Y ≤ Fintype.card X →
      ∃ c' : X → Y, Function.Surjective c' ∧ ∀ x₁ x₂ : X, c' x₁ = c' x₂ → c x₁ = c x₂
  | 0, c, hk, _ => by
    refine ⟨c, fun y ↦ ?_, fun _ _ h ↦ h⟩
    have hempty : Finset.univ \ Finset.univ.image c = ∅ := Finset.card_eq_zero.mp hk
    have hmem : y ∈ Finset.univ.image c := by
      by_contra hy
      exact Finset.notMem_empty y (hempty ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩)
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hmem; exact ⟨x, rfl⟩
  | k + 1, c, hk, hcard => by
    classical
    obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp (by omega : 0 < #(Finset.univ \ Finset.univ.image c))
    have hy₀_not : y₀ ∉ Finset.univ.image c := (Finset.mem_sdiff.mp hy₀).2
    have hnot_inj : ¬ Function.Injective c := by
      intro hinj
      have hle : Fintype.card X ≤ #(Finset.univ.image c) := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
      have hlt : #(Finset.univ.image c) < Fintype.card Y := by
        rw [← Finset.card_univ]
        exact Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun h ↦
          hy₀_not (h ▸ Finset.mem_univ y₀))
      omega
    simp only [Function.Injective, not_forall, exists_prop] at hnot_inj
    obtain ⟨x₀, x₁, hcx, hne⟩ := hnot_inj; have hne' : x₁ ≠ x₀ := Ne.symm hne
    let c₁ : X → Y := Function.update c x₀ y₀
    have hc₁_not_y₀ : ∀ x : X, c x ≠ y₀ := fun x hx ↦
      hy₀_not (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, hx⟩)
    have hc₁_imp : ∀ a b : X, c₁ a = c₁ b → c a = c b := by
      intro a b hab; by_cases ha : a = x₀ <;> by_cases hb : b = x₀
      · rw [ha, hb]
      · have h1 : c₁ a = y₀ := by simp [c₁, ha]
        have h2 : c₁ b = c b := by simp [c₁, hb]
        exact (hc₁_not_y₀ b (h2.symm.trans (hab.symm.trans h1))).elim
      · have h1 : c₁ a = c a := by simp [c₁, ha]
        have h2 : c₁ b = y₀ := by simp [c₁, hb]
        exact (hc₁_not_y₀ a (h1.symm.trans (hab.trans h2))).elim
      · simpa [c₁, ha, hb] using hab
    have himg : Finset.univ.image c₁ = insert y₀ (Finset.univ.image c) := by
      ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨x, rfl⟩; by_cases hx : x = x₀
        · left; simp [c₁, hx]
        · right; exact ⟨x, by simp [c₁, hx]⟩
      · rintro (rfl | ⟨x, rfl⟩)
        · exact ⟨x₀, by simp [c₁]⟩
        · by_cases hx : x = x₀
          · refine ⟨x₁, ?_⟩; rw [hx, hcx]; exact Function.update_of_ne hne' y₀ c
          · exact ⟨x, by simp [c₁, hx]⟩
    have hsdiff : Finset.univ \ Finset.univ.image c₁ =
        (Finset.univ \ Finset.univ.image c).erase y₀ := by
      ext y; simp only [himg, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, not_or,
        Finset.mem_erase, true_and]
    have hk₁ : #(Finset.univ \ Finset.univ.image c₁) = k := by
      rw [hsdiff, Finset.card_erase_of_mem hy₀, hk, Nat.add_sub_cancel]
    obtain ⟨c', hsurj, href⟩ := exists_surjective_refinement_aux k c₁ hk₁ hcard
    exact ⟨c', hsurj, fun a b hab ↦ hc₁_imp a b (href a b hab)⟩

private theorem exists_surjective_refinement {X Y : Type*} [Fintype X] [Fintype Y]
    (c : X → Y) (hcard : Fintype.card Y ≤ Fintype.card X) :
    ∃ c' : X → Y, Function.Surjective c' ∧ ∀ x₁ x₂ : X, c' x₁ = c' x₂ → c x₁ = c x₂ := by
  classical exact exists_surjective_refinement_aux #(Finset.univ \ Finset.univ.image c) c rfl hcard

/-! ### Section III: Digraph Regularity and Graph/Digraph Colorings -/

section RegularityAndColorings

variable {V : Type*}

/-- For a simple graph `G`, its bidirected digraph `G.toDigraph` is regular of degree `r`
(`Digraph.IsRegularOfDegree`) if and only if `G` is regular of degree `r`. -/
theorem isRegularOfDegree_toDigraph_iff [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℕ) : G.toDigraph.IsRegularOfDegree r ↔ G.IsRegularOfDegree r := by
  classical
  have hin : ∀ v : V, G.toDigraph.inDegree v = G.degree v := fun v ↦ by
    rw [G.toDigraph.inDegree_eq_card_filter, ← G.card_neighborFinset_eq_degree]
    congr 1; ext u; simp [SimpleGraph.adj_comm]
  have hout : ∀ v : V, G.toDigraph.outDegree v = G.degree v := fun v ↦ by
    rw [G.toDigraph.outDegree_eq_card_filter, ← G.card_neighborFinset_eq_degree]
    congr 1; ext u; simp
  simp [Digraph.isRegularOfDegree_iff, SimpleGraph.IsRegularOfDegree, hin, hout]

/-- The chromatic index of a simple graph `G`. -/
noncomputable def chromaticIndex (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ c : G.EdgeLabeling (Fin k), G.IsProperEdgeColoring c}

/-- Definitional expansion of `chromaticIndex`. -/
lemma chromaticIndex_def (G : SimpleGraph V) :
    chromaticIndex G = sInf {k : ℕ | ∃ c : G.EdgeLabeling (Fin k), G.IsProperEdgeColoring c} := rfl

/-- If `G` admits a proper edge coloring with `k` colors, then `chromaticIndex G ≤ k`. -/
theorem chromaticIndex_le_of_exists {G : SimpleGraph V} {k : ℕ}
    (c : G.EdgeLabeling (Fin k)) (hc : G.IsProperEdgeColoring c) :
    chromaticIndex G ≤ k := Nat.sInf_le ⟨c, hc⟩

/-- Lower-bound criterion for `chromaticIndex G`. -/
theorem le_chromaticIndex_of_forall {G : SimpleGraph V} {m : ℕ}
    (hex : ∃ k : ℕ, ∃ c : G.EdgeLabeling (Fin k), G.IsProperEdgeColoring c)
    (h : ∀ k : ℕ, (∃ c : G.EdgeLabeling (Fin k), G.IsProperEdgeColoring c) → m ≤ k) :
    m ≤ chromaticIndex G := le_csInf hex fun k hk ↦ h k hk

/-- The chromatic index of `G` agrees with `(G.lineGraph.chromaticNumber).toNat`. -/
theorem chromaticIndex_eq_toNat_chromaticNumber_lineGraph (G : SimpleGraph V) :
    chromaticIndex G = G.lineGraph.chromaticNumber.toNat := by
  simp_rw [chromaticIndex, ← G.colorable_lineGraph_iff_exists_isProperEdgeColoring]
  by_cases h : ∃ k : ℕ, G.lineGraph.Colorable k
  · obtain ⟨k₀, hk₀⟩ := h
    have hle : G.lineGraph.chromaticNumber ≤ (sInf {k : ℕ | G.lineGraph.Colorable k} : ℕ) :=
      (Nat.sInf_mem (s := {k : ℕ | G.lineGraph.Colorable k}) ⟨k₀, hk₀⟩).chromaticNumber_le
    have hne : G.lineGraph.chromaticNumber ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt hle (ENat.natCast_lt_top _))
    exact le_antisymm
      (Nat.sInf_le (SimpleGraph.chromaticNumber_le_iff_colorable.mp
        (ENat.natCast_toNat hne).symm.le)) (ENat.toNat_le_of_le_natCast hle)
  · push Not at h
    have hempty : {k : ℕ | G.lineGraph.Colorable k} = ∅ := Set.eq_empty_iff_forall_notMem.mpr h
    have htop : G.lineGraph.chromaticNumber = ⊤ := by
      by_contra hne
      exact h _ (SimpleGraph.chromaticNumber_le_iff_colorable.mp (ENat.natCast_toNat hne).symm.le)
    simp [hempty, htop]

/-- The chromatic index of `G` agrees with `G.chromaticIndex.toNat`
(`PaperLib.Combinatorics.EdgeColoring.Criticality`). -/
theorem chromaticIndex_eq_toNat_simpleGraph_chromaticIndex (G : SimpleGraph V) :
    chromaticIndex G = G.chromaticIndex.toNat := by
  rw [SimpleGraph.chromaticIndex_def, chromaticIndex_eq_toNat_chromaticNumber_lineGraph]

/-- An edge labeling `c : G.EdgeLabeling α` is a *strong edge coloring* if it is a proper edge
coloring and no two distinct edges with the same color are joined by an edge of `G`. -/
def IsStrongEdgeColoring {α : Type*} (G : SimpleGraph V) (c : G.EdgeLabeling α) : Prop :=
  G.IsProperEdgeColoring c ∧ ∀ ⦃e₁ e₂ : G.edgeSet⦄, e₁ ≠ e₂ → c e₁ = c e₂ →
    ∀ ⦃u : V⦄, u ∈ e₁.1 → ∀ ⦃v : V⦄, v ∈ e₂.1 → ¬ G.Adj u v

/-- Definitional expansion of `IsStrongEdgeColoring`. -/
lemma isStrongEdgeColoring_def {α : Type*} (G : SimpleGraph V) (c : G.EdgeLabeling α) :
    IsStrongEdgeColoring G c = (G.IsProperEdgeColoring c ∧
      ∀ ⦃e₁ e₂ : G.edgeSet⦄, e₁ ≠ e₂ → c e₁ = c e₂ →
        ∀ ⦃u : V⦄, u ∈ e₁.1 → ∀ ⦃v : V⦄, v ∈ e₂.1 → ¬ G.Adj u v) := rfl

/-- Characterization of `IsStrongEdgeColoring`. -/
@[simp, grind =] theorem isStrongEdgeColoring_iff {α : Type*} {G : SimpleGraph V}
    {c : G.EdgeLabeling α} :
    IsStrongEdgeColoring G c ↔ G.IsProperEdgeColoring c ∧
      ∀ ⦃e₁ e₂ : G.edgeSet⦄, e₁ ≠ e₂ → c e₁ = c e₂ →
        ∀ ⦃u : V⦄, u ∈ e₁.1 → ∀ ⦃v : V⦄, v ∈ e₂.1 → ¬ G.Adj u v := Iff.rfl

/-- Every strong edge coloring is a proper edge coloring. -/
theorem IsStrongEdgeColoring.isProperEdgeColoring {α : Type*} {G : SimpleGraph V}
    {c : G.EdgeLabeling α} (hc : IsStrongEdgeColoring G c) : G.IsProperEdgeColoring c := hc.1

/-- Distinct edges with the same color in a strong edge coloring share no endpoints. -/
theorem IsStrongEdgeColoring.ne_of_same_color {α : Type*} {G : SimpleGraph V}
    {c : G.EdgeLabeling α} (hc : IsStrongEdgeColoring G c) {e₁ e₂ : G.edgeSet}
    (hne : e₁ ≠ e₂) (hcol : c e₁ = c e₂) {u v : V} (hu : u ∈ e₁.1) (hv : v ∈ e₂.1) : u ≠ v := by
  rintro rfl; exact hc.1 (SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨hne, u, hu, hv⟩) hcol

/-- Distinct edges with the same color in a strong edge coloring have no edge of `G` between their
endpoints. -/
theorem IsStrongEdgeColoring.not_adj_of_same_color {α : Type*} {G : SimpleGraph V}
    {c : G.EdgeLabeling α} (hc : IsStrongEdgeColoring G c) {e₁ e₂ : G.edgeSet}
    (hne : e₁ ≠ e₂) (hcol : c e₁ = c e₂) {u v : V} (hu : u ∈ e₁.1) (hv : v ∈ e₂.1) :
    ¬ G.Adj u v := hc.2 hne hcol hu hv

/-- An edge labeling `c` is a strong edge coloring of `G` if and only if every color class is an
induced matching of `G`. -/
theorem isStrongEdgeColoring_iff_forall_isInducedMatching {α : Type*} {G : SimpleGraph V}
    {c : G.EdgeLabeling α} :
    IsStrongEdgeColoring G c ↔
      ∀ a : α, G.IsInducedMatching {e : Sym2 V | ∃ h : e ∈ G.edgeSet, c ⟨e, h⟩ = a} := by
  constructor
  · intro hc a
    refine ⟨fun _ ⟨h, _⟩ ↦ h, fun e₁ ⟨h₁, hc₁⟩ e₂ ⟨h₂, hc₂⟩ hne u hu v hv ↦ ?_⟩
    have hne' : (⟨e₁, h₁⟩ : G.edgeSet) ≠ ⟨e₂, h₂⟩ := fun h ↦ hne (congrArg Subtype.val h)
    have hcol : c ⟨e₁, h₁⟩ = c ⟨e₂, h₂⟩ := hc₁.trans hc₂.symm
    exact ⟨hc.ne_of_same_color hne' hcol hu hv, hc.not_adj_of_same_color hne' hcol hu hv⟩
  · intro h
    refine ⟨fun e₁ e₂ hadj hcol ↦ ?_, fun e₁ e₂ hne hcol u hu v hv ↦ ?_⟩
    · obtain ⟨hne, v, hv₁, hv₂⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp hadj
      exact ((h (c e₁)).2 ⟨e₁.2, rfl⟩ ⟨e₂.2, hcol.symm⟩
        (fun h' ↦ hne (Subtype.ext h')) hv₁ hv₂).1 rfl
    · exact ((h (c e₁)).2 ⟨e₁.2, rfl⟩ ⟨e₂.2, hcol.symm⟩
        (fun h' ↦ hne (Subtype.ext h')) hu hv).2

/-- An edge labeling `c` is a strong edge coloring of `G` if and only if it is a proper edge
coloring and no two distinct edges with the same color are the first and third edges of a length-3
walk in `G`. -/
theorem isStrongEdgeColoring_iff_no_length_three_walk {α : Type*} {G : SimpleGraph V}
    {c : G.EdgeLabeling α} :
    IsStrongEdgeColoring G c ↔ G.IsProperEdgeColoring c ∧
      ∀ u₁ v₁ v₂ u₂ : V, (h₁ : G.Adj u₁ v₁) → G.Adj v₁ v₂ → (h₃ : G.Adj v₂ u₂) →
        s(u₁, v₁) ≠ s(v₂, u₂) → c ⟨s(u₁, v₁), h₁⟩ ≠ c ⟨s(v₂, u₂), h₃⟩ := by
  refine and_congr_right fun _ ↦
    ⟨fun h u₁ v₁ v₂ u₂ h₁ h₂ h₃ hne hcol ↦ ?_, fun h e₁ e₂ hne hcol u hu v hv hadj ↦ ?_⟩
  · exact h (fun heq ↦ hne (congrArg Subtype.val heq)) hcol
      (Sym2.mem_mk_right u₁ v₁) (Sym2.mem_mk_left v₂ u₂) h₂
  · rcases e₁ with ⟨e₁, he₁⟩; rcases e₂ with ⟨e₂, he₂⟩
    obtain ⟨u', rfl⟩ := Sym2.mem_iff_exists.mp hu; obtain ⟨v', rfl⟩ := Sym2.mem_iff_exists.mp hv
    have h₁ : G.Adj u' u := (G.mem_edgeSet.mp he₁).symm
    have h₃ : G.Adj v v' := G.mem_edgeSet.mp he₂
    have heq₁ : (⟨s(u', u), h₁⟩ : G.edgeSet) = ⟨s(u, u'), he₁⟩ := Subtype.ext Sym2.eq_swap
    have hne' : s(u', u) ≠ s(v, v') := by rw [Sym2.eq_swap]; exact fun h ↦ hne (Subtype.ext h)
    exact h u' u v v' h₁ hadj h₃ hne' (by rwa [heq₁])

/-- Existence of a `k`-color strong edge coloring of `G` is equivalent to `k`-colorability of the
square `(G.lineGraph.graphPower 2)` of the line graph of `G`. -/
theorem colorable_lineGraph_square_iff_exists_isStrongEdgeColoring (G : SimpleGraph V) (k : ℕ) :
    (G.lineGraph.graphPower 2).Colorable k ↔
      ∃ c : G.EdgeLabeling (Fin k), IsStrongEdgeColoring G c := by
  constructor
  · rintro ⟨C⟩
    refine ⟨fun e ↦ C e, fun e₁ e₂ hadj hcol ↦ ?_, fun e₁ e₂ hne hcol u hu v hv hadj ↦ ?_⟩
    · obtain ⟨hne, u, hu₁, hu₂⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp hadj
      exact C.valid (SimpleGraph.lineGraph_graphPower_adj_iff.mpr
        ⟨hne, u, hu₁, u, hu₂, by simp⟩) hcol
    · have hed : G.edist u v ≤ 1 := by
        simpa using G.edist_le (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)
      exact C.valid (SimpleGraph.lineGraph_graphPower_adj_iff.mpr ⟨hne, u, hu, v, hv, hed⟩) hcol
  · rintro ⟨c, hc⟩
    refine ⟨SimpleGraph.Coloring.mk c fun {e₁ e₂} hadj hcol ↦ ?_⟩
    obtain ⟨hne, u, hu, v, hv, hdist⟩ := SimpleGraph.lineGraph_graphPower_adj_iff.mp hadj
    have hne_top : G.edist u v ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hdist (by decide))
    obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne_top
    have hlen : p.length ≤ 1 := by
      have : (p.length : ℕ∞) ≤ 1 := by simpa [hp] using hdist
      exact_mod_cast this
    cases p with
    | nil => exact hc.ne_of_same_color hne hcol hu hv rfl
    | @cons _ w _ hadj' q =>
      cases q with
      | nil => exact hc.not_adj_of_same_color hne hcol hu hv hadj'
      | cons _ _ => simp at hlen

/-- The strong chromatic index $\chi_s(G)$ of a simple graph `G`. -/
noncomputable def strongChromaticIndex (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ c : G.EdgeLabeling (Fin k), IsStrongEdgeColoring G c}

/-- Definitional expansion of `strongChromaticIndex`. -/
lemma strongChromaticIndex_def (G : SimpleGraph V) :
    strongChromaticIndex G =
      sInf {k : ℕ | ∃ c : G.EdgeLabeling (Fin k), IsStrongEdgeColoring G c} := rfl

/-- If `G` admits a strong edge coloring with `k` colors, then `strongChromaticIndex G ≤ k`. -/
theorem strongChromaticIndex_le_of_exists {G : SimpleGraph V} {k : ℕ}
    (c : G.EdgeLabeling (Fin k)) (hc : IsStrongEdgeColoring G c) :
    strongChromaticIndex G ≤ k := Nat.sInf_le ⟨c, hc⟩

/-- Lower-bound criterion for `strongChromaticIndex G`. -/
theorem le_strongChromaticIndex_of_forall {G : SimpleGraph V} {m : ℕ}
    (hex : ∃ k : ℕ, ∃ c : G.EdgeLabeling (Fin k), IsStrongEdgeColoring G c)
    (h : ∀ k : ℕ, (∃ c : G.EdgeLabeling (Fin k), IsStrongEdgeColoring G c) → m ≤ k) :
    m ≤ strongChromaticIndex G := le_csInf hex fun k hk ↦ h k hk

/-- Every finite simple graph admits a strong edge coloring (by coloring each edge distinctly). -/
theorem exists_isStrongEdgeColoring_of_finite [Finite V] (G : SimpleGraph V) :
    ∃ k : ℕ, ∃ c : G.EdgeLabeling (Fin k), IsStrongEdgeColoring G c := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let eFin : G.edgeSet ≃ Fin (Fintype.card G.edgeSet) := Fintype.equivFin G.edgeSet
  exact ⟨Fintype.card G.edgeSet, fun e ↦ eFin e,
    fun _ _ hadj hcol ↦ hadj.ne (eFin.injective hcol),
    fun _ _ hne hcol ↦ (hne (eFin.injective hcol)).elim⟩

/-- The strong chromatic index agrees with `G.strongChromaticIndex.toNat`
(`PaperLib.Combinatorics.SimpleGraph.StrongClique`). -/
theorem strongChromaticIndex_eq_toNat_simpleGraph_strongChromaticIndex (G : SimpleGraph V) :
    strongChromaticIndex G = G.strongChromaticIndex.toNat := by
  rw [SimpleGraph.strongChromaticIndex_def]
  simp_rw [strongChromaticIndex, ← colorable_lineGraph_square_iff_exists_isStrongEdgeColoring]
  by_cases h : ∃ k : ℕ, (G.lineGraph.graphPower 2).Colorable k
  · obtain ⟨k₀, hk₀⟩ := h
    have hle : (G.lineGraph.graphPower 2).chromaticNumber ≤
        (sInf {k : ℕ | (G.lineGraph.graphPower 2).Colorable k} : ℕ) :=
      (Nat.sInf_mem (s := {k : ℕ | (G.lineGraph.graphPower 2).Colorable k})
        ⟨k₀, hk₀⟩).chromaticNumber_le
    have hne : (G.lineGraph.graphPower 2).chromaticNumber ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt hle (ENat.natCast_lt_top _))
    exact le_antisymm
      (Nat.sInf_le (SimpleGraph.chromaticNumber_le_iff_colorable.mp
        (ENat.natCast_toNat hne).symm.le)) (ENat.toNat_le_of_le_natCast hle)
  · push Not at h
    have hempty : {k : ℕ | (G.lineGraph.graphPower 2).Colorable k} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr h
    have htop : (G.lineGraph.graphPower 2).chromaticNumber = ⊤ := by
      by_contra hne
      exact h _ (SimpleGraph.chromaticNumber_le_iff_colorable.mp (ENat.natCast_toNat hne).symm.le)
    simp [hempty, htop]

/-- On a finite simple graph, `(strongChromaticIndex G : ℕ∞) = G.strongChromaticIndex`. -/
theorem natCast_strongChromaticIndex_eq_simpleGraph_strongChromaticIndex [Finite V]
    (G : SimpleGraph V) : (strongChromaticIndex G : ℕ∞) = G.strongChromaticIndex := by
  rw [strongChromaticIndex_eq_toNat_simpleGraph_strongChromaticIndex,
    ENat.natCast_toNat G.strongChromaticIndex_ne_top]

/-- On a finite simple graph, `chromaticIndex G ≤ strongChromaticIndex G`. -/
theorem chromaticIndex_le_strongChromaticIndex [Finite V] (G : SimpleGraph V) :
    chromaticIndex G ≤ strongChromaticIndex G := by
  obtain ⟨c, hc⟩ := Nat.sInf_mem (s := {k : ℕ | ∃ c : G.EdgeLabeling (Fin k),
    IsStrongEdgeColoring G c}) (exists_isStrongEdgeColoring_of_finite G)
  exact chromaticIndex_le_of_exists c hc.isProperEdgeColoring

/-- An edge labeling `c : G.EdgeLabeling α` is an *injective edge coloring* if any two distinct
edges `e₁ ≠ e₂` of `G` that are at distance one or lie in a common triangle receive distinct
colors. -/
def IsInjectiveEdgeColoring {α : Type*} (G : SimpleGraph V) (c : G.EdgeLabeling α) : Prop :=
  ∀ ⦃e₁ e₂ : G.edgeSet⦄, e₁ ≠ e₂ →
    (((∀ x : V, ¬ (x ∈ e₁.1 ∧ x ∈ e₂.1)) ∧ ∃ u ∈ e₁.1, ∃ v ∈ e₂.1, G.Adj u v) ∨
      ∃ u v w : V, G.Adj u v ∧ G.Adj v w ∧ G.Adj u w ∧ e₁.1 = s(u, v) ∧ e₂.1 = s(v, w)) →
    c e₁ ≠ c e₂

/-- Definitional expansion of `IsInjectiveEdgeColoring`. -/
lemma isInjectiveEdgeColoring_def {α : Type*} (G : SimpleGraph V) (c : G.EdgeLabeling α) :
    IsInjectiveEdgeColoring G c = (∀ ⦃e₁ e₂ : G.edgeSet⦄, e₁ ≠ e₂ →
      (((∀ x : V, ¬ (x ∈ e₁.1 ∧ x ∈ e₂.1)) ∧ ∃ u ∈ e₁.1, ∃ v ∈ e₂.1, G.Adj u v) ∨
        ∃ u v w : V, G.Adj u v ∧ G.Adj v w ∧ G.Adj u w ∧ e₁.1 = s(u, v) ∧ e₂.1 = s(v, w)) →
      c e₁ ≠ c e₂) := rfl

/-- Characterization of `IsInjectiveEdgeColoring`. -/
@[simp, grind =] theorem isInjectiveEdgeColoring_iff {α : Type*} {G : SimpleGraph V}
    {c : G.EdgeLabeling α} :
    IsInjectiveEdgeColoring G c ↔ ∀ ⦃e₁ e₂ : G.edgeSet⦄, e₁ ≠ e₂ →
      (((∀ x : V, ¬ (x ∈ e₁.1 ∧ x ∈ e₂.1)) ∧ ∃ u ∈ e₁.1, ∃ v ∈ e₂.1, G.Adj u v) ∨
        ∃ u v w : V, G.Adj u v ∧ G.Adj v w ∧ G.Adj u w ∧ e₁.1 = s(u, v) ∧ e₂.1 = s(v, w)) →
      c e₁ ≠ c e₂ := Iff.rfl

/-- Every strong edge coloring of a simple graph `G` is an injective edge coloring. -/
theorem IsStrongEdgeColoring.isInjectiveEdgeColoring {α : Type*} {G : SimpleGraph V}
    {c : G.EdgeLabeling α} (hc : IsStrongEdgeColoring G c) : IsInjectiveEdgeColoring G c := by
  intro e₁ e₂ hne hcond hcol
  rcases hcond with ⟨_, u, hu, v, hv, hadj⟩ | ⟨u, v, w, _, _, huw, he₁, he₂⟩
  · exact hc.not_adj_of_same_color hne hcol hu hv hadj
  · exact hc.not_adj_of_same_color hne hcol
      (he₁ ▸ Sym2.mem_mk_left u v) (he₂ ▸ Sym2.mem_mk_right v w) huw

/-- The injective chromatic index $\chi_i(G)$ of a simple graph `G`. -/
noncomputable def injectiveChromaticIndex (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ c : G.EdgeLabeling (Fin k), IsInjectiveEdgeColoring G c}

/-- Definitional expansion of `injectiveChromaticIndex`. -/
lemma injectiveChromaticIndex_def (G : SimpleGraph V) :
    injectiveChromaticIndex G =
      sInf {k : ℕ | ∃ c : G.EdgeLabeling (Fin k), IsInjectiveEdgeColoring G c} := rfl

/-- If `G` admits an injective edge coloring with `k` colors, then `injectiveChromaticIndex G ≤ k`.
-/
theorem injectiveChromaticIndex_le_of_exists {G : SimpleGraph V} {k : ℕ}
    (c : G.EdgeLabeling (Fin k)) (hc : IsInjectiveEdgeColoring G c) :
    injectiveChromaticIndex G ≤ k := Nat.sInf_le ⟨c, hc⟩

/-- On a finite simple graph, `injectiveChromaticIndex G ≤ strongChromaticIndex G`. -/
theorem injectiveChromaticIndex_le_strongChromaticIndex [Finite V] (G : SimpleGraph V) :
    injectiveChromaticIndex G ≤ strongChromaticIndex G := by
  obtain ⟨c, hc⟩ := Nat.sInf_mem (s := {k : ℕ | ∃ c : G.EdgeLabeling (Fin k),
    IsStrongEdgeColoring G c}) (exists_isStrongEdgeColoring_of_finite G)
  exact injectiveChromaticIndex_le_of_exists c hc.isInjectiveEdgeColoring

/-- Concrete witness on the 3-vertex path graph `pathGraph 3` showing that an injective edge
coloring need not be a strong edge coloring (nor even a proper edge coloring). -/
theorem exists_isInjectiveEdgeColoring_not_isStrongEdgeColoring :
    ∃ (G : SimpleGraph (Fin 3)) (c : G.EdgeLabeling (Fin 1)),
      IsInjectiveEdgeColoring G c ∧ ¬ IsStrongEdgeColoring G c := by
  let G : SimpleGraph (Fin 3) := SimpleGraph.pathGraph 3
  let c : G.EdgeLabeling (Fin 1) := fun _ ↦ 0
  refine ⟨G, c, ?_, ?_⟩
  · intro e₁ e₂ _ hcond; exfalso
    have hmid : ∀ e : Sym2 (Fin 3), e ∈ G.edgeSet → (1 : Fin 3) ∈ e := by
      intro e he; induction e using Sym2.ind with | _ a b =>
        rw [SimpleGraph.mem_edgeSet] at he; revert he
        fin_cases a <;> fin_cases b <;> decide
    rcases hcond with ⟨hdisj, _⟩ | ⟨u, v, w, huv, hvw, huw, _, _⟩
    · exact hdisj 1 ⟨hmid e₁.1 e₁.2, hmid e₂.1 e₂.2⟩
    · revert huv hvw huw; fin_cases u <;> fin_cases v <;> fin_cases w <;> decide
  · intro hstrong
    have h01 : G.Adj 0 1 := by decide
    have h12 : G.Adj 1 2 := by decide
    have hne : (⟨s(0, 1), h01⟩ : G.edgeSet) ≠ ⟨s(1, 2), h12⟩ := fun h ↦
      (by decide : (s(0, 1) : Sym2 (Fin 3)) ≠ s(1, 2)) (congrArg Subtype.val h)
    exact hstrong.ne_of_same_color hne rfl (Sym2.mem_mk_right 0 1) (Sym2.mem_mk_left 1 2) rfl

/-- An arc coloring `c : D.arcSet → α` of a digraph `D` is an *injective arc coloring* if any two
distinct arcs `e₁ ≠ e₂` at distance one in a directed walk or in a common directed triangle receive
distinct colors. -/
def IsInjectiveArcColoring {α : Type*} (D : Digraph V) (c : D.arcSet → α) : Prop :=
  ∀ ⦃e₁ e₂ : D.arcSet⦄, e₁ ≠ e₂ → (D.Adj e₁.1.2 e₂.1.1 ∨ D.Adj e₂.1.2 e₁.1.1) → c e₁ ≠ c e₂

/-- Definitional expansion of `IsInjectiveArcColoring`. -/
lemma isInjectiveArcColoring_def {α : Type*} (D : Digraph V) (c : D.arcSet → α) :
    IsInjectiveArcColoring D c = (∀ ⦃e₁ e₂ : D.arcSet⦄, e₁ ≠ e₂ →
      (D.Adj e₁.1.2 e₂.1.1 ∨ D.Adj e₂.1.2 e₁.1.1) → c e₁ ≠ c e₂) := rfl

/-- Characterization of `IsInjectiveArcColoring`. -/
@[simp, grind =] theorem isInjectiveArcColoring_iff {α : Type*} {D : Digraph V}
    {c : D.arcSet → α} :
    IsInjectiveArcColoring D c ↔ ∀ ⦃e₁ e₂ : D.arcSet⦄, e₁ ≠ e₂ →
      (D.Adj e₁.1.2 e₂.1.1 ∨ D.Adj e₂.1.2 e₁.1.1) → c e₁ ≠ c e₂ := Iff.rfl

/-- Post-composing an injective arc coloring with an injective map on colors yields an injective
arc coloring. -/
theorem IsInjectiveArcColoring.comp {α β : Type*} {D : Digraph V} {c : D.arcSet → α}
    (hc : IsInjectiveArcColoring D c) {f : α → β} (hf : Function.Injective f) :
    IsInjectiveArcColoring D (f ∘ c) := fun _ _ hne hadj hcol ↦ hc hne hadj (hf hcol)

/-- In an injective arc coloring, if two distinct arcs `e₁ ≠ e₂` receive the same color, then
neither `(e₁.1.2, e₂.1.1)` nor `(e₂.1.2, e₁.1.1)` is an arc of `D`. -/
theorem IsInjectiveArcColoring.not_adj_head_tail {α : Type*} {D : Digraph V} {c : D.arcSet → α}
    (hc : IsInjectiveArcColoring D c) {e₁ e₂ : D.arcSet} (hne : e₁ ≠ e₂) (hcol : c e₁ = c e₂) :
    ¬ D.Adj e₁.1.2 e₂.1.1 ∧ ¬ D.Adj e₂.1.2 e₁.1.1 :=
  ⟨fun h ↦ hc hne (.inl h) hcol, fun h ↦ hc hne (.inr h) hcol⟩

/-- On a symmetric digraph `D`, two distinct arcs with the same color under an injective arc
coloring must have distinct tails (`e₁.1.1 ≠ e₂.1.1`). -/
theorem IsInjectiveArcColoring.ne_fst_of_eq {α : Type*} {D : Digraph V} {c : D.arcSet → α}
    (hsym : D.IsSymmetric) (hc : IsInjectiveArcColoring D c) {e₁ e₂ : D.arcSet}
    (hne : e₁ ≠ e₂) (hcol : c e₁ = c e₂) : e₁.1.1 ≠ e₂.1.1 :=
  fun heq ↦ hc hne (.inl (heq ▸ hsym e₁.2)) hcol

/-- On a symmetric digraph `D`, two distinct arcs with the same color under an injective arc
coloring must have distinct heads (`e₁.1.2 ≠ e₂.1.2`). -/
theorem IsInjectiveArcColoring.ne_snd_of_eq {α : Type*} {D : Digraph V} {c : D.arcSet → α}
    (hsym : D.IsSymmetric) (hc : IsInjectiveArcColoring D c) {e₁ e₂ : D.arcSet}
    (hne : e₁ ≠ e₂) (hcol : c e₁ = c e₂) : e₁.1.2 ≠ e₂.1.2 :=
  fun heq ↦ hc hne (.inl (heq.symm ▸ hsym e₂.2)) hcol

/-- On a symmetric digraph `D`, if two distinct arcs `e₁ ≠ e₂` receive the same color under an
injective arc coloring, then neither `(e₁.1.1, e₂.1.2)` nor `(e₂.1.1, e₁.1.2)` is an arc of `D`. -/
theorem IsInjectiveArcColoring.not_adj_cross {α : Type*} {D : Digraph V} {c : D.arcSet → α}
    (hsym : D.IsSymmetric) (hc : IsInjectiveArcColoring D c) {e₁ e₂ : D.arcSet}
    (hne : e₁ ≠ e₂) (hcol : c e₁ = c e₂) : ¬ D.Adj e₁.1.1 e₂.1.2 ∧ ¬ D.Adj e₂.1.1 e₁.1.2 :=
  ⟨fun h ↦ hc hne (.inr (hsym h)) hcol, fun h ↦ hc hne (.inl (hsym h)) hcol⟩

/-- On a symmetric digraph `D`, an arc coloring `c` is injective if for all distinct arcs `e₁ ≠ e₂`
with `c e₁ = c e₂`, neither `(e₁.1.1, e₂.1.2)` nor `(e₂.1.1, e₁.1.2)` is an arc of `D`. -/
theorem isInjectiveArcColoring_of_not_adj_cross {α : Type*} {D : Digraph V} {c : D.arcSet → α}
    (hsym : D.IsSymmetric) (h : ∀ ⦃e₁ e₂ : D.arcSet⦄, e₁ ≠ e₂ → c e₁ = c e₂ →
      ¬ D.Adj e₁.1.1 e₂.1.2 ∧ ¬ D.Adj e₂.1.1 e₁.1.2) : IsInjectiveArcColoring D c := by
  intro e₁ e₂ hne hadj hcol; obtain ⟨h₁₂, h₂₁⟩ := h hne hcol
  exact hadj.elim (fun hadj ↦ h₂₁ (hsym hadj)) (fun hadj ↦ h₁₂ (hsym hadj))

/-- Transport an arc across a digraph isomorphism `φ : D.Iso E`. -/
def isoArcEquiv {W : Type*} {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    D.arcSet ≃ E.arcSet where
  toFun e := ⟨(φ e.1.1, φ e.1.2), φ.map_rel_iff.mpr e.2⟩
  invFun e := ⟨(φ.symm e.1.1, φ.symm e.1.2), φ.symm.map_rel_iff.mpr e.2⟩
  left_inv _ := Subtype.ext (Prod.ext (φ.symm_apply_apply _) (φ.symm_apply_apply _))
  right_inv _ := Subtype.ext (Prod.ext (φ.apply_symm_apply _) (φ.apply_symm_apply _))

/-- Pulling back an injective arc coloring along a digraph isomorphism yields an injective arc
coloring. -/
theorem IsInjectiveArcColoring.of_iso {W α : Type*} {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) {c : E.arcSet → α} (hc : IsInjectiveArcColoring E c) :
    IsInjectiveArcColoring D (c ∘ isoArcEquiv φ) :=
  fun _ _ hne hadj hcol ↦
    hc ((isoArcEquiv φ).injective.ne hne) (hadj.imp φ.map_rel_iff.mpr φ.map_rel_iff.mpr) hcol

/-- The injective chromatic index $\chi_i(D)$ of a digraph `D`. -/
noncomputable def digraphInjectiveChromaticIndex (D : Digraph V) : ℕ :=
  sInf {k : ℕ | ∃ c : D.arcSet → Fin k, IsInjectiveArcColoring D c}

/-- Definitional expansion of `digraphInjectiveChromaticIndex`. -/
lemma digraphInjectiveChromaticIndex_def (D : Digraph V) :
    digraphInjectiveChromaticIndex D =
      sInf {k : ℕ | ∃ c : D.arcSet → Fin k, IsInjectiveArcColoring D c} := rfl

/-- If `D` admits an injective arc coloring with `k` colors, then
`digraphInjectiveChromaticIndex D ≤ k`. -/
theorem digraphInjectiveChromaticIndex_le_of_exists {D : Digraph V} {k : ℕ}
    (c : D.arcSet → Fin k) (hc : IsInjectiveArcColoring D c) :
    digraphInjectiveChromaticIndex D ≤ k := Nat.sInf_le ⟨c, hc⟩

/-- Digraph isomorphisms preserve the injective chromatic index $\chi_i(D)$. -/
theorem digraphInjectiveChromaticIndex_eq_of_iso {W : Type*} {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) : digraphInjectiveChromaticIndex D = digraphInjectiveChromaticIndex E := by
  simp only [digraphInjectiveChromaticIndex]; congr 1; ext k
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c ∘ isoArcEquiv φ.symm, hc.of_iso φ.symm⟩,
    fun ⟨c, hc⟩ ↦ ⟨c ∘ isoArcEquiv φ, hc.of_iso φ⟩⟩

/-- Given a simple graph `G` and an edge labeling `c : G.EdgeLabeling α`, replacing each colored
undirected edge by two reverse arcs of the same color defines an arc coloring on `G.toDigraph`. -/
def arcColoringOfEdgeLabeling {α : Type*} (G : SimpleGraph V) (c : G.EdgeLabeling α) :
    G.toDigraph.arcSet → α := fun e ↦ c ⟨s(e.1.1, e.1.2), e.2⟩

/-- Evaluation of `arcColoringOfEdgeLabeling`. -/
@[simp, grind =] theorem arcColoringOfEdgeLabeling_apply {α : Type*} (G : SimpleGraph V)
    (c : G.EdgeLabeling α) (e : G.toDigraph.arcSet) :
    arcColoringOfEdgeLabeling G c e = c ⟨s(e.1.1, e.1.2), e.2⟩ := rfl

/-- If an edge labeling `c` of `G` is surjective onto `α`, then `arcColoringOfEdgeLabeling G c` is
surjective onto `α`. -/
theorem surjective_arcColoringOfEdgeLabeling {α : Type*} {G : SimpleGraph V}
    {c : G.EdgeLabeling α} (hsurj : Function.Surjective c) :
    Function.Surjective (arcColoringOfEdgeLabeling G c) := by
  intro a; obtain ⟨⟨e, he⟩, rfl⟩ := hsurj a
  induction e using Sym2.ind with | _ u v => exact ⟨⟨(u, v), he⟩, rfl⟩

/-- Replacing each colored edge of a strong edge coloring `c` of `G` by two reverse arcs with the
same color yields an injective arc coloring of `G.toDigraph` (Section V-A, Fig. 4). -/
theorem isInjectiveArcColoring_of_isStrongEdgeColoring {α : Type*} {G : SimpleGraph V}
    {c : G.EdgeLabeling α} (hc : IsStrongEdgeColoring G c) :
    IsInjectiveArcColoring G.toDigraph (arcColoringOfEdgeLabeling G c) := by
  intro e₁ e₂ hne hadj hcol
  let u₁ : G.edgeSet := ⟨s(e₁.1.1, e₁.1.2), e₁.2⟩
  let u₂ : G.edgeSet := ⟨s(e₂.1.1, e₂.1.2), e₂.2⟩
  by_cases hu : u₁ = u₂
  · rcases Sym2.eq_iff.mp (congrArg Subtype.val hu) with ⟨h11, h12⟩ | ⟨h12, h21⟩
    · exact hne (Subtype.ext (Prod.ext h11 h12))
    · exact hadj.elim (fun h ↦ G.loopless.irrefl e₂.1.1 (h21 ▸ h))
        (fun h ↦ G.loopless.irrefl e₁.1.1 (h12.symm ▸ h))
  · exact hadj.elim
      (hc.not_adj_of_same_color hu hcol
        (Sym2.mem_mk_right e₁.1.1 e₁.1.2) (Sym2.mem_mk_left e₂.1.1 e₂.1.2))
      (hc.not_adj_of_same_color (Ne.symm hu) hcol.symm
        (Sym2.mem_mk_right e₂.1.1 e₂.1.2) (Sym2.mem_mk_left e₁.1.1 e₁.1.2))

/-- For any finite simple graph `G`, the injective chromatic index of `G.toDigraph` is at most the
strong chromatic index of `G`. -/
theorem digraphInjectiveChromaticIndex_toDigraph_le_strongChromaticIndex [Finite V]
    (G : SimpleGraph V) :
    digraphInjectiveChromaticIndex G.toDigraph ≤ strongChromaticIndex G := by
  obtain ⟨c, hc⟩ := Nat.sInf_mem (s := {k : ℕ | ∃ c : G.EdgeLabeling (Fin k),
    IsStrongEdgeColoring G c}) (exists_isStrongEdgeColoring_of_finite G)
  exact digraphInjectiveChromaticIndex_le_of_exists (arcColoringOfEdgeLabeling G c)
    (isInjectiveArcColoring_of_isStrongEdgeColoring hc)

end RegularityAndColorings

/-! ### Section IV: Mixed-Radix and Uniform Hamming Digraphs $\hat{D}$ and $\overline{D}$ -/

section MixedHammingDigraph

/-- Coordinate index type $\Sigma_{i : \mathrm{Fin}\,m} \mathrm{Fin}(n_i)$ for the mixed-radix space
$\prod_{i=0}^{m-1} \mathbb{Z}_{p_i}^{n_i}$. -/
abbrev BlockCoord (m : ℕ) (n : Fin m → ℕ) : Type := Σ i : Fin m, Fin (n i)

/-- The total number of coordinates in `BlockCoord m n` is $\sum_{i=0}^{m-1} n_i$. -/
theorem card_blockCoord (m : ℕ) (n : Fin m → ℕ) :
    Fintype.card (BlockCoord m n) = ∑ i : Fin m, n i := by simp [BlockCoord]

/-- Vertex carrier $\prod_{i=0}^{m-1} \mathbb{Z}_{p_i}^{n_i}$ of the mixed-radix Hamming digraph
$\hat{D}$ (Section IV, Definition 6). -/
abbrev MixedVertex (m : ℕ) (n p : Fin m → ℕ) : Type := ∀ c : BlockCoord m n, ZMod (p c.1)

/-- Coordinatewise `NeZero` instance on `BlockCoord m n` from `[∀ i, NeZero (p i)]`. -/
scoped instance instNeZeroBlockCoord {m : ℕ} {n p : Fin m → ℕ} [h : ∀ i, NeZero (p i)]
    (c : BlockCoord m n) : NeZero (p c.1) := h c.1

/-- The cardinality of `MixedVertex m n p` is $\prod_{i=0}^{m-1} p_i^{n_i}$. -/
theorem card_mixedVertex (m : ℕ) (n p : Fin m → ℕ) [∀ i, NeZero (p i)] :
    Fintype.card (MixedVertex m n p) = ∏ i : Fin m, p i ^ n i := by
  rw [Fintype.card_pi]; simp_rw [ZMod.card]; rw [Fintype.prod_sigma]
  exact Finset.prod_congr rfl fun _ _ ↦ by simp

/-- The mixed-radix Hamming digraph $\hat{D}$ on `MixedVertex m n p` whose arcs connect pairs of
vertices at Hamming distance `w` (Section IV, Definition 6). -/
def mixedHammingDigraph (m : ℕ) (n p : Fin m → ℕ) (w : ℕ) : Digraph (MixedVertex m n p) where
  Adj x y := hammingDist x y = w

/-- Definitional expansion of `mixedHammingDigraph`. -/
lemma mixedHammingDigraph_def (m : ℕ) (n p : Fin m → ℕ) (w : ℕ) :
    mixedHammingDigraph m n p w = ⟨fun x y ↦ hammingDist x y = w⟩ := rfl

/-- Adjacency characterization for `mixedHammingDigraph`. -/
@[simp, grind =] theorem mixedHammingDigraph_adj {m : ℕ} {n p : Fin m → ℕ} {w : ℕ}
    (x y : MixedVertex m n p) :
    (mixedHammingDigraph m n p w).Adj x y ↔ hammingDist x y = w := Iff.rfl

/-- Decidable adjacency instance for `mixedHammingDigraph`. -/
instance instDecidableRelMixedHammingDigraph (m : ℕ) (n p : Fin m → ℕ) (w : ℕ) :
    DecidableRel (mixedHammingDigraph m n p w).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (hammingDist x y = w))

/-- When `0 < w`, `mixedHammingDigraph m n p w` has no directed self-loops. -/
theorem isLoopless_mixedHammingDigraph {m : ℕ} {n p : Fin m → ℕ} {w : ℕ} (hw : 0 < w) :
    (mixedHammingDigraph m n p w).IsLoopless := by
  intro v hv; simp only [mixedHammingDigraph_adj, hammingDist_self] at hv; omega

/-- The mixed-radix Hamming digraph `mixedHammingDigraph m n p w` is symmetric. -/
theorem isSymmetric_mixedHammingDigraph {m : ℕ} {n p : Fin m → ℕ} {w : ℕ} :
    (mixedHammingDigraph m n p w).IsSymmetric :=
  fun _ _ h ↦ by simpa only [mixedHammingDigraph_adj, hammingDist_comm] using h

/-- The support finset $\mathcal{C}_{\mathbf{e}} = \{c \mid e_c \ne 0\}$ of nonzero coordinates of a
difference vector `e : MixedVertex m n p`. -/
def diffCoords {m : ℕ} {n p : Fin m → ℕ} (e : MixedVertex m n p) : Finset (BlockCoord m n) :=
  Finset.univ.filter fun c ↦ e c ≠ 0

/-- Definitional expansion of `diffCoords`. -/
lemma diffCoords_def {m : ℕ} {n p : Fin m → ℕ} (e : MixedVertex m n p) :
    diffCoords e = Finset.univ.filter fun c ↦ e c ≠ 0 := rfl

/-- Membership characterization for `diffCoords`. -/
@[simp, grind =] theorem mem_diffCoords {m : ℕ} {n p : Fin m → ℕ} {e : MixedVertex m n p}
    {c : BlockCoord m n} : c ∈ diffCoords e ↔ e c ≠ 0 := by simp [diffCoords]

/-- The cardinality of `diffCoords e` is `hammingNorm e`. -/
@[simp] theorem card_diffCoords {m : ℕ} {n p : Fin m → ℕ} (e : MixedVertex m n p) :
    #(diffCoords e) = hammingNorm e := rfl

/-- The Hamming norm of `x - y` equals `hammingDist x y`. -/
theorem hammingNorm_sub_eq_hammingDist {m : ℕ} {n p : Fin m → ℕ}
    (x y : MixedVertex m n p) : hammingNorm (x - y) = hammingDist x y := by
  simp only [hammingNorm, hammingDist, Pi.sub_apply, sub_ne_zero]

private def diffCoordsFiberEquiv {m : ℕ} {n p : Fin m → ℕ} (A : Finset (BlockCoord m n)) :
    {e : MixedVertex m n p // diffCoords e = A} ≃ (∀ c : A, {z : ZMod (p c.1.1) // z ≠ 0}) where
  toFun e c := ⟨e.1 c.1, mem_diffCoords.mp (e.2.symm ▸ c.2)⟩
  invFun f := ⟨fun c ↦ if hc : c ∈ A then (f ⟨c, hc⟩).1 else 0, by
    ext c; simp only [mem_diffCoords]; by_cases hc : c ∈ A
    · simp [hc, (f ⟨c, hc⟩).2]
    · simp [hc]⟩
  left_inv e := by
    ext c; by_cases hc : c ∈ A
    · simp [hc]
    · have hnot : c ∉ diffCoords e.1 := e.2.symm ▸ hc
      rw [mem_diffCoords, not_not] at hnot; simp [hc, hnot]
  right_inv f := by ext c; simp [c.2]

private theorem card_nonzero_zmod (k : ℕ) [NeZero k] :
    Fintype.card {z : ZMod k // z ≠ 0} = k - 1 := by
  rw [Fintype.card_of_subtype (Finset.univ.erase (0 : ZMod k)) (fun z ↦ by simp [Finset.mem_erase]),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]

private theorem card_filter_diffCoords_eq {m : ℕ} {n p : Fin m → ℕ} [∀ i, NeZero (p i)]
    (A : Finset (BlockCoord m n)) :
    #(Finset.univ.filter fun e : MixedVertex m n p ↦ diffCoords e = A) = ∏ c ∈ A, (p c.1 - 1) := by
  have hcard : Fintype.card {e : MixedVertex m n p // diffCoords e = A} =
      #(Finset.univ.filter fun e : MixedVertex m n p ↦ diffCoords e = A) :=
    Fintype.card_of_subtype _ (fun _ ↦ by simp)
  rw [← hcard, Fintype.card_congr (diffCoordsFiberEquiv A), Fintype.card_pi]
  simp_rw [card_nonzero_zmod]; exact Finset.prod_coe_sort A (fun c ↦ p c.1 - 1)

/-- Number of vectors in `MixedVertex m n p` at Hamming distance `d` from any fixed vertex:
$\sum_{\mathcal{A} \in \binom{\mathcal{X}}{d}} \prod_{c \in \mathcal{A}} (p_{c.1} - 1)$. -/
def mixedSphereCard (m : ℕ) (n p : Fin m → ℕ) (d : ℕ) : ℕ :=
  ∑ A ∈ (Finset.univ : Finset (BlockCoord m n)).powersetCard d, ∏ c ∈ A, (p c.1 - 1)

/-- Definitional expansion of `mixedSphereCard`. -/
lemma mixedSphereCard_def (m : ℕ) (n p : Fin m → ℕ) (d : ℕ) :
    mixedSphereCard m n p d =
      ∑ A ∈ (Finset.univ : Finset (BlockCoord m n)).powersetCard d, ∏ c ∈ A, (p c.1 - 1) := rfl

/-- The number of vectors `e : MixedVertex m n p` of Hamming weight `d` equals
`mixedSphereCard m n p d`. -/
theorem card_filter_hammingNorm_eq_mixedSphereCard {m : ℕ} {n p : Fin m → ℕ}
    [∀ i, NeZero (p i)] (d : ℕ) :
    #(Finset.univ.filter fun e : MixedVertex m n p ↦ hammingNorm e = d) =
      mixedSphereCard m n p d := by
  rw [mixedSphereCard, Finset.card_eq_sum_card_fiberwise
    (s := Finset.univ.filter fun e : MixedVertex m n p ↦ hammingNorm e = d) (f := diffCoords)
    (t := (Finset.univ : Finset (BlockCoord m n)).powersetCard d)
    (fun e he ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp he).2⟩)]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  have hAcard : #A = d := (Finset.mem_powersetCard.mp hA).2
  have hfib : ((Finset.univ.filter fun e : MixedVertex m n p ↦ hammingNorm e = d).filter
      fun e ↦ diffCoords e = A) =
      Finset.univ.filter fun e : MixedVertex m n p ↦ diffCoords e = A := by
    ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    intro h; rw [← card_diffCoords, h, hAcard]
  rw [hfib, card_filter_diffCoords_eq]

/-- For every `y : MixedVertex m n p`, the number of `x` with `hammingDist x y = d` equals
`mixedSphereCard m n p d`. -/
theorem card_filter_hammingDist_left_eq_mixedSphereCard {m : ℕ} {n p : Fin m → ℕ}
    [∀ i, NeZero (p i)] (y : MixedVertex m n p) (d : ℕ) :
    #(Finset.univ.filter fun x : MixedVertex m n p ↦ hammingDist x y = d) =
      mixedSphereCard m n p d := by
  rw [← card_filter_hammingNorm_eq_mixedSphereCard d]
  refine Finset.card_bij (fun x _ ↦ x - y)
    (fun x hx ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hammingNorm_sub_eq_hammingDist]
      exact (Finset.mem_filter.mp hx).2)
    (fun _ _ _ _ h ↦ sub_left_inj.mp h)
    (fun e he ↦ ⟨e + y, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hammingNorm_sub_eq_hammingDist, add_sub_cancel_right]
      exact (Finset.mem_filter.mp he).2, add_sub_cancel_right e y⟩)

/-- For every `y : MixedVertex m n p`, the number of `x` with `hammingDist y x = d` equals
`mixedSphereCard m n p d`. -/
theorem card_filter_hammingDist_right_eq_mixedSphereCard {m : ℕ} {n p : Fin m → ℕ}
    [∀ i, NeZero (p i)] (y : MixedVertex m n p) (d : ℕ) :
    #(Finset.univ.filter fun x : MixedVertex m n p ↦ hammingDist y x = d) =
      mixedSphereCard m n p d := by
  simp_rw [hammingDist_comm y]; exact card_filter_hammingDist_left_eq_mixedSphereCard y d

/-- The mixed-radix Hamming digraph `mixedHammingDigraph m n p w` is regular of degree
`mixedSphereCard m n p w` (Section IV, Definition 6 & proof of Theorem 5, lines 820–825). -/
theorem isRegularOfDegree_mixedHammingDigraph {m : ℕ} {n p : Fin m → ℕ} [∀ i, NeZero (p i)]
    (w : ℕ) : (mixedHammingDigraph m n p w).IsRegularOfDegree (mixedSphereCard m n p w) := by
  intro v
  rw [(mixedHammingDigraph m n p w).inDegree_eq_card_filter,
    (mixedHammingDigraph m n p w).outDegree_eq_card_filter]
  exact ⟨card_filter_hammingDist_right_eq_mixedSphereCard v w,
    card_filter_hammingDist_left_eq_mixedSphereCard v w⟩

/-! ### Arc Partition $\mathcal{E}_{\mathbf{e}, \mathbf{t}}$ and Proposition 1 -/

/-- The color index type `MixedArcColor m n p w` parameterizing the arc partition blocks
$\mathcal{E}_{\mathbf{e}, \mathbf{t}}$ of `mixedHammingDigraph m n p w` (Equation 3). -/
abbrev MixedArcColor (m : ℕ) (n p : Fin m → ℕ) (w : ℕ) : Type :=
  Σ e : {e : MixedVertex m n p // hammingNorm e = w}, (∀ c : diffCoords e.1, ZMod (p c.1.1))

/-- The canonical arc coloring of `mixedHammingDigraph m n p w` sending each arc `(x, y)` to
$(\mathbf{x} - \mathbf{y}, \mathbf{y}|_{\mathcal{C}_{\mathbf{x}-\mathbf{y}}})$ (Equation 3). -/
def mixedArcColoring {m : ℕ} {n p : Fin m → ℕ} {w : ℕ}
    (a : (mixedHammingDigraph m n p w).arcSet) : MixedArcColor m n p w :=
  ⟨⟨a.1.1 - a.1.2, (hammingNorm_sub_eq_hammingDist a.1.1 a.1.2).trans a.2⟩, fun c ↦ a.1.2 c.1⟩

private theorem sigma_diffCoords_eq_iff {m : ℕ} {n p : Fin m → ℕ} {w : ℕ}
    {d₁ d₂ : MixedVertex m n p} (hd₁ : hammingNorm d₁ = w) (hd₂ : hammingNorm d₂ = w)
    {y₁ y₂ : MixedVertex m n p} :
    (⟨⟨d₁, hd₁⟩, fun c : diffCoords d₁ ↦ y₁ c.1⟩ : MixedArcColor m n p w) =
      ⟨⟨d₂, hd₂⟩, fun c : diffCoords d₂ ↦ y₂ c.1⟩ ↔
      d₁ = d₂ ∧ ∀ c ∈ diffCoords d₁, y₁ c = y₂ c := by
  constructor
  · intro h; have hd : d₁ = d₂ := congrArg (fun z : MixedArcColor m n p w ↦ z.1.1) h
    subst hd; simp only [Sigma.mk.inj_iff, true_and, heq_eq_eq] at h
    exact ⟨rfl, fun c hc ↦ congrFun h ⟨c, hc⟩⟩
  · rintro ⟨rfl, hy⟩
    simp only [Sigma.mk.inj_iff, true_and, heq_eq_eq]; exact funext fun c ↦ hy c.1 c.2

/-- Two arcs of `mixedHammingDigraph m n p w` receive the same color under `mixedArcColoring` if and
only if they have the same difference vector and their heads agree on $\mathcal{C}_{\mathbf{e}}$. -/
theorem mixedArcColoring_eq_iff {m : ℕ} {n p : Fin m → ℕ} {w : ℕ}
    {a₁ a₂ : (mixedHammingDigraph m n p w).arcSet} :
    mixedArcColoring a₁ = mixedArcColoring a₂ ↔
      a₁.1.1 - a₁.1.2 = a₂.1.1 - a₂.1.2 ∧
        ∀ c ∈ diffCoords (a₁.1.1 - a₁.1.2), a₁.1.2 c = a₂.1.2 c := sigma_diffCoords_eq_iff _ _

private def mkMixedArc {m : ℕ} {n p : Fin m → ℕ} {w : ℕ}
    (e : {e : MixedVertex m n p // hammingNorm e = w})
    (t : ∀ c : diffCoords e.1, ZMod (p c.1.1))
    (z : MixedVertex m n p) : (mixedHammingDigraph m n p w).arcSet :=
  let y : MixedVertex m n p := fun c ↦ if hc : c ∈ diffCoords e.1 then t ⟨c, hc⟩ else z c
  let x : MixedVertex m n p := e.1 + y
  ⟨(x, y), by
    change hammingDist x y = w; rw [← hammingNorm_sub_eq_hammingDist, add_sub_cancel_right, e.2]⟩

private theorem mixedArcColoring_mkMixedArc {m : ℕ} {n p : Fin m → ℕ} {w : ℕ}
    (e : {e : MixedVertex m n p // hammingNorm e = w})
    (t : ∀ c : diffCoords e.1, ZMod (p c.1.1)) (z : MixedVertex m n p) :
    mixedArcColoring (mkMixedArc e t z) = ⟨e, t⟩ := by
  rcases e with ⟨e, he⟩; dsimp only [mixedArcColoring, mkMixedArc]; generalize_proofs hnorm
  have hsub : e + (fun c ↦ if hc : c ∈ diffCoords e then t ⟨c, hc⟩ else z c) -
      (fun c ↦ if hc : c ∈ diffCoords e then t ⟨c, hc⟩ else z c) = e := add_sub_cancel_right _ _
  revert hnorm; rw [hsub]; intro _
  simp only [Sigma.mk.inj_iff, true_and, heq_eq_eq]; funext c; split_ifs with h
  · rfl
  · exact (h c.2).elim

/-- Every block $\mathcal{E}_{\mathbf{e}, \mathbf{t}}$ is non-empty: `mixedArcColoring` is
surjective onto `MixedArcColor m n p w`. -/
theorem surjective_mixedArcColoring {m : ℕ} {n p : Fin m → ℕ} {w : ℕ} :
    Function.Surjective (mixedArcColoring (m := m) (n := n) (p := p) (w := w)) :=
  fun ⟨e, t⟩ ↦ ⟨mkMixedArc e t 0, mixedArcColoring_mkMixedArc e t 0⟩

/-- When `∀ i, 2 ≤ p i` and `w < ∑ i, n i`, every block $\mathcal{E}_{\mathbf{e}, \mathbf{t}}$ of
`mixedArcColoring` contains at least two distinct arcs (`|ℰ_{e,t}| > 1`, line 546). -/
theorem exists_ne_arc_same_mixedArcColor {m : ℕ} {n p : Fin m → ℕ} {w : ℕ}
    (hp : ∀ i, 2 ≤ p i) (hw : w < ∑ i : Fin m, n i) (col : MixedArcColor m n p w) :
    ∃ a₁ a₂ : (mixedHammingDigraph m n p w).arcSet,
      a₁ ≠ a₂ ∧ mixedArcColoring a₁ = col ∧ mixedArcColoring a₂ = col := by
  rcases col with ⟨e, t⟩
  have hlt : #(diffCoords e.1) < #(Finset.univ : Finset (BlockCoord m n)) := by
    rw [card_diffCoords, e.2, Finset.card_univ, card_blockCoord]; exact hw
  obtain ⟨c₀, _, hc₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  let z₁ : MixedVertex m n p := fun c ↦ if c = c₀ then 1 else 0
  refine ⟨mkMixedArc e t 0, mkMixedArc e t z₁, ?_,
    mixedArcColoring_mkMixedArc e t 0, mixedArcColoring_mkMixedArc e t z₁⟩
  intro heq
  have hy : (mkMixedArc e t 0).1.2 c₀ = (mkMixedArc e t z₁).1.2 c₀ :=
    congrFun (congrArg (fun a ↦ a.1.2) heq) c₀
  simp only [mkMixedArc, z₁, hc₀, ↓reduceDIte, ↓reduceIte, Pi.zero_apply] at hy
  have : Fact (1 < p c₀.1) := ⟨hp c₀.1⟩; exact zero_ne_one hy

/-- **Proposition 1 (Cross-distance lower bound, lines 546–558)**: if two distinct arcs
`a₁ ≠ a₂` of `mixedHammingDigraph m n p w` belong to the same block
$\mathcal{E}_{\mathbf{e}, \mathbf{t}}$, then $d_{\mathrm{H}}(\mathbf{x}_1, \mathbf{y}_2) > w$. -/
theorem prop1_hammingDist_gt_w_of_same_color {m : ℕ} {n p : Fin m → ℕ} {w : ℕ}
    {a₁ a₂ : (mixedHammingDigraph m n p w).arcSet} (hne : a₁ ≠ a₂)
    (hcol : mixedArcColoring a₁ = mixedArcColoring a₂) : w < hammingDist a₁.1.1 a₂.1.2 := by
  obtain ⟨hd, hy⟩ := mixedArcColoring_eq_iff.mp hcol
  have he_norm : #(diffCoords (a₁.1.1 - a₁.1.2)) = w := by
    rw [card_diffCoords, hammingNorm_sub_eq_hammingDist]; exact a₁.2
  have hsub :
      diffCoords (a₁.1.1 - a₁.1.2) ⊆ Finset.univ.filter (fun c ↦ a₁.1.1 c ≠ a₂.1.2 c) := by
    intro c hc; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ c, ?_⟩
    rw [← hy c hc, ← sub_ne_zero]; exact mem_diffCoords.mp hc
  have hy_ne : a₁.1.2 ≠ a₂.1.2 := fun hyeq ↦ hne <| Subtype.ext <| Prod.ext
    (by calc a₁.1.1 = (a₁.1.1 - a₁.1.2) + a₁.1.2 := (sub_add_cancel _ _).symm
          _ = (a₂.1.1 - a₂.1.2) + a₂.1.2 := by rw [hd, hyeq]
          _ = a₂.1.1 := sub_add_cancel _ _) hyeq
  obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp hy_ne
  have hc₀_not : c₀ ∉ diffCoords (a₁.1.1 - a₁.1.2) := fun h ↦ hc₀ (hy c₀ h)
  have hc₀_eq : a₁.1.1 c₀ = a₁.1.2 c₀ := by
    have h0 := hc₀_not; rw [mem_diffCoords, not_not, Pi.sub_apply, sub_eq_zero] at h0; exact h0
  have hc₀_in : c₀ ∈ Finset.univ.filter (fun c ↦ a₁.1.1 c ≠ a₂.1.2 c) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ c₀, hc₀_eq ▸ hc₀⟩
  calc w = #(diffCoords (a₁.1.1 - a₁.1.2)) := he_norm.symm
    _ < hammingDist a₁.1.1 a₂.1.2 :=
      Finset.card_lt_card (Finset.ssubset_iff_of_subset hsub |>.mpr ⟨c₀, hc₀_in, hc₀_not⟩)

/-- **Proposition 1 (lines 541–559)**: assigning a distinct color to each subset
$\mathcal{E}_{\mathbf{e}, \mathbf{t}}$ (`mixedArcColoring`) forms an injective arc coloring of
`mixedHammingDigraph m n p w`. -/
theorem prop1_isInjectiveArcColoring_mixedArcColoring {m : ℕ} {n p : Fin m → ℕ} {w : ℕ} :
    IsInjectiveArcColoring (mixedHammingDigraph m n p w) mixedArcColoring :=
  isInjectiveArcColoring_of_not_adj_cross isSymmetric_mixedHammingDigraph fun _ _ hne hcol ↦
    ⟨ne_of_gt (prop1_hammingDist_gt_w_of_same_color hne hcol),
      ne_of_gt (prop1_hammingDist_gt_w_of_same_color (Ne.symm hne) hcol.symm)⟩

/-! ### Theorem 2, Examples 2 & 4, and Corollary 1 -/

/-- The number of arc-partition color classes `MixedArcColor m n p w` is
$\sum_{\mathbf{e} : \|\mathbf{e}\|_{\mathrm{H}} = w} \prod_{c \in \mathcal{C}_{\mathbf{e}}} p_{c.1}$
(proof of Theorem 2, line 630). -/
theorem card_mixedArcColor (m : ℕ) (n p : Fin m → ℕ) (w : ℕ) [∀ i, NeZero (p i)] :
    Fintype.card (MixedArcColor m n p w) =
      ∑ e ∈ Finset.univ.filter (fun e : MixedVertex m n p ↦ hammingNorm e = w),
        ∏ c ∈ diffCoords e, p c.1 := by
  rw [Fintype.card_sigma]; simp_rw [Fintype.card_pi, ZMod.card]
  have hprod : ∀ e : MixedVertex m n p,
      (∏ c : diffCoords e, p c.1.1) = ∏ c ∈ diffCoords e, p c.1 :=
    fun e ↦ Finset.prod_coe_sort (diffCoords e) (fun c ↦ p c.1)
  simp_rw [hprod]
  exact (Finset.sum_subtype (Finset.univ.filter fun e : MixedVertex m n p ↦ hammingNorm e = w)
    (fun _ ↦ by simp) (fun e ↦ ∏ c ∈ diffCoords e, p c.1)).symm

/-- Closed-form subset-sum formula for the number of arc-partition color classes:
`Fintype.card (MixedArcColor m n p w) =`
`∑ A ∈ Finset.univ.powersetCard w, ∏ c ∈ A, p c.1 * (p c.1 - 1)`. -/
theorem card_mixedArcColor_eq_sum_powersetCard (m : ℕ) (n p : Fin m → ℕ) (w : ℕ)
    [∀ i, NeZero (p i)] :
    Fintype.card (MixedArcColor m n p w) =
      ∑ A ∈ (Finset.univ : Finset (BlockCoord m n)).powersetCard w,
        ∏ c ∈ A, p c.1 * (p c.1 - 1) := by
  rw [card_mixedArcColor, ← Finset.sum_fiberwise_of_maps_to (g := diffCoords)
    (s := Finset.univ.filter fun e : MixedVertex m n p ↦ hammingNorm e = w)
    (t := (Finset.univ : Finset (BlockCoord m n)).powersetCard w)
    (fun e he ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp he).2⟩)]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  have hAcard : #A = w := (Finset.mem_powersetCard.mp hA).2
  have hfib : ((Finset.univ.filter fun e : MixedVertex m n p ↦ hammingNorm e = w).filter
      fun e ↦ diffCoords e = A) =
      Finset.univ.filter fun e : MixedVertex m n p ↦ diffCoords e = A := by
    ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    intro h; rw [← card_diffCoords, h, hAcard]
  rw [hfib]
  have hconst : ∑ e ∈ Finset.univ.filter (fun e : MixedVertex m n p ↦ diffCoords e = A),
        ∏ c ∈ diffCoords e, p c.1 =
      ∑ _e ∈ Finset.univ.filter (fun e : MixedVertex m n p ↦ diffCoords e = A), ∏ c ∈ A, p c.1 :=
    Finset.sum_congr rfl fun e he ↦ by rw [(Finset.mem_filter.mp he).2]
  rw [hconst, Finset.sum_const, smul_eq_mul, card_filter_diffCoords_eq, mul_comm,
    ← Finset.prod_mul_distrib]

/-- **Theorem 2 (lines 625–632)**: for the mixed-radix Hamming digraph $\hat{D} =$
`mixedHammingDigraph m n p w`, its injective chromatic index satisfies
$\chi_i(\hat{D}) \le \sum_{\mathbf{e} : \|\mathbf{e}\|_{\mathrm{H}} = w}
\prod_{c \in \mathcal{C}_{\mathbf{e}}} p_{c.1}$, and there exists a surjective injective arc
coloring of $\hat{D}$ onto `Fin (Fintype.card (MixedArcColor m n p w))`. -/
theorem theorem2_injectiveChromaticIndex_mixedHammingDigraph_le
    (m : ℕ) (n p : Fin m → ℕ) (w : ℕ) [∀ i, NeZero (p i)] :
    digraphInjectiveChromaticIndex (mixedHammingDigraph m n p w) ≤
      ∑ e ∈ Finset.univ.filter (fun e : MixedVertex m n p ↦ hammingNorm e = w),
        ∏ c ∈ diffCoords e, p c.1 ∧
    ∃ c : (mixedHammingDigraph m n p w).arcSet →
        Fin (∑ e ∈ Finset.univ.filter (fun e : MixedVertex m n p ↦ hammingNorm e = w),
          ∏ c ∈ diffCoords e, p c.1),
      Function.Surjective c ∧ IsInjectiveArcColoring (mixedHammingDigraph m n p w) c := by
  let S := ∑ e ∈ Finset.univ.filter (fun e : MixedVertex m n p ↦ hammingNorm e = w),
    ∏ c ∈ diffCoords e, p c.1
  let eqv : MixedArcColor m n p w ≃ Fin S :=
    (Fintype.equivFin (MixedArcColor m n p w)).trans (finCongr (card_mixedArcColor m n p w))
  let c : (mixedHammingDigraph m n p w).arcSet → Fin S := eqv ∘ mixedArcColoring
  have hc_inj : IsInjectiveArcColoring (mixedHammingDigraph m n p w) c :=
    prop1_isInjectiveArcColoring_mixedArcColoring.comp eqv.injective
  exact ⟨digraphInjectiveChromaticIndex_le_of_exists c hc_inj,
    c, eqv.surjective.comp surjective_mixedArcColoring, hc_inj⟩

/-- `NeZero` instance for the Example 4 radix vector `![2, 3]`. -/
local instance instNeZeroExample4 (i : Fin 2) : NeZero (![2, 3] i) := ⟨by fin_cases i <;> decide⟩

/-- **Example 2 & Example 4 (lines 426–433, 570–613, Fig. 2 & Fig. 3)**: for
$m = 2, w = 1, (n_0, n_1) = (2, 1), (p_0, p_1) = (2, 3)$, the mixed-radix vertex space has
$2^2 \cdot 3^1 = 12$ vertices. -/
theorem example4_card_mixedVertex :
    Fintype.card (MixedVertex 2 ![2, 1] ![2, 3]) = 12 := by rw [card_mixedVertex]; decide

/-- **Example 2 & Example 4**: the Hamming sphere of radius $w = 1$ in
$\mathbb{Z}_2^2 \times \mathbb{Z}_3^1$ has cardinality $4$. -/
theorem example4_mixedSphereCard : mixedSphereCard 2 ![2, 1] ![2, 3] 1 = 4 := by decide

/-- **Example 2 & Example 4**: `mixedHammingDigraph 2 ![2, 1] ![2, 3] 1` is a $4$-regular digraph
on $12$ vertices. -/
theorem example4_isRegularOfDegree :
    (mixedHammingDigraph 2 ![2, 1] ![2, 3] 1).IsRegularOfDegree 4 := by
  rw [← example4_mixedSphereCard]; exact isRegularOfDegree_mixedHammingDigraph 1

/-- **Example 2 & Example 4**: the arc partition of `mixedHammingDigraph 2 ![2, 1] ![2, 3] 1` has
exactly $10$ color blocks $\mathcal{E}_{\mathbf{e}, \mathbf{t}}$, yielding an injective arc
coloring with $10$ colors. -/
theorem example4_card_mixedArcColor :
    Fintype.card (MixedArcColor 2 ![2, 1] ![2, 3] 1) = 10 ∧
      digraphInjectiveChromaticIndex (mixedHammingDigraph 2 ![2, 1] ![2, 3] 1) ≤ 10 := by
  have hcard : Fintype.card (MixedArcColor 2 ![2, 1] ![2, 3] 1) = 10 := by
    rw [card_mixedArcColor_eq_sum_powersetCard]; decide
  refine ⟨hcard, ?_⟩
  have hthm2 := (theorem2_injectiveChromaticIndex_mixedHammingDigraph_le 2 ![2, 1] ![2, 3] 1).1
  rwa [← card_mixedArcColor, hcard] at hthm2

/-! ### Uniform ($m = 1$) Hamming Digraph $\overline{D}$ and Corollary 1 -/

/-- The uniform ($m = 1$) Hamming digraph $\overline{D}$ on $\mathbb{Z}_{p_0}^{n_0}$
(`Fin n₀ → ZMod p₀`) whose arcs connect pairs of vectors at Hamming distance `w`
(Section IV, lines 635–647). -/
def uniformHammingDigraph (n₀ p₀ w : ℕ) : Digraph (Fin n₀ → ZMod p₀) where
  Adj x y := hammingDist x y = w

/-- Definitional expansion of `uniformHammingDigraph`. -/
lemma uniformHammingDigraph_def (n₀ p₀ w : ℕ) :
    uniformHammingDigraph n₀ p₀ w = ⟨fun x y ↦ hammingDist x y = w⟩ := rfl

/-- Adjacency characterization for `uniformHammingDigraph`. -/
@[simp, grind =] theorem uniformHammingDigraph_adj {n₀ p₀ w : ℕ} (x y : Fin n₀ → ZMod p₀) :
    (uniformHammingDigraph n₀ p₀ w).Adj x y ↔ hammingDist x y = w := Iff.rfl

/-- Decidable adjacency instance for `uniformHammingDigraph`. -/
instance instDecidableRelUniformHammingDigraph (n₀ p₀ w : ℕ) :
    DecidableRel (uniformHammingDigraph n₀ p₀ w).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (hammingDist x y = w))

/-- When `0 < w`, `uniformHammingDigraph n₀ p₀ w` has no directed self-loops. -/
theorem isLoopless_uniformHammingDigraph {n₀ p₀ w : ℕ} (hw : 0 < w) :
    (uniformHammingDigraph n₀ p₀ w).IsLoopless := by
  intro v hv; simp only [uniformHammingDigraph_adj, hammingDist_self] at hv; omega

/-- The uniform Hamming digraph `uniformHammingDigraph n₀ p₀ w` is symmetric. -/
theorem isSymmetric_uniformHammingDigraph {n₀ p₀ w : ℕ} :
    (uniformHammingDigraph n₀ p₀ w).IsSymmetric :=
  fun _ _ h ↦ by simpa only [uniformHammingDigraph_adj, hammingDist_comm] using h

/-- Equivalence between `BlockCoord 1 (fun _ ↦ n₀)` and `Fin n₀`. -/
def blockCoordOneEquiv (n₀ : ℕ) : BlockCoord 1 (fun _ ↦ n₀) ≃ Fin n₀ where
  toFun c := c.2
  invFun i := ⟨0, i⟩
  left_inv c := by rcases c with ⟨i, j⟩; obtain rfl : i = 0 := Subsingleton.elim i 0; rfl
  right_inv _ := rfl

/-- Canonical digraph isomorphism between `uniformHammingDigraph n₀ p₀ w` and the $m = 1$
specialization `mixedHammingDigraph 1 (fun _ ↦ n₀) (fun _ ↦ p₀) w`. -/
def uniformHammingDigraphIso (n₀ p₀ w : ℕ) :
    (uniformHammingDigraph n₀ p₀ w).Iso (mixedHammingDigraph 1 (fun _ ↦ n₀) (fun _ ↦ p₀) w) where
  toFun x c := x (blockCoordOneEquiv n₀ c)
  invFun y i := y ((blockCoordOneEquiv n₀).symm i)
  left_inv x := by ext i; simp [blockCoordOneEquiv]
  right_inv y := by ext ⟨i, j⟩; obtain rfl : i = 0 := Subsingleton.elim i 0; rfl
  map_rel_iff' := by
    intro x y
    have hdist : hammingDist (fun c ↦ x (blockCoordOneEquiv n₀ c))
        (fun c ↦ y (blockCoordOneEquiv n₀ c)) = hammingDist x y :=
      Finset.card_bij (fun c _ ↦ blockCoordOneEquiv n₀ c)
        (fun c hc ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc).2⟩)
        (fun _ _ _ _ h ↦ (blockCoordOneEquiv n₀).injective h)
        (fun i hi ↦ ⟨(blockCoordOneEquiv n₀).symm i,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩,
          (blockCoordOneEquiv n₀).apply_symm_apply i⟩)
    simp [hdist]

/-- For $m = 1$, `mixedSphereCard 1 (fun _ ↦ n₀) (fun _ ↦ p₀) d` simplifies to
$\binom{n_0}{d} (p_0 - 1)^d$. -/
theorem mixedSphereCard_one (n₀ p₀ d : ℕ) :
    mixedSphereCard 1 (fun _ ↦ n₀) (fun _ ↦ p₀) d = Nat.choose n₀ d * (p₀ - 1) ^ d := by
  rw [mixedSphereCard]
  have hconst : ∑ A ∈ (Finset.univ : Finset (BlockCoord 1 (fun _ ↦ n₀))).powersetCard d,
        ∏ _c ∈ A, (p₀ - 1) =
      ∑ _A ∈ (Finset.univ : Finset (BlockCoord 1 (fun _ ↦ n₀))).powersetCard d, (p₀ - 1) ^ d :=
    Finset.sum_congr rfl fun A hA ↦ by rw [Finset.prod_const, (Finset.mem_powersetCard.mp hA).2]
  rw [hconst, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_congr (blockCoordOneEquiv n₀), Fintype.card_fin, smul_eq_mul]

/-- The uniform Hamming digraph `uniformHammingDigraph n₀ p₀ w` is regular of degree
$\binom{n_0}{w} (p_0 - 1)^w$. -/
theorem isRegularOfDegree_uniformHammingDigraph (n₀ p₀ w : ℕ) [NeZero p₀] :
    (uniformHammingDigraph n₀ p₀ w).IsRegularOfDegree (Nat.choose n₀ w * (p₀ - 1) ^ w) := by
  rw [(uniformHammingDigraphIso n₀ p₀ w).isRegularOfDegree_iff, ← mixedSphereCard_one]
  exact isRegularOfDegree_mixedHammingDigraph w

/-- For $m = 1$, `Fintype.card (MixedArcColor 1 (fun _ ↦ n₀) (fun _ ↦ p₀) w)` equals
$\binom{n_0}{w} p_0^w (p_0 - 1)^w$. -/
theorem card_mixedArcColor_one (n₀ p₀ w : ℕ) [NeZero p₀] :
    Fintype.card (MixedArcColor 1 (fun _ ↦ n₀) (fun _ ↦ p₀) w) =
      Nat.choose n₀ w * p₀ ^ w * (p₀ - 1) ^ w := by
  rw [card_mixedArcColor_eq_sum_powersetCard]
  have hconst : ∑ A ∈ (Finset.univ : Finset (BlockCoord 1 (fun _ ↦ n₀))).powersetCard w,
        ∏ _c ∈ A, p₀ * (p₀ - 1) =
      ∑ _A ∈ (Finset.univ : Finset (BlockCoord 1 (fun _ ↦ n₀))).powersetCard w,
        p₀ ^ w * (p₀ - 1) ^ w :=
    Finset.sum_congr rfl fun A hA ↦ by
      rw [Finset.prod_const, (Finset.mem_powersetCard.mp hA).2, mul_pow]
  rw [hconst, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_congr (blockCoordOneEquiv n₀), Fintype.card_fin, smul_eq_mul, mul_assoc]

/-- **Corollary 1 (lines 642–647)**: for the uniform Hamming digraph $\overline{D} =$
`uniformHammingDigraph n₀ p₀ w`, its injective chromatic index satisfies
$\chi_i(\overline{D}) \le \binom{n_0}{w} p_0^w (p_0 - 1)^w$, and there exists a surjective
injective arc coloring of $\overline{D}$ onto
`Fin (Nat.choose n₀ w * p₀ ^ w * (p₀ - 1) ^ w)`. -/
theorem corollary1_injectiveChromaticIndex_uniformHammingDigraph_le
    (n₀ p₀ w : ℕ) [NeZero p₀] :
    digraphInjectiveChromaticIndex (uniformHammingDigraph n₀ p₀ w) ≤
      Nat.choose n₀ w * p₀ ^ w * (p₀ - 1) ^ w ∧
    ∃ c : (uniformHammingDigraph n₀ p₀ w).arcSet →
        Fin (Nat.choose n₀ w * p₀ ^ w * (p₀ - 1) ^ w),
      Function.Surjective c ∧ IsInjectiveArcColoring (uniformHammingDigraph n₀ p₀ w) c := by
  let φ := uniformHammingDigraphIso n₀ p₀ w
  let eqv : MixedArcColor 1 (fun _ ↦ n₀) (fun _ ↦ p₀) w ≃
      Fin (Nat.choose n₀ w * p₀ ^ w * (p₀ - 1) ^ w) :=
    (Fintype.equivFin _).trans (finCongr (card_mixedArcColor_one n₀ p₀ w))
  let c : (uniformHammingDigraph n₀ p₀ w).arcSet →
      Fin (Nat.choose n₀ w * p₀ ^ w * (p₀ - 1) ^ w) := (eqv ∘ mixedArcColoring) ∘ isoArcEquiv φ
  have hc_surj : Function.Surjective c :=
    (eqv.surjective.comp surjective_mixedArcColoring).comp (isoArcEquiv φ).surjective
  have hc_inj : IsInjectiveArcColoring (uniformHammingDigraph n₀ p₀ w) c :=
    (prop1_isInjectiveArcColoring_mixedArcColoring.comp eqv.injective).of_iso φ
  exact ⟨digraphInjectiveChromaticIndex_le_of_exists c hc_inj, c, hc_surj, hc_inj⟩

/-! ### Lemma 2 & Theorem 3: Binary ($p_0 = 2$) Block Merging when $n_0 \le 2w - 1$ -/

/-- Support finset $\{i \in \mathrm{Fin}\,n_0 \mid e_i \ne 0\}$ of a binary vector
`e : Fin n₀ → ZMod 2`. -/
def binarySupport {n₀ : ℕ} (e : Fin n₀ → ZMod 2) : Finset (Fin n₀) :=
  Finset.univ.filter fun i ↦ e i ≠ 0

@[simp] theorem mem_binarySupport {n₀ : ℕ} {e : Fin n₀ → ZMod 2} {i : Fin n₀} :
    i ∈ binarySupport e ↔ e i ≠ 0 := by simp [binarySupport]

@[simp] theorem card_binarySupport {n₀ : ℕ} (e : Fin n₀ → ZMod 2) :
    #(binarySupport e) = hammingNorm e := rfl

/-- Canonical order-preserving bijection between `Fin w` and the support of a weight-`w` binary
vector `e : {e : Fin n₀ → ZMod 2 // hammingNorm e = w}`. -/
def binarySupportEquiv {n₀ w : ℕ} (e : {e : Fin n₀ → ZMod 2 // hammingNorm e = w}) :
    Fin w ≃ binarySupport e.1 := ((binarySupport e.1).orderIsoOfFin e.2).toEquiv

/-- Restriction $\mathbf{y}|_{\mathcal{C}_{\mathbf{e}}} \in \mathbb{Z}_2^w$ of a binary vector
`y : Fin n₀ → ZMod 2` to the `w` support coordinates of `e`. -/
def restrictToBinarySupport {n₀ w : ℕ} (e : {e : Fin n₀ → ZMod 2 // hammingNorm e = w})
    (y : Fin n₀ → ZMod 2) : Fin w → ZMod 2 := fun k ↦ y (binarySupportEquiv e k).1

/-- The Hamming distance between restrictions to `binarySupport e.1` equals the number of support
coordinates where `y₁` and `y₂` differ. -/
theorem hammingDist_restrictToBinarySupport {n₀ w : ℕ}
    (e : {e : Fin n₀ → ZMod 2 // hammingNorm e = w}) (y₁ y₂ : Fin n₀ → ZMod 2) :
    hammingDist (restrictToBinarySupport e y₁) (restrictToBinarySupport e y₂) =
      #((binarySupport e.1).filter fun i ↦ y₁ i ≠ y₂ i) :=
  Finset.card_bij (fun k _ ↦ (binarySupportEquiv e k).1)
    (fun k hk ↦ Finset.mem_filter.mpr ⟨(binarySupportEquiv e k).2, (Finset.mem_filter.mp hk).2⟩)
    (fun _ _ _ _ h ↦ (binarySupportEquiv e).injective (Subtype.ext h))
    (fun i hi ↦ ⟨(binarySupportEquiv e).symm ⟨i, (Finset.mem_filter.mp hi).1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simpa [restrictToBinarySupport] using (Finset.mem_filter.mp hi).2⟩, by simp⟩)

private theorem zmod2_add_ne_zero_ne_iff {a b c : ZMod 2} (hc : c ≠ 0) :
    c + a ≠ b ↔ a = b :=
  (by decide : ∀ a b c : ZMod 2, c ≠ 0 → (c + a ≠ b ↔ a = b)) a b c hc

/-- **Lemma 2 (Cross-distance upper bound for merged blocks, lines 665–670)**: if two binary arcs
$(x_1, y_1)$ and $(x_2, y_2)$ have the same weight-`w` difference vector
$x_1 - y_1 = e = x_2 - y_2$ and their restrictions $t_1 = y_1|_{\mathcal{C}_e}$ and
$t_2 = y_2|_{\mathcal{C}_e}$ satisfy $d_{\mathrm{H}}(t_1, t_2) \ge n_0 - w + 1$, then
$d_{\mathrm{H}}(x_1, y_2) \le w - 1 < w$. -/
theorem lemma2_hammingDist_lt_w_of_merged {n₀ w : ℕ}
    (e : {e : Fin n₀ → ZMod 2 // hammingNorm e = w}) {x₁ y₁ y₂ : Fin n₀ → ZMod 2}
    (hsub₁ : x₁ - y₁ = e.1) (hdist : n₀ - w + 1 ≤
      hammingDist (restrictToBinarySupport e y₁) (restrictToBinarySupport e y₂)) :
    hammingDist x₁ y₂ < w := by
  let S : Finset (Fin n₀) := binarySupport e.1
  have hS_card : #S = w := e.2
  have hx₁ : x₁ = e.1 + y₁ := by rw [← hsub₁, sub_add_cancel]
  have hS_flip : S.filter (fun i ↦ x₁ i ≠ y₂ i) = S.filter (fun i ↦ y₁ i = y₂ i) := by
    ext i; simp only [Finset.mem_filter]; refine and_congr_right fun hi ↦ ?_
    rw [hx₁, Pi.add_apply]; exact zmod2_add_ne_zero_ne_iff (mem_binarySupport.mp hi)
  have hS_part : #(S.filter fun i ↦ y₁ i = y₂ i) + #(S.filter fun i ↦ y₁ i ≠ y₂ i) = w := by
    simpa [hS_card] using Finset.card_filter_add_card_filter_not (s := S) (fun i ↦ y₁ i = y₂ i)
  have hS_diff : #(S.filter fun i ↦ y₁ i ≠ y₂ i) =
      hammingDist (restrictToBinarySupport e y₁) (restrictToBinarySupport e y₂) :=
    (hammingDist_restrictToBinarySupport e y₁ y₂).symm
  have hcompl_le : #(Sᶜ.filter fun i ↦ x₁ i ≠ y₂ i) ≤ n₀ - w := by
    calc #(Sᶜ.filter fun i ↦ x₁ i ≠ y₂ i) ≤ #Sᶜ := Finset.card_filter_le _ _
      _ = n₀ - w := by rw [Finset.card_compl, Fintype.card_fin, hS_card]
  have htotal : hammingDist x₁ y₂ =
      #(S.filter fun i ↦ x₁ i ≠ y₂ i) + #(Sᶜ.filter fun i ↦ x₁ i ≠ y₂ i) := by
    change #(Finset.univ.filter fun i ↦ x₁ i ≠ y₂ i) = _
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter fun i ↦ x₁ i ≠ y₂ i) (fun i ↦ i ∈ S)
    have h1 : ((Finset.univ.filter fun i ↦ x₁ i ≠ y₂ i).filter fun i ↦ i ∈ S) =
        S.filter fun i ↦ x₁ i ≠ y₂ i := by ext i; simp [and_comm]
    have h2 : ((Finset.univ.filter fun i ↦ x₁ i ≠ y₂ i).filter fun i ↦ i ∉ S) =
        Sᶜ.filter fun i ↦ x₁ i ≠ y₂ i := by ext i; simp [and_comm]
    rw [h1, h2] at hsplit; exact hsplit.symm
  rw [hS_flip] at htotal; omega

/-- Difference vector $\mathbf{x} - \mathbf{y}$ of an arc of `uniformHammingDigraph n₀ 2 w` as an
element of `{e : Fin n₀ → ZMod 2 // hammingNorm e = w}`. -/
def arcDiffSubtype {n₀ w : ℕ} (a : (uniformHammingDigraph n₀ 2 w).arcSet) :
    {e : Fin n₀ → ZMod 2 // hammingNorm e = w} :=
  ⟨a.1.1 - a.1.2, by
    have h : hammingDist a.1.1 a.1.2 = w := a.2
    simpa only [hammingNorm, hammingDist, Pi.sub_apply, sub_ne_zero] using h⟩

/-- Combined arc coloring of `uniformHammingDigraph n₀ 2 w` defined by a family of
`e`-dependent sub-colorings `c_sub e : (Fin w → ZMod 2) → Fin (g e)` (Equation 5, Lemma 2). -/
def binaryMergedArcColoring {n₀ w : ℕ} {g : {e : Fin n₀ → ZMod 2 // hammingNorm e = w} → ℕ}
    (c_sub : ∀ e, (Fin w → ZMod 2) → Fin (g e)) (a : (uniformHammingDigraph n₀ 2 w).arcSet) :
    Σ e : {e : Fin n₀ → ZMod 2 // hammingNorm e = w}, Fin (g e) :=
  ⟨arcDiffSubtype a, c_sub (arcDiffSubtype a) (restrictToBinarySupport (arcDiffSubtype a) a.1.2)⟩

/-- Any `e`-dependent family of block partitions `c_sub e : (Fin w → ZMod 2) → Fin (g e)` whose
same-color pairs lie at Hamming distance at least `n₀ - w + 1` induces an injective arc coloring
`binaryMergedArcColoring c_sub` of `uniformHammingDigraph n₀ 2 w` (Equation 5, Lemma 2). -/
theorem isInjectiveArcColoring_binaryMergedArcColoring {n₀ w : ℕ}
    {g : {e : Fin n₀ → ZMod 2 // hammingNorm e = w} → ℕ}
    (c_sub : ∀ e, (Fin w → ZMod 2) → Fin (g e))
    (hmerge : ∀ e (t₁ t₂ : Fin w → ZMod 2),
      t₁ ≠ t₂ → c_sub e t₁ = c_sub e t₂ → n₀ - w + 1 ≤ hammingDist t₁ t₂) :
    IsInjectiveArcColoring (uniformHammingDigraph n₀ 2 w) (binaryMergedArcColoring c_sub) := by
  refine isInjectiveArcColoring_of_not_adj_cross isSymmetric_uniformHammingDigraph ?_
  have hhalf : ∀ ⦃a₁ a₂ : (uniformHammingDigraph n₀ 2 w).arcSet⦄,
      a₁ ≠ a₂ → binaryMergedArcColoring c_sub a₁ = binaryMergedArcColoring c_sub a₂ →
      ¬ (uniformHammingDigraph n₀ 2 w).Adj a₁.1.1 a₂.1.2 := by
    intro a₁ a₂ hne hcol
    have he_eq : arcDiffSubtype a₁ = arcDiffSubtype a₂ := congrArg Sigma.fst hcol
    have hd : a₁.1.1 - a₁.1.2 = a₂.1.1 - a₂.1.2 := congrArg Subtype.val he_eq
    have hsnd :
        (binaryMergedArcColoring c_sub a₁).2 ≍ (binaryMergedArcColoring c_sub a₂).2 :=
      (Sigma.ext_iff.mp hcol).2
    have hcongr : ∀ {e₁ e₂ : {e : Fin n₀ → ZMod 2 // hammingNorm e = w}}, e₁ = e₂ →
        c_sub e₂ (restrictToBinarySupport e₂ a₂.1.2) ≍
        c_sub e₁ (restrictToBinarySupport e₁ a₂.1.2) := by
      intro e₁ e₂ he; cases he; rfl
    have ht_eq : c_sub (arcDiffSubtype a₁) (restrictToBinarySupport (arcDiffSubtype a₁) a₁.1.2) =
        c_sub (arcDiffSubtype a₁) (restrictToBinarySupport (arcDiffSubtype a₁) a₂.1.2) :=
      eq_of_heq (hsnd.trans (hcongr he_eq))
    by_cases ht : restrictToBinarySupport (arcDiffSubtype a₁) a₁.1.2 =
        restrictToBinarySupport (arcDiffSubtype a₁) a₂.1.2
    · have hy_supp : ∀ i ∈ binarySupport (arcDiffSubtype a₁).1, a₁.1.2 i = a₂.1.2 i := by
        intro i hi; have hk := congrFun ht ((binarySupportEquiv (arcDiffSubtype a₁)).symm ⟨i, hi⟩)
        simpa [restrictToBinarySupport] using hk
      have hsub : binarySupport (arcDiffSubtype a₁).1 ⊆
          Finset.univ.filter (fun i ↦ a₁.1.1 i ≠ a₂.1.2 i) := by
        intro i hi; rw [Finset.mem_filter]
        have hi' : a₁.1.1 i - a₁.1.2 i ≠ 0 := (Finset.mem_filter.mp hi).2
        exact ⟨Finset.mem_univ i, by rwa [← hy_supp i hi, ← sub_ne_zero]⟩
      have hy_ne : a₁.1.2 ≠ a₂.1.2 := fun hyeq ↦ hne <| Subtype.ext <| Prod.ext
        (by calc a₁.1.1 = (a₁.1.1 - a₁.1.2) + a₁.1.2 := (sub_add_cancel _ _).symm
              _ = (a₂.1.1 - a₂.1.2) + a₂.1.2 := by rw [hd, hyeq]
              _ = a₂.1.1 := sub_add_cancel _ _) hyeq
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy_ne
      have hi₀_not : i₀ ∉ binarySupport (arcDiffSubtype a₁).1 := fun h ↦ hi₀ (hy_supp i₀ h)
      have hi₀_eq : a₁.1.1 i₀ = a₁.1.2 i₀ := by
        have h0 : ¬ (a₁.1.1 i₀ - a₁.1.2 i₀ ≠ 0) := fun h ↦
          hi₀_not (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, h⟩)
        exact sub_eq_zero.mp (not_not.mp h0)
      have hi₀_in : i₀ ∈ Finset.univ.filter (fun i ↦ a₁.1.1 i ≠ a₂.1.2 i) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀_eq ▸ hi₀⟩
      have hgt : w < hammingDist a₁.1.1 a₂.1.2 := by
        calc w = #(binarySupport (arcDiffSubtype a₁).1) := (arcDiffSubtype a₁).2.symm
          _ < hammingDist a₁.1.1 a₂.1.2 :=
            Finset.card_lt_card (Finset.ssubset_iff_of_subset hsub |>.mpr ⟨i₀, hi₀_in, hi₀_not⟩)
      exact ne_of_gt hgt
    · exact ne_of_lt
        (lemma2_hammingDist_lt_w_of_merged (arcDiffSubtype a₁) rfl (hmerge _ _ _ ht ht_eq))
  exact fun _ _ hne hcol ↦ ⟨hhalf hne hcol, hhalf (Ne.symm hne) hcol.symm⟩

/-- If every `c_sub e` is surjective, then `binaryMergedArcColoring c_sub` is surjective. -/
theorem surjective_binaryMergedArcColoring {n₀ w : ℕ}
    {g : {e : Fin n₀ → ZMod 2 // hammingNorm e = w} → ℕ}
    {c_sub : ∀ e, (Fin w → ZMod 2) → Fin (g e)} (hsurj : ∀ e, Function.Surjective (c_sub e)) :
    Function.Surjective (binaryMergedArcColoring c_sub) := by
  rintro ⟨e, k⟩; obtain ⟨t, rfl⟩ := hsurj e k
  let y : Fin n₀ → ZMod 2 := fun i ↦
    if hi : i ∈ binarySupport e.1 then t ((binarySupportEquiv e).symm ⟨i, hi⟩) else 0
  let x : Fin n₀ → ZMod 2 := e.1 + y
  have hsub : x - y = e.1 := add_sub_cancel_right e.1 y
  have hadj : (uniformHammingDigraph n₀ 2 w).Adj x y := by
    change hammingDist x y = w
    have hnorm : hammingDist x y = hammingNorm (x - y) := by
      simp only [hammingNorm, hammingDist, Pi.sub_apply, sub_ne_zero]
    rw [hnorm, hsub, e.2]
  have he : arcDiffSubtype ⟨(x, y), hadj⟩ = e := Subtype.ext hsub
  refine ⟨⟨(x, y), hadj⟩, Sigma.ext he ?_⟩
  have ht : restrictToBinarySupport (arcDiffSubtype ⟨(x, y), hadj⟩) y = t := by
    rw [he]; ext j; dsimp only [restrictToBinarySupport, y]; split_ifs with h
    · simp
    · exact (h (binarySupportEquiv e j).2).elim
  change c_sub (arcDiffSubtype ⟨(x, y), hadj⟩)
      (restrictToBinarySupport (arcDiffSubtype ⟨(x, y), hadj⟩) y) ≍ c_sub e t
  rw [ht]
  have hcast : ∀ {e₁ e₂ : {e : Fin n₀ → ZMod 2 // hammingNorm e = w}},
      e₁ = e₂ → c_sub e₁ t ≍ c_sub e₂ t := fun h ↦ by cases h; rfl
  exact hcast he

private theorem card_binary_sphere (w i : ℕ) (t : Fin w → ZMod 2) :
    #(Finset.univ.filter fun u : Fin w → ZMod 2 ↦ hammingDist u t = i) = Nat.choose w i := by
  have h := (isRegularOfDegree_uniformHammingDigraph w 2 i).inDegree_eq t
  rw [(uniformHammingDigraph w 2 i).inDegree_eq_card_filter] at h; simpa using h

/-- The number of weight-`w` binary vectors of length `n₀` is $\binom{n_0}{w}$. -/
theorem card_binaryWeightSubtype (n₀ w : ℕ) :
    Fintype.card {e : Fin n₀ → ZMod 2 // hammingNorm e = w} = Nat.choose n₀ w := by
  rw [Fintype.card_of_subtype (Finset.univ.filter fun e : Fin n₀ → ZMod 2 ↦ hammingNorm e = w)
    (fun _ ↦ by simp)]
  have h := card_binary_sphere n₀ w 0; simp_rw [hammingDist_zero_right] at h; exact h

/-- **Lemma 2 (lines 654–672, Equation 5)**: given an `e`-dependent family of colorings
`c_sub e : (Fin w → ZMod 2) → Fin (g e)` such that for each weight-`w` difference vector `e`,
any two distinct `t₁ ≠ t₂` with `c_sub e t₁ = c_sub e t₂` satisfy
`n₀ - w + 1 ≤ hammingDist t₁ t₂`, merging the blocks $\mathcal{E}_{\mathbf{e}, \mathbf{t}}$
yields an injective arc coloring of `uniformHammingDigraph n₀ 2 w` with `∑ e, g e` colors. -/
theorem lemma2_isInjectiveArcColoring_of_code_partition {n₀ w : ℕ}
    {g : {e : Fin n₀ → ZMod 2 // hammingNorm e = w} → ℕ}
    (c_sub : ∀ e, (Fin w → ZMod 2) → Fin (g e))
    (hmerge : ∀ e (t₁ t₂ : Fin w → ZMod 2),
      t₁ ≠ t₂ → c_sub e t₁ = c_sub e t₂ → n₀ - w + 1 ≤ hammingDist t₁ t₂) :
    digraphInjectiveChromaticIndex (uniformHammingDigraph n₀ 2 w) ≤ ∑ e, g e ∧
    ((∀ e, Function.Surjective (c_sub e)) →
      ∃ c : (uniformHammingDigraph n₀ 2 w).arcSet → Fin (∑ e, g e),
        Function.Surjective c ∧ IsInjectiveArcColoring (uniformHammingDigraph n₀ 2 w) c) := by
  have hcard : Fintype.card (Σ e : {e : Fin n₀ → ZMod 2 // hammingNorm e = w}, Fin (g e)) =
      ∑ e, g e := by
    rw [Fintype.card_sigma]; simp_rw [Fintype.card_fin]
  let eqv : (Σ e : {e : Fin n₀ → ZMod 2 // hammingNorm e = w}, Fin (g e)) ≃ Fin (∑ e, g e) :=
    (Fintype.equivFin _).trans (finCongr hcard)
  let c : (uniformHammingDigraph n₀ 2 w).arcSet → Fin (∑ e, g e) :=
    eqv ∘ binaryMergedArcColoring c_sub
  have hc_inj : IsInjectiveArcColoring (uniformHammingDigraph n₀ 2 w) c :=
    (isInjectiveArcColoring_binaryMergedArcColoring c_sub hmerge).comp eqv.injective
  refine ⟨digraphInjectiveChromaticIndex_le_of_exists c hc_inj, fun hsurj ↦ ?_⟩
  exact ⟨c, eqv.surjective.comp (surjective_binaryMergedArcColoring hsurj), hc_inj⟩

/-- Uniform (`e`-independent) specialization of `lemma2_isInjectiveArcColoring_of_code_partition`
for a single sub-coloring `c_sub : (Fin w → ZMod 2) → Fin g`, yielding
$\chi_i(\overline{D}) \le \binom{n_0}{w} g$ colors. -/
theorem lemma2_isInjectiveArcColoring_of_uniform_code_partition {n₀ w g : ℕ}
    (c_sub : (Fin w → ZMod 2) → Fin g)
    (hmerge : ∀ t₁ t₂ : Fin w → ZMod 2,
      t₁ ≠ t₂ → c_sub t₁ = c_sub t₂ → n₀ - w + 1 ≤ hammingDist t₁ t₂) :
    digraphInjectiveChromaticIndex (uniformHammingDigraph n₀ 2 w) ≤ Nat.choose n₀ w * g ∧
    (Function.Surjective c_sub →
      ∃ c : (uniformHammingDigraph n₀ 2 w).arcSet → Fin (Nat.choose n₀ w * g),
        Function.Surjective c ∧ IsInjectiveArcColoring (uniformHammingDigraph n₀ 2 w) c) := by
  have hsum : (∑ _e : {e : Fin n₀ → ZMod 2 // hammingNorm e = w}, g) = Nat.choose n₀ w * g := by
    rw [Finset.sum_const, Finset.card_univ, card_binaryWeightSubtype, smul_eq_mul]
  obtain ⟨hle, hsurj⟩ := lemma2_isInjectiveArcColoring_of_code_partition
    (g := fun _ ↦ g) (fun _ ↦ c_sub) (fun _ t₁ t₂ hne hcol ↦ hmerge t₁ t₂ hne hcol)
  rw [hsum] at hle hsurj
  exact ⟨hle, fun hs ↦ hsurj (fun _ ↦ hs)⟩

/-- Antipodal difference map $\mathbb{Z}_2^w \to \mathbb{Z}_2^{w-1}$ sending $t$ to
$(t_1 - t_0, \ldots, t_{w-1} - t_0)$, whose fibers are the antipodal pairs $\{t, t + \mathbf{1}\}$.
-/
def antipodalDiffMap (w : ℕ) (hw : 0 < w) (t : Fin w → ZMod 2) : Fin (w - 1) → ZMod 2 :=
  fun i ↦ t ⟨i.1 + 1, by omega⟩ - t ⟨0, hw⟩

private theorem surjective_antipodalDiffMap {w : ℕ} (hw : 0 < w) :
    Function.Surjective (antipodalDiffMap w hw) := by
  intro u; refine ⟨fun k ↦ if hk : k.1 = 0 then 0 else u ⟨k.1 - 1, by omega⟩, ?_⟩
  ext i; simp [antipodalDiffMap]

private theorem hammingDist_eq_w_of_antipodalDiffMap_eq {w : ℕ} (hw : 0 < w)
    {t₁ t₂ : Fin w → ZMod 2} (hne : t₁ ≠ t₂)
    (heq : antipodalDiffMap w hw t₁ = antipodalDiffMap w hw t₂) : hammingDist t₁ t₂ = w := by
  have hconst : ∀ k : Fin w, t₁ k - t₂ k = t₁ ⟨0, hw⟩ - t₂ ⟨0, hw⟩ := by
    intro ⟨k, hk⟩; rcases k with _ | i
    · rfl
    · have hi := congrFun heq ⟨i, by omega⟩
      dsimp only [antipodalDiffMap] at hi; linear_combination hi
  have h0_ne : t₁ ⟨0, hw⟩ ≠ t₂ ⟨0, hw⟩ := by
    intro h0; apply hne; ext k; have hk := hconst k; rw [h0, sub_self, sub_eq_zero] at hk; exact hk
  have hall : Finset.univ.filter (fun k : Fin w ↦ t₁ k ≠ t₂ k) = Finset.univ := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rw [← sub_ne_zero, hconst k, sub_ne_zero]; exact h0_ne
  change #(Finset.univ.filter fun k : Fin w ↦ t₁ k ≠ t₂ k) = w
  rw [hall, Finset.card_univ, Fintype.card_fin]

/-- **Theorem 3, Case 1 ($n_0 = 2w - 1$, lines 677–701)**: when $n_0 = 2w - 1$ and $0 < w$,
pairing antipodal vectors $\{t, t + \mathbf{1}\} \subseteq \mathbb{Z}_2^w$ yields
$\chi_i(\overline{D}) \le \binom{n_0}{w} 2^{w-1}$ and a surjective injective arc coloring of
`uniformHammingDigraph n₀ 2 w` onto `Fin (Nat.choose n₀ w * 2 ^ (w - 1))`. -/
theorem theorem3_injectiveChromaticIndex_binary_eq {n₀ w : ℕ} (hw : 0 < w) (hn : n₀ = 2 * w - 1) :
    digraphInjectiveChromaticIndex (uniformHammingDigraph n₀ 2 w) ≤
      Nat.choose n₀ w * 2 ^ (w - 1) ∧
    ∃ c : (uniformHammingDigraph n₀ 2 w).arcSet → Fin (Nat.choose n₀ w * 2 ^ (w - 1)),
      Function.Surjective c ∧ IsInjectiveArcColoring (uniformHammingDigraph n₀ 2 w) c := by
  have hcard : Fintype.card (Fin (w - 1) → ZMod 2) = 2 ^ (w - 1) := by simp
  let eqv : (Fin (w - 1) → ZMod 2) ≃ Fin (2 ^ (w - 1)) :=
    (Fintype.equivFin _).trans (finCongr hcard)
  let c_sub : (Fin w → ZMod 2) → Fin (2 ^ (w - 1)) := eqv ∘ antipodalDiffMap w hw
  have hmerge : ∀ t₁ t₂ : Fin w → ZMod 2,
      t₁ ≠ t₂ → c_sub t₁ = c_sub t₂ → n₀ - w + 1 ≤ hammingDist t₁ t₂ := by
    intro t₁ t₂ hne hcol
    rw [hammingDist_eq_w_of_antipodalDiffMap_eq hw hne (eqv.injective hcol)]; omega
  obtain ⟨hle, hsurj⟩ := lemma2_isInjectiveArcColoring_of_uniform_code_partition c_sub hmerge
  exact ⟨hle, hsurj (eqv.surjective.comp (surjective_antipodalDiffMap hw))⟩

/-- Auxiliary simple graph on $\mathbb{Z}_2^w$ whose edges connect distinct binary vectors at
Hamming distance at most $d$ (proof of Theorem 3, lines 702–705). -/
def binaryHammingBallGraph (w d : ℕ) : SimpleGraph (Fin w → ZMod 2) where
  Adj t₁ t₂ := t₁ ≠ t₂ ∧ hammingDist t₁ t₂ ≤ d
  symm := ⟨fun _ _ ⟨hne, hle⟩ ↦ ⟨hne.symm, by rwa [hammingDist_comm]⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

instance instDecidableRelBinaryHammingBallGraph (w d : ℕ) :
    DecidableRel (binaryHammingBallGraph w d).Adj :=
  fun t₁ t₂ ↦ inferInstanceAs (Decidable (t₁ ≠ t₂ ∧ hammingDist t₁ t₂ ≤ d))

/-- The auxiliary graph `binaryHammingBallGraph w d` is regular of degree
$\sum_{i=1}^{d} \binom{w}{i}$ (proof of Theorem 3, line 704). -/
theorem isRegularOfDegree_binaryHammingBallGraph (w d : ℕ) :
    (binaryHammingBallGraph w d).IsRegularOfDegree (∑ i ∈ Finset.Icc 1 d, Nat.choose w i) := by
  intro t; rw [← (binaryHammingBallGraph w d).card_neighborFinset_eq_degree]
  have hnb : (binaryHammingBallGraph w d).neighborFinset t =
      Finset.univ.filter (fun u : Fin w → ZMod 2 ↦ hammingDist u t ∈ Finset.Icc 1 d) := by
    ext u; rw [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_Icc]
    change (t ≠ u ∧ hammingDist t u ≤ d) ↔
      u ∈ Finset.univ ∧ (1 ≤ hammingDist u t ∧ hammingDist u t ≤ d)
    rw [and_iff_right (Finset.mem_univ u), hammingDist_comm t u]
    exact ⟨fun ⟨hne, hle⟩ ↦ ⟨Nat.succ_le_of_lt (hammingDist_pos.mpr hne.symm), hle⟩,
      fun ⟨hpos, hle⟩ ↦ ⟨(hammingDist_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hpos)).symm, hle⟩⟩
  rw [hnb, Finset.card_eq_sum_card_fiberwise
    (s := Finset.univ.filter fun u : Fin w → ZMod 2 ↦ hammingDist u t ∈ Finset.Icc 1 d)
    (f := fun u : Fin w → ZMod 2 ↦ hammingDist u t)
    (t := Finset.Icc 1 d) (fun _ hu ↦ (Finset.mem_filter.mp hu).2)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hfib : ((Finset.univ.filter fun u : Fin w → ZMod 2 ↦
        hammingDist u t ∈ Finset.Icc 1 d).filter fun u ↦ hammingDist u t = i) =
      Finset.univ.filter fun u : Fin w → ZMod 2 ↦ hammingDist u t = i := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    intro h; rwa [h]
  rw [hfib, card_binary_sphere]

private theorem one_add_sum_choose_le_two_pow (w d : ℕ) (hd : d ≤ w) :
    1 + ∑ i ∈ Finset.Icc 1 d, Nat.choose w i ≤ 2 ^ w := by
  have h0 : (0 : ℕ) ∉ Finset.Icc 1 d := by simp
  have hsub : insert 0 (Finset.Icc 1 d) ⊆ Finset.range (w + 1) := by
    intro i hi; rw [Finset.mem_range]; rcases Finset.mem_insert.mp hi with rfl | hi'
    · omega
    · have := (Finset.mem_Icc.mp hi').2; omega
  calc 1 + ∑ i ∈ Finset.Icc 1 d, Nat.choose w i
      = Nat.choose w 0 + ∑ i ∈ Finset.Icc 1 d, Nat.choose w i := by simp
    _ = ∑ i ∈ insert 0 (Finset.Icc 1 d), Nat.choose w i := (Finset.sum_insert h0).symm
    _ ≤ ∑ i ∈ Finset.range (w + 1), Nat.choose w i :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ Nat.zero_le _)
    _ = 2 ^ w := Nat.sum_range_choose w

/-- **Theorem 3, Case 2 ($n_0 < 2w - 1$, lines 677–684, 702–707)**: when $n_0 < 2w - 1$,
greedy degeneracy coloring of `binaryHammingBallGraph w (n₀ - w)` combined with Lemma 2 yields
$\chi_i(\overline{D}) \le \binom{n_0}{w} (1 + \sum_{i=1}^{n_0 - w} \binom{w}{i})$ and a
surjective injective arc coloring of `uniformHammingDigraph n₀ 2 w` onto
`Fin (Nat.choose n₀ w * (1 + ∑ i ∈ Finset.Icc 1 (n₀ - w), Nat.choose w i))`. -/
theorem theorem3_injectiveChromaticIndex_binary_lt {n₀ w : ℕ} (hn : n₀ < 2 * w - 1) :
    digraphInjectiveChromaticIndex (uniformHammingDigraph n₀ 2 w) ≤
      Nat.choose n₀ w * (1 + ∑ i ∈ Finset.Icc 1 (n₀ - w), Nat.choose w i) ∧
    ∃ c : (uniformHammingDigraph n₀ 2 w).arcSet →
        Fin (Nat.choose n₀ w * (1 + ∑ i ∈ Finset.Icc 1 (n₀ - w), Nat.choose w i)),
      Function.Surjective c ∧ IsInjectiveArcColoring (uniformHammingDigraph n₀ 2 w) c := by
  let deg := ∑ i ∈ Finset.Icc 1 (n₀ - w), Nat.choose w i
  let G := binaryHammingBallGraph w (n₀ - w)
  have hreg : G.IsRegularOfDegree deg := isRegularOfDegree_binaryHammingBallGraph w (n₀ - w)
  have hmax : G.maxDegree ≤ deg := G.maxDegree_le_of_forall_degree_le deg fun v ↦ (hreg v).le
  have hcolG : G.Colorable (1 + deg) := by
    rw [add_comm 1 deg]; exact (G.isSubgraphDegenerate_maxDegree.mono hmax).colorable_of_finite
  obtain ⟨C⟩ := hcolG
  have hcard_le : Fintype.card (Fin (1 + deg)) ≤ Fintype.card (Fin w → ZMod 2) := by
    simp only [Fintype.card_fin, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ]
    exact one_add_sum_choose_le_two_pow w (n₀ - w) (by omega)
  obtain ⟨c_sub, hsurj_sub, href⟩ := exists_surjective_refinement C hcard_le
  have hmerge : ∀ t₁ t₂ : Fin w → ZMod 2,
      t₁ ≠ t₂ → c_sub t₁ = c_sub t₂ → n₀ - w + 1 ≤ hammingDist t₁ t₂ := by
    intro t₁ t₂ hne hcol
    have hnot_le : ¬ hammingDist t₁ t₂ ≤ n₀ - w := fun hle ↦ C.valid ⟨hne, hle⟩ (href t₁ t₂ hcol)
    omega
  obtain ⟨hle, hsurj⟩ := lemma2_isInjectiveArcColoring_of_uniform_code_partition c_sub hmerge
  exact ⟨hle, hsurj hsurj_sub⟩

/-- **Theorem 3 (Combined piecewise bound, lines 677–684)**: for the binary Hamming digraph
`uniformHammingDigraph n₀ 2 w` with $0 < w$ and $n_0 \le 2w - 1$,
$\chi_i(\overline{D}) \le \binom{n_0}{w} 2^{w-1}$ if $n_0 = 2w - 1$, and
$\chi_i(\overline{D}) \le \binom{n_0}{w} (1 + \sum_{i=1}^{n_0 - w} \binom{w}{i})$ if
$n_0 < 2w - 1$. -/
theorem theorem3_injectiveChromaticIndex_binary_le {n₀ w : ℕ} (hw : 0 < w) (hn : n₀ ≤ 2 * w - 1) :
    digraphInjectiveChromaticIndex (uniformHammingDigraph n₀ 2 w) ≤
      if n₀ = 2 * w - 1 then Nat.choose n₀ w * 2 ^ (w - 1)
      else Nat.choose n₀ w * (1 + ∑ i ∈ Finset.Icc 1 (n₀ - w), Nat.choose w i) := by
  split_ifs with heq
  · exact (theorem3_injectiveChromaticIndex_binary_eq hw heq).1
  · exact (theorem3_injectiveChromaticIndex_binary_lt (lt_of_le_of_ne hn heq)).1

end MixedHammingDigraph

end Papers.arxiv_2207_09690
