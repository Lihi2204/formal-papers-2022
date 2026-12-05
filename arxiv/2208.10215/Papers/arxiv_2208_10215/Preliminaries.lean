module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neethu P. K., Ullas Chandran S. V.,
   Julliano R. Nascimento, "On the monophonic convexity in complementary prisms",
   arXiv:2208.10215 (v1), https://arxiv.org/abs/2208.10215. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphConvexity.ChordalPaths
public import PaperLib.Combinatorics.GraphConvexity.MonophonicParameters
public import PaperLib.Combinatorics.SimpleGraph.ComplementaryPrism

import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Preliminaries on Monophonic Intervals and Complementary Prisms

This module formalizes Section 2 of *On the monophonic convexity in
complementary prisms* (`arXiv:2208.10215v1`) by Neethu P. K., Ullas Chandran S. V., and
Julliano R. Nascimento under standard Lean axioms, together with shared vertex-projection and
induced-path helpers on `SimpleGraph.complementaryPrism`.

## Main declarations

- `Papers.arxiv_2208_10215.leftSet`, `Papers.arxiv_2208_10215.rightSet`: the `G`-copy and
  `Gᶜ`-copy vertex projections of a subset `S : Set (V ⊕ V)`.
- `Papers.arxiv_2208_10215.isInducedPath_complementaryPrism_three_inr`,
  `Papers.arxiv_2208_10215.isInducedPath_complementaryPrism_inl_inr_inr`,
  `Papers.arxiv_2208_10215.isInducedPath_complementaryPrism_inl_inr_inr_inl`,
  `Papers.arxiv_2208_10215.isInducedPath_complementaryPrism_append_inr_inr_inl`: reusable
  induced-path builders in `G.complementaryPrism`.
- `Papers.arxiv_2208_10215.simplicial_monophonicConvexityNum`,
  `Papers.arxiv_2208_10215.simplicial_mem_of_isMonophonicSet`,
  `Papers.arxiv_2208_10215.simplicial_mem_of_isMonophonicHullSet`,
  `Papers.arxiv_2208_10215.monophonicHullNum_le_min`: foundational monophonic convexity
  identities and bounds of Dourado, Protti, and Szwarcfiter (2010) recalled in Section 2.
- `Papers.arxiv_2208_10215.monophonic_p4_subset_monophonicInterval`: an induced `P₄` in `G` and
  its partner `P₄` in `Gᶜ` lie in the monophonic interval between its endpoints in
  `G.complementaryPrism`.

## Source correspondence

- `main.tex` (`arXiv:2208.10215v1`,
  Section `\label{sec:preliminary}`):
  - `\label{rmk:simplicial_convexity}`:
    `Papers.arxiv_2208_10215.simplicial_monophonicConvexityNum`
  - `\label{rmk:simplicial}`: `Papers.arxiv_2208_10215.simplicial_mem_of_isMonophonicSet`,
    `Papers.arxiv_2208_10215.simplicial_mem_of_isMonophonicHullSet`
  - `\label{rmk:hm_bound}`: `Papers.arxiv_2208_10215.monophonicHullNum_le_min`
  - `\label{prop:monophonic_p4}`:
    `Papers.arxiv_2208_10215.monophonic_p4_subset_monophonicInterval`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_10215

open SimpleGraph

section VertexProjections

variable {V : Type*}

/-- The projection `S_G = {v : V | .inl v ∈ S}` of `S : Set (V ⊕ V)` onto the `G`-copy of
`G.complementaryPrism`. -/
def leftSet (S : Set (V ⊕ V)) : Set V :=
  Sum.inl ⁻¹' S

/-- Definitional equality for `leftSet`. -/
theorem leftSet_def (S : Set (V ⊕ V)) : leftSet S = Sum.inl ⁻¹' S :=
  rfl

@[simp, grind =]
theorem mem_leftSet_iff {S : Set (V ⊕ V)} {v : V} : v ∈ leftSet S ↔ .inl v ∈ S :=
  Iff.rfl

/-- The projection `S_{\overline{G}} = {v : V | .inr v ∈ S}` of `S : Set (V ⊕ V)` onto the `Gᶜ`-copy
of `G.complementaryPrism`. -/
def rightSet (S : Set (V ⊕ V)) : Set V :=
  Sum.inr ⁻¹' S

/-- Definitional equality for `rightSet`. -/
theorem rightSet_def (S : Set (V ⊕ V)) : rightSet S = Sum.inr ⁻¹' S :=
  rfl

@[simp, grind =]
theorem mem_rightSet_iff {S : Set (V ⊕ V)} {v : V} : v ∈ rightSet S ↔ .inr v ∈ S :=
  Iff.rfl

/-- Every set `S : Set (V ⊕ V)` decomposes as the disjoint union of the embedded images of
`leftSet S` and `rightSet S`. -/
theorem image_inl_leftSet_union_image_inr_rightSet (S : Set (V ⊕ V)) :
    (Sum.inl '' leftSet S) ∪ (Sum.inr '' rightSet S) = S := by
  ext x
  cases x <;> simp

/-- For a finite vertex type `V`, the cardinality of `S : Finset (V ⊕ V)` equals the sum of the
`Set.ncard` cardinalities of `leftSet (S : Set (V ⊕ V))` and `rightSet (S : Set (V ⊕ V))`. -/
theorem finset_card_eq_ncard_leftSet_add_ncard_rightSet [Finite V] (S : Finset (V ⊕ V)) :
    S.card = (leftSet (S : Set (V ⊕ V))).ncard + (rightSet (S : Set (V ⊕ V))).ncard := by
  have hdisj : Disjoint (Sum.inl '' leftSet (S : Set (V ⊕ V)))
      (Sum.inr '' rightSet (S : Set (V ⊕ V))) :=
    Set.disjoint_left.mpr fun _ ⟨a, _, h1⟩ ⟨b, _, h2⟩ ↦ Sum.inl_ne_inr (h1.trans h2.symm)
  have hunion := image_inl_leftSet_union_image_inr_rightSet (S : Set (V ⊕ V))
  have hcard : (S : Set (V ⊕ V)).ncard = S.card := Set.ncard_coe_finset S
  rw [← hcard]
  conv_lhs => rw [← hunion]
  rw [Set.ncard_union_eq hdisj,
    Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective]

end VertexProjections

section InducedPathBuilders

variable {V : Type*} {G : SimpleGraph V}

/-- Three vertices `u, w, v` with `G.Adj u v` and `w` distinct from and non-adjacent to both `u`
and `v` yield an induced two-edge path `.inr u — .inr w — .inr v` in `G.complementaryPrism`. -/
theorem isInducedPath_complementaryPrism_three_inr {u w v : V}
    (huv : G.Adj u v) (huw_ne : u ≠ w) (hvw_ne : v ≠ w)
    (huw : ¬ G.Adj u w) (hvw : ¬ G.Adj v w) :
    (Walk.cons (by simp [huw_ne, huw] : G.complementaryPrism.Adj (.inr u) (.inr w))
      (Walk.cons (by
          rw [complementaryPrism_adj_inr, compl_adj]
          exact ⟨hvw_ne.symm, fun h ↦ hvw h.symm⟩ :
        G.complementaryPrism.Adj (.inr w) (.inr v)) .nil)).IsInducedPath := by
  rw [Walk.isInducedPath_cons_cons_nil_iff, complementaryPrism_adj_inr, compl_adj]
  simp [huv.ne, huv]

/-- If `G.Adj u w`, `w ≠ v`, and `¬ G.Adj w v`, then `u — w — \overline{w} — \overline{v}` is an
induced path in `G.complementaryPrism`. -/
theorem isInducedPath_complementaryPrism_inl_inr_inr {u w v : V}
    (huw : G.Adj u w) (hwv_ne : w ≠ v) (hwv : ¬ G.Adj w v) :
    (Walk.cons (by simp [huw] : G.complementaryPrism.Adj (.inl u) (.inl w))
      (Walk.cons (by simp : G.complementaryPrism.Adj (.inl w) (.inr w))
        (Walk.cons (by simp [hwv_ne, hwv] :
          G.complementaryPrism.Adj (.inr w) (.inr v)) .nil))).IsInducedPath := by
  have huw_ne : u ≠ w := huw.ne
  have huv_ne : u ≠ v := fun h ↦ hwv (h ▸ huw.symm)
  rw [Walk.isInducedPath_iff_getVert]
  refine ⟨fun i j hij ↦ ?_, fun i j hi hj hadj ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all [hwv_ne.symm]
  · simp only [Walk.length_cons, Walk.length_nil] at hi hj
    interval_cases i <;> interval_cases j <;> simp_all [hwv_ne.symm]

/-- If `G.Adj u w`, `w ≠ v`, `¬ G.Adj w v`, `u ≠ v`, and `¬ G.Adj u v`, then
`u — w — \overline{w} — \overline{v} — v` is an induced path in `G.complementaryPrism`. -/
theorem isInducedPath_complementaryPrism_inl_inr_inr_inl {u w v : V}
    (huw : G.Adj u w) (hwv_ne : w ≠ v) (hwv : ¬ G.Adj w v) (huv_ne : u ≠ v) (huv : ¬ G.Adj u v) :
    (Walk.cons (by simp [huw] : G.complementaryPrism.Adj (.inl u) (.inl w))
      (Walk.cons (by simp : G.complementaryPrism.Adj (.inl w) (.inr w))
        (Walk.cons (by simp [hwv_ne, hwv] : G.complementaryPrism.Adj (.inr w) (.inr v))
          (Walk.cons (by simp :
            G.complementaryPrism.Adj (.inr v) (.inl v)) .nil)))).IsInducedPath := by
  have huw_ne : u ≠ w := huw.ne
  rw [Walk.isInducedPath_iff_getVert]
  refine ⟨fun i j hij ↦ ?_, fun i j hi hj hadj ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all [hwv_ne.symm, huv_ne.symm]
  · simp only [Walk.length_cons, Walk.length_nil] at hi hj
    interval_cases i <;> interval_cases j <;>
      simp_all [hwv_ne.symm, huv_ne.symm, G.adj_comm]

/-- Extending an induced path `p : G.Walk u z` by `z — \overline{z} — \overline{w} — w` yields an
induced path in `G.complementaryPrism` whenever `w` is distinct from and non-adjacent to every
vertex of `p`. -/
theorem isInducedPath_complementaryPrism_append_inr_inr_inl {u z w : V}
    {p : G.Walk u z} (hp : p.IsInducedPath) (hzw_ne : z ≠ w) (hzw : ¬ G.Adj z w)
    (hw_not_mem : ∀ x ∈ p.support, x ≠ w) (hw_no_adj : ∀ x ∈ p.support, ¬ G.Adj x w) :
    ((p.map G.complementaryPrismInl.toHom).append
      (Walk.cons (by simp : G.complementaryPrism.Adj (.inl z) (.inr z))
        (Walk.cons (by simp [hzw_ne, hzw] : G.complementaryPrism.Adj (.inr z) (.inr w))
          (Walk.cons (by simp :
            G.complementaryPrism.Adj (.inr w) (.inl w)) .nil)))).IsInducedPath := by
  have hp_left : (p.map G.complementaryPrismInl.toHom).IsInducedPath :=
    hp.map_embedding G.complementaryPrismInl
  let tail : G.complementaryPrism.Walk (.inl z) (.inl w) :=
    Walk.cons (by simp : G.complementaryPrism.Adj (.inl z) (.inr z))
      (Walk.cons (by simp [hzw_ne, hzw] : G.complementaryPrism.Adj (.inr z) (.inr w))
        (Walk.cons (by simp : G.complementaryPrism.Adj (.inr w) (.inl w)) .nil))
  have htail : tail.IsInducedPath := by
    rw [Walk.isInducedPath_iff_getVert]
    refine ⟨fun i j hij ↦ ?_, fun i j hi hj hadj ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp_all [tail, hzw_ne.symm]
    · simp only [tail, Walk.length_cons, Walk.length_nil] at hi hj
      interval_cases i <;> interval_cases j <;> simp_all [tail, hzw_ne.symm, G.adj_comm]
  refine hp_left.append htail ?_ ?_
  · intro x hx y hy hxy
    subst hxy
    rw [Walk.support_map, List.mem_map] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    have hy' : G.complementaryPrismInl.toHom a ∈ [.inl z, .inr z, .inr w, .inl w] := hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy'
    rcases hy' with h | h | h | h
    · exact congrArg _ (Sum.inl.inj h)
    · cases h
    · cases h
    · injection h with haw
      exact (hw_not_mem a ha haw).elim
  · intro x hx hxz y hy hyz hadj
    rw [Walk.support_map, List.mem_map] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    change Sum.inl a ≠ Sum.inl z at hxz
    have hy' : y ∈ [.inl z, .inr z, .inr w, .inl w] := hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy'
    rcases hy' with rfl | rfl | rfl | rfl
    · exact hyz rfl
    · change G.complementaryPrism.Adj (.inl a) (.inr z) at hadj
      rw [complementaryPrism_adj_inl_inr] at hadj
      exact hxz (congrArg Sum.inl hadj)
    · change G.complementaryPrism.Adj (.inl a) (.inr w) at hadj
      rw [complementaryPrism_adj_inl_inr] at hadj
      exact hw_not_mem a ha hadj
    · change G.complementaryPrism.Adj (.inl a) (.inl w) at hadj
      rw [complementaryPrism_adj_inl] at hadj
      exact hw_no_adj a ha hadj

end InducedPathBuilders

section DouradoRemarks

variable {V : Type*} {G : SimpleGraph V}

/-- Every finite graph `G` possessing a simplicial vertex `v` satisfies
`G.monophonicConvexityNum = Nat.card V - 1`. -/
theorem simplicial_monophonicConvexityNum [Finite V] {v : V} (hv : G.IsSimplicial v) :
    G.monophonicConvexityNum = Nat.card V - 1 :=
  hv.monophonicConvexityNum_eq

/-- Every monophonic set of `G` contains all simplicial vertices of `G`. -/
theorem simplicial_mem_of_isMonophonicSet {S : Set V} (hS : G.IsMonophonicSet S)
    {v : V} (hv : G.IsSimplicial v) : v ∈ S :=
  hS.mem_of_isSimplicial hv

/-- Every monophonic hull set of `G` contains all simplicial vertices of `G`. -/
theorem simplicial_mem_of_isMonophonicHullSet {S : Set V} (hS : G.IsMonophonicHullSet S)
    {v : V} (hv : G.IsSimplicial v) : v ∈ S :=
  hS.mem_of_isSimplicial hv

/-- For every finite simple graph `G`, `h_m(G) ≤ min(m(G), c_m(G) + 1)`. -/
theorem monophonicHullNum_le_min [Finite V] (G : SimpleGraph V) :
    G.monophonicHullNum ≤ min G.monophonicNum (G.monophonicConvexityNum + 1) :=
  le_min G.monophonicHullNum_le_monophonicNum G.monophonicHullNum_le_monophonicConvexityNum_add_one

end DouradoRemarks

section Proposition24

variable {V : Type*} {G : SimpleGraph V}

/-- If `p : G.Walk u₁ u₄` is an induced path of length `3` in `G` (`u₁ — u₂ — u₃ — u₄`), then
every vertex `v ∈ p.support` and its partner `Sum.inr v` belong to
`G.complementaryPrism.monophonicInterval (.inl u₁) (.inl u₄)`. -/
theorem monophonic_p4_subset_monophonicInterval {u₁ u₄ : V} {p : G.Walk u₁ u₄}
    (hp : p.IsInducedPath) (hlen : p.length = 3) :
    (Sum.inl '' ({v : V | v ∈ p.support})) ∪ (Sum.inr '' ({v : V | v ∈ p.support})) ⊆
      G.complementaryPrism.monophonicInterval (.inl u₁) (.inl u₄) := by
  let u₂ := p.getVert 1
  let u₃ := p.getVert 2
  have hu₀ : p.getVert 0 = u₁ := p.getVert_zero
  have hu₃ : p.getVert 3 = u₄ := hlen ▸ p.getVert_length
  have hadj₁₂ : G.Adj u₁ u₂ := hu₀ ▸ p.adj_getVert_succ (by omega : 0 < p.length)
  have hadj₂₃ : G.Adj u₂ u₃ := p.adj_getVert_succ (by omega : 1 < p.length)
  have hadj₃₄ : G.Adj u₃ u₄ := hu₃ ▸ p.adj_getVert_succ (by omega : 2 < p.length)
  have hnadj₁₃ : ¬ G.Adj u₁ u₃ := by
    intro h
    have h' : G.Adj (p.getVert 0) (p.getVert 2) := hu₀.symm ▸ h
    rcases (hp.adj_getVert_iff (by omega) (by omega)).mp h' with h1 | h2 <;> omega
  have hnadj₁₄ : ¬ G.Adj u₁ u₄ := by
    intro h
    have h' : G.Adj (p.getVert 0) (p.getVert 3) := hu₀.symm ▸ hu₃.symm ▸ h
    rcases (hp.adj_getVert_iff (by omega) (by omega)).mp h' with h1 | h2 <;> omega
  have hnadj₂₄ : ¬ G.Adj u₂ u₄ := by
    intro h
    have h' : G.Adj (p.getVert 1) (p.getVert 3) := hu₃.symm ▸ h
    rcases (hp.adj_getVert_iff (by omega) (by omega)).mp h' with h1 | h2 <;> omega
  have hne₁₃ : u₁ ≠ u₃ := by
    intro h
    have := hp.isPath.getVert_injOn
      (by rw [Set.mem_ofPred_eq]; omega) (by rw [Set.mem_ofPred_eq]; omega) (hu₀.trans h)
    omega
  have hne₁₄ : u₁ ≠ u₄ := by
    intro h
    have := hp.isPath.getVert_injOn
      (by rw [Set.mem_ofPred_eq]; omega) (by rw [Set.mem_ofPred_eq]; omega)
      (hu₀.trans (h.trans hu₃.symm))
    omega
  have hne₂₄ : u₂ ≠ u₄ := by
    intro h
    have := hp.isPath.getVert_injOn
      (by rw [Set.mem_ofPred_eq]; omega) (by rw [Set.mem_ofPred_eq]; omega) (h.trans hu₃.symm)
    omega
  let q₁ : G.complementaryPrism.Walk (.inl u₁) (.inl u₄) :=
    Walk.cons (by simp [hadj₁₂] : G.complementaryPrism.Adj (.inl u₁) (.inl u₂))
      (Walk.cons (by simp : G.complementaryPrism.Adj (.inl u₂) (.inr u₂))
        (Walk.cons (by simp [hne₂₄, hnadj₂₄] : G.complementaryPrism.Adj (.inr u₂) (.inr u₄))
          (Walk.cons (by simp : G.complementaryPrism.Adj (.inr u₄) (.inl u₄)) .nil)))
  have hq₁ : q₁.IsInducedPath :=
    isInducedPath_complementaryPrism_inl_inr_inr_inl hadj₁₂ hne₂₄ hnadj₂₄ hne₁₄ hnadj₁₄
  let q₂ : G.complementaryPrism.Walk (.inl u₁) (.inl u₄) :=
    Walk.cons (by simp : G.complementaryPrism.Adj (.inl u₁) (.inr u₁))
      (Walk.cons (by simp [hne₁₃, hnadj₁₃] : G.complementaryPrism.Adj (.inr u₁) (.inr u₃))
        (Walk.cons (by simp : G.complementaryPrism.Adj (.inr u₃) (.inl u₃))
          (Walk.cons (by simp [hadj₃₄] : G.complementaryPrism.Adj (.inl u₃) (.inl u₄)) .nil)))
  have hq₂ : q₂.IsInducedPath := by
    have hq₂_rev : q₂.reverse.IsInducedPath :=
      isInducedPath_complementaryPrism_inl_inr_inr_inl hadj₃₄.symm hne₁₃.symm
        (fun h ↦ hnadj₁₃ h.symm) hne₁₄.symm (fun h ↦ hnadj₁₄ h.symm)
    exact (Walk.isInducedPath_reverse_iff q₂).mp hq₂_rev
  intro x hx
  have hsupp : ∀ v ∈ p.support, v = u₁ ∨ v = u₂ ∨ v = u₃ ∨ v = u₄ := by
    intro v hv
    obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hv
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hi' with rfl | rfl | rfl | rfl
    · exact Or.inl hu₀
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr hu₃))
  rcases hx with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
  · rcases hsupp v hv with rfl | rfl | rfl | rfl
    · exact mem_monophonicInterval_iff.mpr ⟨q₁, hq₁, by simp [q₁]⟩
    · exact mem_monophonicInterval_iff.mpr ⟨q₁, hq₁, by simp [q₁]⟩
    · exact mem_monophonicInterval_iff.mpr ⟨q₂, hq₂, by simp [q₂]⟩
    · exact mem_monophonicInterval_iff.mpr ⟨q₁, hq₁, by simp [q₁]⟩
  · rcases hsupp v hv with rfl | rfl | rfl | rfl
    · exact mem_monophonicInterval_iff.mpr ⟨q₂, hq₂, by simp [q₂]⟩
    · exact mem_monophonicInterval_iff.mpr ⟨q₁, hq₁, by simp [q₁]⟩
    · exact mem_monophonicInterval_iff.mpr ⟨q₂, hq₂, by simp [q₂]⟩
    · exact mem_monophonicInterval_iff.mpr ⟨q₁, hq₁, by simp [q₁]⟩

end Proposition24

end Papers.arxiv_2208_10215
