/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Scott, Paul Seymour, "Polynomial
   bounds for chromatic number. V. Excluding a tree of radius two and a complete multipartite
   graph", arXiv:2202.05557v1, https://arxiv.org/abs/2202.05557v1, DOI:
   https://doi.org/10.1016/j.jctb.2023.10.004. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_05557.Defs
public import Papers.arxiv_2202_05557.PinkVerts
public import Papers.arxiv_2202_05557.BicliqueFree
import Papers.arxiv_2202_05557.RamseyBound
import Mathlib.Algebra.Order.Chebyshev

/-!
# Stable Cores and Colour-Dense Subsets (`arXiv:2202.05557v1`)

This module formalizes the stable-core extraction theorem and the colour-dense
subset theorem from Alex Scott and Paul Seymour, *Polynomial bounds for
chromatic number. V. Excluding a tree of radius two and a complete multipartite graph*
(`arXiv:2202.05557v1`, `main.tex`). All proofs rely exclusively on
standard Lean axioms.

## Main declarations

- **Stable-core extraction**:
  `core`, `core_chromaticNumber`, `core_in_subset`.
- **Colour-dense subsets**:
  `colourdense_tight` (with factor `w ^ (2 * s - 1)`, also used to prove
  verbatim), `colourdense`, and `colourdense_chromaticNumber`.

## Source correspondence

Corresponds to `main.tex`:
-  (lines 466–480): `core`, `core_chromaticNumber`, `core_in_subset`.
-  (lines 482–520): `colourdense`, `colourdense_chromaticNumber`, and the
  sharper variant `colourdense_tight`.

## Formalization notes

In the proof of , the source text invokes  with parameter
`k = s` and then applies , which requires `s ^ (2 * d + 2)` pairwise disjoint
subsets rather than `s` (see `Papers/arxiv_2202_05557/README.md`). Despite that proof gap, the
stated theorem bound of  (and even the tighter `w ^ (2 * s - 1)` form
`colourdense_tight`, without assuming a non-neighbor in `C.verts`) holds unconditionally: we prove
it by combining the tightened pink-vertices lemma (`pinkverts_tight`), `s * (s - 2)` steps of
chromatic peeling on the first `s - 2` pools, and a Ramsey-supersaturation / core-packing argument
on the final two pools.
-/

public section

namespace Papers.arxiv_2202_05557

open scoped SimpleGraph

/-! ### 1. Stable Cores -/

section Core

private lemma completeEquipartiteNum_two_lt_of_part {V : Type*} [Finite V] {G : SimpleGraph V}
    {d T t : ℕ} (hd : 2 ≤ d) (ht1 : 1 ≤ t) (htT : t ≤ T)
    (ht : completeEquipartiteNum G (d + 1) < t)
    {C₀ : G.CompleteEquipartiteSubgraph d T} {A : Finset V} (hA : A ∈ C₀.parts) :
    completeEquipartiteNum (G.induce (A : Set V)) 2 < t := by
  classical
  rw [completeEquipartiteNum_lt_iff (by omega : 1 ≤ 2)]
  intro hsub
  rw [SimpleGraph.completeEquipartiteGraph_isContained_iff] at hsub
  obtain ⟨K⟩ := hsub
  have hC₀_parts : C₀.parts.card = d := C₀.card_parts.resolve_right (by omega)
  have hK_parts : K.parts.card = 2 := K.card_parts.resolve_right (by omega)
  let liftEmb : (A : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let liftPart : Finset (A : Set V) ↪ Finset V :=
    ⟨Finset.map liftEmb, fun _ _ h ↦ Finset.map_injective liftEmb h⟩
  let Kparts : Finset (Finset V) := K.parts.map liftPart
  have hKparts_sub : ∀ p ∈ Kparts, p ⊆ A ∧ p.card = t := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp
    refine ⟨fun v hv ↦ ?_, ?_⟩
    · obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hv
      exact u.2
    · change (q.map liftEmb).card = t
      rw [Finset.card_map]
      exact K.card_mem_parts hq
  let pickT : Finset V → Finset V := fun B ↦
    if h : t ≤ B.card then (Finset.exists_subset_card_eq h).choose else ∅
  have hpickT : ∀ B ∈ C₀.parts, pickT B ⊆ B ∧ (pickT B).card = t := by
    intro B hB
    have hle : t ≤ B.card := by rw [C₀.card_mem_parts hB]; exact htT
    simp only [pickT, hle, ↓reduceDIte]
    exact (Finset.exists_subset_card_eq hle).choose_spec
  have hpickT_inj : Set.InjOn pickT (C₀.parts.erase A : Set (Finset V)) := by
    intro B₁ hB₁ B₂ hB₂ heq
    have hB₁' : B₁ ∈ C₀.parts := Finset.mem_of_mem_erase hB₁
    have hB₂' : B₂ ∈ C₀.parts := Finset.mem_of_mem_erase hB₂
    by_contra hne
    obtain ⟨v, hv⟩ := Finset.card_pos.mp
      (by rw [(hpickT B₁ hB₁').2]; omega : 0 < (pickT B₁).card)
    exact Finset.disjoint_left.mp (C₀.disjoint hB₁' hB₂' hne)
      ((hpickT B₁ hB₁').1 hv) ((hpickT B₂ hB₂').1 (heq ▸ hv))
  let Rparts : Finset (Finset V) := (C₀.parts.erase A).image pickT
  have hdisjKR : Disjoint Kparts Rparts := by
    refine Finset.disjoint_left.mpr fun p hpK hpR ↦ ?_
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hpR
    have hB_mem : B ∈ C₀.parts := Finset.mem_of_mem_erase hB
    have hB_ne : B ≠ A := Finset.ne_of_mem_erase hB
    obtain ⟨v, hv⟩ := Finset.card_pos.mp
      (by rw [(hpickT B hB_mem).2]; omega : 0 < (pickT B).card)
    exact Finset.disjoint_left.mp (C₀.disjoint hB_mem hA hB_ne)
      ((hpickT B hB_mem).1 hv) ((hKparts_sub _ hpK).1 hv)
  let K' : G.CompleteEquipartiteSubgraph (d + 1) t :=
    { parts := Kparts ∪ Rparts
      card_parts := Or.inl <| by
        rw [Finset.card_union_of_disjoint hdisjKR, Finset.card_map, hK_parts,
          Finset.card_image_of_injOn hpickT_inj, Finset.card_erase_of_mem hA, hC₀_parts]
        omega
      card_mem_parts := by
        intro p hp
        rcases Finset.mem_union.mp hp with hpK | hpR
        · exact (hKparts_sub p hpK).2
        · obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hpR
          exact (hpickT B (Finset.mem_of_mem_erase hB)).2
      isCompleteBetween := by
        intro p₁ hp₁ p₂ hp₂ hne u hu v hv
        rcases Finset.mem_union.mp hp₁ with hp₁K | hp₁R <;>
          rcases Finset.mem_union.mp hp₂ with hp₂K | hp₂R
        · obtain ⟨q₁, hq₁, rfl⟩ := Finset.mem_map.mp hp₁K
          obtain ⟨q₂, hq₂, rfl⟩ := Finset.mem_map.mp hp₂K
          have hqne : q₁ ≠ q₂ := fun h ↦ hne (h ▸ rfl)
          obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp hu
          obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp hv
          exact K.isCompleteBetween hq₁ hq₂ hqne hu' hv'
        · obtain ⟨B₂, hB₂, rfl⟩ := Finset.mem_image.mp hp₂R
          have hB₂_mem : B₂ ∈ C₀.parts := Finset.mem_of_mem_erase hB₂
          have hB₂_ne : A ≠ B₂ := (Finset.ne_of_mem_erase hB₂).symm
          exact C₀.isCompleteBetween hA hB₂_mem hB₂_ne
            ((hKparts_sub p₁ hp₁K).1 hu) ((hpickT B₂ hB₂_mem).1 hv)
        · obtain ⟨B₁, hB₁, rfl⟩ := Finset.mem_image.mp hp₁R
          have hB₁_mem : B₁ ∈ C₀.parts := Finset.mem_of_mem_erase hB₁
          have hB₁_ne : B₁ ≠ A := Finset.ne_of_mem_erase hB₁
          exact C₀.isCompleteBetween hB₁_mem hA hB₁_ne
            ((hpickT B₁ hB₁_mem).1 hu) ((hKparts_sub p₂ hp₂K).1 hv)
        · obtain ⟨B₁, hB₁, rfl⟩ := Finset.mem_image.mp hp₁R
          obtain ⟨B₂, hB₂, rfl⟩ := Finset.mem_image.mp hp₂R
          have hB₁_mem : B₁ ∈ C₀.parts := Finset.mem_of_mem_erase hB₁
          have hB₂_mem : B₂ ∈ C₀.parts := Finset.mem_of_mem_erase hB₂
          have hBne : B₁ ≠ B₂ := fun h ↦ hne (h ▸ rfl)
          exact C₀.isCompleteBetween hB₁_mem hB₂_mem hBne
            ((hpickT B₁ hB₁_mem).1 hu) ((hpickT B₂ hB₂_mem).1 hv) }
  have hK'sub : SimpleGraph.completeEquipartiteGraph (d + 1) t ⊑ G :=
    SimpleGraph.completeEquipartiteGraph_isContained_iff.mpr ⟨K'⟩
  exact (completeEquipartiteNum_lt_iff (Nat.succ_pos d)).mp ht hK'sub

private lemma exists_indep_subset_of_colorable {V : Type*} {G : SimpleGraph V}
    {A : Finset V} {M w : ℕ} (hM : 1 ≤ M) (hcard : M * w ≤ A.card)
    (hcol : (G.induce (A : Set V)).Colorable M) :
    ∃ B ⊆ A, B.card = w ∧ G.IsIndepSet (B : Set V) := by
  classical
  obtain ⟨col⟩ := hcol
  let cls : Fin M → Finset V := fun c ↦
    A.filter (fun v ↦ if hv : v ∈ A then col ⟨v, hv⟩ = c else False)
  have hcov : A ⊆ (Finset.univ : Finset (Fin M)).biUnion cls := by
    intro v hv
    refine Finset.mem_biUnion.mpr ⟨col ⟨v, hv⟩, Finset.mem_univ _, ?_⟩
    simp [cls, hv]
  have huniv_ne : (Finset.univ : Finset (Fin M)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨c₀, _, hc₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin M))
    (fun c ↦ (cls c).card) huniv_ne
  have hmul : M * w ≤ M * (cls c₀).card := by
    calc M * w ≤ A.card := hcard
      _ ≤ ((Finset.univ : Finset (Fin M)).biUnion cls).card := Finset.card_le_card hcov
      _ ≤ ∑ c : Fin M, (cls c).card := Finset.card_biUnion_le
      _ ≤ ∑ _c : Fin M, (cls c₀).card := Finset.sum_le_sum fun c _ ↦ hc₀ c (Finset.mem_univ c)
      _ = M * (cls c₀).card := by simp
  have hw_le : w ≤ (cls c₀).card := Nat.le_of_mul_le_mul_left hmul (by omega)
  obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hw_le
  refine ⟨B, hBsub.trans (Finset.filter_subset _ A), hBcard, ?_⟩
  intro u hu v hv _ hadj
  have hu' := Finset.mem_filter.mp (hBsub hu)
  have hv' := Finset.mem_filter.mp (hBsub hv)
  have hcu : col ⟨u, hu'.1⟩ = c₀ := by simpa [hu'.1] using hu'.2
  have hcv : col ⟨v, hv'.1⟩ = c₀ := by simpa [hv'.1] using hv'.2
  have hadjA : (G.induce (A : Set V)).Adj ⟨u, hu'.1⟩ ⟨v, hv'.1⟩ := hadj
  exact col.valid hadjA (hcu.trans hcv.symm)

/-- **Stable-core extraction theorem.** Under `HypothesisA`, if `G` is a finite
induced-$H_s$-free graph with `completeEquipartiteNum G (d + 1) < t`, `1 ≤ w`, and an induced
subgraph `G.induce S` is not `hA.bound ((s * (s ^ 2 + s + 1) * t) ^ (120 * (s ^ 2 + s + 1)) * w)`-
colorable, then `G.induce S` contains a stable `(w, d)`-core. -/
theorem core {V : Type*} [Finite V] {G : SimpleGraph V} {s d t w : ℕ} {f : Polynomial ℤ}
    (hA : HypothesisA s d f)
    (hG : G.IsInducedSubgraphFree (SimpleGraph.radiusTwoTree s s))
    (ht : completeEquipartiteNum G (d + 1) < t) (hw : 1 ≤ w)
    {S : Set V}
    (hchi : ¬ (G.induce S).Colorable
      (hA.bound ((s * (s ^ 2 + s + 1) * t) ^ (120 * (s ^ 2 + s + 1)) * w))) :
    ∃ C : (G.induce S).CompleteEquipartiteSubgraph d w, IsStableCore (G.induce S) w d C := by
  classical
  have hs := hA.hs
  have hd := hA.hd
  have ht1 : 1 ≤ t := by omega
  let M : ℕ := (s * (s ^ 2 + s + 1) * t) ^ (120 * (s ^ 2 + s + 1))
  let T : ℕ := M * w
  have hM_ge_t : t ≤ M := by
    have hbase : t ≤ s * (s ^ 2 + s + 1) * t :=
      Nat.le_mul_of_pos_left t (by nlinarith)
    have hexp : 1 ≤ 120 * (s ^ 2 + s + 1) := by nlinarith
    calc t ≤ s * (s ^ 2 + s + 1) * t := hbase
      _ = (s * (s ^ 2 + s + 1) * t) ^ 1 := (pow_one _).symm
      _ ≤ M := Nat.pow_le_pow_right (by omega) hexp
  have hM_pos : 1 ≤ M := ht1.trans hM_ge_t
  have htT : t ≤ T := by
    calc t ≤ M := hM_ge_t
      _ = M * 1 := (mul_one M).symm
      _ ≤ M * w := Nat.mul_le_mul_left M hw
  have hT_le_tau : T ≤ completeEquipartiteNum (G.induce S) d := by
    by_contra hlt
    push Not at hlt
    exact hchi (hA.colorable_induce_of_le hG hlt.le)
  have hsub : SimpleGraph.completeEquipartiteGraph d T ⊑ G.induce S :=
    (le_completeEquipartiteNum_iff (by omega : 1 ≤ d)).mp hT_le_tau
  obtain ⟨C₀⟩ := SimpleGraph.completeEquipartiteGraph_isContained_iff.mp hsub
  have hC₀_parts : C₀.parts.card = d := C₀.card_parts.resolve_right (by omega)
  have htS : completeEquipartiteNum (G.induce S) (d + 1) < t :=
    lt_of_le_of_lt (completeEquipartiteNum_induce_le G S (d + 1)) ht
  have hexistsB : ∀ A ∈ C₀.parts,
      ∃ B ⊆ A, B.card = w ∧ (G.induce S).IsIndepSet (B : Set S) := by
    intro A hA_part
    have htau2 : completeEquipartiteNum ((G.induce S).induce (A : Set S)) 2 < t :=
      completeEquipartiteNum_two_lt_of_part hd ht1 htT htS hA_part
    have hcol : ((G.induce S).induce (A : Set S)).Colorable M :=
      colorable_poly1better hs ((hG.induce S).induce (A : Set S)) htau2
    have hcard : M * w ≤ A.card := by rw [C₀.card_mem_parts hA_part]
    exact exists_indep_subset_of_colorable hM_pos hcard hcol
  let chooseB : Finset S → Finset S := fun A ↦
    if h : A ∈ C₀.parts then (hexistsB A h).choose else ∅
  have hchooseB : ∀ A ∈ C₀.parts,
      chooseB A ⊆ A ∧ (chooseB A).card = w ∧ (G.induce S).IsIndepSet (chooseB A : Set S) := by
    intro A hA_part
    simp only [chooseB, hA_part, ↓reduceDIte]
    exact (hexistsB A hA_part).choose_spec
  have hchooseB_inj : Set.InjOn chooseB (C₀.parts : Set (Finset S)) := by
    intro A₁ hA₁ A₂ hA₂ heq
    by_contra hne
    obtain ⟨v, hv⟩ := Finset.card_pos.mp
      (by rw [(hchooseB A₁ hA₁).2.1]; omega : 0 < (chooseB A₁).card)
    exact Finset.disjoint_left.mp (C₀.disjoint hA₁ hA₂ hne)
      ((hchooseB A₁ hA₁).1 hv) ((hchooseB A₂ hA₂).1 (heq ▸ hv))
  let C : (G.induce S).CompleteEquipartiteSubgraph d w :=
    { parts := C₀.parts.image chooseB
      card_parts := Or.inl <| by
        rw [Finset.card_image_of_injOn hchooseB_inj, hC₀_parts]
      card_mem_parts := by
        intro p hp
        obtain ⟨A, hA_part, rfl⟩ := Finset.mem_image.mp hp
        exact (hchooseB A hA_part).2.1
      isCompleteBetween := by
        intro p₁ hp₁ p₂ hp₂ hne u hu v hv
        obtain ⟨A₁, hA₁, rfl⟩ := Finset.mem_image.mp hp₁
        obtain ⟨A₂, hA₂, rfl⟩ := Finset.mem_image.mp hp₂
        have hAne : A₁ ≠ A₂ := fun h ↦ hne (h ▸ rfl)
        exact C₀.isCompleteBetween hA₁ hA₂ hAne
          ((hchooseB A₁ hA₁).1 hu) ((hchooseB A₂ hA₂).1 hv) }
  refine ⟨C, isStableCore_iff.mpr fun p hp ↦ ?_⟩
  obtain ⟨A, hA_part, rfl⟩ := Finset.mem_image.mp hp
  exact (hchooseB A hA_part).2.2

/-- Chromatic-number formulation of `core`. -/
theorem core_chromaticNumber {V : Type*} [Finite V] {G : SimpleGraph V} {s d t w : ℕ}
    {f : Polynomial ℤ} (hA : HypothesisA s d f)
    (hG : G.IsInducedSubgraphFree (SimpleGraph.radiusTwoTree s s))
    (ht : completeEquipartiteNum G (d + 1) < t) (hw : 1 ≤ w)
    {S : Set V}
    (hchi : (hA.bound ((s * (s ^ 2 + s + 1) * t) ^ (120 * (s ^ 2 + s + 1)) * w) : ℕ∞) <
      (G.induce S).chromaticNumber) :
    ∃ C : (G.induce S).CompleteEquipartiteSubgraph d w, IsStableCore (G.induce S) w d C := by
  refine core hA hG ht hw fun hcol ↦ ?_
  exact not_le_of_gt hchi (SimpleGraph.chromaticNumber_le_iff_colorable.mpr hcol)

/-- Lifted version of `core`: produces a stable `(w, d)`-core in `G` whose parts
are all contained in `S`. -/
theorem core_in_subset {V : Type*} [Finite V] {G : SimpleGraph V} {s d t w : ℕ}
    {f : Polynomial ℤ} (hA : HypothesisA s d f)
    (hG : G.IsInducedSubgraphFree (SimpleGraph.radiusTwoTree s s))
    (ht : completeEquipartiteNum G (d + 1) < t) (hw : 1 ≤ w)
    {S : Set V}
    (hchi : ¬ (G.induce S).Colorable
      (hA.bound ((s * (s ^ 2 + s + 1) * t) ^ (120 * (s ^ 2 + s + 1)) * w))) :
    ∃ C : G.CompleteEquipartiteSubgraph d w,
      IsStableCore G w d C ∧ ∀ p ∈ C.parts, (p : Set V) ⊆ S := by
  obtain ⟨C, hC⟩ := core hA hG ht hw hchi
  let liftEmb : S ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let liftPart : Finset S ↪ Finset V :=
    ⟨Finset.map liftEmb, fun _ _ h ↦ Finset.map_injective liftEmb h⟩
  let C' : G.CompleteEquipartiteSubgraph d w :=
    { parts := C.parts.map liftPart
      card_parts := by simpa using C.card_parts
      card_mem_parts := by
        intro p hp
        obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp
        change (q.map liftEmb).card = w
        rw [Finset.card_map]
        exact C.card_mem_parts hq
      isCompleteBetween := by
        intro p₁ hp₁ p₂ hp₂ hne u hu v hv
        obtain ⟨q₁, hq₁, rfl⟩ := Finset.mem_map.mp hp₁
        obtain ⟨q₂, hq₂, rfl⟩ := Finset.mem_map.mp hp₂
        have hqne : q₁ ≠ q₂ := fun h ↦ hne (h ▸ rfl)
        obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp hu
        obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp hv
        exact C.isCompleteBetween hq₁ hq₂ hqne hu' hv' }
  refine ⟨C', isStableCore_iff.mpr fun p hp u hu v hv _ hadj ↦ ?_, fun p hp v hv ↦ ?_⟩
  · obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp hv
    exact hC.not_adj_of_mem_same_part hq hu' hv' hadj
  · obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨v', _, rfl⟩ := Finset.mem_map.mp hv
    exact v'.2

end Core

/-! ### 2. Ramsey Supersaturation and Two-Pool Core Packing -/

section CoreSupersaturation

private lemma pow_mul_descFactorial_le {m r : ℕ} (hrm : r ≤ m) :
    ∀ j ≤ r, m ^ j * r.descFactorial j ≤ r ^ j * m.descFactorial j := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have hjr : j ≤ r := by omega
    have hstep : m * (r - j) ≤ r * (m - j) := by
      have h1 : m * (r - j) + m * j = m * r := by
        rw [← mul_add, Nat.sub_add_cancel hjr]
      have h2 : r * (m - j) + r * j = r * m := by
        rw [← mul_add, Nat.sub_add_cancel (hjr.trans hrm)]
      have h3 : r * j ≤ m * j := Nat.mul_le_mul_right j hrm
      have hmr : m * r = r * m := mul_comm m r
      omega
    calc m ^ (j + 1) * r.descFactorial (j + 1)
        = (m ^ j * r.descFactorial j) * (m * (r - j)) := by
          rw [pow_succ, Nat.descFactorial_succ]; ring
      _ ≤ (r ^ j * m.descFactorial j) * (r * (m - j)) :=
          Nat.mul_le_mul (ih hjr) hstep
      _ = r ^ (j + 1) * m.descFactorial (j + 1) := by
          rw [pow_succ, Nat.descFactorial_succ]; ring

private lemma pow_mul_choose_le {s r m : ℕ} (hsr : s ≤ r) (hrm : r ≤ m) :
    m ^ s * r.choose s ≤ r ^ s * m.choose s := by
  have hdesc := pow_mul_descFactorial_le hrm s hsr
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at hdesc
  have hfac : 0 < s.factorial := Nat.factorial_pos s
  have hrew : s.factorial * (m ^ s * r.choose s) ≤ s.factorial * (r ^ s * m.choose s) := by
    calc s.factorial * (m ^ s * r.choose s) = m ^ s * (s.factorial * r.choose s) := by ring
      _ ≤ r ^ s * (s.factorial * m.choose s) := hdesc
      _ = s.factorial * (r ^ s * m.choose s) := by ring
  exact Nat.le_of_mul_le_mul_left hrew hfac

private lemma card_pow_le_indepSet_mul_pow {V : Type*} {G : SimpleGraph V}
    [DecidablePred (fun I : Finset V ↦ G.IsIndepSet (I : Set V))]
    {k s : ℕ} (hk : 2 ≤ k) (hs : 1 ≤ s) (hcf : G.CliqueFree (k + 1)) (D : Finset V) :
    D.card ^ s ≤
      ((D.powersetCard s).filter (fun I : Finset V ↦ G.IsIndepSet (I : Set V))).card *
          k ^ (s ^ 2) + k ^ (s ^ 2) := by
  classical
  let IsD : Finset (Finset V) :=
    (D.powersetCard s).filter (fun I : Finset V ↦ G.IsIndepSet (I : Set V))
  by_cases hlt : D.card < k ^ s
  · have hle : D.card ^ s ≤ k ^ (s ^ 2) := by
      calc D.card ^ s ≤ (k ^ s) ^ s := Nat.pow_le_pow_left hlt.le s
        _ = k ^ (s ^ 2) := by rw [← pow_mul, sq]
    omega
  · push Not at hlt
    set r : ℕ := k ^ s
    set m : ℕ := D.card
    have hsr : s ≤ r := by
      calc s ≤ 2 ^ s := Nat.le_of_lt Nat.lt_two_pow_self
        _ ≤ k ^ s := Nat.pow_le_pow_left hk s
    have hcov : D.powersetCard r ⊆
        IsD.biUnion (fun I ↦ ((D \ I).powersetCard (r - s)).image (fun T ↦ I ∪ T)) := by
      intro S hS
      obtain ⟨hSD, hScard⟩ := Finset.mem_powersetCard.mp hS
      obtain ⟨I, hIS, hIind⟩ := exists_indepSet_subset_of_cliqueFree_of_pow G S hk hs hcf
        (by omega : k ^ s ≤ S.card)
      refine Finset.mem_biUnion.mpr ⟨I, Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨hIS.trans hSD, hIind.card_eq⟩, hIind.1⟩, ?_⟩
      refine Finset.mem_image.mpr ⟨S \ I, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩,
        Finset.union_sdiff_of_subset hIS⟩
      · exact Finset.sdiff_subset_sdiff hSD Finset.Subset.rfl
      · rw [Finset.card_sdiff_of_subset hIS, hScard, hIind.card_eq]
    have hchoose_r : m.choose r ≤ IsD.card * (m - s).choose (r - s) := by
      calc m.choose r = (D.powersetCard r).card := (Finset.card_powersetCard r D).symm
        _ ≤ (IsD.biUnion (fun I ↦
              ((D \ I).powersetCard (r - s)).image (fun T ↦ I ∪ T))).card :=
            Finset.card_le_card hcov
        _ ≤ ∑ I ∈ IsD, (((D \ I).powersetCard (r - s)).image (fun T ↦ I ∪ T)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ I ∈ IsD, ((D \ I).powersetCard (r - s)).card :=
            Finset.sum_le_sum fun I _ ↦ Finset.card_image_le
        _ = ∑ _I ∈ IsD, (m - s).choose (r - s) := by
            refine Finset.sum_congr rfl fun I hI ↦ ?_
            obtain ⟨hID, hIcard⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hI).1
            rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset hID, hIcard]
        _ = IsD.card * (m - s).choose (r - s) := by simp
    have hchoose_s : m.choose s ≤ IsD.card * r.choose s := by
      have hmul : m.choose s * (m - s).choose (r - s) ≤
          (IsD.card * r.choose s) * (m - s).choose (r - s) := by
        calc m.choose s * (m - s).choose (r - s)
            = m.choose r * r.choose s := (Nat.choose_mul hsr).symm
          _ ≤ (IsD.card * (m - s).choose (r - s)) * r.choose s :=
              Nat.mul_le_mul_right _ hchoose_r
          _ = (IsD.card * r.choose s) * (m - s).choose (r - s) := by ring
      exact Nat.le_of_mul_le_mul_right hmul (Nat.choose_pos (by omega))
    have hpow : m ^ s * r.choose s ≤ (IsD.card * r ^ s) * r.choose s := by
      calc m ^ s * r.choose s ≤ r ^ s * m.choose s := pow_mul_choose_le hsr hlt
        _ ≤ r ^ s * (IsD.card * r.choose s) := Nat.mul_le_mul_left _ hchoose_s
        _ = (IsD.card * r ^ s) * r.choose s := by ring
    have hpow' : m ^ s ≤ IsD.card * r ^ s :=
      Nat.le_of_mul_le_mul_right hpow (Nat.choose_pos hsr)
    have hrpow : r ^ s = k ^ (s ^ 2) := by rw [← pow_mul, sq]
    rw [hrpow] at hpow'
    exact hpow'.trans (Nat.le_add_right _ _)

private lemma exists_disjoint_cores_in_pool {V : Type*} [Finite V] {G : SimpleGraph V}
    {s d t : ℕ} {f : Polynomial ℤ} (hA : HypothesisA s d f)
    (hG : G.IsInducedSubgraphFree (SimpleGraph.radiusTwoTree s s))
    {M : Finset V} {R N : ℕ} (hRN : R * (d * t) ≤ N)
    (hMchi : ¬ (G.induce (M : Set V)).Colorable (hA.bound t + N)) :
    ∃ C : Fin R → G.CompleteEquipartiteSubgraph d t,
      (∀ r, (C r).verts ⊆ M) ∧
      Pairwise (fun r₁ r₂ ↦ Disjoint (C r₁).verts (C r₂).verts) := by
  classical
  have hd := hA.hd
  have hstep : ∀ m ≤ R,
      ∃ C : Fin m → G.CompleteEquipartiteSubgraph d t,
        (∀ r, (C r).verts ⊆ M) ∧
        Pairwise (fun r₁ r₂ ↦ Disjoint (C r₁).verts (C r₂).verts) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨Fin.elim0, fun r ↦ r.elim0, fun r ↦ r.elim0⟩
    | succ m ih =>
      intro hmR
      obtain ⟨C, hCsub, hCdisj⟩ := ih (Nat.le_of_succ_le hmR)
      let U : Finset V := (Finset.univ : Finset (Fin m)).biUnion (fun r ↦ (C r).verts)
      have hUcard : U.card ≤ N := by
        calc U.card ≤ ∑ r : Fin m, (C r).verts.card := Finset.card_biUnion_le
          _ = ∑ _r : Fin m, d * t := Finset.sum_congr rfl fun r _ ↦ (C r).card_verts
          _ = m * (d * t) := by simp
          _ ≤ R * (d * t) := Nat.mul_le_mul_right _ (by omega)
          _ ≤ N := hRN
      have hUcol : (G.induce (U : Set V)).Colorable N :=
        SimpleGraph.colorable_induce_of_natCard_le
          (by rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]; exact hUcard)
      have hRem_not_col : ¬ (G.induce ((M \ U : Finset V) : Set V)).Colorable (hA.bound t) := by
        intro hcol
        have hsub : (M : Set V) ⊆ ((M \ U : Finset V) : Set V) ∪ (U : Set V) := by
          intro v hv
          by_cases hvU : v ∈ U
          · exact Or.inr hvU
          · exact Or.inl (Finset.mem_sdiff.mpr ⟨hv, hvU⟩)
        exact hMchi (SimpleGraph.colorable_induce_of_subset_union hsub hcol hUcol)
      have htau : t ≤ completeEquipartiteNum (G.induce ((M \ U : Finset V) : Set V)) d := by
        by_contra hlt
        push Not at hlt
        exact hRem_not_col (hA.colorable_induce_of_lt hG hlt)
      have hcont := (le_completeEquipartiteNum_iff (by omega : 1 ≤ d)).mp htau
      obtain ⟨K⟩ := SimpleGraph.completeEquipartiteGraph_isContained_iff.mp hcont
      let liftEmb : ((M \ U : Finset V) : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
      let liftPart : Finset ((M \ U : Finset V) : Set V) ↪ Finset V :=
        ⟨Finset.map liftEmb, fun _ _ h ↦ Finset.map_injective liftEmb h⟩
      let K' : G.CompleteEquipartiteSubgraph d t :=
        { parts := K.parts.map liftPart
          card_parts := by simpa using K.card_parts
          card_mem_parts := by
            intro p hp
            obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp
            change (q.map liftEmb).card = t
            rw [Finset.card_map]
            exact K.card_mem_parts hq
          isCompleteBetween := by
            intro p₁ hp₁ p₂ hp₂ hne u hu v hv
            obtain ⟨q₁, hq₁, rfl⟩ := Finset.mem_map.mp hp₁
            obtain ⟨q₂, hq₂, rfl⟩ := Finset.mem_map.mp hp₂
            have hqne : q₁ ≠ q₂ := fun h ↦ hne (h ▸ rfl)
            obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp hu
            obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp hv
            exact K.isCompleteBetween hq₁ hq₂ hqne hu' hv' }
      have hK'sub : K'.verts ⊆ M \ U := by
        intro v hv
        obtain ⟨p, hp, hvp⟩ := K'.mem_verts.mp hv
        obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hp
        obtain ⟨v', _, rfl⟩ := Finset.mem_map.mp hvp
        exact v'.2
      refine ⟨Fin.cons K' C, ?_, ?_⟩
      · refine Fin.cases (hK'sub.trans Finset.sdiff_subset) hCsub
      · intro r₁ r₂ hne
        induction r₁ using Fin.cases with
        | zero =>
          induction r₂ using Fin.cases with
          | zero => exact (hne rfl).elim
          | succ j =>
            simp only [Fin.cons_zero, Fin.cons_succ]
            refine Finset.disjoint_left.mpr fun v hvK hvC ↦ ?_
            exact (Finset.mem_sdiff.mp (hK'sub hvK)).2
              (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hvC⟩)
        | succ i =>
          induction r₂ using Fin.cases with
          | zero =>
            simp only [Fin.cons_zero, Fin.cons_succ]
            refine Finset.disjoint_right.mpr fun v hvK hvC ↦ ?_
            exact (Finset.mem_sdiff.mp (hK'sub hvK)).2
              (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hvC⟩)
          | succ j =>
            simp only [Fin.cons_succ]
            exact hCdisj (fun h ↦ hne (congrArg Fin.succ h))
  exact hstep R le_rfl

private lemma card_complete_to_core_lt {V : Type*} [Finite V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d t : ℕ} (ht1 : 1 ≤ t)
    (ht : completeEquipartiteNum G (d + 1) < t)
    {C : G.CompleteEquipartiteSubgraph d t} {Y : Finset V} (hdisj : Disjoint C.verts Y) :
    (Y.filter (fun y ↦ ∀ x ∈ C.verts, G.Adj x y)).card < t := by
  classical
  by_contra hge
  push Not at hge
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hge
  have hTdisj : Disjoint C.verts T :=
    Finset.disjoint_of_subset_right (hTsub.trans (Finset.filter_subset _ _)) hdisj
  have hTnot : T ∉ C.parts := by
    intro hmem
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
    exact Finset.disjoint_left.mp hTdisj (C.mem_verts.mpr ⟨T, hmem, hv⟩) hv
  have hCparts : C.parts.card = d := C.card_parts.resolve_right (by omega)
  let K : G.CompleteEquipartiteSubgraph (d + 1) t :=
    { parts := insert T C.parts
      card_parts := Or.inl <| by rw [Finset.card_insert_of_notMem hTnot, hCparts]
      card_mem_parts := by
        intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hpC
        · exact hTcard
        · exact C.card_mem_parts hpC
      isCompleteBetween := by
        intro p₁ hp₁ p₂ hp₂ hne u hu v hv
        rcases Finset.mem_insert.mp hp₁ with rfl | hp₁C <;>
          rcases Finset.mem_insert.mp hp₂ with rfl | hp₂C
        · exact (hne rfl).elim
        · exact ((Finset.mem_filter.mp (hTsub hu)).2 v (C.mem_verts.mpr ⟨p₂, hp₂C, hv⟩)).symm
        · exact (Finset.mem_filter.mp (hTsub hv)).2 u (C.mem_verts.mpr ⟨p₁, hp₁C, hu⟩)
        · exact C.isCompleteBetween hp₁C hp₂C hne hu hv }
  exact (completeEquipartiteNum_lt_iff (Nat.succ_pos d)).mp ht
    (SimpleGraph.completeEquipartiteGraph_isContained_iff.mpr ⟨K⟩)

private def twoPoolThreshold (s d t : ℕ) : ℕ :=
  3 * (2 * d * t) ^ s * ((d + 1) * t) ^ (s ^ 2 + s)

private lemma exists_indepSet_two_pools {V : Type*} [Finite V] {G : SimpleGraph V}
    {s d t : ℕ} {f : Polynomial ℤ} (hA : HypothesisA s d f)
    (hG : G.IsInducedSubgraphFree (SimpleGraph.radiusTwoTree s s))
    (ht2 : 2 ≤ t) (ht : completeEquipartiteNum G (d + 1) < t)
    {M₁ M₂ : Finset V} (hdisj : Disjoint M₁ M₂)
    (hM₁ : ¬ (G.induce (M₁ : Set V)).Colorable (hA.bound t + twoPoolThreshold s d t))
    (hM₂ : ¬ (G.induce (M₂ : Set V)).Colorable (hA.bound t + twoPoolThreshold s d t)) :
    ∃ X₁ X₂ : Finset V,
      X₁ ⊆ M₁ ∧ X₂ ⊆ M₂ ∧ X₁.card = s ∧ X₂.card = s ∧
      G.IsIndepSet ((X₁ : Set V) ∪ (X₂ : Set V)) := by
  classical
  have hs := hA.hs
  have hd := hA.hd
  have ht1 : 1 ≤ t := by omega
  set k : ℕ := (d + 1) * t
  set R : ℕ := 4 * d * t * k ^ s
  set N : ℕ := twoPoolThreshold s d t
  have hk2 : 2 ≤ k := by dsimp only [k]; nlinarith
  have hcf_k : G.CliqueFree k := cliqueFree_of_completeEquipartiteNum_lt (by omega : 1 ≤ d + 1) ht
  have hcf : G.CliqueFree (k + 1) := hcf_k.mono (Nat.le_succ k)
  have hRN : R * (d * t) ≤ N := by
    have hpow1 : (2 * d * t) ^ 2 ≤ (2 * d * t) ^ s :=
      Nat.pow_le_pow_right (by nlinarith) hs
    have hpow2 : k ^ s ≤ k ^ (s ^ 2 + s) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_add_left s (s ^ 2))
    have hmul := Nat.mul_le_mul hpow1 hpow2
    have hstep : R * (d * t) = (2 * d * t) ^ 2 * k ^ s := by
      dsimp only [R]; ring
    have hN_eq : N = 3 * ((2 * d * t) ^ s * k ^ (s ^ 2 + s)) := by
      dsimp only [N, twoPoolThreshold, k]; ring
    omega
  obtain ⟨C, hCsub, hCdisj⟩ := exists_disjoint_cores_in_pool hA hG hRN hM₁
  have hM₂_gt : N < M₂.card := by
    have hgt := card_gt_of_not_colorable hM₂
    omega
  obtain ⟨Y, hYM₂, hYcard⟩ := Finset.exists_subset_card_eq hM₂_gt.le
  have h2t_le_N : 2 * t ≤ N := by
    have h1 : 2 * t ≤ 2 * d * t := by nlinarith
    have h2 : 2 * d * t ≤ (2 * d * t) ^ s := le_self_pow₀ (by nlinarith) (by omega)
    have h3 : 1 ≤ k ^ (s ^ 2 + s) := Nat.one_le_pow _ _ (by omega)
    have h4 : 2 * d * t ≤ 3 * (2 * d * t) ^ s * k ^ (s ^ 2 + s) := by
      calc 2 * d * t ≤ (2 * d * t) ^ s := h2
        _ = 1 * (2 * d * t) ^ s * 1 := by ring
        _ ≤ 3 * (2 * d * t) ^ s * k ^ (s ^ 2 + s) :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) h3
    exact h1.trans h4
  have hexists_x : ∀ r : Fin R,
      ∃ x ∈ (C r).verts, N ≤ 2 * d * t * (Y.filter (fun y ↦ ¬ G.Adj x y)).card := by
    intro r
    have hdisjCY : Disjoint (C r).verts Y :=
      Finset.disjoint_of_subset_left (hCsub r) (Finset.disjoint_of_subset_right hYM₂ hdisj)
    have hcompl_lt := card_complete_to_core_lt ht1 ht hdisjCY
    let Y' : Finset V := Y.filter (fun y ↦ ¬ ∀ x ∈ (C r).verts, G.Adj x y)
    have hY'card : N ≤ 2 * Y'.card := by
      have hsum := Finset.card_filter_add_card_filter_not
        (s := Y) (p := fun y ↦ ∀ x ∈ (C r).verts, G.Adj x y)
      rw [hYcard] at hsum
      dsimp only [Y']
      omega
    have hcovY' : Y' ⊆ (C r).verts.biUnion (fun x ↦ Y.filter (fun y ↦ ¬ G.Adj x y)) := by
      intro y hy
      obtain ⟨hyY, hnot⟩ := Finset.mem_filter.mp hy
      push Not at hnot
      obtain ⟨x, hxC, hna⟩ := hnot
      exact Finset.mem_biUnion.mpr ⟨x, hxC, Finset.mem_filter.mpr ⟨hyY, hna⟩⟩
    have hCr_ne : (C r).verts.Nonempty := by
      rw [← Finset.card_pos, (C r).card_verts]
      nlinarith
    obtain ⟨x, hxC, hxmax⟩ := Finset.exists_max_image (C r).verts
      (fun x ↦ (Y.filter (fun y ↦ ¬ G.Adj x y)).card) hCr_ne
    refine ⟨x, hxC, ?_⟩
    have hle : Y'.card ≤ d * t * (Y.filter (fun y ↦ ¬ G.Adj x y)).card := by
      calc Y'.card
          ≤ ((C r).verts.biUnion (fun z ↦ Y.filter (fun y ↦ ¬ G.Adj z y))).card :=
            Finset.card_le_card hcovY'
        _ ≤ ∑ z ∈ (C r).verts, (Y.filter (fun y ↦ ¬ G.Adj z y)).card := Finset.card_biUnion_le
        _ ≤ ∑ _z ∈ (C r).verts, (Y.filter (fun y ↦ ¬ G.Adj x y)).card :=
            Finset.sum_le_sum fun z hz ↦ hxmax z hz
        _ = (C r).verts.card * (Y.filter (fun y ↦ ¬ G.Adj x y)).card := by simp
        _ = d * t * (Y.filter (fun y ↦ ¬ G.Adj x y)).card := by rw [(C r).card_verts]
    calc N ≤ 2 * Y'.card := hY'card
      _ ≤ 2 * (d * t * (Y.filter (fun y ↦ ¬ G.Adj x y)).card) := Nat.mul_le_mul_left 2 hle
      _ = 2 * d * t * (Y.filter (fun y ↦ ¬ G.Adj x y)).card := by ring
  choose x hxC hxdeg using hexists_x
  have hx_inj : Function.Injective x := by
    intro r₁ r₂ heq
    by_contra hne
    exact Finset.disjoint_left.mp (hCdisj hne) (hxC r₁) (heq ▸ hxC r₂)
  let X : Finset V := (Finset.univ : Finset (Fin R)).image x
  have hXsub : X ⊆ M₁ := by
    intro v hv
    obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hv
    exact hCsub r (hxC r)
  have hXcard : X.card = R := by
    rw [Finset.card_image_of_injective _ hx_inj, Finset.card_univ, Fintype.card_fin]
  by_contra hnone
  push Not at hnone
  let IsX : Finset (Finset V) :=
    (X.powersetCard s).filter (fun I : Finset V ↦ G.IsIndepSet (I : Set V))
  have hW_lt : ∀ I ∈ IsX, (Y.filter (fun y ↦ ∀ u ∈ I, ¬ G.Adj u y)).card < k ^ s := by
    intro I hI
    by_contra hge
    push Not at hge
    obtain ⟨hIX, hIcard⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hI).1
    have hIind : G.IsIndepSet (I : Set V) := (Finset.mem_filter.mp hI).2
    obtain ⟨X₂, hX₂W, hX₂ind⟩ := exists_indepSet_subset_of_cliqueFree_of_pow G
      (Y.filter (fun y ↦ ∀ u ∈ I, ¬ G.Adj u y)) hk2 (by omega) hcf hge
    have hX₂Y : X₂ ⊆ Y := hX₂W.trans (Finset.filter_subset _ _)
    refine hnone I X₂ (hIX.trans hXsub) (hX₂Y.trans hYM₂) hIcard hX₂ind.card_eq ?_
    intro u hu v hv hne hadj
    rcases hu with huI | hu₂ <;> rcases hv with hvI | hv₂
    · exact hIind huI hvI hne hadj
    · exact (Finset.mem_filter.mp (hX₂W hv₂)).2 u huI hadj
    · exact (Finset.mem_filter.mp (hX₂W hu₂)).2 v hvI hadj.symm
    · exact hX₂ind.1 hu₂ hv₂ hne hadj
  let D : V → Finset V := fun y ↦ X.filter (fun u ↦ ¬ G.Adj u y)
  have hsum_deg : R * N ≤ (2 * d * t) * ∑ y ∈ Y, (D y).card := by
    have hswap : ∑ y ∈ Y, (D y).card = ∑ u ∈ X, (Y.filter (fun y ↦ ¬ G.Adj u y)).card := by
      simp only [D, Finset.card_filter]
      rw [Finset.sum_comm]
    rw [hswap, Finset.mul_sum]
    calc R * N = ∑ _u ∈ X, N := by rw [Finset.sum_const, smul_eq_mul, hXcard]
      _ ≤ ∑ u ∈ X, 2 * d * t * (Y.filter (fun y ↦ ¬ G.Adj u y)).card := by
          refine Finset.sum_le_sum fun u hu ↦ ?_
          obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hu
          exact hxdeg r
  have hjensen : (∑ y ∈ Y, (D y).card) ^ s ≤ N ^ (s - 1) * ∑ y ∈ Y, (D y).card ^ s := by
    have h := pow_sum_le_card_mul_sum_pow (s := Y) (f := fun y ↦ (D y).card)
      (fun _ _ ↦ Nat.zero_le _) (s - 1)
    rw [show s - 1 + 1 = s by omega, hYcard] at h
    exact h
  have hN_pos : 0 < N := by omega
  have hR_pos : 0 < R := by
    dsimp only [R]; positivity
  have hsum_pow_lb : R ^ s * N ≤ (2 * d * t) ^ s * ∑ y ∈ Y, (D y).card ^ s := by
    have hmul : (R ^ s * N) * N ^ (s - 1) ≤
        ((2 * d * t) ^ s * ∑ y ∈ Y, (D y).card ^ s) * N ^ (s - 1) := by
      calc (R ^ s * N) * N ^ (s - 1) = (R * N) ^ s := by
            rw [mul_assoc, ← pow_succ', show s - 1 + 1 = s by omega, ← mul_pow]
        _ ≤ ((2 * d * t) * ∑ y ∈ Y, (D y).card) ^ s := Nat.pow_le_pow_left hsum_deg s
        _ = (2 * d * t) ^ s * (∑ y ∈ Y, (D y).card) ^ s := mul_pow _ _ _
        _ ≤ (2 * d * t) ^ s * (N ^ (s - 1) * ∑ y ∈ Y, (D y).card ^ s) :=
            Nat.mul_le_mul_left _ hjensen
        _ = ((2 * d * t) ^ s * ∑ y ∈ Y, (D y).card ^ s) * N ^ (s - 1) := by ring
    exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos hN_pos)
  have hdouble_indep :
      ∑ y ∈ Y, (((D y).powersetCard s).filter
        (fun I : Finset V ↦ G.IsIndepSet (I : Set V))).card ≤ R ^ s * k ^ s := by
    have hEq :
        ∑ y ∈ Y, (((D y).powersetCard s).filter
          (fun I : Finset V ↦ G.IsIndepSet (I : Set V))).card =
          ∑ I ∈ IsX, (Y.filter (fun y ↦ ∀ u ∈ I, ¬ G.Adj u y)).card := by
      have hcard_y : ∀ y ∈ Y,
          (((D y).powersetCard s).filter (fun I : Finset V ↦ G.IsIndepSet (I : Set V))).card =
            ∑ I ∈ IsX, if ∀ u ∈ I, ¬ G.Adj u y then 1 else 0 := by
        intro y _
        rw [← Finset.card_filter]
        congr 1
        ext I
        simp only [IsX, D, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_iff]
        exact ⟨fun ⟨⟨h, hc⟩, hi⟩ ↦ ⟨⟨⟨fun u hu ↦ (h hu).1, hc⟩, hi⟩, fun u hu ↦ (h hu).2⟩,
          fun ⟨⟨⟨h1, hc⟩, hi⟩, h2⟩ ↦ ⟨⟨fun u hu ↦ ⟨h1 hu, h2 u hu⟩, hc⟩, hi⟩⟩
      rw [Finset.sum_congr rfl hcard_y, Finset.sum_comm]
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      rw [Finset.card_filter]
    rw [hEq]
    have hIsX_le : IsX.card ≤ R ^ s := by
      have hchoose_le : R.choose s ≤ R ^ s := by
        have h1 : R.choose s ≤ s.factorial * R.choose s :=
          Nat.le_mul_of_pos_left _ (Nat.factorial_pos s)
        rw [← Nat.descFactorial_eq_factorial_mul_choose] at h1
        exact h1.trans (Nat.descFactorial_le_pow R s)
      calc IsX.card ≤ (X.powersetCard s).card := Finset.card_filter_le _ _
        _ = R.choose s := by rw [Finset.card_powersetCard, hXcard]
        _ ≤ R ^ s := hchoose_le
    calc ∑ I ∈ IsX, (Y.filter (fun y ↦ ∀ u ∈ I, ¬ G.Adj u y)).card
        ≤ ∑ _I ∈ IsX, k ^ s := Finset.sum_le_sum fun I hI ↦ (hW_lt I hI).le
      _ = IsX.card * k ^ s := by simp
      _ ≤ R ^ s * k ^ s := Nat.mul_le_mul_right _ hIsX_le
  have hsum_pow_ub :
      ∑ y ∈ Y, (D y).card ^ s ≤ R ^ s * k ^ (s ^ 2 + s) + N * k ^ (s ^ 2) := by
    calc ∑ y ∈ Y, (D y).card ^ s
        ≤ ∑ y ∈ Y, ((((D y).powersetCard s).filter
              (fun I : Finset V ↦ G.IsIndepSet (I : Set V))).card * k ^ (s ^ 2) + k ^ (s ^ 2)) :=
          Finset.sum_le_sum fun y _ ↦ card_pow_le_indepSet_mul_pow hk2 (by omega) hcf (D y)
      _ = (∑ y ∈ Y, (((D y).powersetCard s).filter
              (fun I : Finset V ↦ G.IsIndepSet (I : Set V))).card) * k ^ (s ^ 2) +
            N * k ^ (s ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, smul_eq_mul, hYcard]
      _ ≤ (R ^ s * k ^ s) * k ^ (s ^ 2) + N * k ^ (s ^ 2) :=
          Nat.add_le_add_right (Nat.mul_le_mul_right _ hdouble_indep) _
      _ = R ^ s * k ^ (s ^ 2 + s) + N * k ^ (s ^ 2) := by rw [mul_assoc, ← pow_add, add_comm s]
  have hcomb : R ^ s * N ≤
      (2 * d * t) ^ s * k ^ (s ^ 2 + s) * R ^ s + (2 * d * t) ^ s * k ^ (s ^ 2) * N := by
    calc R ^ s * N ≤ (2 * d * t) ^ s * ∑ y ∈ Y, (D y).card ^ s := hsum_pow_lb
      _ ≤ (2 * d * t) ^ s * (R ^ s * k ^ (s ^ 2 + s) + N * k ^ (s ^ 2)) :=
          Nat.mul_le_mul_left _ hsum_pow_ub
      _ = (2 * d * t) ^ s * k ^ (s ^ 2 + s) * R ^ s + (2 * d * t) ^ s * k ^ (s ^ 2) * N := by ring
  have hterm1 : 3 * ((2 * d * t) ^ s * k ^ (s ^ 2 + s) * R ^ s) = R ^ s * N := by
    dsimp only [N, twoPoolThreshold, k]; ring
  have hterm2 : 4 * ((2 * d * t) ^ s * k ^ (s ^ 2) * N) ≤ R ^ s * N := by
    have h4 : 4 ≤ 2 ^ s := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ s := Nat.pow_le_pow_right (by omega) hs
    have hRs : 4 * ((2 * d * t) ^ s * k ^ (s ^ 2)) ≤ R ^ s := by
      have hReq : R ^ s = 2 ^ s * ((2 * d * t) ^ s * k ^ (s ^ 2)) := by
        have h1 : R = 2 * (2 * d * t) * k ^ s := by dsimp only [R]; ring
        rw [h1, mul_pow, mul_pow, ← pow_mul, sq]
        ring
      rw [hReq]
      exact Nat.mul_le_mul_right _ h4
    calc 4 * ((2 * d * t) ^ s * k ^ (s ^ 2) * N)
        = (4 * ((2 * d * t) ^ s * k ^ (s ^ 2))) * N := by ring
      _ ≤ R ^ s * N := Nat.mul_le_mul_right N hRs
  have hposRN : 0 < R ^ s * N := Nat.mul_pos (Nat.pow_pos hR_pos) hN_pos
  omega

end CoreSupersaturation

/-! ### 3. Partial Chromatic Peeling and Colour-Dense Subsets -/

section ColourDense

private def peelCore (M₀ t b : ℕ) : ℕ → ℕ
  | 0 => b + M₀
  | r + 1 => b + t * (peelCore M₀ t b r + 1)

private lemma peelCore_le_succ {M₀ t b : ℕ} (ht1 : 1 ≤ t) (r : ℕ) :
    peelCore M₀ t b r ≤ peelCore M₀ t b (r + 1) := by
  simp only [peelCore]
  have : peelCore M₀ t b r + 1 ≤ t * (peelCore M₀ t b r + 1) :=
    Nat.le_mul_of_pos_left _ (by omega)
  omega

private lemma peelCore_mono {M₀ t b : ℕ} (ht1 : 1 ≤ t) :
    Monotone (peelCore M₀ t b) :=
  monotone_nat_of_le_succ (peelCore_le_succ ht1)

private lemma peelCore_add_le {M₀ t b : ℕ} (ht2 : 2 ≤ t) (r : ℕ) :
    peelCore M₀ t b r + b + 2 ≤ 2 * t ^ r * b + t ^ r * (M₀ + 2) := by
  induction r with
  | zero => simp [peelCore]; omega
  | succ r ih =>
    simp only [peelCore]
    have h2b : 2 * b ≤ t * b := Nat.mul_le_mul_right b ht2
    have hstep : b + t * (peelCore M₀ t b r + 1) + b + 2 ≤
        t * (peelCore M₀ t b r + b + 2) := by
      have : t * (peelCore M₀ t b r + b + 2) =
          t * peelCore M₀ t b r + t * b + 2 * t := by ring
      have : b + t * (peelCore M₀ t b r + 1) + b + 2 =
          t * peelCore M₀ t b r + 2 * b + (t + 2) := by ring
      omega
    calc b + t * (peelCore M₀ t b r + 1) + b + 2
        ≤ t * (peelCore M₀ t b r + b + 2) := hstep
      _ ≤ t * (2 * t ^ r * b + t ^ r * (M₀ + 2)) := Nat.mul_le_mul_left t ih
      _ = 2 * t ^ (r + 1) * b + t ^ (r + 1) * (M₀ + 2) := by rw [pow_succ']; ring

private lemma two_mul_le_two_pow : ∀ d : ℕ, 2 ≤ d → 2 * d ≤ 2 ^ d := by
  intro d hd
  induction d with
  | zero => omega
  | succ d ih =>
    rcases eq_or_lt_of_le hd with heq | hlt
    · have : d = 1 := by omega
      subst this; norm_num
    · have ih' := ih (by omega)
      have h2 : 2 ≤ 2 ^ d := le_trans (by omega) ih'
      rw [pow_succ]; omega

private lemma three_mul_add_two_le_four_pow : ∀ d : ℕ, 2 ≤ d → 3 * d + 2 ≤ 4 ^ d := by
  intro d hd
  induction d with
  | zero => omega
  | succ d ih =>
    rcases eq_or_lt_of_le hd with heq | hlt
    · have : d = 1 := by omega
      subst this; norm_num
    · have ih' := ih (by omega)
      rw [pow_succ]; omega

private lemma twoPoolThreshold_add_two_le {s d t : ℕ} (hs : 2 ≤ s) (hd : 2 ≤ d) (ht2 : 2 ≤ t) :
    twoPoolThreshold s d t + 2 ≤ 2 ^ (s ^ (2 * d + 2)) * t ^ (d * s + s ^ 2 + s) := by
  have h1 : 2 ≤ (2 * d * t) ^ s * ((d + 1) * t) ^ (s ^ 2 + s) := by
    have ha : 2 ≤ (2 * d * t) ^ s :=
      le_trans (by nlinarith) (le_self_pow₀ (by nlinarith) (by omega))
    have hb : 1 ≤ ((d + 1) * t) ^ (s ^ 2 + s) := Nat.one_le_pow _ _ (by nlinarith)
    exact le_trans ha (Nat.le_mul_of_pos_right _ hb)
  have hfour : twoPoolThreshold s d t + 2 ≤
      4 * (2 * d) ^ s * (d + 1) ^ (s ^ 2 + s) * t ^ (s ^ 2 + 2 * s) := by
    have hsplit : (2 * d * t) ^ s * ((d + 1) * t) ^ (s ^ 2 + s) =
        (2 * d) ^ s * (d + 1) ^ (s ^ 2 + s) * t ^ (s ^ 2 + 2 * s) := by
      have hexp : t ^ s * t ^ (s ^ 2 + s) = t ^ (s ^ 2 + 2 * s) := by
        rw [← pow_add]; congr 1; ring
      calc (2 * d * t) ^ s * ((d + 1) * t) ^ (s ^ 2 + s)
          = ((2 * d) ^ s * t ^ s) * ((d + 1) ^ (s ^ 2 + s) * t ^ (s ^ 2 + s)) := by
            rw [mul_pow (2 * d) t, mul_pow (d + 1) t]
        _ = (2 * d) ^ s * (d + 1) ^ (s ^ 2 + s) * (t ^ s * t ^ (s ^ 2 + s)) := by ring
        _ = (2 * d) ^ s * (d + 1) ^ (s ^ 2 + s) * t ^ (s ^ 2 + 2 * s) := by rw [hexp]
    dsimp only [twoPoolThreshold]
    calc 3 * (2 * d * t) ^ s * ((d + 1) * t) ^ (s ^ 2 + s) + 2
        = 3 * ((2 * d * t) ^ s * ((d + 1) * t) ^ (s ^ 2 + s)) + 2 := by ring
      _ ≤ 3 * ((2 * d * t) ^ s * ((d + 1) * t) ^ (s ^ 2 + s)) +
            ((2 * d * t) ^ s * ((d + 1) * t) ^ (s ^ 2 + s)) := Nat.add_le_add_left h1 _
      _ = 4 * ((2 * d * t) ^ s * ((d + 1) * t) ^ (s ^ 2 + s)) := by ring
      _ = 4 * ((2 * d) ^ s * (d + 1) ^ (s ^ 2 + s) * t ^ (s ^ 2 + 2 * s)) := by rw [hsplit]
      _ = 4 * (2 * d) ^ s * (d + 1) ^ (s ^ 2 + s) * t ^ (s ^ 2 + 2 * s) := by ring
  have h2d : 2 * d ≤ 2 ^ d := two_mul_le_two_pow d hd
  have hd1 : d + 1 ≤ 2 ^ d := le_trans (by omega) h2d
  have hcoeff : 4 * (2 * d) ^ s * (d + 1) ^ (s ^ 2 + s) ≤ 2 ^ (s ^ (2 * d + 2)) := by
    have hexp_le : 2 + d * s + d * (s ^ 2 + s) ≤ s ^ (2 * d + 2) := by
      have h4d : 3 * d + 2 ≤ 4 ^ d := three_mul_add_two_le_four_pow d hd
      have hs2_ge : 4 ≤ s ^ 2 := by nlinarith
      have h4_le_s2d : 4 ^ d ≤ s ^ (2 * d) := by
        rw [pow_mul]
        exact Nat.pow_le_pow_left hs2_ge d
      have hds : d * s ≤ d * s ^ 2 := Nat.mul_le_mul_left d (by nlinarith)
      have h2_le : 2 ≤ 2 * s ^ 2 := by nlinarith
      calc 2 + d * s + d * (s ^ 2 + s)
          = 2 + d * s ^ 2 + 2 * (d * s) := by ring
        _ ≤ 2 * s ^ 2 + d * s ^ 2 + 2 * (d * s ^ 2) := by omega
        _ = (3 * d + 2) * s ^ 2 := by ring
        _ ≤ 4 ^ d * s ^ 2 := Nat.mul_le_mul_right _ h4d
        _ ≤ s ^ (2 * d) * s ^ 2 := Nat.mul_le_mul_right _ h4_le_s2d
        _ = s ^ (2 * d + 2) := (pow_add s (2 * d) 2).symm
    calc 4 * (2 * d) ^ s * (d + 1) ^ (s ^ 2 + s)
        ≤ 2 ^ 2 * (2 ^ d) ^ s * (2 ^ d) ^ (s ^ 2 + s) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left h2d s))
            (Nat.pow_le_pow_left hd1 (s ^ 2 + s))
      _ = 2 ^ (2 + d * s + d * (s ^ 2 + s)) := by
          rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
      _ ≤ 2 ^ (s ^ (2 * d + 2)) := Nat.pow_le_pow_right (by omega) hexp_le
  have htpow : t ^ (s ^ 2 + 2 * s) ≤ t ^ (d * s + s ^ 2 + s) := by
    refine Nat.pow_le_pow_right (by omega) ?_
    have : 2 * s ≤ d * s := Nat.mul_le_mul_right s hd
    omega
  exact hfour.trans (Nat.mul_le_mul hcoeff htpow)

private lemma exists_indepSet_peelCore {V : Type*} [Finite V] {G : SimpleGraph V}
    {s d t : ℕ} {f : Polynomial ℤ} (hA : HypothesisA s d f)
    (hG : G.IsInducedSubgraphFree (SimpleGraph.radiusTwoTree s s))
    (ht2 : 2 ≤ t) (ht : completeEquipartiteNum G (d + 1) < t)
    {L : Fin s → Finset V} (hLdisj : Pairwise (fun i j ↦ Disjoint (L i) (L j)))
    (hchi : ∀ i, ¬ (G.induce (L i : Set V)).Colorable
      (peelCore (twoPoolThreshold s d t) t (hA.bound t) (s * (s - 2)))) :
    ∃ b : Fin s → Fin s → V,
      (∀ i k, b i k ∈ L i) ∧
      (∀ i, Function.Injective (b i)) ∧
      (∀ i j k₁ k₂, ¬ G.Adj (b i k₁) (b j k₂)) := by
  classical
  have hs := hA.hs
  have hd := hA.hd
  have ht1 : 1 ≤ t := by omega
  set M₀ : ℕ := twoPoolThreshold s d t
  set Rsteps : ℕ := s * (s - 2)
  have hst_le_M₀ : s * t ≤ M₀ := by
    have hs_le : s ≤ (2 * d * t) ^ s := by
      calc s ≤ 2 ^ s := Nat.le_of_lt Nat.lt_two_pow_self
        _ ≤ (2 * d * t) ^ s := Nat.pow_le_pow_left (by nlinarith) s
    have ht_le : t ≤ ((d + 1) * t) ^ (s ^ 2 + s) :=
      le_trans (Nat.le_mul_of_pos_left t (by omega))
        (le_self_pow₀ (by nlinarith) (by nlinarith))
    calc s * t ≤ (2 * d * t) ^ s * ((d + 1) * t) ^ (s ^ 2 + s) := Nat.mul_le_mul hs_le ht_le
      _ ≤ 3 * ((2 * d * t) ^ s * ((d + 1) * t) ^ (s ^ 2 + s)) :=
          Nat.le_mul_of_pos_left _ (by omega)
      _ = M₀ := by dsimp only [M₀, twoPoolThreshold]; ring
  have hstep : ∀ r ≤ Rsteps,
      ∃ (X M : Fin s → Finset V),
        (∀ q, X q ⊆ L q) ∧
        (∀ q, q.1 < s - 2 → (X q).card ≤ s) ∧
        (∀ q, s - 2 ≤ q.1 → X q = ∅) ∧
        (∑ q : Fin s, (X q).card = r) ∧
        (∀ p q, ∀ u ∈ X p, ∀ v ∈ X q, ¬ G.Adj u v) ∧
        (∀ q, M q ⊆ L q) ∧
        (∀ q, Disjoint (M q) (X q)) ∧
        (∀ p q, ∀ u ∈ X p, ∀ y ∈ M q, ¬ G.Adj u y) ∧
        (∀ q, ¬ (G.induce (M q : Set V)).Colorable
          (peelCore M₀ t (hA.bound t) (Rsteps - r))) := by
    intro r hr
    induction r with
    | zero =>
      refine ⟨fun _ ↦ ∅, L, fun _ ↦ Finset.empty_subset _, fun _ _ ↦ Nat.zero_le s,
        fun _ _ ↦ rfl, by simp, fun _ _ _ hu ↦ (Finset.notMem_empty _ hu).elim,
        fun _ ↦ Finset.Subset.rfl, fun _ ↦ Finset.disjoint_empty_right _,
        fun _ _ _ hu ↦ (Finset.notMem_empty _ hu).elim,
        fun q ↦ by simpa using hchi q⟩
    | succ r ih =>
      obtain ⟨X, M, hXsub, hXle, hXemp, hXsum, hXind, hMsub, hdisj, hXM, hMchi⟩ :=
        ih (Nat.le_of_succ_le hr)
      have hq₀ : ∃ q₀ : Fin s, q₀.1 < s - 2 ∧ (X q₀).card < s := by
        by_contra hall
        push Not at hall
        let pref : Finset (Fin s) := Finset.univ.filter (fun q : Fin s ↦ q.1 < s - 2)
        have hpref_card : pref.card = s - 2 := by
          have hbij : pref.card = (Finset.range (s - 2)).card := by
            refine Finset.card_bij (fun q _ ↦ q.1) ?_ ?_ ?_
            · intro q hq; exact Finset.mem_range.mpr (Finset.mem_filter.mp hq).2
            · intro q₁ _ q₂ _ h; exact Fin.ext h
            · intro n hn
              have hn' := Finset.mem_range.mp hn
              exact ⟨⟨n, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn'⟩, rfl⟩
          simpa using hbij
        have hge : Rsteps ≤ ∑ q : Fin s, (X q).card := by
          calc Rsteps = (s - 2) * s := Nat.mul_comm s (s - 2)
            _ = ∑ _q ∈ pref, s := by rw [Finset.sum_const, smul_eq_mul, hpref_card]
            _ ≤ ∑ q ∈ pref, (X q).card :=
                Finset.sum_le_sum fun q hq ↦ hall q (Finset.mem_filter.mp hq).2
            _ ≤ ∑ q : Fin s, (X q).card :=
                Finset.sum_le_sum_of_subset (Finset.subset_univ pref)
        omega
      obtain ⟨q₀, hq₀lt_idx, hq₀lt⟩ := hq₀
      set c_next := peelCore M₀ t (hA.bound t) (Rsteps - (r + 1))
      set c_curr := peelCore M₀ t (hA.bound t) (Rsteps - r)
      have hc_eq : c_curr = hA.bound t + t * (c_next + 1) := by
        dsimp only [c_curr, c_next]
        rw [show Rsteps - r = (Rsteps - (r + 1)) + 1 by omega]
        rfl
      let bad : Fin s → Finset V := fun p ↦
        (M q₀).filter (fun x ↦
          (G.induce (((M p).filter (fun y ↦ y ≠ x ∧ ¬ G.Adj x y) : Finset V) : Set V)).Colorable
            c_next)
      have hbad_lt : ∀ p : Fin s, (bad p).card < t := by
        intro p
        by_contra hge
        push Not at hge
        obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hge
        let U : Set V := {v : V | v ∈ M p ∧ v ∉ T ∧ ∀ x ∈ T, G.Adj x v}
        have hU_tau : completeEquipartiteNum (G.induce U) d < t :=
          completeEquipartiteNum_induce_lt_of_complete_to hTcard (fun _ hv ↦ hv.2.2) ht
        have hU_col : (G.induce U).Colorable (hA.bound t) :=
          hA.colorable_induce_of_lt hG hU_tau
        have hT_col : (G.induce (T : Set V)).Colorable t :=
          SimpleGraph.colorable_induce_of_natCard_le
            (by rw [Nat.card_coe_set_eq, Set.ncard_coe_finset, hTcard])
        have hRest_col :
            (G.induce (⋃ x ∈ T,
              (((M p).filter (fun y ↦ y ≠ x ∧ ¬ G.Adj x y) : Finset V) : Set V))).Colorable
              (t * c_next) := by
          have h := SimpleGraph.colorable_induce_of_subset_biUnion (G := G)
            (c := fun _ ↦ c_next) Set.Subset.rfl
            fun x hx ↦ (Finset.mem_filter.mp (hTsub hx)).2
          simpa [Finset.sum_const, smul_eq_mul, hTcard] using h
        have hcov : (M p : Set V) ⊆ U ∪ ((T : Set V) ∪
            ⋃ x ∈ T, (((M p).filter (fun y ↦ y ≠ x ∧ ¬ G.Adj x y) : Finset V) : Set V)) := by
          intro v hv
          by_cases hvT : v ∈ T
          · exact Or.inr (Or.inl hvT)
          · by_cases hall : ∀ x ∈ T, G.Adj x v
            · exact Or.inl ⟨hv, hvT, hall⟩
            · push Not at hall
              obtain ⟨x, hxT, hna⟩ := hall
              have hvne : v ≠ x := fun heq ↦ hvT (heq ▸ hxT)
              exact Or.inr (Or.inr (Set.mem_biUnion hxT
                (Finset.mem_filter.mpr ⟨hv, hvne, hna⟩)))
        have hMp_col : (G.induce (M p : Set V)).Colorable (hA.bound t + (t + t * c_next)) :=
          SimpleGraph.colorable_induce_of_subset_union hcov hU_col
            (SimpleGraph.colorable_induce_of_subset_union Set.Subset.rfl hT_col hRest_col)
        have hsum_eq : hA.bound t + (t + t * c_next) = c_curr := by rw [hc_eq]; ring
        rw [hsum_eq] at hMp_col
        exact hMchi p hMp_col
      let Bad : Finset V := (Finset.univ : Finset (Fin s)).biUnion bad
      have hBad_lt : Bad.card < (M q₀).card := by
        have hBad_le : Bad.card ≤ s * t := by
          calc Bad.card ≤ ∑ p : Fin s, (bad p).card := Finset.card_biUnion_le
            _ ≤ ∑ _p : Fin s, t := Finset.sum_le_sum fun p _ ↦ (hbad_lt p).le
            _ = s * t := by simp
        have hst_le : s * t ≤ c_curr :=
          (hst_le_M₀.trans (Nat.le_add_left M₀ (hA.bound t))).trans
            (peelCore_mono ht1 (Nat.zero_le _))
        have hMq₀_gt : c_curr < (M q₀).card := card_gt_of_not_colorable (hMchi q₀)
        omega
      obtain ⟨x, hxMq₀, hxnotBad⟩ := Finset.exists_mem_notMem_of_card_lt_card hBad_lt
      have hxnotX : x ∉ X q₀ := Finset.disjoint_left.mp (hdisj q₀) hxMq₀
      let X' : Fin s → Finset V := fun q ↦ if q = q₀ then insert x (X q₀) else X q
      let M' : Fin s → Finset V := fun q ↦ (M q).filter (fun y ↦ y ≠ x ∧ ¬ G.Adj x y)
      refine ⟨X', M', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro q; dsimp only [X']; split_ifs with hq
        · rw [hq]; exact Finset.insert_subset (hMsub q₀ hxMq₀) (hXsub q₀)
        · exact hXsub q
      · intro q hqlt; dsimp only [X']; split_ifs with hq
        · rw [Finset.card_insert_of_notMem hxnotX]; omega
        · exact hXle q hqlt
      · intro q hqge; dsimp only [X']; split_ifs with hq
        · subst hq; omega
        · exact hXemp q hqge
      · have hsum : ∑ q : Fin s, (X' q).card = (∑ q : Fin s, (X q).card) + 1 := by
          have h1 := (Finset.add_sum_erase (s := Finset.univ) (f := fun q ↦ (X' q).card)
            (a := q₀) (Finset.mem_univ q₀)).symm
          have h2 := (Finset.add_sum_erase (s := Finset.univ) (f := fun q ↦ (X q).card)
            (a := q₀) (Finset.mem_univ q₀)).symm
          rw [h1, h2]
          have hrest : ∑ q ∈ Finset.univ.erase q₀, (X' q).card =
              ∑ q ∈ Finset.univ.erase q₀, (X q).card := by
            refine Finset.sum_congr rfl fun q hq ↦ ?_
            have hne : q ≠ q₀ := (Finset.mem_erase.mp hq).1
            simp [X', hne]
          rw [hrest]
          have hq₀card : (X' q₀).card = (X q₀).card + 1 := by
            simp [X', Finset.card_insert_of_notMem hxnotX]
          omega
        omega
      · intro p q u hu v hv
        dsimp only [X'] at hu hv
        have hu' : u = x ∨ u ∈ X p := by
          split_ifs at hu with hp
          · rcases Finset.mem_insert.mp hu with hu_eq | huX
            · exact Or.inl hu_eq
            · exact Or.inr (hp ▸ huX)
          · exact Or.inr hu
        have hv' : v = x ∨ v ∈ X q := by
          split_ifs at hv with hq
          · rcases Finset.mem_insert.mp hv with hv_eq | hvX
            · exact Or.inl hv_eq
            · exact Or.inr (hq ▸ hvX)
          · exact Or.inr hv
        rcases hu' with hu_eq | huX <;> rcases hv' with hv_eq | hvX
        · rw [hu_eq, hv_eq]; exact G.loopless.irrefl x
        · rw [hu_eq]; exact fun hadj ↦ hXM q q₀ v hvX x hxMq₀ hadj.symm
        · rw [hv_eq]; exact hXM p q₀ u huX x hxMq₀
        · exact hXind p q u huX v hvX
      · intro q; exact (Finset.filter_subset _ (M q)).trans (hMsub q)
      · intro q
        refine Finset.disjoint_left.mpr fun y hyM' hyX' ↦ ?_
        have hyM : y ∈ M q := (Finset.mem_filter.mp hyM').1
        have hyne : y ≠ x := (Finset.mem_filter.mp hyM').2.1
        dsimp only [X'] at hyX'
        split_ifs at hyX' with hq
        · rcases Finset.mem_insert.mp hyX' with hy_eq | hyX
          · exact hyne hy_eq
          · exact Finset.disjoint_left.mp (hdisj q) hyM (hq ▸ hyX)
        · exact Finset.disjoint_left.mp (hdisj q) hyM hyX'
      · intro p q u hu y hy
        have hyM : y ∈ M q := (Finset.mem_filter.mp hy).1
        have hyna : ¬ G.Adj x y := (Finset.mem_filter.mp hy).2.2
        dsimp only [X'] at hu
        split_ifs at hu with hp
        · rcases Finset.mem_insert.mp hu with hu_eq | huX
          · rw [hu_eq]; exact hyna
          · exact hXM p q u (hp ▸ huX) y hyM
        · exact hXM p q u hu y hyM
      · intro q hcol
        exact hxnotBad (Finset.mem_biUnion.mpr
          ⟨q, Finset.mem_univ q, Finset.mem_filter.mpr ⟨hxMq₀, hcol⟩⟩)
  obtain ⟨X, M, hXsub, hXle, hXemp, hXsum, hXind, hMsub, _, hXM, hMchi⟩ := hstep Rsteps le_rfl
  let i₁ : Fin s := ⟨s - 2, by omega⟩
  let i₂ : Fin s := ⟨s - 1, by omega⟩
  have hi₁₂ : i₁ ≠ i₂ := by
    intro h
    have hv := congrArg Fin.val h
    dsimp only [i₁, i₂] at hv
    omega
  have hMdisj : Disjoint (M i₁) (M i₂) :=
    Finset.disjoint_of_subset_left (hMsub i₁) (Finset.disjoint_of_subset_right (hMsub i₂)
      (hLdisj hi₁₂))
  have hMchi₁ : ¬ (G.induce (M i₁ : Set V)).Colorable (hA.bound t + M₀) := by
    simpa [peelCore] using hMchi i₁
  have hMchi₂ : ¬ (G.induce (M i₂ : Set V)).Colorable (hA.bound t + M₀) := by
    simpa [peelCore] using hMchi i₂
  obtain ⟨Y₁, Y₂, hY₁M, hY₂M, hY₁card, hY₂card, hYind⟩ :=
    exists_indepSet_two_pools hA hG ht2 ht hMdisj hMchi₁ hMchi₂
  have hXeq : ∀ q : Fin s, q.1 < s - 2 → (X q).card = s := by
    intro q hqlt
    by_contra hne
    let pref : Finset (Fin s) := Finset.univ.filter (fun p : Fin s ↦ p.1 < s - 2)
    have hpref_card : pref.card = s - 2 := by
      have hbij : pref.card = (Finset.range (s - 2)).card := by
        refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
        · intro p hp; exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
        · intro p₁ _ p₂ _ h; exact Fin.ext h
        · intro n hn
          have hn' := Finset.mem_range.mp hn
          exact ⟨⟨n, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn'⟩, rfl⟩
      simpa using hbij
    have hsum_eq : ∑ p : Fin s, (X p).card = ∑ p ∈ pref, (X p).card := by
      symm
      refine Finset.sum_subset (Finset.subset_univ pref) fun p _ hp ↦ ?_
      have hnot := Finset.mem_filter.not.mp hp
      push Not at hnot
      have hge : s - 2 ≤ p.1 := by have := hnot (Finset.mem_univ p); omega
      simp [hXemp p hge]
    have hlt : (X q).card < s := lt_of_le_of_ne (hXle q hqlt) hne
    have hsumlt : ∑ p ∈ pref, (X p).card < ∑ _p ∈ pref, s :=
      Finset.sum_lt_sum (fun p hp ↦ hXle p (Finset.mem_filter.mp hp).2)
        ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hqlt⟩, hlt⟩
    rw [Finset.sum_const, smul_eq_mul, hpref_card, Nat.mul_comm (s - 2) s] at hsumlt
    omega
  let Z : Fin s → Finset V := fun q ↦
    if q.1 < s - 2 then X q else if q = i₁ then Y₁ else Y₂
  have hZsub : ∀ q, Z q ⊆ L q := by
    intro q
    dsimp only [Z]
    split_ifs with h1 h2
    · exact hXsub q
    · rw [h2]; exact hY₁M.trans (hMsub i₁)
    · have hq2 : q = i₂ := Fin.ext (by
        have hne : q.1 ≠ s - 2 := fun h ↦ h2 (Fin.ext h)
        change q.1 = s - 1
        omega)
      rw [hq2]; exact hY₂M.trans (hMsub i₂)
  have hZcard : ∀ q, (Z q).card = s := by
    intro q
    dsimp only [Z]
    split_ifs with h1 h2
    · exact hXeq q h1
    · exact hY₁card
    · exact hY₂card
  have hZind : ∀ p q, ∀ u ∈ Z p, ∀ v ∈ Z q, ¬ G.Adj u v := by
    intro p q u hu v hv hadj
    dsimp only [Z] at hu hv
    split_ifs at hu with hp1 hp2 <;> split_ifs at hv with hq1 hq2
    · exact hXind p q u hu v hv hadj
    · exact hXM p i₁ u hu v (hY₁M hv) hadj
    · exact hXM p i₂ u hu v (hY₂M hv) hadj
    · exact hXM q i₁ v hv u (hY₁M hu) hadj.symm
    · exact hYind (Or.inl hu) (Or.inl hv) hadj.ne hadj
    · exact hYind (Or.inl hu) (Or.inr hv) hadj.ne hadj
    · exact hXM q i₂ v hv u (hY₂M hu) hadj.symm
    · exact hYind (Or.inr hu) (Or.inl hv) hadj.ne hadj
    · exact hYind (Or.inr hu) (Or.inr hv) hadj.ne hadj
  refine ⟨fun q k ↦ ((Z q).equivFinOfCardEq (hZcard q) |>.symm k).1,
    fun q k ↦ hZsub q ((Z q).equivFinOfCardEq (hZcard q) |>.symm k).2,
    fun q ↦ Subtype.val_injective.comp ((Z q).equivFinOfCardEq (hZcard q)).symm.injective,
    fun q₁ q₂ k₁ k₂ ↦ hZind q₁ q₂ _ ((Z q₁).equivFinOfCardEq (hZcard q₁) |>.symm k₁).2
      _ ((Z q₂).equivFinOfCardEq (hZcard q₂) |>.symm k₂).2⟩

/-- **Tightened colour-dense subset theorem ( with `w ^ (2 * s - 1)`).**
Under `HypothesisA`, let `G` be a finite induced-$H_s$-free graph with
`completeEquipartiteNum G (d + 1) < t`, let `C` be a stable `(w, d)`-core (`1 ≤ w`), and let `P`
be a finset of vertices each having at least `t ^ (s - 1)` neighbors in some part of `C`. Then
`G.induce P` is
`(s * d ^ 2 * w ^ (2 * s - 1) * (hA.bound t + 2 ^ (s ^ (2 * d + 2)) * t ^ (d * s + s ^ 2 + s)))`-
colorable. -/
theorem colourdense_tight {V : Type*} [Finite V] {G : SimpleGraph V}
    {s d t w : ℕ} {f : Polynomial ℤ}
    (hA : HypothesisA s d f)
    (hG : G.IsInducedSubgraphFree (SimpleGraph.radiusTwoTree s s))
    (ht : completeEquipartiteNum G (d + 1) < t) (hw : 1 ≤ w)
    {C : G.CompleteEquipartiteSubgraph d w} (hC : IsStableCore G w d C)
    {P : Finset V}
    (hP_nbr : ∀ v ∈ P, ∃ A ∈ C.parts,
      t ^ (s - 1) ≤ ({a : V | a ∈ A ∧ G.Adj v a} : Set V).ncard) :
    (G.induce (P : Set V)).Colorable
      (s * d ^ 2 * w ^ (2 * s - 1) *
        (hA.bound t + 2 ^ (s ^ (2 * d + 2)) * t ^ (d * s + s ^ 2 + s))) := by
  classical
  have hs := hA.hs
  have hd := hA.hd
  have ht1 : 1 ≤ t := by omega
  set Q : ℕ := hA.bound t + 2 ^ (s ^ (2 * d + 2)) * t ^ (d * s + s ^ 2 + s)
  by_cases hPemp : P = ∅
  · subst hPemp
    have : IsEmpty ((∅ : Finset V) : Set V) := by simp
    exact SimpleGraph.Colorable.of_isEmpty _
  obtain ⟨vP, hvP⟩ := Finset.nonempty_iff_ne_empty.mpr hPemp
  have hP_nbr' : ∀ v ∈ P, ∃ A ∈ C.parts, t ^ (s - 1) ≤ (A.filter (G.Adj v)).card := by
    intro v hv
    obtain ⟨A, hA_part, hdeg⟩ := hP_nbr v hv
    have hEq : ({a : V | a ∈ A ∧ G.Adj v a} : Set V) =
        ((A.filter (G.Adj v) : Finset V) : Set V) := by
      ext a; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter]
    rw [hEq, Set.ncard_coe_finset] at hdeg
    exact ⟨A, hA_part, hdeg⟩
  have hts1_le_w : t ^ (s - 1) ≤ w := by
    obtain ⟨A, hA_part, hdeg⟩ := hP_nbr' vP hvP
    exact hdeg.trans ((Finset.card_filter_le A (G.Adj vP)).trans (C.card_mem_parts hA_part).le)
  rcases eq_or_lt_of_le ht1 with rfl | ht2_lt
  · have hcov : (P : Set V) ⊆ ⋃ a ∈ C.verts, ({v : V | v ∈ P ∧ G.Adj a v} : Set V) := by
      intro v hv
      obtain ⟨A, hA_part, hdeg⟩ := hP_nbr' v hv
      have hpos : 0 < (A.filter (G.Adj v)).card := by simpa using hdeg
      obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
      obtain ⟨haA, hva⟩ := Finset.mem_filter.mp ha
      exact Set.mem_biUnion (C.mem_verts.mpr ⟨A, hA_part, haA⟩) ⟨hv, hva.symm⟩
    have hcol := SimpleGraph.colorable_induce_of_subset_biUnion (G := G)
      (c := fun _ ↦ hA.bound 1) hcov fun a _ ↦ by
        have hTcard : ({a} : Finset V).card = 1 := Finset.card_singleton a
        have htau := completeEquipartiteNum_induce_commonNeighbors_lt (P : Set V) hTcard ht
        have hEq : ({v : V | v ∈ (P : Set V) ∧ ∀ x ∈ ({a} : Finset V), G.Adj x v} : Set V) =
            ({v : V | v ∈ P ∧ G.Adj a v} : Set V) := by
          ext v; simp
        rw [hEq] at htau
        exact hA.colorable_induce_of_lt hG htau
    rw [Finset.sum_const, smul_eq_mul, C.card_verts] at hcol
    have hle : d * w * hA.bound 1 ≤ s * d ^ 2 * w ^ (2 * s - 1) * Q := by
      have hd_le : d ≤ s * d ^ 2 := by nlinarith
      have hw_le : w ≤ w ^ (2 * s - 1) := le_self_pow₀ hw (by omega)
      have hb_le : hA.bound 1 ≤ Q := Nat.le_add_right _ _
      calc d * w * hA.bound 1 ≤ (s * d ^ 2) * w ^ (2 * s - 1) * Q :=
            Nat.mul_le_mul (Nat.mul_le_mul hd_le hw_le) hb_le
        _ = s * d ^ 2 * w ^ (2 * s - 1) * Q := by ring
    exact hcol.mono hle
  · have ht2 : 2 ≤ t := ht2_lt
    set M₀ : ℕ := twoPoolThreshold s d t
    set r : ℕ := s * (s - 2)
    set l : ℕ := peelCore M₀ t (hA.bound t) r
    have ht_le_w : t ≤ w := (le_self_pow₀ ht1 (by omega)).trans hts1_le_w
    have hpart_col : ∀ A ∈ C.parts,
        (G.induce ((P.filter (fun v ↦ t ^ (s - 1) ≤ (A.filter (G.Adj v)).card) : Finset V) :
          Set V)).Colorable (1 + hA.bound t + t * (s * w ^ s * l)) := by
      intro A hA_part
      let PA : Finset V := P.filter (fun v ↦ t ^ (s - 1) ≤ (A.filter (G.Adj v)).card)
      obtain ⟨A', hA'_part, hA'ne, _⟩ := hC.exists_other_part hd hw A
      have ht_le_A' : t ≤ A'.card := by rw [C.card_mem_parts hA'_part]; exact ht_le_w
      obtain ⟨T, hTA', hTcard⟩ := Finset.exists_subset_card_eq ht_le_A'
      have hcol_T : (G.induce ({v : V | v ∈ PA ∧ v ∈ T} : Set V)).Colorable 1 := by
        refine ⟨⟨fun _ ↦ 0, fun {u v} hadj ↦ ?_⟩⟩
        exact (hC.not_adj_of_mem_same_part hA'_part (hTA' u.2.2) (hTA' v.2.2) hadj).elim
      have hcol_compl :
          (G.induce ({v : V | v ∈ (PA : Set V) ∧ ∀ x ∈ T, G.Adj x v} : Set V)).Colorable
            (hA.bound t) :=
        hA.colorable_induce_of_lt hG
          (completeEquipartiteNum_induce_commonNeighbors_lt (PA : Set V) hTcard ht)
      have hcol_B : ∀ v₀ ∈ T,
          (G.induce ((PA.filter (fun v ↦ v₀ ≠ v ∧ ¬ G.Adj v v₀) : Finset V) : Set V)).Colorable
            (s * w ^ s * l) := by
        intro v₀ hv₀T
        let B : Finset V := PA.filter (fun v ↦ v₀ ≠ v ∧ ¬ G.Adj v v₀)
        by_contra hBchi
        have hBchi' : ¬ (G.induce (B : Set V)).Colorable (s * A.card ^ s * l) := by
          rwa [C.card_mem_parts hA_part]
        have hcommon : ∀ S ⊆ A, S.card = t →
            (G.induce ({v : V | v ∈ B ∧ ∀ a ∈ S, G.Adj a v} : Set V)).Colorable l := by
          intro S _ hScard
          have htau := completeEquipartiteNum_induce_commonNeighbors_lt (B : Set V) hScard ht
          exact (hA.colorable_induce_of_lt hG htau).mono
            ((Nat.le_add_right (hA.bound t) M₀).trans (peelCore_mono ht1 (Nat.zero_le r)))
        have hdeg : ∀ v ∈ B, t ^ (s - 1) ≤ ({a : V | a ∈ A ∧ G.Adj v a} : Set V).ncard := by
          intro v hv
          have hEq : ({a : V | a ∈ A ∧ G.Adj v a} : Set V) =
              ((A.filter (G.Adj v) : Finset V) : Set V) := by
            ext a; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter]
          rw [hEq, Set.ncard_coe_finset]
          exact (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
        obtain ⟨a, L, _, haA, hLB, hLdisj, hLchi, hLadj⟩ :=
          pinkverts_tight G A B (by omega : 1 ≤ s) ht1 hcommon hdeg hBchi'
        obtain ⟨b, hbL, hbinj, hbind⟩ :=
          exists_indepSet_peelCore hA hG ht2 ht hLdisj hLchi
        have hH : SimpleGraph.radiusTwoTree s s ⊴ G :=
          radiusTwoTree_isIndContained_of_witness hs v₀ a b
            (fun i ↦ C.isCompleteBetween hA'_part hA_part hA'ne (hTA' hv₀T) (haA i))
            (fun i j _ ↦ hC.not_adj_of_mem_same_part hA_part (haA i) (haA j))
            (fun i k hadj ↦ (Finset.mem_filter.mp (hLB i (hbL i k))).2.2 hadj.symm)
            (fun i j k ↦ hLadj i j (b j k) (hbL j k))
            hbinj hbind
        exact hG hH
      have hcol_non :
          (G.induce (⋃ v₀ ∈ T,
            ((PA.filter (fun v ↦ v₀ ≠ v ∧ ¬ G.Adj v v₀) : Finset V) : Set V))).Colorable
              (t * (s * w ^ s * l)) := by
        have h := SimpleGraph.colorable_induce_of_subset_biUnion (G := G)
          (c := fun _ ↦ s * w ^ s * l) Set.Subset.rfl hcol_B
        simpa [Finset.sum_const, smul_eq_mul, hTcard] using h
      have hcov_PA : (PA : Set V) ⊆
          ({v : V | v ∈ PA ∧ v ∈ T} : Set V) ∪
            (({v : V | v ∈ (PA : Set V) ∧ ∀ x ∈ T, G.Adj x v} : Set V) ∪
              ⋃ v₀ ∈ T, ((PA.filter (fun v ↦ v₀ ≠ v ∧ ¬ G.Adj v v₀) : Finset V) : Set V)) := by
        intro v hv
        by_cases hvT : v ∈ T
        · exact Or.inl ⟨hv, hvT⟩
        · by_cases hall : ∀ x ∈ T, G.Adj x v
          · exact Or.inr (Or.inl ⟨hv, hall⟩)
          · push Not at hall
            obtain ⟨v₀, hv₀T, hna⟩ := hall
            have hne : v₀ ≠ v := fun heq ↦ hvT (heq ▸ hv₀T)
            exact Or.inr (Or.inr (Set.mem_biUnion hv₀T
              (Finset.mem_filter.mpr ⟨hv, hne, fun h ↦ hna h.symm⟩)))
      have htot := SimpleGraph.colorable_induce_of_subset_union hcov_PA hcol_T
        (SimpleGraph.colorable_induce_of_subset_union Set.Subset.rfl hcol_compl hcol_non)
      rwa [← add_assoc] at htot
    have hcov_P : (P : Set V) ⊆ ⋃ A ∈ C.parts,
        ((P.filter (fun v ↦ t ^ (s - 1) ≤ (A.filter (G.Adj v)).card) : Finset V) : Set V) := by
      intro v hv
      obtain ⟨A, hA_part, hdeg⟩ := hP_nbr' v hv
      exact Set.mem_biUnion hA_part (Finset.mem_filter.mpr ⟨hv, hdeg⟩)
    have hcol_P := SimpleGraph.colorable_induce_of_subset_biUnion (G := G)
      (c := fun _ ↦ 1 + hA.bound t + t * (s * w ^ s * l)) hcov_P hpart_col
    have hCparts : C.parts.card = d := C.card_parts.resolve_right (by omega)
    rw [Finset.sum_const, smul_eq_mul, hCparts] at hcol_P
    have hbound :
        d * (1 + hA.bound t + t * (s * w ^ s * l)) ≤ s * d ^ 2 * w ^ (2 * s - 1) * Q := by
      have hpeel := peelCore_add_le (M₀ := M₀) (t := t) (b := hA.bound t) ht2 r
      have hcoef_pos : 1 ≤ t * s * w ^ s :=
        Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.pow_pos (by omega))
      have hmul_peel :
          1 + hA.bound t + t * (s * w ^ s * l) ≤
            2 * s * w ^ s * t ^ (r + 1) * hA.bound t +
              s * w ^ s * t ^ (r + 1) * (M₀ + 2) := by
        have h1 : 1 + hA.bound t ≤ t * s * w ^ s * (hA.bound t + 2) := by
          calc 1 + hA.bound t ≤ 1 * (hA.bound t + 2) := by omega
            _ ≤ t * s * w ^ s * (hA.bound t + 2) := Nat.mul_le_mul_right _ hcoef_pos
        calc 1 + hA.bound t + t * (s * w ^ s * l)
            ≤ t * s * w ^ s * (hA.bound t + 2) + t * (s * w ^ s * l) :=
              Nat.add_le_add_right h1 _
          _ = t * s * w ^ s * (l + hA.bound t + 2) := by ring
          _ ≤ t * s * w ^ s * (2 * t ^ r * hA.bound t + t ^ r * (M₀ + 2)) :=
              Nat.mul_le_mul_left _ hpeel
          _ = 2 * s * w ^ s * (t * t ^ r) * hA.bound t +
                s * w ^ s * (t * t ^ r) * (M₀ + 2) := by ring
          _ = 2 * s * w ^ s * t ^ (r + 1) * hA.bound t +
                s * w ^ s * t ^ (r + 1) * (M₀ + 2) := by rw [← pow_succ']
      have hr1 : r + 1 = (s - 1) * (s - 1) := by
        dsimp only [r]
        have hs1 : 1 ≤ s := by omega
        zify [hs, hs1]
        ring
      have htr_le : t ^ (r + 1) ≤ w ^ (s - 1) := by
        rw [hr1, pow_mul]
        exact Nat.pow_le_pow_left hts1_le_w (s - 1)
      have hwt_le : w ^ s * t ^ (r + 1) ≤ w ^ (2 * s - 1) := by
        calc w ^ s * t ^ (r + 1) ≤ w ^ s * w ^ (s - 1) := Nat.mul_le_mul_left _ htr_le
          _ = w ^ (s + (s - 1)) := (pow_add w s (s - 1)).symm
          _ = w ^ (2 * s - 1) := by congr 1; omega
      have h2d_le : 2 * d ≤ d ^ 2 := by nlinarith
      have hM₀_le : M₀ + 2 ≤ 2 ^ (s ^ (2 * d + 2)) * t ^ (d * s + s ^ 2 + s) :=
        twoPoolThreshold_add_two_le hs hd ht2
      have hterm_b :
          d * (2 * s * w ^ s * t ^ (r + 1) * hA.bound t) ≤
            s * d ^ 2 * w ^ (2 * s - 1) * hA.bound t := by
        calc d * (2 * s * w ^ s * t ^ (r + 1) * hA.bound t)
            = s * (2 * d) * (w ^ s * t ^ (r + 1)) * hA.bound t := by ring
          _ ≤ s * d ^ 2 * w ^ (2 * s - 1) * hA.bound t :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left s h2d_le) hwt_le)
      have hterm_M :
          d * (s * w ^ s * t ^ (r + 1) * (M₀ + 2)) ≤
            s * d ^ 2 * w ^ (2 * s - 1) * (2 ^ (s ^ (2 * d + 2)) * t ^ (d * s + s ^ 2 + s)) := by
        have hd_le_d2 : d ≤ d ^ 2 := by nlinarith
        calc d * (s * w ^ s * t ^ (r + 1) * (M₀ + 2))
            = s * d * (w ^ s * t ^ (r + 1)) * (M₀ + 2) := by ring
          _ ≤ s * d ^ 2 * w ^ (2 * s - 1) * (2 ^ (s ^ (2 * d + 2)) * t ^ (d * s + s ^ 2 + s)) :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left s hd_le_d2) hwt_le) hM₀_le
      calc d * (1 + hA.bound t + t * (s * w ^ s * l))
          ≤ d * (2 * s * w ^ s * t ^ (r + 1) * hA.bound t +
              s * w ^ s * t ^ (r + 1) * (M₀ + 2)) := Nat.mul_le_mul_left d hmul_peel
        _ = d * (2 * s * w ^ s * t ^ (r + 1) * hA.bound t) +
              d * (s * w ^ s * t ^ (r + 1) * (M₀ + 2)) := mul_add _ _ _
        _ ≤ s * d ^ 2 * w ^ (2 * s - 1) * hA.bound t +
              s * d ^ 2 * w ^ (2 * s - 1) *
                (2 ^ (s ^ (2 * d + 2)) * t ^ (d * s + s ^ 2 + s)) :=
            Nat.add_le_add hterm_b hterm_M
        _ = s * d ^ 2 * w ^ (2 * s - 1) * Q := by dsimp only [Q]; ring
    exact hcol_P.mono hbound

/-- **Colour-dense subset theorem.** Under `HypothesisA`, let `G` be a
finite induced-$H_s$-free graph with `completeEquipartiteNum G (d + 1) < t`, let `C` be a stable
`(w, d)`-core (`1 ≤ w`), and let `P` be a finset of vertices each having at least `t ^ (s - 1)`
neighbors in some part of `C`. Then `G.induce P` is
`(s * d ^ 2 * w ^ (2 * s) * (hA.bound t + 2 ^ (s ^ (2 * d + 2)) * t ^ (d * s + s ^ 2 + s)))`-
colorable. (Strictly generalizes  by dropping the redundant non-neighbor
hypothesis in `C.verts`.) -/
theorem colourdense {V : Type*} [Finite V] {G : SimpleGraph V}
    {s d t w : ℕ} {f : Polynomial ℤ}
    (hA : HypothesisA s d f)
    (hG : G.IsInducedSubgraphFree (SimpleGraph.radiusTwoTree s s))
    (ht : completeEquipartiteNum G (d + 1) < t) (hw : 1 ≤ w)
    {C : G.CompleteEquipartiteSubgraph d w} (hC : IsStableCore G w d C)
    {P : Finset V}
    (hP_nbr : ∀ v ∈ P, ∃ A ∈ C.parts,
      t ^ (s - 1) ≤ ({a : V | a ∈ A ∧ G.Adj v a} : Set V).ncard) :
    (G.induce (P : Set V)).Colorable
      (s * d ^ 2 * w ^ (2 * s) *
        (hA.bound t + 2 ^ (s ^ (2 * d + 2)) * t ^ (d * s + s ^ 2 + s))) := by
  have hs := hA.hs
  have hw_le : w ^ (2 * s - 1) ≤ w ^ (2 * s) := Nat.pow_le_pow_right hw (by omega)
  exact (colourdense_tight hA hG ht hw hC hP_nbr).mono
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hw_le))

/-- Chromatic-number formulation of `colourdense`. -/
theorem colourdense_chromaticNumber {V : Type*} [Finite V] {G : SimpleGraph V}
    {s d t w : ℕ} {f : Polynomial ℤ}
    (hA : HypothesisA s d f)
    (hG : G.IsInducedSubgraphFree (SimpleGraph.radiusTwoTree s s))
    (ht : completeEquipartiteNum G (d + 1) < t) (hw : 1 ≤ w)
    {C : G.CompleteEquipartiteSubgraph d w} (hC : IsStableCore G w d C)
    {P : Finset V}
    (hP_nbr : ∀ v ∈ P, ∃ A ∈ C.parts,
      t ^ (s - 1) ≤ ({a : V | a ∈ A ∧ G.Adj v a} : Set V).ncard) :
    (G.induce (P : Set V)).chromaticNumber ≤
      ((s * d ^ 2 * w ^ (2 * s) *
        (hA.bound t + 2 ^ (s ^ (2 * d + 2)) * t ^ (d * s + s ^ 2 + s)) : ℕ) : ℕ∞) :=
  SimpleGraph.chromaticNumber_le_iff_colorable.mpr (colourdense hA hG ht hw hC hP_nbr)

end ColourDense

end Papers.arxiv_2202_05557
