module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheng Chi, Long-Tu Yuan, "The Turán number
   for the edge blow-up of trees: The missing case", arXiv:2206.05162,
   https://arxiv.org/abs/2206.05162, DOI: https://doi.org/10.1016/j.disc.2023.113370. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_05162.LowerBound

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic.FinCases

/-!
# Characterization of the Decomposition Family $\mathcal{M}(H^{p+1})$ (`arXiv:2206.05162`)

This module formalizes Lemma 2.1 (`lem:decomposition family after splitting`, `main.tex:384-387`)
of Cheng Chi and Long-Tu Yuan's paper (`arXiv:2206.05162`), originally due to Liu (2013), together
with its specializations to bipartite graphs, trees, matchings, and a sharpness counterexample for
isolated vertices, all proved under standard Lean axioms:

1. **Family chromatic number and split decomposability**
   (`familyChromaticNumber_edgeBlowUp_of_colorable`, `isDecompEmbeddable_vertexSplit`): for any
   finite `(p + 1)`-colorable graph `H ≠ ⊥` (`3 ≤ p`),
   `familyChromaticNumber (singletonFamily (H.edgeBlowUp (p + 1))) = ((p + 1 : ℕ) : ℕ∞)`, and
   when `H` is `(p - 1)`-colorable every vertex split `H.vertexSplit S` is decomposably
   embeddable.
2. **Vertex-split extraction** (`isContained_vertexSplit_of_isDecompEmbeddable`): if `H ≠ ⊥` is
   `(p - 1)`-colorable with no isolated vertices and `H.edgeBlowUp (p + 1)` embeds in
   `(M ⊕g I_v) + T(t, p - 1)`, then `H.vertexSplit S ⊑ M` for the split set `S` of vertices of `H`
   mapped into `T(t, p - 1)`.
3. **Characterization of $\mathcal{M}(H^{p+1})$** (`treeBlowUpDecompFamily_eq_vertexSplitFamily`
   and its specializations to bipartite graphs, trees on nontrivial vertex types, and matchings):
   `treeBlowUpDecompFamily H p = vertexSplitFamily H`, and in particular the matching
   `finModelOfFinite (cliqueUnion (fun _ : Fin H.edgeSet.ncard ↦ 2))` belongs to
   `treeBlowUpDecompFamily H p`.
4. **Sharpness counterexample (`K_2 ⊔ K_1`)**
   (`vertexSplit_empty_not_mem_treeBlowUpDecompFamily_k2_sum_k1`): shows that Lemma 2.1 fails
   without the no-isolated-vertex assumption on `H`, since `K_2 ⊔ K_1` lies in
   `vertexSplitFamily (K_2 ⊔ K_1)` via `S = ∅` but not in `treeBlowUpDecompFamily (K_2 ⊔ K_1) 3`,
   so `treeBlowUpDecompFamily (K_2 ⊔ K_1) 3 ≠ vertexSplitFamily (K_2 ⊔ K_1)`.
-/

public section

namespace Papers.arxiv_2206_05162

open SimpleGraph
open scoped Finset

/-! ### 1. Family Chromatic Number and Decomposability of Vertex Splits -/

/-- For a finite graph `H ≠ ⊥`, `3 ≤ p`, and `H.Colorable (p + 1)`, `familyChromaticNumber` of
`singletonFamily (H.edgeBlowUp (p + 1))` equals `((p + 1 : ℕ) : ℕ∞)`. -/
theorem familyChromaticNumber_edgeBlowUp_of_colorable {W : Type*} [Finite W]
    {H : SimpleGraph W} (hH : H ≠ ⊥) {p : ℕ} (hp : 3 ≤ p) (hcol : H.Colorable (p + 1)) :
    familyChromaticNumber (singletonFamily (H.edgeBlowUp (p + 1))) = ((p + 1 : ℕ) : ℕ∞) := by
  let _ : Fintype W := Fintype.ofFinite W
  let _ : Fintype H.edgeSet := Fintype.ofFinite H.edgeSet
  let _ : Finite (W ⊕ (H.edgeSet × Fin (p + 1 - 2))) := Finite.of_fintype _
  rw [familyChromaticNumber_singletonFamily]
  exact chromaticNumber_edgeBlowUp (by omega) hH hcol

/-- Every vertex split `H.vertexSplit S` of a `(p - 1)`-colorable finite graph `H ≠ ⊥` (`3 ≤ p`)
satisfies `IsDecompEmbeddable (singletonFamily (H.edgeBlowUp (p + 1))) (H.vertexSplit S)`. -/
theorem isDecompEmbeddable_vertexSplit {W : Type*} [Finite W] {H : SimpleGraph W}
    (hH : H ≠ ⊥) {p : ℕ} (hp : 3 ≤ p) (hcol : H.Colorable (p - 1)) (S : Set W) :
    IsDecompEmbeddable (singletonFamily (H.edgeBlowUp (p + 1))) (H.vertexSplit S) := by
  let _ : Fintype W := Fintype.ofFinite W
  let _ : Fintype H.edgeSet := Fintype.ofFinite H.edgeSet
  let _ : Finite (W ⊕ (H.edgeSet × Fin (p + 1 - 2))) := Finite.of_fintype _
  obtain ⟨N, hcont⟩ := edgeBlowUp_isContained_vertexSplit_join_turanGraph H hcol S
  have hiso1 : H.vertexSplit S ≃g H.vertexSplit S ⊕g (⊥ : SimpleGraph (Fin 0)) :=
    { toEquiv := (Equiv.sumEmpty _ (Fin 0)).symm
      map_rel_iff' := by
        intro a b
        simp }
  have hcont2 : (H.vertexSplit S).join (turanGraph ((p - 1) * N) (p - 1)) ⊑
      (H.vertexSplit S ⊕g (⊥ : SimpleGraph (Fin 0))).join
        (turanGraph ((p - 1) * N) (p - 1)) :=
    IsContained.join hiso1.isContained IsContained.rfl
  have hchr :
      (familyChromaticNumber (singletonFamily (H.edgeBlowUp (p + 1)))).toNat - 2 = p - 1 := by
    rw [familyChromaticNumber_edgeBlowUp_of_colorable hH hp (hcol.mono (by omega)),
      ENat.toNat_natCast]
    omega
  rw [isDecompEmbeddable_iff, hchr]
  refine ⟨(p - 1) * N, 0, finModelOfFinite (H.edgeBlowUp (p + 1)), ?_, ?_⟩
  · rw [mem_singletonFamily_iff]
    exact ⟨finModelIso _⟩
  · exact (finModelIso _).isContained.trans (hcont.trans hcont2)

/-! ### 2. Extracting a Vertex Split from a Decomp-Embeddable Graph -/

private theorem sym2_out_mk_eq {α : Type*} (z : Sym2 α) :
    s((Quot.out z).1, (Quot.out z).2) = z :=
  Quot.out_eq z

private noncomputable def edgeCliqueVert {W : Type*} {H : SimpleGraph W} {p : ℕ}
    (e : H.edgeSet) : Fin 2 ⊕ Fin (p + 1 - 2) → W ⊕ (H.edgeSet × Fin (p + 1 - 2))
  | .inl 0 => .inl (Quot.out (e : Sym2 W)).1
  | .inl 1 => .inl (Quot.out (e : Sym2 W)).2
  | .inr i => .inr (e, i)

private theorem edgeCliqueVert_adj {W : Type*} {H : SimpleGraph W} {p : ℕ} (e : H.edgeSet)
    {x y : Fin 2 ⊕ Fin (p + 1 - 2)} (hne : x ≠ y) :
    (H.edgeBlowUp (p + 1)).Adj (edgeCliqueVert e x) (edgeCliqueVert e y) := by
  let a : W := (Quot.out (e : Sym2 W)).1
  let b : W := (Quot.out (e : Sym2 W)).2
  have hout : s(a, b) = (e : Sym2 W) := sym2_out_mk_eq (e : Sym2 W)
  have hab : H.Adj a b := by
    rw [← mem_edgeSet, hout]
    exact e.2
  have ha_mem : a ∈ (e : Sym2 W) := by
    rw [← hout]
    exact Sym2.mem_mk_left a b
  have hb_mem : b ∈ (e : Sym2 W) := by
    rw [← hout]
    exact Sym2.mem_mk_right a b
  rcases x with i | i <;> rcases y with j | j
  · fin_cases i <;> fin_cases j
    · exact False.elim (hne rfl)
    · simpa [edgeCliqueVert, edgeBlowUp_adj_inl_inl] using hab
    · simpa [edgeCliqueVert, edgeBlowUp_adj_inl_inl] using hab.symm
    · exact False.elim (hne rfl)
  · fin_cases i
    · simpa [edgeCliqueVert, edgeBlowUp_adj_inl_inr] using ha_mem
    · simpa [edgeCliqueVert, edgeBlowUp_adj_inl_inr] using hb_mem
  · fin_cases j
    · simpa [edgeCliqueVert, edgeBlowUp_adj_inr_inl] using ha_mem
    · simpa [edgeCliqueVert, edgeBlowUp_adj_inr_inl] using hb_mem
  · simpa [edgeCliqueVert, edgeBlowUp_adj_inr_inr] using
      fun h ↦ hne (congrArg Sum.inr h)

private theorem card_edgeCliqueVert_turan_le {W U : Type*} {H : SimpleGraph W}
    {p t v : ℕ} (hp : 3 ≤ p) {M : SimpleGraph U}
    (φ : Copy (H.edgeBlowUp (p + 1))
      ((M ⊕g (⊥ : SimpleGraph (Fin v))).join (turanGraph t (p - 1))))
    (e : H.edgeSet) (S_T : Finset (Fin 2 ⊕ Fin (p + 1 - 2)))
    (hS_T : ∀ x ∈ S_T, ∃ z : Fin t, φ (edgeCliqueVert e x) = .inr z) :
    #S_T ≤ p - 1 := by
  classical
  have hp0 : NeZero (p - 1) := ⟨by omega⟩
  let ct := Coloring.turanGraph t (p - 1)
  let f : S_T → Fin (p - 1) := fun x ↦ ct (Classical.choose (hS_T x.1 x.2))
  have hinj : Function.Injective f := by
    intro x₁ x₂ h
    by_contra hne
    have hne' : x₁.1 ≠ x₂.1 := fun heq ↦ hne (Subtype.ext heq)
    have hadj : (H.edgeBlowUp (p + 1)).Adj (edgeCliqueVert e x₁.1) (edgeCliqueVert e x₂.1) :=
      edgeCliqueVert_adj e hne'
    have hadjφ : ((M ⊕g (⊥ : SimpleGraph (Fin v))).join (turanGraph t (p - 1))).Adj
        (φ (edgeCliqueVert e x₁.1)) (φ (edgeCliqueVert e x₂.1)) :=
      φ.toHom.map_rel hadj
    have hz₁ := Classical.choose_spec (hS_T x₁.1 x₁.2)
    have hz₂ := Classical.choose_spec (hS_T x₂.1 x₂.2)
    rw [hz₁, hz₂, join_adj_inr] at hadjφ
    exact ct.valid hadjφ h
  simpa using Fintype.card_le_of_injective f hinj

private theorem edgeCliqueVert_ne_inl_inr {W U : Type*} {H : SimpleGraph W}
    {p t v : ℕ} (hp : 3 ≤ p) {M : SimpleGraph U}
    (φ : Copy (H.edgeBlowUp (p + 1))
      ((M ⊕g (⊥ : SimpleGraph (Fin v))).join (turanGraph t (p - 1))))
    (e : H.edgeSet) (x : Fin 2 ⊕ Fin (p + 1 - 2)) (y : Fin v) :
    φ (edgeCliqueVert e x) ≠ .inl (.inr y) := by
  intro hxy
  let S_T : Finset (Fin 2 ⊕ Fin (p + 1 - 2)) := Finset.univ.erase x
  have hS_T : ∀ x' ∈ S_T, ∃ z : Fin t, φ (edgeCliqueVert e x') = .inr z := by
    intro x' hx'
    have hne : x ≠ x' := (Finset.mem_erase.mp hx').1.symm
    have hadj : ((M ⊕g (⊥ : SimpleGraph (Fin v))).join (turanGraph t (p - 1))).Adj
        (φ (edgeCliqueVert e x)) (φ (edgeCliqueVert e x')) :=
      φ.toHom.map_rel (edgeCliqueVert_adj e hne)
    rw [hxy] at hadj
    cases hφ : φ (edgeCliqueVert e x') with
    | inl u =>
      rw [hφ, join_adj_inl] at hadj
      cases u <;> simp at hadj
    | inr z => exact ⟨z, rfl⟩
  have hle := card_edgeCliqueVert_turan_le hp φ e S_T hS_T
  have hcard : #S_T = p := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_sum,
      Fintype.card_fin, Fintype.card_fin]
    omega
  omega

/-- If `H ≠ ⊥` is a finite `(p - 1)`-colorable graph (`3 ≤ p`) with no isolated vertices and
`M` satisfies `IsDecompEmbeddable (singletonFamily (H.edgeBlowUp (p + 1))) M`, then
`H.vertexSplit S` embeds as a subgraph of `M` for some vertex subset `S : Set W`. -/
theorem isContained_vertexSplit_of_isDecompEmbeddable {W U : Type*} [Finite W]
    {H : SimpleGraph W} (hH : H ≠ ⊥) (hno : ∀ v : W, ∃ w : W, H.Adj v w)
    {p : ℕ} (hp : 3 ≤ p) (hcol : H.Colorable (p - 1)) {M : SimpleGraph U}
    (hM : IsDecompEmbeddable (singletonFamily (H.edgeBlowUp (p + 1))) M) :
    ∃ S : Set W, H.vertexSplit S ⊑ M := by
  classical
  have hchr :
      (familyChromaticNumber (singletonFamily (H.edgeBlowUp (p + 1)))).toNat - 2 = p - 1 := by
    rw [familyChromaticNumber_edgeBlowUp_of_colorable hH hp (hcol.mono (by omega)),
      ENat.toNat_natCast]
    omega
  rw [isDecompEmbeddable_iff, hchr] at hM
  obtain ⟨t, v, L, hL, hcont⟩ := hM
  obtain ⟨eL⟩ := mem_singletonFamily_iff.mp hL
  obtain ⟨φ⟩ := eL.symm.isContained.trans hcont
  let S : Set W := {u : W | ∃ z : Fin t, φ (.inl u) = .inr z}
  have hu_ne_iso : ∀ (u : W) (y : Fin v), φ (.inl u) ≠ .inl (.inr y) := by
    intro u y
    obtain ⟨w, huw⟩ := hno u
    let e : H.edgeSet := ⟨s(u, w), huw⟩
    have hu_mem : u ∈ s((Quot.out (e : Sym2 W)).1, (Quot.out (e : Sym2 W)).2) := by
      rw [sym2_out_mk_eq (e : Sym2 W)]
      exact Sym2.mem_mk_left u w
    rcases Sym2.mem_iff.mp hu_mem with h1 | h2
    · rw [h1]
      exact edgeCliqueVert_ne_inl_inr hp φ e (.inl 0) y
    · rw [h2]
      exact edgeCliqueVert_ne_inl_inr hp φ e (.inl 1) y
  have hu_inM_of_not_mem : ∀ {u : W}, u ∉ S → ∃ m : U, φ (.inl u) = .inl (.inl m) := by
    intro u hu
    cases hφ : φ (.inl u) with
    | inl x =>
      cases x with
      | inl m => exact ⟨m, rfl⟩
      | inr y => exact False.elim (hu_ne_iso u y hφ)
    | inr z => exact False.elim (hu ⟨z, hφ⟩)
  let I_M : H.edgeSet → Finset (Fin (p + 1 - 2)) := fun e ↦
    Finset.univ.filter (fun i ↦ ∃ m : U, φ (.inr (e, i)) = .inl (.inl m))
  have hI_M_card_two_le_sum : ∀ e : H.edgeSet,
      let S_M := Finset.univ.filter
        (fun x : Fin 2 ⊕ Fin (p + 1 - 2) ↦ ∃ m : U, φ (edgeCliqueVert e x) = .inl (.inl m))
      2 ≤ #S_M := by
    intro e S_M
    let S_T := Finset.univ.filter
      (fun x : Fin 2 ⊕ Fin (p + 1 - 2) ↦ ∃ z : Fin t, φ (edgeCliqueVert e x) = .inr z)
    have hST_le : #S_T ≤ p - 1 := by
      refine card_edgeCliqueVert_turan_le hp φ e S_T fun x hx ↦ ?_
      exact (Finset.mem_filter.mp hx).2
    have hdisj : Disjoint S_M S_T := by
      rw [Finset.disjoint_left]
      intro x hxM hxT
      rcases (Finset.mem_filter.mp hxM).2 with ⟨m, hm⟩
      rcases (Finset.mem_filter.mp hxT).2 with ⟨z, hz⟩
      rw [hm] at hz
      cases hz
    have hunion : S_M ∪ S_T = Finset.univ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
        S_M, S_T]
      cases hφ : φ (edgeCliqueVert e x) with
      | inl w =>
        cases w with
        | inl m => exact Or.inl ⟨m, rfl⟩
        | inr y => exact False.elim (edgeCliqueVert_ne_inl_inr hp φ e x y hφ)
      | inr z => exact Or.inr ⟨z, rfl⟩
    have hsum : #S_M + #S_T = 2 + (p + 1 - 2) := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_sum,
        Fintype.card_fin, Fintype.card_fin]
    omega
  have hI_M_nonempty_of_or : ∀ e : H.edgeSet,
      (Quot.out (e : Sym2 W)).1 ∈ S ∨ (Quot.out (e : Sym2 W)).2 ∈ S → (I_M e).Nonempty := by
    intro e hor
    have hSM := hI_M_card_two_le_sum e
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hle : (Finset.univ.filter
        (fun x : Fin 2 ⊕ Fin (p + 1 - 2) ↦
          ∃ m : U, φ (edgeCliqueVert e x) = .inl (.inl m))).card ≤ 1 := by
      rcases hor with ha | hb
      · refine (Finset.card_le_card (t := {.inl 1}) fun x hx ↦ ?_).trans (by simp)
        rcases (Finset.mem_filter.mp hx).2 with ⟨m, hm⟩
        rcases x with i | i
        · fin_cases i
          · rcases ha with ⟨z, hz⟩
            change φ (.inl (Quot.out (e : Sym2 W)).1) = .inl (.inl m) at hm
            rw [hz] at hm
            cases hm
          · simp
        · have hi : i ∈ I_M e := Finset.mem_filter.mpr ⟨Finset.mem_univ i, m, hm⟩
          rw [hemp] at hi
          simp at hi
      · refine (Finset.card_le_card (t := {.inl 0}) fun x hx ↦ ?_).trans (by simp)
        rcases (Finset.mem_filter.mp hx).2 with ⟨m, hm⟩
        rcases x with i | i
        · fin_cases i
          · simp
          · rcases hb with ⟨z, hz⟩
            change φ (.inl (Quot.out (e : Sym2 W)).2) = .inl (.inl m) at hm
            rw [hz] at hm
            cases hm
        · have hi : i ∈ I_M e := Finset.mem_filter.mpr ⟨Finset.mem_univ i, m, hm⟩
          rw [hemp] at hi
          simp at hi
    omega
  have hI_M_two_le_of_and : ∀ e : H.edgeSet,
      (Quot.out (e : Sym2 W)).1 ∈ S → (Quot.out (e : Sym2 W)).2 ∈ S → 2 ≤ (I_M e).card := by
    intro e ha hb
    have hSM := hI_M_card_two_le_sum e
    have hsub : Finset.univ.filter
        (fun x : Fin 2 ⊕ Fin (p + 1 - 2) ↦ ∃ m : U, φ (edgeCliqueVert e x) = .inl (.inl m)) ⊆
        (I_M e).image Sum.inr := by
      intro x hx
      rcases (Finset.mem_filter.mp hx).2 with ⟨m, hm⟩
      rcases x with i | i
      · fin_cases i
        · rcases ha with ⟨z, hz⟩
          change φ (.inl (Quot.out (e : Sym2 W)).1) = .inl (.inl m) at hm
          rw [hz] at hm
          cases hm
        · rcases hb with ⟨z, hz⟩
          change φ (.inl (Quot.out (e : Sym2 W)).2) = .inl (.inl m) at hm
          rw [hz] at hm
          cases hm
      · exact Finset.mem_image_of_mem Sum.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ i, m, hm⟩)
    exact hSM.trans ((Finset.card_le_card hsub).trans Finset.card_image_le)
  have he_or_of_mem : ∀ (e : H.edgeSet) (u : W), u ∈ S → u ∈ (e : Sym2 W) →
      (Quot.out (e : Sym2 W)).1 ∈ S ∨ (Quot.out (e : Sym2 W)).2 ∈ S := by
    intro e u huS hu_mem
    rw [← sym2_out_mk_eq (e : Sym2 W), Sym2.mem_iff] at hu_mem
    rcases hu_mem with rfl | rfl
    · exact Or.inl huS
    · exact Or.inr huS
  let pickIdxAux : ∀ (e : H.edgeSet) (u : W), u ∈ S → u ∈ (e : Sym2 W) → Fin (p + 1 - 2) :=
    fun e u huS hu_mem ↦
      let hne1 : (I_M e).Nonempty := hI_M_nonempty_of_or e (he_or_of_mem e u huS hu_mem)
      let i₁ := (I_M e).min' hne1
      if hua : u = (Quot.out (e : Sym2 W)).1 then i₁
      else if haS : (Quot.out (e : Sym2 W)).1 ∈ S then
        have hb : u = (Quot.out (e : Sym2 W)).2 := by
          have hu' := hu_mem
          rw [← sym2_out_mk_eq (e : Sym2 W), Sym2.mem_iff] at hu'
          exact hu'.resolve_left hua
        have h2 : 2 ≤ (I_M e).card := hI_M_two_le_of_and e haS (hb ▸ huS)
        have hne2 : ((I_M e).erase i₁).Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.min'_mem _ hne1)]
          omega
        ((I_M e).erase i₁).min' hne2
      else i₁
  have hpick_mem : ∀ (e : H.edgeSet) (u : W) (huS : u ∈ S) (hu_mem : u ∈ (e : Sym2 W)),
      pickIdxAux e u huS hu_mem ∈ I_M e := by
    intro e u huS hu_mem
    dsimp only [pickIdxAux]
    split_ifs with hua haS
    · exact Finset.min'_mem _ _
    · exact Finset.mem_of_mem_erase (Finset.min'_mem _ _)
    · exact Finset.min'_mem _ _
  have hpick_ne : ∀ (e : H.edgeSet) (u₁ u₂ : W)
      (hu₁S : u₁ ∈ S) (hu₁_mem : u₁ ∈ (e : Sym2 W))
      (hu₂S : u₂ ∈ S) (hu₂_mem : u₂ ∈ (e : Sym2 W)),
      u₁ ≠ u₂ → pickIdxAux e u₁ hu₁S hu₁_mem ≠ pickIdxAux e u₂ hu₂S hu₂_mem := by
    intro e u₁ u₂ hu₁S hu₁_mem hu₂S hu₂_mem hne
    let a := (Quot.out (e : Sym2 W)).1
    let b := (Quot.out (e : Sym2 W)).2
    have hab_adj : H.Adj a b := by
      rw [← mem_edgeSet, sym2_out_mk_eq (e : Sym2 W)]
      exact e.2
    have hba_ne : b ≠ a := hab_adj.ne.symm
    have hu₁_ab : u₁ = a ∨ u₁ = b := by
      rw [← sym2_out_mk_eq (e : Sym2 W), Sym2.mem_iff] at hu₁_mem
      exact hu₁_mem
    have hu₂_ab : u₂ = a ∨ u₂ = b := by
      rw [← sym2_out_mk_eq (e : Sym2 W), Sym2.mem_iff] at hu₂_mem
      exact hu₂_mem
    have hpick_a : ∀ (haS : a ∈ S) (ha_mem : a ∈ (e : Sym2 W)),
        pickIdxAux e a haS ha_mem =
          (I_M e).min' (hI_M_nonempty_of_or e (Or.inl haS)) := by
      intro haS ha_mem
      dsimp only [pickIdxAux]
      split_ifs with h
      · rfl
      · exact False.elim (h rfl)
    have hpick_b : ∀ (haS : a ∈ S) (hbS : b ∈ S) (hb_mem : b ∈ (e : Sym2 W)),
        pickIdxAux e b hbS hb_mem ≠
          (I_M e).min' (hI_M_nonempty_of_or e (Or.inl haS)) := by
      intro haS hbS hb_mem
      dsimp only [pickIdxAux]
      split_ifs with h1
      · exact False.elim (hba_ne h1)
      · exact (Finset.mem_erase.mp (Finset.min'_mem _ _)).1
    rcases hu₁_ab with rfl | rfl <;> rcases hu₂_ab with rfl | rfl
    · exact False.elim (hne rfl)
    · rw [hpick_a hu₁S hu₁_mem]
      exact (hpick_b hu₁S hu₂S hu₂_mem).symm
    · rw [hpick_a hu₂S hu₂_mem]
      exact hpick_b hu₂S hu₁S hu₁_mem
    · exact False.elim (hne rfl)
  let ψ : VertexSplitVert H S → W ⊕ (H.edgeSet × Fin (p + 1 - 2)) := fun x ↦
    match x with
    | .inl u => .inl u.1
    | .inr q => .inr (q.1.2, pickIdxAux q.1.2 q.1.1 q.2.1 q.2.2)
  have hψ_inj : Function.Injective ψ := by
    rintro (u₁ | ⟨⟨u₁, e₁⟩, hu₁S, hu₁_mem⟩) (u₂ | ⟨⟨u₂, e₂⟩, hu₂S, hu₂_mem⟩) h
    · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj h))
    · cases h
    · cases h
    · rcases Prod.mk.inj (Sum.inr.inj h) with ⟨rfl, hi⟩
      by_cases hu : u₁ = u₂
      · subst hu; rfl
      · exact False.elim (hpick_ne e₁ u₁ u₂ hu₁S hu₁_mem hu₂S hu₂_mem hu hi)
  have hψ_adj : ∀ {x y : VertexSplitVert H S},
      (H.vertexSplit S).Adj x y → (H.edgeBlowUp (p + 1)).Adj (ψ x) (ψ y) := by
    rintro (u | ⟨⟨u₁, e₁⟩, hu₁S, hu₁_mem⟩) (v | ⟨⟨u₂, e₂⟩, hu₂S, hu₂_mem⟩) hxy
    · exact edgeBlowUp_adj_inl_inl.mpr (vertexSplit_adj_inl_inl.mp hxy)
    · rw [vertexSplit_adj_inl_inr] at hxy
      dsimp only [ψ]
      rw [edgeBlowUp_adj_inl_inr, hxy]
      exact Sym2.mem_mk_left u.1 u₂
    · rw [vertexSplit_adj_inr_inl] at hxy
      dsimp only [ψ]
      rw [edgeBlowUp_adj_inr_inl, hxy]
      exact Sym2.mem_mk_right u₁ v.1
    · rw [vertexSplit_adj_inr_inr] at hxy
      rcases hxy with ⟨rfl, hne⟩
      exact edgeBlowUp_adj_inr_inr.mpr
        ⟨rfl, hpick_ne e₁ u₁ u₂ hu₁S hu₁_mem hu₂S hu₂_mem hne⟩
  have hM_mem : ∀ x : VertexSplitVert H S, ∃ m : U, φ (ψ x) = .inl (.inl m) := by
    rintro (u | ⟨⟨u, e⟩, huS, hu_mem⟩)
    · exact hu_inM_of_not_mem u.2
    · exact (Finset.mem_filter.mp (hpick_mem e u huS hu_mem)).2
  let f : VertexSplitVert H S → U := fun x ↦ Classical.choose (hM_mem x)
  have hf_spec : ∀ x : VertexSplitVert H S, φ (ψ x) = .inl (.inl (f x)) := fun x ↦
    Classical.choose_spec (hM_mem x)
  refine ⟨S, ⟨{
    toHom :=
      { toFun := f
        map_rel' := by
          intro x y hxy
          have hadj : ((M ⊕g (⊥ : SimpleGraph (Fin v))).join (turanGraph t (p - 1))).Adj
              (φ (ψ x)) (φ (ψ y)) :=
            φ.toHom.map_rel (hψ_adj hxy)
          rw [hf_spec x, hf_spec y, join_adj_inl, sum_adj_inl] at hadj
          exact hadj }
    injective' := by
      intro x y h
      apply hψ_inj
      apply φ.injective
      change φ (ψ x) = φ (ψ y)
      rw [hf_spec x, hf_spec y]
      exact congrArg (Sum.inl ∘ Sum.inl) h }⟩⟩

/-! ### 3. Characterization of $\mathcal{M}(H^{p+1})$ and Specializations -/

private theorem iso_of_copy_of_bijective {U₁ U₂ : Type*} [Finite U₁] [Finite U₂]
    {M₁ : SimpleGraph U₁} {M₂ : SimpleGraph U₂} (f : Copy M₁ M₂)
    (hbijV : Function.Bijective f) (hedge : M₁.edgeSet.ncard = M₂.edgeSet.ncard) :
    Nonempty (M₁ ≃g M₂) := by
  let _ : Fintype M₁.edgeSet := Fintype.ofFinite M₁.edgeSet
  let _ : Fintype M₂.edgeSet := Fintype.ofFinite M₂.edgeSet
  have hcardE : Fintype.card M₁.edgeSet = Fintype.card M₂.edgeSet := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq, Nat.card_coe_set_eq, hedge]
  have hbijE : Function.Bijective f.mapEdgeSet :=
    (Fintype.bijective_iff_injective_and_card f.mapEdgeSet).mpr ⟨f.mapEdgeSet.injective, hcardE⟩
  refine ⟨{ toEquiv := Equiv.ofBijective f hbijV, map_rel_iff' := ?_ }⟩
  intro x y
  change M₂.Adj (f x) (f y) ↔ M₁.Adj x y
  refine ⟨fun hadj ↦ ?_, fun hadj ↦ f.toHom.map_rel hadj⟩
  obtain ⟨⟨e₁, he₁⟩, hfe⟩ := hbijE.2 ⟨s(f x, f y), hadj⟩
  have hout : s((Quot.out e₁).1, (Quot.out e₁).2) = e₁ := Quot.out_eq e₁
  have hadj₁ : M₁.Adj (Quot.out e₁).1 (Quot.out e₁).2 := by
    rw [← mem_edgeSet, hout]
    exact he₁
  have hsym : s(f (Quot.out e₁).1, f (Quot.out e₁).2) = s(f x, f y) := by
    have hval := congrArg Subtype.val hfe
    rw [Copy.mapEdgeSet, Function.Embedding.coeFn_mk, Hom.mapEdgeSet_coe] at hval
    change Sym2.map f.toHom e₁ = s(f x, f y) at hval
    rw [← hout] at hval
    exact hval
  rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact (f.injective h1) ▸ (f.injective h2) ▸ hadj₁
  · exact (f.injective h2) ▸ (f.injective h1) ▸ hadj₁.symm

/-- **Lemma 2.1 (`lem:decomposition family after splitting`, `main.tex:384-387`)**:
for any finite `(p - 1)`-colorable graph `H ≠ ⊥` (`3 ≤ p`) with no isolated vertices, the
decomposition family `treeBlowUpDecompFamily H p` coincides with `vertexSplitFamily H`. -/
theorem treeBlowUpDecompFamily_eq_vertexSplitFamily {W : Type*} [Finite W]
    {H : SimpleGraph W} (hH : H ≠ ⊥) (hno : ∀ v : W, ∃ w : W, H.Adj v w)
    {p : ℕ} (hp : 3 ≤ p) (hcol : H.Colorable (p - 1)) :
    treeBlowUpDecompFamily H p = vertexSplitFamily H := by
  apply Set.Subset.antisymm
  · intro P hP
    classical
    have hP_mem := mem_simonovitsDecompFamily_iff.mp hP
    obtain ⟨S, hS_sub⟩ := isContained_vertexSplit_of_isDecompEmbeddable hH hno hp hcol hP_mem.1
    let _ : Fintype W := Fintype.ofFinite W
    let _ : Fintype H.edgeSet := Fintype.ofFinite H.edgeSet
    let _ : Finite (H.VertexSplitVert S) := Finite.of_fintype _
    let Q := finModelOfFinite (H.vertexSplit S)
    let eQ : Q.2 ≃g H.vertexSplit S := finModelIso (H.vertexSplit S)
    have hQ_emb : IsDecompEmbeddable (singletonFamily (H.edgeBlowUp (p + 1))) Q.2 :=
      (Iso.isDecompEmbeddable_iff eQ).mpr (isDecompEmbeddable_vertexSplit hH hp hcol S)
    have hQ_sub : Q.2 ⊑ P.2 := eQ.isContained.trans hS_sub
    have hP_sub : P.2 ⊑ Q.2 := hP_mem.2 Q.2 hQ_emb hQ_sub
    obtain ⟨ePQ⟩ := nonempty_iso_of_isContained_antisymm hP_sub hQ_sub
    exact mem_vertexSplitFamily_iff.mpr ⟨S, ⟨ePQ.trans eQ⟩⟩
  · intro P hP
    obtain ⟨S, ⟨eP⟩⟩ := mem_vertexSplitFamily_iff.mp hP
    rw [mem_simonovitsDecompFamily_iff]
    refine ⟨(Iso.isDecompEmbeddable_iff eP).mpr (isDecompEmbeddable_vertexSplit hH hp hcol S), ?_⟩
    intro m' M' hM'_emb hM'_sub
    obtain ⟨S', hS'_sub⟩ := isContained_vertexSplit_of_isDecompEmbeddable hH hno hp hcol hM'_emb
    obtain ⟨g⟩ := hS'_sub
    obtain ⟨f⟩ := hM'_sub
    have he₁ : (H.vertexSplit S').edgeSet.ncard ≤ M'.edgeSet.ncard := by
      simp only [← Nat.card_coe_set_eq]
      exact Nat.card_le_card_of_injective g.mapEdgeSet g.mapEdgeSet.injective
    have he₂ : M'.edgeSet.ncard ≤ P.2.edgeSet.ncard := by
      simp only [← Nat.card_coe_set_eq]
      exact Nat.card_le_card_of_injective f.mapEdgeSet f.mapEdgeSet.injective
    have he₃ : P.2.edgeSet.ncard = (H.vertexSplit S).edgeSet.ncard := by
      simp only [← Nat.card_coe_set_eq]
      exact Nat.card_congr eP.mapEdgeSet
    have hedge : M'.edgeSet.ncard = P.2.edgeSet.ncard := by
      rw [ncard_edgeSet_vertexSplit] at he₁
      rw [ncard_edgeSet_vertexSplit] at he₃
      omega
    let _ : Fintype M'.edgeSet := Fintype.ofFinite M'.edgeSet
    let _ : Fintype P.2.edgeSet := Fintype.ofFinite P.2.edgeSet
    have hcardE : Fintype.card M'.edgeSet = Fintype.card P.2.edgeSet := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        Nat.card_coe_set_eq, Nat.card_coe_set_eq, hedge]
    have hbijE : Function.Bijective f.mapEdgeSet :=
      (Fintype.bijective_iff_injective_and_card f.mapEdgeSet).mpr
        ⟨f.mapEdgeSet.injective, hcardE⟩
    have hsurjV : Function.Surjective f := by
      intro y
      obtain ⟨z', hz'⟩ := exists_adj_vertexSplit S hno (eP y)
      have hyz : P.2.Adj y (eP.symm z') := eP.map_rel_iff.mp (by simpa using hz')
      obtain ⟨⟨e₁, _⟩, hfe⟩ := hbijE.2 ⟨s(y, eP.symm z'), hyz⟩
      have hout : s((Quot.out e₁).1, (Quot.out e₁).2) = e₁ := Quot.out_eq e₁
      have hsym : s(f (Quot.out e₁).1, f (Quot.out e₁).2) = s(y, eP.symm z') := by
        have hval := congrArg Subtype.val hfe
        rw [Copy.mapEdgeSet, Function.Embedding.coeFn_mk, Hom.mapEdgeSet_coe] at hval
        change Sym2.map f.toHom e₁ = s(y, eP.symm z') at hval
        rw [← hout] at hval
        exact hval
      have hy_mem : y ∈ s(f (Quot.out e₁).1, f (Quot.out e₁).2) := by
        rw [hsym]
        exact Sym2.mem_mk_left y (eP.symm z')
      rcases Sym2.mem_iff.mp hy_mem with rfl | rfl
      · exact ⟨(Quot.out e₁).1, rfl⟩
      · exact ⟨(Quot.out e₁).2, rfl⟩
    obtain ⟨e⟩ := iso_of_copy_of_bijective f ⟨f.injective, hsurjV⟩ hedge
    exact e.symm.isContained

/-- Specialization of `treeBlowUpDecompFamily_eq_vertexSplitFamily` to finite bipartite graphs
without isolated vertices. -/
theorem treeBlowUpDecompFamily_eq_vertexSplitFamily_of_isBipartite {W : Type*} [Finite W]
    {T : SimpleGraph W} (hT : T.IsBipartite) (hT_ne : T ≠ ⊥)
    (hno : ∀ v : W, ∃ w : W, T.Adj v w) {p : ℕ} (hp : 3 ≤ p) :
    treeBlowUpDecompFamily T p = vertexSplitFamily T :=
  treeBlowUpDecompFamily_eq_vertexSplitFamily hT_ne hno hp (hT.mono (by omega))

/-- Specialization of `treeBlowUpDecompFamily_eq_vertexSplitFamily` to finite trees on a
nontrivial vertex type. -/
theorem treeBlowUpDecompFamily_eq_vertexSplitFamily_of_isTree {W : Type*} [Finite W]
    [Nontrivial W] {T : SimpleGraph W} (hT : T.IsTree) {p : ℕ} (hp : 3 ≤ p) :
    treeBlowUpDecompFamily T p = vertexSplitFamily T := by
  have hno : ∀ v : W, ∃ w : W, T.Adj v w := by
    intro v
    obtain ⟨u, huv⟩ := exists_ne v
    obtain ⟨w⟩ := hT.connected v u
    cases w with
    | nil => exact absurd rfl huv
    | cons hadj _ => exact ⟨_, hadj⟩
  exact treeBlowUpDecompFamily_eq_vertexSplitFamily_of_isBipartite
    hT.isBipartite (isTree_ne_bot hT) hno hp

/-- The matching `cliqueUnion (fun _ : Fin H.edgeSet.ncard ↦ 2)` belongs to
`treeBlowUpDecompFamily H p` whenever `H ≠ ⊥` is `(p - 1)`-colorable (`3 ≤ p`) and has no
isolated vertices. -/
theorem mem_treeBlowUpDecompFamily_matching {W : Type*} [Finite W] {H : SimpleGraph W}
    (hH : H ≠ ⊥) (hno : ∀ v : W, ∃ w : W, H.Adj v w) {p : ℕ} (hp : 3 ≤ p)
    (hcol : H.Colorable (p - 1)) :
    finModelOfFinite (cliqueUnion (fun _ : Fin H.edgeSet.ncard ↦ 2)) ∈
      treeBlowUpDecompFamily H p := by
  rw [treeBlowUpDecompFamily_eq_vertexSplitFamily hH hno hp hcol]
  exact mem_vertexSplitFamily_matching H

/-! ### 4. Sharpness Counterexample for Isolated Vertices (`K_2 ⊔ K_1`) -/

/-- Sharpness witness for the omitted no-isolated-vertex hypothesis in Lemma 2.1:
for $H = K_2 \sqcup K_1$ and $p = 3$, we have $H \ne \bot$ and $H$ is $2$-colorable, yet $H$
itself belongs to `vertexSplitFamily H` (via $S = \emptyset$) and not to
`treeBlowUpDecompFamily H 3` (because every member of a Simonovits decomposition family is free of
isolated vertices), so `treeBlowUpDecompFamily H 3 ≠ vertexSplitFamily H`. -/
theorem vertexSplit_empty_not_mem_treeBlowUpDecompFamily_k2_sum_k1 :
    let H : SimpleGraph (Fin 2 ⊕ Fin 1) := completeGraph (Fin 2) ⊕g (⊥ : SimpleGraph (Fin 1))
    H ≠ ⊥ ∧ H.Colorable (3 - 1) ∧
      (∃ P : Σ m : ℕ, SimpleGraph (Fin m),
        Nonempty (P.2 ≃g H) ∧ P ∈ vertexSplitFamily H ∧ P ∉ treeBlowUpDecompFamily H 3) ∧
      treeBlowUpDecompFamily H 3 ≠ vertexSplitFamily H := by
  intro H
  have hne_bot : H ≠ ⊥ := by
    intro hbot
    have hadj : H.Adj (.inl 0) (.inl 1) := by simp [H]
    rw [hbot] at hadj
    exact hadj
  have hcol : H.Colorable (3 - 1) := by
    refine ⟨Coloring.mk (fun x ↦ match x with
      | .inl i => i
      | .inr _ => 0) ?_⟩
    intro x y hxy
    rcases x with i | a <;> rcases y with j | b
    · simp only [H, sum_adj_inl, top_adj] at hxy
      exact hxy
    · cases hxy
    · cases hxy
    · cases hxy
  have hmem : finModelOfFinite H ∈ vertexSplitFamily H :=
    singletonFamily_subset_vertexSplitFamily H (mem_singletonFamily_iff.mpr ⟨finModelIso H⟩)
  have hnot : finModelOfFinite H ∉ treeBlowUpDecompFamily H 3 := by
    intro hmem'
    let iso : (finModelOfFinite H).2 ≃g H := finModelIso H
    obtain ⟨y, hy⟩ := exists_adj_of_mem_simonovitsDecompFamily hmem' (iso.symm (.inr 0))
    have hadj : H.Adj (.inr 0) (iso y) := by
      simpa using iso.map_rel_iff.mpr hy
    cases hiy : iso y with
    | inl j => simp [H, hiy] at hadj
    | inr b => simp [H, hiy] at hadj
  exact ⟨hne_bot, hcol, ⟨finModelOfFinite H, ⟨finModelIso H⟩, hmem, hnot⟩,
    fun heq ↦ hnot (heq ▸ hmem)⟩

end Papers.arxiv_2206_05162
