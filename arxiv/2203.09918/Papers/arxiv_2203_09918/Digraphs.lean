module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josep Fàbrega, Jaume Martí-Farré, Xavier
   Munoz, "Distance-layer structure of the De Bruijn and Kautz digraphs: analysis and
   application to deflection routing (with examples and remarks)", arXiv:2203.09918,
   https://arxiv.org/abs/2203.09918. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.Combinatorics.Digraph.ExpanderMixing
public import PaperLib.Combinatorics.Digraph.Metric
public import PaperLib.Combinatorics.Words.DeBruijn
public import PaperLib.Combinatorics.Words.Kautz
public import Mathlib.Combinatorics.Digraph.Basic

import Mathlib.Data.Fintype.BigOperators

/-!
# De Bruijn and Kautz Digraph Families, Walk Layers, and Shortest Paths

This module connects the De Bruijn (`deBruijnDigraph`) and Kautz (`Digraph.kautzDigraph`) digraphs
into the unified family `networkDigraph kind α D` (`B(d, D)` and `K(d, D)`), proves degree
regularity, strong connectivity, and exact diameter `D` for `deBruijnDigraph α D` and
`networkDigraph kind α D`, introduces `walkLayer` (`S_i(v)`) and 1-indexed sequence slices
`subseq` (`v_{[a, b]}`), and formalizes the Section 2.1 characterizations of `S_i^⋆(v)` (Eq.
`(layer-previ)`), directed distance via minimal prefix/suffix overlap, and unique shortest paths.

## Main declarations

- `outDegree_deBruijnDigraph`, `inDegree_deBruijnDigraph`,
  `exists_arrowWalk_deBruijnDigraph_iff_exists_word`, `isStronglyConnected_deBruijnDigraph`,
  `diam_deBruijnDigraph`:
  regularity, walk-word equivalence, strong connectivity, and exact diameter `D` for De Bruijn
  digraphs.
- `NetworkKind`, `alphabetCard`, `vertexCount`, `NetworkVertex`, `networkDigraph`,
  `NetworkVertex.seq`, `NetworkVertex.subseq`, `isRegularOfDegree_networkDigraph`,
  `isStronglyConnected_networkDigraph`, `diam_networkDigraph`:
  unified carriers and basic metric/degree properties for `B(d, D)` and `K(d, D)`.
- `walkLayer`, `walkLayer_zero`, `walkLayer_one`, `distLayer_eq_walkLayer_sdiff`,
  `mem_walkLayer_iff_of_le`, `dist_eq_iff_min_drop_eq_take`, `subsingleton_arrowWalk_of_le`,
  `existsUnique_arrowWalk_length_eq_dist`, `seq_getElem_arrowWalk_of_le`:
  walk layers `S_i(v)`, distance layer identity `S_i^⋆(v) = S_i(v) \ ⋃_{k < i} S_k(v)`,
  sequence characterization of `S_i(v)` (`i ≤ D`), minimal overlap distance criterion, uniqueness
  of shortest paths, and intermediate vertex sequence formula.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2203.09918`), Section 2.1
(lines 72–84):
- Lines 72–73: `isRegularOfDegree_networkDigraph`, `diam_networkDigraph`, `card_networkVertex`.
- Lines 74–75: `mem_walkLayer_iff_of_le`, `dist_eq_iff_min_drop_eq_take`,
  `subsingleton_arrowWalk_of_le`, `existsUnique_arrowWalk_length_eq_dist`,
  `seq_getElem_arrowWalk_of_le`.
- Eq. `(layer-previ)` (lines 79–82): `walkLayer_zero`, `walkLayer_one`,
  `distLayer_eq_empty_of_diam_lt`, `distLayer_eq_walkLayer_sdiff`.

## Formalization Notes

None in this section.
-/

@[expose] public section

namespace Papers.arxiv_2203_09918

open Finset Function

section DeBruijnMetrics

variable {α : Type*}

/-- Every vertex of `deBruijnDigraph α D` (`1 ≤ D`) has outdegree `Fintype.card α`. -/
theorem outDegree_deBruijnDigraph [Fintype α] {D : ℕ} (hD : 1 ≤ D) (u : DeBruijnVertex α D) :
    (deBruijnDigraph α D).outDegree u = Fintype.card α := by
  classical
  let e : { v : DeBruijnVertex α D // (deBruijnDigraph α D).Adj u v } ≃ α :=
    { toFun := fun ⟨v, _⟩ ↦
        have hv_ne : v.val ≠ [] := by
          intro h; have hl := v.length_val; rw [h, List.length_nil] at hl; omega
        v.val.getLast hv_ne
      invFun := fun b ↦
        let y := u.val.drop 1
        have hy_len : y.length = D - 1 := by simp [y, u.length_val]
        let v := DeBruijnVertex.mk (y ++ [b]) (by simp [hy_len, hD])
        ⟨v, by
          rw [deBruijnDigraph_adj, deBruijnAdj_iff_drop_eq_take hD]
          change y = (y ++ [b]).take (D - 1)
          rw [← hy_len, List.take_left]⟩
      left_inv := fun ⟨v, huv⟩ ↦ by
        apply Subtype.ext; apply DeBruijnVertex.ext
        rw [deBruijnDigraph_adj, deBruijnAdj_iff_drop_eq_take hD] at huv
        have hv_ne : v.val ≠ [] := by
          intro h; have hl := v.length_val; rw [h, List.length_nil] at hl; omega
        have hv_len : v.val.dropLast = v.val.take (D - 1) := by
          rw [List.dropLast_eq_take, v.length_val]
        change u.val.drop 1 ++ [v.val.getLast hv_ne] = v.val
        rw [huv, ← hv_len, List.dropLast_append_getLast hv_ne]
      right_inv := fun _ ↦ by simp }
  rw [Digraph.outDegree_eq_card_filter, ← Fintype.card_subtype, Fintype.card_congr e]

/-- Every vertex of `deBruijnDigraph α D` (`1 ≤ D`) has indegree `Fintype.card α`. -/
theorem inDegree_deBruijnDigraph [Fintype α] {D : ℕ} (hD : 1 ≤ D) (v : DeBruijnVertex α D) :
    (deBruijnDigraph α D).inDegree v = Fintype.card α := by
  classical
  let e : { u : DeBruijnVertex α D // (deBruijnDigraph α D).Adj u v } ≃ α :=
    { toFun := fun ⟨u, _⟩ ↦
        have hu_ne : u.val ≠ [] := by
          intro h; have hl := u.length_val; rw [h, List.length_nil] at hl; omega
        u.val.head hu_ne
      invFun := fun a ↦
        let y := v.val.take (D - 1)
        have hy_len : y.length = D - 1 := List.length_take_of_le (by rw [v.length_val]; omega)
        let u := DeBruijnVertex.mk (a :: y) (by simp [hy_len, hD])
        ⟨u, by
          rw [deBruijnDigraph_adj, deBruijnAdj_iff_drop_eq_take hD]
          simp [u, y]⟩
      left_inv := fun ⟨u, huv⟩ ↦ by
        apply Subtype.ext; apply DeBruijnVertex.ext
        rw [deBruijnDigraph_adj, deBruijnAdj_iff_drop_eq_take hD] at huv
        have hu_ne : u.val ≠ [] := by
          intro h; have hl := u.length_val; rw [h, List.length_nil] at hl; omega
        change u.val.head hu_ne :: v.val.take (D - 1) = u.val
        have htail : u.val.drop 1 = u.val.tail := by rcases u.val with _ | ⟨_, _⟩ <;> rfl
        rw [← huv, htail, List.cons_head_tail hu_ne]
      right_inv := fun _ ↦ rfl }
  rw [Digraph.inDegree_eq_card_filter, ← Fintype.card_subtype, Fintype.card_congr e]

/-- Canonical equivalence between length-`m` `TauCeti.ArrowWalk`s in `deBruijnDigraph α D`
from `u` to `v` and `DeBruijnWalk α D m` walks with endpoints `u` and `v`. -/
noncomputable def arrowWalkLengthDeBruijnEquiv (α : Type*) {D m : ℕ} (u v : DeBruijnVertex α D) :
    { p : TauCeti.ArrowWalk (deBruijnDigraph α D).AdjHom u v // p.length = m } ≃
      { W : DeBruijnWalk α D m // W.1.head? = some u ∧ W.1.getLast? = some v } where
  toFun p :=
    ⟨⟨(Digraph.arrowWalkEquiv (deBruijnDigraph α D) u v p.1).1, by
        have hlen1 :
            (Digraph.arrowWalkEquiv (deBruijnDigraph α D) u v p.1).1.length = p.1.length + 1 :=
          (congrArg List.length (Digraph.arrowWalkEquiv_apply_coe p.1)).trans
            (@Quiver.Path.vertices_length _ ⟨(deBruijnDigraph α D).AdjHom⟩ u v p.1)
        exact ⟨hlen1.trans (congrArg (· + 1) p.2),
          (Digraph.arrowWalkEquiv (deBruijnDigraph α D) u v p.1).2.1⟩⟩,
      (Digraph.arrowWalkEquiv (deBruijnDigraph α D) u v p.1).2.2⟩
  invFun W :=
    ⟨(Digraph.arrowWalkEquiv (deBruijnDigraph α D) u v).symm ⟨W.1.1, W.1.2.2, W.2⟩, by
      have hvert :
          ((Digraph.arrowWalkEquiv (deBruijnDigraph α D) u v).symm
            ⟨W.1.1, W.1.2.2, W.2⟩).vertices = W.1.1 :=
        Digraph.vertices_arrowWalkEquiv_symm_apply _
      have hlen1 :
          ((Digraph.arrowWalkEquiv (deBruijnDigraph α D) u v).symm
            ⟨W.1.1, W.1.2.2, W.2⟩).vertices.length =
              ((Digraph.arrowWalkEquiv (deBruijnDigraph α D) u v).symm
                ⟨W.1.1, W.1.2.2, W.2⟩).length + 1 :=
        @Quiver.Path.vertices_length _ ⟨(deBruijnDigraph α D).AdjHom⟩ u v _
      have hlen2 :
          ((Digraph.arrowWalkEquiv (deBruijnDigraph α D) u v).symm
            ⟨W.1.1, W.1.2.2, W.2⟩).vertices.length = W.1.1.length :=
        congrArg List.length hvert
      have hlen3 : W.1.1.length = m + 1 := W.1.2.1
      omega⟩
  left_inv p := by
    ext
    change (Digraph.arrowWalkEquiv (deBruijnDigraph α D) u v).symm
      (Digraph.arrowWalkEquiv (deBruijnDigraph α D) u v p.1) = p.1
    exact (Digraph.arrowWalkEquiv (deBruijnDigraph α D) u v).symm_apply_apply p.1
  right_inv W := by
    ext1; ext1
    change ((Digraph.arrowWalkEquiv (deBruijnDigraph α D) u v)
      ((Digraph.arrowWalkEquiv (deBruijnDigraph α D) u v).symm ⟨W.1.1, W.1.2.2, W.2⟩)).1 =
        W.1.1
    rw [(Digraph.arrowWalkEquiv (deBruijnDigraph α D) u v).apply_symm_apply]

/-- For `1 ≤ D`, length-`m` arrow walks from `u` to `v` in `deBruijnDigraph α D` correspond
bijectively to words `w` of length `D + m` with prefix `u.val` and suffix `v.val`. -/
noncomputable def arrowWalkLengthDeBruijnEquivWord (α : Type*) {D m : ℕ} (hD : 1 ≤ D)
    (u v : DeBruijnVertex α D) :
    { p : TauCeti.ArrowWalk (deBruijnDigraph α D).AdjHom u v // p.length = m } ≃
      { w : List α // w.length = D + m ∧ w.take D = u.val ∧ w.drop m = v.val } where
  toFun p :=
    let q := arrowWalkLengthDeBruijnEquiv α u v p
    let w := (List.deBruijnWalkEquiv α hD m).symm q.1
    ⟨w.1, w.2, by
      have h0 := List.drop_take_deBruijnVerticesToWord hD q.1.1 q.1.2.2 0 (by rw [q.1.2.1]; omega)
      have hhead := q.2.1
      have hlen : q.1.1.length = m + 1 := q.1.2.1
      have hne : q.1.1 ≠ [] := by intro h0'; rw [h0', List.length_nil] at hlen; omega
      have hhead' : q.1.1.head hne = u := by
        rw [List.head?_eq_some_head hne, Option.some.injEq] at hhead; exact hhead
      have hq0 : q.1.1[0]'(by omega) = u := (List.head_eq_getElem hne).symm.trans hhead'
      simpa [w, hq0] using h0, by
      have hm := List.drop_take_deBruijnVerticesToWord hD q.1.1 q.1.2.2 m (by rw [q.1.2.1]; omega)
      have hlast := q.2.2
      have hlen : q.1.1.length = m + 1 := q.1.2.1
      have hne : q.1.1 ≠ [] := by intro h0'; rw [h0', List.length_nil] at hlen; omega
      have hlast' : q.1.1.getLast hne = v := by
        rw [List.getLast?_eq_some_getLast hne, Option.some.injEq] at hlast; exact hlast
      have hidx : q.1.1.length - 1 = m := by rw [hlen]; omega
      have hqm : q.1.1[m]'(by omega) = v := by
        calc q.1.1[m]'(by omega) = q.1.1[q.1.1.length - 1]'(by omega) := by
              congr 1; exact hidx.symm
          _ = q.1.1.getLast hne := (List.getLast_eq_getElem hne).symm
          _ = v := hlast'
      have htake : ((w.1.drop m).take D) = w.1.drop m :=
        List.take_of_length_le (by simp [w.2])
      rw [← htake]
      simpa [w, hqm] using hm⟩
  invFun w :=
    let W := List.deBruijnWalkEquiv α hD m ⟨w.1, w.2.1⟩
    have hhead : W.1.head? = some u := by
      have hlen : W.1.length = m + 1 := W.2.1
      have hne : W.1 ≠ [] := by intro h0; rw [h0, List.length_nil] at hlen; omega
      have h0 : (W.1[0]'(by omega)).val = u.val := by
        simp only [W, List.deBruijnWalkEquiv_apply_val, List.getElem_wordToDeBruijnVertices,
          List.drop_zero, w.2.2.1]
      rw [List.head?_eq_some_head hne, Option.some.injEq, List.head_eq_getElem]
      exact DeBruijnVertex.ext h0
    have hlast : W.1.getLast? = some v := by
      have hlen : W.1.length = m + 1 := W.2.1
      have hne : W.1 ≠ [] := by intro h0; rw [h0, List.length_nil] at hlen; omega
      have hm_eq : (W.1[W.1.length - 1]'(by omega)).val = v.val := by
        simp only [W, List.deBruijnWalkEquiv_apply_val, List.getElem_wordToDeBruijnVertices,
          List.length_wordToDeBruijnVertices, Nat.add_sub_cancel, w.2.2.2,
          List.take_of_length_le v.length_val.le]
      rw [List.getLast?_eq_some_getLast hne, Option.some.injEq, List.getLast_eq_getElem]
      exact DeBruijnVertex.ext hm_eq
    (arrowWalkLengthDeBruijnEquiv α u v).symm ⟨W, hhead, hlast⟩
  left_inv p := by
    dsimp only
    have hsub : ∀ {W₁ W₂ : DeBruijnWalk α D m} (h : W₁ = W₂)
        {h₁ : W₁.1.head? = some u ∧ W₁.1.getLast? = some v}
        {h₂ : W₂.1.head? = some u ∧ W₂.1.getLast? = some v},
        (⟨W₁, h₁⟩ :
          { W : DeBruijnWalk α D m // W.1.head? = some u ∧ W.1.getLast? = some v }) =
          ⟨W₂, h₂⟩ := by
      intro W₁ W₂ h h₁ h₂; subst h; rfl
    have heq := (List.deBruijnWalkEquiv α hD m).apply_symm_apply
      (arrowWalkLengthDeBruijnEquiv α u v p).1
    rw [hsub heq]
    exact (arrowWalkLengthDeBruijnEquiv α u v).symm_apply_apply p
  right_inv w := by
    apply Subtype.ext
    dsimp only
    rw [(arrowWalkLengthDeBruijnEquiv α u v).apply_symm_apply]
    exact congrArg Subtype.val
      ((List.deBruijnWalkEquiv α hD m).symm_apply_apply ⟨w.1, w.2.1⟩)

/-- For `1 ≤ D`, there exists an `m`-edge directed walk from `u` to `v` in `deBruijnDigraph α D`
if and only if there is a word `w` of length `D + m` starting with `u.val` and ending with
`v.val`. -/
theorem exists_arrowWalk_deBruijnDigraph_iff_exists_word {D m : ℕ} (hD : 1 ≤ D)
    (u v : DeBruijnVertex α D) :
    (∃ p : TauCeti.ArrowWalk (deBruijnDigraph α D).AdjHom u v, p.length = m) ↔
      ∃ w : List α, w.length = D + m ∧ w.take D = u.val ∧ w.drop m = v.val := by
  constructor
  · rintro ⟨p, hp⟩
    let w := arrowWalkLengthDeBruijnEquivWord α hD u v ⟨p, hp⟩
    exact ⟨w.1, w.2⟩
  · rintro ⟨w, hw⟩
    let p := (arrowWalkLengthDeBruijnEquivWord α hD u v).symm ⟨w, hw⟩
    exact ⟨p.1, p.2⟩

private lemma exists_arrowWalk_le_D_deBruijnDigraph (α : Type*) (D : ℕ)
    (u v : DeBruijnVertex α D) :
    ∃ p : TauCeti.ArrowWalk (deBruijnDigraph α D).AdjHom u v, p.length ≤ D := by
  rcases D with _ | D'
  · have huv : u = v := by
      ext1; rw [List.length_eq_zero_iff.mp u.length_val, List.length_eq_zero_iff.mp v.length_val]
    subst huv
    exact ⟨TauCeti.ArrowWalk.nil u, by simp⟩
  · have hD : 1 ≤ D' + 1 := Nat.succ_pos D'
    let w := u.val ++ v.val
    have hw : w.length = (D' + 1) + (D' + 1) := by simp [w, u.length_val, v.length_val]
    have htake : w.take (D' + 1) = u.val := List.take_left' u.length_val
    have hdrop : w.drop (D' + 1) = v.val := List.drop_left' u.length_val
    obtain ⟨p, hp⟩ := (exists_arrowWalk_deBruijnDigraph_iff_exists_word hD u v).mpr
      ⟨w, hw, htake, hdrop⟩
    exact ⟨p, by omega⟩

/-- Every De Bruijn digraph `deBruijnDigraph α D` is strongly connected. -/
theorem isStronglyConnected_deBruijnDigraph (α : Type*) (D : ℕ) :
    (deBruijnDigraph α D).IsStronglyConnected := by
  rw [Digraph.isStronglyConnected_iff_forall_reflTransGen]
  intro u v
  rw [← Digraph.nonempty_arrowWalk_iff_reflTransGen]
  obtain ⟨p, _⟩ := exists_arrowWalk_le_D_deBruijnDigraph α D u v
  exact ⟨p⟩

/-- Extended diameter of `deBruijnDigraph α D` is at most `D`. -/
theorem ediam_deBruijnDigraph_le (α : Type*) (D : ℕ) : (deBruijnDigraph α D).ediam ≤ D := by
  rw [Digraph.ediam_le_iff]
  intro u v
  obtain ⟨p, hp⟩ := exists_arrowWalk_le_D_deBruijnDigraph α D u v
  exact (Digraph.edist_le_length p).trans (Nat.cast_le.mpr hp)

/-- Finite diameter of `deBruijnDigraph α D` is at most `D`. -/
theorem diam_deBruijnDigraph_le (α : Type*) (D : ℕ) : (deBruijnDigraph α D).diam ≤ D := by
  have hne : (deBruijnDigraph α D).ediam ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top D) (ediam_deBruijnDigraph_le α D)
  rw [← Nat.cast_le (α := ℕ∞), Digraph.diam_def, ENat.natCast_toNat hne]
  exact ediam_deBruijnDigraph_le α D

/-- When `2 ≤ Fintype.card α`, the diameter of `deBruijnDigraph α D` is exactly `D`. -/
theorem diam_deBruijnDigraph [Fintype α] (hcard : 2 ≤ Fintype.card α) (D : ℕ) :
    (deBruijnDigraph α D).diam = D := by
  rcases D with _ | D'
  · exact Nat.le_zero.mp (diam_deBruijnDigraph_le α 0)
  · classical
    refine le_antisymm (diam_deBruijnDigraph_le α (D' + 1)) ?_
    have hD : 1 ≤ D' + 1 := Nat.succ_pos D'
    have hpos : 0 < (Finset.univ : Finset α).card := by rw [Finset.card_univ]; omega
    obtain ⟨a, -⟩ := Finset.card_pos.mp hpos
    have hlt1 : ({a} : Finset α).card < (Finset.univ : Finset α).card := by
      rw [Finset.card_univ, Finset.card_singleton]; omega
    obtain ⟨b, -, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt1
    have hab : a ≠ b := fun h ↦ hb (by simp [h])
    let u : DeBruijnVertex α (D' + 1) :=
      DeBruijnVertex.mk (List.replicate (D' + 1) a) (List.length_replicate)
    let v : DeBruijnVertex α (D' + 1) :=
      DeBruijnVertex.mk (List.replicate (D' + 1) b) (List.length_replicate)
    have hdist_ge : D' + 1 ≤ (deBruijnDigraph α (D' + 1)).dist u v := by
      by_contra! hlt
      let m := (deBruijnDigraph α (D' + 1)).dist u v
      have hsc := isStronglyConnected_deBruijnDigraph α (D' + 1)
      obtain ⟨p, _, hp⟩ := hsc.exists_isPath_length_eq_dist u v
      obtain ⟨w, hw, htake, hdrop⟩ :=
        (exists_arrowWalk_deBruijnDigraph_iff_exists_word hD u v).mp ⟨p, hp⟩
      have hm_lt : m < D' + 1 := hlt
      have h1 : (w.take (D' + 1))[m]? = some (w[m]'(by omega)) := by simp [hm_lt]
      have h2 : u.val[m]? = some a := by simp [u, hm_lt]
      have h3 : (w.drop m)[0]? = some (w[m]'(by omega)) := by
        rw [List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem]
      have h4 : v.val[0]? = some b := by simp [v]
      rw [htake, h2, Option.some.injEq] at h1
      rw [hdrop, h4, Option.some.injEq] at h3
      exact hab (h1.trans h3.symm)
    exact hdist_ge.trans ((isStronglyConnected_deBruijnDigraph α (D' + 1)).dist_le_diam u v)

end DeBruijnMetrics

section NetworkFamily

/-- Digraph family selector: De Bruijn (`B(d, D)`) vs. Kautz (`K(d, D)`). -/
inductive NetworkKind : Type
  | deBruijn
  | kautz
  deriving DecidableEq, Repr

/-- Alphabet size corresponding to degree `d` in family `kind`: `d` for De Bruijn and `d + 1`
for Kautz. -/
def alphabetCard (kind : NetworkKind) (d : ℕ) : ℕ :=
  match kind with
  | .deBruijn => d
  | .kautz => d + 1

@[simp, grind =]
lemma alphabetCard_deBruijn (d : ℕ) : alphabetCard .deBruijn d = d := rfl

@[simp, grind =]
lemma alphabetCard_kautz (d : ℕ) : alphabetCard .kautz d = d + 1 := rfl

/-- Total number of vertices in `B(d, D)` (`d^D`) or `K(d, D)` (`d^D + d^(D - 1)` for `1 ≤ D`). -/
def vertexCount (kind : NetworkKind) (d D : ℕ) : ℕ :=
  match kind with
  | .deBruijn => d ^ D
  | .kautz => d ^ D + d ^ (D - 1)

@[simp, grind =]
lemma vertexCount_deBruijn (d D : ℕ) : vertexCount .deBruijn d D = d ^ D := rfl

@[simp, grind =]
lemma vertexCount_kautz (d D : ℕ) : vertexCount .kautz d D = d ^ D + d ^ (D - 1) := rfl

/-- Vertex type of the `D`-dimensional network `B(α, D)` or `K(α, D)`, wrapping the canonical
`DeBruijnVertex` or `Digraph.KautzVertex` carrier. -/
def NetworkVertex (kind : NetworkKind) (α : Type*) (D : ℕ) : Type _ :=
  match kind with
  | .deBruijn => DeBruijnVertex α D
  | .kautz => Digraph.KautzVertex α D

noncomputable instance instFintypeNetworkVertex (kind : NetworkKind) (α : Type*) [Fintype α]
    (D : ℕ) : Fintype (NetworkVertex kind α D) :=
  match kind with
  | .deBruijn => DeBruijnVertex.instFintype D
  | .kautz => Digraph.KautzVertex.instFintype D

instance instDecidableEqNetworkVertex (kind : NetworkKind) (α : Type*) [DecidableEq α] (D : ℕ) :
    DecidableEq (NetworkVertex kind α D) :=
  match kind with
  | .deBruijn => DeBruijnVertex.instDecidableEq D
  | .kautz => Digraph.KautzVertex.instDecidableEq D

namespace NetworkVertex

variable {kind : NetworkKind} {α : Type*} {D : ℕ}

/-- Underlying length-`D` sequence representation `v_1 v_2 ⋯ v_D` of a vertex. -/
def seq : NetworkVertex kind α D → List α :=
  match kind with
  | .deBruijn => fun u ↦ u.val
  | .kautz => fun u ↦ u.val

lemma seq_deBruijn (u : NetworkVertex .deBruijn α D) :
    u.seq = (u : DeBruijnVertex α D).val := rfl

lemma seq_kautz (u : NetworkVertex .kautz α D) :
    u.seq = (u : Digraph.KautzVertex α D).val := rfl

@[simp, grind =]
lemma length_seq (u : NetworkVertex kind α D) : u.seq.length = D := by
  cases kind with
  | deBruijn => exact u.length_val
  | kautz => exact u.length_val

lemma isChain_seq_of_kautz (u : NetworkVertex .kautz α D) : u.seq.IsChain (· ≠ ·) :=
  u.isChain_val

@[ext]
lemma ext {u v : NetworkVertex kind α D} (h : u.seq = v.seq) : u = v := by
  cases kind with
  | deBruijn => exact DeBruijnVertex.ext h
  | kautz => exact Digraph.KautzVertex.ext h

/-- Constructor for a De Bruijn vertex from a word of length `D`. -/
def mkDeBruijn (w : List α) (hw : w.length = D) : NetworkVertex .deBruijn α D :=
  DeBruijnVertex.mk w hw

@[simp, grind =]
lemma seq_mkDeBruijn (w : List α) (hw : w.length = D) : (mkDeBruijn w hw).seq = w := rfl

/-- Constructor for a Kautz vertex from a non-repetitive word of length `D`. -/
def mkKautz (w : List α) (hw : w.length = D) (hc : w.IsChain (· ≠ ·)) :
    NetworkVertex .kautz α D :=
  Digraph.KautzVertex.mk w hw hc

@[simp, grind =]
lemma seq_mkKautz (w : List α) (hw : w.length = D) (hc : w.IsChain (· ≠ ·)) :
    (mkKautz w hw hc).seq = w := rfl

/-- Constructor for `NetworkVertex` from a word of length `D` that is non-repetitive in the
Kautz case. -/
def mk (kind : NetworkKind) (w : List α) (hw : w.length = D)
    (hc : kind = .kautz → w.IsChain (· ≠ ·)) : NetworkVertex kind α D :=
  match kind with
  | .deBruijn => DeBruijnVertex.mk w hw
  | .kautz => Digraph.KautzVertex.mk w hw (hc rfl)

@[simp, grind =]
lemma seq_mk (kind : NetworkKind) (w : List α) (hw : w.length = D)
    (hc : kind = .kautz → w.IsChain (· ≠ ·)) : (mk kind w hw hc).seq = w := by
  cases kind <;> rfl

/-- 1-indexed inclusive subsequence `v_{[a, b]}` (`v_a v_{a+1} ⋯ v_b`) of `v.seq`, returning `[]`
whenever `a > b`. -/
def subseq (v : NetworkVertex kind α D) (a b : ℕ) : List α :=
  (v.seq.take b).drop (a - 1)

lemma subseq_def (v : NetworkVertex kind α D) (a b : ℕ) :
    v.subseq a b = (v.seq.take b).drop (a - 1) := rfl

lemma subseq_eq_drop_take (v : NetworkVertex kind α D) (a b : ℕ) :
    v.subseq a b = (v.seq.drop (a - 1)).take (b - (a - 1)) := by
  simp only [subseq_def, List.drop_take]

lemma subseq_eq_nil_of_lt {v : NetworkVertex kind α D} {a b : ℕ} (ha : 1 ≤ a) (hab : b < a) :
    v.subseq a b = [] := by
  rw [subseq_eq_drop_take]
  have hzero : b - (a - 1) = 0 := by omega
  rw [hzero, List.take_zero]

lemma length_subseq {v : NetworkVertex kind α D} {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hb : b ≤ D) : (v.subseq a b).length = b - a + 1 := by
  rw [subseq_eq_drop_take, List.length_take_of_le (by simp [v.length_seq]; omega)]
  omega

/-- Transport a vertex along an alphabet bijection `e : α ≃ β`. -/
def mapEquiv {β : Type*} (e : α ≃ β) (kind : NetworkKind) (D : ℕ) :
    NetworkVertex kind α D ≃ NetworkVertex kind β D :=
  match kind with
  | .deBruijn =>
      { toFun := fun (u : DeBruijnVertex α D) ↦
          DeBruijnVertex.mk (u.val.map e) ((List.length_map e).trans u.length_val)
        invFun := fun (v : DeBruijnVertex β D) ↦
          DeBruijnVertex.mk (v.val.map e.symm) ((List.length_map e.symm).trans v.length_val)
        left_inv := fun (u : DeBruijnVertex α D) ↦
          DeBruijnVertex.ext (by simp)
        right_inv := fun (v : DeBruijnVertex β D) ↦
          DeBruijnVertex.ext (by simp) }
  | .kautz => Digraph.KautzVertex.mapEquiv e D

@[simp, grind =]
lemma seq_mapEquiv {β : Type*} (e : α ≃ β) (u : NetworkVertex kind α D) :
    (mapEquiv e kind D u).seq = u.seq.map e := by
  cases kind <;> rfl

end NetworkVertex

/-- Number of vertices of `networkDigraph kind α D` matches `vertexCount kind d D` when `1 ≤ D`
and `Fintype.card α = alphabetCard kind d`. -/
lemma card_networkVertex (kind : NetworkKind) {α : Type*} [Fintype α] {d D : ℕ}
    (hD : 1 ≤ D) (hcard : Fintype.card α = alphabetCard kind d) :
    Fintype.card (NetworkVertex kind α D) = vertexCount kind d D := by
  cases kind with
  | deBruijn =>
    change Fintype.card (DeBruijnVertex α D) = d ^ D
    rw [DeBruijnVertex.card, hcard, alphabetCard_deBruijn]
  | kautz =>
    change Fintype.card (Digraph.KautzVertex α D) = d ^ D + d ^ (D - 1)
    exact Digraph.KautzVertex.card_eq_pow_add hcard hD

/-- When `1 ≤ D`, `2 ≤ d`, and `Fintype.card α = alphabetCard kind d`, `NetworkVertex kind α D`
is nonempty. -/
lemma nonempty_networkVertex (kind : NetworkKind) {α : Type*} [Fintype α] {d D : ℕ}
    (hd : 2 ≤ d) (hD : 1 ≤ D) (hcard : Fintype.card α = alphabetCard kind d) :
    Nonempty (NetworkVertex kind α D) := by
  rw [← Fintype.card_pos_iff, card_networkVertex kind hD hcard]
  cases kind with
  | deBruijn => exact pow_pos (by omega) D
  | kautz => exact add_pos_of_pos_of_nonneg (pow_pos (by omega) D) (Nat.zero_le _)

/-- The canonical digraph carrier for `B(α, D)` or `K(α, D)`. -/
def networkDigraph (kind : NetworkKind) (α : Type*) (D : ℕ) :
    Digraph (NetworkVertex kind α D) :=
  match kind with
  | .deBruijn => deBruijnDigraph α D
  | .kautz => Digraph.kautzDigraph α D

lemma networkDigraph_deBruijn (α : Type*) (D : ℕ) :
    networkDigraph .deBruijn α D = deBruijnDigraph α D := rfl

lemma networkDigraph_kautz (α : Type*) (D : ℕ) :
    networkDigraph .kautz α D = Digraph.kautzDigraph α D := rfl

instance instDecidableRelNetworkDigraphAdj (kind : NetworkKind) (α : Type*) [DecidableEq α]
    (D : ℕ) : DecidableRel (networkDigraph kind α D).Adj :=
  match kind with
  | .deBruijn => instDecidableRelDeBruijnAdj
  | .kautz => Digraph.instDecidableRelKautzDigraphAdj

/-- Both `B(d, D)` and `K(d, D)` (`1 ≤ D`, `Fintype.card α = alphabetCard kind d`) are
`d`-regular digraphs. -/
theorem isRegularOfDegree_networkDigraph (kind : NetworkKind) {α : Type*} [Fintype α]
    {d D : ℕ} (hD : 1 ≤ D) (hcard : Fintype.card α = alphabetCard kind d) :
    (networkDigraph kind α D).IsRegularOfDegree d := by
  rw [Digraph.isRegularOfDegree_iff]
  intro v
  cases kind with
  | deBruijn =>
    change (deBruijnDigraph α D).outDegree v = d ∧ (deBruijnDigraph α D).inDegree v = d
    rw [outDegree_deBruijnDigraph hD v, inDegree_deBruijnDigraph hD v, hcard,
      alphabetCard_deBruijn]
    exact ⟨rfl, rfl⟩
  | kautz =>
    change (Digraph.kautzDigraph α D).outDegree v = d ∧ (Digraph.kautzDigraph α D).inDegree v = d
    rw [Digraph.outDegree_kautzDigraph hD v, Digraph.inDegree_kautzDigraph hD v, hcard,
      alphabetCard_kautz, Nat.add_sub_cancel]
    exact ⟨rfl, rfl⟩

/-- Every `networkDigraph kind α D` is strongly connected. -/
theorem isStronglyConnected_networkDigraph (kind : NetworkKind) (α : Type*) (D : ℕ) :
    (networkDigraph kind α D).IsStronglyConnected := by
  cases kind with
  | deBruijn => exact isStronglyConnected_deBruijnDigraph α D
  | kautz => exact Digraph.isStronglyConnected_kautzDigraph α D

/-- Extended diameter of `networkDigraph kind α D` is at most `D`. -/
theorem ediam_networkDigraph_le (kind : NetworkKind) (α : Type*) (D : ℕ) :
    (networkDigraph kind α D).ediam ≤ D := by
  cases kind with
  | deBruijn => exact ediam_deBruijnDigraph_le α D
  | kautz => exact Digraph.ediam_kautzDigraph_le α D

/-- Finite diameter of `networkDigraph kind α D` is at most `D`. -/
theorem diam_networkDigraph_le (kind : NetworkKind) (α : Type*) (D : ℕ) :
    (networkDigraph kind α D).diam ≤ D := by
  cases kind with
  | deBruijn => exact diam_deBruijnDigraph_le α D
  | kautz => exact Digraph.diam_kautzDigraph_le α D

/-- When `2 ≤ d` and `Fintype.card α = alphabetCard kind d`, `networkDigraph kind α D` has exact
diameter `D`. -/
theorem diam_networkDigraph (kind : NetworkKind) {α : Type*} [Fintype α] {d D : ℕ}
    (hd : 2 ≤ d) (hcard : Fintype.card α = alphabetCard kind d) :
    (networkDigraph kind α D).diam = D := by
  cases kind with
  | deBruijn =>
    change (deBruijnDigraph α D).diam = D
    exact diam_deBruijnDigraph (by rw [hcard, alphabetCard_deBruijn]; exact hd) D
  | kautz =>
    change (Digraph.kautzDigraph α D).diam = D
    exact Digraph.diam_kautzDigraph (by rw [hcard, alphabetCard_kautz]; omega) D

/-- Permuting the alphabet induces an automorphism of `networkDigraph kind α D`. -/
def networkDigraphMapPermIso (kind : NetworkKind) {α : Type*} (σ : Equiv.Perm α) (D : ℕ) :
    (networkDigraph kind α D).Iso (networkDigraph kind α D) :=
  match kind with
  | .deBruijn =>
      { toEquiv := NetworkVertex.mapEquiv σ .deBruijn D
        map_rel_iff' := by
          intro (u : DeBruijnVertex α D) (v : DeBruijnVertex α D)
          constructor
          · rintro ⟨x, a, b, hu, hv⟩
            have hu' : u.val.map σ = a :: x := hu
            have hv' : v.val.map σ = x ++ [b] := hv
            refine ⟨x.map σ.symm, σ.symm a, σ.symm b, ?_, ?_⟩
            · have h := congrArg (List.map σ.symm) hu'
              simpa using h
            · have h := congrArg (List.map σ.symm) hv'
              simpa using h
          · rintro ⟨x, a, b, hu, hv⟩
            refine ⟨x.map σ, σ a, σ b, ?_, ?_⟩
            · change u.val.map σ = σ a :: x.map σ
              simpa using congrArg (List.map σ) hu
            · change v.val.map σ = x.map σ ++ [σ b]
              simpa using congrArg (List.map σ) hv }
  | .kautz => Digraph.kautzDigraphMapPermIso σ D

@[simp]
lemma networkDigraphMapPermIso_apply (kind : NetworkKind) {α : Type*} (σ : Equiv.Perm α)
    (D : ℕ) (u : NetworkVertex kind α D) :
    networkDigraphMapPermIso kind σ D u = NetworkVertex.mapEquiv σ kind D u := by
  cases kind <;> rfl

/-- Characterization of walks of length `m` in `networkDigraph kind α D` (`1 ≤ D`) via words
of length `D + m`. -/
theorem exists_arrowWalk_networkDigraph_iff_exists_word {kind : NetworkKind} {α : Type*}
    {D m : ℕ} (hD : 1 ≤ D) (u v : NetworkVertex kind α D) :
    (∃ p : TauCeti.ArrowWalk (networkDigraph kind α D).AdjHom u v, p.length = m) ↔
      ∃ w : List α, w.length = D + m ∧ (kind = .kautz → w.IsChain (· ≠ ·)) ∧
        w.take D = u.seq ∧ w.drop m = v.seq := by
  cases kind with
  | deBruijn =>
    refine (exists_arrowWalk_deBruijnDigraph_iff_exists_word hD u v).trans ?_
    constructor
    · rintro ⟨w, hw, ht, hd⟩; exact ⟨w, hw, (fun h ↦ by cases h), ht, hd⟩
    · rintro ⟨w, hw, _, ht, hd⟩; exact ⟨w, hw, ht, hd⟩
  | kautz =>
    refine (Digraph.exists_arrowWalk_kautzDigraph_iff_exists_word hD u v).trans ?_
    constructor
    · rintro ⟨w, hw, hc, ht, hd⟩; exact ⟨w, hw, (fun _ ↦ hc), ht, hd⟩
    · rintro ⟨w, hw, hc, ht, hd⟩; exact ⟨w, hw, hc rfl, ht, hd⟩

end NetworkFamily

section WalkLayersAndShortestPaths

variable {kind : NetworkKind} {α : Type*} {D : ℕ}

/-- Walk layer `S_i(v)`: the set of vertices reachable from `v` by a directed walk of exact
length `i`. -/
def walkLayer (kind : NetworkKind) {α : Type*} (D : ℕ)
    (v : NetworkVertex kind α D) (i : ℕ) : Set (NetworkVertex kind α D) :=
  { u | ∃ p : TauCeti.ArrowWalk (networkDigraph kind α D).AdjHom v u, p.length = i }

lemma mem_walkLayer_iff {v u : NetworkVertex kind α D} {i : ℕ} :
    u ∈ walkLayer kind D v i ↔
      ∃ p : TauCeti.ArrowWalk (networkDigraph kind α D).AdjHom v u, p.length = i :=
  Iff.rfl

@[simp]
lemma walkLayer_zero (v : NetworkVertex kind α D) : walkLayer kind D v 0 = {v} := by
  ext u
  simp only [mem_walkLayer_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨p, hp⟩
    cases p with
    | nil => rfl
    | cons _ _ => simp at hp
  · rintro rfl
    exact ⟨TauCeti.ArrowWalk.nil u, rfl⟩

@[simp]
lemma walkLayer_one (v : NetworkVertex kind α D) :
    walkLayer kind D v 1 = (networkDigraph kind α D).outNeighborSet v := by
  ext u
  simp only [mem_walkLayer_iff, Digraph.mem_outNeighborSet_iff]
  constructor
  · rintro ⟨p, hp⟩
    cases p with
    | nil => simp at hp
    | cons p' e =>
      cases p' with
      | nil => exact e.down
      | cons _ _ => simp at hp
  · intro hadj
    exact ⟨(TauCeti.ArrowWalk.nil v).cons ⟨hadj⟩, rfl⟩

lemma walkLayer_add_subset {v w : NetworkVertex kind α D} {a b : ℕ}
    (hw : w ∈ walkLayer kind D v a) :
    walkLayer kind D w b ⊆ walkLayer kind D v (a + b) := by
  intro u hu
  obtain ⟨p, hp⟩ := hw
  obtain ⟨q, hq⟩ := hu
  exact ⟨p.comp q, by simp [hp, hq]⟩

lemma walkLayer_succ_subset_of_mem_one {v w : NetworkVertex kind α D} {l : ℕ}
    (hw : w ∈ walkLayer kind D v 1) :
    walkLayer kind D w l ⊆ walkLayer kind D v (l + 1) := by
  simpa [Nat.add_comm] using walkLayer_add_subset (b := l) hw

lemma mem_walkLayer_of_dist_eq {v u : NetworkVertex kind α D} {i : ℕ}
    (h : (networkDigraph kind α D).dist v u = i) : u ∈ walkLayer kind D v i := by
  have hsc := isStronglyConnected_networkDigraph kind α D
  obtain ⟨p, _, hp⟩ := hsc.exists_isPath_length_eq_dist v u
  exact ⟨p, hp.trans h⟩

/-- Equation `(layer-previ)`: in `B(d, D)` and `K(d, D)`, the distance layer `S_i^⋆(v)` is
`S_i(v) \ ⋃_{k < i} S_k(v)`. -/
theorem distLayer_eq_walkLayer_sdiff (kind : NetworkKind) (α : Type*) (D : ℕ)
    (v : NetworkVertex kind α D) (i : ℕ) :
    (networkDigraph kind α D).distLayer v i =
      walkLayer kind D v i \ ⋃ k ∈ Finset.range i, walkLayer kind D v k := by
  have hsc := isStronglyConnected_networkDigraph kind α D
  ext u
  simp only [Digraph.mem_distLayer_iff, ← hsc.natCast_dist_eq_edist, Nat.cast_inj,
    Set.mem_sdiff, Set.mem_iUnion, Finset.mem_range, exists_prop, not_exists, not_and]
  constructor
  · intro hdist
    refine ⟨mem_walkLayer_of_dist_eq hdist, fun k hk ⟨p, hp⟩ ↦ ?_⟩
    have hle := hsc.dist_le_length p
    omega
  · rintro ⟨⟨p, hp⟩, hno⟩
    have hle : (networkDigraph kind α D).dist v u ≤ i := hp ▸ hsc.dist_le_length p
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact False.elim (hno _ hlt (mem_walkLayer_of_dist_eq rfl))
    · exact heq

/-- Distance layers vanish above the diameter: `D < i → distLayer v i = ∅`. -/
lemma distLayer_eq_empty_of_diam_lt (v : NetworkVertex kind α D) {i : ℕ} (hi : D < i) :
    (networkDigraph kind α D).distLayer v i = ∅ := by
  have hsc := isStronglyConnected_networkDigraph kind α D
  ext u
  simp only [Digraph.mem_distLayer_iff, ← hsc.natCast_dist_eq_edist, Nat.cast_inj,
    Set.mem_empty_iff_false, iff_false]
  intro hdist
  have hle : (networkDigraph kind α D).dist v u ≤ D := by
    rw [← Nat.cast_le (α := ℕ∞), hsc.natCast_dist_eq_edist]
    exact Digraph.edist_le_ediam.trans (ediam_networkDigraph_le kind α D)
  omega

/-- Sequence characterization of `walkLayer kind D v i` (`S_i(v)`) for `1 ≤ D` and `i ≤ D`. -/
theorem mem_walkLayer_iff_of_le (hD : 1 ≤ D) {i : ℕ} (hi : i ≤ D)
    (v u : NetworkVertex kind α D) :
    u ∈ walkLayer kind D v i ↔
      v.seq.drop i = u.seq.take (D - i) ∧
        (kind = .kautz → i = D → v.seq.getLast? ≠ u.seq.head?) := by
  rw [mem_walkLayer_iff, exists_arrowWalk_networkDigraph_iff_exists_word hD]
  constructor
  · rintro ⟨w, _, hchain, htake, hdrop⟩
    refine ⟨?_, ?_⟩
    · rw [← htake, List.drop_take, hdrop]
    · intro hk hiD
      have hw_split : w = v.seq ++ u.seq := by
        have hdropD : w.drop D = u.seq := hiD ▸ hdrop
        rw [← htake, ← hdropD, List.take_append_drop]
      have hc := hchain hk
      rw [hw_split, List.isChain_append] at hc
      have hv_ne : v.seq ≠ [] := by
        intro h; have hl := v.length_seq; rw [h, List.length_nil] at hl; omega
      have hu_ne : u.seq ≠ [] := by
        intro h; have hl := u.length_seq; rw [h, List.length_nil] at hl; omega
      intro hlast
      have h1 : v.seq.getLast hv_ne ∈ v.seq.getLast? := by
        rw [List.getLast?_eq_some_getLast hv_ne]; rfl
      have h2 : u.seq.head hu_ne ∈ u.seq.head? := by
        rw [List.head?_eq_some_head hu_ne]; rfl
      apply hc.2.2 (v.seq.getLast hv_ne) h1 (u.seq.head hu_ne) h2
      have heq : some (v.seq.getLast hv_ne) = some (u.seq.head hu_ne) := by
        rw [← List.getLast?_eq_some_getLast hv_ne, ← List.head?_eq_some_head hu_ne, hlast]
      exact Option.some.inj heq
  · rintro ⟨heq, hlast⟩
    let w := v.seq ++ u.seq.drop (D - i)
    have hdrop_len : (u.seq.drop (D - i)).length = i := by
      simp only [List.length_drop, u.length_seq]; omega
    have hw_len : w.length = D + i := by simp [w, v.length_seq, hdrop_len]
    have hw_take : w.take D = v.seq := List.take_left' v.length_seq
    have hw_drop : w.drop i = u.seq := by
      have hv_split : v.seq = v.seq.take i ++ v.seq.drop i := (List.take_append_drop i v.seq).symm
      have hti : (v.seq.take i).length = i :=
        List.length_take_of_le (by rw [v.length_seq]; exact hi)
      have hw_eq : w = v.seq.take i ++ (v.seq.drop i ++ u.seq.drop (D - i)) := by
        simp only [w]; conv_lhs => rw [hv_split, List.append_assoc]
      rw [hw_eq, List.drop_left' hti, heq, List.take_append_drop]
    refine ⟨w, hw_len, ?_, hw_take, hw_drop⟩
    intro hk
    subst hk
    cases eq_or_lt_of_le hi with
    | inl hiD =>
      have hzero : D - i = 0 := by omega
      simp only [w, hzero, List.drop_zero]
      rw [List.isChain_append]
      refine ⟨v.isChain_seq_of_kautz, u.isChain_seq_of_kautz, fun x hx y hy ↦ ?_⟩
      have hv_ne : v.seq ≠ [] := by
        intro h; have hl := v.length_seq; rw [h, List.length_nil] at hl; omega
      have hu_ne : u.seq ≠ [] := by
        intro h; have hl := u.length_seq; rw [h, List.length_nil] at hl; omega
      rw [List.getLast?_eq_some_getLast hv_ne, Option.mem_some_iff] at hx
      rw [List.head?_eq_some_head hu_ne, Option.mem_some_iff] at hy
      intro hxy
      apply hlast rfl hiD
      rw [List.getLast?_eq_some_getLast hv_ne, List.head?_eq_some_head hu_ne, hx, hy, hxy]
    | inr hiD =>
      rw [List.isChain_iff_getElem]
      intro r hr
      rw [hw_len] at hr
      by_cases hrD : r + 1 < D
      · have h1 : w[r]'(by omega) = v.seq[r]'(by rw [v.length_seq]; omega) := by
          have ha : (w.take D)[r]? = some (w[r]'(by omega)) := by simp [show r < D by omega]
          have hb : v.seq[r]? = some (v.seq[r]'(by rw [v.length_seq]; omega)) :=
            List.getElem?_eq_getElem _
          rw [hw_take, hb, Option.some.injEq] at ha; exact ha.symm
        have h2 : w[r + 1]'(by omega) = v.seq[r + 1]'(by rw [v.length_seq]; exact hrD) := by
          have ha : (w.take D)[r + 1]? = some (w[r + 1]'(by omega)) := by simp [hrD]
          have hb : v.seq[r + 1]? = some (v.seq[r + 1]'(by rw [v.length_seq]; exact hrD)) :=
            List.getElem?_eq_getElem _
          rw [hw_take, hb, Option.some.injEq] at ha; exact ha.symm
        rw [h1, h2]
        exact List.isChain_iff_getElem.mp v.isChain_seq_of_kautz r (by rw [v.length_seq]; exact hrD)
      · have hir : i ≤ r := by omega
        have h1 : w[r]'(by omega) = u.seq[r - i]'(by rw [u.length_seq]; omega) := by
          have ha : (w.drop i)[r - i]? = some (w[r]'(by omega)) := by
            rw [List.getElem?_drop, List.getElem?_eq_getElem (by omega)]
            congr 2; omega
          have hb : u.seq[r - i]? = some (u.seq[r - i]'(by rw [u.length_seq]; omega)) :=
            List.getElem?_eq_getElem _
          rw [hw_drop, hb, Option.some.injEq] at ha; exact ha.symm
        have h2 : w[r + 1]'(by omega) = u.seq[r - i + 1]'(by rw [u.length_seq]; omega) := by
          have ha : (w.drop i)[r - i + 1]? = some (w[r + 1]'(by omega)) := by
            rw [List.getElem?_drop, List.getElem?_eq_getElem (by omega)]
            congr 2; omega
          have hb : u.seq[r - i + 1]? = some (u.seq[r - i + 1]'(by rw [u.length_seq]; omega)) :=
            List.getElem?_eq_getElem _
          rw [hw_drop, hb, Option.some.injEq] at ha; exact ha.symm
        rw [h1, h2]
        exact List.isChain_iff_getElem.mp u.isChain_seq_of_kautz (r - i)
          (by rw [u.length_seq]; omega)

/-- Minimal prefix/suffix overlap characterization of distance `k` in `B(d, D)` and `K(d, D)`.
-/
theorem dist_eq_iff_min_drop_eq_take (hD : 1 ≤ D) {v z : NetworkVertex kind α D} {k : ℕ} :
    (networkDigraph kind α D).dist v z = k ↔
      v.seq.drop k = z.seq.take (D - k) ∧
        ∀ m < k, v.seq.drop m ≠ z.seq.take (D - m) := by
  have hsc := isStronglyConnected_networkDigraph kind α D
  rw [← hsc.mem_distLayer_iff_dist]
  rcases lt_trichotomy k D with hk_lt | hk_eq | hk_gt
  · rw [distLayer_eq_walkLayer_sdiff, Set.mem_sdiff, Set.mem_iUnion, not_exists,
      mem_walkLayer_iff_of_le hD hk_lt.le]
    constructor
    · rintro ⟨⟨heq, _⟩, hno⟩
      refine ⟨heq, fun m hm heq_m ↦ hno m ?_⟩
      simp only [Finset.mem_range, Set.mem_iUnion, exists_prop]
      refine ⟨hm, ?_⟩
      rw [mem_walkLayer_iff_of_le hD (by omega)]
      exact ⟨heq_m, fun _ hbad ↦ by omega⟩
    · rintro ⟨heq, hno⟩
      refine ⟨⟨heq, fun _ hbad ↦ absurd hbad hk_lt.ne⟩, fun m hm ↦ ?_⟩
      simp only [Finset.mem_range, Set.mem_iUnion, exists_prop] at hm
      obtain ⟨hm_lt, hmem⟩ := hm
      rw [mem_walkLayer_iff_of_le hD (by omega)] at hmem
      exact hno m hm_lt hmem.1
  · subst k
    rw [distLayer_eq_walkLayer_sdiff, Set.mem_sdiff, Set.mem_iUnion, not_exists,
      mem_walkLayer_iff_of_le hD (le_refl D)]
    have hdrop_pred_iff : v.seq.drop (D - 1) = z.seq.take (D - (D - 1)) ↔
        v.seq.getLast? = z.seq.head? := by
      have hv_ne : v.seq ≠ [] := by
        intro h; have hl := v.length_seq; rw [h, List.length_nil] at hl; omega
      have hz_ne : z.seq ≠ [] := by
        intro h; have hl := z.length_seq; rw [h, List.length_nil] at hl; omega
      rw [List.getLast?_eq_some_getLast hv_ne, List.head?_eq_some_head hz_ne,
        Option.some.injEq, List.getLast_eq_getElem, List.head_eq_getElem]
      have hget : v.seq[v.seq.length - 1]'(by have := v.length_seq; omega) =
          v.seq[D - 1]'(by rw [v.length_seq]; omega) := by
        congr 1; rw [v.length_seq]
      rw [hget]
      constructor
      · intro heq
        have h0 := (List.ext_getElem_iff.mp heq).2 0 (by simp [v.length_seq]; omega)
          (by simp [z.length_seq]; omega)
        simpa only [List.getElem_drop, Nat.add_zero, List.getElem_take] using h0
      · intro heq
        apply List.ext_getElem
        · simp [v.length_seq, z.length_seq]
        · intro r hr _
          have hr0 : r = 0 := by simp [v.length_seq] at hr; omega
          subst hr0
          simpa only [List.getElem_drop, Nat.add_zero, List.getElem_take] using heq
    constructor
    · rintro ⟨⟨heq, _⟩, hno⟩
      refine ⟨heq, fun m hm heq_m ↦ hno m ?_⟩
      simp only [Finset.mem_range, Set.mem_iUnion, exists_prop]
      refine ⟨hm, ?_⟩
      rw [mem_walkLayer_iff_of_le hD hm.le]
      exact ⟨heq_m, fun _ hbad ↦ by omega⟩
    · rintro ⟨heq, hno⟩
      refine ⟨⟨heq, fun _ _ ↦ hdrop_pred_iff.not.mp (hno (D - 1) (by omega))⟩, fun m hm ↦ ?_⟩
      simp only [Finset.mem_range, Set.mem_iUnion, exists_prop] at hm
      obtain ⟨hm_lt, hmem⟩ := hm
      rw [mem_walkLayer_iff_of_le hD hm_lt.le] at hmem
      exact hno m hm_lt hmem.1
  · have h_false : z ∉ (networkDigraph kind α D).distLayer v k := by
      rw [distLayer_eq_empty_of_diam_lt v hk_gt]
      exact Set.notMem_empty z
    constructor
    · intro hmem
      exact absurd hmem h_false
    · rintro ⟨_, hno⟩
      exact False.elim (hno D hk_gt (by simp [v.length_seq]))

/-- For `1 ≤ D` and `m ≤ D`, any directed walk of length `m` from `v` to `z` in `networkDigraph`
is unique (at most one `ArrowWalk` of length `m` joins `v` to `z`). -/
theorem subsingleton_arrowWalk_of_le (hD : 1 ≤ D) {m : ℕ} (hm : m ≤ D)
    (v z : NetworkVertex kind α D) :
    Subsingleton
      { p : TauCeti.ArrowWalk (networkDigraph kind α D).AdjHom v z // p.length = m } := by
  refine ⟨fun p₁ p₂ ↦ ?_⟩
  have hinj : ∀ (p q : TauCeti.ArrowWalk (networkDigraph kind α D).AdjHom v z),
      p.length = m → q.length = m → p = q := by
    cases kind with
    | deBruijn =>
      intro p q hp hq
      let v' : DeBruijnVertex α D := v
      let z' : DeBruijnVertex α D := z
      let w₁ := arrowWalkLengthDeBruijnEquivWord α hD v' z' ⟨p, hp⟩
      let w₂ := arrowWalkLengthDeBruijnEquivWord α hD v' z' ⟨q, hq⟩
      have hw : w₁.1 = w₂.1 := by
        apply List.ext_getElem (by rw [w₁.2.1, w₂.2.1])
        intro i hi1 hi2
        have hlen1 : w₁.1.length = D + m := w₁.2.1
        have hlen2 : w₂.1.length = D + m := w₂.2.1
        by_cases hiD : i < D
        · have ha : (w₁.1.take D)[i]? = some (w₁.1[i]'hi1) := by simp [hiD]
          have hb : (w₂.1.take D)[i]? = some (w₂.1[i]'hi2) := by simp [hiD]
          rw [w₁.2.2.1] at ha; rw [w₂.2.2.1] at hb
          exact Option.some.inj (ha.symm.trans hb)
        · have hm_le : m ≤ i := by omega
          have ha : (w₁.1.drop m)[i - m]? = some (w₁.1[i]'hi1) := by
            rw [List.getElem?_drop, List.getElem?_eq_getElem (by omega)]; congr 2; omega
          have hb : (w₂.1.drop m)[i - m]? = some (w₂.1[i]'hi2) := by
            rw [List.getElem?_drop, List.getElem?_eq_getElem (by omega)]; congr 2; omega
          rw [w₁.2.2.2] at ha; rw [w₂.2.2.2] at hb
          exact Option.some.inj (ha.symm.trans hb)
      exact congrArg Subtype.val ((arrowWalkLengthDeBruijnEquivWord α hD v' z').injective
        (Subtype.ext hw))
    | kautz =>
      intro p q hp hq
      let v' : Digraph.KautzVertex α D := v
      let z' : Digraph.KautzVertex α D := z
      let q₁ := Digraph.arrowWalkLengthKautzEquiv α v' z' ⟨p, hp⟩
      let q₂ := Digraph.arrowWalkLengthKautzEquiv α v' z' ⟨q, hq⟩
      let w₁ := (List.kautzWalkEquiv α hD m).symm q₁.1
      let w₂ := (List.kautzWalkEquiv α hD m).symm q₂.1
      have h0₁ := List.drop_take_kautzVerticesToWord hD q₁.1.1 q₁.1.2.2 0 (by rw [q₁.1.2.1]; omega)
      have h0₂ := List.drop_take_kautzVerticesToWord hD q₂.1.1 q₂.1.2.2 0 (by rw [q₂.1.2.1]; omega)
      have hm₁ := List.drop_take_kautzVerticesToWord hD q₁.1.1 q₁.1.2.2 m (by rw [q₁.1.2.1]; omega)
      have hm₂ := List.drop_take_kautzVerticesToWord hD q₂.1.1 q₂.1.2.2 m (by rw [q₂.1.2.1]; omega)
      have hv₁ : w₁.1.take D = v'.val := by
        have hh : q₁.1.1.head? = some v' := q₁.2.1
        have hl : q₁.1.1.length = m + 1 := q₁.1.2.1
        have hne : q₁.1.1 ≠ [] := by intro h; rw [h, List.length_nil] at hl; omega
        rw [List.head?_eq_some_head hne, Option.some.injEq, List.head_eq_getElem] at hh
        simpa [w₁, hh] using h0₁
      have hv₂ : w₂.1.take D = v'.val := by
        have hh : q₂.1.1.head? = some v' := q₂.2.1
        have hl : q₂.1.1.length = m + 1 := q₂.1.2.1
        have hne : q₂.1.1 ≠ [] := by intro h; rw [h, List.length_nil] at hl; omega
        rw [List.head?_eq_some_head hne, Option.some.injEq, List.head_eq_getElem] at hh
        simpa [w₂, hh] using h0₂
      have hz₁ : w₁.1.drop m = z'.val := by
        have hl : q₁.1.1.getLast? = some z' := q₁.2.2
        have hlen : q₁.1.1.length = m + 1 := q₁.1.2.1
        have hne : q₁.1.1 ≠ [] := by intro h; rw [h, List.length_nil] at hlen; omega
        rw [List.getLast?_eq_some_getLast hne, Option.some.injEq, List.getLast_eq_getElem] at hl
        have hidx : q₁.1.1.length - 1 = m := by rw [hlen]; omega
        have hqm : q₁.1.1[m]'(by omega) = z' := by
          calc q₁.1.1[m]'(by omega) = q₁.1.1[q₁.1.1.length - 1]'(by omega) := by
                congr 1; exact hidx.symm
            _ = z' := hl
        have htake : (w₁.1.drop m).take D = w₁.1.drop m :=
          List.take_of_length_le (by simp [w₁.2.1])
        rw [← htake]; simpa [w₁, hqm] using hm₁
      have hz₂ : w₂.1.drop m = z'.val := by
        have hl : q₂.1.1.getLast? = some z' := q₂.2.2
        have hlen : q₂.1.1.length = m + 1 := q₂.1.2.1
        have hne : q₂.1.1 ≠ [] := by intro h; rw [h, List.length_nil] at hlen; omega
        rw [List.getLast?_eq_some_getLast hne, Option.some.injEq, List.getLast_eq_getElem] at hl
        have hidx : q₂.1.1.length - 1 = m := by rw [hlen]; omega
        have hqm : q₂.1.1[m]'(by omega) = z' := by
          calc q₂.1.1[m]'(by omega) = q₂.1.1[q₂.1.1.length - 1]'(by omega) := by
                congr 1; exact hidx.symm
            _ = z' := hl
        have htake : (w₂.1.drop m).take D = w₂.1.drop m :=
          List.take_of_length_le (by simp [w₂.2.1])
        rw [← htake]; simpa [w₂, hqm] using hm₂
      have hw : w₁.1 = w₂.1 := by
        apply List.ext_getElem (by rw [w₁.2.1, w₂.2.1])
        intro i hi1 hi2
        have hlen1 : w₁.1.length = D + m := w₁.2.1
        have hlen2 : w₂.1.length = D + m := w₂.2.1
        by_cases hiD : i < D
        · have ha : (w₁.1.take D)[i]? = some (w₁.1[i]'hi1) := by simp [hiD]
          have hb : (w₂.1.take D)[i]? = some (w₂.1[i]'hi2) := by simp [hiD]
          rw [hv₁] at ha; rw [hv₂] at hb
          exact Option.some.inj (ha.symm.trans hb)
        · have ha : (w₁.1.drop m)[i - m]? = some (w₁.1[i]'hi1) := by
            rw [List.getElem?_drop, List.getElem?_eq_getElem (by omega)]; congr 2; omega
          have hb : (w₂.1.drop m)[i - m]? = some (w₂.1[i]'hi2) := by
            rw [List.getElem?_drop, List.getElem?_eq_getElem (by omega)]; congr 2; omega
          rw [hz₁] at ha; rw [hz₂] at hb
          exact Option.some.inj (ha.symm.trans hb)
      have hq_eq : q₁ = q₂ := by
        apply Subtype.ext
        exact (List.kautzWalkEquiv α hD m).symm.injective (Subtype.ext hw)
      exact congrArg (fun x ↦ x.1) ((Digraph.arrowWalkLengthKautzEquiv α v' z').injective hq_eq)
  exact Subtype.ext (hinj p₁.1 p₂.1 p₁.2 p₂.2)

/-- In `B(d, D)` and `K(d, D)` (`1 ≤ D`), there is a unique shortest directed walk from `v` to
`z`. -/
theorem existsUnique_arrowWalk_length_eq_dist (hD : 1 ≤ D) (v z : NetworkVertex kind α D) :
    ∃! p : TauCeti.ArrowWalk (networkDigraph kind α D).AdjHom v z,
      p.length = (networkDigraph kind α D).dist v z := by
  have hsc := isStronglyConnected_networkDigraph kind α D
  obtain ⟨p, _, hp⟩ := hsc.exists_isPath_length_eq_dist v z
  have hdist : (networkDigraph kind α D).dist v z ≤ D := by
    rw [← Nat.cast_le (α := ℕ∞), hsc.natCast_dist_eq_edist]
    exact Digraph.edist_le_ediam.trans (ediam_networkDigraph_le kind α D)
  have hsub : Subsingleton
      { r : TauCeti.ArrowWalk (networkDigraph kind α D).AdjHom v z //
        r.length = (networkDigraph kind α D).dist v z } :=
    subsingleton_arrowWalk_of_le hD hdist v z
  refine ⟨p, hp, fun q hq ↦ ?_⟩
  let s₁ : { r : TauCeti.ArrowWalk (networkDigraph kind α D).AdjHom v z //
      r.length = (networkDigraph kind α D).dist v z } := ⟨q, hq⟩
  let s₂ : { r : TauCeti.ArrowWalk (networkDigraph kind α D).AdjHom v z //
      r.length = (networkDigraph kind α D).dist v z } := ⟨p, hp⟩
  exact congrArg Subtype.val (@Subsingleton.elim _ hsub s₁ s₂)

/-- Along any walk `p` of length `k ≤ D` from `v` to `z` (`1 ≤ D`), the `i`-th vertex (`i ≤ k`)
has sequence representation `v_{i+1} ⋯ v_k z_1 ⋯ z_{D - k + i}` (i.e.
`(v.seq.drop i).take (k - i) ++ z.seq.take (D - k + i)`). -/
theorem seq_getElem_arrowWalk_of_le (hD : 1 ≤ D) {k : ℕ} (hk : k ≤ D)
    {v z : NetworkVertex kind α D}
    (p : TauCeti.ArrowWalk (networkDigraph kind α D).AdjHom v z) (hp : p.length = k)
    {i : ℕ} (hi : i ≤ k) :
    (p.vertices[i]'(by
      have hp' : @Quiver.Path.length _ ⟨(networkDigraph kind α D).AdjHom⟩ v z p = k := hp
      rw [@Quiver.Path.vertices_length _ ⟨(networkDigraph kind α D).AdjHom⟩ v z p, hp']
      omega)).seq =
      (v.seq.drop i).take (k - i) ++ z.seq.take (D - k + i) := by
  have hp' : @Quiver.Path.length _ ⟨(networkDigraph kind α D).AdjHom⟩ v z p = k := hp
  have hi_len : i < p.vertices.length := by
    rw [@Quiver.Path.vertices_length _ ⟨(networkDigraph kind α D).AdjHom⟩ v z p, hp']; omega
  have hwi : ∀ (l : List α), l.length = D + k → l.take D = v.seq → l.drop k = z.seq →
      (l.drop i).take D = (v.seq.drop i).take (k - i) ++ z.seq.take (D - k + i) := by
    intro l hl htake hdrop
    have hl_eq : l = v.seq ++ z.seq.drop (D - k) := by
      have hsplit : l = l.take D ++ l.drop D := (List.take_append_drop D l).symm
      rw [htake] at hsplit
      have hdropD : l.drop D = z.seq.drop (D - k) := by
        have hdd : l.drop D = (l.drop k).drop (D - k) := by
          rw [List.drop_drop, Nat.add_comm, Nat.sub_add_cancel hk]
        rw [hdd, hdrop]
      rw [hsplit, hdropD]
    have hsub1 : (l.drop i).take (k - i) = (v.seq.drop i).take (k - i) := by
      have ht : (v.seq.drop i).take (k - i) =
          ((v.seq ++ z.seq.drop (D - k)).drop i).take (k - i) := by
        rw [List.drop_append_of_le_length (by rw [v.length_seq]; omega)]
        rw [List.take_append_of_le_length (by simp [v.length_seq]; omega)]
      rw [hl_eq, ← ht]
    have hsub2 : ((l.drop i).drop (k - i)).take (D - k + i) = z.seq.take (D - k + i) := by
      rw [List.drop_drop, Nat.add_sub_cancel' hi, hdrop]
    have hsplit_dt : (l.drop i).take D =
        ((l.drop i).take (k - i)) ++ (((l.drop i).drop (k - i)).take (D - k + i)) := by
      have hd_eq : D = (k - i) + (D - k + i) := by omega
      conv_lhs => rw [hd_eq, List.take_add]
    rw [hsplit_dt, hsub1, hsub2]
  cases kind with
  | deBruijn =>
    let v' : DeBruijnVertex α D := v
    let z' : DeBruijnVertex α D := z
    let w := arrowWalkLengthDeBruijnEquivWord α hD v' z' ⟨p, hp⟩
    have hpv : (p.vertices[i]'hi_len).seq = (w.1.drop i).take D := by
      let W := (arrowWalkLengthDeBruijnEquiv α v' z' ⟨p, hp⟩).1
      have hdt := List.drop_take_deBruijnVerticesToWord hD W.1 W.2.2 i
        (by rw [W.2.1]; omega)
      have heq1 : w.1 = List.deBruijnVerticesToWord W.1 := rfl
      have heq2 : W.1 = p.vertices := Digraph.arrowWalkEquiv_apply_coe p
      have hiW : i < W.1.length := by rw [heq2]; exact hi_len
      have heq2' : W.1.map DeBruijnVertex.val = p.vertices.map NetworkVertex.seq :=
        congrArg (List.map DeBruijnVertex.val) heq2
      have hget : (W.1[i]'hiW).val = (p.vertices[i]'hi_len).seq := by
        refine Option.some.inj ?_
        have ha : (W.1.map DeBruijnVertex.val)[i]? = some (W.1[i]'hiW).val := by
          simp [List.getElem?_map, List.getElem?_eq_getElem hiW]
        have hb : (p.vertices.map NetworkVertex.seq)[i]? =
            some (p.vertices[i]'hi_len).seq := by
          simp [List.getElem?_map, List.getElem?_eq_getElem hi_len]
        rw [← ha, ← hb, heq2']
      rw [← hget, heq1, hdt]
    exact hpv.trans (hwi w.1 w.2.1 w.2.2.1 w.2.2.2)
  | kautz =>
    let v' : Digraph.KautzVertex α D := v
    let z' : Digraph.KautzVertex α D := z
    let q := Digraph.arrowWalkLengthKautzEquiv α v' z' ⟨p, hp⟩
    let w := (List.kautzWalkEquiv α hD k).symm q.1
    have h0 := List.drop_take_kautzVerticesToWord hD q.1.1 q.1.2.2 0 (by rw [q.1.2.1]; omega)
    have hhead : q.1.1.head? = some v' := q.2.1
    have hlen : q.1.1.length = k + 1 := q.1.2.1
    have hne : q.1.1 ≠ [] := by intro h0'; rw [h0', List.length_nil] at hlen; omega
    have hhead' : q.1.1.head hne = v' := by
      rw [List.head?_eq_some_head hne, Option.some.injEq] at hhead; exact hhead
    have htake' : w.1.take D = v'.val := by
      simpa [w, (List.head_eq_getElem hne).symm.trans hhead'] using h0
    have htake : w.1.take D = v.seq := htake'
    have hm := List.drop_take_kautzVerticesToWord hD q.1.1 q.1.2.2 k (by rw [q.1.2.1]; omega)
    have hlast : q.1.1.getLast? = some z' := q.2.2
    have hlast' : q.1.1.getLast hne = z' := by
      rw [List.getLast?_eq_some_getLast hne, Option.some.injEq] at hlast; exact hlast
    have hidx : q.1.1.length - 1 = k := by rw [hlen]; omega
    have hqk : q.1.1[k]'(by omega) = z' := by
      calc q.1.1[k]'(by omega) = q.1.1[q.1.1.length - 1]'(by omega) := by
            congr 1; exact hidx.symm
        _ = z' := (List.getLast_eq_getElem hne).symm.trans hlast'
    have hdrop' : w.1.drop k = z'.val := by
      have ht : (w.1.drop k).take D = w.1.drop k :=
        List.take_of_length_le (by simp [w.2.1])
      rw [← ht]; simpa [w, hqk] using hm
    have hdrop : w.1.drop k = z.seq := hdrop'
    have hpv : (p.vertices[i]'hi_len).seq = (w.1.drop i).take D := by
      have hdt := List.drop_take_kautzVerticesToWord hD q.1.1 q.1.2.2 i
        (by rw [q.1.2.1]; omega)
      have heq1 : w.1 = List.kautzVerticesToWord q.1.1 := rfl
      have heq2 : q.1.1 = p.vertices := Digraph.arrowWalkEquiv_apply_coe p
      have hiq : i < q.1.1.length := by rw [heq2]; exact hi_len
      have heq2' : q.1.1.map Digraph.KautzVertex.val = p.vertices.map NetworkVertex.seq :=
        congrArg (List.map Digraph.KautzVertex.val) heq2
      have hget : (q.1.1[i]'hiq).val = (p.vertices[i]'hi_len).seq := by
        refine Option.some.inj ?_
        have ha : (q.1.1.map Digraph.KautzVertex.val)[i]? =
            some (q.1.1[i]'hiq).val := by
          simp [List.getElem?_map, List.getElem?_eq_getElem hiq]
        have hb : (p.vertices.map NetworkVertex.seq)[i]? =
            some (p.vertices[i]'hi_len).seq := by
          simp [List.getElem?_map, List.getElem?_eq_getElem hi_len]
        rw [← ha, ← hb, heq2']
      rw [← hget, heq1, hdt]
    exact hpv.trans (hwi w.1 w.2.1 htake hdrop)

end WalkLayersAndShortestPaths

end Papers.arxiv_2203_09918
