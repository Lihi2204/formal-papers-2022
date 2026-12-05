module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raphael Steiner, "Subdivisions with
   congruence constraints in digraphs of large chromatic number", arXiv:2208.06358,
   https://arxiv.org/abs/2208.06358, DOI: https://doi.org/10.1002/jgt.23020. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.DichromaticExt

/-!
# Section 2 Layering, Connectivity, and Out-Parity Lemmas (`arXiv:2208.06358`)

Formalizes the structural lemmas of Section 2 of Raphael Steiner,
*"Subdivisions with congruence constraints in digraphs of large chromatic number"*
(`arXiv:2208.06358`, `main.tex`, lines 127–165):

- `lemma_strong`: dichromatic number equals the maximum over SCCs.
- `lemma_half_out`, `lemma_half_in`: out- and in-distance layer halving.
- `cor_connect`: extracting a strongly connected `X` with
  `D.chromaticNumber ≤ 2 * (D.induce X).chromaticNumber` and internally `X`-avoiding paths to
  `x₀ ∈ X`.
- `lemma_cyclelength`: long directed cycles of length `≥ k`.
- `lemma_outparity`: extracting `Y ⊆ V` with
  `(D.chromaticNumber : ℝ) / 4 - (q - 1) / 2 ≤ (D.induce Y).chromaticNumber` and a `q`-element
  interval `Set.Icc a (a + (q - 1))` of lengths of internally `Y`-avoiding paths from `x₀` to
  every `y ∈ Y`.
-/

public section

namespace Papers.arxiv_2208_06358

open Function Relation

section Helpers
variable {V W : Type*}

private def induceUnivIso (D : Digraph V) : (D.induce Set.univ).Iso D where
  toFun x := x.1
  invFun v := ⟨v, Set.mem_univ v⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Digraph.induce_adj.symm

private def induceInduceIso (D : Digraph V) (S : Set V) (T : Set S) :
    ((D.induce S).induce T).Iso (D.induce (Subtype.val '' T)) where
  toFun x := ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
  invFun y := ⟨⟨y.1, y.2.choose_spec.2 ▸ y.2.choose.2⟩,
    (Subtype.ext y.2.choose_spec.2 :
      y.2.choose = ⟨y.1, y.2.choose_spec.2 ▸ y.2.choose.2⟩) ▸ y.2.choose_spec.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Digraph.induce_adj.trans (Digraph.induce_adj.trans Digraph.induce_adj).symm

private lemma isStronglyConnected_of_iso {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) (h : D.IsStronglyConnected) : E.IsStronglyConnected := by
  have hstep : ∀ {a b : V}, ReflTransGen D.Adj a b → ReflTransGen E.Adj (φ a) (φ b) := by
    intro a b hab; induction hab with
    | refl => exact .refl | tail _ hxy ih => exact ih.tail (φ.map_rel_iff.mpr hxy)
  intro u v; simpa using hstep (h (φ.symm u) (φ.symm v))

private lemma eq_end_of_mem_shortest_arrowWalk {D : Digraph V} {u v w : V}
    {p : TauCeti.ArrowWalk D.AdjHom u v} {n : ℕ} (hlen : p.length = n) (hw : w ∈ p.vertices)
    (hed : D.edist u w = n) : w = v := by
  obtain ⟨(p₁ : TauCeti.ArrowWalk D.AdjHom u w), (p₂ : TauCeti.ArrowWalk D.AdjHom w v), hp_eq⟩ :=
    @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨D.AdjHom⟩ u v p w hw
  have hcomp : p₁.length + p₂.length = n := by
    have hc : p.length = p₁.length + p₂.length := by
      rw [hp_eq]
      exact @Quiver.Path.length_comp V ⟨D.AdjHom⟩ _ _ p₁ _ p₂
    omega
  have hed' : (n : ℕ∞) ≤ p₁.length := hed ▸ D.edist_le_length p₁
  have hp₁ : n ≤ p₁.length := Nat.cast_le.mp hed'
  have hp₂ : p₂.length = 0 := by omega
  exact @Quiver.Path.eq_of_length_zero V ⟨D.AdjHom⟩ w v p₂ hp₂

private lemma eq_start_of_mem_shortest_arrowWalk {D : Digraph V} {u v w : V}
    {p : TauCeti.ArrowWalk D.AdjHom u v} {n : ℕ} (hlen : p.length = n) (hw : w ∈ p.vertices)
    (hed : D.edist w v = n) : w = u := by
  obtain ⟨(p₁ : TauCeti.ArrowWalk D.AdjHom u w), (p₂ : TauCeti.ArrowWalk D.AdjHom w v), hp_eq⟩ :=
    @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨D.AdjHom⟩ u v p w hw
  have hcomp : p₁.length + p₂.length = n := by
    have hc : p.length = p₁.length + p₂.length := by
      rw [hp_eq]
      exact @Quiver.Path.length_comp V ⟨D.AdjHom⟩ _ _ p₁ _ p₂
    omega
  have hed' : (n : ℕ∞) ≤ p₂.length := hed ▸ D.edist_le_length p₂
  have hp₂ : n ≤ p₂.length := Nat.cast_le.mp hed'
  have hp₁ : p₁.length = 0 := by omega
  exact (@Quiver.Path.eq_of_length_zero V ⟨D.AdjHom⟩ u w p₁ hp₁).symm

private lemma mem_and_ne_end_of_mem_dropLast {D : Digraph V} {u v w : V}
    {p : TauCeti.ArrowWalk D.AdjHom u v} (hp : p.IsPath) (hw : w ∈ p.vertices.dropLast) :
    w ∈ p.vertices ∧ w ≠ v := by
  have hc : p.vertices.dropLast ++ [v] = p.vertices :=
    @Quiver.Path.dropLast_append_end_eq V ⟨D.AdjHom⟩ _ _ p
  have hnd : (p.vertices.dropLast ++ [v]).Nodup := by
    rw [hc]; exact (TauCeti.ArrowWalk.isPath_def _).mp hp
  exact ⟨by rw [← hc]; exact List.mem_append_left _ hw, fun hwv ↦
    (List.nodup_append.mp hnd).2.2 w hw v (List.mem_singleton_self v) hwv⟩

private lemma isPath_comp_of_disjoint {D : Digraph V} {s t u : V}
    {p : TauCeti.ArrowWalk D.AdjHom s t} {q : TauCeti.ArrowWalk D.AdjHom t u} (hp : p.IsPath)
    (hq : q.IsPath) (hdisj : List.Disjoint p.vertices.dropLast q.vertices) :
    (p.comp q).IsPath := by
  rw [TauCeti.ArrowWalk.isPath_def, TauCeti.ArrowWalk.vertices_comp, List.nodup_append]
  exact ⟨((TauCeti.ArrowWalk.isPath_def _).mp hp).sublist (List.dropLast_sublist _),
    (TauCeti.ArrowWalk.isPath_def _).mp hq, List.disjoint_iff_ne.mp hdisj⟩

private lemma exists_suffix_arrowWalk {D : Digraph V} {s t : V}
    (p : TauCeti.ArrowWalk D.AdjHom s t) (hp : p.IsPath) {k : ℕ} (hk : k ≤ p.length) :
    ∃ (u : V) (q : TauCeti.ArrowWalk D.AdjHom u t),
      q.IsPath ∧ q.length = k ∧ q.vertices ⊆ p.vertices := by
  let L := p.vertices
  let m := p.length - k
  have hLlen : L.length = p.length + 1 := by
    dsimp [L]
    rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows, List.length_cons, List.length_map,
      TauCeti.ArrowWalk.length_arrows]
  let L' := L.drop m
  have hL'_ne : L' ≠ [] := by
    intro hnil
    have h0 : L'.length = 0 := by simp [hnil]
    rw [List.length_drop] at h0; omega
  have hL'_len : L'.length = k + 1 := by simp only [L', List.length_drop, hLlen, m]; omega
  have hL'_last : L'.getLast? = some t := by
    rw [List.getLast?_eq_some_getLast hL'_ne]
    congr 1
    have hL_ne : L ≠ [] := @Quiver.Path.vertices_ne_nil V ⟨D.AdjHom⟩ s t p
    have hlastL : L.getLast hL_ne = t :=
      Option.some.inj ((List.getLast?_eq_some_getLast hL_ne).symm.trans p.vertices_getLast?)
    rw [List.getLast_eq_getElem, ← hlastL, List.getLast_eq_getElem]
    simp only [L', List.length_drop, List.getElem_drop]
    congr 1; omega
  obtain ⟨q, hq_vert⟩ := TauCeti.ArrowWalk.exists_vertices_eq_of_isChain
    (p.isChain_vertices.drop m) (List.head?_eq_some_head hL'_ne) hL'_last
  have hq_path : q.IsPath := (TauCeti.ArrowWalk.isPath_def q).mpr
    (hq_vert ▸ ((TauCeti.ArrowWalk.isPath_def _).mp hp).sublist (List.drop_sublist m L))
  have hq_len : q.length = k := by
    have hql : q.vertices.length = q.length + 1 := by
      rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows, List.length_cons, List.length_map,
        TauCeti.ArrowWalk.length_arrows]
    rw [hq_vert, hL'_len] at hql; omega
  exact ⟨L'.head hL'_ne, q, hq_path, hq_len, hq_vert ▸ List.drop_subset m L⟩

private lemma exists_arc_across_of_isStronglyConnected {D : Digraph V}
    (hDsc : D.IsStronglyConnected) {Z : Set V} {u z : V} (hu : u ∉ Z) (hz : z ∈ Z) :
    ∃ a b : V, a ∉ Z ∧ b ∈ Z ∧ D.Adj a b := by
  obtain ⟨w⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr (hDsc u z)
  obtain ⟨a, b, e, _, ha, hb⟩ :=
    TauCeti.ArrowWalk.exists_mem_arrows_source_mem_target_notMem (C := Zᶜ) w hu (not_not.mpr hz)
  exact ⟨a, b, ha, not_not.mp hb, e.down⟩

private lemma isDirectedCycle_drop_last_walk {D : Digraph V} {C : List V} (hC : D.IsDirectedCycle C)
    {r₁ : V} (hr₁ : r₁ ∈ C) {m : ℕ} (hm1 : 1 ≤ m) (hmC : m ≤ C.length) :
    ∃ (u : V) (p : TauCeti.ArrowWalk D.AdjHom u r₁),
      p.IsPath ∧ p.length = m - 1 ∧ p.vertices ⊆ C := by
  classical
  let idx := C.idxOf r₁
  have hidx : idx < C.length := List.idxOf_lt_length_of_mem hr₁
  let C' := C.rotate (idx + 1)
  have hC' : D.IsDirectedCycle C' := hC.rotate (idx + 1)
  have hC'_len : C'.length = C.length := List.length_rotate C (idx + 1)
  have hC'_last : C'.getLast hC'.ne_nil = r₁ := by
    rw [List.getLast_eq_getElem]
    simp only [C', List.getElem_rotate, List.length_rotate]
    have hmod : (C.length - 1 + (idx + 1)) % C.length = idx := by
      rw [show C.length - 1 + (idx + 1) = C.length + idx by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt hidx]
    simp only [hmod]
    exact List.getElem_idxOf hidx
  let k := C'.length - m
  have hk : k < C'.length := by omega
  let P := C'.drop k
  have hP_path : D.IsDirectedPath P := hC'.isDirectedPath.drop hk
  have hP_last : P.getLast? = some r₁ := by
    rw [List.getLast?_eq_some_getLast hP_path.ne_nil]
    congr 1
    rw [List.getLast_eq_getElem, ← hC'_last, List.getLast_eq_getElem]
    simp only [P, List.length_drop, List.getElem_drop]
    congr 1; omega
  have hchain : P.IsChain fun v w ↦ Nonempty (D.AdjHom v w) := hP_path.isChain.imp fun _ _ h ↦ ⟨⟨h⟩⟩
  obtain ⟨p, hp_vert⟩ := TauCeti.ArrowWalk.exists_vertices_eq_of_isChain
    hchain (List.head?_eq_some_head hP_path.ne_nil) hP_last
  have hp_path : p.IsPath :=
    (TauCeti.ArrowWalk.isPath_def p).mpr (by rw [hp_vert]; exact hP_path.nodup)
  have hp_len : p.length = m - 1 := by
    have hpl : p.vertices.length = p.length + 1 := by
      rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows, List.length_cons, List.length_map,
        TauCeti.ArrowWalk.length_arrows]
    have hPl : P.length = m := by simp only [P, List.length_drop]; omega
    rw [hp_vert, hPl] at hpl; omega
  refine ⟨P.head hP_path.ne_nil, p, hp_path, hp_len, fun w hw ↦ ?_⟩
  rw [hp_vert] at hw
  exact List.mem_rotate.mp (List.mem_of_mem_drop hw)

end Helpers

section SectionTwoLemmas
variable {V : Type*}

/-- The extended dichromatic number of `D` equals the supremum of extended dichromatic numbers
over its strongly connected components. -/
theorem lemma_strong_echromaticNumber (D : Digraph V) :
    D.echromaticNumber = ⨆ C : D.SCC, (D.induce C.carrier).echromaticNumber :=
  D.echromaticNumber_eq_iSup_scc_induce

/-- For a finite nonempty loopless digraph `D`, `D.chromaticNumber` equals the maximum over its
strongly connected components and is attained by some strongly connected component `C : D.SCC`. -/
theorem lemma_strong [Finite V] [Nonempty V] {D : Digraph V} (hD : D.IsLoopless) :
    D.chromaticNumber = (⨆ C : D.SCC, (D.induce C.carrier).chromaticNumber) ∧
      ∃ C : D.SCC, (D.induce C.carrier).chromaticNumber = D.chromaticNumber :=
  ⟨Digraph.chromaticNumber_eq_iSup_scc_induce hD, Digraph.exists_scc_induce_chromaticNumber_eq hD⟩

/-- In a strongly connected finite loopless digraph `D`, some out-distance layer from `v` satisfies
`D.chromaticNumber ≤ 2 * (D.induce (D.distLayer v i)).chromaticNumber`. -/
theorem lemma_half_out [Finite V] {D : Digraph V} (hDsc : D.IsStronglyConnected)
    (hD : D.IsLoopless) (v : V) :
    ∃ i : ℕ, D.chromaticNumber ≤ 2 * (D.induce (D.distLayer v i)).chromaticNumber :=
  hDsc.exists_distLayer_two_mul_chromaticNumber_ge hD v

/-- In a strongly connected finite loopless digraph `D`, some in-distance layer from `v` satisfies
`D.chromaticNumber ≤ 2 * (D.induce (D.reverse.distLayer v i)).chromaticNumber`. -/
theorem lemma_half_in [Finite V] {D : Digraph V} (hDsc : D.IsStronglyConnected)
    (hD : D.IsLoopless) (v : V) :
    ∃ i : ℕ, D.chromaticNumber ≤ 2 * (D.induce (D.reverse.distLayer v i)).chromaticNumber :=
  hDsc.exists_inDistLayer_two_mul_chromaticNumber_ge hD v

/-- Extended dichromatic number out- and in-distance-layer halving bounds for strongly connected
digraphs on arbitrary vertex types. -/
theorem lemma_half_echromaticNumber {D : Digraph V} (hDsc : D.IsStronglyConnected) (v : V) :
    D.echromaticNumber ≤ 2 * ⨆ i : ℕ, (D.induce (D.distLayer v i)).echromaticNumber ∧
      D.echromaticNumber ≤
        2 * ⨆ i : ℕ, (D.induce (D.reverse.distLayer v i)).echromaticNumber :=
  ⟨hDsc.echromaticNumber_le_two_mul_iSup_distLayer v,
    hDsc.echromaticNumber_le_two_mul_iSup_inDistLayer v⟩

/-- Every finite nonempty loopless digraph `D` contains a subset `X ⊆ V` and a vertex `x₀ ∈ X`
such that `D[X]` is strongly connected, `D.chromaticNumber ≤ 2 * (D.induce X).chromaticNumber`,
and every `x ∈ X` has a simple directed path `P` in `D` from `x` to `x₀` intersecting `X` only at
`{x, x₀}`. -/
theorem cor_connect [Finite V] [Nonempty V] {D : Digraph V} (hD : D.IsLoopless) :
    ∃ (X : Set V) (x₀ : V),
      x₀ ∈ X ∧
      (D.induce X).IsStronglyConnected ∧
      D.chromaticNumber ≤ 2 * (D.induce X).chromaticNumber ∧
      ∀ x ∈ X, ∃ P : TauCeti.ArrowWalk D.AdjHom x x₀,
        P.IsPath ∧ ∀ z ∈ P.vertices, z ∈ X → z = x ∨ z = x₀ := by
  obtain ⟨C₀, hC₀_eq⟩ := Digraph.exists_scc_induce_chromaticNumber_eq hD
  have hC₀_sc : (D.induce C₀.carrier).IsStronglyConnected :=
    Digraph.isStronglyConnected_induce_scc C₀
  let D₀ := D.induce C₀.carrier
  have hD₀_loop : D₀.IsLoopless := hD.induce C₀.carrier
  obtain ⟨v₀_val, hv₀_mem⟩ := C₀.carrier_nonempty
  let v₀ : C₀.carrier := ⟨v₀_val, hv₀_mem⟩
  obtain ⟨i, hi⟩ := hC₀_sc.exists_inDistLayer_two_mul_chromaticNumber_ge hD₀_loop v₀
  let L : Set C₀.carrier := D₀.reverse.distLayer v₀ i
  have hD₀_pos : 1 ≤ D₀.chromaticNumber := by
    by_contra hlt; push Not at hlt
    have h0 : D₀.chromaticNumber = 0 := by omega
    have hac : D₀.AcyclicColorable 0 :=
      (Digraph.chromaticNumber_le_iff_acyclicColorable hD₀_loop).mp h0.le
    exact (Digraph.acyclicColorable_zero_iff.mp hac).false v₀
  have hL_pos : 1 ≤ (D₀.induce L).chromaticNumber := by
    have hi' : D₀.chromaticNumber ≤ 2 * (D₀.induce L).chromaticNumber := hi
    omega
  have hL_ne : L.Nonempty := by
    by_contra hemp
    have : IsEmpty L := Set.isEmpty_coe_sort.mpr (Set.not_nonempty_iff_eq_empty.mp hemp)
    have h0 := Digraph.chromaticNumber_of_isEmpty (D₀.induce L); omega
  have : Nonempty L := hL_ne.to_subtype
  obtain ⟨C₁, hC₁_eq⟩ := Digraph.exists_scc_induce_chromaticNumber_eq (hD₀_loop.induce L)
  let X' : Set C₀.carrier := Subtype.val '' C₁.carrier
  let X : Set V := Subtype.val '' X'
  let φ₁ : ((D₀.induce L).induce C₁.carrier).Iso (D₀.induce X') :=
    induceInduceIso D₀ L C₁.carrier
  let φ₂ : (D₀.induce X').Iso (D.induce X) := induceInduceIso D C₀.carrier X'
  have hX'_sc : (D₀.induce X').IsStronglyConnected :=
    isStronglyConnected_of_iso φ₁ (Digraph.isStronglyConnected_induce_scc C₁)
  have hX_sc : (D.induce X).IsStronglyConnected := isStronglyConnected_of_iso φ₂ hX'_sc
  have hX_chi : D.chromaticNumber ≤ 2 * (D.induce X).chromaticNumber := by
    rw [← φ₂.chromaticNumber_eq, ← φ₁.chromaticNumber_eq, hC₁_eq, ← hC₀_eq]
    exact hi
  obtain ⟨x₁_L, hx₁_C₁⟩ := C₁.carrier_nonempty
  let x₁ : C₀.carrier := x₁_L.1
  have hx₁_X' : x₁ ∈ X' := ⟨x₁_L, hx₁_C₁, rfl⟩
  obtain ⟨w_vX⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr (hC₀_sc v₀ x₁)
  obtain ⟨a, ha, x₀', hx₀'_X', P_vX, _, _, _, hP_vX_int⟩ :=
    w_vX.exists_isPath_interior_notMem (Set.mem_singleton v₀) hx₁_X'
  have hav₀ : a = v₀ := Set.mem_singleton_iff.mp ha
  subst hav₀
  have hP_vX_avoid : ∀ w ∈ P_vX.vertices, w ∈ X' → w = x₀' := fun w hw hx' ↦ by
    by_cases hwx : w = x₀'; · exact hwx
    by_cases hwv : w = v₀
    · subst hwv
      obtain ⟨v₀_L, _, hvv₀⟩ := hx'
      have hv₀_L : v₀ ∈ L := hvv₀ ▸ v₀_L.2
      have hv₀_dist : D₀.reverse.dist v₀ v₀ = i :=
        (Digraph.isStronglyConnected_reverse_iff.mpr hC₀_sc).mem_distLayer_iff_dist.mp hv₀_L
      rw [Digraph.dist_self] at hv₀_dist
      obtain ⟨x₀_L, _, hxx₀⟩ := hx₀'_X'
      have hx₀_L : x₀' ∈ L := hxx₀ ▸ x₀_L.2
      have hx₀_dist : D₀.reverse.dist v₀ x₀' = i :=
        (Digraph.isStronglyConnected_reverse_iff.mpr hC₀_sc).mem_distLayer_iff_dist.mp hx₀_L
      rw [← hv₀_dist,
        (Digraph.isStronglyConnected_reverse_iff.mpr hC₀_sc).dist_eq_zero_iff] at hx₀_dist
      exact hx₀_dist
    · exact ((hP_vX_int w hw hwv hwx).2 hx').elim
  let ι : D₀.Hom D := ⟨Subtype.val, fun h ↦ Digraph.induce_adj.mp h⟩
  refine ⟨X, x₀'.1, ⟨x₀', hx₀'_X', rfl⟩, hX_sc, hX_chi, fun x hx ↦ ?_⟩
  obtain ⟨x', hx'_X', rfl⟩ := hx
  obtain ⟨x'_L, _, hx'_eq⟩ := hx'_X'
  have hx'_L : x' ∈ L := hx'_eq ▸ x'_L.2
  have hed : D₀.edist x' v₀ = i := by
    rw [← D₀.edist_reverse]
    exact hx'_L
  obtain ⟨P_xv, hP_xv_path, hP_xv_len⟩ := Digraph.exists_isPath_length_eq_of_edist_eq_coe hed
  have hP_xv_avoid : ∀ w ∈ P_xv.vertices, w ∈ X' → w = x' := fun w hw hwX' ↦ by
    obtain ⟨w_L, _, hww⟩ := hwX'
    have hw_L : w ∈ L := hww ▸ w_L.2
    have hwed : D₀.edist w v₀ = i := by rw [← D₀.edist_reverse]; exact hw_L
    exact eq_start_of_mem_shortest_arrowWalk hP_xv_len hw hwed
  let W : TauCeti.ArrowWalk D₀.AdjHom x' x₀' := P_xv.comp P_vX
  obtain ⟨P', hP'_path, hP'_sub⟩ := W.exists_isPath_vertices_subset
  refine ⟨ι.mapArrowWalk P', (TauCeti.ArrowWalk.isPath_def _).mpr ?_, fun z hz hzX ↦ ?_⟩
  · rw [Digraph.Hom.vertices_mapArrowWalk]
    exact ((TauCeti.ArrowWalk.isPath_def _).mp hP'_path).map Subtype.val_injective
  · rw [Digraph.Hom.vertices_mapArrowWalk, List.mem_map] at hz
    obtain ⟨w, hwP', rfl⟩ := hz
    obtain ⟨w', hw'_X', hww'⟩ := hzX
    have hw_X' : w ∈ X' := (Subtype.ext hww') ▸ hw'_X'
    have hwW := hP'_sub hwP'
    dsimp [W] at hwW
    rw [TauCeti.ArrowWalk.vertices_comp, List.mem_append] at hwW
    rcases hwW with hw1 | hw2
    · exact .inl (congrArg Subtype.val (hP_xv_avoid w (List.mem_of_mem_dropLast hw1) hw_X'))
    · exact .inr (congrArg Subtype.val (hP_vX_avoid w hw2 hw_X'))

/-- If `2 ≤ k ≤ D.chromaticNumber` in a finite loopless digraph `D`, then `D` contains a directed
cycle of length at least `k`. -/
theorem lemma_cyclelength [Finite V] {D : Digraph V} (hD : D.IsLoopless) {k : ℕ}
    (hk : 2 ≤ k) (hchi : k ≤ D.chromaticNumber) :
    ∃ C : List V, D.IsDirectedCycle C ∧ k ≤ C.length :=
  hD.exists_isDirectedCycle_length_ge_of_le_chromaticNumber hk hchi

/-- If `2 ≤ k` and `(k : ℕ∞) ≤ D.echromaticNumber` in a loopless digraph `D` on an arbitrary
vertex type, then `D` contains a directed cycle of length at least `k`. -/
theorem lemma_cyclelength_echromaticNumber {D : Digraph V} (hD : D.IsLoopless) {k : ℕ}
    (hk : 2 ≤ k) (hchi : (k : ℕ∞) ≤ D.echromaticNumber) :
    ∃ C : List V, D.IsDirectedCycle C ∧ k ≤ C.length :=
  hD.exists_isDirectedCycle_length_ge_of_le_echromaticNumber hk hchi

/-- In a strongly connected finite loopless digraph `D` with `x₀ : V`, `q ≥ 2`, and
`D.chromaticNumber ≥ 2 * (q - 1)`, there exist `Y ⊆ V` with
`(D.chromaticNumber : ℝ) / 4 - ((q - 1 : ℕ) : ℝ) / 2 ≤ (D.induce Y).chromaticNumber` and a
`q`-element interval `Set.Icc a (a + (q - 1))` of lengths of simple directed paths from `x₀` to
every `y ∈ Y` intersecting `Y` only at `y`. -/
theorem lemma_outparity [Finite V] {D : Digraph V} (hD : D.IsLoopless)
    (hDsc : D.IsStronglyConnected) (x₀ : V) {q : ℕ} (hq : 2 ≤ q)
    (hchi : 2 * (q - 1) ≤ D.chromaticNumber) :
    ∃ (Y : Set V) (a : ℕ),
      ((D.chromaticNumber : ℝ) / 4 - ((q - 1 : ℕ) : ℝ) / 2 ≤
        ((D.induce Y).chromaticNumber : ℝ)) ∧
      ∀ y ∈ Y, ∀ ℓ ∈ Set.Icc a (a + (q - 1)),
        ∃ Q : TauCeti.ArrowWalk D.AdjHom x₀ y,
          Q.IsPath ∧ Q.length = ℓ ∧ ∀ z ∈ Q.vertices, z ∈ Y → z = y := by
  classical
  rcases eq_or_lt_of_le hchi with hchi_eq | hchi_gt
  · refine ⟨∅, 0, ?_, fun _ hy ↦ hy.elim⟩
    have h0 : (D.induce (∅ : Set V)).chromaticNumber = 0 := by
      have : IsEmpty (∅ : Set V) := Set.isEmpty_coe_sort.mpr rfl
      exact Digraph.chromaticNumber_of_isEmpty _
    rw [h0, ← hchi_eq]; push_cast; linarith
  · obtain ⟨i, hi⟩ := hDsc.exists_distLayer_two_mul_chromaticNumber_ge hD x₀
    let L : Set V := D.distLayer x₀ i
    have hhalf_le : (D.chromaticNumber + 1) / 2 ≤ (D.induce L).chromaticNumber := by
      have hi' : D.chromaticNumber ≤ 2 * (D.induce L).chromaticNumber := hi
      omega
    have hL_pos : 1 ≤ (D.induce L).chromaticNumber := by omega
    have hL_ne : L.Nonempty := by
      by_contra hemp
      have : IsEmpty L := Set.isEmpty_coe_sort.mpr (Set.not_nonempty_iff_eq_empty.mp hemp)
      have h0 := Digraph.chromaticNumber_of_isEmpty (D.induce L); omega
    have : Nonempty L := hL_ne.to_subtype
    obtain ⟨C_S, hC_S_eq⟩ := Digraph.exists_scc_induce_chromaticNumber_eq (hD.induce L)
    let S : Set V := Subtype.val '' C_S.carrier
    let φS : ((D.induce L).induce C_S.carrier).Iso (D.induce S) :=
      induceInduceIso D L C_S.carrier
    have hS_sc : (D.induce S).IsStronglyConnected :=
      isStronglyConnected_of_iso φS (Digraph.isStronglyConnected_induce_scc C_S)
    have hS_chi : (D.chromaticNumber + 1) / 2 ≤ (D.induce S).chromaticNumber := by
      rw [← φS.chromaticNumber_eq, hC_S_eq]; exact hhalf_le
    have hSL : S ⊆ L := fun _ ⟨x, _, hx⟩ ↦ hx ▸ x.2
    let m : ℕ := (D.chromaticNumber + 1) / 2 - (q - 1)
    have hm_pos : 1 ≤ m := by dsimp [m]; omega
    have hm_le : m ≤ (D.induce S).chromaticNumber := by omega
    obtain ⟨Z, hZS, hZ_ne, hZ_eq, hZ_sc, -⟩ :=
      Digraph.exists_minimal_set_chromaticNumber_ge hD hm_pos hm_le
    have hSZ_chi : q - 1 ≤ (D.induce (S \ Z)).chromaticNumber := by
      have hadd := Digraph.chromaticNumber_induce_le_add_sdiff hD hZS
      omega
    obtain ⟨z₀, hz₀Z⟩ := hZ_ne
    have hex_P : ∃ (p₀ r₂ : S) (P : TauCeti.ArrowWalk (D.induce S).AdjHom p₀ r₂),
        r₂.1 ∈ Z ∧ P.IsPath ∧ P.length = q - 1 ∧ ∀ w ∈ P.vertices, w.1 ∈ Z → w = r₂ := by
      rcases eq_or_lt_of_le hq with rfl | hq3
      · have hSZ_ne : (S \ Z).Nonempty := by
          by_contra hemp
          have : IsEmpty ↥(S \ Z) :=
            Set.isEmpty_coe_sort.mpr (Set.not_nonempty_iff_eq_empty.mp hemp)
          have h0 := Digraph.chromaticNumber_of_isEmpty (D.induce (S \ Z)); omega
        obtain ⟨u₀, hu₀S, hu₀nZ⟩ := hSZ_ne
        let uS : S := ⟨u₀, hu₀S⟩
        let zS : S := ⟨z₀, hZS hz₀Z⟩
        obtain ⟨a, b, haZ, hbZ, hab⟩ := exists_arc_across_of_isStronglyConnected hS_sc
          (Z := {x : S | x.1 ∈ Z}) (u := uS) (z := zS) hu₀nZ hz₀Z
        have hne : a ≠ b := fun h ↦ haZ (h ▸ hbZ)
        let P : TauCeti.ArrowWalk (D.induce S).AdjHom a b := (TauCeti.ArrowWalk.nil a).cons ⟨hab⟩
        have hP_vert : P.vertices = [a, b] := by
          simp [P, List.concat_eq_append]
        have hP_path : P.IsPath := (TauCeti.ArrowWalk.isPath_def _).mpr <| by
          rw [hP_vert, List.nodup_cons]; exact ⟨fun h ↦ hne (List.mem_singleton.mp h), by simp⟩
        refine ⟨a, b, P, hbZ, hP_path, rfl, fun w hw hwZ ↦ ?_⟩
        rw [hP_vert, List.mem_cons, List.mem_singleton] at hw
        exact hw.resolve_left fun h ↦ haZ (h ▸ hwZ)
      · obtain ⟨C_sz, hC_sz, hC_len⟩ :=
          (hD.induce (S \ Z)).exists_isDirectedCycle_length_ge_of_le_chromaticNumber
            (by omega : 2 ≤ q - 1) hSZ_chi
        let f : ↥(S \ Z) → S := fun x ↦ ⟨x.1, x.2.1⟩
        let C_S : List S := C_sz.map f
        have hC_ne : C_S ≠ [] := mt List.map_eq_nil_iff.mp hC_sz.ne_nil
        have hC_nd : C_S.Nodup :=
          hC_sz.nodup.map fun a b h ↦ Subtype.ext (congrArg (Subtype.val : S → V) h)
        have hC_chain : C_S.IsChain (D.induce S).Adj := (List.isChain_map f).mpr
          (hC_sz.isChain.imp fun _ _ h ↦
            Digraph.induce_adj.mpr ((Digraph.induce_adj (S := S \ Z)).mp h))
        have hC_close : (D.induce S).Adj (C_S.getLast hC_ne) (C_S.head hC_ne) := by
          rw [List.getLast_map, List.head_map, Digraph.induce_adj]
          dsimp [f]; exact Digraph.induce_adj.mp hC_sz.adj_getLast_head
        have hC_S : (D.induce S).IsDirectedCycle C_S := ⟨hC_ne, hC_nd, hC_chain, hC_close⟩
        have hC_S_nZ : ∀ x ∈ C_S, x.1 ∉ Z := fun x hx ↦ by
          obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; exact y.2.2
        let A : Set S := {x : S | x ∈ C_S}
        let B : Set S := {x : S | x.1 ∈ Z}
        let c₀ : S := C_S.head hC_ne
        let zS : S := ⟨z₀, hZS hz₀Z⟩
        obtain ⟨w_cz⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr (hS_sc c₀ zS)
        obtain ⟨r₁, hr₁A, r₂, hr₂B, R, hR_path, _, _, hR_int⟩ :=
          w_cz.exists_isPath_interior_notMem (A := A) (B := B) (List.head_mem hC_ne) hz₀Z
        have hr₁_ne_r₂ : r₁ ≠ r₂ := fun h ↦ hC_S_nZ r₁ hr₁A (h ▸ hr₂B)
        have hR_len : 1 ≤ R.length := by
          by_contra hlt; push Not at hlt
          have h0 : R.length = 0 := by omega
          exact hr₁_ne_r₂ (@Quiver.Path.eq_of_length_zero S ⟨(D.induce S).AdjHom⟩ r₁ r₂ R h0)
        obtain ⟨p_start, P_seg, hP_seg_path, hP_seg_len, hP_seg_sub⟩ :=
          isDirectedCycle_drop_last_walk hC_S hr₁A (by omega : 1 ≤ q - 1)
            (by simpa [C_S] using hC_len)
        let W : TauCeti.ArrowWalk (D.induce S).AdjHom p_start r₂ := P_seg.comp R
        have hW_disj : List.Disjoint P_seg.vertices.dropLast R.vertices := by
          intro w hw1 hw2
          obtain ⟨hwP, hwr₁⟩ := mem_and_ne_end_of_mem_dropLast hP_seg_path hw1
          have hwA : w ∈ A := hP_seg_sub hwP
          have hwr₂ : w ≠ r₂ := fun h ↦ hC_S_nZ w hwA (h ▸ hr₂B)
          exact (hR_int w hw2 hwr₁ hwr₂).1 hwA
        have hW_path : W.IsPath := isPath_comp_of_disjoint hP_seg_path hR_path hW_disj
        have hW_len : q - 1 ≤ W.length := by
          have hcomp : W.length = P_seg.length + R.length :=
            @Quiver.Path.length_comp S ⟨(D.induce S).AdjHom⟩ _ _ P_seg _ R
          omega
        obtain ⟨p₀, P, hP_path, hP_len, hP_sub⟩ := exists_suffix_arrowWalk W hW_path hW_len
        refine ⟨p₀, r₂, P, hr₂B, hP_path, hP_len, fun w hwP hwZ ↦ ?_⟩
        have hwW := hP_sub hwP
        dsimp [W] at hwW
        rw [TauCeti.ArrowWalk.vertices_comp, List.mem_append] at hwW
        rcases hwW with hw1 | hw2
        · obtain ⟨hwP_seg, _⟩ := mem_and_ne_end_of_mem_dropLast hP_seg_path hw1
          exact (hC_S_nZ w (hP_seg_sub hwP_seg) hwZ).elim
        · by_cases hwr₂ : w = r₂; · exact hwr₂
          by_cases hwr₁ : w = r₁
          · exact (hC_S_nZ r₁ hr₁A (hwr₁ ▸ hwZ)).elim
          · exact ((hR_int w hw2 hwr₁ hwr₂).2 hwZ).elim
    obtain ⟨p₀, r₂, P, hr₂Z, hP_path, hP_len, hP_avoid⟩ := hex_P
    let r₂_Z : Z := ⟨r₂.1, hr₂Z⟩
    obtain ⟨j, hj⟩ := hZ_sc.exists_distLayer_two_mul_chromaticNumber_ge (hD.induce Z) r₂_Z
    let Y' : Set Z := (D.induce Z).distLayer r₂_Z j
    let Y : Set V := Subtype.val '' Y'
    let φY : ((D.induce Z).induce Y').Iso (D.induce Y) := induceInduceIso D Z Y'
    have hY_nat : D.chromaticNumber ≤ 4 * (D.induce Y).chromaticNumber + 2 * (q - 1) := by
      have hY_eq : ((D.induce Z).induce Y').chromaticNumber = (D.induce Y).chromaticNumber :=
        φY.chromaticNumber_eq
      rw [hY_eq, hZ_eq] at hj
      have hm_nat : D.chromaticNumber ≤ 2 * m + 2 * (q - 1) := by dsimp [m]; omega
      omega
    refine ⟨Y, i + j, ?_, fun y hy ℓ hℓ ↦ ?_⟩
    · have hreal : (D.chromaticNumber : ℝ) ≤
          4 * ((D.induce Y).chromaticNumber : ℝ) + 2 * ((q - 1 : ℕ) : ℝ) := by
        exact_mod_cast hY_nat
      linarith
    · let α : ℕ := ℓ - (i + j)
      have hℓ1 : i + j ≤ ℓ := hℓ.1
      have hℓ2 : ℓ ≤ i + j + (q - 1) := hℓ.2
      have hα_le : α ≤ P.length := by rw [hP_len]; omega
      obtain ⟨u, P_α, hP_α_path, hP_α_len, hP_α_sub⟩ := exists_suffix_arrowWalk P hP_path hα_le
      let ιS : (D.induce S).Hom D := ⟨Subtype.val, fun h ↦ Digraph.induce_adj.mp h⟩
      let P_α_D : TauCeti.ArrowWalk D.AdjHom u.1 r₂.1 := ιS.mapArrowWalk P_α
      have hP_α_D_path : P_α_D.IsPath := by
        rw [TauCeti.ArrowWalk.isPath_def, Digraph.Hom.vertices_mapArrowWalk]
        exact ((TauCeti.ArrowWalk.isPath_def _).mp hP_α_path).map Subtype.val_injective
      have hP_α_D_len : P_α_D.length = α := by
        rw [Digraph.Hom.length_mapArrowWalk, hP_α_len]
      have hP_α_D_avoid_Z : ∀ w ∈ P_α_D.vertices, w ∈ Z → w = r₂.1 := fun w hw hwZ ↦ by
        rw [Digraph.Hom.vertices_mapArrowWalk, List.mem_map] at hw
        obtain ⟨z, hz, rfl⟩ := hw
        exact congrArg Subtype.val (hP_avoid z (hP_α_sub hz) hwZ)
      have hed₁ : D.edist x₀ u.1 = i := hSL u.2
      obtain ⟨P₁, hP₁_path, hP₁_len⟩ := Digraph.exists_isPath_length_eq_of_edist_eq_coe hed₁
      have hP₁_avoid_S : ∀ w ∈ P₁.vertices, w ∈ S → w = u.1 := fun w hw hwS ↦
        eq_end_of_mem_shortest_arrowWalk hP₁_len hw (hSL hwS)
      obtain ⟨y_Z, hy_Z, hy_eq⟩ := hy
      subst hy_eq
      have hed₂ : (D.induce Z).edist r₂_Z y_Z = j := hy_Z
      obtain ⟨P₂', hP₂'_path, hP₂'_len⟩ := Digraph.exists_isPath_length_eq_of_edist_eq_coe hed₂
      let ιZ : (D.induce Z).Hom D := ⟨Subtype.val, fun h ↦ Digraph.induce_adj.mp h⟩
      let P₂ : TauCeti.ArrowWalk D.AdjHom r₂.1 y_Z.1 := ιZ.mapArrowWalk P₂'
      have hP₂_path : P₂.IsPath := by
        rw [TauCeti.ArrowWalk.isPath_def, Digraph.Hom.vertices_mapArrowWalk]
        exact ((TauCeti.ArrowWalk.isPath_def _).mp hP₂'_path).map Subtype.val_injective
      have hP₂_len : P₂.length = j := by
        rw [Digraph.Hom.length_mapArrowWalk, hP₂'_len]
      have hP₂_in_Z : ∀ w ∈ P₂.vertices, w ∈ Z := fun w hw ↦ by
        rw [Digraph.Hom.vertices_mapArrowWalk, List.mem_map] at hw
        obtain ⟨z, _, rfl⟩ := hw
        exact z.2
      have hP₂_avoid_Y : ∀ w ∈ P₂.vertices, w ∈ Y → w = y_Z.1 := fun w hw hwY ↦ by
        rw [Digraph.Hom.vertices_mapArrowWalk, List.mem_map] at hw
        obtain ⟨z, hz, rfl⟩ := hw
        obtain ⟨z', hz', hzz'⟩ := hwY
        have hzY' : z ∈ Y' := (Subtype.ext hzz') ▸ hz'
        exact congrArg Subtype.val (eq_end_of_mem_shortest_arrowWalk hP₂'_len hz hzY')
      let W₁ : TauCeti.ArrowWalk D.AdjHom x₀ r₂.1 := P₁.comp P_α_D
      have hW₁_disj : List.Disjoint P₁.vertices.dropLast P_α_D.vertices := fun w hw1 hw2 ↦ by
        obtain ⟨hwP₁, hwu⟩ := mem_and_ne_end_of_mem_dropLast hP₁_path hw1
        rw [Digraph.Hom.vertices_mapArrowWalk, List.mem_map] at hw2
        obtain ⟨z, _, rfl⟩ := hw2
        exact hwu (hP₁_avoid_S z.1 hwP₁ z.2)
      have hW₁_path : W₁.IsPath := isPath_comp_of_disjoint hP₁_path hP_α_D_path hW₁_disj
      have hP_α_D_ne : P_α_D.vertices ≠ [] := @Quiver.Path.vertices_ne_nil V ⟨D.AdjHom⟩ _ _ P_α_D
      have hW₁_dropLast :
          W₁.vertices.dropLast = P₁.vertices.dropLast ++ P_α_D.vertices.dropLast := by
        dsimp [W₁]
        rw [TauCeti.ArrowWalk.vertices_comp, List.dropLast_append_of_ne_nil hP_α_D_ne]
      have hQ_disj : List.Disjoint W₁.vertices.dropLast P₂.vertices := fun w hw1 hw2 ↦ by
        rw [hW₁_dropLast, List.mem_append] at hw1
        have hwZ : w ∈ Z := hP₂_in_Z w hw2
        rcases hw1 with hwP₁d | hwPαd
        · obtain ⟨hwP₁, hwu⟩ := mem_and_ne_end_of_mem_dropLast hP₁_path hwP₁d
          exact hwu (hP₁_avoid_S w hwP₁ (hZS hwZ))
        · obtain ⟨hwPα, hwr₂⟩ := mem_and_ne_end_of_mem_dropLast hP_α_D_path hwPαd
          exact hwr₂ (hP_α_D_avoid_Z w hwPα hwZ)
      let Q : TauCeti.ArrowWalk D.AdjHom x₀ y_Z.1 := W₁.comp P₂
      have hQ_path : Q.IsPath := isPath_comp_of_disjoint hW₁_path hP₂_path hQ_disj
      have hQ_len : Q.length = ℓ := by
        have hlenQ : Q.length = W₁.length + P₂.length :=
          @Quiver.Path.length_comp V ⟨D.AdjHom⟩ _ _ W₁ _ P₂
        have hlenW₁ : W₁.length = P₁.length + P_α_D.length :=
          @Quiver.Path.length_comp V ⟨D.AdjHom⟩ _ _ P₁ _ P_α_D
        omega
      refine ⟨Q, hQ_path, hQ_len, fun w hw hwY ↦ ?_⟩
      dsimp [Q] at hw
      rw [TauCeti.ArrowWalk.vertices_comp, hW₁_dropLast, List.mem_append, List.mem_append] at hw
      rcases hw with (hwP₁d | hwPαd) | hwP₂
      · obtain ⟨hwP₁, hwu⟩ := mem_and_ne_end_of_mem_dropLast hP₁_path hwP₁d
        obtain ⟨z, _, rfl⟩ := hwY
        exact (hwu (hP₁_avoid_S z.1 hwP₁ (hZS z.2))).elim
      · obtain ⟨hwPα, hwr₂⟩ := mem_and_ne_end_of_mem_dropLast hP_α_D_path hwPαd
        obtain ⟨z, _, rfl⟩ := hwY
        exact (hwr₂ (hP_α_D_avoid_Z z.1 hwPα z.2)).elim
      · exact hP₂_avoid_Y w hwP₂ hwY

end SectionTwoLemmas

end Papers.arxiv_2208_06358
