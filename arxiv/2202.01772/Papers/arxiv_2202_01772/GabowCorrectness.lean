module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Collin, "How to find all connections
   in the Pantelides algorithm for delay differential-algebraic equations", arXiv:2202.01772,
   https://arxiv.org/abs/2202.01772. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_01772.GabowEnumeration

/-!
# Correctness and Duplicate-Freeness of Gabow–Myers Enumeration

Proves soundness, completeness, and duplicate-freeness (`List.Nodup`) for the Gabow–Myers
spanning-arborescence enumeration algorithms `growAux` and
`enumSpanningTreesOfList` / `enumSpanningTrees` from Section 4 of Daniel
Collin, *How to find all connections in the Pantelides algorithm for delay differential-algebraic
equations* (`arXiv:2202.01772`; cf. `\cite[Theorem 1, Lemma 2]{gabow78}`).

## Main declarations

- `GrowInvariant`: Inductive state invariant maintaining that `(VT, ET)` is a directed tree rooted
  at `r`, `F` is a duplicate-free list of all frontier arcs from `VT` to `V \ VT` in `E`, and `F`
  respects depth-first subtree contiguity (`F_dfs`).
- `growAux_spec`: Full correctness theorem for `growAux`, establishing
  soundness, completeness, duplicate-freeness (`S.Nodup`), and descendant-closedness of the last
  computed arborescence `L` (`\cite[Lemma 2]{gabow78}`).
- `enumSpanningTreesOfList_spec`, `enumSpanningTreesOfList_nodup`, `enumSpanningTrees_spec`,
  `enumSpanningTrees_nodup`: Exactness and duplicate-freeness of Algorithm 2.

## Source correspondence

Compiled source `Paper_Daniel_Collin.tex` (`arXiv:2202.01772`):
- , `\cite[Theorem 1, Lemma 2]{gabow78}`: `GrowInvariant`, `growAux_spec`.
- : `enumSpanningTreesOfList_spec`, `enumSpanningTreesOfList_nodup`,
  `enumSpanningTrees_spec`, `enumSpanningTrees_nodup`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_01772

section GabowCorrectness

variable {V : Type*} [DecidableEq V]

/-- Inductive invariant for `growAux edgeList E VT ET F`:
1. `edgeList` is duplicate-free and contains `E`, and every arc of `E` belongs to `D`.
2. `(VT, ET)` is a directed tree rooted at `r` with `ET ⊆ E`.
3. `F` is duplicate-free and consists precisely of the frontier arcs
   `{a ∈ E | a.1 ∈ VT ∧ a.2 ∉ VT}`.
4. `F` satisfies depth-first subtree contiguity (`F_dfs`): for every `z ∈ VT`, all frontier arcs
   in `F` originating in `Desc_{ET}(z)` precede all frontier arcs in `F` originating outside
   `Desc_{ET}(z)`. -/
structure GrowInvariant (D : Digraph V) (r : V) (edgeList : List (V × V))
    (E : Finset (V × V)) (VT : Finset V) (ET : Finset (V × V)) (F : List (V × V)) : Prop where
  edgeList_nodup : edgeList.Nodup
  E_sub_D : ∀ e ∈ E, D.Adj e.1 e.2
  E_sub_edgeList : ∀ e ∈ E, e ∈ edgeList
  r_mem_VT : r ∈ VT
  ET_sub_E : ET ⊆ E
  ET_verts : ∀ e ∈ ET, e.1 ∈ VT ∧ e.2 ∈ VT
  ET_inDegree_r : (ET.filter fun e ↦ e.2 = r).card = 0
  ET_inDegree_ne : ∀ v ∈ VT, v ≠ r → (ET.filter fun e ↦ e.2 = v).card = 1
  ET_reachable : ∀ v ∈ VT, Relation.ReflTransGen (fun a b ↦ (a, b) ∈ ET) r v
  F_nodup : F.Nodup
  F_mem : ∀ a : V × V, a ∈ F ↔ a ∈ E ∧ a.1 ∈ VT ∧ a.2 ∉ VT
  F_dfs : ∀ ⦃z : V⦄, z ∈ VT → ∀ ⦃a b : V × V⦄, a ∈ F → b ∈ F →
    isDescendant ET z a.1 → ¬ isDescendant ET z b.1 → F.idxOf a < F.idxOf b

/-- Digraph induced by a finite arc set `E : Finset (V × V)`. -/
@[nolint defsWithUnderscore]
def digraphOfEdgeSet (E : Finset (V × V)) : Digraph V where
  Adj a b := (a, b) ∈ E

omit [DecidableEq V] in
private theorem isDescendant_mono {L₁ L₂ : Finset (V × V)} (h : L₁ ⊆ L₂) {x y : V}
    (hd : isDescendant L₁ x y) : isDescendant L₂ x y := by
  rw [isDescendant_iff] at hd ⊢
  induction hd with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih => exact ih.tail (h hab)

private theorem isSpanningArborescence_digraphOfEdgeSet_iff {D : Digraph V}
    {E : Finset (V × V)} (hED : ∀ e ∈ E, D.Adj e.1 e.2) (r : V) (B : Finset (V × V)) :
    IsSpanningArborescence (digraphOfEdgeSet E) r B ↔
      B ⊆ E ∧ IsSpanningArborescence D r B := by
  simp only [isSpanningArborescence_def, digraphOfEdgeSet]
  exact ⟨fun ⟨hBE, hB⟩ ↦ ⟨fun e he ↦ hBE e he, fun e he ↦ hED e (hBE e he), hB⟩,
    fun ⟨hBE, _, hB⟩ ↦ ⟨fun e he ↦ hBE he, hB⟩⟩

private theorem deleteArc_digraphOfEdgeSet (E : Finset (V × V)) (e : V × V) :
    deleteArc (digraphOfEdgeSet E) e.1 e.2 = digraphOfEdgeSet (E.erase e) := by
  ext a b
  rcases e with ⟨e1, e2⟩
  simp only [deleteArc_adj, digraphOfEdgeSet, Finset.mem_erase, ne_eq, Prod.mk.injEq]
  tauto

private theorem idxOf_lt_of_sublist {α : Type*} [DecidableEq α] :
    ∀ {l₁ l₂ : List α}, l₁.Sublist l₂ → l₂.Nodup → ∀ {a b : α},
      a ∈ l₁ → b ∈ l₁ → l₂.idxOf a < l₂.idxOf b → l₁.idxOf a < l₁.idxOf b
  | _, _, .slnil, _, _, _, ha, _, _ => by simp at ha
  | l₁, x :: l₂', .cons _ hsub, hnodup, a, b, ha, hb, hlt => by
    rw [List.nodup_cons] at hnodup
    have ha2 : a ∈ l₂' := hsub.mem ha
    have hb2 : b ∈ l₂' := hsub.mem hb
    have hxa : x ≠ a := fun h ↦ hnodup.1 (h ▸ ha2)
    have hxb : x ≠ b := fun h ↦ hnodup.1 (h ▸ hb2)
    rw [List.idxOf_cons_ne _ hxa, List.idxOf_cons_ne _ hxb] at hlt
    exact idxOf_lt_of_sublist hsub hnodup.2 ha hb (Nat.lt_of_succ_lt_succ hlt)
  | x :: l₁', _ :: l₂', .cons_cons _ hsub, hnodup, a, b, ha, hb, hlt => by
    rw [List.nodup_cons] at hnodup
    by_cases hxa : x = a
    · subst hxa
      have hxb : x ≠ b := by
        intro hxb; subst hxb
        exact Nat.lt_irrefl _ hlt
      rw [List.idxOf_cons_self, List.idxOf_cons_ne _ hxb]
      exact Nat.zero_lt_succ _
    · have hxb : x ≠ b := by
        intro hxb; subst hxb
        rw [List.idxOf_cons_self, List.idxOf_cons_ne _ hxa] at hlt
        exact Nat.not_lt_zero _ hlt
      rw [List.idxOf_cons_ne _ hxa, List.idxOf_cons_ne _ hxb] at hlt ⊢
      exact Nat.succ_lt_succ (idxOf_lt_of_sublist hsub hnodup.2
        ((List.mem_cons.mp ha).resolve_left (Ne.symm hxa))
        ((List.mem_cons.mp hb).resolve_left (Ne.symm hxb)) (Nat.lt_of_succ_lt_succ hlt))

private theorem isDescendant_insert_of_new_leaf {VT : Finset V} {ET : Finset (V × V)}
    {e : V × V} (he1 : e.1 ∈ VT) (he2 : e.2 ∉ VT)
    (hET_verts : ∀ a ∈ ET, a.1 ∈ VT ∧ a.2 ∈ VT) :
    (∀ x : V, ¬ isDescendant (insert e ET) e.2 x ∨ x = e.2) ∧
    (∀ z ∈ VT, ∀ x ∈ VT, isDescendant (insert e ET) z x ↔ isDescendant ET z x) := by
  refine ⟨fun x ↦ ?_, fun z _ x hx ↦ ?_⟩
  · by_cases hxe : x = e.2
    · exact Or.inr hxe
    · refine Or.inl fun hdesc ↦ hxe ?_
      rw [isDescendant_iff] at hdesc
      rcases Relation.reflTransGen_iff_eq_or_transGen.mp hdesc with rfl | htr
      · rfl
      · exfalso
        have h_start : ∃ y, (e.2, y) ∈ insert e ET := by
          clear hxe hdesc
          induction htr with
          | single hy => exact ⟨_, hy⟩
          | tail _ _ ih => exact ih
        rcases h_start with ⟨y, hy⟩
        rcases Finset.mem_insert.mp hy with hy_eq | hy_ET
        · have heq : e.2 = e.1 := congrArg Prod.fst hy_eq
          exact he2 (heq ▸ he1)
        · exact he2 (hET_verts (e.2, y) hy_ET).1
  · constructor
    · intro hdesc
      have haux : ∀ w : V, isDescendant (insert e ET) z w → w ∈ VT → isDescendant ET z w := by
        intro w hrt
        rw [isDescendant_iff] at hrt ⊢
        induction hrt with
        | refl => intro _; exact Relation.ReflTransGen.refl
        | @tail a b _ hab ih =>
          intro hbVT
          rcases Finset.mem_insert.mp hab with hab_eq | hab_ET
          · exact (he2 ((congrArg Prod.snd hab_eq).symm ▸ hbVT)).elim
          · exact (ih (hET_verts (a, b) hab_ET).1).tail hab_ET
      exact haux x hdesc hx
    · intro hdesc
      exact isDescendant_mono (Finset.subset_insert e ET) hdesc

private theorem isDescendant_insert_eq_v_imp {VT : Finset V} {ET : Finset (V × V)}
    {e : V × V} (he1 : e.1 ∈ VT) (he2 : e.2 ∉ VT)
    (hET_verts : ∀ a ∈ ET, a.1 ∈ VT ∧ a.2 ∈ VT)
    {z : V} (hzVT : z ∈ VT) (hdesc : isDescendant (insert e ET) z e.2) :
    isDescendant ET z e.1 := by
  have haux : ∀ w : V, isDescendant (insert e ET) z w → w = e.2 → isDescendant ET z e.1 := by
    intro w hrt
    rw [isDescendant_iff] at hrt
    induction hrt with
    | refl => intro hzv; exact (he2 (hzv ▸ hzVT)).elim
    | @tail a b hza hab _ =>
      intro hbv
      rcases Finset.mem_insert.mp hab with hab_eq | hab_ET
      · have ha_eq : a = e.1 := congrArg Prod.fst hab_eq
        subst ha_eq
        exact ((isDescendant_insert_of_new_leaf he1 he2 hET_verts).2 z hzVT e.1 he1).mp
          ((isDescendant_iff _ z e.1).mpr hza)
      · exact (he2 (hbv ▸ (hET_verts (a, b) hab_ET).2)).elim
  exact haux e.2 hdesc rfl

private theorem growInvariant_step {D : Digraph V} {r : V} {edgeList : List (V × V)}
    {E : Finset (V × V)} {VT : Finset V} {ET : Finset (V × V)} {e : V × V} {F_rest : List (V × V)}
    (inv : GrowInvariant D r edgeList E VT ET (e :: F_rest)) :
    GrowInvariant D r edgeList E (insert e.2 VT) (insert e ET)
      ((edgeList.filter fun a ↦ a ∈ E ∧ a.1 = e.2 ∧ a.2 ∉ insert e.2 VT) ++
        (F_rest.filter fun a ↦ a.2 ≠ e.2)) := by
  have heF : e ∈ e :: F_rest := List.mem_cons_self
  obtain ⟨heE, he1, he2⟩ := (inv.F_mem e).mp heF
  set v := e.2
  set VT' := insert v VT
  set ET' := insert e ET
  set F_filtered := F_rest.filter fun a ↦ a.2 ≠ v
  set F_new := edgeList.filter fun a ↦ a ∈ E ∧ a.1 = v ∧ a.2 ∉ VT'
  have hF_rest_nodup : F_rest.Nodup := (List.nodup_cons.mp inv.F_nodup).2
  have he_not_F_rest : e ∉ F_rest := (List.nodup_cons.mp inv.F_nodup).1
  refine
    { edgeList_nodup := inv.edgeList_nodup
      E_sub_D := inv.E_sub_D
      E_sub_edgeList := inv.E_sub_edgeList
      r_mem_VT := Finset.mem_insert_of_mem inv.r_mem_VT
      ET_sub_E := Finset.insert_subset heE inv.ET_sub_E
      ET_verts := ?_
      ET_inDegree_r := ?_
      ET_inDegree_ne := ?_
      ET_reachable := ?_
      F_nodup := ?_
      F_mem := ?_
      F_dfs := ?_ }
  · intro a ha
    rcases Finset.mem_insert.mp ha with rfl | haET
    · exact ⟨Finset.mem_insert_of_mem he1, Finset.mem_insert_self _ _⟩
    · obtain ⟨ha1, ha2⟩ := inv.ET_verts a haET
      exact ⟨Finset.mem_insert_of_mem ha1, Finset.mem_insert_of_mem ha2⟩
  · have hvr : v ≠ r := fun hvr ↦ he2 (hvr ▸ inv.r_mem_VT)
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro a ha har
    rcases Finset.mem_insert.mp ha with rfl | haET
    · exact hvr har
    · have hpos : 0 < (ET.filter fun x ↦ x.2 = r).card :=
        Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨haET, har⟩⟩
      have := inv.ET_inDegree_r
      omega
  · intro w hwVT' hwr
    rcases Finset.mem_insert.mp hwVT' with rfl | hwVT
    · rw [Finset.card_eq_one]
      refine ⟨e, ?_⟩
      ext a
      simp only [ET', Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨?_, fun ha ↦ by subst ha; exact ⟨Or.inl rfl, rfl⟩⟩
      rintro ⟨rfl | haET, haw⟩
      · rfl
      · exact (he2 (haw ▸ (inv.ET_verts a haET).2)).elim
    · have hfilt : (ET'.filter fun a ↦ a.2 = w) = ET.filter fun a ↦ a.2 = w := by
        ext a
        simp only [ET', Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨ha_eq | haET, haw⟩
          · rw [ha_eq] at haw
            change v = w at haw
            exact (he2 (haw ▸ hwVT)).elim
          · exact ⟨haET, haw⟩
        · rintro ⟨haET, haw⟩
          exact ⟨Or.inr haET, haw⟩
      rw [hfilt]
      exact inv.ET_inDegree_ne w hwVT hwr
  · intro w hwVT'
    rcases Finset.mem_insert.mp hwVT' with rfl | hwVT
    · exact ((isDescendant_iff ..).mp (isDescendant_mono (Finset.subset_insert e ET)
        ((isDescendant_iff ..).mpr (inv.ET_reachable e.1 he1)))).tail
          (Finset.mem_insert_self e ET)
    · exact (isDescendant_iff ..).mp (isDescendant_mono (Finset.subset_insert e ET)
        ((isDescendant_iff ..).mpr (inv.ET_reachable w hwVT)))
  · rw [List.nodup_append]
    refine ⟨inv.edgeList_nodup.filter _, hF_rest_nodup.filter _, fun a ha1 b hb2 hab ↦ ?_⟩
    subst hab
    simp only [F_new, F_filtered, List.mem_filter, decide_eq_true_eq] at ha1 hb2
    obtain ⟨_, _, ha1_eq, _⟩ := ha1
    have ha_in_F : a ∈ e :: F_rest := List.mem_cons_of_mem e hb2.1
    obtain ⟨_, ha1_VT, _⟩ := (inv.F_mem a).mp ha_in_F
    exact he2 (ha1_eq ▸ ha1_VT)
  · intro a
    simp only [List.mem_append, F_new, F_filtered, List.mem_filter, decide_eq_true_eq, VT',
      Finset.mem_insert, not_or]
    constructor
    · rintro (⟨_, haE, ha1, ha2v, ha2VT⟩ | ⟨ha_rest, ha2v⟩)
      · exact ⟨haE, Or.inl ha1, ⟨ha2v, ha2VT⟩⟩
      · obtain ⟨haE, ha1VT, ha2VT⟩ := (inv.F_mem a).mp (List.mem_cons_of_mem e ha_rest)
        exact ⟨haE, Or.inr ha1VT, ⟨ha2v, ha2VT⟩⟩
    · rintro ⟨haE, ha1_eq | ha1VT, ⟨ha2v, ha2VT⟩⟩
      · exact Or.inl ⟨inv.E_sub_edgeList a haE, haE, ha1_eq, ha2v, ha2VT⟩
      · refine Or.inr ⟨?_, ha2v⟩
        have haF : a ∈ e :: F_rest := (inv.F_mem a).mpr ⟨haE, ha1VT, ha2VT⟩
        rcases List.mem_cons.mp haF with rfl | ha_rest
        · exact (ha2v rfl).elim
        · exact ha_rest
  · intro z hzVT' a b haF' hbF' hda hnb
    have hdesc_props := isDescendant_insert_of_new_leaf he1 he2 inv.ET_verts
    rcases Finset.mem_insert.mp hzVT' with rfl | hzVT
    · have ha_eq_v : a.1 = v := by
        rcases hdesc_props.1 a.1 with hnot | heq
        · exact (hnot hda).elim
        · exact heq
      have hb_ne_v : b.1 ≠ v := fun hb_eq ↦ hnb (hb_eq ▸ isDescendant_self ET' v)
      have ha_new : a ∈ F_new := by
        rcases List.mem_append.mp haF' with ha1 | ha2
        · exact ha1
        · simp only [F_filtered, List.mem_filter] at ha2
          obtain ⟨_, ha1VT, _⟩ := (inv.F_mem a).mp (List.mem_cons_of_mem e ha2.1)
          exact (he2 (ha_eq_v ▸ ha1VT)).elim
      have hb_filt : b ∈ F_filtered := by
        rcases List.mem_append.mp hbF' with hb1 | hb2
        · simp only [F_new, List.mem_filter, decide_eq_true_eq] at hb1
          exact (hb_ne_v hb1.2.2.1).elim
        · exact hb2
      have hidx_a : (F_new ++ F_filtered).idxOf a < F_new.length := by
        rw [List.idxOf_append_of_mem ha_new]
        exact List.idxOf_lt_length_of_mem ha_new
      have hidx_b : F_new.length ≤ (F_new ++ F_filtered).idxOf b := by
        have hb_not_new : b ∉ F_new := by
          intro hb_new
          simp only [F_new, List.mem_filter, decide_eq_true_eq] at hb_new
          exact hb_ne_v hb_new.2.2.1
        rw [List.idxOf_append_of_notMem hb_not_new]
        exact Nat.le_add_right _ _
      exact Nat.lt_of_lt_of_le hidx_a hidx_b
    · rcases List.mem_append.mp haF' with ha_new | ha_filt
      · simp only [F_new, List.mem_filter, decide_eq_true_eq] at ha_new
        have hze2 : isDescendant (insert e ET) z e.2 := by
          have h1 : isDescendant ET' z v := ha_new.2.2.1 ▸ hda
          exact h1
        have hvu : isDescendant ET z e.1 :=
          isDescendant_insert_eq_v_imp he1 he2 inv.ET_verts hzVT hze2
        have hb_not_new : b ∉ F_new := by
          intro hb_new
          simp only [F_new, List.mem_filter, decide_eq_true_eq] at hb_new
          have hzb : isDescendant ET' z b.1 :=
            hb_new.2.2.1.symm ▸ (isDescendant_iff ET' z v).mpr
              (((isDescendant_iff ET' z e.1).mp
                (isDescendant_mono (Finset.subset_insert e ET) hvu)).tail
                  (Finset.mem_insert_self e ET))
          exact hnb hzb
        have hidx_a : (F_new ++ F_filtered).idxOf a < F_new.length := by
          have ha_mem : a ∈ F_new := by
            simp only [F_new, List.mem_filter, decide_eq_true_eq]
            exact ha_new
          rw [List.idxOf_append_of_mem ha_mem]
          exact List.idxOf_lt_length_of_mem ha_mem
        have hidx_b : F_new.length ≤ (F_new ++ F_filtered).idxOf b := by
          rw [List.idxOf_append_of_notMem hb_not_new]
          exact Nat.le_add_right _ _
        exact Nat.lt_of_lt_of_le hidx_a hidx_b
      · have ha1_not_v : a.1 ≠ v := by
          simp only [F_filtered, List.mem_filter] at ha_filt
          have haF : a ∈ e :: F_rest := List.mem_cons_of_mem e ha_filt.1
          exact fun hav ↦ he2 (hav ▸ (inv.F_mem a).mp haF |>.2.1)
        have ha_not_new : a ∉ F_new := by
          intro ha_new
          simp only [F_new, List.mem_filter, decide_eq_true_eq] at ha_new
          exact ha1_not_v ha_new.2.2.1
        rcases List.mem_append.mp hbF' with hb1 | hb2
        · exfalso
          simp only [F_new, List.mem_filter, decide_eq_true_eq] at hb1
          have ha_rest : a ∈ F_rest := (List.mem_filter.mp ha_filt).1
          have haF : a ∈ e :: F_rest := List.mem_cons_of_mem e ha_rest
          have ha1VT : a.1 ∈ VT := (inv.F_mem a).mp haF |>.2.1
          have hda_ET : isDescendant ET z a.1 := (hdesc_props.2 z hzVT a.1 ha1VT).mp hda
          have hne_ET : ¬ isDescendant ET z e.1 := by
            intro hze1
            have hzb : isDescendant ET' z b.1 :=
              hb1.2.2.1.symm ▸ (isDescendant_iff ET' z v).mpr
                (((isDescendant_iff ET' z e.1).mp
                  (isDescendant_mono (Finset.subset_insert e ET) hze1)).tail
                    (Finset.mem_insert_self e ET))
            exact hnb hzb
          have hlt0 := inv.F_dfs hzVT haF heF hda_ET hne_ET
          rw [List.idxOf_cons_self] at hlt0
          exact Nat.not_lt_zero _ hlt0
        · have hb_not_new : b ∉ F_new := by
            intro hb_new
            simp only [F_new, List.mem_filter, decide_eq_true_eq] at hb_new
            have hb_rest : b ∈ F_rest := (List.mem_filter.mp hb2).1
            have hbF : b ∈ e :: F_rest := List.mem_cons_of_mem e hb_rest
            exact he2 (hb_new.2.2.1 ▸ (inv.F_mem b).mp hbF |>.2.1)
          rw [List.idxOf_append_of_notMem ha_not_new, List.idxOf_append_of_notMem hb_not_new]
          have ha_rest : a ∈ F_rest := (List.mem_filter.mp ha_filt).1
          have hb_rest : b ∈ F_rest := (List.mem_filter.mp hb2).1
          have haF : a ∈ e :: F_rest := List.mem_cons_of_mem e ha_rest
          have hbF : b ∈ e :: F_rest := List.mem_cons_of_mem e hb_rest
          have ha1VT : a.1 ∈ VT := (inv.F_mem a).mp haF |>.2.1
          have hb1VT : b.1 ∈ VT := (inv.F_mem b).mp hbF |>.2.1
          have hda_ET : isDescendant ET z a.1 := (hdesc_props.2 z hzVT a.1 ha1VT).mp hda
          have hnb_ET : ¬ isDescendant ET z b.1 := fun hzb ↦
            hnb ((hdesc_props.2 z hzVT b.1 hb1VT).mpr hzb)
          have hlt_F : (e :: F_rest).idxOf a < (e :: F_rest).idxOf b :=
            inv.F_dfs hzVT haF hbF hda_ET hnb_ET
          have ha_ne_e : e ≠ a := fun h ↦ he_not_F_rest (h ▸ ha_rest)
          have hb_ne_e : e ≠ b := fun h ↦ he_not_F_rest (h ▸ hb_rest)
          rw [List.idxOf_cons_ne _ ha_ne_e, List.idxOf_cons_ne _ hb_ne_e] at hlt_F
          have hlt_sub := idxOf_lt_of_sublist (List.filter_sublist) hF_rest_nodup ha_filt hb2
            (Nat.lt_of_succ_lt_succ hlt_F)
          change F_new.length + (F_rest.filter fun a ↦ a.2 ≠ v).idxOf a <
            F_new.length + (F_rest.filter fun a ↦ a.2 ≠ v).idxOf b
          omega

private theorem growInvariant_erase {D : Digraph V} {r : V} {edgeList : List (V × V)}
    {E : Finset (V × V)} {VT : Finset V} {ET : Finset (V × V)} {e : V × V} {F_rest : List (V × V)}
    (inv : GrowInvariant D r edgeList E VT ET (e :: F_rest)) :
    GrowInvariant D r edgeList (E.erase e) VT ET F_rest := by
  have heF : e ∈ e :: F_rest := List.mem_cons_self
  obtain ⟨_, _, he2⟩ := (inv.F_mem e).mp heF
  have hF_rest_nodup : F_rest.Nodup := (List.nodup_cons.mp inv.F_nodup).2
  have he_not_F_rest : e ∉ F_rest := (List.nodup_cons.mp inv.F_nodup).1
  refine
    { edgeList_nodup := inv.edgeList_nodup
      E_sub_D := fun a ha ↦ inv.E_sub_D a (Finset.mem_of_mem_erase ha)
      E_sub_edgeList := fun a ha ↦ inv.E_sub_edgeList a (Finset.mem_of_mem_erase ha)
      r_mem_VT := inv.r_mem_VT
      ET_sub_E := fun a ha ↦ Finset.mem_erase.mpr
        ⟨fun hae ↦ he2 (hae ▸ (inv.ET_verts a ha).2), inv.ET_sub_E ha⟩
      ET_verts := inv.ET_verts
      ET_inDegree_r := inv.ET_inDegree_r
      ET_inDegree_ne := inv.ET_inDegree_ne
      ET_reachable := inv.ET_reachable
      F_nodup := hF_rest_nodup
      F_mem := ?_
      F_dfs := ?_ }
  · intro a
    simp only [Finset.mem_erase]
    constructor
    · intro ha_rest
      have haF : a ∈ e :: F_rest := List.mem_cons_of_mem e ha_rest
      obtain ⟨haE, ha1, ha2⟩ := (inv.F_mem a).mp haF
      exact ⟨⟨fun hae ↦ he_not_F_rest (hae ▸ ha_rest), haE⟩, ha1, ha2⟩
    · rintro ⟨⟨hane, haE⟩, ha1, ha2⟩
      have haF : a ∈ e :: F_rest := (inv.F_mem a).mpr ⟨haE, ha1, ha2⟩
      rcases List.mem_cons.mp haF with rfl | ha_rest
      · exact (hane rfl).elim
      · exact ha_rest
  · intro z hz a b ha_rest hb_rest hda hnb
    have haF : a ∈ e :: F_rest := List.mem_cons_of_mem e ha_rest
    have hbF : b ∈ e :: F_rest := List.mem_cons_of_mem e hb_rest
    have hlt := inv.F_dfs hz haF hbF hda hnb
    have ha_ne_e : e ≠ a := fun h ↦ he_not_F_rest (h ▸ ha_rest)
    have hb_ne_e : e ≠ b := fun h ↦ he_not_F_rest (h ▸ hb_rest)
    rw [List.idxOf_cons_ne _ ha_ne_e, List.idxOf_cons_ne _ hb_ne_e] at hlt
    exact Nat.lt_of_succ_lt_succ hlt

private theorem notMem_VT_of_descendant_of_notMem [Finite V] {D : Digraph V} {r : V}
    {VT : Finset V} {ET B : Finset (V × V)}
    (hET_B : ET ⊆ B) (hET_verts : ∀ e ∈ ET, e.1 ∈ VT ∧ e.2 ∈ VT)
    (hET_deg : ∀ v ∈ VT, v ≠ r → (ET.filter fun e ↦ e.2 = v).card = 1)
    (hB : IsSpanningArborescence D r B)
    {z y : V} (hz_not : z ∉ VT) (hzy : isDescendant B z y) : y ∉ VT := by
  have hB_props := (isSpanningArborescence_iff_inDegree_and_reachable D r B).mp hB
  rw [isDescendant_iff] at hzy
  induction hzy with
  | refl => exact hz_not
  | @tail a b _ hab ih =>
    intro hbVT
    have hbr : b ≠ r := fun hbr ↦ ih (by
      have hpos : 0 < (B.filter fun e ↦ e.2 = r).card :=
        Finset.card_pos.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨hab, hbr⟩⟩
      omega)
    have h1B := hB_props.2.2.1 b hbr
    have h1ET := hET_deg b hbVT hbr
    have hsub : ET.filter (fun e ↦ e.2 = b) ⊆ B.filter (fun e ↦ e.2 = b) :=
      Finset.filter_subset_filter _ hET_B
    have heq : ET.filter (fun e ↦ e.2 = b) = B.filter (fun e ↦ e.2 = b) :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    have hab_ET : (a, b) ∈ ET := by
      have hmem : (a, b) ∈ B.filter (fun e ↦ e.2 = b) := Finset.mem_filter.mpr ⟨hab, rfl⟩
      rw [← heq] at hmem
      exact (Finset.mem_filter.mp hmem).1
    exact ih (hET_verts (a, b) hab_ET).1

private theorem descendant_from_VT_imp_descendant_u [Finite V] {D : Digraph V} {r : V}
    {edgeList : List (V × V)} {E : Finset (V × V)} {VT : Finset V} {ET : Finset (V × V)}
    {e : V × V} {F_rest : List (V × V)}
    (inv : GrowInvariant D r edgeList E VT ET (e :: F_rest))
    {B : Finset (V × V)} (hET_B : ET ⊆ B) (hBE : B ⊆ E.erase e)
    (hB : IsSpanningArborescence D r B)
    {z : V} (hzVT : z ∈ VT) (hze2 : isDescendant B z e.2) :
    isDescendant B z e.1 := by
  have heF : e ∈ e :: F_rest := List.mem_cons_self
  obtain ⟨_, he1, he2⟩ := (inv.F_mem e).mp heF
  have hB_props := (isSpanningArborescence_iff_inDegree_and_reachable D r B).mp hB
  have hex : ∃ w₁ w₂ : V, (w₁, w₂) ∈ B ∧ isDescendant ET z w₁ ∧ w₁ ∈ VT ∧ w₂ ∉ VT := by
    have haux : ∀ w : V, isDescendant B z w → w ∉ VT →
        ∃ w₁ w₂ : V, (w₁, w₂) ∈ B ∧ isDescendant ET z w₁ ∧ w₁ ∈ VT ∧ w₂ ∉ VT := by
      intro w hrt
      rw [isDescendant_iff] at hrt
      induction hrt with
      | refl => intro hz_not; exact (hz_not hzVT).elim
      | @tail a b hza hab ih =>
        intro hb_not
        by_cases haVT : a ∈ VT
        · have hza_ET : isDescendant ET z a := by
            have haux2 : ∀ u : V, isDescendant B z u → u ∈ VT → isDescendant ET z u := by
              intro u hrt2
              rw [isDescendant_iff] at hrt2 ⊢
              induction hrt2 with
              | refl => intro _; exact Relation.ReflTransGen.refl
              | @tail c d _ hcd ih2 =>
                intro hdVT
                have hdr : d ≠ r := fun hdr ↦ by
                  have hpos : 0 < (B.filter fun x ↦ x.2 = r).card :=
                    Finset.card_pos.mpr ⟨(c, d), Finset.mem_filter.mpr ⟨hcd, hdr⟩⟩
                  omega
                have h1B := hB_props.2.2.1 d hdr
                have h1ET := inv.ET_inDegree_ne d hdVT hdr
                have heq : ET.filter (fun x ↦ x.2 = d) = B.filter (fun x ↦ x.2 = d) :=
                  Finset.eq_of_subset_of_card_le (Finset.filter_subset_filter _ hET_B) (by omega)
                have hcd_ET : (c, d) ∈ ET := by
                  have hmem : (c, d) ∈ B.filter (fun x ↦ x.2 = d) :=
                    Finset.mem_filter.mpr ⟨hcd, rfl⟩
                  rw [← heq] at hmem
                  exact (Finset.mem_filter.mp hmem).1
                exact (ih2 (inv.ET_verts (c, d) hcd_ET).1).tail hcd_ET
            exact haux2 a ((isDescendant_iff B z a).mpr hza) haVT
          exact ⟨a, b, hab, hza_ET, haVT, hb_not⟩
        · exact ih haVT
    exact haux e.2 hze2 he2
  obtain ⟨w₁, w₂, hwB, hzw₁_ET, hw₁VT, hw₂_not⟩ := hex
  have hwE' : (w₁, w₂) ∈ E.erase e := hBE hwB
  obtain ⟨_, hwE⟩ := Finset.mem_erase.mp hwE'
  have hwF : (w₁, w₂) ∈ e :: F_rest := (inv.F_mem (w₁, w₂)).mpr ⟨hwE, hw₁VT, hw₂_not⟩
  have hze1_ET : isDescendant ET z e.1 := by
    by_contra hne1
    have hlt0 := inv.F_dfs hzVT hwF heF hzw₁_ET hne1
    rw [List.idxOf_cons_self] at hlt0
    exact Nat.not_lt_zero _ hlt0
  exact isDescendant_mono hET_B hze1_ET

/-- **Theorem 4.2 (, `\cite[Theorem 1, Lemma 2]{gabow78}`)**: Given any valid
state `GrowInvariant D r edgeList E VT ET F`, `growAux edgeList E VT ET F = (S, L)` satisfies:
1. every `B ∈ S` is a spanning arborescence of `D` rooted at `r` with `ET ⊆ B ⊆ E`,
2. every spanning arborescence `B` of `D` rooted at `r` with `ET ⊆ B ⊆ E` belongs to `S`,
3. `S` has no duplicate spanning arborescences (`S.Nodup`),
4. `L = none ↔ S = []`, and whenever `L = some B_last`, `B_last ∈ S` and for every `z ∈ VT`,
   every arc `(x, y) ∈ E` entering `Desc_{B_last}(z)` from outside `Desc_{B_last}(z)` satisfies
   `y ∈ VT` (`\cite[Lemma 2]{gabow78}`). -/
theorem growAux_spec [Fintype V] {D : Digraph V} {r : V} {edgeList : List (V × V)}
    (E : Finset (V × V)) (VT : Finset V) (ET : Finset (V × V)) (F : List (V × V))
    (inv : GrowInvariant D r edgeList E VT ET F) :
    let res := growAux edgeList E VT ET F
    (∀ B ∈ res.1, ET ⊆ B ∧ B ⊆ E ∧ IsSpanningArborescence D r B) ∧
    (∀ B : Finset (V × V), ET ⊆ B → B ⊆ E → IsSpanningArborescence D r B → B ∈ res.1) ∧
    res.1.Nodup ∧
    (res.2 = none ↔ res.1 = []) ∧
    (∀ B_last : Finset (V × V), res.2 = some B_last →
      B_last ∈ res.1 ∧
      ∀ z ∈ VT, ∀ ⦃x y : V⦄, (x, y) ∈ E →
        isNondescendant B_last z x → isDescendant B_last z y → y ∈ VT) := by
  have hmain : ∀ (m : ℕ × ℕ) (E : Finset (V × V)) (VT : Finset V) (ET : Finset (V × V))
      (F : List (V × V)), (Fintype.card V - VT.card, F.length) = m →
      GrowInvariant D r edgeList E VT ET F →
      let res := growAux edgeList E VT ET F
      (∀ B ∈ res.1, ET ⊆ B ∧ B ⊆ E ∧ IsSpanningArborescence D r B) ∧
      (∀ B : Finset (V × V), ET ⊆ B → B ⊆ E → IsSpanningArborescence D r B → B ∈ res.1) ∧
      res.1.Nodup ∧
      (res.2 = none ↔ res.1 = []) ∧
      (∀ B_last : Finset (V × V), res.2 = some B_last →
        B_last ∈ res.1 ∧
        ∀ z ∈ VT, ∀ ⦃x y : V⦄, (x, y) ∈ E →
          isNondescendant B_last z x → isDescendant B_last z y → y ∈ VT) := by
    intro m
    induction m using
      (WellFounded.prod_lex (wellFounded_lt (α := ℕ)) (wellFounded_lt (α := ℕ))).induction with
    | h m ih =>
      intro E VT ET F hm inv
      subst hm
      rw [growAux_def]
      by_cases hcard : VT.card = Fintype.card V
      · simp only [hcard, ↓reduceIte]
        have hVT_univ : VT = Finset.univ := Finset.eq_univ_of_card VT hcard
        have hET_arb : IsSpanningArborescence D r ET := by
          rw [isSpanningArborescence_iff_inDegree_and_reachable]
          exact ⟨fun a ha ↦ inv.E_sub_D a (inv.ET_sub_E ha), inv.ET_inDegree_r,
            fun v hvr ↦ inv.ET_inDegree_ne v (hVT_univ ▸ Finset.mem_univ v) hvr,
            fun v ↦ inv.ET_reachable v (hVT_univ ▸ Finset.mem_univ v)⟩
        refine ⟨?_, ?_, List.nodup_singleton ET, by simp, ?_⟩
        · intro B hB
          simp only [List.mem_singleton] at hB
          subst hB
          exact ⟨Finset.Subset.refl _, inv.ET_sub_E, hET_arb⟩
        · intro B hET_B _ hB
          simp only [List.mem_singleton]
          have hB_props := (isSpanningArborescence_iff_inDegree_and_reachable D r B).mp hB
          ext a
          refine ⟨fun haB ↦ ?_, fun haET ↦ hET_B haET⟩
          have ha2r : a.2 ≠ r := fun ha2r ↦ by
            have hpos : 0 < (B.filter fun x ↦ x.2 = r).card :=
              Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨haB, ha2r⟩⟩
            omega
          have h1B := hB_props.2.2.1 a.2 ha2r
          have h1ET := inv.ET_inDegree_ne a.2 (hVT_univ ▸ Finset.mem_univ a.2) ha2r
          have heq : ET.filter (fun x ↦ x.2 = a.2) = B.filter (fun x ↦ x.2 = a.2) :=
            Finset.eq_of_subset_of_card_le (Finset.filter_subset_filter _ hET_B) (by omega)
          have hmem : a ∈ B.filter (fun x ↦ x.2 = a.2) := Finset.mem_filter.mpr ⟨haB, rfl⟩
          rw [← heq] at hmem
          exact (Finset.mem_filter.mp hmem).1
        · intro B_last hL
          simp only [Option.some.injEq] at hL
          subst hL
          exact ⟨List.mem_singleton_self ET, fun _ _ _ y _ _ _ ↦ hVT_univ ▸ Finset.mem_univ y⟩
      · simp only [hcard, ↓reduceIte]
        cases F with
        | nil =>
          refine ⟨by simp, ?_, List.nodup_nil, by simp, by simp⟩
          intro B hET_B hBE hB
          exfalso
          have hB_props := (isSpanningArborescence_iff_inDegree_and_reachable D r B).mp hB
          have hex_not : ∃ w : V, w ∉ VT := by
            by_contra hall
            push Not at hall
            have hVT_univ : VT = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
            exact hcard (hVT_univ ▸ Finset.card_univ)
          obtain ⟨w, hw_not⟩ := hex_not
          have hex_cross : ∃ a b : V, (a, b) ∈ B ∧ a ∈ VT ∧ b ∉ VT := by
            have haux : ∀ u : V, Relation.ReflTransGen (fun x y ↦ (x, y) ∈ B) r u → u ∉ VT →
                ∃ a b : V, (a, b) ∈ B ∧ a ∈ VT ∧ b ∉ VT := by
              intro u hrt
              induction hrt with
              | refl => intro hr_not; exact (hr_not inv.r_mem_VT).elim
              | @tail a b _ hab ih =>
                intro hb_not
                by_cases haVT : a ∈ VT
                · exact ⟨a, b, hab, haVT, hb_not⟩
                · exact ih haVT
            exact haux w (hB_props.2.2.2 w) hw_not
          obtain ⟨a, b, habB, haVT, hb_not⟩ := hex_cross
          have habF : (a, b) ∈ ([] : List (V × V)) :=
            (inv.F_mem (a, b)).mpr ⟨hBE habB, haVT, hb_not⟩
          simp at habF
        | cons e F_rest =>
          have heF : e ∈ e :: F_rest := List.mem_cons_self
          obtain ⟨heE, he1, he2⟩ := (inv.F_mem e).mp heF
          dsimp only
          simp only [he2, ↓reduceIte]
          set v := e.2
          set VT' := insert v VT
          set ET' := insert e ET
          set F_filtered := F_rest.filter fun a ↦ a.2 ≠ v
          set F_new := edgeList.filter fun a ↦ a ∈ E ∧ a.1 = v ∧ a.2 ∉ VT'
          have hrel₁ : Prod.Lex (· < ·) (· < ·)
              (Fintype.card V - VT'.card, (F_new ++ F_filtered).length)
              (Fintype.card V - VT.card, (e :: F_rest).length) := by
            apply Prod.Lex.left
            rw [Finset.card_insert_of_notMem he2]
            have hlt : VT.card < Fintype.card V :=
              Nat.lt_of_le_of_ne (Finset.card_le_univ VT) hcard
            omega
          have inv₁ := growInvariant_step inv
          obtain ⟨hsound₁, hcomp₁, hnodup₁, hnone₁, hlast₁⟩ :=
            ih _ hrel₁ E VT' ET' (F_new ++ F_filtered) rfl inv₁
          set res₁ := growAux edgeList E VT' ET' (F_new ++ F_filtered)
          set E' := E.erase e
          have hsound₁' : ∀ B ∈ res₁.1, ET ⊆ B ∧ B ⊆ E ∧ IsSpanningArborescence D r B := by
            intro B hB
            obtain ⟨hET'_B, hBE, hBarb⟩ := hsound₁ B hB
            exact ⟨(Finset.subset_insert e ET).trans hET'_B, hBE, hBarb⟩
          have hdisj_e : ∀ B ∈ res₁.1, e ∈ B := fun B hB ↦
            (hsound₁ B hB).1 (Finset.mem_insert_self e ET)
          have hno_B_in_E' :
              (match res₁.2 with
                | none => false
                | some L => hasNondescendantEdge E' L v) = false →
              ∀ B : Finset (V × V), ET ⊆ B → B ⊆ E' → IsSpanningArborescence D r B → False := by
            intro hcont B hET_B hBE' hB
            cases hres₁2 : res₁.2 with
            | none =>
              have hS₁_nil : res₁.1 = [] := hnone₁.mp hres₁2
              have hB_props := (isSpanningArborescence_iff_inDegree_and_reachable D r B).mp hB
              have hvr : v ≠ r := fun hvr ↦ he2 (hvr ▸ inv.r_mem_VT)
              have hdeg1 := hB_props.2.2.1 v hvr
              rw [Finset.card_eq_one] at hdeg1
              obtain ⟨e₀, he₀⟩ := hdeg1
              have he₀B : e₀ ∈ B := by
                have hmem : e₀ ∈ B.filter (fun a ↦ a.2 = v) := by simp [he₀]
                exact (Finset.mem_filter.mp hmem).1
              have he₀2 : e₀.2 = v := by
                have hmem : e₀ ∈ B.filter (fun a ↦ a.2 = v) := by simp [he₀]
                exact (Finset.mem_filter.mp hmem).2
              have he_ne_e₀ : e ≠ e₀ := fun heq ↦ by
                have heB' : e ∈ E' := hBE' (heq ▸ he₀B)
                exact (Finset.mem_erase.mp heB').1 rfl
              have hnd_e1 : isNondescendant B v e.1 := (isNondescendant_iff B v e.1).mpr fun hdesc ↦
                notMem_VT_of_descendant_of_notMem hET_B inv.ET_verts inv.ET_inDegree_ne
                  hB he2 hdesc he1
              have hB_DE : IsSpanningArborescence (digraphOfEdgeSet E) r B :=
                (isSpanningArborescence_digraphOfEdgeSet_iff inv.E_sub_D r B).mpr
                  ⟨hBE'.trans (Finset.erase_subset e E), hB⟩
              have hB₁_del := isSpanningArborescence_replace_incoming hB_DE he₀B he₀2 heE
                (he_ne_e₀ : (e.1, v) ≠ e₀) hnd_e1
              rw [deleteArc_digraphOfEdgeSet] at hB₁_del
              have hB₁ := (isSpanningArborescence_digraphOfEdgeSet_iff
                (fun a ha ↦ inv.E_sub_D a (Finset.mem_of_mem_erase ha)) r _).mp hB₁_del
              have hET'_B₁ : ET' ⊆ insert e (B.erase e₀) := by
                intro a ha
                rcases Finset.mem_insert.mp ha with ha_eq | haET
                · rw [ha_eq]
                  exact Finset.mem_insert_self e _
                · refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨?_, hET_B haET⟩)
                  intro hae₀
                  exact he2 ((hae₀ ▸ he₀2) ▸ (inv.ET_verts a haET).2)
              have hmem₁ := hcomp₁ (insert e (B.erase e₀)) hET'_B₁
                (hB₁.1.trans (Finset.erase_subset e₀ E)) hB₁.2
              rw [hS₁_nil] at hmem₁
              simp at hmem₁
            | some L₁ =>
              rw [hres₁2] at hcont
              dsimp only at hcont
              obtain ⟨hL₁_mem, hclosed_VT'⟩ := hlast₁ L₁ hres₁2
              obtain ⟨hET'_L₁, hL₁E, hL₁_arb⟩ := hsound₁ L₁ hL₁_mem
              have hL₁_DE : IsSpanningArborescence (digraphOfEdgeSet E) r L₁ :=
                (isSpanningArborescence_digraphOfEdgeSet_iff inv.E_sub_D r L₁).mpr ⟨hL₁E, hL₁_arb⟩
              have hbridge : IsBridgeFor (digraphOfEdgeSet E) r e := by
                refine isBridgeFor_of_descendant_closed hL₁_DE
                  (hET'_L₁ (Finset.mem_insert_self e ET))
                  rfl (fun x y hxyE hnx hdy ↦ ?_) (fun u huvE huv_ne hnd ↦ ?_)
                · have hyVT' : y ∈ VT' :=
                    hclosed_VT' v (Finset.mem_insert_self v VT) hxyE hnx hdy
                  rcases Finset.mem_insert.mp hyVT' with hyv | hyVT
                  · exact hyv
                  · exact (notMem_VT_of_descendant_of_notMem
                      ((Finset.subset_insert e ET).trans hET'_L₁) inv.ET_verts inv.ET_inDegree_ne
                      hL₁_arb he2 hdy hyVT).elim
                · have huvE' : (u, v) ∈ E' := Finset.mem_erase.mpr ⟨huv_ne, huvE⟩
                  have htrue : hasNondescendantEdge E' L₁ v = true :=
                    (hasNondescendantEdge_eq_true_iff E' L₁ v).mpr ⟨u, huvE', hnd⟩
                  rw [hcont] at htrue
                  exact Bool.false_ne_true htrue
              have hB_del :
                  IsSpanningArborescence (deleteArc (digraphOfEdgeSet E) e.1 e.2) r B := by
                rw [deleteArc_digraphOfEdgeSet]
                exact (isSpanningArborescence_digraphOfEdgeSet_iff
                  (fun a ha ↦ inv.E_sub_D a (Finset.mem_of_mem_erase ha)) r B).mpr ⟨hBE', hB⟩
              exact ((isBridgeFor_def (digraphOfEdgeSet E) r e).mp hbridge).2.2
                ((isRootedAt_iff _ r).mpr ⟨B, hB_del⟩)
          split_ifs with hcont
          · have hrel₂ : Prod.Lex (· < ·) (· < ·)
                (Fintype.card V - VT.card, F_rest.length)
                (Fintype.card V - VT.card, (e :: F_rest).length) := by
              apply Prod.Lex.right
              simp
            have inv₂ := growInvariant_erase inv
            obtain ⟨hsound₂, hcomp₂, hnodup₂, hnone₂, hlast₂⟩ :=
              ih _ hrel₂ E' VT ET F_rest rfl inv₂
            set res₂ := growAux edgeList E' VT ET F_rest
            have hsound₂' : ∀ B ∈ res₂.1, ET ⊆ B ∧ B ⊆ E ∧ IsSpanningArborescence D r B := by
              intro B hB
              obtain ⟨hET_B, hBE', hBarb⟩ := hsound₂ B hB
              exact ⟨hET_B, hBE'.trans (Finset.erase_subset e E), hBarb⟩
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · intro B hB
              rcases List.mem_append.mp hB with hB₁ | hB₂
              · exact hsound₁' B hB₁
              · exact hsound₂' B hB₂
            · intro B hET_B hBE hB
              rw [List.mem_append]
              by_cases heB : e ∈ B
              · exact Or.inl (hcomp₁ B (Finset.insert_subset heB hET_B) hBE hB)
              · exact Or.inr (hcomp₂ B hET_B (Finset.subset_erase.mpr ⟨hBE, heB⟩) hB)
            · rw [List.nodup_append]
              refine ⟨hnodup₁, hnodup₂, fun B₁ hB₁ B₂ hB₂ heq ↦ ?_⟩
              subst heq
              have he_in : e ∈ B₁ := hdisj_e B₁ hB₁
              exact (Finset.mem_erase.mp ((hsound₂ B₁ hB₂).2.1 he_in)).1 rfl
            · constructor
              · intro hor
                have h2 : res₂.2 = none := by
                  cases h : res₂.2 with
                  | none => rfl
                  | some _ => rw [h] at hor; simp at hor
                have h1 : res₁.2 = none := by
                  rw [h2] at hor; simpa using hor
                simp [hnone₁.mp h1, hnone₂.mp h2]
              · intro happ
                obtain ⟨h1, h2⟩ := List.append_eq_nil_iff.mp happ
                rw [hnone₁.mpr h1, hnone₂.mpr h2]
                rfl
            · intro B_last hor
              cases hres₂2 : res₂.2 with
              | none =>
                exfalso
                have hS₂_nil : res₂.1 = [] := hnone₂.mp hres₂2
                cases hres₁2 : res₁.2 with
                | none => rw [hres₁2] at hcont; simp at hcont
                | some L₁ =>
                  rw [hres₁2] at hcont
                  obtain ⟨u', hu'vE', hnd⟩ := (hasNondescendantEdge_eq_true_iff E' L₁ v).mp hcont
                  obtain ⟨hu'v_ne, hu'vE⟩ := Finset.mem_erase.mp hu'vE'
                  obtain ⟨hL₁_mem, _⟩ := hlast₁ L₁ hres₁2
                  obtain ⟨hET'_L₁, hL₁E, hL₁_arb⟩ := hsound₁ L₁ hL₁_mem
                  have hL₁_DE : IsSpanningArborescence (digraphOfEdgeSet E) r L₁ :=
                    (isSpanningArborescence_digraphOfEdgeSet_iff inv.E_sub_D r L₁).mpr
                      ⟨hL₁E, hL₁_arb⟩
                  have hB'_del := isSpanningArborescence_replace_incoming hL₁_DE
                    (hET'_L₁ (Finset.mem_insert_self e ET)) rfl hu'vE
                    (hu'v_ne : (u', e.2) ≠ e) hnd
                  rw [deleteArc_digraphOfEdgeSet] at hB'_del
                  have hB' := (isSpanningArborescence_digraphOfEdgeSet_iff
                    (fun a ha ↦ inv.E_sub_D a (Finset.mem_of_mem_erase ha)) r _).mp hB'_del
                  have hET_B' : ET ⊆ insert (u', v) (L₁.erase e) := by
                    intro a ha
                    refine Finset.mem_insert_of_mem
                      (Finset.mem_erase.mpr ⟨?_, hET'_L₁ (Finset.mem_insert_of_mem ha)⟩)
                    intro hae
                    have ha2 : a.2 = v := congrArg Prod.snd hae
                    exact he2 (ha2 ▸ (inv.ET_verts a ha).2)
                  have hB'_E' : insert (u', v) (L₁.erase e) ⊆ E' := by
                    intro a ha
                    rcases Finset.mem_insert.mp ha with rfl | ha'
                    · exact hu'vE'
                    · obtain ⟨hane, haL₁⟩ := Finset.mem_erase.mp ha'
                      exact Finset.mem_erase.mpr ⟨hane, hL₁E haL₁⟩
                  have hmem₂ := hcomp₂ (insert (u', v) (L₁.erase e)) hET_B' hB'_E' hB'.2
                  rw [hS₂_nil] at hmem₂
                  simp at hmem₂
              | some L₂ =>
                rw [hres₂2] at hor
                simp only [Option.some_or, Option.some.injEq] at hor
                subst hor
                obtain ⟨hL₂_mem, hclosed₂_VT⟩ := hlast₂ L₂ hres₂2
                obtain ⟨hET_L₂, hL₂E', hL₂_arb⟩ := hsound₂ L₂ hL₂_mem
                refine ⟨List.mem_append_right _ hL₂_mem, fun z hzVT x y hxyE hnx hzy ↦ ?_⟩
                by_cases hxye : (x, y) = e
                · exfalso
                  have hxy2 : y = e.2 := congrArg Prod.snd hxye
                  have hze1 : isDescendant L₂ z e.1 :=
                    descendant_from_VT_imp_descendant_u inv hET_L₂ hL₂E' hL₂_arb hzVT (hxy2 ▸ hzy)
                  have hxy1 : x = e.1 := congrArg Prod.fst hxye
                  exact ((isNondescendant_iff L₂ z x).mp hnx) (hxy1 ▸ hze1)
                · have hxyE' : (x, y) ∈ E' := Finset.mem_erase.mpr ⟨hxye, hxyE⟩
                  exact hclosed₂_VT z hzVT hxyE' hnx hzy
          · have hcont_false :
                (match res₁.2 with
                  | none => false
                  | some L => hasNondescendantEdge E' L v) = false :=
              Bool.eq_false_iff.mpr hcont
            refine ⟨hsound₁', ?_, hnodup₁, hnone₁, ?_⟩
            · intro B hET_B hBE hB
              by_cases heB : e ∈ B
              · exact hcomp₁ B (Finset.insert_subset heB hET_B) hBE hB
              · exact (hno_B_in_E' hcont_false B hET_B (Finset.subset_erase.mpr ⟨hBE, heB⟩) hB).elim
            · intro B_last hL₁
              rw [hL₁] at hcont_false
              dsimp only at hcont_false
              obtain ⟨hL₁_mem, hclosed_VT'⟩ := hlast₁ B_last hL₁
              obtain ⟨hET'_L₁, _, hL₁_arb⟩ := hsound₁ B_last hL₁_mem
              refine ⟨hL₁_mem, fun z hzVT x y hxyE hnx hzy ↦ ?_⟩
              have hyVT' : y ∈ VT' := hclosed_VT' z (Finset.mem_insert_of_mem hzVT) hxyE hnx hzy
              rcases Finset.mem_insert.mp hyVT' with rfl | hyVT
              · exfalso
                have hze1 : isDescendant B_last z e.1 := by
                  have heL₁ : e ∈ B_last := hET'_L₁ (Finset.mem_insert_self e ET)
                  have hB_props :=
                    (isSpanningArborescence_iff_inDegree_and_reachable D r B_last).mp hL₁_arb
                  have hvr : v ≠ r := fun hvr ↦ he2 (hvr ▸ inv.r_mem_VT)
                  rcases Relation.reflTransGen_iff_eq_or_transGen.mp
                      ((isDescendant_iff B_last z v).mp hzy) with rfl | htr
                  · exact (he2 hzVT).elim
                  · have hex_pred : ∀ w, Relation.TransGen (fun a b ↦ (a, b) ∈ B_last) z w →
                        ∃ a, isDescendant B_last z a ∧ (a, w) ∈ B_last := by
                      intro w htr'
                      induction htr' with
                      | single hav => exact ⟨z, isDescendant_self B_last z, hav⟩
                      | @tail a _ hza hav _ =>
                        exact ⟨a, (isDescendant_iff B_last z a).mpr hza.to_reflTransGen, hav⟩
                    obtain ⟨a, hza, hav⟩ := hex_pred v htr
                    have h1 := hB_props.2.2.1 v hvr
                    rw [Finset.card_eq_one] at h1
                    obtain ⟨e₀, he₀⟩ := h1
                    have h_av : (a, v) = e₀ := Finset.mem_singleton.mp
                      (he₀ ▸ Finset.mem_filter.mpr ⟨hav, rfl⟩)
                    have h_e : e = e₀ := Finset.mem_singleton.mp
                      (he₀ ▸ Finset.mem_filter.mpr ⟨heL₁, rfl⟩)
                    have ha_eq : a = e.1 := congrArg Prod.fst (h_av.trans h_e.symm)
                    exact ha_eq ▸ hza
                have hxe1 : x ≠ e.1 := fun hxe1 ↦
                  ((isNondescendant_iff B_last z x).mp hnx) (hxe1 ▸ hze1)
                have hxv_ne_e : (x, v) ≠ e := fun hae ↦ hxe1 (congrArg Prod.fst hae)
                have hxvE' : (x, v) ∈ E' := Finset.mem_erase.mpr ⟨hxv_ne_e, hxyE⟩
                have hxv_not_desc : isNondescendant B_last v x :=
                  (isNondescendant_iff B_last v x).mpr fun hvx ↦
                    ((isNondescendant_iff B_last z x).mp hnx)
                      ((isDescendant_iff B_last z x).mpr
                        (((isDescendant_iff B_last z v).mp hzy).trans
                          ((isDescendant_iff B_last v x).mp hvx)))
                have htrue : hasNondescendantEdge E' B_last v = true :=
                  (hasNondescendantEdge_eq_true_iff E' B_last v).mpr ⟨x, hxvE', hxv_not_desc⟩
                rw [hcont_false] at htrue
                exact Bool.false_ne_true htrue
              · exact hyVT
  exact hmain _ E VT ET F rfl inv

private theorem growInvariant_init [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    {edgeList : List (V × V)} (hnodup : edgeList.Nodup)
    (hcomplete : ∀ e : V × V, D.Adj e.1 e.2 → e ∈ edgeList) (r : V) :
    let E₀ : Finset (V × V) := Finset.univ.filter fun e ↦ D.Adj e.1 e.2
    let el : List (V × V) := edgeList.filter fun e ↦ e ∈ E₀
    let F₀ : List (V × V) := el.filter fun e ↦ e.1 = r ∧ e.2 ≠ r
    GrowInvariant D r el E₀ {r} ∅ F₀ := by
  intro E₀ el F₀
  refine
    { edgeList_nodup := hnodup.filter _
      E_sub_D := fun e he ↦ (Finset.mem_filter.mp he).2
      E_sub_edgeList := fun e he ↦
        List.mem_filter.mpr ⟨hcomplete e (Finset.mem_filter.mp he).2, decide_eq_true he⟩
      r_mem_VT := Finset.mem_singleton_self r
      ET_sub_E := Finset.empty_subset _
      ET_verts := by simp
      ET_inDegree_r := by simp
      ET_inDegree_ne := by simp
      ET_reachable := fun v hv ↦ by
        simp only [Finset.mem_singleton] at hv
        subst hv
        exact Relation.ReflTransGen.refl
      F_nodup := (hnodup.filter _).filter _
      F_mem := ?_
      F_dfs := ?_ }
  · intro a
    simp only [F₀, el, E₀, List.mem_filter, decide_eq_true_eq, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨_, hadj⟩, ha1, ha2⟩
      exact ⟨hadj, ha1, ha2⟩
    · rintro ⟨hadj, ha1, ha2⟩
      exact ⟨⟨hcomplete a hadj, hadj⟩, ha1, ha2⟩
  · intro z hz a b haF hbF _ hnb
    simp only [Finset.mem_singleton] at hz
    subst hz
    simp only [F₀, List.mem_filter, decide_eq_true_eq] at haF hbF
    exact (hnb (hbF.2.1.symm ▸ haF.2.1.symm ▸ isDescendant_self ∅ z)).elim

/-- **Exactness of Algorithm 2 (, list-parameterized variant)**: For any
duplicate-free list `edgeList` covering all arcs of `D`, `enumSpanningTreesOfList D edgeList r`
contains a finite arc set `B` if and only if `B` is a spanning arborescence of `D` rooted at `r`. -/
theorem enumSpanningTreesOfList_spec [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    {edgeList : List (V × V)} (hnodup : edgeList.Nodup)
    (hcomplete : ∀ e : V × V, D.Adj e.1 e.2 → e ∈ edgeList) (r : V) (B : Finset (V × V)) :
    B ∈ enumSpanningTreesOfList D edgeList r ↔ IsSpanningArborescence D r B := by
  rw [enumSpanningTreesOfList_def]
  have inv := growInvariant_init D hnodup hcomplete r
  obtain ⟨hsound, hcomp, _, _, _⟩ := growAux_spec _ _ _ _ inv
  constructor
  · intro hB
    exact (hsound B hB).2.2
  · intro hB
    refine hcomp B (Finset.empty_subset _) (fun a ha ↦ ?_) hB
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ a, ((isSpanningArborescence_def D r B).mp hB).1 a ha⟩

/-- **Duplicate-freeness of Algorithm 2 (, list-parameterized variant)**:
`enumSpanningTreesOfList D edgeList r` emits each spanning arborescence at most once (`Nodup`). -/
theorem enumSpanningTreesOfList_nodup [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    {edgeList : List (V × V)} (hnodup : edgeList.Nodup)
    (hcomplete : ∀ e : V × V, D.Adj e.1 e.2 → e ∈ edgeList) (r : V) :
    (enumSpanningTreesOfList D edgeList r).Nodup := by
  rw [enumSpanningTreesOfList_def]
  have inv := growInvariant_init D hnodup hcomplete r
  exact (growAux_spec _ _ _ _ inv).2.2.1

/-- **Exactness of Algorithm 2**: `enumSpanningTrees D r` contains `B` if
and only if `B` is a spanning arborescence of `D` rooted at `r`. -/
theorem enumSpanningTrees_spec [Fintype V] (D : Digraph V) (r : V) (B : Finset (V × V)) :
    B ∈ enumSpanningTrees D r ↔ IsSpanningArborescence D r B := by
  classical
  rw [enumSpanningTrees_def]
  exact enumSpanningTreesOfList_spec D (Finset.nodup_toList Finset.univ)
    (fun e _ ↦ Finset.mem_toList.mpr (Finset.mem_univ e)) r B

/-- **Duplicate-freeness of Algorithm 2**: `enumSpanningTrees D r`
contains no duplicate spanning arborescences. -/
theorem enumSpanningTrees_nodup [Fintype V] (D : Digraph V) (r : V) :
    (enumSpanningTrees D r).Nodup := by
  classical
  rw [enumSpanningTrees_def]
  exact enumSpanningTreesOfList_nodup D (Finset.nodup_toList Finset.univ)
    (fun e _ ↦ Finset.mem_toList.mpr (Finset.mem_univ e)) r

end GabowCorrectness

end Papers.arxiv_2202_01772
