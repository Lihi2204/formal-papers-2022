module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Bradshaw, "Cooperative Colorings of
   Forests", arXiv:2204.10968, https://arxiv.org/abs/2204.10968, DOI:
   https://doi.org/10.37236/11461. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import Papers.arxiv_2204_10968.PartitionLemma

/-!
# Quotient Graphs, Treedepth, and Quotient-Treedepth Bipartitions

Formalization of quotient graphs, rooted-tree closures, treedepth, the treedepth drop lemma, and
inductive bounded bipartitions for quotient-treedepth graph classes from Peter Bradshaw,
*Cooperative colorings of forests* (`arXiv:2204.10968`, *The Electronic Journal of Combinatorics*,
2023, `CC.tex`, Section 3).

## Main declarations

- **Quotient graphs**: `Papers.«arxiv-2204.10968».quotientGraph`,
  `Papers.«arxiv-2204.10968».quotientGraph_def`,
  `Papers.«arxiv-2204.10968».quotientGraph_adj`,
  `Papers.«arxiv-2204.10968».quotientGraph_reachable_of_reachable`,
  `Papers.«arxiv-2204.10968».quotientGraphIso`.
- **Tree closure and treedepth**: `Papers.«arxiv-2204.10968».treeClosure`,
  `Papers.«arxiv-2204.10968».treeClosure_def`,
  `Papers.«arxiv-2204.10968».treeClosure_adj`,
  `Papers.«arxiv-2204.10968».le_treeClosure`,
  `Papers.«arxiv-2204.10968».HasTreeDepthLe`,
  `Papers.«arxiv-2204.10968».hasTreeDepthLe_def`,
  `Papers.«arxiv-2204.10968».hasTreeDepthLe_iff`,
  `Papers.«arxiv-2204.10968».HasTreeDepthLe.mono`,
  `Papers.«arxiv-2204.10968».HasTreeDepthLe.anti`,
  `Papers.«arxiv-2204.10968».Iso.hasTreeDepthLe_iff`,
  `Papers.«arxiv-2204.10968».hasTreeDepthLe_one_iff`,
  `Papers.«arxiv-2204.10968».hasTreeDepthLe_one_iff_subsingleton`,
  `Papers.«arxiv-2204.10968».hasTreeDepthLe_induce_component_of_notMem`.
- **Quotient-treedepth graph class**: `Papers.«arxiv-2204.10968».quotientTreeDepthClass`,
  `Papers.«arxiv-2204.10968».quotientTreeDepthClass_def`,
  `Papers.«arxiv-2204.10968».quotientTreeDepthClass_apply`,
  `Papers.«arxiv-2204.10968».quotientTreeDepthClass_mono_t`,
  `Papers.«arxiv-2204.10968».isGraphClass_quotientTreeDepthClass`,
  `Papers.«arxiv-2204.10968».coopListColoringNum_quotientTreeDepthClass_one_lt`,
  `Papers.«arxiv-2204.10968».hasBoundedBipartition_quotientTreeDepthClass`.

## Source correspondence

- `CC.tex` Section 3 (lines 279–295):
  - Quotient graph definition (line 279): `Papers.«arxiv-2204.10968».quotientGraph`.
  - Rooted tree closure and treedepth (line 281): `Papers.«arxiv-2204.10968».treeClosure`,
    `Papers.«arxiv-2204.10968».HasTreeDepthLe`.
  - Inductive bipartition for Theorem 3.4 (`\label{thm:td}`, lines 293–295):
    `Papers.«arxiv-2204.10968».hasBoundedBipartition_quotientTreeDepthClass`.
-/

@[expose] public section

open SimpleGraph

namespace Papers.arxiv_2204_10968

/-! ### 1. Quotient Graphs -/

section QuotientGraph

variable {V W κ : Type*}

/-- The quotient graph of `G` with respect to a partition map `π : V → κ`, defined directly via
Mathlib's `SimpleGraph.map π G`: two distinct parts `i ≠ j` are adjacent iff some `u` in part `i`
is adjacent in `G` to some `v` in part `j`. -/
def quotientGraph (G : SimpleGraph V) (π : V → κ) : SimpleGraph κ :=
  G.map π

lemma quotientGraph_def (G : SimpleGraph V) (π : V → κ) :
    quotientGraph G π = G.map π := rfl

@[simp, grind =]
lemma quotientGraph_adj (G : SimpleGraph V) (π : V → κ) (i j : κ) :
    (quotientGraph G π).Adj i j ↔ i ≠ j ∧ ∃ u v : V, π u = i ∧ π v = j ∧ G.Adj u v := by
  rw [quotientGraph, map_adj']
  refine and_congr_right fun _ ↦ ?_
  exact exists₂_congr fun _ _ ↦ ⟨fun ⟨hadj, hu, hv⟩ ↦ ⟨hu, hv, hadj⟩,
    fun ⟨hu, hv, hadj⟩ ↦ ⟨hadj, hu, hv⟩⟩

/-- Reachability in `G` projects to reachability in `quotientGraph G π`. -/
theorem quotientGraph_reachable_of_reachable (G : SimpleGraph V) (π : V → κ) {u v : V}
    (h : G.Reachable u v) : (quotientGraph G π).Reachable (π u) (π v) := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact Reachable.refl _
  | @cons a b c hab _ ih =>
    by_cases hEq : π a = π b
    · rwa [hEq]
    · exact (Adj.reachable ((quotientGraph_adj G π _ _).mpr ⟨hEq, a, b, rfl, rfl, hab⟩)).trans ih

/-- A graph isomorphism `e : G ≃g H` induces an isomorphism between quotient graphs along
`π ∘ e.symm`. -/
def quotientGraphIso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (π : V → κ) :
    quotientGraph G π ≃g quotientGraph H (π ∘ e.symm) where
  toEquiv := Equiv.refl κ
  map_rel_iff' := by
    intro i j
    simp only [Equiv.refl_apply, quotientGraph_adj, Function.comp_apply]
    refine and_congr_right fun _ ↦ ?_
    constructor
    · rintro ⟨u, v, hu, hv, hadj⟩
      exact ⟨e.symm u, e.symm v, hu, hv, e.symm.map_rel_iff.mpr hadj⟩
    · rintro ⟨u, v, hu, hv, hadj⟩
      exact ⟨e u, e v, by simpa using hu, by simpa using hv, e.map_rel_iff.mpr hadj⟩

end QuotientGraph

/-! ### 2. Closure of a Rooted Tree and Treedepth -/

section TreeClosureAndDepth

variable {V W : Type*}

/-- The *closure* of a rooted tree `(T, r)`: distinct vertices `u ≠ v` are adjacent iff one is an
ancestor of the other in `(T, r)`. -/
def treeClosure {T : SimpleGraph W} (hT : T.IsTree) (r : W) : SimpleGraph W where
  Adj u v := u ≠ v ∧ (hT.IsAncestor r u v ∨ hT.IsAncestor r v u)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

lemma treeClosure_def {T : SimpleGraph W} (hT : T.IsTree) (r : W) :
    treeClosure hT r =
      ⟨fun u v ↦ u ≠ v ∧ (hT.IsAncestor r u v ∨ hT.IsAncestor r v u),
        (treeClosure hT r).symm, (treeClosure hT r).loopless⟩ := rfl

@[simp, grind =]
lemma treeClosure_adj {T : SimpleGraph W} (hT : T.IsTree) (r u v : W) :
    (treeClosure hT r).Adj u v ↔ u ≠ v ∧ (hT.IsAncestor r u v ∨ hT.IsAncestor r v u) := Iff.rfl

/-- Every rooted tree is a subgraph of its own closure. -/
theorem le_treeClosure {T : SimpleGraph W} (hT : T.IsTree) (r : W) : T ≤ treeClosure hT r := by
  intro u v huv
  rw [treeClosure_adj]
  refine ⟨huv.ne, ?_⟩
  rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp huv with hc | hc
  · exact Or.inl hc.isAncestor
  · exact Or.inr hc.isAncestor

/-- A graph `G` has *treedepth at most `h`* if `1 ≤ h` and `G` is a subgraph of the closure of
some rooted tree `(T, r)` on the same vertex set of height at most `h - 1`. -/
def HasTreeDepthLe (G : SimpleGraph W) (h : ℕ) : Prop :=
  1 ≤ h ∧ ∃ (T : SimpleGraph W) (hT : T.IsTree) (r : W),
    (∀ v : W, T.dist r v ≤ h - 1) ∧ G ≤ treeClosure hT r

lemma hasTreeDepthLe_def (G : SimpleGraph W) (h : ℕ) :
    HasTreeDepthLe G h =
      (1 ≤ h ∧ ∃ (T : SimpleGraph W) (hT : T.IsTree) (r : W),
        (∀ v : W, T.dist r v ≤ h - 1) ∧ G ≤ treeClosure hT r) := rfl

@[simp, grind =]
lemma hasTreeDepthLe_iff (G : SimpleGraph W) (h : ℕ) :
    HasTreeDepthLe G h ↔
      1 ≤ h ∧ ∃ (T : SimpleGraph W) (hT : T.IsTree) (r : W),
        (∀ v : W, T.dist r v ≤ h - 1) ∧ G ≤ treeClosure hT r := Iff.rfl

lemma HasTreeDepthLe.mono {G : SimpleGraph W} {h₁ h₂ : ℕ}
    (hG : HasTreeDepthLe G h₁) (hle : h₁ ≤ h₂) : HasTreeDepthLe G h₂ := by
  rcases hG with ⟨h1, T, hT, r, hdist, hsub⟩
  exact ⟨h1.trans hle, T, hT, r, fun v ↦ (hdist v).trans (Nat.sub_le_sub_right hle 1), hsub⟩

lemma HasTreeDepthLe.anti {G₁ G₂ : SimpleGraph W} {h : ℕ}
    (hle : G₁ ≤ G₂) (hG₂ : HasTreeDepthLe G₂ h) : HasTreeDepthLe G₁ h := by
  rcases hG₂ with ⟨h1, T, hT, r, hdist, hsub⟩
  exact ⟨h1, T, hT, r, hdist, hle.trans hsub⟩

private lemma hasTreeDepthLe_of_iso {A B : Type*} {G₁ : SimpleGraph A} {G₂ : SimpleGraph B}
    {h : ℕ} (f : G₁ ≃g G₂) (hG₁ : HasTreeDepthLe G₁ h) : HasTreeDepthLe G₂ h := by
  rcases hG₁ with ⟨h1, T, hT, r, hdist, hsub⟩
  let T' : SimpleGraph B := T.comap f.symm
  let fT : T ≃g T' :=
    { toEquiv := f.toEquiv
      map_rel_iff' := by intro a b; simp [T'] }
  have hT' : T'.IsTree := ⟨fT.connected_iff.mp hT.connected, fT.isAcyclic_iff.mp hT.isAcyclic⟩
  refine ⟨h1, T', hT', f r, ?_, ?_⟩
  · intro b
    have hdeq : T'.dist (f r) b = T.dist r (f.symm b) := by
      simpa [fT] using fT.dist_eq r (f.symm b)
    rw [hdeq]
    exact hdist (f.symm b)
  · intro a b hab
    have h1' : G₁.Adj (f.symm a) (f.symm b) := f.symm.map_rel_iff.mpr hab
    have hcl := hsub h1'
    rw [treeClosure_adj] at hcl ⊢
    refine ⟨hab.ne, ?_⟩
    have hanc : ∀ {x y : A}, hT.IsAncestor r x y → hT'.IsAncestor (f r) (f x) (f y) := by
      intro x y hxy
      rw [hT.isAncestor_iff_dist_add_dist_eq] at hxy
      rw [hT'.isAncestor_iff_dist_add_dist_eq]
      have h1d : T'.dist (f r) (f x) = T.dist r x := by simpa [fT] using fT.dist_eq r x
      have h2d : T'.dist (f x) (f y) = T.dist x y := by simpa [fT] using fT.dist_eq x y
      have h3d : T'.dist (f r) (f y) = T.dist r y := by simpa [fT] using fT.dist_eq r y
      rw [h1d, h2d, h3d]
      exact hxy
    rcases hcl.2 with hxy | hyx
    · exact Or.inl (by simpa using hanc hxy)
    · exact Or.inr (by simpa using hanc hyx)

/-- Treedepth upper bounds are preserved under graph isomorphism. -/
theorem Iso.hasTreeDepthLe_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (h : ℕ) :
    HasTreeDepthLe G h ↔ HasTreeDepthLe H h :=
  ⟨hasTreeDepthLe_of_iso e, hasTreeDepthLe_of_iso e.symm⟩

/-- A graph has treedepth at most `1` iff it is nonempty and subsingleton (hence edgeless). -/
theorem hasTreeDepthLe_one_iff (G : SimpleGraph W) :
    HasTreeDepthLe G 1 ↔ Nonempty W ∧ Subsingleton W := by
  constructor
  · rintro ⟨_, T, hT, r, hdist, _⟩
    refine ⟨⟨r⟩, ⟨fun u v ↦ ?_⟩⟩
    have hu : r = u := hT.connected.dist_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (hdist u))
    have hv : r = v := hT.connected.dist_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (hdist v))
    exact hu.symm.trans hv
  · rintro ⟨⟨r⟩, hsub⟩
    have hT : (⊥ : SimpleGraph W).IsTree := by
      have : Nonempty W := ⟨r⟩
      refine ⟨Connected.mk (fun u v ↦ by rw [Subsingleton.elim u v]), fun v w hw ↦ ?_⟩
      exact hw.ne_nil (by cases w with | nil => rfl | cons h _ => exact False.elim h)
    refine ⟨le_rfl, ⊥, hT, r, fun v ↦ by rw [Subsingleton.elim v r, dist_self], fun u v huv ↦ ?_⟩
    exact (huv.ne (Subsingleton.elim u v)).elim

/-- A connected graph has treedepth at most `1` iff its vertex type is subsingleton. -/
theorem hasTreeDepthLe_one_iff_subsingleton {G : SimpleGraph W} (hG : G.Connected) :
    HasTreeDepthLe G 1 ↔ Subsingleton W := by
  rw [hasTreeDepthLe_one_iff]
  exact ⟨And.right, fun h ↦ ⟨hG.nonempty, h⟩⟩

private lemma isAncestor_total_of_common_desc {T : SimpleGraph W} (hT : T.IsTree) {r x y z : W}
    (hx : hT.IsAncestor r x z) (hy : hT.IsAncestor r y z) :
    hT.IsAncestor r x y ∨ hT.IsAncestor r y x := by
  have hget : ∀ {u : W}, hT.IsAncestor r u z → (hT.uniquePath r z).getVert (T.dist r u) = u := by
    intro u hu
    have happ := hT.uniquePath_append_of_mem_support hu
    have hlen : (hT.uniquePath r u).length = T.dist r u := hT.uniquePath_length_eq_dist r u
    rw [← happ, Walk.getVert_append]
    simp [hlen]
  by_cases hle : T.dist r x ≤ T.dist r y
  · left
    have happ := hT.uniquePath_append_of_mem_support hy
    have hleny : (hT.uniquePath r y).length = T.dist r y := hT.uniquePath_length_eq_dist r y
    have hget_x : (hT.uniquePath r y).getVert (T.dist r x) = x := by
      have h1 := hget hx
      rw [← happ, Walk.getVert_append] at h1
      by_cases hlt : T.dist r x < T.dist r y
      · simpa [hleny, hlt] using h1
      · have heq : T.dist r x = T.dist r y := by omega
        have hlen_y : (hT.uniquePath r y).length = T.dist r x := by rw [hleny, heq]
        have hif : ¬ T.dist r x < (hT.uniquePath r y).length := by omega
        have hsub0 : T.dist r x - (hT.uniquePath r y).length = 0 := by omega
        simp only [hif, ↓reduceIte, hsub0, Walk.getVert_zero] at h1
        exact (Walk.getVert_of_length_le _ hlen_y.le).trans h1
    rw [hT.isAncestor_def, ← hget_x]
    exact Walk.getVert_mem_support _ _
  · right
    have happ := hT.uniquePath_append_of_mem_support hx
    have hlenx : (hT.uniquePath r x).length = T.dist r x := hT.uniquePath_length_eq_dist r x
    have hget_y : (hT.uniquePath r x).getVert (T.dist r y) = y := by
      have h1 := hget hy
      rw [← happ, Walk.getVert_append] at h1
      have hlt : T.dist r y < T.dist r x := by omega
      simpa [hlenx, hlt] using h1
    rw [hT.isAncestor_def, ← hget_y]
    exact Walk.getVert_mem_support _ _

private lemma isAcyclic_of_unique_smaller_adj {α : Type*} {H : SimpleGraph α} (ht : α → ℕ)
    (hneq : ∀ {u v : α}, H.Adj u v → ht u ≠ ht v)
    (huniq : ∀ {u v₁ v₂ : α}, H.Adj u v₁ → H.Adj u v₂ → ht v₁ < ht u → ht v₂ < ht u → v₁ = v₂) :
    H.IsAcyclic := by
  classical
  intro v w hw
  have hne : w.support.toFinset.Nonempty := ⟨v, List.mem_toFinset.mpr w.start_mem_support⟩
  obtain ⟨m, hm_mem, hm_max⟩ := Finset.exists_max_image w.support.toFinset ht hne
  have hm_supp : m ∈ w.support := List.mem_toFinset.mp hm_mem
  let w' : H.Walk m m := w.rotate m hm_supp
  have hw'_cyc : w'.IsCycle := hw.rotate hm_supp
  have hw'_len : 3 ≤ w'.length := hw'_cyc.three_le_length
  have hw'_not_nil : ¬w'.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
  have hsupp_eq : ∀ x ∈ w'.support, ht x ≤ ht m := fun x hx ↦
    hm_max x (List.mem_toFinset.mpr ((Walk.mem_support_rotate_iff w m hm_supp).mp hx))
  let a : α := w'.snd
  let b : α := w'.penultimate
  have ha_adj : H.Adj m a := w'.adj_snd hw'_not_nil
  have hb_adj : H.Adj m b := (w'.adj_penultimate hw'_not_nil).symm
  have ha_supp : a ∈ w'.support := w'.getVert_mem_support 1
  have hb_supp : b ∈ w'.support := w'.getVert_mem_support (w'.length - 1)
  have ha_lt : ht a < ht m := lt_of_le_of_ne (hsupp_eq a ha_supp) (hneq ha_adj).symm
  have hb_lt : ht b < ht m := lt_of_le_of_ne (hsupp_eq b hb_supp) (hneq hb_adj).symm
  have hab : a = b := huniq ha_adj hb_adj ha_lt hb_lt
  have hnodup := hw'_cyc.support_nodup
  have hsupp_len : w'.support.length = w'.length + 1 := Walk.length_support w'
  have htail_len : w'.support.tail.length = w'.length := by rw [List.length_tail, hsupp_len]; omega
  have h1_lt : 0 < w'.support.tail.length := by rw [htail_len]; omega
  have h2_lt : w'.length - 2 < w'.support.tail.length := by rw [htail_len]; omega
  have ha_get : w'.support.tail[0]'h1_lt = a := by
    rw [List.getElem_tail (l := w'.support) (i := 0) h1_lt,
      ← Walk.getVert_eq_support_getElem w' (by omega)]
  have hb_get : w'.support.tail[w'.length - 2]'h2_lt = b := by
    rw [List.getElem_tail (l := w'.support) (i := w'.length - 2) h2_lt]
    simp [b, Walk.penultimate, show w'.length - 2 + 1 = w'.length - 1 by omega]
  have hidx_eq : (0 : ℕ) = w'.length - 2 :=
    congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnodup)
      (a₁ := ⟨0, h1_lt⟩) (a₂ := ⟨w'.length - 2, h2_lt⟩) (ha_get.trans (hab.trans hb_get.symm)))
  omega

/-- **Treedepth Drop Lemma**: deleting a set containing the root `r` of a rooted tree `(T, r)` of
height at most `m` drops the treedepth of every connected component of the remaining induced
subgraph from `m + 1` to at most `m`. -/
theorem hasTreeDepthLe_induce_component_of_notMem [Finite W] {G T : SimpleGraph W}
    (hT : T.IsTree) (r : W) {m : ℕ} (hm : 1 ≤ m) (hdist : ∀ v : W, T.dist r v ≤ m)
    (hsub : G ≤ treeClosure hT r) (S : Set W) (hr : r ∉ S)
    (c : (G.induce S).ConnectedComponent) :
    HasTreeDepthLe ((G.induce S).induce c.supp) m := by
  classical
  have := Fintype.ofFinite W
  -- Step 1: Pick `rc ∈ c.supp` minimizing `T.dist r ·.1.1`; it is an ancestor of all of `c.supp`.
  obtain ⟨x₀, hx₀⟩ := c.nonempty_supp
  have huniv_ne : (Finset.univ : Finset c.supp).Nonempty := ⟨⟨x₀, hx₀⟩, Finset.mem_univ _⟩
  obtain ⟨rc, _, hrc_min⟩ := Finset.exists_min_image (Finset.univ : Finset c.supp)
    (fun x : c.supp ↦ T.dist r x.1.1) huniv_ne
  have hrc_anc_walk : ∀ (y : c.supp) (w : ((G.induce S).induce c.supp).Walk rc y),
      hT.IsAncestor r rc.1.1 y.1.1 := by
    intro y w
    refine SimpleGraph.Walk.concatRec (motive := fun u v _ ↦ u = rc → hT.IsAncestor r rc.1.1 v.1.1)
      (fun h ↦ h ▸ hT.isAncestor_refl r rc.1.1)
      (fun {u v z} p hzv ih hu ↦ ?_) w rfl
    have hanc_v : hT.IsAncestor r rc.1.1 v.1.1 := ih hu
    have hcl : (treeClosure hT r).Adj v.1.1 z.1.1 := hsub hzv
    rcases ((treeClosure_adj hT r _ _).mp hcl).2 with hvz_anc | hzv_anc
    · exact hT.isAncestor_trans hanc_v hvz_anc
    · rcases isAncestor_total_of_common_desc hT hanc_v hzv_anc with hrcz | hzrc
      · exact hrcz
      · have hle1 : T.dist r rc.1.1 ≤ T.dist r z.1.1 := hrc_min z (Finset.mem_univ z)
        have hle2 := hT.isAncestor_iff_dist_add_dist_eq.mp hzrc
        have h0 : T.dist z.1.1 rc.1.1 = 0 := by omega
        have hzeq : z.1.1 = rc.1.1 := hT.connected.dist_eq_zero_iff.mp h0
        rw [hzeq]
        exact hT.isAncestor_refl r rc.1.1
  have hrc_anc : ∀ x : c.supp, hT.IsAncestor r rc.1.1 x.1.1 := fun x ↦
    let ⟨w⟩ := c.connected_toSimpleGraph.preconnected rc x
    hrc_anc_walk x w
  -- Step 2: Ancestors inside `c.supp` form a chain of size `1 ≤ |ancInC x| ≤ m`.
  let ancInC : c.supp → Finset c.supp := fun x ↦
    Finset.univ.filter fun y : c.supp ↦ hT.IsAncestor r y.1.1 x.1.1
  have hrc_mem_anc : ∀ x : c.supp, rc ∈ ancInC x := fun x ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrc_anc x⟩
  have hself_mem_anc : ∀ x : c.supp, x ∈ ancInC x := fun x ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT.isAncestor_refl r x.1.1⟩
  have hanc_card_pos : ∀ x : c.supp, 1 ≤ (ancInC x).card := fun x ↦
    Finset.one_le_card.mpr ⟨x, hself_mem_anc x⟩
  have hanc_card_le : ∀ x : c.supp, (ancInC x).card ≤ m := fun x ↦ by
    have hinj : Set.InjOn (fun y : c.supp ↦ T.dist r y.1.1) (ancInC x : Set c.supp) := by
      intro y₁ hy₁ y₂ hy₂ hdeq
      have hdeq' : T.dist r y₁.1.1 = T.dist r y₂.1.1 := hdeq
      have ha₁ : hT.IsAncestor r y₁.1.1 x.1.1 := (Finset.mem_filter.mp hy₁).2
      have ha₂ : hT.IsAncestor r y₂.1.1 x.1.1 := (Finset.mem_filter.mp hy₂).2
      rcases isAncestor_total_of_common_desc hT ha₁ ha₂ with h12 | h21
      · have hadd := hT.isAncestor_iff_dist_add_dist_eq.mp h12
        have h0 : T.dist y₁.1.1 y₂.1.1 = 0 := by omega
        exact Subtype.ext (Subtype.ext (hT.connected.dist_eq_zero_iff.mp h0))
      · have hadd := hT.isAncestor_iff_dist_add_dist_eq.mp h21
        have h0 : T.dist y₂.1.1 y₁.1.1 = 0 := by omega
        exact Subtype.ext (Subtype.ext (hT.connected.dist_eq_zero_iff.mp h0).symm)
    have himg_sub : (ancInC x).image (fun y : c.supp ↦ T.dist r y.1.1) ⊆ Finset.Icc 1 m := by
      intro k hk
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hk
      rw [Finset.mem_Icc]
      refine ⟨?_, hdist y.1.1⟩
      have hne : y.1.1 ≠ r := fun heq ↦ hr (heq ▸ y.1.2)
      exact hT.connected.pos_dist_of_ne hne.symm
    calc (ancInC x).card
        = ((ancInC x).image (fun y : c.supp ↦ T.dist r y.1.1)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.Icc 1 m).card := Finset.card_le_card himg_sub
      _ = m := by simp
  have hanc_ssubset : ∀ {x y : c.supp}, hT.IsAncestor r x.1.1 y.1.1 → x ≠ y →
      ancInC x ⊂ ancInC y := by
    intro x y hxy hne
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun z hz ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hT.isAncestor_trans (Finset.mem_filter.mp hz).2 hxy⟩, fun heq ↦ ?_⟩
    have hy_in_x : y ∈ ancInC x := heq ▸ hself_mem_anc y
    have hyx : hT.IsAncestor r y.1.1 x.1.1 := (Finset.mem_filter.mp hy_in_x).2
    exact hne (Subtype.ext (Subtype.ext (hT.isAncestor_antisymm hxy hyx)))
  -- Step 3: Define `parent x` for `x ≠ rc` as the deepest strict ancestor in `c.supp`.
  let strictAnc : c.supp → Finset c.supp := fun x ↦ (ancInC x).erase x
  have hstrict_ne : ∀ {x : c.supp}, x ≠ rc → (strictAnc x).Nonempty := fun {x} hx ↦
    ⟨rc, Finset.mem_erase.mpr ⟨hx.symm, hrc_mem_anc x⟩⟩
  let parent : c.supp → c.supp := fun x ↦
    if hx : x = rc then rc
    else (Finset.exists_max_image (strictAnc x) (fun y : c.supp ↦ T.dist r y.1.1)
      (hstrict_ne hx)).choose
  have hparent_mem : ∀ {x : c.supp}, x ≠ rc → parent x ∈ strictAnc x := fun {x} hx ↦ by
    simp only [parent, hx, ↓reduceDIte]
    exact (Finset.exists_max_image (strictAnc x) (fun y : c.supp ↦ T.dist r y.1.1)
      (hstrict_ne hx)).choose_spec.1
  have hparent_max : ∀ {x y : c.supp}, x ≠ rc → y ∈ strictAnc x →
      T.dist r y.1.1 ≤ T.dist r (parent x).1.1 := fun {x y} hx hy ↦ by
    simp only [parent, hx, ↓reduceDIte]
    exact (Finset.exists_max_image (strictAnc x) (fun z : c.supp ↦ T.dist r z.1.1)
      (hstrict_ne hx)).choose_spec.2 y hy
  have hparent_anc : ∀ {x : c.supp}, x ≠ rc → hT.IsAncestor r (parent x).1.1 x.1.1 :=
    fun hx ↦ (Finset.mem_filter.mp (Finset.mem_of_mem_erase (hparent_mem hx))).2
  have hparent_ne : ∀ {x : c.supp}, x ≠ rc → parent x ≠ x :=
    fun hx ↦ (Finset.mem_erase.mp (hparent_mem hx)).1
  have hparent_card_lt : ∀ {x : c.supp}, x ≠ rc → (ancInC (parent x)).card < (ancInC x).card :=
    fun hx ↦ Finset.card_lt_card (hanc_ssubset (hparent_anc hx) (hparent_ne hx))
  have hparent_anc_of_strict : ∀ {x y : c.supp}, hT.IsAncestor r y.1.1 x.1.1 → y ≠ x →
      hT.IsAncestor r y.1.1 (parent x).1.1 := by
    intro x y hyx hne
    have hxrc : x ≠ rc := fun hEq ↦ by
      subst hEq
      exact hne (Subtype.ext (Subtype.ext (hT.isAncestor_antisymm hyx (hrc_anc y))))
    have hy_strict : y ∈ strictAnc x :=
      Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyx⟩⟩
    have hle : T.dist r y.1.1 ≤ T.dist r (parent x).1.1 := hparent_max hxrc hy_strict
    rcases isAncestor_total_of_common_desc hT hyx (hparent_anc hxrc) with hyp | hpy
    · exact hyp
    · have hadd := hT.isAncestor_iff_dist_add_dist_eq.mp hpy
      have h0 : T.dist (parent x).1.1 y.1.1 = 0 := by omega
      have heq : (parent x).1.1 = y.1.1 := hT.connected.dist_eq_zero_iff.mp h0
      rw [← heq]
      exact hT.isAncestor_refl r _
  -- Step 4: Construct the compressed tree `T'` on `c.supp` rooted at `rc`.
  let T' : SimpleGraph c.supp :=
    { Adj := fun a b ↦ (a ≠ rc ∧ parent a = b) ∨ (b ≠ rc ∧ parent b = a)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun a h ↦ h.elim (fun ⟨ha, hp⟩ ↦ hparent_ne ha hp)
        (fun ⟨ha, hp⟩ ↦ hparent_ne ha hp)⟩ }
  have hT'_acyc : T'.IsAcyclic := by
    refine isAcyclic_of_unique_smaller_adj (fun x ↦ (ancInC x).card) ?_ ?_
    · rintro u v (⟨hu, rfl⟩ | ⟨hv, rfl⟩)
      · exact (hparent_card_lt hu).ne'
      · exact (hparent_card_lt hv).ne
    · intro u v₁ v₂ h1 h2 hlt1 hlt2
      have hp1 : v₁ = parent u := by
        rcases h1 with ⟨_, rfl⟩ | ⟨hv₁, rfl⟩
        · rfl
        · exact ((hparent_card_lt hv₁).not_gt hlt1).elim
      have hp2 : v₂ = parent u := by
        rcases h2 with ⟨_, rfl⟩ | ⟨hv₂, rfl⟩
        · rfl
        · exact ((hparent_card_lt hv₂).not_gt hlt2).elim
      exact hp1.trans hp2.symm
  have hT'_reach_dist : ∀ n (x : c.supp), (ancInC x).card ≤ n →
      T'.Reachable rc x ∧ T'.dist rc x ≤ (ancInC x).card - 1 := by
    intro n
    induction n with
    | zero =>
      intro x hx
      have := hanc_card_pos x
      omega
    | succ n ih =>
      intro x hx
      by_cases hxrc : x = rc
      · subst hxrc
        exact ⟨Reachable.refl _, by rw [dist_self]; exact Nat.zero_le _⟩
      · have hlt : (ancInC (parent x)).card < (ancInC x).card := hparent_card_lt hxrc
        have hpos_p : 1 ≤ (ancInC (parent x)).card := hanc_card_pos (parent x)
        obtain ⟨hreach_p, hdist_p⟩ := ih (parent x) (by omega)
        have hadj : T'.Adj (parent x) x := Or.inr ⟨hxrc, rfl⟩
        refine ⟨hreach_p.trans hadj.reachable, ?_⟩
        obtain ⟨p, hp_len⟩ := hreach_p.exists_walk_length_eq_dist
        have hle := T'.dist_le (p.concat hadj)
        rw [Walk.length_concat, hp_len] at hle
        omega
  have : Nonempty c.supp := ⟨rc⟩
  have hT'_conn : T'.Connected :=
    Connected.mk fun x y ↦ (hT'_reach_dist _ x le_rfl).1.symm.trans (hT'_reach_dist _ y le_rfl).1
  have hT' : T'.IsTree := ⟨hT'_conn, hT'_acyc⟩
  -- Step 5: Every `T`-ancestor relation in `c.supp` becomes a `T'`-ancestor relation.
  have hwalk_le : ∀ k (z : c.supp), (ancInC z).card ≤ k →
      ∀ w ∈ (hT'.uniquePath rc z).support, (ancInC w).card ≤ (ancInC z).card := by
    intro k
    induction k with
    | zero => intro z hz; have := hanc_card_pos z; omega
    | succ k ihk =>
      intro z hz w hw
      by_cases hzrc : z = rc
      · subst hzrc
        rw [hT'.uniquePath_self, Walk.support_nil, List.mem_singleton] at hw
        rw [hw]
      · have hltz : (ancInC (parent z)).card < (ancInC z).card := hparent_card_lt hzrc
        have hnotmem : z ∉ (hT'.uniquePath rc (parent z)).support := fun hmem ↦ by
          have := ihk (parent z) (by omega) z hmem
          omega
        have hadjz : T'.Adj (parent z) z := Or.inr ⟨hzrc, rfl⟩
        have hpath_concat : ((hT'.uniquePath rc (parent z)).concat hadjz).IsPath :=
          (hT'.uniquePath_isPath rc (parent z)).concat hnotmem hadjz
        have huniq_eq : hT'.uniquePath rc z = (hT'.uniquePath rc (parent z)).concat hadjz :=
          (hT'.uniquePath_eq_of_isPath hpath_concat).symm
        rw [huniq_eq, Walk.support_concat, List.mem_append, List.mem_singleton] at hw
        rcases hw with hw | rfl
        · exact (ihk (parent z) (by omega) w hw).trans hltz.le
        · exact le_rfl
  have hanc_T' : ∀ n (x y : c.supp), (ancInC y).card ≤ n →
      hT.IsAncestor r x.1.1 y.1.1 → hT'.IsAncestor rc x y := by
    intro n
    induction n with
    | zero =>
      intro x y hy _
      have := hanc_card_pos y
      omega
    | succ n ih =>
      intro x y hy hxy
      by_cases hEq : x = y
      · subst hEq; exact hT'.isAncestor_refl rc x
      · have hyrc : y ≠ rc := fun hrcEq ↦ by
          subst hrcEq
          exact hEq (Subtype.ext (Subtype.ext (hT.isAncestor_antisymm hxy (hrc_anc x))))
        have hlt : (ancInC (parent y)).card < (ancInC y).card := hparent_card_lt hyrc
        have hxp : hT'.IsAncestor rc x (parent y) :=
          ih x (parent y) (by omega) (hparent_anc_of_strict hxy hEq)
        have hpy_anc : hT'.IsAncestor rc (parent y) y := by
          have hadj : T'.Adj (parent y) y := Or.inr ⟨hyrc, rfl⟩
          rcases (hT'.adj_iff_isChild_or_isChild (o := rc)).mp hadj with hch | hch
          · exact hch.isAncestor
          · have hle_card := hwalk_le _ (parent y) le_rfl y hch.isAncestor
            omega
        exact hT'.isAncestor_trans hxp hpy_anc
  -- Step 6: Package the treedepth witness `(T', hT', rc)`.
  refine ⟨hm, T', hT', rc, fun x ↦ ?_, fun u v huv ↦ ?_⟩
  · have hd := (hT'_reach_dist _ x le_rfl).2
    have hc := hanc_card_le x
    omega
  · have hcl := hsub huv
    rw [treeClosure_adj] at hcl ⊢
    refine ⟨huv.ne, ?_⟩
    rcases hcl.2 with h1 | h2
    · exact Or.inl (hanc_T' _ u v le_rfl h1)
    · exact Or.inr (hanc_T' _ v u le_rfl h2)

end TreeClosureAndDepth

/-! ### 3. Quotient-Treedepth Graph Class and Bounded Bipartition -/

section QuotientTreeDepthClass

/-- The graph class of finite graphs admitting a finite partition into parts of size at most `t`
whose quotient graph has every connected component of treedepth at most `h`. -/
def quotientTreeDepthClass (t h : ℕ) : GraphClass :=
  fun ⦃V⦄ G ↦ Finite V → ∃ (κ : Type) (_ : Fintype κ) (π : V → κ),
    (∀ i : κ, (π ⁻¹' {i}).ncard ≤ t) ∧
    ∀ c : (quotientGraph G π).ConnectedComponent,
      HasTreeDepthLe ((quotientGraph G π).induce c.supp) h

lemma quotientTreeDepthClass_def (t h : ℕ) :
    quotientTreeDepthClass t h =
      fun ⦃V⦄ G ↦ Finite V → ∃ (κ : Type) (_ : Fintype κ) (π : V → κ),
        (∀ i : κ, (π ⁻¹' {i}).ncard ≤ t) ∧
        ∀ c : (quotientGraph G π).ConnectedComponent,
          HasTreeDepthLe ((quotientGraph G π).induce c.supp) h := rfl

@[simp, grind =]
lemma quotientTreeDepthClass_apply (t h : ℕ) {V : Type} (G : SimpleGraph V) :
    quotientTreeDepthClass t h G ↔
      Finite V → ∃ (κ : Type) (_ : Fintype κ) (π : V → κ),
        (∀ i : κ, (π ⁻¹' {i}).ncard ≤ t) ∧
        ∀ c : (quotientGraph G π).ConnectedComponent,
          HasTreeDepthLe ((quotientGraph G π).induce c.supp) h := Iff.rfl

lemma quotientTreeDepthClass_mono_t {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) (h : ℕ) :
    (quotientTreeDepthClass t₁ h).Subset (quotientTreeDepthClass t₂ h) := by
  intro V G hG hfin
  obtain ⟨κ, hκ, π, hcard, htd⟩ := hG hfin
  exact ⟨κ, hκ, π, fun i ↦ (hcard i).trans hle, htd⟩

theorem isGraphClass_quotientTreeDepthClass (t h : ℕ) :
    IsGraphClass (quotientTreeDepthClass t h) := by
  intro V W G H e hG hfinW
  have hfinV : Finite V := Finite.of_equiv W e.symm.toEquiv
  obtain ⟨κ, hκ, π, hcard, htd⟩ := hG hfinV
  let qIso := quotientGraphIso e π
  refine ⟨κ, hκ, π ∘ e.symm, fun i ↦ ?_, fun d ↦ ?_⟩
  · have hpre : (π ∘ e.symm) ⁻¹' {i} = e '' (π ⁻¹' {i}) := by
      ext w
      simp only [Set.mem_preimage, Function.comp_apply, Set.mem_singleton_iff, Set.mem_image]
      exact ⟨fun hw ↦ ⟨e.symm w, hw, e.apply_symm_apply w⟩,
        fun ⟨v, hv, hvw⟩ ↦ by simpa [← hvw] using hv⟩
    rw [hpre, Set.ncard_image_of_injective _ e.injective]
    exact hcard i
  · obtain ⟨c, rfl⟩ := qIso.connectedComponentEquiv.surjective d
    let cIso : (quotientGraph G π).induce c.supp ≃g
        (quotientGraph H (π ∘ e.symm)).induce (qIso.connectedComponentEquiv c).supp :=
      { toEquiv := ConnectedComponent.isoEquivSupp qIso c
        map_rel_iff' := fun {_ _} ↦ qIso.map_rel_iff }
    exact (Iso.hasTreeDepthLe_iff cIso h).mp (htd c)

/-- On finite graphs, membership in `quotientTreeDepthClass t 1` implies every component has
cardinality at most `t` (measured on the finite restriction `finiteComponentCardLeClass`). -/
private lemma finite_componentCardLe_of_quotientTreeDepthClass_one {V : Type} [Finite V]
    {t : ℕ} {G : SimpleGraph V} (hG : quotientTreeDepthClass t 1 G) :
    componentCardLeClass t G := by
  obtain ⟨κ, _, π, hcard, htd⟩ := hG inferInstance
  intro c
  obtain ⟨v₀, hv₀⟩ := c.nonempty_supp
  let qc := (quotientGraph G π).connectedComponentMk (π v₀)
  have hsub : Subsingleton qc.supp :=
    (hasTreeDepthLe_one_iff_subsingleton qc.connected_toSimpleGraph).mp (htd qc)
  have hsupp_sub : c.supp ⊆ π ⁻¹' {π v₀} := by
    intro v hv
    have hreach : G.Reachable v₀ v := c.reachable_of_mem_supp hv₀ hv
    have hqreach : (quotientGraph G π).Reachable (π v₀) (π v) :=
      quotientGraph_reachable_of_reachable G π hreach
    have hv_mem : π v ∈ qc.supp := ConnectedComponent.sound hqreach.symm
    have hv0_mem : π v₀ ∈ qc.supp := rfl
    have heq : (⟨π v, hv_mem⟩ : qc.supp) = ⟨π v₀, hv0_mem⟩ := Subsingleton.elim _ _
    exact congrArg Subtype.val heq
  have hfin : (π ⁻¹' {π v₀}).Finite := Set.toFinite _
  rw [← (Set.toFinite c.supp).cast_ncard_eq, Nat.cast_le]
  exact (Set.ncard_le_ncard hsupp_sub hfin).trans (hcard (π v₀))

/-- Base case `h = 1`: `ℓ_{quotientTreeDepthClass t 1}(d) < 2 * t` for `1 ≤ t`. -/
theorem coopListColoringNum_quotientTreeDepthClass_one_lt {t : ℕ} (ht : 1 ≤ t) (d : ℕ) :
    coopListColoringNum (quotientTreeDepthClass t 1) d < 2 * t := by
  have hbound : coopListColoringNum (quotientTreeDepthClass t 1) d ≤
      coopListColoringNum (componentCardLeClass t) d := by
    refine coopListColoringNum_le_of_bound fun V _ ι _ S G hG hdeg hcov ↦ ?_
    exact hasCoopListColoringBound_coopListColoringNum (componentCardLeClass t) d V ι S G
      (fun i ↦ finite_componentCardLe_of_quotientTreeDepthClass_one (hG i)) hdeg hcov
  exact hbound.trans_lt (coopListColoringNum_componentCardLeClass_lt ht d)

/-- **Inductive Bipartition for Quotient-Treedepth** (`CC.tex` lines 293–295): for `h ≥ 2`, every
finite graph in `quotientTreeDepthClass t h` partitions into `A` and `Aᶜ` such that
`G[A] ∈ quotientTreeDepthClass t (h - 1)`, `G[Aᶜ] ∈ componentCardLeClass t`, and every vertex of
`A` has at most `t` neighbors in `Aᶜ`. -/
theorem hasBoundedBipartition_quotientTreeDepthClass (t h d : ℕ) (hh : 2 ≤ h) :
    HasBoundedBipartition (quotientTreeDepthClass t h) (quotientTreeDepthClass t (h - 1))
      (componentCardLeClass t) d t := by
  classical
  intro V _ G hG _
  obtain ⟨κ, hκ, π, hcard, htd⟩ := hG inferInstance
  let Q : SimpleGraph κ := quotientGraph G π
  let Tc : ∀ c : Q.ConnectedComponent, SimpleGraph c.supp := fun c ↦ (htd c).2.choose
  have hTc : ∀ c : Q.ConnectedComponent, (Tc c).IsTree := fun c ↦ (htd c).2.choose_spec.choose
  let rc : ∀ c : Q.ConnectedComponent, c.supp := fun c ↦ (htd c).2.choose_spec.choose_spec.choose
  have hdist_c : ∀ c : Q.ConnectedComponent, ∀ x : c.supp, (Tc c).dist (rc c) x ≤ h - 1 :=
    fun c ↦ (htd c).2.choose_spec.choose_spec.choose_spec.1
  have hsub_c : ∀ c : Q.ConnectedComponent, Q.induce c.supp ≤ treeClosure (hTc c) (rc c) :=
    fun c ↦ (htd c).2.choose_spec.choose_spec.choose_spec.2
  let R : Set κ := {i : κ | ∃ c : Q.ConnectedComponent, i = (rc c).1}
  let B : Set V := {v : V | π v ∈ R}
  refine ⟨Bᶜ, ?_, ?_, ?_⟩
  · -- Part 1: `G.induce Bᶜ ∈ quotientTreeDepthClass t (h - 1)`.
    intro _
    let κA : Type := ↥Rᶜ
    let πA : ↥Bᶜ → κA := fun v ↦ ⟨π v.1, v.2⟩
    refine ⟨κA, inferInstance, πA, ?_, ?_⟩
    · intro i
      have hfin : (π ⁻¹' {i.1}).Finite := Set.toFinite _
      calc (πA ⁻¹' {i}).ncard
          = (Subtype.val '' (πA ⁻¹' {i})).ncard :=
            (Set.ncard_image_of_injective _ Subtype.val_injective).symm
        _ ≤ (π ⁻¹' {i.1}).ncard :=
            Set.ncard_le_ncard (by rintro _ ⟨v, hv, rfl⟩; exact congrArg Subtype.val hv) hfin
        _ ≤ t := hcard i.1
    · intro cA
      obtain ⟨i₀, hi₀⟩ := cA.nonempty_supp
      let c := Q.connectedComponentMk i₀.1
      have hQsub : quotientGraph (G.induce Bᶜ) πA ≤ Q.induce Rᶜ := by
        rintro ⟨i, hi⟩ ⟨j, hj⟩ ⟨hne, ⟨u, hu⟩, ⟨v, hv⟩, huv, hπu, hπv⟩
        exact ⟨fun heq ↦ hne (Subtype.ext heq), u, v, huv,
          congrArg Subtype.val hπu, congrArg Subtype.val hπv⟩
      have hsupp_in_c : ∀ x ∈ cA.supp, x.1 ∈ c.supp := fun x hx ↦ by
        have hreach := (cA.reachable_of_mem_supp hi₀ hx).mono hQsub
        exact ConnectedComponent.sound (hreach.map (Embedding.induce Rᶜ).toHom).symm
      let Sc : Set c.supp := {y : c.supp | y.1 ∈ Rᶜ}
      have hrc_notMem : rc c ∉ Sc := fun hmem ↦ hmem ⟨c, rfl⟩
      let Gc : SimpleGraph c.supp :=
        { Adj := fun a b ↦ ∃ (ha : a.1 ∈ Rᶜ) (hb : b.1 ∈ Rᶜ),
            (quotientGraph (G.induce Bᶜ) πA).Adj ⟨a.1, ha⟩ ⟨b.1, hb⟩
          symm := ⟨fun _ _ ⟨ha, hb, hadj⟩ ↦ ⟨hb, ha, hadj.symm⟩⟩
          loopless := ⟨fun _ ⟨_, _, hadj⟩ ↦ hadj.ne rfl⟩ }
      have hGc_le : Gc ≤ treeClosure (hTc c) (rc c) := fun _ _ ⟨_, _, hadj⟩ ↦
        hsub_c c (hQsub hadj)
      let f : cA.supp → Sc := fun x ↦ ⟨⟨x.1.1, hsupp_in_c x.1 x.2⟩, x.1.2⟩
      have hf_adj : ∀ x y : cA.supp,
          ((quotientGraph (G.induce Bᶜ) πA).induce cA.supp).Adj x y ↔
            (Gc.induce Sc).Adj (f x) (f y) := fun x y ↦
        ⟨fun hxy ↦ ⟨x.1.2, y.1.2, hxy⟩, fun ⟨_, _, hxy⟩ ↦ hxy⟩
      let i₀_f : Sc := f ⟨i₀, hi₀⟩
      let cG : (Gc.induce Sc).ConnectedComponent := (Gc.induce Sc).connectedComponentMk i₀_f
      have hf_mem : ∀ x : cA.supp, f x ∈ cG.supp := fun x ↦ by
        obtain ⟨w⟩ := cA.connected_toSimpleGraph.preconnected ⟨i₀, hi₀⟩ x
        have hreach : (Gc.induce Sc).Reachable i₀_f (f x) := by
          refine SimpleGraph.Walk.concatRec
            (motive := fun u v _ ↦ (Gc.induce Sc).Reachable (f u) (f v))
            (fun {u} ↦ Reachable.refl (f u))
            (fun {u v z} _ hvz ih ↦ ih.trans (Adj.reachable ((hf_adj v z).mp hvz))) w
        exact ConnectedComponent.sound hreach.symm
      have hcA_eq : cA = (quotientGraph (G.induce Bᶜ) πA).connectedComponentMk i₀ := hi₀.symm
      have hmem_cA : ∀ (z : Sc), (Gc.induce Sc).Reachable i₀_f z →
          (⟨z.1.1, z.2⟩ : κA) ∈ cA.supp := by
        intro z hz
        obtain ⟨wz⟩ := hz
        refine SimpleGraph.Walk.concatRec
          (motive := fun u v _ ↦ u = i₀_f → (⟨v.1.1, v.2⟩ : κA) ∈ cA.supp)
          (fun h ↦ by subst h; exact hi₀)
          (fun {u v w'} _ hvw ih hu ↦ ?_) wz rfl
        have huA : (⟨v.1.1, v.2⟩ : κA) ∈ cA.supp := ih hu
        rcases hvw with ⟨hv, hw', hadj⟩
        have h1 : (quotientGraph (G.induce Bᶜ) πA).Reachable i₀ ⟨v.1.1, hv⟩ :=
          ConnectedComponent.exact (hcA_eq ▸ huA).symm
        have h2 : (quotientGraph (G.induce Bᶜ) πA).Reachable i₀ ⟨w'.1.1, hw'⟩ :=
          h1.trans hadj.reachable
        have h3 : (quotientGraph (G.induce Bᶜ) πA).connectedComponentMk ⟨w'.1.1, hw'⟩ =
            (quotientGraph (G.induce Bᶜ) πA).connectedComponentMk i₀ :=
          ConnectedComponent.sound h2.symm
        exact hcA_eq ▸ h3
      have hf_surj : ∀ y : cG.supp, ∃ x : cA.supp, f x = y.1 := fun y ↦ by
        have hreach : (Gc.induce Sc).Reachable i₀_f y.1 := ConnectedComponent.exact y.2.symm
        exact ⟨⟨⟨y.1.1.1, y.1.2⟩, hmem_cA y.1 hreach⟩, Subtype.ext (Subtype.ext rfl)⟩
      have hf_inj : Function.Injective (fun x : cA.supp ↦ (⟨f x, hf_mem x⟩ : cG.supp)) := by
        intro x₁ x₂ h
        exact Subtype.ext (Subtype.ext (congrArg (fun z : cG.supp ↦ z.1.1.1) h))
      let eIso : (quotientGraph (G.induce Bᶜ) πA).induce cA.supp ≃g (Gc.induce Sc).induce cG.supp :=
        { toEquiv := Equiv.ofBijective (fun x ↦ ⟨f x, hf_mem x⟩)
            ⟨hf_inj, fun y ↦ let ⟨x, hx⟩ := hf_surj y; ⟨x, Subtype.ext hx⟩⟩
          map_rel_iff' := fun {x y} ↦ (hf_adj x y).symm }
      exact (Iso.hasTreeDepthLe_iff eIso (h - 1)).mpr
        (hasTreeDepthLe_induce_component_of_notMem (hTc c) (rc c) (by omega)
          (hdist_c c) hGc_le Sc hrc_notMem cG)
  · -- Part 2: `G.induce Bᶜᶜ ∈ componentCardLeClass t`.
    rw [componentCardLeClass_apply]
    intro cB
    obtain ⟨v₀, hv₀⟩ := cB.nonempty_supp
    have hconst : ∀ (u : ↥Bᶜᶜ), (G.induce Bᶜᶜ).Reachable v₀ u → π u.1 = π v₀.1 := by
      intro u hu
      obtain ⟨wu⟩ := hu
      refine SimpleGraph.Walk.concatRec (motive := fun a b _ ↦ a = v₀ → π b.1 = π v₀.1)
        (fun h ↦ by rw [h]) (fun {a x y} _ hxy ih ha ↦ ?_) wu rfl
      have hx_eq : π x.1 = π v₀.1 := ih ha
      by_contra hne
      have hqadj : Q.Adj (π x.1) (π y.1) :=
        (quotientGraph_adj G π _ _).mpr ⟨fun h ↦ hne (h.symm.trans hx_eq), x.1, y.1, rfl, rfl, hxy⟩
      obtain ⟨cx, hcx⟩ := show π x.1 ∈ R by simpa [B] using x.2
      obtain ⟨cy, hcy⟩ := show π y.1 ∈ R by simpa [B] using y.2
      have hcx_eq : cx = Q.connectedComponentMk (π x.1) := by rw [hcx]; exact (rc cx).2.symm
      have hcy_eq : cy = Q.connectedComponentMk (π y.1) := by rw [hcy]; exact (rc cy).2.symm
      have hcomp_eq : cx = cy :=
        hcx_eq.trans ((ConnectedComponent.sound hqadj.reachable).trans hcy_eq.symm)
      have hpeq : π x.1 = π y.1 := hcx.trans (by rw [hcomp_eq]; exact hcy.symm)
      exact hne (hpeq.symm.trans hx_eq)
    have hsub_fib : Subtype.val '' cB.supp ⊆ π ⁻¹' {π v₀.1} := by
      rintro _ ⟨v, hv, rfl⟩
      exact hconst v (cB.reachable_of_mem_supp hv₀ hv)
    calc cB.supp.encard
        = (Subtype.val '' cB.supp).encard := (Subtype.val_injective.encard_image _).symm
      _ ≤ (π ⁻¹' {π v₀.1}).encard := Set.encard_le_encard hsub_fib
      _ ≤ (t : ℕ∞) := by
          rw [← (Set.toFinite (π ⁻¹' {π v₀.1})).cast_ncard_eq, Nat.cast_le]
          exact hcard (π v₀.1)
  · -- Part 3: Every `v ∈ Bᶜ` has at most `t` neighbors in `Bᶜᶜ`.
    intro v _
    let cv := Q.connectedComponentMk (π v)
    have hnb_sub : G.neighborSet v ∩ Bᶜᶜ ⊆ π ⁻¹' {(rc cv).1} := by
      intro u ⟨hvu, huB⟩
      obtain ⟨cu, hcu⟩ := show π u ∈ R by simpa [B] using huB
      have hcu_eq : cu = Q.connectedComponentMk (π u) := by rw [hcu]; exact (rc cu).2.symm
      have hcomp_eq : cu = cv := hcu_eq.trans
        (ConnectedComponent.sound (quotientGraph_reachable_of_reachable G π hvu.symm.reachable))
      exact hcu.trans (by rw [hcomp_eq])
    exact (Set.ncard_le_ncard hnb_sub (Set.toFinite _)).trans (hcard (rc cv).1)

end QuotientTreeDepthClass

end Papers.arxiv_2204_10968
