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

public import Papers.arxiv_2202_01772.ArborescenceCriteria

import Mathlib.Data.Fintype.List

/-!
# Bridges, Descendants, and Gabow–Myers Spanning Arborescence Enumeration

Formalizes Section 4 of Daniel Collin, *How to find all connections in the Pantelides algorithm
for delay differential-algebraic equations* (`arXiv:2202.01772`), which adapts the Gabow–Myers
enumeration algorithm (`\cite{gabow78}`) to generate all spanning arborescences rooted at a
designated vertex $r$ in a directed graph $G = (V, E)$.

## Main declarations

- `deleteArc`: Directed edge deletion $G \setminus \{e\}$.
- `IsRootedAt`, `IsBridgeFor`, `isBridgeFor_iff_forall_mem`: Definition 4.1
  (`\cite[p.280]{gabow78}`) of a rooted directed graph and bridges for $r$.
- `isDescendant`, `isNondescendant`, `isSpanningArborescence_replace_incoming`,
  `not_isBridgeFor_of_nondescendant_edge`, `isBridgeFor_of_descendant_closed`: Descendant and
  nondescendant sets in a spanning arborescence $L$ and the Gabow–Myers bridge criterion
  (`\cite[Lemma 2]{gabow78}`).
- `reachStep`, `reachN`, `mem_reachN_card_iff`, `hasNondescendantEdge`: Computable finite
  reachability and bridge-test primitives.
- `growAux`, `enumSpanningTreesOfList`, `enumSpanningTrees`: Algorithms 1 and 2 enumerating all
  spanning arborescences rooted at $r$
  via depth-first edge addition and bridge pruning.

## Source correspondence

Compiled source `Paper_Daniel_Collin.tex` (`arXiv:2202.01772`):
- Definition 4.1 (`\cite[p.280]{gabow78}`): `IsRootedAt`, `IsBridgeFor`,
  `isBridgeFor_iff_forall_mem`.
- Bridge test (`\cite[Lemma 2, p.284]{gabow78}`): `isDescendant`, `isNondescendant`,
  `isSpanningArborescence_replace_incoming`, `not_isBridgeFor_of_nondescendant_edge`,
  `isBridgeFor_of_descendant_closed`.
- : `growAux`.
- : `enumSpanningTreesOfList`, `enumSpanningTrees`.

## Formalization Notes

None.
-/

public section

open scoped Graph

namespace Papers.arxiv_2202_01772

section BridgesAndDescendants

variable {V : Type*}

/-- Delete a single directed arc `(u, v)` from a directed graph `D : Digraph V`. -/
@[nolint defsWithUnderscore]
def deleteArc (D : Digraph V) (u v : V) : Digraph V where
  Adj a b := D.Adj a b ∧ ¬ (a = u ∧ b = v)

/-- Adjacency characterization for `deleteArc`. -/
@[simp, grind =]
theorem deleteArc_adj (D : Digraph V) (u v a b : V) :
    (deleteArc D u v).Adj a b ↔ D.Adj a b ∧ ¬ (a = u ∧ b = v) := Iff.rfl

/-- **Definition 4.1(1) (`\cite[p.280]{gabow78}`)**: A directed graph `D` is **rooted at `r`** if
there exists at least one spanning arborescence of `D` with root `r`. -/
@[nolint defsWithUnderscore]
def IsRootedAt [DecidableEq V] (D : Digraph V) (r : V) : Prop :=
  ∃ B : Finset (V × V), IsSpanningArborescence D r B

/-- Characterization of `IsRootedAt`. -/
theorem isRootedAt_iff [DecidableEq V] (D : Digraph V) (r : V) :
    IsRootedAt D r ↔ ∃ B : Finset (V × V), IsSpanningArborescence D r B := by
  exact Iff.rfl

/-- **Definition 4.1(2) (`\cite[p.280]{gabow78}`)**: An arc `e` of `D` is a **bridge for `r`** if
`D` is rooted at `r` but `D \ {e}` is not rooted at `r`. -/
@[nolint defsWithUnderscore]
def IsBridgeFor [DecidableEq V] (D : Digraph V) (r : V) (e : V × V) : Prop :=
  D.Adj e.1 e.2 ∧ IsRootedAt D r ∧ ¬ IsRootedAt (deleteArc D e.1 e.2) r

/-- Unfolding of `IsBridgeFor`. -/
lemma isBridgeFor_def [DecidableEq V] (D : Digraph V) (r : V) (e : V × V) :
    IsBridgeFor D r e =
      (D.Adj e.1 e.2 ∧ IsRootedAt D r ∧ ¬ IsRootedAt (deleteArc D e.1 e.2) r) := by rfl

/-- **Definition 4.1(3) (`\cite[p.280]{gabow78}`)**: For an arc `e` of a directed graph `D` rooted
at `r`, `e` is a bridge for `r` if and only if `e` belongs to every spanning arborescence of `D`
rooted at `r`. -/
theorem isBridgeFor_iff_forall_mem [DecidableEq V] {D : Digraph V} {r : V} {e : V × V}
    (hadj : D.Adj e.1 e.2) (hroot : IsRootedAt D r) :
    IsBridgeFor D r e ↔ ∀ B : Finset (V × V), IsSpanningArborescence D r B → e ∈ B := by
  constructor
  · rintro ⟨_, _, hnot⟩ B hB
    rw [isSpanningArborescence_def] at hB
    by_contra heB
    refine hnot ⟨B, (isSpanningArborescence_def _ r B).mpr ⟨?_, hB.2⟩⟩
    intro a ha
    refine ⟨hB.1 a ha, fun h_eq ↦ heB ?_⟩
    rcases a with ⟨a1, a2⟩
    rcases e with ⟨e1, e2⟩
    simp only at h_eq
    rcases h_eq with ⟨rfl, rfl⟩
    exact ha
  · intro hall
    refine ⟨hadj, hroot, fun ⟨B, hB⟩ ↦ ?_⟩
    rw [isSpanningArborescence_def] at hB
    have hB_D : IsSpanningArborescence D r B :=
      (isSpanningArborescence_def D r B).mpr ⟨fun a ha ↦ (hB.1 a ha).1, hB.2⟩
    have heB : e ∈ B := hall B hB_D
    exact (hB.1 e heB).2 ⟨rfl, rfl⟩

/-- **Section 4 (`\cite[p.284]{gabow78}`)**: `w` is a **descendant** of `v` in `L` if `w` is
reachable from `v` along a (possibly empty) directed path of arcs in `L`. -/
@[nolint defsWithUnderscore]
def isDescendant (L : Finset (V × V)) (v w : V) : Prop :=
  Relation.ReflTransGen (fun a b ↦ (a, b) ∈ L) v w

/-- Characterization of `isDescendant`. -/
theorem isDescendant_iff (L : Finset (V × V)) (v w : V) :
    isDescendant L v w ↔ Relation.ReflTransGen (fun a b ↦ (a, b) ∈ L) v w := by
  exact Iff.rfl

/-- **Section 4 (`\cite[p.284]{gabow78}`)**: `w` is a **nondescendant** of `v` in `L` if `w` is
not reachable from `v` along a directed path of arcs in `L`. -/
@[nolint defsWithUnderscore]
def isNondescendant (L : Finset (V × V)) (v w : V) : Prop :=
  ¬ isDescendant L v w

/-- Characterization of `isNondescendant`. -/
theorem isNondescendant_iff (L : Finset (V × V)) (v w : V) :
    isNondescendant L v w ↔ ¬ isDescendant L v w := by
  exact Iff.rfl

/-- Reflexivity of `isDescendant`. -/
@[simp]
theorem isDescendant_self (L : Finset (V × V)) (v : V) : isDescendant L v v := by
  exact Relation.ReflTransGen.refl

/-- A rooted arborescence has no non-empty directed cycles. -/
theorem isRootedArborescence_no_directed_cycle [DecidableEq V] {r : V} {B : Finset (V × V)}
    (harb : TauCeti.IsRootedArborescence r (arcSetToSigma B)) {x y : V}
    (hxy : Relation.TransGen (fun a b ↦ (a, b) ∈ B) x y) : x ≠ y := by
  have hbr : TauCeti.IsBranching (arcSetToSigma B) :=
    ((TauCeti.isArborescence_iff _).mp
      ((TauCeti.isRootedArborescence_iff_inDegree_eq_zero _ _).mp harb).1).1
  induction hxy with
  | @single b he =>
    exact hbr.ne_endpoints (mem_arcSetToSigma_iff (a := (⟨x, b, ()⟩ : Σ _u _v : V, Unit)).mpr he)
  | @tail y z hreach he _ =>
    intro hxz
    subst hxz
    let A := arcSetToSigma B
    have hwe : (⟨y, x, ()⟩ : Σ _u _v : V, Unit) ∈ A := mem_arcSetToSigma_iff.mpr he
    let B' := A.erase ⟨y, x, ()⟩
    have hreachB' : ∀ w : V,
        Relation.ReflTransGen (fun a b ↦ (a, b) ∈ B) x w → TauCeti.DirectedReachable B' x w := by
      intro w hrt
      induction hrt with
      | refl => exact TauCeti.ReachableWithout.refl _ x
      | @tail a b _ hab ih =>
        by_cases hab_eq : (a, b) = (y, x)
        · rcases Prod.mk.inj hab_eq with ⟨rfl, rfl⟩
          exact TauCeti.ReachableWithout.refl _ b
        · have habB' : (⟨a, b, ()⟩ : Σ _u _v : V, Unit) ∈ B' := by
            refine Finset.mem_erase.mpr ⟨fun h ↦ hab_eq ?_, mem_arcSetToSigma_iff.mpr hab⟩
            injection h with h1 h2
            subst h1
            injection h2 with h2'
            subst h2'
            rfl
          have hstep : (⟨a, b, ()⟩ : Σ _u _v : V, Unit) ∉ (B' : Set _)ᶜ := by
            simpa using habB'
          exact ih.tail () hstep
    have hwalk : (TauCeti.underlyingMultigraph B').Reachable x y :=
      TauCeti.reachable_underlyingMultigraph_of_directedReachable
        (hreachB' y hreach.to_reflTransGen)
    have hdel : (TauCeti.underlyingMultigraph A).deleteEdges {⟨y, x, ()⟩} =
        TauCeti.underlyingMultigraph B' := by
      refine Graph.ext (by simp) fun c p q ↦ ?_
      simp only [Graph.deleteEdges_isLink, Set.mem_singleton_iff,
        TauCeti.underlyingMultigraph_isLink, B', Finset.mem_erase]
      tauto
    have he_edge : (⟨y, x, ()⟩ : Σ _u _v : V, Unit) ∈ E(TauCeti.underlyingMultigraph A) := by
      rw [TauCeti.underlyingMultigraph_edgeSet]
      exact hwe
    have hlink := TauCeti.underlyingMultigraph_isLink_of_mem hwe
    have hbridge := hbr.isForest.isBridge he_edge
    exact (hbridge.not_reachable_deleteEdges hlink.symm) (hdel ▸ hwalk)

/-- **Arc-exchange lemma (`\cite[p.284]{gabow78}`)**: If `L` is a spanning arborescence of `D`
rooted at `r`, `e ∈ L` enters `v`, and `(u, v) ≠ e` is an arc of `D` whose tail `u` is a
nondescendant of `v` in `L`, then `(L \ {e}) ∪ {(u, v)}` is a spanning arborescence of
`D \ {e}` rooted at `r`. -/
theorem isSpanningArborescence_replace_incoming [Finite V] [DecidableEq V]
    {D : Digraph V} {r v u : V} {e : V × V} {L : Finset (V × V)}
    (hL : IsSpanningArborescence D r L) (he : e ∈ L) (he2 : e.2 = v)
    (huv_adj : D.Adj u v) (huv_ne : (u, v) ≠ e) (hnondesc : isNondescendant L v u) :
    IsSpanningArborescence (deleteArc D e.1 e.2) r (insert (u, v) (L.erase e)) := by
  have hL_props := (isSpanningArborescence_iff_inDegree_and_reachable D r L).mp hL
  rcases hL_props with ⟨hLD, hr0, hdeg1, hreachL⟩
  have hvr : v ≠ r := by
    intro hvr
    have hpos : 0 < (L.filter fun a ↦ a.2 = r).card :=
      Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, he2.trans hvr⟩⟩
    omega
  rw [isSpanningArborescence_iff_inDegree_and_reachable]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · refine ⟨huv_adj, fun h_eq ↦ huv_ne ?_⟩
      rcases e with ⟨e1, e2⟩
      simp only at h_eq
      rcases h_eq with ⟨rfl, rfl⟩
      rfl
    · obtain ⟨hane, haL⟩ := Finset.mem_erase.mp ha'
      refine ⟨hLD a haL, fun h_eq ↦ hane ?_⟩
      rcases a with ⟨a1, a2⟩
      rcases e with ⟨e1, e2⟩
      simp only at h_eq
      rcases h_eq with ⟨rfl, rfl⟩
      rfl
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro a ha har
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · exact hvr har
    · obtain ⟨_, haL⟩ := Finset.mem_erase.mp ha'
      have hpos : 0 < (L.filter fun x ↦ x.2 = r).card :=
        Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨haL, har⟩⟩
      omega
  · intro w hwr
    by_cases hwv : w = v
    · subst hwv
      rw [Finset.card_eq_one]
      refine ⟨(u, w), ?_⟩
      ext a
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
      refine ⟨?_, fun ha ↦ by subst ha; exact ⟨Or.inl rfl, rfl⟩⟩
      rintro ⟨rfl | ⟨hane, haL⟩, haw⟩
      · rfl
      · exfalso
        have h1 := hdeg1 w hwr
        rw [Finset.card_eq_one] at h1
        obtain ⟨e₀, he₀⟩ := h1
        have ha_eq : a = e₀ := by
          have hmem : a ∈ ({e₀} : Finset (V × V)) :=
            he₀ ▸ Finset.mem_filter.mpr ⟨haL, haw⟩
          exact Finset.mem_singleton.mp hmem
        have he_eq : e = e₀ := by
          have hmem : e ∈ ({e₀} : Finset (V × V)) :=
            he₀ ▸ Finset.mem_filter.mpr ⟨he, he2⟩
          exact Finset.mem_singleton.mp hmem
        exact hane (ha_eq.trans he_eq.symm)
    · have hfilt : (insert (u, v) (L.erase e)).filter (fun a ↦ a.2 = w) =
          L.filter (fun a ↦ a.2 = w) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨rfl | ⟨_, haL⟩, haw⟩
          · exact (hwv haw.symm).elim
          · exact ⟨haL, haw⟩
        · rintro ⟨haL, haw⟩
          refine ⟨Or.inr ⟨fun hae ↦ hwv (haw.symm.trans (hae ▸ he2)), haL⟩, haw⟩
      rw [hfilt]
      exact hdeg1 w hwr
  · have hreach_nondesc : ∀ z : V, isNondescendant L v z →
        Relation.ReflTransGen (fun a b ↦ (a, b) ∈ insert (u, v) (L.erase e)) r z := by
      intro z hz
      have hrt := hreachL z
      induction hrt with
      | refl => exact Relation.ReflTransGen.refl
      | @tail a b _ hab ih =>
        have hna : isNondescendant L v a := fun hda ↦ hz (hda.tail hab)
        have hne : (a, b) ≠ e := fun hae ↦
          hz (((congrArg Prod.snd hae).trans he2) ▸ Relation.ReflTransGen.refl)
        have hab' : (a, b) ∈ insert (u, v) (L.erase e) :=
          Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, hab⟩)
        exact (ih hna).tail hab'
    have hrv : Relation.ReflTransGen (fun a b ↦ (a, b) ∈ insert (u, v) (L.erase e)) r v :=
      (hreach_nondesc u hnondesc).tail (Finset.mem_insert_self _ _)
    have hreach_desc : ∀ z : V, isDescendant L v z →
        Relation.ReflTransGen (fun a b ↦ (a, b) ∈ insert (u, v) (L.erase e)) v z := by
      intro z hz
      induction hz with
      | refl => exact Relation.ReflTransGen.refl
      | @tail a b hva hab ih =>
        have hne : (a, b) ≠ e := by
          intro hae
          have hb_eq : b = v := (congrArg Prod.snd hae).trans he2
          subst hb_eq
          have hcyc : Relation.TransGen (fun x y ↦ (x, y) ∈ L) b b :=
            Relation.TransGen.tail' hva hab
          exact isRootedArborescence_no_directed_cycle
            ((isSpanningArborescence_def D r L).mp hL).2 hcyc rfl
        have hab' : (a, b) ∈ insert (u, v) (L.erase e) :=
          Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, hab⟩)
        exact ih.tail hab'
    intro w
    by_cases hw : isDescendant L v w
    · exact hrv.trans (hreach_desc w hw)
    · exact hreach_nondesc w hw

/-- **Bridge elimination (`\cite[p.284]{gabow78}`)**: If `L` is a spanning arborescence of `D`
rooted at `r`, `e = (u₀, v) ∈ L`, and `D` contains an arc `(u, v) ≠ e` from a nondescendant `u`
of `v` in `L`, then `e` is not a bridge for `r`. -/
theorem not_isBridgeFor_of_nondescendant_edge [Finite V] [DecidableEq V]
    {D : Digraph V} {r v u : V} {e : V × V} {L : Finset (V × V)}
    (hL : IsSpanningArborescence D r L) (he : e ∈ L) (he2 : e.2 = v)
    (huv_adj : D.Adj u v) (huv_ne : (u, v) ≠ e) (hnondesc : isNondescendant L v u) :
    ¬ IsBridgeFor D r e := by
  rintro ⟨_, _, hnot⟩
  exact hnot ⟨insert (u, v) (L.erase e),
    isSpanningArborescence_replace_incoming hL he he2 huv_adj huv_ne hnondesc⟩

/-- **Bridge certification (`\cite[Lemma 2, p.284]{gabow78}`)**: Suppose `L` is a spanning
arborescence of `D` rooted at `r`, `e ∈ L` has head `v`, and every arc of `D` entering the
descendant set of `v` in `L` from outside enters `v` itself. If no arc `(u, v) ≠ e` of `D` has
`u` a nondescendant of `v` in `L`, then `e` is a bridge for `r` in `D`. -/
theorem isBridgeFor_of_descendant_closed [Finite V] [DecidableEq V]
    {D : Digraph V} {r v : V} {e : V × V} {L : Finset (V × V)}
    (hL : IsSpanningArborescence D r L) (he : e ∈ L) (he2 : e.2 = v)
    (hclosed : ∀ ⦃x y : V⦄, D.Adj x y → isNondescendant L v x → isDescendant L v y → y = v)
    (hno_edge : ∀ u : V, D.Adj u v → (u, v) ≠ e → ¬ isNondescendant L v u) :
    IsBridgeFor D r e := by
  refine ⟨((isSpanningArborescence_def D r L).mp hL).1 e he, ⟨L, hL⟩, fun ⟨B, hB⟩ ↦ ?_⟩
  have hL_props := (isSpanningArborescence_iff_inDegree_and_reachable D r L).mp hL
  have hB_props :=
    (isSpanningArborescence_iff_inDegree_and_reachable (deleteArc D e.1 e.2) r B).mp hB
  have hvr : v ≠ r := by
    intro hvr
    have hpos : 0 < (L.filter fun a ↦ a.2 = r).card :=
      Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, he2.trans hvr⟩⟩
    omega
  have hr_nondesc : isNondescendant L v r := by
    intro hvr_desc
    have hrv : Relation.ReflTransGen (fun a b ↦ (a, b) ∈ L) r v := hL_props.2.2.2 v
    have htr : Relation.TransGen (fun a b ↦ (a, b) ∈ L) r v :=
      (Relation.reflTransGen_iff_eq_or_transGen.mp hrv).resolve_left hvr
    have hcyc : Relation.TransGen (fun a b ↦ (a, b) ∈ L) v v :=
      Relation.TransGen.trans_right hvr_desc htr
    exact isRootedArborescence_no_directed_cycle
      ((isSpanningArborescence_def D r L).mp hL).2 hcyc rfl
  have hrvB : Relation.ReflTransGen (fun a b ↦ (a, b) ∈ B) r v := hB_props.2.2.2 v
  have hex_cross : ∃ x y : V, (x, y) ∈ B ∧ isNondescendant L v x ∧ isDescendant L v y := by
    have haux : ∀ w : V, Relation.ReflTransGen (fun a b ↦ (a, b) ∈ B) r w →
        isDescendant L v w →
        ∃ x y : V, (x, y) ∈ B ∧ isNondescendant L v x ∧ isDescendant L v y := by
      intro w hrt
      induction hrt with
      | refl => intro hd; exact (hr_nondesc hd).elim
      | @tail a b _ hab ih =>
        intro hdb
        by_cases hda : isDescendant L v a
        · exact ih hda
        · exact ⟨a, b, hab, hda, hdb⟩
    exact haux v hrvB (isDescendant_self L v)
  obtain ⟨x, y, hxyB, hnx, hdy⟩ := hex_cross
  obtain ⟨hadj_xy, hne_xy⟩ := hB_props.1 (x, y) hxyB
  have hy_eq : y = v := hclosed hadj_xy hnx hdy
  subst hy_eq
  refine hno_edge x hadj_xy (fun h_eq ↦ hne_xy ?_) hnx
  rcases e with ⟨e1, e2⟩
  rcases h_eq with ⟨rfl, rfl⟩
  exact ⟨rfl, rfl⟩

end BridgesAndDescendants

section ReachabilityClosure

variable {V : Type*} [DecidableEq V]

/-- Single breadth-first expansion step along arcs in `L`. -/
@[nolint defsWithUnderscore]
def reachStep (L : Finset (V × V)) (S : Finset V) : Finset V :=
  S ∪ L.biUnion fun e ↦ if e.1 ∈ S then {e.2} else ∅

/-- `k`-step reachability closure along arcs in `L`. -/
@[nolint defsWithUnderscore]
def reachN : ℕ → Finset (V × V) → Finset V → Finset V
  | 0, _, S => S
  | k + 1, L, S => reachN k L (reachStep L S)

private theorem subset_reachStep (L : Finset (V × V)) (S : Finset V) : S ⊆ reachStep L S :=
  Finset.subset_union_left

private theorem reachStep_mono (L : Finset (V × V)) {S₁ S₂ : Finset V} (h : S₁ ⊆ S₂) :
    reachStep L S₁ ⊆ reachStep L S₂ := by
  intro x hx
  simp only [reachStep, Finset.mem_union, Finset.mem_biUnion] at hx ⊢
  rcases hx with hx1 | ⟨e, heL, he⟩
  · exact Or.inl (h hx1)
  · split_ifs at he with he1
    · simp only [Finset.mem_singleton] at he
      subst he
      refine Or.inr ⟨e, heL, ?_⟩
      simp [h he1]
    · simp at he

private theorem reachN_mono : ∀ (k : ℕ) (L : Finset (V × V)) {S₁ S₂ : Finset V},
    S₁ ⊆ S₂ → reachN k L S₁ ⊆ reachN k L S₂
  | 0, _, _, _, h => h
  | k + 1, L, _, _, h => reachN_mono k L (reachStep_mono L h)

private theorem subset_reachN : ∀ (k : ℕ) (L : Finset (V × V)) (S : Finset V), S ⊆ reachN k L S
  | 0, _, _ => Finset.Subset.refl _
  | k + 1, L, S => by
    change S ⊆ reachN k L (reachStep L S)
    exact (subset_reachStep L S).trans (subset_reachN k L (reachStep L S))

private theorem reachStep_reachN : ∀ (k : ℕ) (L : Finset (V × V)) (S : Finset V),
    reachStep L (reachN k L S) = reachN (k + 1) L S
  | 0, _, _ => rfl
  | k + 1, L, S => reachStep_reachN k L (reachStep L S)

private theorem reachN_add_of_fixpoint {L : Finset (V × V)} {S : Finset V} {k : ℕ}
    (hfix : reachN (k + 1) L S = reachN k L S) :
    ∀ m : ℕ, reachN (k + m) L S = reachN k L S
  | 0 => rfl
  | m + 1 => by
    have ih := reachN_add_of_fixpoint hfix m
    have hsucc : reachN (k + (m + 1)) L S = reachN (k + m) L S := by
      have h1 : reachN (k + m + 1) L S = reachN (k + m) L S := by
        rw [← reachStep_reachN, ih, reachStep_reachN, hfix]
      simpa [Nat.add_assoc] using h1
    exact hsucc.trans ih

private theorem reachN_stabilize [Fintype V] (L : Finset (V × V)) (S : Finset V) :
    ∃ k ≤ Fintype.card V, reachN (k + 1) L S = reachN k L S := by
  by_contra hall
  push Not at hall
  have hstrict : ∀ k ≤ Fintype.card V, (reachN k L S).card < (reachN (k + 1) L S).card := by
    intro k hk
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, (hall k hk).symm⟩)
    rw [← reachStep_reachN]
    exact subset_reachStep L _
  have hbound : ∀ k ≤ Fintype.card V + 1, k ≤ (reachN k L S).card := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ m ih =>
      intro hm
      have h1 := ih (Nat.le_of_succ_le hm)
      have h2 := hstrict m (Nat.lt_succ_iff.mp hm)
      omega
  have htoo_big := hbound (Fintype.card V + 1) (le_refl _)
  have hle_univ : (reachN (Fintype.card V + 1) L S).card ≤ Fintype.card V :=
    Finset.card_le_univ _
  omega

private theorem reachN_step_closed_of_card [Fintype V] (L : Finset (V × V)) (S : Finset V) :
    reachStep L (reachN (Fintype.card V) L S) = reachN (Fintype.card V) L S := by
  obtain ⟨k, hk, hfix⟩ := reachN_stabilize L S
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
  have h1 := reachN_add_of_fixpoint hfix (d + 1)
  have h2 := reachN_add_of_fixpoint hfix d
  rw [reachStep_reachN, hd]
  simpa [Nat.add_assoc] using h1.trans h2.symm

/-- Computable characterization of `isDescendant L v w` on finite vertex types via `reachN`. -/
theorem mem_reachN_card_iff [Fintype V] (L : Finset (V × V)) (v w : V) :
    w ∈ reachN (Fintype.card V) L {v} ↔ isDescendant L v w := by
  constructor
  · have hsound : ∀ (k : ℕ) (S : Finset V), (∀ x ∈ S, isDescendant L v x) →
        ∀ y ∈ reachN k L S, isDescendant L v y := by
      intro k
      induction k with
      | zero => intro S hS y hy; exact hS y hy
      | succ m ih =>
        intro S hS y hy
        refine ih (reachStep L S) (fun z hz ↦ ?_) y hy
        simp only [reachStep, Finset.mem_union, Finset.mem_biUnion] at hz
        rcases hz with hzS | ⟨e, heL, he⟩
        · exact hS z hzS
        · split_ifs at he with he1
          · simp only [Finset.mem_singleton] at he
            subst he
            exact (hS e.1 he1).tail heL
          · simp at he
    exact fun hw ↦ hsound (Fintype.card V) {v}
      (fun x hx ↦ by
        simp only [Finset.mem_singleton] at hx
        subst hx
        exact Relation.ReflTransGen.refl) w hw
  · intro hdesc
    induction hdesc with
    | refl => exact subset_reachN (Fintype.card V) L {v} (Finset.mem_singleton_self v)
    | @tail a b _ hab ih =>
      rw [← reachN_step_closed_of_card L {v}]
      simp only [reachStep, Finset.mem_union, Finset.mem_biUnion]
      refine Or.inr ⟨(a, b), hab, ?_⟩
      simp [ih]

/-- Computable bridge-test predicate (`\cite[Algorithm 1, line 20]{gabow78}`): returns `true` iff
`E` contains an arc `(u, v)` with `u` a nondescendant of `v` in `L`. -/
@[nolint defsWithUnderscore]
def hasNondescendantEdge [Fintype V] (E L : Finset (V × V)) (v : V) : Bool :=
  decide (∃ a ∈ E, a.2 = v ∧ a.1 ∉ reachN (Fintype.card V) L {v})

/-- Specification of `hasNondescendantEdge`. -/
theorem hasNondescendantEdge_eq_true_iff [Fintype V] (E L : Finset (V × V)) (v : V) :
    hasNondescendantEdge E L v = true ↔ ∃ u : V, (u, v) ∈ E ∧ isNondescendant L v u := by
  simp only [hasNondescendantEdge, decide_eq_true_eq, mem_reachN_card_iff, Prod.exists]
  constructor
  · rintro ⟨a, b, habE, rfl, hnd⟩
    exact ⟨a, habE, hnd⟩
  · rintro ⟨u, huvE, hnd⟩
    exact ⟨u, v, huvE, rfl, hnd⟩

end ReachabilityClosure

section ComputableGabowMyers

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Algorithm 1 (, Gabow–Myers `GROW`)**: Recursively grows a rooted subtree
`(VT, ET)` depth-first using the frontier edge stack `F` and current available edge set `E`,
returning all spanning arborescences extending `ET` within `E` together with the last computed
spanning arborescence `L` for bridge testing. -/
@[nolint defsWithUnderscore]
def growAux (edgeList : List (V × V)) :
    Finset (V × V) → Finset V → Finset (V × V) → List (V × V) →
    List (Finset (V × V)) × Option (Finset (V × V))
  | E, VT, ET, F =>
    if hcard : VT.card = Fintype.card V then
      ([ET], some ET)
    else
      match F with
      | [] => ([], none)
      | e :: F_rest =>
        if hv : e.2 ∈ VT then
          growAux edgeList (E.erase e) VT ET F_rest
        else
          let v := e.2
          let VT' := insert v VT
          let ET' := insert e ET
          let F_filtered := F_rest.filter fun a ↦ a.2 ≠ v
          let F_new := edgeList.filter fun a ↦ a ∈ E ∧ a.1 = v ∧ a.2 ∉ VT'
          let res₁ := growAux edgeList E VT' ET' (F_new ++ F_filtered)
          let E' := E.erase e
          let continueLoop :=
            match res₁.2 with
            | none => false
            | some L => hasNondescendantEdge E' L v
          if continueLoop then
            let res₂ := growAux edgeList E' VT ET F_rest
            (res₁.1 ++ res₂.1, res₂.2.or res₁.2)
          else
            res₁
termination_by _ VT _ F => (Fintype.card V - VT.card, F.length)
decreasing_by
  · apply Prod.Lex.right
    simp
  · apply Prod.Lex.left
    rw [Finset.card_insert_of_notMem hv]
    have hlt : VT.card < Fintype.card V :=
      Nat.lt_of_le_of_ne (Finset.card_le_univ VT) hcard
    omega
  · apply Prod.Lex.right
    simp

/-- **Algorithm 2 (, computable variant over an explicit edge list)**:
Initializes `T := ({r}, ∅)`, `F := [(u, v) ∈ edgeList | u = r ∧ v ≠ r]`, and invokes `growAux`. -/
@[nolint defsWithUnderscore]
def enumSpanningTreesOfList (D : Digraph V) [DecidableRel D.Adj]
    (edgeList : List (V × V)) (r : V) : List (Finset (V × V)) :=
  let E₀ : Finset (V × V) := Finset.univ.filter fun e ↦ D.Adj e.1 e.2
  let el : List (V × V) := edgeList.filter fun e ↦ e ∈ E₀
  let F₀ : List (V × V) := el.filter fun e ↦ e.1 = r ∧ e.2 ≠ r
  (growAux el E₀ {r} ∅ F₀).1

/-- **Algorithm 2 (, Enumeration of spanning trees/arborescences of a directed
graph)**: Enumerates all spanning arborescences of `D` rooted at `r`. -/
@[nolint defsWithUnderscore]
noncomputable def enumSpanningTrees (D : Digraph V) (r : V) : List (Finset (V × V)) := by
  classical
  exact enumSpanningTreesOfList D Finset.univ.toList r

/-- One-step unfolding equation for `growAux`. -/
theorem growAux_def (edgeList : List (V × V))
    (E : Finset (V × V)) (VT : Finset V) (ET : Finset (V × V)) (F : List (V × V)) :
    growAux edgeList E VT ET F =
      if VT.card = Fintype.card V then
        ([ET], some ET)
      else
        match F with
        | [] => ([], none)
        | e :: F_rest =>
          if e.2 ∈ VT then
            growAux edgeList (E.erase e) VT ET F_rest
          else
            let v := e.2
            let VT' := insert v VT
            let ET' := insert e ET
            let F_filtered := F_rest.filter fun a ↦ a.2 ≠ v
            let F_new := edgeList.filter fun a ↦ a ∈ E ∧ a.1 = v ∧ a.2 ∉ VT'
            let res₁ := growAux edgeList E VT' ET' (F_new ++ F_filtered)
            let E' := E.erase e
            let continueLoop :=
              match res₁.2 with
              | none => false
              | some L => hasNondescendantEdge E' L v
            if continueLoop then
              let res₂ := growAux edgeList E' VT ET F_rest
              (res₁.1 ++ res₂.1, res₂.2.or res₁.2)
            else
              res₁ := by
  rw [growAux.eq_def]
  simp only [dite_eq_ite]
  by_cases hcard : VT.card = Fintype.card V
  · simp only [hcard, ↓reduceIte]
  · simp only [hcard, ↓reduceIte]
    cases F with
    | nil => rfl
    | cons e F_rest =>
      dsimp only
      by_cases hv : e.2 ∈ VT
      · simp only [hv, ↓reduceIte]
      · simp only [hv, ↓reduceIte]
        cases hres : (growAux edgeList E (insert e.2 VT) (insert e ET)
            (List.filter (fun a ↦ decide (a ∈ E ∧ a.1 = e.2 ∧ a.2 ∉ insert e.2 VT))
                edgeList ++
              List.filter (fun a ↦ decide (a.2 ≠ e.2)) F_rest)).2 <;> simp

/-- Unfolding equation for `enumSpanningTreesOfList`. -/
lemma enumSpanningTreesOfList_def (D : Digraph V) [DecidableRel D.Adj]
    (edgeList : List (V × V)) (r : V) :
    enumSpanningTreesOfList D edgeList r =
      let E₀ : Finset (V × V) := Finset.univ.filter fun e ↦ D.Adj e.1 e.2
      let el : List (V × V) := edgeList.filter fun e ↦ e ∈ E₀
      let F₀ : List (V × V) := el.filter fun e ↦ e.1 = r ∧ e.2 ≠ r
      (growAux el E₀ {r} ∅ F₀).1 := by rfl

/-- Unfolding equation for `enumSpanningTrees`. -/
lemma enumSpanningTrees_def (D : Digraph V) (r : V) :
    enumSpanningTrees D r =
      by
        classical
        exact enumSpanningTreesOfList D Finset.univ.toList r := by rfl

end ComputableGabowMyers

end Papers.arxiv_2202_01772
