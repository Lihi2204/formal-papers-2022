module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rey Anaya, Alvaro Belmonte, Nathan Shank,
   Elise Sinani, Bryan Walker, "Generalized Bondage Number: The $k$-synchronous bondage number
   of a graph", arXiv:2208.07484, https://arxiv.org/abs/2208.07484. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_07484.Defs
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Bondage and $k$-Synchronous Bondage Numbers of Trees and Complete Graphs

Formalizes the bondage bounds for acyclic graphs and trees (including star and spider sharpness
constructions), Vizing's edge-count bound and extremal construction, and the $k$-synchronous
bondage number of complete graphs from Anaya, Belmonte, Shank, Sinani, and Walker, *Generalized
Bondage Number: The $k$-synchronous bondage number of a graph* (`arXiv:2208.07484`).

## Main declarations

- **Trees and acyclic graphs**: `bondageNumber_le_two_of_isAcyclic`,
  `bondageNumber_le_two_of_isTree`, `syncBondageNumber_bounds_of_isTree`,
  `syncBondageNumber_starGraph`, `syncBondageNumber_starGraph_fin` ($\mathrm{Sb}_k(S_k) = k$),
  `spiderTreeGraph`, `syncBondageNumber_spiderTreeGraph` ($\mathrm{Sb}_k(S^*_k) = 2k$).
- **Vizing's bound and extremal graphs**: `vizingBound`, `card_edgeFinset_le_vizingBound`,
  `IsMinEdgeCoverOn`, `IsMinEdgeCover`, `vizingExtremalGraph`,
  `vizingExtremalGraph_card_edgeFinset`, `vizingExtremalGraph_dominationNumber`.
- **Complete graphs**: `syncBondageNumber_top_fin`, `syncBondageNumber_top`.

## Source correspondence

- `KSynchronousBondage.tex`, Theorem 4.8 (`\label{BondageTrees}`, lines 325–327; Fink et al. 1990):
  `bondageNumber_le_two_of_isAcyclic`, `bondageNumber_le_two_of_isTree`.
- `KSynchronousBondage.tex`, Corollary 4.9 (`\label{\Sb{k}Trees}`, lines 332–338):
  `syncBondageNumber_bounds_of_isTree`, `syncBondageNumber_starGraph`,
  `syncBondageNumber_starGraph_fin`, `spiderTreeGraph`, `syncBondageNumber_spiderTreeGraph`.
- `KSynchronousBondage.tex`, Theorem 4.10 (`\label{Vizing}`, lines 350–352; Vizing 1965):
  `vizingBound`, `card_edgeFinset_le_vizingBound`, `IsMinEdgeCoverOn`, `IsMinEdgeCover`,
  `vizingExtremalGraph`, `vizingExtremalGraph_card_edgeFinset`,
  `vizingExtremalGraph_dominationNumber`.
- `KSynchronousBondage.tex`, Corollary 4.11 (`\label{\Sb{k}Complete}`, lines 357–367):
  `syncBondageNumber_top_fin`, `syncBondageNumber_top`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_07484

open SimpleGraph

variable {V W : Type*}

/-! ### 1. Bondage Number of Acyclic Graphs and Trees -/

/-- A finite simple graph $G$ satisfies $\gamma(G) + 1 \le |V|$ if and only if $G \neq \bot$. -/
theorem dominationNumber_add_one_le_card_iff_ne_bot [Fintype V] (G : SimpleGraph V) :
    G.dominationNumber + 1 ≤ Fintype.card V ↔ G ≠ ⊥ := by
  classical
  refine ⟨fun h hbot ↦ ?_, fun hne ↦ ?_⟩
  · subst hbot; rw [dominationNumber_bot_eq_card] at h; omega
  · have hadj : ∃ u v : V, G.Adj u v := by
      by_contra! hno; apply hne; ext u v; simp [hno u v]
    obtain ⟨u, v, huv⟩ := hadj
    have hdom : G.IsDominatingSet ((Finset.univ.erase u : Finset V) : Set V) := by
      intro w hw; have hwu : w = u := by simpa using hw
      subst hwu
      exact ⟨v, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨huv.ne.symm, Finset.mem_univ v⟩), huv⟩
    have hle := G.dominationNumber_le_of_isDominatingSet hdom
    have hcard : (Finset.univ.erase u : Finset V).card = Fintype.card V - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
    have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
    omega

/-- Every walk that is a simple path in a finite graph has length at most $|V|$. -/
lemma length_le_card_of_isPath [Fintype V] {G : SimpleGraph V} {u w : V} {p : G.Walk u w}
    (hp : p.IsPath) : p.length ≤ Fintype.card V := by
  have hlen : p.support.length ≤ Fintype.card V := hp.support_nodup.length_le_card
  rw [Walk.length_support] at hlen; omega

/-- If `Walk.cons huv q` is a simple path of maximum length in an acyclic graph $F$, then the start
vertex $u$ has unique neighbor $v$. -/
private lemma adj_start_iff_eq_of_max_isPath {F : SimpleGraph V} (hF : F.IsAcyclic) {u v w : V}
    (huv : F.Adj u v) (q : F.Walk v w) (hp : (Walk.cons huv q).IsPath)
    (hmax : ∀ (x y : V) (r : F.Walk x y), r.IsPath → r.length ≤ (Walk.cons huv q).length)
    (x : V) : F.Adj u x ↔ x = v := by
  refine ⟨fun hux ↦ ?_, fun h ↦ h ▸ huv⟩
  by_cases hx : x ∈ (Walk.cons huv q).support
  · exact (hF.eq_snd_of_adj_start hp hux hx).trans (Walk.snd_cons q huv)
  · exfalso
    have hle := hmax x w (Walk.cons hux.symm (Walk.cons huv q)) (hp.cons hx)
    simp only [Walk.length_cons] at hle; omega

/-- In any graph $F$, if $u$ and $v$ are adjacent (`F.Adj u v`) and there exists a vertex $z$ such
that every neighbor of $u$ is $v$ and every neighbor of $v$ is in $\{u, z\}$, then $b(F) \le 2$. -/
private lemma bondageNumber_le_two_of_leaf_and_two_neighbors [Fintype V] {F : SimpleGraph V}
    {u v : V} (huv : F.Adj u v) (z : V) (hu : ∀ x, F.Adj u x ↔ x = v)
    (hv : ∀ x, F.Adj v x → x = u ∨ x = z) : bondageNumber F ≤ 2 := by
  classical
  let E : Finset (Sym2 V) := ({s(u, v), s(v, z)} : Finset (Sym2 V)).filter (· ∈ F.edgeSet)
  have hEsub : (E : Set (Sym2 V)) ⊆ F.edgeSet :=
    fun _ he ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp he)).2
  have hEcard : E.card ≤ 2 := (Finset.card_filter_le _ _).trans Finset.card_le_two
  let F' := F.deleteEdges (E : Set (Sym2 V))
  have hu_iso : ∀ x, ¬ F'.Adj u x := by
    intro x hux; rw [deleteEdges_adj] at hux
    have hxv : x = v := (hu x).mp hux.1; subst hxv
    exact hux.2 (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hux.1⟩))
  have hv_iso : ∀ x, ¬ F'.Adj v x := by
    intro x hvx; rw [deleteEdges_adj] at hvx
    rcases hv x hvx.1 with rfl | rfl
    · apply hvx.2; rw [Sym2.eq_swap]
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hvx.1.symm⟩)
    · exact hvx.2 (Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hvx.1⟩))
  obtain ⟨D', hD', hD'card⟩ := F'.exists_isDominatingSet_card_eq_dominationNumber
  have huD' : u ∈ D' := by
    by_contra hu'; obtain ⟨x, _, hux⟩ := hD' u (by simpa using hu'); exact hu_iso x hux
  have hvD' : v ∈ D' := by
    by_contra hv'; obtain ⟨x, _, hvx⟩ := hD' v (by simpa using hv'); exact hv_iso x hvx
  let D : Finset V := D'.erase u
  have hvD : v ∈ D := Finset.mem_erase.mpr ⟨huv.ne.symm, hvD'⟩
  have hDdom : F.IsDominatingSet (D : Set V) := by
    intro w hw
    by_cases hwu : w = u
    · subst hwu; exact ⟨v, Finset.mem_coe.mpr hvD, huv⟩
    · have hwD' : w ∉ (D' : Set V) :=
        fun hw' ↦ hw (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hwu, hw'⟩))
      obtain ⟨y, hyD', hwy⟩ := hD' w hwD'
      have hyu : y ≠ u := fun h ↦ hu_iso w (h ▸ hwy.symm)
      exact ⟨y, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hyu, hyD'⟩), hwy.1⟩
  have hdom_le : F.dominationNumber ≤ D.card := F.dominationNumber_le_of_isDominatingSet hDdom
  have hDcard : D.card + 1 = (F.deleteEdges (E : Set (Sym2 V))).dominationNumber := by
    rw [← hD'card]; exact Finset.card_erase_add_one huD'
  exact (bondageNumber_le_of_isBondageSet ((isBondageSet_iff F E).mpr ⟨hEsub, by omega⟩)).trans
    hEcard

/-- In any graph $F$, if $v$ has two distinct degree-$1$ neighbors $u \neq u'$, then
$b(F) = 1 \le 2$. -/
private lemma bondageNumber_le_two_of_two_leaves [Fintype V] {F : SimpleGraph V}
    {u u' v : V} (huu' : u ≠ u') (huv : F.Adj u v) (hu'v : F.Adj u' v)
    (hu : ∀ x, F.Adj u x ↔ x = v) (hu' : ∀ x, F.Adj u' x ↔ x = v) :
    bondageNumber F ≤ 2 := by
  classical
  let E : Finset (Sym2 V) := {s(u, v)}
  have hEsub : (E : Set (Sym2 V)) ⊆ F.edgeSet := by simp [E, Set.singleton_subset_iff, huv]
  let F' := F.deleteEdges (E : Set (Sym2 V))
  have hu_iso : ∀ x, ¬ F'.Adj u x := by
    intro x hux; rw [deleteEdges_adj] at hux
    have hxv : x = v := (hu x).mp hux.1; subst hxv; exact hux.2 (by simp [E])
  have hu'_adj : ∀ x, F'.Adj u' x ↔ x = v := by
    intro x; rw [deleteEdges_adj, hu' x]
    refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩; subst h
    simp only [E, Finset.coe_singleton, Set.mem_singleton_iff, Sym2.eq_iff, not_or]
    exact ⟨fun h ↦ huu' h.1.symm, fun h ↦ hu'v.ne h.1⟩
  obtain ⟨D', hD', hD'card⟩ := F'.exists_isDominatingSet_card_eq_dominationNumber
  have huD' : u ∈ D' := by
    by_contra hu_not; obtain ⟨x, _, hux⟩ := hD' u (by simpa using hu_not); exact hu_iso x hux
  have hu'vD' : u' ∈ D' ∨ v ∈ D' := by
    by_contra! hnot; obtain ⟨x, hxD', hu'x⟩ := hD' u' (by simpa using hnot.1)
    have hxv : x = v := (hu'_adj x).mp hu'x; subst hxv; exact hnot.2 hxD'
  let D : Finset V := insert v ((D'.erase u).erase u')
  have hvD : v ∈ D := Finset.mem_insert_self v _
  have hDdom : F.IsDominatingSet (D : Set V) := by
    intro w hw
    by_cases hwu : w = u
    · subst hwu; exact ⟨v, Finset.mem_coe.mpr hvD, huv⟩
    · by_cases hwu' : w = u'
      · subst hwu'; exact ⟨v, Finset.mem_coe.mpr hvD, hu'v⟩
      · have hwv : w ≠ v := fun h ↦ hw (Finset.mem_coe.mpr (h ▸ hvD))
        have hwD' : w ∉ (D' : Set V) := fun hw' ↦ hw (Finset.mem_coe.mpr (Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨hwu', Finset.mem_erase.mpr ⟨hwu, hw'⟩⟩)))
        obtain ⟨y, hyD', hwy⟩ := hD' w hwD'
        have hyu : y ≠ u := fun h ↦ hu_iso w (h ▸ hwy.symm)
        have hyu' : y ≠ u' := fun h ↦ hwv ((hu'_adj w).mp (h ▸ hwy.symm))
        exact ⟨y, Finset.mem_coe.mpr (Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨hyu', Finset.mem_erase.mpr ⟨hyu, hyD'⟩⟩)), hwy.1⟩
  have hDcard : D.card < (F.deleteEdges (E : Set (Sym2 V))).dominationNumber := by
    rw [← hD'card]
    by_cases hvD' : v ∈ D'
    · have hsub : D ⊆ D'.erase u := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.mem_erase.mpr ⟨huv.ne.symm, hvD'⟩
        · exact Finset.erase_subset _ _ hx'
      have hle := Finset.card_le_card hsub
      have hlt : (D'.erase u).card < D'.card := Finset.card_erase_lt_of_mem huD'
      omega
    · have hu'D' : u' ∈ D' := hu'vD'.resolve_right hvD'
      have hu'er : u' ∈ D'.erase u := Finset.mem_erase.mpr ⟨huu'.symm, hu'D'⟩
      have hcard1 := Finset.card_erase_add_one huD'
      have hcard2 := Finset.card_erase_add_one hu'er
      have hle : D.card ≤ ((D'.erase u).erase u').card + 1 :=
        Finset.card_insert_le v ((D'.erase u).erase u')
      omega
  have hdom_le : F.dominationNumber ≤ D.card := F.dominationNumber_le_of_isDominatingSet hDdom
  have hle1 := bondageNumber_le_of_isBondageSet ((isBondageSet_iff F E).mpr ⟨hEsub, by omega⟩)
  simp only [E, Finset.card_singleton] at hle1; omega

/-- For any finite acyclic graph $F$ with $\gamma(F) + 1 \le |V|$ (equivalently $F \neq \bot$),
$b(F) \le 2$. -/
theorem bondageNumber_le_two_of_isAcyclic [Fintype V] {F : SimpleGraph V} (hF : F.IsAcyclic)
    (h : F.dominationNumber + 1 ≤ Fintype.card V) : bondageNumber F ≤ 2 := by
  have hne : F ≠ ⊥ := (dominationNumber_add_one_le_card_iff_ne_bot F).mp h
  have hadj : ∃ u₀ v₀ : V, F.Adj u₀ v₀ := by
    by_contra! hno; apply hne; ext u v; simp [hno u v]
  obtain ⟨u₀, v₀, huv₀⟩ := hadj
  let P : Set ℕ := {m : ℕ | ∃ (u w : V) (p : F.Walk u w), p.IsPath ∧ p.length = m}
  have hPne : P.Nonempty := ⟨1, u₀, v₀, huv₀.toWalk, huv₀.isPath_toWalk, rfl⟩
  have hPbdd : BddAbove P :=
    ⟨Fintype.card V, fun m ⟨_, _, _, hp, hm⟩ ↦ hm ▸ length_le_card_of_isPath hp⟩
  have hm_mem : sSup P ∈ P := Nat.sSup_mem hPne hPbdd
  have h1_le : 1 ≤ sSup P := le_csSup hPbdd ⟨u₀, v₀, huv₀.toWalk, huv₀.isPath_toWalk, rfl⟩
  obtain ⟨u, w, p, hp, hlen⟩ := hm_mem
  have hmax : ∀ (x y : V) (r : F.Walk x y), r.IsPath → r.length ≤ p.length :=
    fun x y r hr ↦ hlen ▸ le_csSup hPbdd ⟨x, y, r, hr, rfl⟩
  cases p with
  | nil => simp only [Walk.length_nil] at hlen; omega
  | @cons _ v _ huv q =>
    have hq : q.IsPath := hp.of_cons
    have hu := adj_start_iff_eq_of_max_isPath hF huv q hp hmax
    by_cases hex : ∃ u' : V, F.Adj v u' ∧ u' ≠ u ∧ u' ∉ q.support
    · obtain ⟨u', hvu', hu'u, hu'q⟩ := hex
      have hp' : (Walk.cons hvu'.symm q).IsPath := hq.cons hu'q
      have hmax' : ∀ (x y : V) (r : F.Walk x y), r.IsPath →
          r.length ≤ (Walk.cons hvu'.symm q).length :=
        fun x y r hr ↦ by simpa using hmax x y r hr
      have hu' := adj_start_iff_eq_of_max_isPath hF hvu'.symm q hp' hmax'
      exact bondageNumber_le_two_of_two_leaves hu'u.symm huv hvu'.symm hu hu'
    · push Not at hex
      refine bondageNumber_le_two_of_leaf_and_two_neighbors huv q.snd hu fun x hvx ↦ ?_
      by_cases hxq : x ∈ q.support
      · exact Or.inr (hF.eq_snd_of_adj_start hq hvx hxq)
      · by_contra! hne'; exact hxq (hex x hvx hne'.1)

/-- Every nontrivial finite tree $T$ satisfies $\gamma(T) + 1 \le |V|$. -/
theorem dominationNumber_add_one_le_card_of_isTree [Fintype V] [Nontrivial V]
    {T : SimpleGraph V} (hT : T.IsTree) : T.dominationNumber + 1 ≤ Fintype.card V := by
  rw [dominationNumber_add_one_le_card_iff_ne_bot]
  intro hbot; obtain ⟨u, v, huv⟩ := exists_pair_ne V; obtain ⟨p⟩ := hT.connected u v
  cases p with
  | nil => exact huv rfl
  | @cons _ w _ hadj _ => rw [hbot] at hadj; exact (bot_adj u w).mp hadj

/-- If $T$ is a nontrivial finite tree, then its bondage number satisfies $b(T) \le 2$. -/
theorem bondageNumber_le_two_of_isTree [Fintype V] [Nontrivial V] {T : SimpleGraph V}
    (hT : T.IsTree) : bondageNumber T ≤ 2 :=
  bondageNumber_le_two_of_isAcyclic hT.isAcyclic (dominationNumber_add_one_le_card_of_isTree hT)

/-! ### 2. $k$-Synchronous Bondage Bounds for Trees and Sharpness Witnesses -/

/-- By iterating `bondageNumber_le_two_of_isAcyclic` $k$ times, any finite acyclic graph $F$
satisfying $\gamma(F) + k \le |V|$ has $\mathrm{Sb}_k(F) \le 2k$. -/
theorem syncBondageNumber_le_two_mul_of_isAcyclic [Fintype V] (k : ℕ) :
    ∀ {F : SimpleGraph V}, F.IsAcyclic → F.dominationNumber + k ≤ Fintype.card V →
      syncBondageNumber F k ≤ 2 * k := by
  induction k with
  | zero =>
    intro F _ _
    have h0 : IsKSyncBondageSet F 0 ∅ := (isKSyncBondageSet_iff F 0 ∅).mpr ⟨by simp, by simp⟩
    exact (syncBondageNumber_le_of_isKSyncBondageSet h0).trans (by simp)
  | succ k ih =>
    intro F hF hk; classical
    have h1 : F.dominationNumber + 1 ≤ Fintype.card V := by omega
    have hb : bondageNumber F ≤ 2 := bondageNumber_le_two_of_isAcyclic hF h1
    obtain ⟨E₁, hE₁, hE₁card⟩ := exists_isMinBondageSet F h1
    have hE₁sub : (E₁ : Set (Sym2 V)) ⊆ F.edgeSet :=
      ((isBondageSet_iff F E₁).mp ((isMinBondageSet_iff F E₁).mp hE₁).1).1
    have hE₁dom := hE₁.dominationNumber_deleteEdges_eq
    have hF₁ : (F.deleteEdges (E₁ : Set (Sym2 V))).IsAcyclic := hF.anti (F.deleteEdges_le _)
    have hk₁ : (F.deleteEdges (E₁ : Set (Sym2 V))).dominationNumber + k ≤ Fintype.card V := by omega
    have ih₁ := ih hF₁ hk₁
    obtain ⟨E₂, hE₂, hE₂card⟩ := exists_isMinKSyncBondageSet (F.deleteEdges (E₁ : Set (Sym2 V))) hk₁
    rcases (isKSyncBondageSet_iff _ k E₂).mp ((isMinKSyncBondageSet_iff _ k E₂).mp hE₂).1 with
      ⟨hE₂sub, hE₂dom⟩
    let E : Finset (Sym2 V) := E₁ ∪ E₂
    have hEsub : (E : Set (Sym2 V)) ⊆ F.edgeSet := by
      rw [Finset.coe_union]
      exact Set.union_subset hE₁sub (hE₂sub.trans (edgeSet_mono (F.deleteEdges_le _)))
    have hEdom : (F.deleteEdges (E : Set (Sym2 V))).dominationNumber =
        F.dominationNumber + (k + 1) := by
      rw [Finset.coe_union, ← deleteEdges_deleteEdges, hE₂dom, hE₁dom]; omega
    have hE := (isKSyncBondageSet_iff F (k + 1) E).mpr ⟨hEsub, hEdom⟩
    have hle := (syncBondageNumber_le_of_isKSyncBondageSet hE).trans (Finset.card_union_le E₁ E₂)
    omega

/-- Bounds $k \le \mathrm{Sb}_k(F) \le 2k$ for any finite acyclic graph $F$ satisfying
$\gamma(F) + k \le |V|$. -/
theorem syncBondageNumber_bounds_of_isAcyclic [Fintype V] {F : SimpleGraph V}
    (hF : F.IsAcyclic) {k : ℕ} (hk : F.dominationNumber + k ≤ Fintype.card V) :
    k ≤ syncBondageNumber F k ∧ syncBondageNumber F k ≤ 2 * k :=
  ⟨le_syncBondageNumber F hk, syncBondageNumber_le_two_mul_of_isAcyclic k hF hk⟩

/-- For any finite tree $T$ satisfying $\gamma(T) + k \le |V|$,
$k \le \mathrm{Sb}_k(T) \le 2k$. -/
theorem syncBondageNumber_bounds_of_isTree [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {k : ℕ} (hk : T.dominationNumber + k ≤ Fintype.card V) :
    k ≤ syncBondageNumber T k ∧ syncBondageNumber T k ≤ 2 * k :=
  syncBondageNumber_bounds_of_isAcyclic hT.isAcyclic hk

/-- A finite star graph `SimpleGraph.starGraph r` has `Fintype.card V - 1` edges. -/
theorem starGraph_card_edgeFinset [Fintype V] [DecidableEq V] (r : V) :
    (starGraph r).edgeFinset.card = Fintype.card V - 1 := by
  have h2 := ((isTree_iff_connected_and_card (G := starGraph r)).mp (isTree_starGraph r)).2
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← Set.toFinset_card] at h2
  change (starGraph r).edgeFinset.card + 1 = Fintype.card V at h2
  omega

/-- The domination number of any finite star graph `SimpleGraph.starGraph r` is $1$. -/
theorem starGraph_dominationNumber [Fintype V] (r : V) :
    (starGraph r).dominationNumber = 1 := by
  have : Nonempty V := ⟨r⟩
  refine le_antisymm ?_ (starGraph r).one_le_dominationNumber_of_nonempty
  have hdom : (starGraph r).IsDominatingSet (({r} : Finset V) : Set V) := by
    intro v hv
    exact ⟨r, by simp, starGraph_center_adj' (Ne.symm (by simpa using hv))⟩
  exact ((starGraph r).dominationNumber_le_of_isDominatingSet hdom).trans (by simp)

/-- Any finite star tree `SimpleGraph.starGraph r` with `k = Fintype.card V - 1` edges satisfies
$\mathrm{Sb}_k(S_k) = k$, attaining the lower bound $k \le \mathrm{Sb}_k(T)$. -/
theorem syncBondageNumber_starGraph [Fintype V] (r : V) :
    syncBondageNumber (starGraph r) (Fintype.card V - 1) = Fintype.card V - 1 := by
  classical
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
  have hk : (starGraph r).dominationNumber + (Fintype.card V - 1) ≤ Fintype.card V := by
    rw [starGraph_dominationNumber]; omega
  refine le_antisymm ?_ (le_syncBondageNumber (starGraph r) hk)
  have hE : IsKSyncBondageSet (starGraph r) (Fintype.card V - 1) (starGraph r).edgeFinset := by
    rw [isKSyncBondageSet_iff]
    refine ⟨by simp, ?_⟩
    rw [coe_edgeFinset, deleteEdges_edgeSet_eq_bot, dominationNumber_bot_eq_card,
      starGraph_dominationNumber]
    omega
  exact (syncBondageNumber_le_of_isKSyncBondageSet hE).trans_eq (starGraph_card_edgeFinset r)

/-- Specialization of `syncBondageNumber_starGraph` to the star tree $S_k$ on `Fin (k + 1)` with
$k$ edges: $\mathrm{Sb}_k(S_k) = k$. -/
theorem syncBondageNumber_starGraph_fin (k : ℕ) :
    syncBondageNumber (starGraph (0 : Fin (k + 1))) k = k := by
  simpa using syncBondageNumber_starGraph (0 : Fin (k + 1))

/-- Parent map on the special spider tree $S^*_k$ on $2k + 2$ vertices `Fin (2 * k + 2)`:
each leaf `2 * i + 3` ($0 \le i < k$) has parent `2 * i + 2`, while vertex `1` and each even child
`2 * i + 2` ($0 \le i < k$) have parent `0`. -/
def spiderParent (k : ℕ) (v : Fin (2 * k + 2)) : Fin (2 * k + 2) :=
  ⟨if v.val % 2 = 1 ∧ 3 ≤ v.val then v.val - 1 else 0, by split_ifs <;> omega⟩

lemma spiderParent_lt {k : ℕ} {v : Fin (2 * k + 2)} (hv : v ≠ 0) :
    (spiderParent k v).val < v.val := by
  have hvpos : 0 < v.val := Nat.pos_of_ne_zero fun h ↦ hv (Fin.ext h)
  dsimp [spiderParent]; split_ifs with h <;> omega

lemma spiderParent_mod_two (k : ℕ) (v : Fin (2 * k + 2)) :
    (spiderParent k v).val % 2 = 0 := by
  dsimp [spiderParent]; split_ifs with h <;> omega

lemma spiderParent_eq_zero_of_even {k : ℕ} {v : Fin (2 * k + 2)} (hv : v.val % 2 = 0) :
    spiderParent k v = 0 := by
  apply Fin.ext; dsimp [spiderParent]; split_ifs with h <;> omega

lemma spiderParent_inj_of_odd {k : ℕ} {u v : Fin (2 * k + 2)} (hu : u.val % 2 = 1)
    (hv : v.val % 2 = 1) (h : spiderParent k u = spiderParent k v) : u = v := by
  have hval : (spiderParent k u).val = (spiderParent k v).val := congrArg Fin.val h
  dsimp [spiderParent] at hval; split_ifs at hval with h1 h2 h2 <;> apply Fin.ext <;> omega

/-- The special spider tree $S^*_k$ on $2k + 2$ vertices, where root `0` has $k$ children
`2, 4, ..., 2k` of degree $2$ (each with leaf child `2i + 3`) and one child `1` of degree $1$. -/
def spiderTreeGraph (k : ℕ) : SimpleGraph (Fin (2 * k + 2)) where
  Adj u v := (v ≠ 0 ∧ u = spiderParent k v) ∨ (u ≠ 0 ∧ v = spiderParent k u)
  symm := ⟨fun _ _ h ↦ h.elim Or.inr Or.inl⟩
  loopless := ⟨fun v h ↦ by
    rcases h with ⟨hv, heq⟩ | ⟨hv, heq⟩ <;>
    · have hlt := spiderParent_lt hv; rw [← heq] at hlt; exact Nat.lt_irrefl _ hlt⟩

@[simp]
lemma spiderTreeGraph_adj (k : ℕ) (u v : Fin (2 * k + 2)) :
    (spiderTreeGraph k).Adj u v ↔
      (v ≠ 0 ∧ u = spiderParent k v) ∨ (u ≠ 0 ∧ v = spiderParent k u) := Iff.rfl

instance instDecidableRelSpiderTreeGraphAdj (k : ℕ) : DecidableRel (spiderTreeGraph k).Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable ((v ≠ 0 ∧ u = spiderParent k v) ∨ (u ≠ 0 ∧ v = spiderParent k u)))

/-- The special spider graph $S^*_k$ is connected. -/
theorem spiderTreeGraph_connected (k : ℕ) : (spiderTreeGraph k).Connected where
  preconnected u v := by
    have h0 : ∀ w : Fin (2 * k + 2), (spiderTreeGraph k).Reachable 0 w := fun w ↦ by
      by_cases hw : w = 0
      · subst hw; exact Reachable.refl 0
      · have hadj1 := (spiderTreeGraph_adj k _ w).mpr (Or.inl ⟨hw, rfl⟩)
        by_cases hp : spiderParent k w = 0
        · rw [hp] at hadj1; exact hadj1.reachable
        · have hadj2 := (spiderTreeGraph_adj k _ _).mpr (Or.inl ⟨hp, rfl⟩)
          have hpp := spiderParent_eq_zero_of_even (spiderParent_mod_two k w)
          rw [hpp] at hadj2; exact hadj2.reachable.trans hadj1.reachable
    exact (h0 u).symm.trans (h0 v)

/-- The special spider graph $S^*_k$ has $2k + 1$ edges. -/
theorem spiderTreeGraph_card_edgeFinset (k : ℕ) :
    (spiderTreeGraph k).edgeFinset.card = 2 * k + 1 := by
  let S : Finset (Fin (2 * k + 2)) := Finset.univ.erase 0
  have hS : S.card = 2 * k + 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin (2 * k + 2))), Finset.card_univ,
      Fintype.card_fin]; omega
  rw [← hS]
  refine (Finset.card_bij (fun (v : Fin (2 * k + 2)) (_ : v ∈ S) ↦ s(spiderParent k v, v))
    (fun v hv ↦ ?_) (fun v₁ hv₁ v₂ hv₂ h ↦ ?_) (fun e he ↦ ?_)).symm
  · rw [mem_edgeFinset, mem_edgeSet, spiderTreeGraph_adj]
    exact Or.inl ⟨(Finset.mem_erase.mp hv).1, rfl⟩
  · have hlt₁ := spiderParent_lt (Finset.mem_erase.mp hv₁).1
    have hlt₂ := spiderParent_lt (Finset.mem_erase.mp hv₂).1
    rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, h2⟩
    · exact h2
    · exfalso; rw [h1] at hlt₁; rw [← h2] at hlt₂; omega
  · rw [mem_edgeFinset] at he; induction e with | h u v =>
    rw [mem_edgeSet] at he
    rcases (spiderTreeGraph_adj k u v).mp he with ⟨hv0, rfl⟩ | ⟨hu0, rfl⟩
    · exact ⟨v, Finset.mem_erase.mpr ⟨hv0, Finset.mem_univ v⟩, rfl⟩
    · exact ⟨u, Finset.mem_erase.mpr ⟨hu0, Finset.mem_univ u⟩, Sym2.eq_swap⟩

/-- The special spider graph $S^*_k$ is a tree. -/
theorem spiderTreeGraph_isTree (k : ℕ) : (spiderTreeGraph k).IsTree := by
  rw [isTree_iff_connected_and_card]; refine ⟨spiderTreeGraph_connected k, ?_⟩
  rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
  change (spiderTreeGraph k).edgeFinset.card + 1 = Nat.card (Fin (2 * k + 2))
  rw [spiderTreeGraph_card_edgeFinset, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- For any odd vertex $v$ (`v.val % 2 = 1`) in $S^*_k$, its unique neighbor is
`spiderParent k v`. -/
lemma spiderTreeGraph_adj_of_odd {k : ℕ} {v w : Fin (2 * k + 2)} (hv : v.val % 2 = 1) :
    (spiderTreeGraph k).Adj v w ↔ w = spiderParent k v := by
  rw [spiderTreeGraph_adj]
  have hv0 : v ≠ 0 := fun h ↦ by simp [h] at hv
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inr ⟨hv0, h⟩⟩
  rcases h with ⟨_, heq⟩ | ⟨_, heq⟩
  · exfalso; have hmod := spiderParent_mod_two k w; rw [← heq] at hmod; omega
  · exact heq

/-- The domination number of the special spider tree $S^*_k$ is $k + 1$. -/
@[simp]
theorem spiderTreeGraph_dominationNumber (k : ℕ) :
    (spiderTreeGraph k).dominationNumber = k + 1 := by
  let Deven := Finset.univ.filter (fun v : Fin (2 * k + 2) ↦ v.val % 2 = 0)
  let Lodd := Finset.univ.filter (fun v : Fin (2 * k + 2) ↦ v.val % 2 = 1)
  have hcard : (Finset.univ : Finset (Fin (k + 1))).card = k + 1 := by simp
  have hDeven_card : Deven.card = k + 1 := by
    rw [← hcard]
    refine (Finset.card_bij
      (fun (i : Fin (k + 1)) (_ : i ∈ Finset.univ) ↦ (⟨2 * i.val, by omega⟩ : Fin (2 * k + 2)))
      (fun i _ ↦ ?_) (fun i₁ _ i₂ _ h ↦ ?_) (fun v hv ↦ ?_)).symm
    · simp only [Deven, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · have h' : 2 * i₁.val = 2 * i₂.val := Fin.mk.inj h; exact Fin.ext (by omega)
    · have hv' : v.val % 2 = 0 := (Finset.mem_filter.mp hv).2
      exact ⟨⟨v.val / 2, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
  have hLodd_card : Lodd.card = k + 1 := by
    rw [← hcard]
    refine (Finset.card_bij
      (fun (i : Fin (k + 1)) (_ : i ∈ Finset.univ) ↦ (⟨2 * i.val + 1, by omega⟩ : Fin (2 * k + 2)))
      (fun i _ ↦ ?_) (fun i₁ _ i₂ _ h ↦ ?_) (fun v hv ↦ ?_)).symm
    · simp only [Lodd, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · have h' : 2 * i₁.val + 1 = 2 * i₂.val + 1 := Fin.mk.inj h; exact Fin.ext (by omega)
    · have hv' : v.val % 2 = 1 := (Finset.mem_filter.mp hv).2
      exact ⟨⟨v.val / 2, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
  have hDeven_dom : (spiderTreeGraph k).IsDominatingSet (Deven : Set (Fin (2 * k + 2))) := by
    intro v hv
    have hv_odd : v.val % 2 = 1 := by
      have hnot : v.val % 2 ≠ 0 := by simpa [Deven] using hv
      omega
    refine ⟨spiderParent k v, ?_, (spiderTreeGraph_adj_of_odd hv_odd).mpr rfl⟩
    simp [Deven, spiderParent_mod_two]
  have hLodd_disj :
      (Lodd : Set (Fin (2 * k + 2))).PairwiseDisjoint (spiderTreeGraph k).closedNeighborSet := by
    intro v₁ hv₁ v₂ hv₂ hne; rw [Function.onFun, Set.disjoint_left]; intro w hw₁ hw₂
    have hod₁ : v₁.val % 2 = 1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hv₁)).2
    have hod₂ : v₂.val % 2 = 1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hv₂)).2
    rw [mem_closedNeighborSet, spiderTreeGraph_adj_of_odd hod₁] at hw₁
    rw [mem_closedNeighborSet, spiderTreeGraph_adj_of_odd hod₂] at hw₂
    have hp₁ := spiderParent_mod_two k v₁
    have hp₂ := spiderParent_mod_two k v₂
    rcases hw₁ with rfl | rfl <;> rcases hw₂ with h | h
    · exact hne h
    · rw [h] at hod₁; omega
    · rw [h] at hp₁; omega
    · exact hne (spiderParent_inj_of_odd hod₁ hod₂ h)
  refine le_antisymm ?_ ?_
  · exact ((spiderTreeGraph k).dominationNumber_le_of_isDominatingSet hDeven_dom).trans_eq
      hDeven_card
  · rw [← hLodd_card]
    exact card_le_dominationNumber_of_pairwiseDisjoint_closedNeighborSet hLodd_disj

/-- If a graph $G$ has two edges $s(u_1, v_1)$ and $s(u_2, v_2)$ with $u_2 \notin \{u_1, v_1\}$,
then $\gamma(G) + 2 \le |V|$. -/
private lemma dominationNumber_add_two_le_card_of_adj_of_not_mem [Fintype V] {G : SimpleGraph V}
    {u₁ v₁ u₂ v₂ : V} (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂) (hu₂u₁ : u₂ ≠ u₁)
    (hu₂v₁ : u₂ ≠ v₁) : G.dominationNumber + 2 ≤ Fintype.card V := by
  classical
  have hcard_ge : 3 ≤ Fintype.card V := by
    have hle := Finset.card_le_card (Finset.subset_univ ({u₁, v₁, u₂} : Finset V))
    rw [Finset.card_insert_of_notMem, Finset.card_pair hu₂v₁.symm, Finset.card_univ] at hle
    · omega
    · simp [h₁.ne, hu₂u₁.symm]
  by_cases hu₁v₂ : u₁ = v₂
  · subst hu₁v₂
    let D : Finset V := (Finset.univ.erase v₁).erase u₂
    have hu₁D : u₁ ∈ D :=
      Finset.mem_erase.mpr ⟨hu₂u₁.symm, Finset.mem_erase.mpr ⟨h₁.ne, Finset.mem_univ u₁⟩⟩
    have hDdom : G.IsDominatingSet (D : Set V) := by
      intro w hw; by_cases hwv₁ : w = v₁
      · subst hwv₁; exact ⟨u₁, Finset.mem_coe.mpr hu₁D, h₁.symm⟩
      · have hwu₂ : w = u₂ := by
          by_contra hwu₂; exact hw (Finset.mem_coe.mpr (Finset.mem_erase.mpr
            ⟨hwu₂, Finset.mem_erase.mpr ⟨hwv₁, Finset.mem_univ w⟩⟩))
        subst hwu₂; exact ⟨u₁, Finset.mem_coe.mpr hu₁D, h₂⟩
    have hle := G.dominationNumber_le_of_isDominatingSet hDdom
    have hcard : D.card = Fintype.card V - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hu₂v₁, Finset.mem_univ u₂⟩),
        Finset.card_erase_of_mem (Finset.mem_univ v₁), Finset.card_univ]; omega
    omega
  · let D : Finset V := (Finset.univ.erase u₁).erase u₂
    have hv₁D : v₁ ∈ D :=
      Finset.mem_erase.mpr ⟨hu₂v₁.symm, Finset.mem_erase.mpr ⟨h₁.ne.symm, Finset.mem_univ v₁⟩⟩
    have hv₂D : v₂ ∈ D :=
      Finset.mem_erase.mpr ⟨h₂.ne.symm, Finset.mem_erase.mpr ⟨Ne.symm hu₁v₂, Finset.mem_univ v₂⟩⟩
    have hDdom : G.IsDominatingSet (D : Set V) := by
      intro w hw; by_cases hwu₁ : w = u₁
      · subst hwu₁; exact ⟨v₁, Finset.mem_coe.mpr hv₁D, h₁⟩
      · have hwu₂ : w = u₂ := by
          by_contra hwu₂; exact hw (Finset.mem_coe.mpr (Finset.mem_erase.mpr
            ⟨hwu₂, Finset.mem_erase.mpr ⟨hwu₁, Finset.mem_univ w⟩⟩))
        subst hwu₂; exact ⟨v₂, Finset.mem_coe.mpr hv₂D, h₂⟩
    have hle := G.dominationNumber_le_of_isDominatingSet hDdom
    have hcard : D.card = Fintype.card V - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hu₂u₁, Finset.mem_univ u₂⟩),
        Finset.card_erase_of_mem (Finset.mem_univ u₁), Finset.card_univ]; omega
    omega

/-- Any finite simple graph of order $n$ with domination number $n - 1$ has at most $1$ edge. -/
theorem card_edgeFinset_le_one_of_dominationNumber_add_one_eq_card [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : G.dominationNumber + 1 = Fintype.card V) :
    G.edgeFinset.card ≤ 1 := by
  by_contra! hlt
  obtain ⟨e₁, e₂, he₁, he₂, hne⟩ := Finset.one_lt_card_iff.mp hlt
  rw [mem_edgeFinset] at he₁ he₂
  induction e₁ with | h u₁ v₁ =>
  induction e₂ with | h u₂ v₂ =>
  rw [mem_edgeSet] at he₁ he₂
  have hnot : ¬ (u₂ ∈ ({u₁, v₁} : Set V) ∧ v₂ ∈ ({u₁, v₁} : Set V)) := by
    rintro ⟨hu₂, hv₂⟩; apply hne; rw [Sym2.eq_iff]
    rcases hu₂ with rfl | rfl <;> rcases hv₂ with rfl | rfl
    · exact False.elim (he₂.ne rfl)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact False.elim (he₂.ne rfl)
  by_cases hu₂ : u₂ ∈ ({u₁, v₁} : Set V)
  · have hv₂ : v₂ ∉ ({u₁, v₁} : Set V) := fun hv₂ ↦ hnot ⟨hu₂, hv₂⟩
    have h2 := dominationNumber_add_two_le_card_of_adj_of_not_mem he₁ he₂.symm
      (fun h' ↦ hv₂ (Or.inl h')) (fun h' ↦ hv₂ (Or.inr h'))
    omega
  · have h2 := dominationNumber_add_two_le_card_of_adj_of_not_mem he₁ he₂
      (fun h' ↦ hu₂ (Or.inl h')) (fun h' ↦ hu₂ (Or.inr h'))
    omega

/-- The special spider tree $S^*_k$ satisfies $\mathrm{Sb}_k(S^*_k) = 2k$, attaining the upper
bound $\mathrm{Sb}_k(T) \le 2k$. -/
theorem syncBondageNumber_spiderTreeGraph (k : ℕ) :
    syncBondageNumber (spiderTreeGraph k) k = 2 * k := by
  classical
  have hk : (spiderTreeGraph k).dominationNumber + k ≤ Fintype.card (Fin (2 * k + 2)) := by
    rw [spiderTreeGraph_dominationNumber, Fintype.card_fin]; omega
  refine le_antisymm ((syncBondageNumber_bounds_of_isTree (spiderTreeGraph_isTree k) hk).2) ?_
  obtain ⟨E, hE, hEcard⟩ := exists_isMinKSyncBondageSet (spiderTreeGraph k) hk
  rcases (isKSyncBondageSet_iff _ k E).mp ((isMinKSyncBondageSet_iff _ k E).mp hE).1 with
    ⟨hEsub, hEdom⟩
  have hEsub_fin : E ⊆ (spiderTreeGraph k).edgeFinset := fun e he ↦ mem_edgeFinset.mpr (hEsub he)
  have hdel_dom :
      ((spiderTreeGraph k).deleteEdges (E : Set (Sym2 (Fin (2 * k + 2))))).dominationNumber + 1 =
        Fintype.card (Fin (2 * k + 2)) := by
    rw [hEdom, spiderTreeGraph_dominationNumber, Fintype.card_fin]; omega
  have hdel_edges :
      ((spiderTreeGraph k).deleteEdges (E : Set (Sym2 (Fin (2 * k + 2))))).edgeFinset.card ≤ 1 :=
    card_edgeFinset_le_one_of_dominationNumber_add_one_eq_card _ hdel_dom
  have hdel_eq :
      ((spiderTreeGraph k).deleteEdges (E : Set (Sym2 (Fin (2 * k + 2))))).edgeFinset =
        (spiderTreeGraph k).edgeFinset \ E := by ext e; simp [mem_edgeFinset]
  rw [hdel_eq, Finset.card_sdiff_of_subset hEsub_fin, spiderTreeGraph_card_edgeFinset]
    at hdel_edges
  omega

/-! ### 3. Vizing's Edge-Count Bound and Complete Graphs -/

/-- Vizing's upper bound $\lfloor (n - d)(n - d + 2) / 2 \rfloor$ on the number of edges of a
simple graph of order $n$ and domination number $d$. -/
def vizingBound (n d : ℕ) : ℕ := (n - d) * (n - d + 2) / 2

lemma vizingBound_def (n d : ℕ) : vizingBound n d = (n - d) * (n - d + 2) / 2 := by rfl

/-- Bipartite edge double-counting identity between two vertex finsets $A$ and $B$:
$\sum_{u \in A} |N_G(u) \cap B| = \sum_{y \in B} |N_G(y) \cap A|$. -/
private lemma sum_card_neighborFinset_inter_comm [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A B : Finset V) :
    ∑ u ∈ A, (G.neighborFinset u ∩ B).card = ∑ y ∈ B, (G.neighborFinset y ∩ A).card := by
  have h1 : ∀ u : V, (G.neighborFinset u ∩ B).card = ∑ y ∈ B, if G.Adj u y then 1 else 0 := by
    intro u; rw [← Finset.card_filter]; congr 1; ext y; simp [mem_neighborFinset, and_comm]
  have h2 : ∀ y : V, (G.neighborFinset y ∩ A).card = ∑ u ∈ A, if G.Adj u y then 1 else 0 := by
    intro y; rw [← Finset.card_filter]; congr 1; ext u
    simp [mem_neighborFinset, adj_comm, and_comm]
  simp_rw [h1, h2]; exact Finset.sum_comm

/-- For any vertex $u \in R$ in an induced subgraph $G' = G.\mathrm{induce}\,R$, its degree in $G'$
equals $|N_G(u) \cap R|$. -/
private lemma degree_induce_eq_card_neighborFinset_inter [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V) (u : {x // x ∈ R}) :
    (G.induce (R : Set V)).degree u = (G.neighborFinset u.val ∩ R).card := by
  change ((G.induce (R : Set V)).neighborFinset u).card = (G.neighborFinset u.val ∩ R).card
  refine Finset.card_bij (fun (w : {x // x ∈ R}) (_ : w ∈ (G.induce (R : Set V)).neighborFinset u) ↦
    w.val) (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h) (fun x hx ↦ ?_)
  · rw [mem_neighborFinset] at hw
    exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G u.val w.val).mpr hw, w.2⟩
  · rcases Finset.mem_inter.mp hx with ⟨hadj, hxR⟩
    exact ⟨⟨x, hxR⟩, (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset G u.val x).mp hadj), rfl⟩

/-- If $v \in V$ and $R = V \setminus N_G[v]$, then $\gamma(G) \le \gamma(G[R]) + 1$. -/
private lemma dominationNumber_le_induce_compl_closedNeighbor_add_one [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.dominationNumber ≤
      (G.induce ((Finset.univ \ insert v (G.neighborFinset v) : Finset V) : Set V)).dominationNumber
        + 1 := by
  let R : Finset V := Finset.univ \ insert v (G.neighborFinset v)
  let G' := G.induce (R : Set V)
  obtain ⟨D', hD', hD'card⟩ := G'.exists_isDominatingSet_card_eq_dominationNumber
  let emb : {x // x ∈ R} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let D : Finset V := insert v (D'.map emb)
  have hDdom : G.IsDominatingSet (D : Set V) := by
    intro w hw
    have hwv : w ≠ v := fun h ↦ hw (Finset.mem_coe.mpr (h ▸ Finset.mem_insert_self v _))
    by_cases hwN : w ∈ G.neighborFinset v
    · exact ⟨v, Finset.mem_coe.mpr (Finset.mem_insert_self v _),
        ((mem_neighborFinset G v w).mp hwN).symm⟩
    · have hwR : w ∈ R := by simp [R, hwv, hwN]
      have hwD' : (⟨w, hwR⟩ : {x // x ∈ R}) ∉ (D' : Set {x // x ∈ R}) := fun hmem ↦
        hw (Finset.mem_coe.mpr
          (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨⟨w, hwR⟩, hmem, rfl⟩)))
      obtain ⟨z, hzD', hadj⟩ := hD' ⟨w, hwR⟩ hwD'
      exact ⟨z.val, Finset.mem_coe.mpr (Finset.mem_insert_of_mem
        (Finset.mem_map.mpr ⟨z, hzD', rfl⟩)), hadj⟩
  have hcard : D.card ≤ G'.dominationNumber + 1 := by
    rw [← hD'card, ← Finset.card_map emb]; exact Finset.card_insert_le v (D'.map emb)
  exact (G.dominationNumber_le_of_isDominatingSet hDdom).trans hcard

/-- Strong-induction degree-sum bound underlying Vizing's inequality: for every finite simple
graph $G$ of order $n$ with $\gamma(G) \ge 2$,
$\sum_{u \in V} \deg_G(u) \le (n - \gamma(G))(n - \gamma(G) + 2)$. -/
private lemma sum_degrees_le_of_two_le_dominationNumber (n : ℕ) :
    ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n → 2 ≤ G.dominationNumber →
        ∑ u : V, G.degree u ≤ (n - G.dominationNumber) * (n - G.dominationNumber + 2) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G _ hn hd; classical
    have hVne : (Finset.univ : Finset V).Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty, Finset.univ_eq_empty_iff] at hemp
      rw [G.dominationNumber_of_isEmpty] at hd; omega
    obtain ⟨v, _, hvmax⟩ := Finset.exists_max_image Finset.univ (fun u ↦ G.degree u) hVne
    let N : Finset V := G.neighborFinset v
    let Δ : ℕ := G.degree v
    have hNcard : N.card = Δ := rfl
    have hvN : v ∉ N := by simp [N]
    let R : Finset V := Finset.univ \ insert v N
    have hins_card : (insert v N).card = Δ + 1 := by
      rw [Finset.card_insert_of_notMem hvN, hNcard]
    have hΔ_lt : Δ + 1 ≤ n := by
      rw [← hins_card, ← hn, ← Finset.card_univ]; exact Finset.card_le_card (Finset.subset_univ _)
    have hRcard : R.card = n - (Δ + 1) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hn, hins_card]
    have hdom_vR : G.IsDominatingSet ((insert v R : Finset V) : Set V) := by
      intro u hu
      have huv : u ≠ v := fun h ↦ hu (Finset.mem_coe.mpr (h ▸ Finset.mem_insert_self v R))
      have huR : u ∉ R := fun h ↦ hu (Finset.mem_coe.mpr (Finset.mem_insert_of_mem h))
      have huN : u ∈ N := by
        by_contra huN; exact huR (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, by simp [huv, huN]⟩)
      exact ⟨v, Finset.mem_coe.mpr (Finset.mem_insert_self v R),
        ((mem_neighborFinset G v u).mp huN).symm⟩
    have hdom_le_n : G.dominationNumber ≤ n := hn ▸ G.dominationNumber_le_card
    have hΔ_le : Δ ≤ n - G.dominationNumber := by
      have hle := G.dominationNumber_le_of_isDominatingSet hdom_vR
      have hvR : v ∉ R := by simp [R]
      rw [Finset.card_insert_of_notMem hvR, hRcard] at hle; omega
    let t : ℕ := n - G.dominationNumber - Δ
    have hΔt : Δ + t = n - G.dominationNumber := by omega
    have hRcard_t : R.card = t + G.dominationNumber - 1 := by omega
    have hy_bound : ∀ y ∈ N, G.degree y + (G.neighborFinset y ∩ R).card ≤ Δ + t + 1 := by
      intro y _
      have hdegy : G.degree y ≤ Δ := hvmax y (Finset.mem_univ y)
      let Sy : Finset V := insert v (insert y (R \ G.neighborFinset y))
      have hSy_dom : G.IsDominatingSet (Sy : Set V) := by
        intro u hu
        have huv : u ≠ v := fun h ↦ hu (Finset.mem_coe.mpr (h ▸ Finset.mem_insert_self v _))
        by_cases huN : u ∈ N
        · exact ⟨v, Finset.mem_coe.mpr (Finset.mem_insert_self v _),
            ((mem_neighborFinset G v u).mp huN).symm⟩
        · have huR : u ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, by simp [huv, huN]⟩
          have huNy : u ∈ G.neighborFinset y := by
            by_contra huNy; exact hu (Finset.mem_coe.mpr (Finset.mem_insert_of_mem
              (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨huR, huNy⟩))))
          exact ⟨y, Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_self y _)),
            ((mem_neighborFinset G y u).mp huNy).symm⟩
      have hdom_Sy := G.dominationNumber_le_of_isDominatingSet hSy_dom
      have hSy_card : Sy.card ≤ (R \ G.neighborFinset y).card + 2 :=
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)
      have hsdiff : (R \ G.neighborFinset y).card + (G.neighborFinset y ∩ R).card = R.card := by
        rw [Finset.inter_comm, Finset.card_sdiff_add_card_inter]
      omega
    have hsum_y : ∑ y ∈ N, (G.degree y + (G.neighborFinset y ∩ R).card) ≤ Δ * (Δ + t + 1) := by
      calc ∑ y ∈ N, (G.degree y + (G.neighborFinset y ∩ R).card)
          ≤ ∑ _y ∈ N, (Δ + t + 1) := Finset.sum_le_sum hy_bound
        _ = Δ * (Δ + t + 1) := by rw [Finset.sum_const, hNcard, smul_eq_mul]
    have hR_deg : ∀ u ∈ R,
        G.degree u = (G.neighborFinset u ∩ N).card + (G.neighborFinset u ∩ R).card := by
      intro u hu
      have huv : ¬ G.Adj u v := fun hadj ↦
        (Finset.mem_sdiff.mp hu).2
          (Finset.mem_insert_of_mem ((mem_neighborFinset G v u).mpr hadj.symm))
      have hdisj : Disjoint (G.neighborFinset u ∩ N) (G.neighborFinset u ∩ R) :=
        Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
          (Disjoint.mono_left (Finset.subset_insert v N) disjoint_sdiff_self_right)
      have hunion : (G.neighborFinset u ∩ N) ∪ (G.neighborFinset u ∩ R) = G.neighborFinset u := by
        ext w; simp only [Finset.mem_union, Finset.mem_inter]
        refine ⟨fun h ↦ h.elim And.left And.left, fun hw ↦ ?_⟩
        have hwv : w ≠ v := fun h ↦ huv (h ▸ (mem_neighborFinset G u w).mp hw)
        by_cases hwN : w ∈ N
        · exact Or.inl ⟨hw, hwN⟩
        · exact Or.inr ⟨hw, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, by simp [hwv, hwN]⟩⟩
      calc G.degree u = (G.neighborFinset u).card := rfl
        _ = ((G.neighborFinset u ∩ N) ∪ (G.neighborFinset u ∩ R)).card := by rw [hunion]
        _ = (G.neighborFinset u ∩ N).card + (G.neighborFinset u ∩ R).card :=
            Finset.card_union_of_disjoint hdisj
    have hsplit : ∑ u : V, G.degree u =
        Δ + ∑ y ∈ N, (G.degree y + (G.neighborFinset y ∩ R).card) +
          ∑ u ∈ R, (G.neighborFinset u ∩ R).card := by
      have huniv : (Finset.univ : Finset V) = insert v N ∪ R := by ext u; simp [R]
      have hsum_N : ∑ y ∈ N, G.degree y + ∑ y ∈ N, (G.neighborFinset y ∩ R).card =
          ∑ y ∈ N, (G.degree y + (G.neighborFinset y ∩ R).card) := Finset.sum_add_distrib.symm
      calc ∑ u : V, G.degree u = ∑ u ∈ insert v N ∪ R, G.degree u := by rw [← huniv]
        _ = (∑ u ∈ insert v N, G.degree u) + ∑ u ∈ R, G.degree u :=
            Finset.sum_union disjoint_sdiff_self_right
        _ = Δ + (∑ y ∈ N, G.degree y) +
              ∑ u ∈ R, ((G.neighborFinset u ∩ N).card + (G.neighborFinset u ∩ R).card) := by
            rw [Finset.sum_insert hvN, Finset.sum_congr rfl hR_deg]
        _ = Δ + ∑ y ∈ N, (G.degree y + (G.neighborFinset y ∩ R).card) +
              ∑ u ∈ R, (G.neighborFinset u ∩ R).card := by
            rw [Finset.sum_add_distrib, sum_card_neighborFinset_inter_comm G R N]; omega
    have hR_sum : ∑ u ∈ R, (G.neighborFinset u ∩ R).card ≤ t * (t + 2) := by
      let G' := G.induce (R : Set V)
      have hdom_G' : G.dominationNumber ≤ G'.dominationNumber + 1 :=
        dominationNumber_le_induce_compl_closedNeighbor_add_one G v
      by_cases hG'2 : 2 ≤ G'.dominationNumber
      · have ih_R := ih R.card (by omega) G' (Fintype.card_coe R) hG'2
        have hsum_eq : ∑ u : {x // x ∈ R}, G'.degree u =
            ∑ u ∈ R, (G.neighborFinset u ∩ R).card := by
          change ∑ u : {x // x ∈ R}, (G.induce (R : Set V)).degree u = _
          simp_rw [degree_induce_eq_card_neighborFinset_inter G R]
          exact Finset.sum_coe_sort R (fun x ↦ (G.neighborFinset x ∩ R).card)
        rw [← hsum_eq]
        have hsub_le : R.card - G'.dominationNumber ≤ t := by omega
        exact ih_R.trans (Nat.mul_le_mul hsub_le (Nat.add_le_add_right hsub_le 2))
      · have hR_le_t1 : R.card ≤ t + 1 := by omega
        have hu_le : ∀ u ∈ R, (G.neighborFinset u ∩ R).card ≤ t := by
          intro u hu
          have hsub : G.neighborFinset u ∩ R ⊆ R.erase u := fun w hw ↦
            Finset.mem_erase.mpr
              ⟨((mem_neighborFinset G u w).mp (Finset.mem_inter.mp hw).1).ne.symm,
                (Finset.mem_inter.mp hw).2⟩
          have hle := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hu] at hle; omega
        calc ∑ u ∈ R, (G.neighborFinset u ∩ R).card
            ≤ ∑ _u ∈ R, t := Finset.sum_le_sum hu_le
          _ = R.card * t := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ (t + 1) * t := Nat.mul_le_mul_right t hR_le_t1
          _ ≤ t * (t + 2) := by nlinarith
    have hpoly : Δ + Δ * (Δ + t + 1) + t * (t + 2) ≤ (Δ + t) * (Δ + t + 2) := by nlinarith
    rw [hsplit, ← hΔt]
    exact (Nat.add_le_add (Nat.add_le_add_left hsum_y Δ) hR_sum).trans hpoly

/-- If $G$ is a finite simple graph of order $n = |V|$ with $2 \le \gamma(G)$, then
$|E(G)| \le \lfloor (n - \gamma(G))(n - \gamma(G) + 2) / 2 \rfloor$. -/
theorem card_edgeFinset_le_vizingBound [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hd : 2 ≤ G.dominationNumber) :
    G.edgeFinset.card ≤ vizingBound (Fintype.card V) G.dominationNumber := by
  classical
  have h := sum_degrees_le_of_two_le_dominationNumber (Fintype.card V) G rfl hd
  rw [G.sum_degrees_eq_twice_card_edges] at h; rw [vizingBound_def]; omega

/-- Strictly decreasing property of `vizingBound n` on `[2, n]`: if $d < d' \le n$, then
$\mathrm{vizingBound}\,n\,d' < \mathrm{vizingBound}\,n\,d$. -/
theorem vizingBound_lt_of_lt {n d d' : ℕ} (hlt : d < d') (hd : d < n) :
    vizingBound n d' < vizingBound n d := by
  rw [vizingBound_def, vizingBound_def]
  have h2 : (n - d') * (n - d' + 2) ≤ (n - d - 1) * (n - d + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h3 : (n - d - 1) * (n - d + 1) + 2 ≤ (n - d) * (n - d + 2) := by
    obtain ⟨b, hb⟩ : ∃ b, n - d = b + 1 := ⟨n - d - 1, by omega⟩
    rw [hb, Nat.add_sub_cancel]; nlinarith
  omega

/-- Any graph $G$ of order $n = |V|$ with $2 \le d \le n$, $d \le \gamma(G)$, and
$|E(G)| = \mathrm{vizingBound}\,n\,d$ has domination number $\gamma(G) = d$. -/
theorem dominationNumber_eq_of_le_of_card_edgeFinset_eq_vizingBound [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d) (hdom : d ≤ G.dominationNumber)
    (hcard : G.edgeFinset.card = vizingBound (Fintype.card V) d) :
    G.dominationNumber = d := by
  by_contra hne
  have hlt : d < G.dominationNumber := lt_of_le_of_ne hdom (Ne.symm hne)
  have hv := card_edgeFinset_le_vizingBound G (hd.trans hdom)
  have hstrict := vizingBound_lt_of_lt hlt (hlt.trans_le G.dominationNumber_le_card)
  omega

/-- The graph on `V` whose edges are a clique on `S : Finset V` and whose vertices outside `S` are
isolated. -/
def cliqueOn (S : Finset V) : SimpleGraph V where
  Adj u v := u ∈ S ∧ v ∈ S ∧ u ≠ v
  symm := ⟨fun _ _ ⟨hu, hv, hne⟩ ↦ ⟨hv, hu, hne.symm⟩⟩
  loopless := ⟨fun _ ⟨_, _, hne⟩ ↦ hne rfl⟩

@[simp]
lemma cliqueOn_adj (S : Finset V) (u v : V) :
    (cliqueOn S).Adj u v ↔ u ∈ S ∧ v ∈ S ∧ u ≠ v := Iff.rfl

instance instDecidableRelCliqueOnAdj [DecidableEq V] (S : Finset V) :
    DecidableRel (cliqueOn S).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ∈ S ∧ v ∈ S ∧ u ≠ v))

@[simp]
theorem cliqueOn_univ [Fintype V] :
    cliqueOn (Finset.univ : Finset V) = (⊤ : SimpleGraph V) := by ext u v; simp

/-- The clique graph `cliqueOn S` has $\binom{|S|}{2} = |S|(|S| - 1)/2$ edges. -/
theorem cliqueOn_card_edgeFinset [Fintype V] [DecidableEq V] (S : Finset V) :
    (cliqueOn S).edgeFinset.card = S.card.choose 2 := by
  have hdeg : ∀ u : V, (cliqueOn S).degree u = if u ∈ S then S.card - 1 else 0 := by
    intro u; split_ifs with hu
    · have hN : (cliqueOn S).neighborFinset u = S.erase u := by
        ext w; simp [mem_neighborFinset, hu, eq_comm, and_comm]
      change ((cliqueOn S).neighborFinset u).card = _; rw [hN, Finset.card_erase_of_mem hu]
    · have hN : (cliqueOn S).neighborFinset u = ∅ := by ext w; simp [mem_neighborFinset, hu]
      change ((cliqueOn S).neighborFinset u).card = _; rw [hN, Finset.card_empty]
  have hsum := (cliqueOn S).sum_degrees_eq_twice_card_edges
  simp_rw [hdeg] at hsum
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_const, smul_eq_mul] at hsum
  rw [Nat.choose_two_right]; omega

/-- A finset of edges $C$ is a **minimum edge cover** on a clique vertex subset $S \subseteq V$ if
every edge of $C$ belongs to `cliqueOn S`, every vertex of $S$ is incident to at least one edge in
$C$, and $|C| = \lceil |S| / 2 \rceil = (|S| + 1) / 2$. -/
def IsMinEdgeCoverOn (S : Finset V) (C : Finset (Sym2 V)) : Prop :=
  (C : Set (Sym2 V)) ⊆ (cliqueOn S).edgeSet ∧
    (∀ u ∈ S, ∃ v ∈ S, v ≠ u ∧ s(u, v) ∈ C) ∧ C.card = (S.card + 1) / 2

lemma isMinEdgeCoverOn_def (S : Finset V) (C : Finset (Sym2 V)) :
    IsMinEdgeCoverOn S C =
      ((C : Set (Sym2 V)) ⊆ (cliqueOn S).edgeSet ∧
        (∀ u ∈ S, ∃ v ∈ S, v ≠ u ∧ s(u, v) ∈ C) ∧ C.card = (S.card + 1) / 2) := by rfl

@[simp]
lemma isMinEdgeCoverOn_iff (S : Finset V) (C : Finset (Sym2 V)) :
    IsMinEdgeCoverOn S C ↔
      (C : Set (Sym2 V)) ⊆ (cliqueOn S).edgeSet ∧
        (∀ u ∈ S, ∃ v ∈ S, v ≠ u ∧ s(u, v) ∈ C) ∧ C.card = (S.card + 1) / 2 := Iff.rfl

/-- A finset of edges $C$ is a **minimum edge cover** of the complete graph on $V$ if it is a
minimum edge cover on `Finset.univ`. -/
def IsMinEdgeCover [Fintype V] (C : Finset (Sym2 V)) : Prop :=
  IsMinEdgeCoverOn (Finset.univ : Finset V) C

lemma isMinEdgeCover_def [Fintype V] (C : Finset (Sym2 V)) :
    IsMinEdgeCover C = IsMinEdgeCoverOn (Finset.univ : Finset V) C := by rfl

@[simp]
lemma isMinEdgeCover_iff [Fintype V] (C : Finset (Sym2 V)) :
    IsMinEdgeCover C ↔ IsMinEdgeCoverOn (Finset.univ : Finset V) C := Iff.rfl

/-- Removing a minimum edge cover $C$ from an $(n - d + 2)$-clique `cliqueOn S` (leaving the
remaining $d - 2$ vertices isolated) produces a graph with exactly $\mathrm{vizingBound}\,n\,d$
edges. -/
theorem card_edgeFinset_cliqueOn_deleteEdges_of_isMinEdgeCoverOn [Fintype V] [DecidableEq V]
    {S : Finset V} {C : Finset (Sym2 V)} {d : ℕ}
    (hS : S.card = Fintype.card V - d + 2) (hC : IsMinEdgeCoverOn S C) :
    ((cliqueOn S).deleteEdges (C : Set (Sym2 V))).edgeFinset.card =
      vizingBound (Fintype.card V) d := by
  rcases (isMinEdgeCoverOn_iff S C).mp hC with ⟨hCsub, _, hCcard⟩
  have hCsub_fin : C ⊆ (cliqueOn S).edgeFinset := fun e he ↦ mem_edgeFinset.mpr (hCsub he)
  have hdel_eq :
      ((cliqueOn S).deleteEdges (C : Set (Sym2 V))).edgeFinset = (cliqueOn S).edgeFinset \ C := by
    ext e; simp [mem_edgeFinset]
  rw [hdel_eq, Finset.card_sdiff_of_subset hCsub_fin, cliqueOn_card_edgeFinset,
    Nat.choose_two_right, hCcard, hS, vizingBound_def]
  set a := Fintype.card V - d
  have hsub1 : a + 2 - 1 = a + 1 := by omega
  rw [hsub1]
  by_cases ha : a % 2 = 0
  · obtain ⟨q, hq⟩ : ∃ q, a = 2 * q := ⟨a / 2, by omega⟩; rw [hq]
    have h1 : (2 * q + 2) * (2 * q + 1) = 2 * (2 * q * q + 3 * q + 1) := by nlinarith
    have h2 : 2 * q * (2 * q + 2) = 2 * (2 * q * q + 2 * q) := by nlinarith
    rw [h1, h2, Nat.mul_div_right _ (by omega), Nat.mul_div_right _ (by omega)]; omega
  · obtain ⟨q, hq⟩ : ∃ q, a = 2 * q + 1 := ⟨a / 2, by omega⟩; rw [hq]
    have h1 : (2 * q + 1 + 2) * (2 * q + 1 + 1) = 2 * (2 * q * q + 5 * q + 3) := by nlinarith
    have h2 : (2 * q + 1) * (2 * q + 1 + 2) = 2 * (2 * q * q + 4 * q + 1) + 1 := by nlinarith
    rw [h1, h2, Nat.mul_div_right _ (by omega)]; omega

/-- Removing a minimum edge cover $C$ from an $(n - d + 2)$-clique `cliqueOn S` (together with
$d - 2$ isolated vertices $V \setminus S$) produces a graph with domination number $d$. -/
theorem dominationNumber_cliqueOn_deleteEdges_of_isMinEdgeCoverOn [Fintype V]
    {S : Finset V} {C : Finset (Sym2 V)} {d : ℕ} (hd : 2 ≤ d) (hdn : d ≤ Fintype.card V)
    (hS : S.card = Fintype.card V - d + 2) (hC : IsMinEdgeCoverOn S C) :
    ((cliqueOn S).deleteEdges (C : Set (Sym2 V))).dominationNumber = d := by
  classical
  let G := (cliqueOn S).deleteEdges (C : Set (Sym2 V))
  refine dominationNumber_eq_of_le_of_card_edgeFinset_eq_vizingBound hd ?_
    (card_edgeFinset_cliqueOn_deleteEdges_of_isMinEdgeCoverOn hS hC)
  rcases (isMinEdgeCoverOn_iff S C).mp hC with ⟨_, hCcov, _⟩
  obtain ⟨D, hDdom, hDcard⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
  rw [← hDcard, ← Finset.card_sdiff_add_card_inter D S]
  have hiso_sub : Finset.univ \ S ⊆ D \ S := by
    intro u hu; have huS : u ∉ S := (Finset.mem_sdiff.mp hu).2
    refine Finset.mem_sdiff.mpr ⟨?_, huS⟩; by_contra huD
    obtain ⟨w, _, hadj⟩ := hDdom u (by simpa using huD)
    rw [deleteEdges_adj, cliqueOn_adj] at hadj; exact huS hadj.1.1
  have hiso_card : d - 2 ≤ (D \ S).card := by
    have hle := Finset.card_le_card hiso_sub
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, hS] at hle; omega
  have hcliq_card : 2 ≤ (D ∩ S).card := by
    by_contra! hlt
    have hsub1 : ∀ {a b : V}, a ∈ D ∩ S → b ∈ D ∩ S → a = b :=
      Finset.card_le_one_iff.mp (by omega)
    obtain ⟨u₀, hu₀S⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have hex : ∃ w, w ∈ D ∩ S := by
      by_cases hu₀D : u₀ ∈ D
      · exact ⟨u₀, Finset.mem_inter.mpr ⟨hu₀D, hu₀S⟩⟩
      · obtain ⟨w, hwD, hadj⟩ := hDdom u₀ (by simpa using hu₀D)
        rw [deleteEdges_adj, cliqueOn_adj] at hadj
        exact ⟨w, Finset.mem_inter.mpr ⟨hwD, hadj.1.2.1⟩⟩
    obtain ⟨w, hwDS⟩ := hex
    obtain ⟨w', hw'S, hw'w, hww'C⟩ := hCcov w (Finset.mem_inter.mp hwDS).2
    have hw'D : w' ∉ D := fun h ↦ hw'w (hsub1 (Finset.mem_inter.mpr ⟨h, hw'S⟩) hwDS)
    obtain ⟨z, hzD, hadj⟩ := hDdom w' (by simpa using hw'D)
    rw [deleteEdges_adj, cliqueOn_adj] at hadj
    have hzw : z = w := hsub1 (Finset.mem_inter.mpr ⟨hzD, hadj.1.2.1⟩) hwDS
    subst hzw; apply hadj.2; rw [Sym2.eq_swap]; exact hww'C
  omega

/-- The $(n - d + 2)$-element clique subset `{u : Fin n | d - 2 ≤ u.val}` in Vizing's extremal
graph on `Fin n`. -/
def vizingCliqueFinset (n d : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun u : Fin n ↦ d - 2 ≤ u.val)

theorem vizingCliqueFinset_card {n d : ℕ} (hd : 2 ≤ d) (hdn : d ≤ n) :
    (vizingCliqueFinset n d).card = n - d + 2 := by
  have hcard : (Finset.univ : Finset (Fin (n - d + 2))).card = n - d + 2 := by simp
  refine (Finset.card_bij
    (fun (i : Fin (n - d + 2)) (_ : i ∈ Finset.univ) ↦ (⟨d - 2 + i.val, by omega⟩ : Fin n))
    (fun i _ ↦ ?_) (fun i₁ _ i₂ _ h ↦ ?_) (fun u hu ↦ ?_)).symm.trans hcard
  · simp only [vizingCliqueFinset, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  · have h' : d - 2 + i₁.val = d - 2 + i₂.val := Fin.mk.inj h; exact Fin.ext (by omega)
  · have hu' : d - 2 ≤ u.val := (Finset.mem_filter.mp hu).2
    exact ⟨⟨u.val - (d - 2), by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩

/-- Left endpoint index $\min(d - 2 + 2j, n - 2)$ of the $j$-th edge in Vizing's explicit minimum
edge cover on `vizingCliqueFinset n d`. -/
def vizingCoverLeft (n d j : ℕ) : ℕ := min (d - 2 + 2 * j) (n - 2)

/-- Explicit minimum edge cover of `vizingCliqueFinset n d` consisting of the
$\lceil (n - d + 2) / 2 \rceil = (n - d + 3) / 2$ edges pairing $(d - 2 + 2j, d - 2 + 2j + 1)$
(and $(n - 2, n - 1)$ when $n - d + 2$ is odd). -/
def vizingMinEdgeCover (n d : ℕ) : Finset (Sym2 (Fin n)) :=
  if h : 2 ≤ d ∧ d ≤ n then
    (Finset.range ((n - d + 3) / 2)).image (fun j ↦
      s(⟨vizingCoverLeft n d j, by dsimp [vizingCoverLeft]; omega⟩,
        ⟨vizingCoverLeft n d j + 1, by dsimp [vizingCoverLeft]; omega⟩))
  else ∅

private lemma vizingMinEdgeCover_eq_image {n d : ℕ} (hd : 2 ≤ d) (hdn : d ≤ n) :
    vizingMinEdgeCover n d =
      (Finset.range ((n - d + 3) / 2)).image (fun j ↦
        s(⟨vizingCoverLeft n d j, by dsimp [vizingCoverLeft]; omega⟩,
          ⟨vizingCoverLeft n d j + 1, by dsimp [vizingCoverLeft]; omega⟩)) := by
  unfold vizingMinEdgeCover
  split_ifs with h
  · rfl
  · exact False.elim (h ⟨hd, hdn⟩)

/-- `vizingMinEdgeCover n d` is a minimum edge cover on `vizingCliqueFinset n d`. -/
theorem isMinEdgeCoverOn_vizingMinEdgeCover {n d : ℕ} (hd : 2 ≤ d) (hdn : d ≤ n) :
    IsMinEdgeCoverOn (vizingCliqueFinset n d) (vizingMinEdgeCover n d) := by
  rw [isMinEdgeCoverOn_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    rw [vizingMinEdgeCover_eq_image hd hdn, Finset.mem_coe, Finset.mem_image] at he
    obtain ⟨j, hj, rfl⟩ := he; rw [Finset.mem_range] at hj
    rw [mem_edgeSet, cliqueOn_adj]
    simp only [vizingCliqueFinset, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
      Fin.ext_iff]
    dsimp [vizingCoverLeft]; omega
  · intro u hu
    have hu' : d - 2 ≤ u.val := (Finset.mem_filter.mp hu).2
    let j : ℕ := min ((u.val - (d - 2)) / 2) ((n - d + 1) / 2)
    have hj : j ∈ Finset.range ((n - d + 3) / 2) := by rw [Finset.mem_range]; dsimp [j]; omega
    let u₁ : Fin n := ⟨vizingCoverLeft n d j, by dsimp [vizingCoverLeft]; omega⟩
    let u₂ : Fin n := ⟨vizingCoverLeft n d j + 1, by dsimp [vizingCoverLeft]; omega⟩
    have hedge : s(u₁, u₂) ∈ vizingMinEdgeCover n d := by
      rw [vizingMinEdgeCover_eq_image hd hdn, Finset.mem_image]; exact ⟨j, hj, rfl⟩
    have hu₁S : u₁ ∈ vizingCliqueFinset n d := by
      simp only [u₁, vizingCliqueFinset, Finset.mem_filter, Finset.mem_univ, true_and,
        vizingCoverLeft]; omega
    have hu₂S : u₂ ∈ vizingCliqueFinset n d := by
      simp only [u₂, vizingCliqueFinset, Finset.mem_filter, Finset.mem_univ, true_and,
        vizingCoverLeft]; omega
    have hu_eq : u = u₁ ∨ u = u₂ := by
      simp only [u₁, u₂, Fin.ext_iff, vizingCoverLeft, j]; omega
    have hu₁₂ : u₁ ≠ u₂ := by simp [u₁, u₂, Fin.ext_iff]
    rcases hu_eq with hu1 | hu2
    · rw [hu1]; exact ⟨u₂, hu₂S, hu₁₂.symm, hedge⟩
    · rw [hu2]; refine ⟨u₁, hu₁S, hu₁₂, ?_⟩; rw [Sym2.eq_swap]; exact hedge
  · have hinj : Set.InjOn
        (fun j ↦ s((⟨vizingCoverLeft n d j, by dsimp [vizingCoverLeft]; omega⟩ : Fin n),
          ⟨vizingCoverLeft n d j + 1, by dsimp [vizingCoverLeft]; omega⟩))
        (Finset.range ((n - d + 3) / 2) : Set ℕ) := by
      intro j₁ hj₁ j₂ hj₂ heq
      rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
      have h' : vizingCoverLeft n d j₁ = vizingCoverLeft n d j₂ := by
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact Fin.mk.inj h1
        · have h1' := Fin.mk.inj h1; have h2' := Fin.mk.inj h2; omega
      dsimp [vizingCoverLeft] at h'; omega
    rw [vizingMinEdgeCover_eq_image hd hdn, vizingCliqueFinset_card hd hdn,
      Finset.card_image_of_injOn hinj, Finset.card_range]

/-- The explicit Vizing extremal graph on `Fin n` with domination number $d$ ($2 \le d \le n$) and
$\mathrm{vizingBound}\,n\,d$ edges. -/
def vizingExtremalGraph (n d : ℕ) : SimpleGraph (Fin n) :=
  (cliqueOn (vizingCliqueFinset n d)).deleteEdges (vizingMinEdgeCover n d : Set (Sym2 (Fin n)))

instance instDecidableRelVizingExtremalGraphAdj (n d : ℕ) :
    DecidableRel (vizingExtremalGraph n d).Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable (((cliqueOn (vizingCliqueFinset n d)).deleteEdges
      (vizingMinEdgeCover n d : Set (Sym2 (Fin n)))).Adj u v))

/-- Vizing's extremal graph `vizingExtremalGraph n d` achieves equality in Vizing's edge-count
bound: $|E(\mathrm{vizingExtremalGraph}\,n\,d)| = \mathrm{vizingBound}\,n\,d$. -/
theorem vizingExtremalGraph_card_edgeFinset {n d : ℕ} (hd : 2 ≤ d) (hdn : d ≤ n) :
    (vizingExtremalGraph n d).edgeFinset.card = vizingBound n d := by
  have h := card_edgeFinset_cliqueOn_deleteEdges_of_isMinEdgeCoverOn (V := Fin n)
    (by simpa using vizingCliqueFinset_card hd hdn) (isMinEdgeCoverOn_vizingMinEdgeCover hd hdn)
  rw [Fintype.card_fin] at h; exact h

/-- Vizing's extremal graph `vizingExtremalGraph n d` has domination number $d$. -/
theorem vizingExtremalGraph_dominationNumber {n d : ℕ} (hd : 2 ≤ d) (hdn : d ≤ n) :
    (vizingExtremalGraph n d).dominationNumber = d :=
  dominationNumber_cliqueOn_deleteEdges_of_isMinEdgeCoverOn (V := Fin n)
    hd (by simpa using hdn) (by simpa using vizingCliqueFinset_card hd hdn)
    (isMinEdgeCoverOn_vizingMinEdgeCover hd hdn)

/-- The domination number of a nonempty complete graph $\top$ is $1$. -/
theorem dominationNumber_top [Fintype V] [Nonempty V] :
    (⊤ : SimpleGraph V).dominationNumber = 1 := by
  classical
  refine le_antisymm ?_ (⊤ : SimpleGraph V).one_le_dominationNumber_of_nonempty
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hdom : (⊤ : SimpleGraph V).IsDominatingSet (({v₀} : Finset V) : Set V) :=
    fun u hu ↦ ⟨v₀, by simp, by simpa using hu⟩
  exact ((⊤ : SimpleGraph V).dominationNumber_le_of_isDominatingSet hdom).trans (by simp)

/-- The complete graph $\top$ on a finite vertex type $V$ has $\binom{|V|}{2}$ edges. -/
theorem card_edgeFinset_top [Fintype V] [DecidableEq V] :
    (⊤ : SimpleGraph V).edgeFinset.card = (Fintype.card V).choose 2 := by
  have heq : (⊤ : SimpleGraph V).edgeFinset =
      (cliqueOn (Finset.univ : Finset V)).edgeFinset := by
    ext e; induction e with | h u v => simp [mem_edgeFinset]
  rw [heq, cliqueOn_card_edgeFinset, Finset.card_univ]

/-- For the complete graph $K_n$ (`(⊤ : SimpleGraph (Fin n))`), for any $k \ge 1$ with
$k + 1 \le n$,
$$\mathrm{Sb}_k(K_n) =
  \binom{n}{2} - \left\lfloor \frac{(n - k - 1)(n - k + 1)}{2} \right\rfloor.$$ -/
theorem syncBondageNumber_top_fin {n k : ℕ} (hk : 1 ≤ k) (hkn : k + 1 ≤ n) :
    syncBondageNumber (⊤ : SimpleGraph (Fin n)) k =
      n.choose 2 - (n - k - 1) * (n - k + 1) / 2 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hdom_top : (⊤ : SimpleGraph (Fin n)).dominationNumber = 1 := dominationNumber_top
  have hstand : (⊤ : SimpleGraph (Fin n)).dominationNumber + k ≤ Fintype.card (Fin n) := by
    rw [hdom_top, Fintype.card_fin]; omega
  have hv_eq : vizingBound n (k + 1) = (n - k - 1) * (n - k + 1) / 2 := by
    rw [vizingBound_def]; congr 2; omega
  refine le_antisymm ?_ ?_
  · let H := vizingExtremalGraph n (k + 1)
    let E : Finset (Sym2 (Fin n)) := (⊤ : SimpleGraph (Fin n)).edgeFinset \ H.edgeFinset
    have hHsub : H.edgeFinset ⊆ (⊤ : SimpleGraph (Fin n)).edgeFinset :=
      fun _ he ↦ mem_edgeFinset.mpr (edgeSet_mono le_top (mem_edgeFinset.mp he))
    have hdel : (⊤ : SimpleGraph (Fin n)).deleteEdges (E : Set (Sym2 (Fin n))) = H := by
      ext u v
      simp only [deleteEdges_adj, top_adj, Finset.mem_coe, Finset.mem_sdiff, mem_edgeFinset,
        mem_edgeSet, E]
      exact ⟨fun ⟨hne, hnot⟩ ↦ Classical.byContradiction fun h ↦ hnot ⟨hne, h⟩,
        fun h ↦ ⟨h.ne, fun ⟨_, hnot⟩ ↦ hnot h⟩⟩
    have hE : IsKSyncBondageSet (⊤ : SimpleGraph (Fin n)) k E := by
      rw [isKSyncBondageSet_iff]
      refine ⟨fun e he ↦ mem_edgeFinset.mp (Finset.sdiff_subset he), ?_⟩
      rw [hdel, vizingExtremalGraph_dominationNumber (by omega) hkn, hdom_top]; omega
    have hEcard : E.card = n.choose 2 - (n - k - 1) * (n - k + 1) / 2 := by
      rw [Finset.card_sdiff_of_subset hHsub, card_edgeFinset_top, Fintype.card_fin,
        vizingExtremalGraph_card_edgeFinset (by omega) hkn, hv_eq]
    exact (syncBondageNumber_le_of_isKSyncBondageSet hE).trans_eq hEcard
  · obtain ⟨E, hE, hEcard⟩ := exists_isMinKSyncBondageSet (⊤ : SimpleGraph (Fin n)) hstand
    rcases (isKSyncBondageSet_iff _ k E).mp ((isMinKSyncBondageSet_iff _ k E).mp hE).1 with
      ⟨hEsub, hEdom⟩
    let G' := (⊤ : SimpleGraph (Fin n)).deleteEdges (E : Set (Sym2 (Fin n)))
    have hG'dom : G'.dominationNumber = k + 1 := by
      change ((⊤ : SimpleGraph (Fin n)).deleteEdges (E : Set (Sym2 (Fin n)))).dominationNumber = _
      rw [hEdom, hdom_top]; omega
    have hv := card_edgeFinset_le_vizingBound G' (by omega)
    rw [Fintype.card_fin, hG'dom, hv_eq] at hv
    have hEsub_fin : E ⊆ (⊤ : SimpleGraph (Fin n)).edgeFinset :=
      fun e he ↦ mem_edgeFinset.mpr (hEsub he)
    have hG'edges : G'.edgeFinset = (⊤ : SimpleGraph (Fin n)).edgeFinset \ E := by ext e; simp [G']
    rw [hG'edges, Finset.card_sdiff_of_subset hEsub_fin, card_edgeFinset_top,
      Fintype.card_fin] at hv
    omega

/-- For the complete graph $\top$ on any finite type $V$ and any $1 \le k$ with
$k + 1 \le |V|$,
$$\mathrm{Sb}_k(K_{|V|}) =
  \binom{|V|}{2} - \left\lfloor \frac{(|V| - k - 1)(|V| - k + 1)}{2} \right\rfloor.$$ -/
theorem syncBondageNumber_top [Fintype V] {k : ℕ} (hk : 1 ≤ k)
    (hkn : k + 1 ≤ Fintype.card V) :
    syncBondageNumber (⊤ : SimpleGraph V) k =
      (Fintype.card V).choose 2 - (Fintype.card V - k - 1) * (Fintype.card V - k + 1) / 2 := by
  let e : (⊤ : SimpleGraph V) ≃g (⊤ : SimpleGraph (Fin (Fintype.card V))) :=
    Iso.completeGraph (Fintype.equivFin V)
  rw [syncBondageNumber_eq_of_iso e k, syncBondageNumber_top_fin hk hkn]

end Papers.arxiv_2208_07484
