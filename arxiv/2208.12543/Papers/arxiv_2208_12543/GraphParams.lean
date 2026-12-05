module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans L. Bodlaender, Carla Groenland, Michał
   Pilipczuk, "Parameterized Complexity of Binary CSP: Vertex Cover, Treedepth, and Related
   Parameters", arXiv:2208.12543, https://arxiv.org/abs/2208.12543. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.VertexCover
public import PaperLib.Combinatorics.SimpleGraph.FeedbackVertexSet
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Ring

/-!
# Structural Graph Parameters: Treedepth, Depth-`d` Forests, Modulators, and `d`-Fold Vertex Cover

This module provides self-contained definitions and structural lemmas for the graph parameters
studied in Bodlaender, Groenland, and Pilipczuk (`arXiv:2208.12543`):
* `RootedForest`, `HasTreedepthLe`, `treedepth`, and `IsDepthForestLe`;
* `IsModToTreedepth`, `IsModToDepthForest`, `modToTreedepthNum`, `modToDepthForestNum`;
* `HasDFoldVertexCoverLe`, `dFoldVertexCoverNum`, `FatElimTree`, and their equivalence
  `dFoldVertexCoverNum_le_iff_exists_fatElimTree`;
* **Observation 1** (`obs_d_foldvc_relations`) and its `mod = 0` boundary witness
  (`dFoldVertexCoverNum_two_singleton_gt_modToTreedepthNum`).
-/

public section

namespace Papers.arxiv_2208_12543

open SimpleGraph

/-! ### Rooted forests via parent pointers -/

/-- A rooted forest on vertex type `V` with depth bound `depthBound` (counting vertices on
root-to-vertex paths): each vertex points to its parent (`parent r = r` for roots) and reaches a
root in strictly fewer than `depthBound` steps. -/
structure RootedForest (V : Type*) where
  /-- Parent map (`parent r = r` iff `r` is a root). -/
  parent : V → V
  /-- Upper bound on the number of vertices on any root-to-vertex path. -/
  depthBound : ℕ
  /-- Every vertex reaches a fixed point (root) in fewer than `depthBound` steps. -/
  reachesRoot : ∀ v : V, ∃ m < depthBound, parent (parent^[m] v) = parent^[m] v

namespace RootedForest

variable {V : Type*} (F : RootedForest V)

/-- Depth (number of edges to the root) of a vertex `v` in `F`. -/
noncomputable def rank (v : V) : ℕ := by
  classical exact Nat.find (F.reachesRoot v)

/-- `rank v < F.depthBound`. -/
theorem rank_lt_depthBound (v : V) : F.rank v < F.depthBound := by
  classical exact (Nat.find_spec (F.reachesRoot v)).1

/-- The unique root reached from `v`. -/
noncomputable def rootOf (v : V) : V :=
  F.parent^[F.rank v] v

/-- `rootOf v` is a root (`parent (rootOf v) = rootOf v`). -/
theorem parent_rootOf (v : V) : F.parent (F.rootOf v) = F.rootOf v := by
  classical exact (Nat.find_spec (F.reachesRoot v)).2

/-- Iterating `parent` on a root fixes it. -/
theorem iterate_parent_of_eq {r : V} (hr : F.parent r = r) : ∀ m : ℕ, F.parent^[m] r = r
  | 0 => rfl
  | m + 1 => by rw [Function.iterate_succ_apply', iterate_parent_of_eq hr m, hr]

/-- `rank v = 0 ↔ parent v = v`. -/
theorem rank_eq_zero_iff (v : V) : F.rank v = 0 ↔ F.parent v = v := by
  classical
  constructor
  · intro h0
    have hs := (Nat.find_spec (F.reachesRoot v)).2
    change F.parent (F.parent^[F.rank v] v) = F.parent^[F.rank v] v at hs
    simpa [h0] using hs
  · intro hp
    exact Nat.eq_zero_of_le_zero (Nat.find_min' (F.reachesRoot v)
      ⟨Nat.pos_of_ne_zero (fun hd => by
        obtain ⟨m, hm, _⟩ := F.reachesRoot v; omega), by simpa using hp⟩)

/-- For a non-root `v`, `rank (parent v) + 1 = rank v`. -/
theorem rank_parent_add_one {v : V} (hv : F.parent v ≠ v) :
    F.rank (F.parent v) + 1 = F.rank v := by
  classical
  have hpos : 0 < F.rank v := Nat.pos_of_ne_zero (fun h => hv ((F.rank_eq_zero_iff v).mp h))
  have hlt : F.rank v < F.depthBound := F.rank_lt_depthBound v
  have hfix : F.parent (F.parent^[F.rank v] v) = F.parent^[F.rank v] v := F.parent_rootOf v
  have hle : F.rank (F.parent v) ≤ F.rank v - 1 := by
    apply Nat.find_min' (F.reachesRoot (F.parent v))
    refine ⟨by omega, ?_⟩
    have h1 : F.parent^[F.rank v - 1] (F.parent v) = F.parent^[F.rank v] v := by
      have hsucc : (F.rank v - 1).succ = F.rank v := by omega
      have hiter := Function.iterate_succ_apply F.parent (F.rank v - 1) v
      rw [hsucc] at hiter
      exact hiter.symm
    rw [h1]
    exact hfix
  have hge : F.rank v ≤ F.rank (F.parent v) + 1 := by
    apply Nat.find_min' (F.reachesRoot v)
    refine ⟨by omega, ?_⟩
    have hp : F.parent (F.parent^[F.rank (F.parent v)] (F.parent v)) =
        F.parent^[F.rank (F.parent v)] (F.parent v) := F.parent_rootOf (F.parent v)
    rwa [Function.iterate_succ_apply]
  omega

/-- For every `v`, either `parent v = v` or `rank (parent v) + 1 = rank v`. -/
theorem parent_eq_or_rank_dec (v : V) :
    F.parent v = v ∨ F.rank (F.parent v) + 1 = F.rank v := by
  by_cases hv : F.parent v = v
  · exact Or.inl hv
  · exact Or.inr (F.rank_parent_add_one hv)

/-- `rootOf (parent v) = rootOf v`. -/
theorem rootOf_parent (v : V) : F.rootOf (F.parent v) = F.rootOf v := by
  by_cases hv : F.parent v = v
  · rw [hv]
  · have h := F.rank_parent_add_one hv
    dsimp only [rootOf]
    rw [← h, Function.iterate_succ_apply]

/-- `rootOf (parent^[m] v) = rootOf v`. -/
theorem rootOf_iterate (m : ℕ) (v : V) : F.rootOf (F.parent^[m] v) = F.rootOf v := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', F.rootOf_parent, ih]

/-- `rootOf r = r` when `parent r = r`. -/
theorem rootOf_eq_self {r : V} (hr : F.parent r = r) : F.rootOf r = r := by
  simp [rootOf, (F.rank_eq_zero_iff r).mpr hr]

/-- `u` is an ancestor of `v` in `F` if `u = parent^[m] v` for some `m`. -/
@[expose] def IsAncestor (u v : V) : Prop :=
  ∃ m : ℕ, F.parent^[m] v = u

theorem isAncestor_refl (v : V) : F.IsAncestor v v := ⟨0, rfl⟩

theorem IsAncestor.trans {F : RootedForest V} {a b c : V} (hab : F.IsAncestor a b)
    (hbc : F.IsAncestor b c) : F.IsAncestor a c := by
  rcases hab with ⟨m₁, rfl⟩
  rcases hbc with ⟨m₂, rfl⟩
  exact ⟨m₁ + m₂, by rw [Function.iterate_add_apply]⟩

theorem isAncestor_rootOf (v : V) : F.IsAncestor (F.rootOf v) v := ⟨F.rank v, rfl⟩

theorem IsAncestor.rootOf_eq {F : RootedForest V} {u v : V} (h : F.IsAncestor u v) :
    F.rootOf u = F.rootOf v := by
  rcases h with ⟨m, rfl⟩
  exact F.rootOf_iterate m v

/-- `rank (parent^[m] v) = rank v - m`. -/
theorem rank_iterate (m : ℕ) (v : V) : F.rank (F.parent^[m] v) = F.rank v - m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    rcases F.parent_eq_or_rank_dec (F.parent^[m] v) with hfix | hdec
    · rw [hfix]
      have h0 := (F.rank_eq_zero_iff _).mpr hfix
      omega
    · omega

theorem IsAncestor.rank_le {F : RootedForest V} {u v : V} (h : F.IsAncestor u v) :
    F.rank u ≤ F.rank v := by
  rcases h with ⟨m, rfl⟩
  rw [F.rank_iterate]
  exact Nat.sub_le _ _

theorem IsAncestor.antisymm {F : RootedForest V} {u v : V} (huv : F.IsAncestor u v)
    (hvu : F.IsAncestor v u) : u = v := by
  have h1 := huv.rank_le
  have h2 := hvu.rank_le
  rcases huv with ⟨m, rfl⟩
  cases m with
  | zero => rfl
  | succ m =>
    rw [Function.iterate_succ_apply]
    by_cases hv : F.parent v = v
    · rw [hv, F.iterate_parent_of_eq hv]
    · have hdec := F.rank_parent_add_one hv
      have h3 := F.rank_iterate m (F.parent v)
      have h4 : F.rank (F.parent^[m] (F.parent v)) = F.rank v := by
        have := le_antisymm h1 h2
        simpa [Function.iterate_succ_apply] using this
      omega

theorem IsAncestor.total {F : RootedForest V} {a b v : V} (ha : F.IsAncestor a v)
    (hb : F.IsAncestor b v) : F.IsAncestor a b ∨ F.IsAncestor b a := by
  rcases ha with ⟨m₁, rfl⟩
  rcases hb with ⟨m₂, rfl⟩
  rcases le_total m₁ m₂ with hle | hle
  · right
    exact ⟨m₂ - m₁, by rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle]⟩
  · left
    exact ⟨m₁ - m₂, by rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle]⟩

/-- The underlying undirected simple graph of a rooted forest. -/
@[expose] def toSimpleGraph : SimpleGraph V where
  Adj u v := u ≠ v ∧ (F.parent u = v ∨ F.parent v = u)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Adjacency characterization of `RootedForest.toSimpleGraph`. -/
theorem toSimpleGraph_adj (u v : V) :
    F.toSimpleGraph.Adj u v ↔ u ≠ v ∧ (F.parent u = v ∨ F.parent v = u) :=
  Iff.rfl

/-- The underlying graph of a `RootedForest` is acyclic. -/
theorem toSimpleGraph_isAcyclic : F.toSimpleGraph.IsAcyclic := by
  intro v c hc
  have hlen : 3 ≤ c.length := hc.three_le_length
  have hne_univ : (Finset.univ : Finset (Fin c.length)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ :=
    Finset.exists_max_image Finset.univ (fun j : Fin c.length => F.rank (c.getVert j.1)) hne_univ
  have hi : ∀ j : Fin c.length, F.rank (c.getVert j.1) ≤ F.rank (c.getVert i.1) := fun j =>
    hi j (Finset.mem_univ j)
  let j₁ : ℕ := (i.1 + c.length - 1) % c.length
  let j₂ : ℕ := (i.1 + 1) % c.length
  have hj₁_lt : j₁ < c.length := Nat.mod_lt _ (by omega)
  have hj₂_lt : j₂ < c.length := Nat.mod_lt _ (by omega)
  let u := c.getVert i.1
  let a := c.getVert j₁
  let b := c.getVert j₂
  have hadj₁ : F.toSimpleGraph.Adj a u := by
    by_cases hi0 : i.1 = 0
    · have hj1_eq : j₁ = c.length - 1 := by
        simp [j₁, hi0, Nat.mod_eq_of_lt (by omega : c.length - 1 < c.length)]
      have ha : a = c.getVert (c.length - 1) := by simp [a, hj1_eq]
      have hu : u = c.getVert c.length := by simp [u, hi0, Walk.getVert_length, Walk.getVert_zero]
      rw [ha, hu]
      have h := c.adj_getVert_succ (by omega : c.length - 1 < c.length)
      rwa [show c.length - 1 + 1 = c.length by omega] at h
    · have hj1_eq : j₁ = i.1 - 1 := by
        have : i.1 + c.length - 1 = c.length + (i.1 - 1) := by omega
        rw [show j₁ = (i.1 + c.length - 1) % c.length from rfl, this,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have ha : a = c.getVert (i.1 - 1) := by simp [a, hj1_eq]
      rw [ha]
      have h := c.adj_getVert_succ (by omega : i.1 - 1 < c.length)
      rwa [show i.1 - 1 + 1 = i.1 by omega] at h
  have hadj₂ : F.toSimpleGraph.Adj u b := by
    by_cases hilast : i.1 + 1 = c.length
    · have hj2_eq : j₂ = 0 := by simp [j₂, hilast]
      have hb : b = c.getVert c.length := by
        simp [b, hj2_eq, Walk.getVert_length, Walk.getVert_zero]
      rw [hb]
      have h := c.adj_getVert_succ i.2
      rwa [hilast] at h
    · have hj2_eq : j₂ = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
      have hb : b = c.getVert (i.1 + 1) := by simp [b, hj2_eq]
      rw [hb]
      exact c.adj_getVert_succ i.2
  have hab_ne : a ≠ b := by
    have hnd : c.support.tail.Nodup := hc.support_nodup
    have hne_idx : j₁ ≠ j₂ := by
      intro heq
      have h1 : (i.1 + 1) % c.length = (i.1 + c.length - 1) % c.length := heq.symm
      by_cases h0 : i.1 = 0
      · rw [h0] at h1; simp only [zero_add] at h1
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
      · by_cases hlast : i.1 + 1 = c.length
        · rw [hlast, Nat.mod_self] at h1
          have : i.1 + c.length - 1 = c.length + (i.1 - 1) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h1; omega
        · have : i.1 + c.length - 1 = c.length + (i.1 - 1) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)] at h1; omega
    have hget : ∀ m : ℕ, m < c.length →
        c.getVert m = c.support.tail[(m + c.length - 1) % c.length]'(by
          rw [List.length_tail, Walk.length_support]; exact Nat.mod_lt _ (by omega)) := by
      intro m hm
      by_cases hm0 : m = 0
      · subst hm0
        have heq : (0 + c.length - 1) % c.length = c.length - 1 := by
          simp [Nat.mod_eq_of_lt (by omega : c.length - 1 < c.length)]
        simp only [heq, Walk.getVert_zero, List.getElem_tail]
        have : c.length - 1 + 1 = c.length := by omega
        rw [← Walk.getVert_eq_support_getElem c (by omega : c.length - 1 + 1 ≤ c.length),
          this, Walk.getVert_length]
      · have heq : (m + c.length - 1) % c.length = m - 1 := by
          have : m + c.length - 1 = c.length + (m - 1) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        simp only [heq, List.getElem_tail]
        rw [← Walk.getVert_eq_support_getElem c (by omega : m - 1 + 1 ≤ c.length)]
        congr 1; omega
    intro hab
    have h1 := hget j₁ hj₁_lt
    have h2 := hget j₂ hj₂_lt
    change a = _ at h1
    change b = _ at h2
    rw [hab] at h1
    have heq_idx := (List.Nodup.getElem_inj_iff hnd).mp (h1.symm.trans h2)
    have hinj : ∀ x y, x < c.length → y < c.length →
        (x + c.length - 1) % c.length = (y + c.length - 1) % c.length → x = y := by
      intro x y hx hy hxy
      have hx' : (x + c.length - 1 + 1) % c.length = x := by
        rw [show x + c.length - 1 + 1 = x + c.length by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hx]
      have hy' : (y + c.length - 1 + 1) % c.length = y := by
        rw [show y + c.length - 1 + 1 = y + c.length by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hy]
      rw [← hx', ← hy', ← Nat.mod_add_mod, hxy, Nat.mod_add_mod]
    exact hne_idx (hinj j₁ j₂ hj₁_lt hj₂_lt heq_idx)
  have hpa : F.parent u = a := by
    rcases hadj₁.2 with h1 | h2
    · rcases F.parent_eq_or_rank_dec a with ha | hdec
      · exact False.elim (hadj₁.1 (ha.symm.trans h1))
      · have hle : F.rank a ≤ F.rank u := hi ⟨j₁, hj₁_lt⟩
        rw [h1] at hdec; change F.rank u + 1 = F.rank a at hdec; omega
    · exact h2
  have hpb : F.parent u = b := by
    rcases hadj₂.2 with h1 | h2
    · exact h1
    · rcases F.parent_eq_or_rank_dec b with hb | hdec
      · exact False.elim (hadj₂.1 (hb.symm.trans h2).symm)
      · have hle : F.rank b ≤ F.rank u := hi ⟨j₂, hj₂_lt⟩
        rw [h2] at hdec; change F.rank u + 1 = F.rank b at hdec; omega
  exact hab_ne (hpa.symm.trans hpb)

end RootedForest

/-! ### Treedepth, depth-`d` forests, and modulators -/

section TreedepthAndModulators

variable {V : Type*}

/-- A graph `G` has *treedepth at most `d`* if it admits a rooted elimination forest of depth
bound `≤ d` in which every edge of `G` connects an ancestor and a descendant. -/
@[expose] def HasTreedepthLe (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∃ F : RootedForest V, F.depthBound ≤ d ∧
    ∀ {u v : V}, G.Adj u v → F.IsAncestor u v ∨ F.IsAncestor v u

/-- Every finite graph has treedepth at most `Nat.card V`. -/
theorem hasTreedepthLe_card [Finite V] (G : SimpleGraph V) :
    HasTreedepthLe G (Nat.card V) := by
  classical
  have e : V ≃ Fin (Nat.card V) := Finite.equivFin V
  let p : V → V := fun v =>
    if h : (e v).1 = 0 then v else e.symm ⟨(e v).1 - 1, by omega⟩
  have hiter : ∀ (m : ℕ) (v : V), (e (p^[m] v)).1 = (e v).1 - m := by
    intro m
    induction m with
    | zero => intro v; simp
    | succ m ih =>
      intro v
      rw [Function.iterate_succ_apply']
      set x := p^[m] v
      have hx_eq : (e x).1 = (e v).1 - m := ih v
      dsimp only [p]
      split_ifs with hx
      · omega
      · rw [e.apply_symm_apply]; change (e x).1 - 1 = (e v).1 - (m + 1); omega
  let F : RootedForest V := {
    parent := p
    depthBound := Nat.card V
    reachesRoot := fun v => by
      refine ⟨(e v).1, (e v).2, ?_⟩
      have h0 : (e (p^[(e v).1] v)).1 = 0 := by rw [hiter]; omega
      simp only [p, h0, ↓reduceDIte]
  }
  refine ⟨F, le_rfl, fun {u v} _ => ?_⟩
  have hanc : ∀ a b : V, (e a).1 ≤ (e b).1 → F.IsAncestor a b := fun a b hle => by
    refine ⟨(e b).1 - (e a).1, e.injective (Fin.ext ?_)⟩
    change (e (p^[(e b).1 - (e a).1] b)).1 = (e a).1
    rw [hiter]; omega
  rcases le_total (e u).1 (e v).1 with h | h
  · exact Or.inl (hanc u v h)
  · exact Or.inr (hanc v u h)

/-- The *treedepth* of a finite simple graph `G`. -/
noncomputable def treedepth (G : SimpleGraph V) : ℕ :=
  sInf {d : ℕ | HasTreedepthLe G d}

theorem HasTreedepthLe.mono {G : SimpleGraph V} {d₁ d₂ : ℕ}
    (h : HasTreedepthLe G d₁) (hd : d₁ ≤ d₂) : HasTreedepthLe G d₂ := by
  obtain ⟨F, hF, hedge⟩ := h
  exact ⟨F, hF.trans hd, hedge⟩

theorem treedepth_le_iff [Finite V] {G : SimpleGraph V} {d : ℕ} :
    treedepth G ≤ d ↔ HasTreedepthLe G d := by
  constructor
  · intro hle
    have hmem : HasTreedepthLe G (treedepth G) :=
      Nat.sInf_mem (⟨Nat.card V, hasTreedepthLe_card G⟩ : {m | HasTreedepthLe G m}.Nonempty)
    exact hmem.mono hle
  · intro h
    exact Nat.sInf_le h

theorem hasTreedepthLe_zero_iff {G : SimpleGraph V} :
    HasTreedepthLe G 0 ↔ IsEmpty V := by
  constructor
  · rintro ⟨F, hF, _⟩
    exact ⟨fun v => by obtain ⟨m, hm, _⟩ := F.reachesRoot v; omega⟩
  · intro h
    exact ⟨⟨id, 0, fun v => h.elim v⟩, le_rfl, fun {u} => h.elim u⟩

theorem treedepth_eq_zero_iff [Finite V] {G : SimpleGraph V} :
    treedepth G = 0 ↔ IsEmpty V := by
  rw [← Nat.le_zero, treedepth_le_iff, hasTreedepthLe_zero_iff]

theorem treedepth_of_isEmpty [Finite V] [IsEmpty V] (G : SimpleGraph V) :
    treedepth G = 0 :=
  treedepth_eq_zero_iff.mpr inferInstance

theorem hasTreedepthLe_one_iff {G : SimpleGraph V} :
    HasTreedepthLe G 1 ↔ G = ⊥ := by
  constructor
  · rintro ⟨F, hF, hedge⟩
    ext u v
    simp only [bot_adj, iff_false]
    intro huv
    have hfix : ∀ x : V, F.parent x = x := fun x => by
      obtain ⟨m, hm, hpm⟩ := F.reachesRoot x
      have hm0 : m = 0 := by omega
      simpa [hm0] using hpm
    have hanc_eq : ∀ {a b : V}, F.IsAncestor a b → a = b := fun {a b} ⟨m, hm⟩ => by
      rw [F.iterate_parent_of_eq (hfix b)] at hm; exact hm.symm
    exact huv.ne ((hedge huv).elim hanc_eq fun h => (hanc_eq h).symm)
  · rintro rfl
    exact ⟨⟨id, 1, fun _ => ⟨0, by omega, rfl⟩⟩, le_rfl, fun h => False.elim h⟩

/-- Induced subgraphs do not increase treedepth. -/
theorem HasTreedepthLe.induce {G : SimpleGraph V} {d : ℕ} (S : Set V)
    (h : HasTreedepthLe G d) : HasTreedepthLe (G.induce S) d := by
  classical
  obtain ⟨F, hFd, hedge⟩ := h
  let hasStrictAnc (x : S) : Prop :=
    ∃ m : ℕ, 0 < m ∧ m ≤ F.rank x.1 ∧ F.parent^[m] x.1 ∈ S
  let pS : S → S := fun x =>
    if hx : hasStrictAnc x then
      ⟨F.parent^[Nat.find hx] x.1, (Nat.find_spec hx).2.2⟩
    else x
  have hrank_dec : ∀ x : S, pS x = x ∨ F.rank (pS x).1 + 1 ≤ F.rank x.1 := by
    intro x
    by_cases hx : hasStrictAnc x
    · right
      have hspec := Nat.find_spec hx
      simp only [pS, hx, ↓reduceDIte]
      rw [F.rank_iterate]; omega
    · left; simp [pS, hx]
  have hreach : ∀ k (x : S), F.rank x.1 ≤ k → ∃ m ≤ F.rank x.1, pS (pS^[m] x) = pS^[m] x := by
    intro k
    induction k with
    | zero =>
      intro x hx
      rcases hrank_dec x with hfix | hdec
      · exact ⟨0, Nat.zero_le _, hfix⟩
      · omega
    | succ k ih =>
      intro x hx
      rcases hrank_dec x with hfix | hdec
      · exact ⟨0, Nat.zero_le _, hfix⟩
      · obtain ⟨m, hm, hroot⟩ := ih (pS x) (by omega)
        exact ⟨m + 1, by omega, by simpa [Function.iterate_succ_apply] using hroot⟩
  let FS : RootedForest S := {
    parent := pS
    depthBound := F.depthBound
    reachesRoot := fun x => by
      obtain ⟨m, hm, hroot⟩ := hreach (F.rank x.1) x le_rfl
      exact ⟨m, lt_of_le_of_lt hm (F.rank_lt_depthBound x.1), hroot⟩
  }
  have hanc_lift : ∀ k (a b : S), F.rank b.1 ≤ k → F.IsAncestor a.1 b.1 → FS.IsAncestor a b := by
    intro k
    induction k with
    | zero =>
      intro a b hkb hab
      have h0 : F.parent b.1 = b.1 := (F.rank_eq_zero_iff b.1).mp (Nat.eq_zero_of_le_zero hkb)
      rcases hab with ⟨m, hm⟩
      rw [F.iterate_parent_of_eq h0] at hm
      exact (Subtype.ext hm : b = a) ▸ FS.isAncestor_refl a
    | succ k ih =>
      intro a b hkb hab
      by_cases heq : a = b
      · exact heq ▸ FS.isAncestor_refl a
      · rcases hab with ⟨m, hm⟩
        have hm' : ∃ m' ≤ F.rank b.1, F.parent^[m'] b.1 = a.1 := by
          by_cases hle : m ≤ F.rank b.1
          · exact ⟨m, hle, hm⟩
          · refine ⟨F.rank b.1, le_rfl, ?_⟩
            rw [show m = (m - F.rank b.1) + F.rank b.1 by omega, Function.iterate_add_apply] at hm
            change F.parent^[m - F.rank b.1] (F.rootOf b.1) = a.1 at hm
            rw [F.iterate_parent_of_eq (F.parent_rootOf b.1)] at hm
            exact hm
        obtain ⟨m', hm'le, hm'eq⟩ := hm'
        have hm'pos : 0 < m' := by
          by_contra h0
          have : m' = 0 := by omega
          rw [this, Function.iterate_zero_apply] at hm'eq
          exact heq (Subtype.ext hm'eq.symm)
        have hhas : hasStrictAnc b := ⟨m', hm'pos, hm'le, hm'eq.symm ▸ a.2⟩
        let m₀ := Nat.find hhas
        have hm₀_le : m₀ ≤ m' := Nat.find_min' hhas ⟨hm'pos, hm'le, hm'eq.symm ▸ a.2⟩
        have hpSb : pS b = ⟨F.parent^[m₀] b.1, (Nat.find_spec hhas).2.2⟩ := by
          simp [pS, hhas, m₀]
        have hstep : FS.IsAncestor (pS b) b := ⟨1, rfl⟩
        have hanc_next : F.IsAncestor a.1 (pS b).1 := by
          refine ⟨m' - m₀, ?_⟩
          rw [hpSb, ← Function.iterate_add_apply, Nat.sub_add_cancel hm₀_le, hm'eq]
        have hdec : F.rank (pS b).1 + 1 ≤ F.rank b.1 := by
          rw [hpSb, F.rank_iterate]; have := (Nat.find_spec hhas).1; omega
        exact (ih a (pS b) (by omega) hanc_next).trans hstep
  refine ⟨FS, hFd, fun {x y} hxy => ?_⟩
  rcases hedge hxy with h | h
  · exact Or.inl (hanc_lift (F.rank y.1) x y le_rfl h)
  · exact Or.inr (hanc_lift (F.rank x.1) y x le_rfl h)

theorem treedepth_induce_le [Finite V] (G : SimpleGraph V) (S : Set V) :
    treedepth (G.induce S) ≤ treedepth G :=
  treedepth_le_iff.mpr ((treedepth_le_iff.mp le_rfl).induce S)

/-- Adding `U` on top of an elimination forest of `G - U` increases treedepth by at most `|U|`. -/
theorem treedepth_le_induce_compl_add_ncard [Finite V] (G : SimpleGraph V) (U : Set V) :
    treedepth G ≤ treedepth (G.induce Uᶜ) + U.ncard := by
  classical
  obtain ⟨Fc, hFc_d, hFc_e⟩ := treedepth_le_iff.mp (le_rfl : treedepth (G.induce Uᶜ) ≤ _)
  have hUfin : U.Finite := Set.toFinite U
  have : Finite U := hUfin.to_subtype
  have e : U ≃ Fin U.ncard := by
    have hcard : Nat.card U = U.ncard := Nat.card_coe_set_eq U
    exact (Finite.equivFin U).trans (finCongr hcard)
  let UC := (Uᶜ : Set V)
  by_cases hU0 : U.ncard = 0
  · have hUemp : U = ∅ := (Set.ncard_eq_zero hUfin).mp hU0
    have hmem : ∀ v : V, v ∈ Uᶜ := fun v => by simp [hUemp]
    let p0 : V → V := fun v => (Fc.parent ⟨v, hmem v⟩).1
    have hiter0 : ∀ m (x : UC), p0^[m] x.1 = (Fc.parent^[m] x).1 := by
      intro m; induction m with
      | zero => intro x; rfl
      | succ m ih =>
        intro x
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    let F : RootedForest V := {
      parent := p0
      depthBound := Fc.depthBound
      reachesRoot := fun v => by
        obtain ⟨m, hm, hpm⟩ := Fc.reachesRoot ⟨v, hmem v⟩
        refine ⟨m, hm, ?_⟩
        have h1 := hiter0 m ⟨v, hmem v⟩
        have h2 : p0 (p0^[m] v) = (Fc.parent (Fc.parent^[m] ⟨v, hmem v⟩)).1 := by
          simpa [Function.iterate_succ_apply'] using hiter0 (m + 1) ⟨v, hmem v⟩
        rw [h2, h1, hpm]
    }
    rw [treedepth_le_iff, hU0, add_zero]
    refine ⟨F, hFc_d, fun {u v} huv => ?_⟩
    rcases hFc_e (u := ⟨u, hmem u⟩) (v := ⟨v, hmem v⟩) huv with ⟨m, hm⟩ | ⟨m, hm⟩
    · exact Or.inl ⟨m, (hiter0 m ⟨v, hmem v⟩).trans (congrArg Subtype.val hm)⟩
    · exact Or.inr ⟨m, (hiter0 m ⟨u, hmem u⟩).trans (congrArg Subtype.val hm)⟩
  · have hUpos : 0 < U.ncard := Nat.pos_of_ne_zero hU0
    let bottom : V := (e.symm ⟨U.ncard - 1, by omega⟩).1
    let p : V → V := fun v =>
      if hv : v ∈ U then
        if h0 : (e ⟨v, hv⟩).1 = 0 then v
        else (e.symm ⟨(e ⟨v, hv⟩).1 - 1, by omega⟩).1
      else
        if Fc.parent ⟨v, hv⟩ = ⟨v, hv⟩ then bottom else (Fc.parent ⟨v, hv⟩).1
    have hU_iter : ∀ (m : ℕ) (x : U),
        ∃ y : U, p^[m] x.1 = y.1 ∧ (e y).1 = (e x).1 - m := by
      intro m
      induction m with
      | zero => intro x; exact ⟨x, rfl, by simp⟩
      | succ m ih =>
        intro x
        obtain ⟨y, hy, hey⟩ := ih x
        rw [Function.iterate_succ_apply', hy]
        dsimp only [p]
        simp only [y.2, ↓reduceDIte]
        split_ifs with h0
        · simp only [Subtype.eta] at h0; exact ⟨y, rfl, by omega⟩
        · refine ⟨e.symm ⟨(e y).1 - 1, by omega⟩, rfl, ?_⟩
          rw [e.apply_symm_apply]; change (e y).1 - 1 = (e x).1 - (m + 1); omega
    have hU_anc : ∀ (x y : U), (e x).1 ≤ (e y).1 → ∃ m, p^[m] y.1 = x.1 := by
      intro x y hle
      obtain ⟨z, hz, hez⟩ := hU_iter ((e y).1 - (e x).1) y
      have hzx : z = x := e.injective (Fin.ext (by omega))
      exact ⟨(e y).1 - (e x).1, hz.trans (congrArg Subtype.val hzx)⟩
    have hC_step : ∀ (m : ℕ) (x : UC), m ≤ Fc.rank x → p^[m] x.1 = (Fc.parent^[m] x).1 := by
      intro m
      induction m with
      | zero => intro x _; rfl
      | succ m ih =>
        intro x hle
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih x (by omega)]
        set y : UC := Fc.parent^[m] x
        have hy_not_root : Fc.parent y ≠ y := by
          intro hfix
          have h0 : Fc.rank y = 0 := (Fc.rank_eq_zero_iff y).mpr hfix
          have hr : Fc.rank y = Fc.rank x - m := Fc.rank_iterate m x
          omega
        have hy_not_U : y.1 ∉ U := y.2
        simp [p, hy_not_U, hy_not_root]
    have hC_bottom : ∀ (x : UC), p^[Fc.rank x + 1] x.1 = bottom := by
      intro x
      rw [Function.iterate_succ_apply', hC_step (Fc.rank x) x le_rfl]
      set r : UC := Fc.parent^[Fc.rank x] x
      have hr : Fc.parent r = r := Fc.parent_rootOf x
      have hr_not_U : r.1 ∉ U := r.2
      simp [p, hr_not_U, hr]
    let F : RootedForest V := {
      parent := p
      depthBound := Fc.depthBound + U.ncard
      reachesRoot := fun v => by
        by_cases hv : v ∈ U
        · obtain ⟨z, hz, hez⟩ := hU_iter (e ⟨v, hv⟩).1 ⟨v, hv⟩
          have hz0 : (e z).1 = 0 := by omega
          refine ⟨(e ⟨v, hv⟩).1, by have := (e ⟨v, hv⟩).2; omega, ?_⟩
          rw [hz]; simp [p, z.2, hz0]
        · let x : UC := ⟨v, hv⟩
          obtain ⟨z, hz, hez⟩ := hU_iter (U.ncard - 1) (e.symm ⟨U.ncard - 1, by omega⟩)
          have hz0 : (e z).1 = 0 := by rw [hez, e.apply_symm_apply]; omega
          refine ⟨(U.ncard - 1) + (Fc.rank x + 1), by have := Fc.rank_lt_depthBound x; omega, ?_⟩
          rw [Function.iterate_add_apply, hC_bottom x, hz]
          simp [p, z.2, hz0]
    }
    rw [treedepth_le_iff]
    refine ⟨F, by change Fc.depthBound + U.ncard ≤ _; omega, fun {u v} huv => ?_⟩
    by_cases hu : u ∈ U
    · by_cases hv : v ∈ U
      · rcases le_total (e ⟨u, hu⟩).1 (e ⟨v, hv⟩).1 with hle | hle
        · exact Or.inl (hU_anc ⟨u, hu⟩ ⟨v, hv⟩ hle)
        · exact Or.inr (hU_anc ⟨v, hv⟩ ⟨u, hu⟩ hle)
      · left
        have h1 : F.IsAncestor u bottom :=
          hU_anc ⟨u, hu⟩ (e.symm ⟨U.ncard - 1, by omega⟩) (by
            rw [e.apply_symm_apply]; change (e ⟨u, hu⟩).1 ≤ U.ncard - 1
            have := (e ⟨u, hu⟩).2; omega)
        have h2 : F.IsAncestor bottom v := ⟨Fc.rank (⟨v, hv⟩ : UC) + 1, hC_bottom ⟨v, hv⟩⟩
        exact h1.trans h2
    · by_cases hv : v ∈ U
      · right
        have h1 : F.IsAncestor v bottom :=
          hU_anc ⟨v, hv⟩ (e.symm ⟨U.ncard - 1, by omega⟩) (by
            rw [e.apply_symm_apply]; change (e ⟨v, hv⟩).1 ≤ U.ncard - 1
            have := (e ⟨v, hv⟩).2; omega)
        have h2 : F.IsAncestor bottom u := ⟨Fc.rank (⟨u, hu⟩ : UC) + 1, hC_bottom ⟨u, hu⟩⟩
        exact h1.trans h2
      · have hancC : ∀ (a b : UC), Fc.IsAncestor a b → F.IsAncestor a.1 b.1 := by
          rintro a b ⟨m, hm⟩
          by_cases hle : m ≤ Fc.rank b
          · exact ⟨m, (hC_step m b hle).trans (congrArg Subtype.val hm)⟩
          · refine ⟨Fc.rank b, (hC_step (Fc.rank b) b le_rfl).trans ?_⟩
            rw [show m = (m - Fc.rank b) + Fc.rank b by omega, Function.iterate_add_apply] at hm
            change Fc.parent^[m - Fc.rank b] (Fc.rootOf b) = a at hm
            rw [Fc.iterate_parent_of_eq (Fc.parent_rootOf b)] at hm
            exact congrArg Subtype.val hm
        rcases hFc_e (u := ⟨u, hu⟩) (v := ⟨v, hv⟩) huv with h | h
        · exact Or.inl (hancC _ _ h)
        · exact Or.inr (hancC _ _ h)

/-- Treedepth of a graph is bounded by `d` if every connected component has treedepth `≤ d`. -/
theorem treedepth_le_of_connectedComponent [Finite V] {G : SimpleGraph V} {d : ℕ}
    (h : ∀ C : G.ConnectedComponent, treedepth (G.induce C.supp) ≤ d) :
    treedepth G ≤ d := by
  classical
  have hex : ∀ C : G.ConnectedComponent,
      ∃ F : RootedForest C.supp, F.depthBound ≤ d ∧
        ∀ {u v : C.supp}, (G.induce C.supp).Adj u v → F.IsAncestor u v ∨ F.IsAncestor v u :=
    fun C => treedepth_le_iff.mp (h C)
  let FC (C : G.ConnectedComponent) := (hex C).choose
  have hFC_d : ∀ C, (FC C).depthBound ≤ d := fun C => (hex C).choose_spec.1
  have hFC_e : ∀ C {u v : C.supp}, (G.induce C.supp).Adj u v →
      (FC C).IsAncestor u v ∨ (FC C).IsAncestor v u := fun C => (hex C).choose_spec.2
  let p : V → V := fun v => ((FC (G.connectedComponentMk v)).parent ⟨v, rfl⟩).1
  have hp_eq : ∀ (C : G.ConnectedComponent) (y : C.supp), p y.1 = ((FC C).parent y).1 := by
    intro C ⟨w, hw⟩
    dsimp only [p]
    have hw' : G.connectedComponentMk w = C := hw
    cases hw'
    rfl
  have hiter : ∀ (m : ℕ) (C : G.ConnectedComponent) (x : C.supp),
      p^[m] x.1 = ((FC C).parent^[m] x).1 := by
    intro m
    induction m with
    | zero => intro C x; rfl
    | succ m ih =>
      intro C x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih C x, hp_eq]
  let F : RootedForest V := {
    parent := p
    depthBound := d
    reachesRoot := fun v => by
      let C := G.connectedComponentMk v
      obtain ⟨m, hm, hpm⟩ := (FC C).reachesRoot ⟨v, rfl⟩
      refine ⟨m, lt_of_lt_of_le hm (hFC_d C), ?_⟩
      have h1 : p^[m] v = ((FC C).parent^[m] ⟨v, rfl⟩).1 := hiter m C ⟨v, rfl⟩
      have h2 : p (p^[m] v) = ((FC C).parent ((FC C).parent^[m] ⟨v, rfl⟩)).1 := by
        simpa [Function.iterate_succ_apply'] using hiter (m + 1) C ⟨v, rfl⟩
      rw [h2, h1, hpm]
  }
  rw [treedepth_le_iff]
  refine ⟨F, le_rfl, fun {u v} huv => ?_⟩
  let C := G.connectedComponentMk u
  have hvC : v ∈ C.supp := (ConnectedComponent.sound huv.reachable).symm
  rcases hFC_e C (u := ⟨u, rfl⟩) (v := ⟨v, hvC⟩) huv with ⟨m, hm⟩ | ⟨m, hm⟩
  · exact Or.inl ⟨m, (hiter m C ⟨v, hvC⟩).trans (congrArg Subtype.val hm)⟩
  · exact Or.inr ⟨m, (hiter m C ⟨u, rfl⟩).trans (congrArg Subtype.val hm)⟩

/-- Deleting the unique root of an elimination tree of a connected graph lowers treedepth by 1. -/
private lemma exists_root_treedepth_le_pred [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) {d : ℕ} (htd : treedepth G ≤ d + 1) :
    ∃ r : V, treedepth (G.induce ({r} : Set V)ᶜ) ≤ d := by
  classical
  obtain ⟨F, hFd, hFe⟩ := treedepth_le_iff.mp htd
  obtain ⟨v₀⟩ := hconn.nonempty
  let r : V := F.rootOf v₀
  have hroot_all : ∀ v : V, F.rootOf v = r := fun v => by
    obtain ⟨w⟩ := hconn v v₀
    induction w with
    | nil => rfl
    | @cons a b _ hab _ ih =>
      rcases hFe hab with h | h
      · exact h.rootOf_eq.trans ih
      · exact h.rootOf_eq.symm.trans ih
  refine ⟨r, treedepth_le_iff.mpr ?_⟩
  let p' : ({r}ᶜ : Set V) → ({r}ᶜ : Set V) := fun x =>
    if h : F.parent x.1 = r then x else ⟨F.parent x.1, h⟩
  have hnot_root : ∀ x : ({r}ᶜ : Set V), F.parent x.1 ≠ x.1 := fun x hx =>
    x.2 ((F.rootOf_eq_self hx).symm.trans (hroot_all x.1))
  have hrank_pos : ∀ x : ({r}ᶜ : Set V), 1 ≤ F.rank x.1 := fun x =>
    Nat.pos_of_ne_zero (fun h0 => hnot_root x ((F.rank_eq_zero_iff x.1).mp h0))
  have hiter_sub : ∀ (m : ℕ) (x : ({r}ᶜ : Set V)), m < F.rank x.1 →
      (p'^[m] x).1 = F.parent^[m] x.1 := by
    intro m
    induction m with
    | zero => intro x _; rfl
    | succ m ih =>
      intro x hm
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hprev := ih x (by omega)
      set y := p'^[m] x
      have hy_rank : F.rank y.1 = F.rank x.1 - m := by rw [hprev, F.rank_iterate]
      have hpy_ne : F.parent (F.parent^[m] x.1) ≠ r := by
        intro hpr
        have hr_fix : F.parent r = r := F.parent_rootOf v₀
        have h0 : F.rank (F.parent y.1) = 0 :=
          (F.rank_eq_zero_iff _).mpr (by rw [hprev, hpr, hr_fix])
        have hdec := F.rank_parent_add_one (hnot_root y)
        omega
      simp [p', hprev, hpy_ne]
  let F' : RootedForest ({r}ᶜ : Set V) := {
    parent := p'
    depthBound := d
    reachesRoot := fun x => by
      refine ⟨F.rank x.1 - 1, by have := F.rank_lt_depthBound x.1; have := hrank_pos x; omega, ?_⟩
      have hlt : F.rank x.1 - 1 < F.rank x.1 := by have := hrank_pos x; omega
      set y := p'^[F.rank x.1 - 1] x
      have hy_val : y.1 = F.parent^[F.rank x.1 - 1] x.1 := hiter_sub (F.rank x.1 - 1) x hlt
      have hpy : F.parent y.1 = r := by
        have hsucc : (F.rank x.1 - 1).succ = F.rank x.1 := by have := hrank_pos x; omega
        have hstep := Function.iterate_succ_apply' F.parent (F.rank x.1 - 1) x.1
        rw [hsucc] at hstep
        rw [hy_val, ← hstep]
        exact hroot_all x.1
      simp [p', hpy]
  }
  have hanc_lift : ∀ (a b : ({r}ᶜ : Set V)), F.IsAncestor a.1 b.1 → F'.IsAncestor a b := by
    rintro a b ⟨m, hm⟩
    have hm_le : ∃ m' < F.rank b.1, F.parent^[m'] b.1 = a.1 := by
      by_cases hlt : m < F.rank b.1
      · exact ⟨m, hlt, hm⟩
      · exfalso
        have hge : F.rank b.1 ≤ m := by omega
        rw [show m = (m - F.rank b.1) + F.rank b.1 by omega, Function.iterate_add_apply] at hm
        change F.parent^[m - F.rank b.1] (F.rootOf b.1) = a.1 at hm
        rw [F.iterate_parent_of_eq (F.parent_rootOf b.1)] at hm
        exact a.2 (hm.symm.trans (hroot_all b.1))
    obtain ⟨m', hm'lt, hm'eq⟩ := hm_le
    exact ⟨m', Subtype.ext ((hiter_sub m' b hm'lt).trans hm'eq)⟩
  refine ⟨F', le_rfl, fun {x y} hxy => ?_⟩
  rcases hFe hxy with h | h
  · exact Or.inl (hanc_lift x y h)
  · exact Or.inr (hanc_lift y x h)

/-- A simple graph `G` is a *forest of depth at most `d`* if it is the underlying graph of some
rooted forest of depth bound `≤ d`. -/
@[expose] def IsDepthForestLe (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∃ F : RootedForest V, F.depthBound ≤ d ∧ G = F.toSimpleGraph

theorem IsDepthForestLe.hasTreedepthLe {G : SimpleGraph V} {d : ℕ}
    (h : IsDepthForestLe G d) : HasTreedepthLe G d := by
  obtain ⟨F, hFd, rfl⟩ := h
  refine ⟨F, hFd, fun {u v} huv => ?_⟩
  rcases huv.2 with h1 | h2
  · exact Or.inr ⟨1, by simpa using h1⟩
  · exact Or.inl ⟨1, by simpa using h2⟩

theorem IsDepthForestLe.isAcyclic {G : SimpleGraph V} {d : ℕ}
    (h : IsDepthForestLe G d) : G.IsAcyclic := by
  obtain ⟨F, _, rfl⟩ := h
  exact F.toSimpleGraph_isAcyclic

theorem IsDepthForestLe.mono {G : SimpleGraph V} {d₁ d₂ : ℕ}
    (h : IsDepthForestLe G d₁) (hd : d₁ ≤ d₂) : IsDepthForestLe G d₂ := by
  obtain ⟨F, hFd, rfl⟩ := h
  exact ⟨F, hFd.trans hd, rfl⟩

theorem isDepthForestLe_bot_one : IsDepthForestLe (⊥ : SimpleGraph V) 1 := by
  refine ⟨⟨id, 1, fun _ => ⟨0, by omega, rfl⟩⟩, le_rfl, ?_⟩
  ext u v; simp only [bot_adj, RootedForest.toSimpleGraph, id_eq, false_iff, not_and]
  intro hne h
  rcases h with h1 | h2
  · exact hne h1
  · exact hne h2.symm

theorem isDepthForestLe_one_iff {G : SimpleGraph V} :
    IsDepthForestLe G 1 ↔ G = ⊥ :=
  ⟨fun h => hasTreedepthLe_one_iff.mp h.hasTreedepthLe, fun h => h ▸ isDepthForestLe_bot_one⟩

/-- A graph has treedepth at most `2` iff it is a forest of depth at most `2` (stars and isolated
vertices, `arXiv:2208.12543` line 1411). -/
theorem hasTreedepthLe_two_iff_isDepthForestLe_two {G : SimpleGraph V} :
    HasTreedepthLe G 2 ↔ IsDepthForestLe G 2 := by
  classical
  refine ⟨fun ⟨F, hFd, hFe⟩ => ?_, IsDepthForestLe.hasTreedepthLe⟩
  have hiter1 : ∀ (k : ℕ) (v : V), F.parent^[k + 1] v = F.rootOf v := fun k v => by
    have hlt := F.rank_lt_depthBound v
    have hle : F.rank v ≤ 1 := by omega
    have hr1 : F.parent v = F.rootOf v := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
      · have hp := (F.rank_eq_zero_iff v).mp h0
        rw [hp, F.rootOf_eq_self hp]
      · simp [RootedForest.rootOf, h1]
    rw [Function.iterate_succ_apply, hr1, F.iterate_parent_of_eq (F.parent_rootOf v)]
  have hG_root : ∀ {u v : V}, G.Adj u v → u = F.rootOf v ∨ v = F.rootOf u := fun {u v} huv => by
    rcases hFe huv with ⟨m, hm⟩ | ⟨m, hm⟩
    · cases m with
      | zero => exact False.elim (huv.ne hm.symm)
      | succ m => rw [hiter1] at hm; exact Or.inl hm.symm
    · cases m with
      | zero => exact False.elim (huv.ne hm)
      | succ m => rw [hiter1] at hm; exact Or.inr hm.symm
  let pG : V → V := fun v => if G.Adj v (F.rootOf v) then F.rootOf v else v
  have hpG_root : ∀ v : V, pG (F.rootOf v) = F.rootOf v := fun v => by
    have hrr : F.rootOf (F.rootOf v) = F.rootOf v := F.rootOf_eq_self (F.parent_rootOf v)
    simp [pG, hrr]
  let FG : RootedForest V := {
    parent := pG
    depthBound := 2
    reachesRoot := fun v => by
      by_cases hv : G.Adj v (F.rootOf v)
      · exact ⟨1, by omega, by simp [pG, hv, hpG_root v]⟩
      · exact ⟨0, by omega, by simp [pG, hv]⟩
  }
  refine ⟨FG, le_rfl, ?_⟩
  ext u v
  constructor
  · intro huv
    refine ⟨huv.ne, ?_⟩
    rcases hG_root huv with rfl | rfl
    · right; simp [FG, pG, huv.symm]
    · left; simp [FG, pG, huv]
  · rintro ⟨hne, h | h⟩
    · dsimp only [FG, pG] at h
      split_ifs at h with hu
      · exact h ▸ hu
      · exact False.elim (hne h)
    · dsimp only [FG, pG] at h
      split_ifs at h with hv
      · exact (h ▸ hv).symm
      · exact False.elim (hne h.symm)

/-- `W` is a *modulator to treedepth `d`* in `G` if `G - W` has treedepth at most `d`. -/
@[expose] def IsModToTreedepth (d : ℕ) (G : SimpleGraph V) (W : Set V) : Prop :=
  HasTreedepthLe (G.induce Wᶜ) d

/-- `W` is a *modulator to a depth-`d` forest* if `G - W` is a forest of depth at most `d`. -/
@[expose] def IsModToDepthForest (d : ℕ) (G : SimpleGraph V) (W : Set V) : Prop :=
  IsDepthForestLe (G.induce Wᶜ) d

/-- The minimum size of a modulator to a graph of treedepth at most `d`. -/
noncomputable def modToTreedepthNum (d : ℕ) (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ W : Set V, W.ncard ≤ k ∧ IsModToTreedepth d G W}

/-- The minimum size of a modulator to a forest of depth at most `d`. -/
noncomputable def modToDepthForestNum (d : ℕ) (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ W : Set V, W.ncard ≤ k ∧ IsModToDepthForest d G W}

theorem isModToDepthForest_univ (d : ℕ) (G : SimpleGraph V) :
    IsModToDepthForest d G Set.univ := by
  have : IsEmpty (Set.univᶜ : Set V) := by rw [Set.compl_univ]; infer_instance
  refine ⟨⟨id, 0, fun x => isEmptyElim x⟩, Nat.zero_le d, ?_⟩
  ext x; exact isEmptyElim x

theorem isModToTreedepth_univ (d : ℕ) (G : SimpleGraph V) :
    IsModToTreedepth d G Set.univ :=
  (isModToDepthForest_univ d G).hasTreedepthLe

theorem modToTreedepthNum_le_iff (d : ℕ) {G : SimpleGraph V} {k : ℕ} :
    modToTreedepthNum d G ≤ k ↔ ∃ W : Set V, W.ncard ≤ k ∧ IsModToTreedepth d G W := by
  constructor
  · intro hle
    have hne : {m : ℕ | ∃ W : Set V, W.ncard ≤ m ∧ IsModToTreedepth d G W}.Nonempty :=
      ⟨(Set.univ : Set V).ncard, Set.univ, le_rfl, isModToTreedepth_univ d G⟩
    obtain ⟨W, hWcard, hWmod⟩ := Nat.sInf_mem hne
    exact ⟨W, hWcard.trans hle, hWmod⟩
  · intro h
    exact Nat.sInf_le h

theorem modToDepthForestNum_le_iff (d : ℕ) {G : SimpleGraph V} {k : ℕ} :
    modToDepthForestNum d G ≤ k ↔ ∃ W : Set V, W.ncard ≤ k ∧ IsModToDepthForest d G W := by
  constructor
  · intro hle
    have hne : {m : ℕ | ∃ W : Set V, W.ncard ≤ m ∧ IsModToDepthForest d G W}.Nonempty :=
      ⟨(Set.univ : Set V).ncard, Set.univ, le_rfl, isModToDepthForest_univ d G⟩
    obtain ⟨W, hWcard, hWmod⟩ := Nat.sInf_mem hne
    exact ⟨W, hWcard.trans hle, hWmod⟩
  · intro h
    exact Nat.sInf_le h

theorem modToTreedepthNum_le_modToDepthForestNum (d : ℕ) (G : SimpleGraph V) :
    modToTreedepthNum d G ≤ modToDepthForestNum d G := by
  rw [modToTreedepthNum_le_iff]
  obtain ⟨W, hWcard, hWmod⟩ := (modToDepthForestNum_le_iff d (G := G)).mp le_rfl
  exact ⟨W, hWcard, hWmod.hasTreedepthLe⟩

theorem modToTreedepthNum_two_eq_modToDepthForestNum_two (G : SimpleGraph V) :
    modToTreedepthNum 2 G = modToDepthForestNum 2 G := by
  apply le_antisymm (modToTreedepthNum_le_modToDepthForestNum 2 G)
  rw [modToDepthForestNum_le_iff]
  obtain ⟨W, hWcard, hWmod⟩ := (modToTreedepthNum_le_iff 2 (G := G)).mp le_rfl
  exact ⟨W, hWcard, hasTreedepthLe_two_iff_isDepthForestLe_two.mp hWmod⟩

theorem feedbackVertexNum_toNat_le_modToDepthForestNum (d : ℕ) [Finite V] (G : SimpleGraph V) :
    G.feedbackVertexNum.toNat ≤ modToDepthForestNum d G := by
  obtain ⟨W, hWcard, hWmod⟩ := (modToDepthForestNum_le_iff d (G := G)).mp le_rfl
  have hfvs : G.IsFeedbackVertexSet W := SimpleGraph.isFeedbackVertexSet_iff.mpr hWmod.isAcyclic
  have hle : G.feedbackVertexNum ≤ W.encard := hfvs.feedbackVertexNum_le
  have hfin : W.Finite := Set.toFinite W
  rw [← hfin.cast_ncard_eq] at hle
  exact (ENat.toNat_le_of_le_natCast hle).trans hWcard

theorem isModToTreedepth_one_iff_isVertexCover {G : SimpleGraph V} {W : Set V} :
    IsModToTreedepth 1 G W ↔ G.IsVertexCover W := by
  rw [IsModToTreedepth, hasTreedepthLe_one_iff]
  constructor
  · intro h u v huv
    by_contra hnot
    push Not at hnot
    have hadj : (G.induce Wᶜ).Adj ⟨u, hnot.1⟩ ⟨v, hnot.2⟩ := huv
    rw [h] at hadj
    exact hadj
  · intro h
    ext ⟨u, hu⟩ ⟨v, hv⟩
    simp only [induce_adj, bot_adj, iff_false]
    intro huv
    exact (h huv).elim hu hv

theorem modToTreedepthNum_one_eq_vertexCoverNum [Finite V] (G : SimpleGraph V) :
    modToTreedepthNum 1 G = G.vertexCoverNum.toNat := by
  apply le_antisymm
  · obtain ⟨W, hWenc, hWvc⟩ := G.vertexCoverNum_exists
    rw [modToTreedepthNum_le_iff]
    refine ⟨W, ?_, isModToTreedepth_one_iff_isVertexCover.mpr hWvc⟩
    have hfin : W.Finite := Set.toFinite W
    rw [← hfin.cast_ncard_eq] at hWenc
    exact le_of_eq (by rw [← hWenc]; exact ENat.toNat_natCast W.ncard)
  · obtain ⟨W, hWcard, hWmod⟩ := (modToTreedepthNum_le_iff 1 (G := G)).mp le_rfl
    have hvc : G.IsVertexCover W := isModToTreedepth_one_iff_isVertexCover.mp hWmod
    have hle : G.vertexCoverNum ≤ W.encard := hvc.vertexCoverNum_le
    have hfin : W.Finite := Set.toFinite W
    rw [← hfin.cast_ncard_eq] at hle
    exact (ENat.toNat_le_of_le_natCast hle).trans hWcard

theorem treedepth_le_modToTreedepthNum_add (d : ℕ) [Finite V] (G : SimpleGraph V) :
    treedepth G ≤ modToTreedepthNum d G + d := by
  obtain ⟨W, hWcard, hWmod⟩ := (modToTreedepthNum_le_iff d (G := G)).mp le_rfl
  have htd : treedepth (G.induce Wᶜ) ≤ d := treedepth_le_iff.mpr hWmod
  have hdel := treedepth_le_induce_compl_add_ncard G W
  omega

theorem modToTreedepthNum_zero_eq_card (G : SimpleGraph V) :
    modToTreedepthNum 0 G = Nat.card V := by
  apply le_antisymm
  · rw [modToTreedepthNum_le_iff]
    exact ⟨Set.univ, by rw [Set.ncard_univ], isModToTreedepth_univ 0 G⟩
  · obtain ⟨W, hWcard, hWmod⟩ := (modToTreedepthNum_le_iff 0 (G := G)).mp le_rfl
    have hemp : IsEmpty (Wᶜ : Set V) := hasTreedepthLe_zero_iff.mp hWmod
    have hWuniv : W = Set.univ := by
      ext v; simp only [Set.mem_univ, iff_true]; by_contra hv; exact hemp.false ⟨v, hv⟩
    rwa [hWuniv, Set.ncard_univ] at hWcard

end TreedepthAndModulators

/-! ### `d`-fold vertex cover and `k`-fat elimination trees -/

section DFoldVertexCover

/-- Inductive predicate `HasDFoldVertexCoverLe d G k`:
* `d = 0`: `W` is empty;
* `d + 1`: there exists `U ⊆ W` with `|U| ≤ k` such that every connected component of `G - U`
  satisfies `HasDFoldVertexCoverLe d · k`. -/
def HasDFoldVertexCoverLe : ∀ (_d : ℕ) {W : Type} [Finite W], SimpleGraph W → ℕ → Prop
  | 0, W, _, _, _ => IsEmpty W
  | d + 1, W, _, G, k =>
      ∃ U : Set W, U.ncard ≤ k ∧
        ∀ C : (G.induce Uᶜ).ConnectedComponent,
          HasDFoldVertexCoverLe d ((G.induce Uᶜ).induce C.supp) k

theorem hasDFoldVertexCoverLe_one_iff {W : Type} [Finite W] {G : SimpleGraph W} {k : ℕ} :
    HasDFoldVertexCoverLe 1 G k ↔ Nat.card W ≤ k := by
  constructor
  · rintro ⟨U, hUcard, hC⟩
    have hU : U = Set.univ := by
      ext v; simp only [Set.mem_univ, iff_true]; by_contra hv
      exact (hC ((G.induce Uᶜ).connectedComponentMk ⟨v, hv⟩)).false ⟨⟨v, hv⟩, rfl⟩
    rwa [hU, Set.ncard_univ] at hUcard
  · intro hcard
    exact ⟨Set.univ, by rwa [Set.ncard_univ], fun _ => ⟨fun ⟨⟨v, hv⟩, _⟩ => hv (Set.mem_univ v)⟩⟩

theorem HasDFoldVertexCoverLe.mono_k :
    ∀ {d : ℕ} {W : Type} [Finite W] {G : SimpleGraph W} {k₁ k₂ : ℕ},
      HasDFoldVertexCoverLe d G k₁ → k₁ ≤ k₂ → HasDFoldVertexCoverLe d G k₂
  | 0, _, _, _, _, _, h, _ => h
  | _ + 1, _, _, _, _, _, ⟨U, hU, hC⟩, hk => ⟨U, hU.trans hk, fun C => (hC C).mono_k hk⟩

theorem hasDFoldVertexCoverLe_card {d : ℕ} (hd : 1 ≤ d) {W : Type} [Finite W]
    (G : SimpleGraph W) : HasDFoldVertexCoverLe d G (Nat.card W) := by
  cases d with
  | zero => omega
  | succ d =>
    refine ⟨Set.univ, by rw [Set.ncard_univ], fun C => ?_⟩
    exact False.elim (by obtain ⟨⟨v, hv⟩, _⟩ := C.exists_rep; exact hv (Set.mem_univ v))

/-- The *`d`-fold vertex cover number* `vc_d(G)` of a finite simple graph `G`. -/
noncomputable def dFoldVertexCoverNum (d : ℕ) {W : Type} [Finite W] (G : SimpleGraph W) : ℕ :=
  sInf {k : ℕ | HasDFoldVertexCoverLe d G k}

theorem dFoldVertexCoverNum_le_iff {d : ℕ} (hd : 1 ≤ d) {W : Type} [Finite W]
    {G : SimpleGraph W} {k : ℕ} :
    dFoldVertexCoverNum d G ≤ k ↔ HasDFoldVertexCoverLe d G k := by
  constructor
  · intro hle
    have hmem : HasDFoldVertexCoverLe d G (dFoldVertexCoverNum d G) :=
      Nat.sInf_mem (⟨Nat.card W, hasDFoldVertexCoverLe_card hd G⟩ :
        {m | HasDFoldVertexCoverLe d G m}.Nonempty)
    exact hmem.mono_k hle
  · intro h
    exact Nat.sInf_le h

/-- **Observation 1 (part 1)** (`obs:d_foldvc_relations`, line 815): `td(G) ≤ d * k`. -/
theorem treedepth_le_mul_of_hasDFoldVertexCoverLe :
    ∀ {d : ℕ} {W : Type} [Finite W] {G : SimpleGraph W} {k : ℕ},
      HasDFoldVertexCoverLe d G k → treedepth G ≤ d * k
  | 0, W, _, G, _, h => by
      have : IsEmpty W := h
      rw [treedepth_of_isEmpty]; exact Nat.zero_le _
  | d + 1, W, _, G, k, ⟨U, hUcard, hC⟩ => by
      have hdel := treedepth_le_induce_compl_add_ncard G U
      have hcomp : treedepth (G.induce Uᶜ) ≤ d * k :=
        treedepth_le_of_connectedComponent fun C =>
          treedepth_le_mul_of_hasDFoldVertexCoverLe (hC C)
      have hmul : (d + 1) * k = d * k + k := by ring
      omega

theorem treedepth_le_mul_dFoldVertexCoverNum {d : ℕ} (hd : 1 ≤ d) {W : Type} [Finite W]
    (G : SimpleGraph W) : treedepth G ≤ d * dFoldVertexCoverNum d G :=
  treedepth_le_mul_of_hasDFoldVertexCoverLe ((dFoldVertexCoverNum_le_iff hd).mp le_rfl)

theorem hasDFoldVertexCoverLe_one_of_connected_treedepth_le :
    ∀ {d : ℕ} {W : Type} [Finite W] {G : SimpleGraph W},
      G.Connected → treedepth G ≤ d → HasDFoldVertexCoverLe d G 1
  | 0, _, _, _, _, htd => treedepth_eq_zero_iff.mp (Nat.eq_zero_of_le_zero htd)
  | d + 1, W, _, G, hconn, htd => by
      obtain ⟨r, hr⟩ := exists_root_treedepth_le_pred hconn htd
      refine ⟨{r}, by rw [Set.ncard_singleton], fun C => ?_⟩
      have hC_conn : ((G.induce ({r} : Set W)ᶜ).induce C.supp).Connected := by
        classical
        have hne : Nonempty C.supp := by obtain ⟨x, hx⟩ := C.exists_rep; exact ⟨⟨x, hx⟩⟩
        refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ => ?_⟩
        obtain ⟨p⟩ := ConnectedComponent.exact (ha.trans hb.symm)
        exact ⟨p.induce C.supp fun x hx =>
          (ConnectedComponent.sound (p.takeUntil x hx).reachable).symm.trans ha⟩
      exact hasDFoldVertexCoverLe_one_of_connected_treedepth_le hC_conn
        ((treedepth_induce_le _ _).trans hr)

/-- **Observation 1 (part 2, sharp form)** (`obs:d_foldvc_relations`, line 815):
`vc_d(G) ≤ max 1 (modToTreedepthNum (d - 1) G)`. -/
theorem dFoldVertexCoverNum_le_max_one_modToTreedepthNum {d : ℕ} (hd : 1 ≤ d)
    {W : Type} [Finite W] (G : SimpleGraph W) :
    dFoldVertexCoverNum d G ≤ max 1 (modToTreedepthNum (d - 1) G) := by
  cases d with
  | zero => omega
  | succ d =>
    rw [Nat.add_sub_cancel, dFoldVertexCoverNum_le_iff (Nat.succ_pos d)]
    obtain ⟨U, hUcard, hUmod⟩ := (modToTreedepthNum_le_iff d (G := G)).mp le_rfl
    refine ⟨U, hUcard.trans (le_max_right 1 _), fun C => ?_⟩
    have hC_conn : ((G.induce Uᶜ).induce C.supp).Connected := by
      classical
      have hne : Nonempty C.supp := by obtain ⟨x, hx⟩ := C.exists_rep; exact ⟨⟨x, hx⟩⟩
      refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ => ?_⟩
      obtain ⟨p⟩ := ConnectedComponent.exact (ha.trans hb.symm)
      exact ⟨p.induce C.supp fun x hx =>
        (ConnectedComponent.sound (p.takeUntil x hx).reachable).symm.trans ha⟩
    exact (hasDFoldVertexCoverLe_one_of_connected_treedepth_le hC_conn
      ((treedepth_induce_le _ _).trans (treedepth_le_iff.mpr hUmod))).mono_k (le_max_left 1 _)

/-- **Observation 1 (exact inequality when modulator is nonempty)**. -/
theorem dFoldVertexCoverNum_le_modToTreedepthNum {d : ℕ} (hd : 1 ≤ d)
    {W : Type} [Finite W] {G : SimpleGraph W} (hpos : 1 ≤ modToTreedepthNum (d - 1) G) :
    dFoldVertexCoverNum d G ≤ modToTreedepthNum (d - 1) G := by
  have h := dFoldVertexCoverNum_le_max_one_modToTreedepthNum hd G
  rwa [max_eq_right hpos] at h

/-- **Boundary witness for Observation 1** (`obs:d_foldvc_relations`, line 815):
For the single-vertex graph `⊥ : SimpleGraph Unit` and `d = 2`, `mod_{td ≤ 1}(G) = 0` while
`vc_2(G) = 1 > 0`. -/
theorem dFoldVertexCoverNum_two_singleton_gt_modToTreedepthNum :
    modToTreedepthNum 1 (⊥ : SimpleGraph Unit) = 0 ∧
    dFoldVertexCoverNum 2 (⊥ : SimpleGraph Unit) = 1 := by
  constructor
  · rw [modToTreedepthNum_one_eq_vertexCoverNum, SimpleGraph.vertexCoverNum_bot]; rfl
  · apply le_antisymm
    · rw [dFoldVertexCoverNum_le_iff (by omega)]
      refine ⟨∅, by simp, fun C => ?_⟩
      rw [hasDFoldVertexCoverLe_one_iff]
      have hcard : Nat.card C.supp ≤ Nat.card Unit :=
        Nat.card_le_card_of_injective (fun x => x.1.1) fun _ _ h => Subtype.ext (Subtype.ext h)
      simpa using hcard
    · by_contra hlt
      have h0 : dFoldVertexCoverNum 2 (⊥ : SimpleGraph Unit) ≤ 0 := by omega
      rw [dFoldVertexCoverNum_le_iff (by omega)] at h0
      obtain ⟨U, hUcard, hC⟩ := h0
      have hU : U = ∅ := (Set.ncard_eq_zero (Set.toFinite U)).mp (Nat.eq_zero_of_le_zero hUcard)
      have hmem : () ∈ Uᶜ := by simp [hU]
      let c := ((⊥ : SimpleGraph Unit).induce Uᶜ).connectedComponentMk ⟨(), hmem⟩
      have h1 := hasDFoldVertexCoverLe_one_iff.mp (hC c)
      have hne : Nonempty c.supp := ⟨⟨⟨(), hmem⟩, rfl⟩⟩
      have hpos : 0 < Nat.card c.supp := Nat.card_pos
      omega

/-- **Observation 1 (`obs:d_foldvc_relations`)**: combined statement. -/
theorem obs_d_foldvc_relations {d : ℕ} (hd : 1 ≤ d) {W : Type} [Finite W] (G : SimpleGraph W) :
    treedepth G ≤ d * dFoldVertexCoverNum d G ∧
      dFoldVertexCoverNum d G ≤ max 1 (modToTreedepthNum (d - 1) G) :=
  ⟨treedepth_le_mul_dFoldVertexCoverNum hd G, dFoldVertexCoverNum_le_max_one_modToTreedepthNum hd G⟩

/-- A *`k`-fat elimination tree* of depth at most `d` for `G` (`arXiv:2208.12543` Section 5,
line 811): a finite rooted tree `(forest, root)` of depth `≤ d` with a partition of `W` into bags
of size `≤ k` such that every edge of `G` connects vertices in ancestor-comparable bags. -/
structure FatElimTree {W : Type} [Finite W] (G : SimpleGraph W) (d k : ℕ) where
  /-- Node type of the underlying rooted tree. -/
  Node : Type
  /-- Finiteness of the tree node set. -/
  [nodeFinite : Finite Node]
  /-- Underlying rooted forest structure on `Node`. -/
  forest : RootedForest Node
  /-- Unique root node of the tree. -/
  root : Node
  /-- Every node reaches `root` (so `forest` is a single rooted tree). -/
  rootOf_eq : ∀ t : Node, forest.rootOf t = root
  /-- Depth bound: at most `d` nodes on any root-to-leaf path. -/
  depth_le : forest.depthBound ≤ d
  /-- Bag assignment partitioning `W` across nodes of the tree. -/
  bag : W → Node
  /-- Bag size bound: each bag has at most `k` vertices. -/
  bag_card_le : ∀ t : Node, (bag ⁻¹' {t}).ncard ≤ k
  /-- Elimination property: adjacent vertices lie in ancestor-comparable bags. -/
  adj_comparable : ∀ {u v : W}, G.Adj u v →
    forest.IsAncestor (bag u) (bag v) ∨ forest.IsAncestor (bag v) (bag u)

/-- Every `k`-fat elimination tree of depth at most `d` witnesses `HasDFoldVertexCoverLe d G k`. -/
theorem hasDFoldVertexCoverLe_of_fatElimTree :
    ∀ {d : ℕ} {W : Type} [Finite W] {G : SimpleGraph W} {k : ℕ},
      Nonempty (FatElimTree G d k) → HasDFoldVertexCoverLe d G k
  | 0, _, _, _, _, ⟨T⟩ => by
      have := T.forest.rank_lt_depthBound T.root
      have := T.depth_le
      omega
  | d + 1, W, _, G, k, ⟨T⟩ => by
      classical
      have := T.nodeFinite
      let U : Set W := T.bag ⁻¹' {T.root}
      refine ⟨U, T.bag_card_le T.root, fun C => ?_⟩
      cases d with
      | zero =>
        refine ⟨fun ⟨⟨v, hv⟩, _⟩ => hv ?_⟩
        have hlt := T.forest.rank_lt_depthBound (T.bag v)
        have h0 : T.forest.rank (T.bag v) = 0 := by have := T.depth_le; omega
        have hp := (T.forest.rank_eq_zero_iff (T.bag v)).mp h0
        exact (T.forest.rootOf_eq_self hp).symm.trans (T.rootOf_eq (T.bag v))
      | succ d' =>
        obtain ⟨⟨v₀, hv₀⟩, hv₀C⟩ := C.exists_rep
        have hroot_fix : T.forest.parent T.root = T.root :=
          T.rootOf_eq T.root ▸ T.forest.parent_rootOf T.root
        have hrank_pos : ∀ t : T.Node, t ≠ T.root → 1 ≤ T.forest.rank t := fun t ht =>
          Nat.pos_of_ne_zero fun h0 => ht ((T.forest.rootOf_eq_self
            ((T.forest.rank_eq_zero_iff t).mp h0)).symm.trans (T.rootOf_eq t))
        let topChild (t : T.Node) : T.Node := T.forest.parent^[T.forest.rank t - 1] t
        have htop_rank : ∀ t : T.Node, t ≠ T.root → T.forest.rank (topChild t) = 1 := fun t ht => by
          dsimp [topChild]; rw [T.forest.rank_iterate]; have := hrank_pos t ht; omega
        have htop_anc : ∀ t : T.Node, t ≠ T.root → T.forest.IsAncestor (topChild t) t :=
          fun t _ => ⟨T.forest.rank t - 1, rfl⟩
        have htop_eq : ∀ {a b : T.Node}, a ≠ T.root → b ≠ T.root →
            T.forest.IsAncestor a b → topChild a = topChild b := fun {a b} ha hb hab => by
          have h1 := (htop_anc a ha).trans hab
          have h2 := htop_anc b hb
          rcases h1.total h2 with ⟨m, hm⟩ | ⟨m, hm⟩
          · cases m with
            | zero => exact hm.symm
            | succ m =>
              have hr := T.forest.rank_iterate (m + 1) (topChild b)
              rw [hm, htop_rank a ha, htop_rank b hb] at hr; omega
          · cases m with
            | zero => exact hm
            | succ m =>
              have hr := T.forest.rank_iterate (m + 1) (topChild a)
              rw [hm, htop_rank a ha, htop_rank b hb] at hr; omega
        let rC : T.Node := topChild (T.bag v₀)
        have hrC_rank : T.forest.rank rC = 1 := htop_rank (T.bag v₀) hv₀
        have hC_sub : ∀ x : C.supp, T.forest.IsAncestor rC (T.bag x.1.1) := by
          intro ⟨x, hx⟩
          have htop_const : ∀ {a b : (Uᶜ : Set W)}, (G.induce Uᶜ).Reachable a b →
              topChild (T.bag a.1) = topChild (T.bag b.1) := by
            intro a b ⟨w⟩
            induction w with
            | nil => rfl
            | @cons y z _ hyz _ ih =>
              exact ((T.adj_comparable hyz).elim (htop_eq y.2 z.2)
                (fun h => (htop_eq z.2 y.2 h).symm)).trans ih
          have hxv : (G.induce Uᶜ).Reachable x ⟨v₀, hv₀⟩ :=
            ConnectedComponent.exact (hx.trans hv₀C.symm)
          have heq : topChild (T.bag x.1) = rC := htop_const hxv
          rw [← heq]
          exact htop_anc (T.bag x.1) x.2
        let Sub := {t : T.Node // T.forest.IsAncestor rC t}
        let pS : Sub → Sub := fun t =>
          if h : t.1 = rC then t
          else ⟨T.forest.parent t.1, by
            rcases t.2 with ⟨m, hm⟩
            cases m with
            | zero => simp only [Function.iterate_zero_apply] at hm; exact False.elim (h hm)
            | succ m => exact ⟨m, by rwa [Function.iterate_succ_apply] at hm⟩⟩
        have hiterS : ∀ (m : ℕ) (t : Sub), m < T.forest.rank t.1 →
            (pS^[m] t).1 = T.forest.parent^[m] t.1 := by
          intro m
          induction m with
          | zero => intro t _; rfl
          | succ m ih =>
            intro t hm
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
            have hprev := ih t (by omega)
            set y := pS^[m] t
            have hy_r : T.forest.rank y.1 = T.forest.rank t.1 - m := by
              rw [hprev, T.forest.rank_iterate]
            have hy_ne : T.forest.parent^[m] t.1 ≠ rC := fun h => by
              rw [hprev] at hy_r; rw [h, hrC_rank] at hy_r; omega
            simp [pS, hprev, hy_ne]
        have hr_ge : ∀ t : Sub, 1 ≤ T.forest.rank t.1 := fun t => by
          have := t.2.rank_le; omega
        let FS : RootedForest Sub := {
          parent := pS
          depthBound := d' + 1
          reachesRoot := fun t => by
            refine ⟨T.forest.rank t.1 - 1, by
              have := T.forest.rank_lt_depthBound t.1; have := T.depth_le
              have := hr_ge t; omega, ?_⟩
            have hlt : T.forest.rank t.1 - 1 < T.forest.rank t.1 := by have := hr_ge t; omega
            have hval := hiterS (T.forest.rank t.1 - 1) t hlt
            have hEq : (pS^[T.forest.rank t.1 - 1] t).1 = rC := by
              have h0root : T.forest.rank T.root = 0 :=
                (T.forest.rank_eq_zero_iff T.root).mpr hroot_fix
              have hne : t.1 ≠ T.root := fun h => by
                have := hr_ge t; rw [h, h0root] at this; omega
              have hrC_ne : rC ≠ T.root := fun h => by rw [h, h0root] at hrC_rank; omega
              have h1 : topChild rC = topChild t.1 := htop_eq hrC_ne hne t.2
              have hrC_top : topChild rC = rC := by simp [topChild, hrC_rank]
              rw [hval]
              exact h1.symm.trans hrC_top
            simp [pS, hEq]
        }
        let rSub : Sub := ⟨rC, T.forest.isAncestor_refl rC⟩
        have hanc_lift : ∀ (a b : Sub), T.forest.IsAncestor a.1 b.1 → FS.IsAncestor a b := by
          rintro a b ⟨m, hm⟩
          have hm_lt : m < T.forest.rank b.1 := by
            by_contra hge
            have hr := T.forest.rank_iterate m b.1
            rw [hm] at hr
            have := hr_ge a; omega
          exact ⟨m, Subtype.ext ((hiterS m b hm_lt).trans hm)⟩
        refine hasDFoldVertexCoverLe_of_fatElimTree (d := d' + 1) ⟨{
          Node := Sub
          forest := FS
          root := rSub
          rootOf_eq := fun t => by
            have hfix : pS (FS.rootOf t) = FS.rootOf t := FS.parent_rootOf t
            by_contra hne
            have hne1 : (FS.rootOf t).1 ≠ rC := fun h => hne (Subtype.ext h)
            have hstep : T.forest.parent (FS.rootOf t).1 = (FS.rootOf t).1 := by
              have := congrArg Subtype.val hfix
              simpa [pS, hne1] using this
            have h0 := (T.forest.rank_eq_zero_iff _).mpr hstep
            have := hr_ge (FS.rootOf t); omega
          depth_le := le_rfl
          bag := fun x => ⟨T.bag x.1.1, hC_sub x⟩
          bag_card_le := fun t => by
            have hinj : Function.Injective (fun x : C.supp => x.1.1) := fun _ _ h =>
              Subtype.ext (Subtype.ext h)
            have hsub : (fun x : C.supp => x.1.1) ''
                ((fun x : C.supp => (⟨T.bag x.1.1, hC_sub x⟩ : Sub)) ⁻¹' {t}) ⊆
                T.bag ⁻¹' {t.1} := by
              rintro w ⟨x, hx, rfl⟩; exact congrArg Subtype.val hx
            calc ((fun x : C.supp => (⟨T.bag x.1.1, hC_sub x⟩ : Sub)) ⁻¹' {t}).ncard
                = ((fun x : C.supp => x.1.1) '' _).ncard :=
                    (Set.ncard_image_of_injective _ hinj).symm
              _ ≤ (T.bag ⁻¹' {t.1}).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
              _ ≤ k := T.bag_card_le t.1
          adj_comparable := fun huv =>
            (T.adj_comparable huv).elim (fun h => Or.inl (hanc_lift _ _ h))
              (fun h => Or.inr (hanc_lift _ _ h))
        }⟩

/-- Every graph with `HasDFoldVertexCoverLe d G k` (`d ≥ 1`) admits a `k`-fat elimination tree
of depth at most `d`. -/
theorem exists_fatElimTree_of_hasDFoldVertexCoverLe :
    ∀ {d : ℕ}, 1 ≤ d → ∀ {W : Type} [Finite W] {G : SimpleGraph W} {k : ℕ},
      HasDFoldVertexCoverLe d G k → Nonempty (FatElimTree G d k)
  | 0, hd, _, _, _, _, _ => absurd hd (by omega)
  | 1, _, W, _, _, k, h => by
      have hcard : Nat.card W ≤ k := hasDFoldVertexCoverLe_one_iff.mp h
      exact ⟨{
        Node := Unit
        forest := ⟨id, 1, fun _ => ⟨0, by omega, rfl⟩⟩
        root := ()
        rootOf_eq := fun u => by cases u; rfl
        depth_le := le_rfl
        bag := fun _ => ()
        bag_card_le := fun _ => by
          have : (fun _ : W => ()) ⁻¹' {()} = Set.univ := by ext; simp
          rwa [this, Set.ncard_univ]
        adj_comparable := fun _ => Or.inl ⟨0, rfl⟩
      }⟩
  | d + 2, _, W, _, G, k, ⟨U, hUcard, hC⟩ => by
      classical
      have hex : ∀ C : (G.induce Uᶜ).ConnectedComponent,
          Nonempty (FatElimTree ((G.induce Uᶜ).induce C.supp) (d + 1) k) :=
        fun C => exists_fatElimTree_of_hasDFoldVertexCoverLe (Nat.succ_pos d) (hC C)
      let TC (C : (G.induce Uᶜ).ConnectedComponent) := (hex C).some
      have : ∀ C, Finite (TC C).Node := fun C => (TC C).nodeFinite
      let Node := Option (Σ C : (G.induce Uᶜ).ConnectedComponent, (TC C).Node)
      let p : Node → Node
        | none => none
        | some ⟨C, t⟩ =>
            if t = (TC C).root then none else some ⟨C, (TC C).forest.parent t⟩
      have hiter_sub : ∀ (C : (G.induce Uᶜ).ConnectedComponent) (m : ℕ) (t : (TC C).Node),
          m ≤ (TC C).forest.rank t →
          p^[m] (some ⟨C, t⟩) = some ⟨C, (TC C).forest.parent^[m] t⟩ := by
        intro C m
        induction m with
        | zero => intro t _; rfl
        | succ m ih =>
          intro t hm
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih t (by omega)]
          set y := (TC C).forest.parent^[m] t
          have hy_ne : y ≠ (TC C).root := fun h => by
            have h0 : (TC C).forest.rank y = 0 :=
              ((TC C).forest.rank_eq_zero_iff y).mpr (h ▸ (TC C).rootOf_eq (TC C).root ▸
                (TC C).forest.parent_rootOf (TC C).root)
            have hr : (TC C).forest.rank y = (TC C).forest.rank t - m :=
              (TC C).forest.rank_iterate m t
            omega
          simp [p, hy_ne]
      let F : RootedForest Node := {
        parent := p
        depthBound := d + 2
        reachesRoot := fun x => by
          cases x with
          | none => exact ⟨0, by omega, rfl⟩
          | some ct =>
            rcases ct with ⟨C, t⟩
            refine ⟨(TC C).forest.rank t + 1, by
              have := (TC C).forest.rank_lt_depthBound t; have := (TC C).depth_le; omega, ?_⟩
            rw [Function.iterate_succ_apply', hiter_sub C ((TC C).forest.rank t) t le_rfl]
            have hrt : (TC C).forest.parent^[(TC C).forest.rank t] t = (TC C).root :=
              (TC C).rootOf_eq t
            simp [p, hrt]
      }
      have hroot_all : ∀ x : Node, F.rootOf x = none := fun x => by
        have hfix : p (F.rootOf x) = F.rootOf x := F.parent_rootOf x
        cases hr : F.rootOf x with
        | none => rfl
        | some ct =>
          rcases ct with ⟨C, t⟩
          rw [hr] at hfix
          dsimp only [p] at hfix
          split_ifs at hfix with ht
          injection hfix with hsig
          have hpar : (TC C).forest.parent t = t := eq_of_heq (Sigma.mk.inj_iff.mp hsig).2
          exact False.elim
            (ht (((TC C).forest.rootOf_eq_self hpar).symm.trans ((TC C).rootOf_eq t)))
      let bag : W → Node := fun v =>
        if hv : v ∈ U then none
        else
          let C := (G.induce Uᶜ).connectedComponentMk ⟨v, hv⟩
          some ⟨C, (TC C).bag ⟨⟨v, hv⟩, rfl⟩⟩
      have hanc_lift : ∀ (C : (G.induce Uᶜ).ConnectedComponent) (a b : (TC C).Node),
          (TC C).forest.IsAncestor a b → F.IsAncestor (some ⟨C, a⟩) (some ⟨C, b⟩) := by
        rintro C a b ⟨m, hm⟩
        by_cases hle : m ≤ (TC C).forest.rank b
        · exact ⟨m, (hiter_sub C m b hle).trans (by rw [hm])⟩
        · refine ⟨(TC C).forest.rank b, (hiter_sub C _ b le_rfl).trans ?_⟩
          rw [show m = (m - (TC C).forest.rank b) + (TC C).forest.rank b by omega,
            Function.iterate_add_apply] at hm
          change (TC C).forest.parent^[m - (TC C).forest.rank b] ((TC C).forest.rootOf b) = a at hm
          rw [(TC C).forest.iterate_parent_of_eq ((TC C).forest.parent_rootOf b)] at hm
          change (some ⟨C, (TC C).forest.rootOf b⟩ : Node) = some ⟨C, a⟩
          rw [hm]
      exact ⟨{
        Node := Node
        forest := F
        root := none
        rootOf_eq := hroot_all
        depth_le := le_rfl
        bag := bag
        bag_card_le := by
          rintro (_ | ⟨C, t⟩)
          · have heq : bag ⁻¹' {none} = U := by
              ext v; simp only [Set.mem_preimage, Set.mem_singleton_iff, bag]
              split_ifs with hv <;> simp [hv]
            rwa [heq]
          · have hinj : Function.Injective (fun x : C.supp => x.1.1) := fun _ _ h =>
              Subtype.ext (Subtype.ext h)
            have hsub : bag ⁻¹' {some ⟨C, t⟩} ⊆
                (fun x : C.supp => x.1.1) '' ((TC C).bag ⁻¹' {t}) := by
              intro v hv
              simp only [Set.mem_preimage, Set.mem_singleton_iff, bag] at hv
              by_cases hvu : v ∈ U
              · simp [hvu] at hv
              · simp only [hvu, ↓reduceDIte] at hv
                injection hv with hsig
                obtain ⟨hCeq, hteq⟩ := Sigma.mk.inj_iff.mp hsig
                refine ⟨⟨⟨v, hvu⟩, hCeq⟩, ?_, rfl⟩
                subst hCeq; exact eq_of_heq hteq
            calc (bag ⁻¹' {some ⟨C, t⟩}).ncard
                ≤ ((fun x : C.supp => x.1.1) '' ((TC C).bag ⁻¹' {t})).ncard :=
                    Set.ncard_le_ncard hsub (Set.toFinite _)
              _ = ((TC C).bag ⁻¹' {t}).ncard := Set.ncard_image_of_injective _ hinj
              _ ≤ k := (TC C).bag_card_le t
        adj_comparable := fun {u v} huv => by
          by_cases hu : u ∈ U
          · left
            have hbu : bag u = none := by simp [bag, hu]
            rw [hbu, ← hroot_all (bag v)]
            exact F.isAncestor_rootOf (bag v)
          · by_cases hv : v ∈ U
            · right
              have hbv : bag v = none := by simp [bag, hv]
              rw [hbv, ← hroot_all (bag u)]
              exact F.isAncestor_rootOf (bag u)
            · have hCeq : (G.induce Uᶜ).connectedComponentMk ⟨u, hu⟩ =
                  (G.induce Uᶜ).connectedComponentMk ⟨v, hv⟩ :=
                ConnectedComponent.sound (SimpleGraph.Adj.reachable (G := G.induce Uᶜ) huv)
              have hC : ∀ (C : (G.induce Uᶜ).ConnectedComponent)
                  (huC : ⟨u, hu⟩ ∈ C.supp) (hvC : ⟨v, hv⟩ ∈ C.supp),
                  F.IsAncestor (bag u) (bag v) ∨ F.IsAncestor (bag v) (bag u) := by
                intro C huC hvC
                have hbu : bag u = some ⟨C, (TC C).bag ⟨⟨u, hu⟩, huC⟩⟩ := by
                  simp only [bag, hu, ↓reduceDIte]
                  have huC' : (G.induce Uᶜ).connectedComponentMk ⟨u, hu⟩ = C := huC
                  cases huC'; rfl
                have hbv : bag v = some ⟨C, (TC C).bag ⟨⟨v, hv⟩, hvC⟩⟩ := by
                  simp only [bag, hv, ↓reduceDIte]
                  have hvC' : (G.induce Uᶜ).connectedComponentMk ⟨v, hv⟩ = C := hvC
                  cases hvC'; rfl
                rw [hbu, hbv]
                have huv' : ((G.induce Uᶜ).induce C.supp).Adj ⟨⟨u, hu⟩, huC⟩ ⟨⟨v, hv⟩, hvC⟩ := huv
                exact ((TC C).adj_comparable huv').elim
                  (fun h => Or.inl (hanc_lift C _ _ h)) (fun h => Or.inr (hanc_lift C _ _ h))
              exact hC ((G.induce Uᶜ).connectedComponentMk ⟨u, hu⟩) rfl hCeq.symm
      }⟩

/-- **Equivalence between `d`-fold vertex cover and `k`-fat elimination trees** (`arXiv:2208.12543`
Section 5, line 811). -/
theorem dFoldVertexCoverNum_le_iff_exists_fatElimTree {d : ℕ} (hd : 1 ≤ d)
    {W : Type} [Finite W] {G : SimpleGraph W} {k : ℕ} :
    dFoldVertexCoverNum d G ≤ k ↔ Nonempty (FatElimTree G d k) :=
  (dFoldVertexCoverNum_le_iff hd).trans
    ⟨exists_fatElimTree_of_hasDFoldVertexCoverLe hd, hasDFoldVertexCoverLe_of_fatElimTree⟩

end DFoldVertexCover

end Papers.arxiv_2208_12543
