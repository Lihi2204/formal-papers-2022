module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramtin Afshar, Michael T. Goodrich, "Exact
   Learning of Multitrees and Almost-Trees Using Path Queries", arXiv:2208.04216,
   https://arxiv.org/abs/2208.04216. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_04216.HeavySkeleton
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Positivity

/-!
# Deterministic Learning of Arbitrary-Height Directed and Undirected Trees

This module formalizes Theorem `thm:arbitrary` (`main.tex:448-450` and Appendix A,
`main.tex:940-947`) and completes Theorem `thm:alg_reduction` (`main.tex:459-461` and Appendix B,
`main.tex:1008-1014`).

## Main results

- `learn_arbitrary_directed_tree_from_root_param`: explicit parameterized deterministic bound
  `2 n l (⌊log₂ n⌋ + 2) + 3 d n (⌊n / (l + 1)⌋ + 1)` path queries from a known root `r`.
- `learn_arbitrary_directed_tree`: **Theorem `thm:arbitrary`** (`O(n^{3/2} √(log n))` path queries).
- `learn_undirected_tree_arbitrary`: arbitrary-height half of **Theorem `thm:alg_reduction`**
  (`O(n^{3/2} √(log n))` separator queries).
- `thm_alg_reduction`: combined **Theorem `thm:alg_reduction`** (`main.tex:459-461, 1008-1014`).
-/

public section

namespace Papers.arxiv_2208_04216

section ArbitraryHeightAlg

private theorem half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    rw [Real.exp_neg] at h1
    have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    have h3 : (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right h1 hpos.le
      rwa [inv_mul_cancel₀ hpos.ne'] at this
    linarith
  calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2 : ℝ)) := (Real.log_exp _).symm
    _ ≤ Real.log 2 := Real.log_le_log (Real.exp_pos _) h2

private theorem length_filter_add_not' {α : Type*} (p : α → Bool) (l : List α) :
    (l.filter p).length + (l.filter fun x => !p x).length = l.length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    cases hp : p a <;> simp [hp] <;> omega

/-- Query `locateDeepest` for every vertex in `vs`, returning pairs `(v, a(v))`. -/
def assignAnchors {V : Type} [DecidableEq V] (T : SkelTree V) (r : V) (n : ℕ) :
    List V → Cslib.FreeM (PathQuery V) (List (V × V))
  | [] => pure []
  | v :: vs => do
      let a ← locateDeepest T r n v
      let rest ← assignAnchors T r n vs
      pure ((v, a) :: rest)

private theorem countQueries_assignAnchors_le {V : Type} [Fintype V] [DecidableEq V]
    {G : Digraph V} {r : V} (hG : IsArborescence G r) {T : SkelTree V}
    (hT : SkelHasseInv G r T) {l : ℕ} (hl : (skelLeaves T r).length ≤ l) (vs : List V) :
    Cslib.FreeM.countQueries (pathOracle G) (assignAnchors T r (Fintype.card V) vs) ≤
      vs.length * (l * (Nat.log 2 (Fintype.card V) + 1)) := by
  induction vs with
  | nil => simp [assignAnchors]
  | cons v vs ih =>
    simp only [assignAnchors, Cslib.FreeM.countQueries_bind, Cslib.FreeM.countQueries_pure,
      Nat.add_zero, List.length_cons]
    have h1 := (countQueries_locateDeepest_le hG hT v).trans (Nat.mul_le_mul_right _ hl)
    calc Cslib.FreeM.countQueries (pathOracle G) (locateDeepest T r (Fintype.card V) v) +
          Cslib.FreeM.countQueries (pathOracle G) (assignAnchors T r (Fintype.card V) vs)
        ≤ l * (Nat.log 2 (Fintype.card V) + 1) +
          vs.length * (l * (Nat.log 2 (Fintype.card V) + 1)) := Nat.add_le_add h1 ih
      _ = (vs.length + 1) * (l * (Nat.log 2 (Fintype.card V) + 1)) := by ring

private theorem eval_assignAnchors {V : Type} [Fintype V] [DecidableEq V]
    (G : Digraph V) (r : V) (T : SkelTree V) (vs : List V) :
    Cslib.FreeM.eval (pathOracle G) (assignAnchors T r (Fintype.card V) vs) =
      vs.map fun v =>
        (v, Cslib.FreeM.eval (pathOracle G) (locateDeepest T r (Fintype.card V) v)) := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [assignAnchors, ih]

/-- Lift a `PathQuery S` program on a subtype `S : Finset V` to `PathQuery V` via `Subtype.val`. -/
def liftSubtypePath {V : Type} {S : Finset V} {α : Type} :
    Cslib.FreeM (PathQuery S) α → Cslib.FreeM (PathQuery V) α :=
  Cslib.FreeM.liftM fun
    | .ask u v => askPath u.1 v.1

private theorem eval_liftSubtypePath {V : Type} {S : Finset V} {α : Type} (G : Digraph V)
    (hsim : ∀ u v : S, pathQuery (inducedDigraph G S) u v = pathQuery G u.1 v.1)
    (p : Cslib.FreeM (PathQuery S) α) :
    Cslib.FreeM.eval (pathOracle G) (liftSubtypePath p) =
      Cslib.FreeM.eval (pathOracle (inducedDigraph G S)) p := by
  induction p with
  | pure a => rfl
  | lift_bind op cont ih =>
    cases op with
    | ask u v =>
      change Cslib.FreeM.eval (pathOracle G)
        (askPath u.1 v.1 >>= fun b => liftSubtypePath (cont b)) = _
      rw [Cslib.FreeM.eval_bind, eval_askPath, ← hsim u v]
      exact ih (pathQuery (inducedDigraph G S) u v)

private theorem countQueries_liftSubtypePath {V : Type} {S : Finset V} {α : Type} (G : Digraph V)
    (hsim : ∀ u v : S, pathQuery (inducedDigraph G S) u v = pathQuery G u.1 v.1)
    (p : Cslib.FreeM (PathQuery S) α) :
    Cslib.FreeM.countQueries (pathOracle G) (liftSubtypePath p) =
      Cslib.FreeM.countQueries (pathOracle (inducedDigraph G S)) p := by
  induction p with
  | pure a => rfl
  | lift_bind op cont ih =>
    cases op with
    | ask u v =>
      change Cslib.FreeM.countQueries (pathOracle G)
        (askPath u.1 v.1 >>= fun b => liftSubtypePath (cont b)) = _
      rw [Cslib.FreeM.countQueries_bind, countQueries_askPath, eval_askPath, ← hsim u v]
      rw [ih (pathQuery (inducedDigraph G S) u v)]
      rfl

/-- Embed a digraph on a `Finset` subtype `S` back into `Digraph V`. -/
@[expose] def liftSubtypeDigraph {V : Type} {S : Finset V} (H : Digraph S) : Digraph V where
  Adj u v := ∃ (hu : u ∈ S) (hv : v ∈ S), H.Adj ⟨u, hu⟩ ⟨v, hv⟩

/-- Learn all hanging subtrees `U_a` for `a ∈ anchors` using `learnShortTreeFromRoot`, returning
the union of all learned subtree edges as a `Digraph V`. -/
noncomputable def learnAllSubtrees {V : Type} [Fintype V] [DecidableEq V]
    (bucket : V → Finset V) (hmem : ∀ a, a ∈ bucket a) :
    List V → Cslib.FreeM (PathQuery V) (Digraph V)
  | [] => pure ⊥
  | a :: rest => do
      let H ← liftSubtypePath (S := bucket a)
        (learnShortTreeFromRoot (V := bucket a) ⟨a, hmem a⟩)
      let Hrest ← learnAllSubtrees bucket hmem rest
      pure (liftSubtypeDigraph H ⊔ Hrest)

/-- Find the first child `c ∈ cs` satisfying `path(c, b) = true`. -/
def findChildReaching {V : Type} (b : V) : List V → Cslib.FreeM (PathQuery V) (Option V)
  | [] => pure none
  | c :: cs => do
      let ok ← askPath c b
      if ok then pure (some c) else findChildReaching b cs

private theorem countQueries_findChildReaching_le {V : Type} (G : Digraph V) (b : V)
    (cs : List V) :
    Cslib.FreeM.countQueries (pathOracle G) (findChildReaching b cs) ≤ cs.length := by
  induction cs with
  | nil => simp [findChildReaching]
  | cons c cs ih =>
    simp only [findChildReaching, Cslib.FreeM.countQueries_bind, countQueries_askPath,
      List.length_cons]
    rw [eval_askPath]
    by_cases hcb : pathQuery G c b = true
    · rw [ite_eq_left hcb]; simp
    · rw [ite_eq_right hcb]; omega

private theorem eval_findChildReaching {V : Type} (G : Digraph V) (b : V) (cs : List V) :
    (∀ c : V, Cslib.FreeM.eval (pathOracle G) (findChildReaching b cs) = some c →
      c ∈ cs ∧ Relation.ReflTransGen G.Adj c b) ∧
    (Cslib.FreeM.eval (pathOracle G) (findChildReaching b cs) = none →
      ∀ c ∈ cs, ¬Relation.ReflTransGen G.Adj c b) := by
  induction cs with
  | nil =>
    exact ⟨fun _ h => by simp [findChildReaching] at h, fun _ _ h => absurd h List.not_mem_nil⟩
  | cons c cs ih =>
    simp only [findChildReaching, Cslib.FreeM.eval_bind]
    rw [eval_askPath]
    by_cases hcb : pathQuery G c b = true
    · rw [ite_eq_left hcb]
      simp only [Cslib.FreeM.eval_pure]
      refine ⟨fun c' h => ?_, fun h => by simp at h⟩
      injection h with hEq
      subst hEq
      exact ⟨List.mem_cons_self, pathQuery_eq_true.mp hcb⟩
    · rw [ite_eq_right hcb]
      have hnot : ¬Relation.ReflTransGen G.Adj c b :=
        pathQuery_eq_false.mp (Bool.eq_false_iff.mpr hcb)
      refine ⟨fun c' h => ?_, fun h x hx => ?_⟩
      · obtain ⟨hm, hr⟩ := ih.1 c' h
        exact ⟨List.mem_cons_of_mem c hm, hr⟩
      · rcases List.mem_cons.mp hx with rfl | hx'
        · exact hnot
        · exact ih.2 h x hx'

/-- Walk down from `cur` along edges of a learned tree `H` to find the parent of `b`. -/
noncomputable def walkDownToParent {V : Type} [Fintype V]
    (H : Digraph V) (b : V) : ℕ → V → Cslib.FreeM (PathQuery V) V
  | 0, cur => pure cur
  | fuel + 1, cur => do
      let oc ← findChildReaching b (children H cur).toList
      match oc with
      | none => pure cur
      | some c => walkDownToParent H b fuel c

/-- Reconnect every `b ∈ bs` to its true parent in `G` by walking down `H` from `T.par b`. -/
noncomputable def reconnectSkel {V : Type} [Fintype V]
    (T : SkelTree V) (H : Digraph V) (n : ℕ) :
    List V → Cslib.FreeM (PathQuery V) (Digraph V)
  | [] => pure ⊥
  | b :: bs => do
      let u ← walkDownToParent H b n (T.par b)
      let rest ← reconnectSkel T H n bs
      pure (singleEdge u b ⊔ rest)

/-- Parameterized deterministic algorithm to learn an arbitrary-height directed rooted tree from
a known root `r`, using leaf-budget parameter `l ≥ 1`. -/
noncomputable def learnArbitraryTreeFromRootParam {V : Type} [Fintype V] [DecidableEq V]
    (l : ℕ) (r : V) : Cslib.FreeM (PathQuery V) (Digraph V) := do
  let n := Fintype.card V
  let ws := (Finset.univ.erase r).toList
  let T ← buildSkelAux r l n ⟨[r], fun _ => r⟩ ws
  let outside := (Finset.univ.filter fun v => v ∉ T.verts).toList
  let pairs ← assignAnchors T r n outside
  let bucket : V → Finset V := fun a =>
    insert a (Finset.univ.filter fun v => (v, a) ∈ pairs)
  let hmem : ∀ a, a ∈ bucket a := fun a => Finset.mem_insert_self a _
  let Hsub ← learnAllSubtrees bucket hmem T.verts
  let Hconn ← reconnectSkel T Hsub n (T.verts.erase r)
  pure (Hsub ⊔ Hconn)

/-- Helper: convex subtree induced by `U_a = {a} ∪ {v ∉ T.verts | a(v) = a}` is an arborescence
of height `≤ h` whose reachability matches `G`. -/
private theorem bucket_properties {V : Type} [Fintype V] [DecidableEq V]
    {G : Digraph V} {r : V} (hG : IsArborescence G r) {l : ℕ}
    {seen : List V} {T : SkelTree V} (hinv : StreamInv G r l seen T)
    (hseen_all : ∀ x : V, x = r ∨ x ∈ seen)
    (anchor : V → V)
    (hanchor : ∀ v : V, anchor v ∈ T.verts ∧ Relation.ReflTransGen G.Adj (anchor v) v ∧
      ∀ x ∈ T.verts, Relation.ReflTransGen G.Adj x v → Relation.ReflTransGen G.Adj x (anchor v))
    {a : V} (ha : a ∈ T.verts) {U : Finset V}
    (hU : U = insert a (Finset.univ.filter fun v => v ∉ T.verts ∧ anchor v = a))
    (haU : a ∈ U) :
    (∀ x y : U, Relation.ReflTransGen (inducedDigraph G U).Adj x y ↔
      Relation.ReflTransGen G.Adj x.1 y.1) ∧
    IsArborescence (inducedDigraph G U) ⟨a, haU⟩ ∧
    HeightLe (inducedDigraph G U) (Fintype.card V / (l + 1)) := by
  have hmemU : ∀ x : V, x ∈ U ↔ x = a ∨ (x ∉ T.verts ∧ anchor x = a) := by
    intro x
    simp [hU]
  have hax_of_mem : ∀ {x : V}, x ∈ U → Relation.ReflTransGen G.Adj a x := by
    intro x hx
    rcases (hmemU x).mp hx with hEq | ⟨-, hEq⟩
    · rw [hEq]
    · rw [← hEq]; exact (hanchor x).2.1
  have hconvex : ∀ {x y z : V}, x ∈ U → y ∈ U →
      Relation.ReflTransGen G.Adj x z → Relation.ReflTransGen G.Adj z y → z ∈ U := by
    intro x y z hx hy hxz hzy
    have haz : Relation.ReflTransGen G.Adj a z := (hax_of_mem hx).trans hxz
    rcases (hmemU y).mp hy with hEq | ⟨hynot, hay⟩
    · have hza : z = a := hG.isDAG.antisymm_reflTransGen (hEq ▸ hzy) haz
      exact (hmemU z).mpr (Or.inl hza)
    · by_cases hzT : z ∈ T.verts
      · have hza : Relation.ReflTransGen G.Adj z a := hay ▸ (hanchor y).2.2 z hzT hzy
        have hEq : z = a := hG.isDAG.antisymm_reflTransGen hza haz
        exact (hmemU z).mpr (Or.inl hEq)
      · refine (hmemU z).mpr (Or.inr ⟨hzT, ?_⟩)
        have h1 : Relation.ReflTransGen G.Adj a (anchor z) := (hanchor z).2.2 a ha haz
        have h2 : Relation.ReflTransGen G.Adj (anchor z) a :=
          hay ▸ (hanchor y).2.2 (anchor z) (hanchor z).1 ((hanchor z).2.1.trans hzy)
        exact hG.isDAG.antisymm_reflTransGen h2 h1
  have hreach_iff : ∀ x y : U, Relation.ReflTransGen (inducedDigraph G U).Adj x y ↔
      Relation.ReflTransGen G.Adj x.1 y.1 := by
    intro x y
    constructor
    · intro h
      induction h with
      | refl => exact .refl
      | tail _ hbc ih => exact ih.tail hbc
    · intro h
      have haux : ∀ {u w : V}, Relation.ReflTransGen G.Adj u w →
          ∀ (hu : u ∈ U) (hw : w ∈ U),
            Relation.ReflTransGen (inducedDigraph G U).Adj ⟨u, hu⟩ ⟨w, hw⟩ := by
        intro u w huw
        induction huw with
        | refl => intro hu hw; exact .refl
        | @tail b c hub hbc ih =>
          intro hu hc
          have hb : b ∈ U := hconvex hu hc hub (.single hbc)
          exact (ih hu hb).tail hbc
      exact haux h x.2 y.2
  have harb : IsArborescence (inducedDigraph G U) ⟨a, haU⟩ := by
    refine ⟨⟨hG.isDAG.induced U, fun x => ?_⟩, fun x => ?_⟩
    · constructor
      · intro hxroot
        have hr := (hreach_iff ⟨a, haU⟩ x).mpr (hax_of_mem x.2)
        rcases Relation.ReflTransGen.cases_tail hr with hEq | ⟨y, -, hyx⟩
        · exact hEq
        · exact absurd hyx (hxroot y)
      · intro hxa y hyx
        have hxa' : x.1 = a := congrArg Subtype.val hxa
        have hyx' : G.Adj y.1 a := hxa' ▸ hyx
        exact hG.isDAG.irrefl a (Relation.TransGen.tail'_iff.mpr ⟨y.1, hax_of_mem y.2, hyx'⟩)
    · obtain ⟨p, hp⟩ := (hG.isDAG.induced U).reflTransGen_iff_exists_dipath.mp
        ((hreach_iff ⟨a, haU⟩ x).mpr (hax_of_mem x.2))
      refine ⟨p, hp, fun q hq => ?_⟩
      have hEq : q.map Subtype.val = p.map Subtype.val :=
        hG.isMultitree.atMostOne_dipath a x.1 _ _
          (isDipath_induced_map hq) (isDipath_induced_map hp)
      exact List.map_injective_iff.mpr Subtype.val_injective hEq
  have hht : HeightLe (inducedDigraph G U) (Fintype.card V / (l + 1)) := by
    intro x y p hp
    have hpG : G.IsDipath x.1 y.1 (p.map Subtype.val) := isDipath_induced_map hp
    have hmiss := dipath_missing_le_div hG hinv hseen_all hpG
    have hpart := length_filter_add_not' (fun z => decide (z ∉ T.verts)) (p.map Subtype.val)
    have hnot_sub : ((p.map Subtype.val).filter fun z => !decide (z ∉ T.verts)).length ≤ 1 := by
      have hnd : ((p.map Subtype.val).filter fun z => !decide (z ∉ T.verts)).Nodup := hpG.1.filter _
      have hall_a : ∀ z ∈ (p.map Subtype.val).filter fun z => !decide (z ∉ T.verts), z = a := by
        intro z hz
        obtain ⟨hzp, hzT⟩ := List.mem_filter.mp hz
        have hzT' : z ∈ T.verts := by simpa using hzT
        obtain ⟨z', -, rfl⟩ := List.mem_map.mp hzp
        rcases (hmemU z'.1).mp z'.2 with hEq | ⟨hnot, -⟩
        · exact hEq
        · exact absurd hzT' hnot
      cases hf : (p.map Subtype.val).filter fun z => !decide (z ∉ T.verts) with
      | nil => simp
      | cons z1 zs =>
        cases zs with
        | nil => simp
        | cons z2 zs' =>
          have h1 : z1 = a := hall_a z1 (hf ▸ List.mem_cons_self)
          have h2 : z2 = a := hall_a z2 (hf ▸ List.mem_cons_of_mem z1 List.mem_cons_self)
          rw [hf, List.nodup_cons] at hnd
          exact absurd (h1.trans h2.symm ▸ List.mem_cons_self) hnd.1
    rw [List.length_map] at hpart
    omega
  exact ⟨hreach_iff, harb, hht⟩

/-- **Parameterized deterministic theorem for arbitrary-height rooted trees**: for any `l ≥ 1`,
`learnArbitraryTreeFromRootParam l r` learns `G` exactly using at most
`2 * n * l * (Nat.log 2 n + 2) + 3 * d * n * (n / (l + 1) + 1)` path queries. -/
theorem learn_arbitrary_directed_tree_from_root_param {V : Type} [Fintype V] [DecidableEq V]
    {G : Digraph V} {r : V} (hG : IsArborescence G r) {d l : ℕ}
    (hdeg : MaxDegreeLe G d) (hl : 1 ≤ l) :
    let n := Fintype.card V
    Cslib.FreeM.eval (pathOracle G) (learnArbitraryTreeFromRootParam l r) = G ∧
    Cslib.FreeM.countQueries (pathOracle G) (learnArbitraryTreeFromRootParam l r) ≤
      2 * n * l * (Nat.log 2 n + 2) + 3 * d * n * (n / (l + 1) + 1) := by
  set n := Fintype.card V
  set ws := (Finset.univ.erase r).toList
  have hws_nd : ws.Nodup := Finset.nodup_toList _
  have hws_len : ws.length ≤ n := by
    simp only [ws, Finset.length_toList]
    exact (Finset.card_erase_le).trans (by simp [n])
  have hinit : StreamInv G r l [] ⟨[r], fun _ => r⟩ := by
    refine ⟨⟨List.nodup_singleton r, List.mem_cons_self, rfl, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · intro u hu hur; exact absurd (List.mem_singleton.mp hu) hur
    · intro u hu hur; exact absurd (List.mem_singleton.mp hu) hur
    · intro u hu hur; exact absurd (List.mem_singleton.mp hu) hur
    · simp [skelLeaves_singleton]
    · intro x hx; exact Or.inl (List.mem_singleton.mp hx)
    · exact ⟨[], fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil,
        fun _ h => absurd h List.not_mem_nil, List.Pairwise.nil,
        fun _ h => absurd h List.not_mem_nil⟩
  have hdisj : ∀ v ∈ ws, v ≠ r ∧ v ∉ ([] : List V) := fun v hv =>
    ⟨(Finset.mem_erase.mp (Finset.mem_toList.mp hv)).1, List.not_mem_nil⟩
  obtain ⟨hinv, hq_skel⟩ := buildSkelAux_spec hG hl ws [] ⟨[r], fun _ => r⟩ hws_nd hdisj hinit
  set T := Cslib.FreeM.eval (pathOracle G) (buildSkelAux r l n ⟨[r], fun _ => r⟩ ws)
  have hseen_all : ∀ x : V, x = r ∨ x ∈ ws.reverse ++ [] := by
    intro x
    by_cases hxr : x = r
    · exact Or.inl hxr
    · right
      rw [List.append_nil, List.mem_reverse]
      exact Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hxr, Finset.mem_univ x⟩)
  set outside := (Finset.univ.filter fun v => v ∉ T.verts).toList
  have hout_len : outside.length ≤ n := by
    simp only [outside, Finset.length_toList]
    exact (Finset.card_filter_le _ _).trans (by simp [n])
  have hq_assign := countQueries_assignAnchors_le hG hinv.hasse hinv.leaves_le outside
  set anchor : V → V := fun v => Cslib.FreeM.eval (pathOracle G) (locateDeepest T r n v)
  have hanchor : ∀ v : V, anchor v ∈ T.verts ∧ Relation.ReflTransGen G.Adj (anchor v) v ∧
      ∀ x ∈ T.verts, Relation.ReflTransGen G.Adj x v →
        Relation.ReflTransGen G.Adj x (anchor v) :=
    fun v => eval_locateDeepest hG hinv.hasse v
  set pairs := Cslib.FreeM.eval (pathOracle G) (assignAnchors T r n outside)
  have hpairs_eq : pairs = outside.map fun v => (v, anchor v) :=
    eval_assignAnchors G r T outside
  set bucket : V → Finset V := fun a =>
    insert a (Finset.univ.filter fun v => (v, a) ∈ pairs)
  have hbucket_eq : ∀ a : V,
      bucket a = insert a (Finset.univ.filter fun v => v ∉ T.verts ∧ anchor v = a) := by
    intro a
    ext v
    simp only [bucket, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, hpairs_eq,
      List.mem_map, Prod.mk.injEq]
    constructor
    · rintro (rfl | ⟨v', hv', rfl, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨(Finset.mem_filter.mp (Finset.mem_toList.mp hv')).2, rfl⟩
    · rintro (rfl | ⟨hvnot, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨v, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvnot⟩),
          rfl, rfl⟩
  have hmem_b : ∀ a, a ∈ bucket a := fun a => Finset.mem_insert_self a _
  set h := n / (l + 1)
  have hsub_spec : ∀ (as : List V), as.Nodup → (∀ a ∈ as, a ∈ T.verts) →
      (∀ u v : V, (Cslib.FreeM.eval (pathOracle G) (learnAllSubtrees bucket hmem_b as)).Adj u v ↔
        ∃ a ∈ as, u ∈ bucket a ∧ v ∈ bucket a ∧ G.Adj u v) ∧
      Cslib.FreeM.countQueries (pathOracle G) (learnAllSubtrees bucket hmem_b as) ≤
        2 * d * (as.map fun a => (bucket a).card).sum * h := by
    intro as
    induction as with
    | nil =>
      intro _ _
      simp [learnAllSubtrees]
    | cons a rest ih =>
      intro hnd has
      obtain ⟨hanot, hnd_rest⟩ := List.nodup_cons.mp hnd
      have haT : a ∈ T.verts := has a List.mem_cons_self
      obtain ⟨hreach_a, harb_a, hht_a⟩ :=
        bucket_properties hG hinv hseen_all anchor hanchor haT (hbucket_eq a) (hmem_b a)
      have hsim_a : ∀ x y : bucket a,
          pathQuery (inducedDigraph G (bucket a)) x y = pathQuery G x.1 y.1 := fun x y =>
        pathQuery_eq_iff.mpr (hreach_a x y)
      obtain ⟨he_a, hq_a⟩ := learnShortTreeFromRoot_spec harb_a (hdeg.induced (bucket a)) hht_a
      obtain ⟨he_rest, hq_rest⟩ := ih hnd_rest (fun b hb => has b (List.mem_cons_of_mem a hb))
      simp only [learnAllSubtrees, Cslib.FreeM.eval_bind, Cslib.FreeM.countQueries_bind,
        Cslib.FreeM.eval_pure, Cslib.FreeM.countQueries_pure, Nat.add_zero,
        eval_liftSubtypePath G hsim_a, countQueries_liftSubtypePath G hsim_a, he_a]
      refine ⟨fun u v => ?_, ?_⟩
      · simp only [Digraph.sup_adj, liftSubtypeDigraph, inducedDigraph_adj, he_rest, List.mem_cons]
        constructor
        · rintro (⟨hu, hv, huv⟩ | ⟨b, hb, hu, hv, huv⟩)
          · exact ⟨a, Or.inl rfl, hu, hv, huv⟩
          · exact ⟨b, Or.inr hb, hu, hv, huv⟩
        · rintro ⟨b, rfl | hb, hu, hv, huv⟩
          · exact Or.inl ⟨hu, hv, huv⟩
          · exact Or.inr ⟨b, hb, hu, hv, huv⟩
      · have hcard_sub : Fintype.card (bucket a) = (bucket a).card := Fintype.card_coe (bucket a)
        rw [hcard_sub] at hq_a
        simp only [List.map_cons, List.sum_cons]
        calc Cslib.FreeM.countQueries (pathOracle (inducedDigraph G (bucket a)))
                (learnShortTreeFromRoot ⟨a, hmem_b a⟩) +
              Cslib.FreeM.countQueries (pathOracle G) (learnAllSubtrees bucket hmem_b rest)
            ≤ 2 * d * (bucket a).card * h +
              2 * d * (rest.map fun b => (bucket b).card).sum * h := Nat.add_le_add hq_a hq_rest
          _ = 2 * d * ((bucket a).card + (rest.map fun b => (bucket b).card).sum) * h := by ring
  obtain ⟨hHsub_adj, hq_sub⟩ := hsub_spec T.verts hinv.hasse.nodup (fun _ h => h)
  set Hsub := Cslib.FreeM.eval (pathOracle G) (learnAllSubtrees bucket hmem_b T.verts)
  have hsum_buckets : (T.verts.map fun a => (bucket a).card).sum ≤ n := by
    have hdisj_b : ∀ a₁ ∈ T.verts, ∀ a₂ ∈ T.verts, a₁ ≠ a₂ →
        Disjoint (bucket a₁) (bucket a₂) := by
      intro a₁ ha₁ a₂ ha₂ hne
      rw [hbucket_eq a₁, hbucket_eq a₂, Finset.disjoint_left]
      intro x hx₁ hx₂
      rcases Finset.mem_insert.mp hx₁ with rfl | hx₁'
      · rcases Finset.mem_insert.mp hx₂ with hEq | hx₂'
        · exact hne hEq
        · exact (Finset.mem_filter.mp hx₂').2.1 ha₁
      · rcases Finset.mem_insert.mp hx₂ with rfl | hx₂'
        · exact (Finset.mem_filter.mp hx₁').2.1 ha₂
        · exact hne ((Finset.mem_filter.mp hx₁').2.2.symm.trans (Finset.mem_filter.mp hx₂').2.2)
    have haux_sum : ∀ (L : List V), L.Nodup → (∀ a ∈ L, a ∈ T.verts) →
        (L.map fun a => (bucket a).card).sum ≤ Fintype.card V := by
      intro L hnd hL
      rw [← List.sum_toFinset (f := fun a => (bucket a).card) hnd]
      rw [← Finset.card_biUnion (fun a₁ ha₁ a₂ ha₂ hne =>
        hdisj_b a₁ (hL a₁ (List.mem_toFinset.mp ha₁)) a₂ (hL a₂ (List.mem_toFinset.mp ha₂)) hne)]
      exact Finset.card_le_univ _
    exact haux_sum T.verts hinv.hasse.nodup (fun _ h => h)
  have hHsub_le : Hsub ≤ G := fun u v huv => by
    obtain ⟨-, -, -, -, hGuv⟩ := (hHsub_adj u v).mp huv
    exact hGuv
  have hwalk : ∀ b ∈ T.verts.erase r,
      let u := Cslib.FreeM.eval (pathOracle G) (walkDownToParent Hsub b n (T.par b))
      G.Adj u b ∧
      Cslib.FreeM.countQueries (pathOracle G) (walkDownToParent Hsub b n (T.par b)) ≤
        d * (h + 1) := by
    intro b hb
    obtain ⟨hbr, hbT⟩ := (hinv.hasse.nodup.mem_erase_iff).mp hb
    set a := T.par b
    have haT : a ∈ T.verts := hinv.hasse.par_mem b hbT hbr
    have hab_tr : Relation.TransGen G.Adj a b := hinv.hasse.par_trans b hbT hbr
    obtain ⟨u0, hu0b, hu0_uniq⟩ := hG.existsUnique_parent hbr
    have hau0 : Relation.ReflTransGen G.Adj a u0 := by
      rcases Relation.TransGen.tail'_iff.mp hab_tr with ⟨w, haw, hwb⟩
      have : w = u0 := hu0_uniq w hwb
      exact this ▸ haw
    have hu0_mem : u0 ∈ bucket a := by
      rw [hbucket_eq a]
      by_cases hu0a : u0 = a
      · rw [hu0a]; exact Finset.mem_insert_self a _
      · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ u0, ?_, ?_⟩)
        · intro hu0T
          have hle := hinv.hasse.par_max b hbT hbr u0 hu0T (.single hu0b)
          exact hu0a (hG.isDAG.antisymm_reflTransGen hle hau0)
        · have h1 := (hanchor u0).2.2 a haT hau0
          have h2 := hinv.hasse.par_max b hbT hbr (anchor u0) (hanchor u0).1
            (Relation.TransGen.tail'_iff.mpr ⟨u0, (hanchor u0).2.1, hu0b⟩)
          exact hG.isDAG.antisymm_reflTransGen h2 h1
    obtain ⟨hreach_a, harb_a, hht_a⟩ :=
      bucket_properties hG hinv hseen_all anchor hanchor haT (hbucket_eq a) (hmem_b a)
    have hwalk_ind : ∀ (k : ℕ) (fuel : ℕ) (cur : V) (hcur : cur ∈ bucket a),
        (∃ p : List (bucket a), (inducedDigraph G (bucket a)).IsDipath
          ⟨cur, hcur⟩ ⟨u0, hu0_mem⟩ p ∧ p.length = k + 1) →
        k + 1 ≤ fuel →
        Cslib.FreeM.eval (pathOracle G) (walkDownToParent Hsub b fuel cur) = u0 ∧
        Cslib.FreeM.countQueries (pathOracle G) (walkDownToParent Hsub b fuel cur) ≤
          d * (k + 1) := by
      intro k
      induction k with
      | zero =>
        intro fuel cur hcur ⟨p, hp, hplen⟩ hfuel
        have hcur_eq : cur = u0 := by
          cases p with
          | nil => simp at hplen
          | cons x xs =>
            cases xs with
            | nil =>
              simp only [Digraph.IsDipath, List.head?_cons, List.getLast?_singleton,
                Option.some.injEq] at hp
              exact congrArg Subtype.val (hp.2.1.symm.trans hp.2.2.1)
            | cons _ _ => simp at hplen
        subst hcur_eq
        cases fuel with
        | zero => omega
        | succ fuel =>
          simp only [walkDownToParent, Cslib.FreeM.eval_bind, Cslib.FreeM.countQueries_bind]
          have hnone : Cslib.FreeM.eval (pathOracle G)
              (findChildReaching b (children Hsub cur).toList) = none := by
            cases hoc : Cslib.FreeM.eval (pathOracle G)
                (findChildReaching b (children Hsub cur).toList) with
            | none => rfl
            | some c =>
              obtain ⟨hc_mem, hcb⟩ := (eval_findChildReaching G b _).1 c hoc
              have huc : Hsub.Adj cur c := mem_children.mp (Finset.mem_toList.mp hc_mem)
              obtain ⟨a', ha'T, hcur_a', hc_a', hGuc⟩ := (hHsub_adj cur c).mp huc
              have hcb_eq : c = b := by
                rcases Relation.ReflTransGen.cases_tail hcb with rfl | ⟨w, hcw, hwb⟩
                · rfl
                · have hw : w = cur := hu0_uniq w hwb
                  subst w
                  exact absurd (Relation.TransGen.head'_iff.mpr ⟨c, hGuc, hcw⟩)
                    (hG.isDAG.irrefl cur)
              subst hcb_eq
              rw [hbucket_eq a'] at hcur_a' hc_a'
              have hba' : c = a' := by
                rcases Finset.mem_insert.mp hc_a' with hEq | hfilt
                · exact hEq
                · exact absurd hbT (Finset.mem_filter.mp hfilt).2.1
              subst hba'
              have hacur : Relation.ReflTransGen G.Adj c cur := by
                rcases Finset.mem_insert.mp hcur_a' with rfl | hfilt
                · exact .refl
                · exact (Finset.mem_filter.mp hfilt).2.2 ▸ (hanchor cur).2.1
              exact absurd (Relation.TransGen.tail'_iff.mpr ⟨cur, hacur, hGuc⟩) (hG.isDAG.irrefl c)
          rw [hnone]
          simp only [Cslib.FreeM.eval_pure, Cslib.FreeM.countQueries_pure, Nat.add_zero]
          refine ⟨trivial, ?_⟩
          have hq := countQueries_findChildReaching_le G b (children Hsub cur).toList
          have hcard : (children Hsub cur).toList.length ≤ d := by
            rw [Finset.length_toList]
            have hsub_c : children Hsub cur ⊆ children G cur := fun x hx =>
              mem_children.mpr (hHsub_le (mem_children.mp hx))
            have := hdeg cur
            rw [outDegree_eq_card_children] at this
            exact (Finset.card_le_card hsub_c).trans (by omega)
          omega
      | succ k ih =>
        intro fuel cur hcur ⟨p, hp, hplen⟩ hfuel
        cases fuel with
        | zero => omega
        | succ fuel =>
          cases p with
          | nil => simp at hplen
          | cons x xs =>
            cases xs with
            | nil => simp at hplen
            | cons y ys =>
              simp only [Digraph.IsDipath, List.head?_cons, Option.some.injEq,
                List.isChain_cons_cons] at hp
              rcases hp with ⟨hnd_p, rfl, hlst_p, hxy_adj, htail_ch⟩
              have hxy_Hsub : Hsub.Adj cur y.1 :=
                (hHsub_adj cur y.1).mpr ⟨a, haT, hcur, y.2, hxy_adj⟩
              have hy_child : y.1 ∈ (children Hsub cur).toList :=
                Finset.mem_toList.mpr (mem_children.mpr hxy_Hsub)
              have htail_dip :
                  (inducedDigraph G (bucket a)).IsDipath y ⟨u0, hu0_mem⟩ (y :: ys) := by
                refine ⟨(List.nodup_cons.mp hnd_p).2, rfl, ?_, htail_ch⟩
                rw [List.getLast?_cons_cons] at hlst_p
                exact hlst_p
              have hyu0 : Relation.ReflTransGen G.Adj y.1 u0 :=
                (hreach_a y ⟨u0, hu0_mem⟩).mp (reflTransGen_of_isDipath htail_dip)
              have hyb : Relation.ReflTransGen G.Adj y.1 b := hyu0.tail hu0b
              simp only [walkDownToParent, Cslib.FreeM.eval_bind, Cslib.FreeM.countQueries_bind]
              cases hoc : Cslib.FreeM.eval (pathOracle G)
                  (findChildReaching b (children Hsub cur).toList) with
              | none =>
                exact absurd hyb ((eval_findChildReaching G b _).2 hoc y.1 hy_child)
              | some c =>
                obtain ⟨hc_mem, hcb⟩ := (eval_findChildReaching G b _).1 c hoc
                have hxc : G.Adj cur c := hHsub_le (mem_children.mp (Finset.mem_toList.mp hc_mem))
                have hcy : c = y.1 := by
                  by_contra hne
                  have hdisj := hG.disjoint_descendants_children hxc hxy_adj hne
                  exact Finset.disjoint_left.mp hdisj (mem_descendants.mpr hcb)
                    (mem_descendants.mpr hyb)
                subst hcy
                obtain ⟨he_next, hq_next⟩ :=
                  ih fuel y.1 y.2 ⟨y :: ys, htail_dip, by simp at hplen ⊢; omega⟩ (by omega)
                refine ⟨he_next, ?_⟩
                have hq1 := countQueries_findChildReaching_le G b (children Hsub cur).toList
                have hcard : (children Hsub cur).toList.length ≤ d := by
                  rw [Finset.length_toList]
                  have hsub_c : children Hsub cur ⊆ children G cur := fun z hz =>
                    mem_children.mpr (hHsub_le (mem_children.mp hz))
                  have := hdeg cur
                  rw [outDegree_eq_card_children] at this
                  exact (Finset.card_le_card hsub_c).trans (by omega)
                calc Cslib.FreeM.countQueries (pathOracle G)
                        (findChildReaching b (children Hsub cur).toList) +
                      Cslib.FreeM.countQueries (pathOracle G) (walkDownToParent Hsub b fuel y.1)
                    ≤ d + d * (k + 1) := Nat.add_le_add (hq1.trans hcard) hq_next
                  _ = d * (k + 1 + 1) := by ring
    obtain ⟨p0, hp0⟩ := (hG.isDAG.induced (bucket a)).reflTransGen_iff_exists_dipath.mp
      ((hreach_a ⟨a, hmem_b a⟩ ⟨u0, hu0_mem⟩).mpr hau0)
    have hp0_pos : 1 ≤ p0.length := by
      cases p0 with
      | nil => simp [Digraph.IsDipath] at hp0
      | cons _ _ => simp
    have hp0_le_h : p0.length ≤ h + 1 := hht_a _ _ p0 hp0
    have hp0_le_n : p0.length ≤ n := by
      have hlen := (isDipath_induced_map hp0).1.length_le_card
      simpa [List.length_map, n] using hlen
    obtain ⟨hu_eq, hq_w⟩ := hwalk_ind (p0.length - 1) n a (hmem_b a)
      ⟨p0, hp0, by omega⟩ (by omega)
    exact ⟨hu_eq ▸ hu0b, hq_w.trans (Nat.mul_le_mul_left d (by omega))⟩
  have hconn_spec : ∀ (bs : List V), (∀ b ∈ bs, b ∈ T.verts.erase r) →
      (∀ u v : V, (Cslib.FreeM.eval (pathOracle G) (reconnectSkel T Hsub n bs)).Adj u v ↔
        v ∈ bs ∧ G.Adj u v) ∧
      Cslib.FreeM.countQueries (pathOracle G) (reconnectSkel T Hsub n bs) ≤
        bs.length * (d * (h + 1)) := by
    intro bs
    induction bs with
    | nil => intro _; simp [reconnectSkel]
    | cons b bs ih =>
      intro hbs
      obtain ⟨hub, hqb⟩ := hwalk b (hbs b List.mem_cons_self)
      obtain ⟨he_r, hq_r⟩ := ih (fun x hx => hbs x (List.mem_cons_of_mem b hx))
      have hbr : b ≠ r := ((hinv.hasse.nodup.mem_erase_iff).mp (hbs b List.mem_cons_self)).1
      simp only [reconnectSkel, Cslib.FreeM.eval_bind, Cslib.FreeM.countQueries_bind,
        Cslib.FreeM.eval_pure, Cslib.FreeM.countQueries_pure, Nat.add_zero, List.length_cons]
      refine ⟨fun u v => ?_, ?_⟩
      · simp only [Digraph.sup_adj, singleEdge_adj, he_r, List.mem_cons]
        constructor
        · rintro (⟨rfl, rfl⟩ | ⟨hv, huv⟩)
          · exact ⟨Or.inl rfl, hub⟩
          · exact ⟨Or.inr hv, huv⟩
        · rintro ⟨rfl | hv, huv⟩
          · exact Or.inl ⟨(hG.existsUnique_parent hbr).unique huv hub, rfl⟩
          · exact Or.inr ⟨hv, huv⟩
      · calc Cslib.FreeM.countQueries (pathOracle G) (walkDownToParent Hsub b n (T.par b)) +
            Cslib.FreeM.countQueries (pathOracle G) (reconnectSkel T Hsub n bs)
            ≤ d * (h + 1) + bs.length * (d * (h + 1)) := Nat.add_le_add hqb hq_r
          _ = (bs.length + 1) * (d * (h + 1)) := by ring
  obtain ⟨hHconn_adj, hq_conn⟩ := hconn_spec (T.verts.erase r) (fun _ h => h)
  simp only [learnArbitraryTreeFromRootParam, Cslib.FreeM.eval_bind, Cslib.FreeM.countQueries_bind,
    Cslib.FreeM.eval_pure, Cslib.FreeM.countQueries_pure, Nat.add_zero]
  refine ⟨?_, ?_⟩
  · ext u v
    simp only [Digraph.sup_adj]
    change Hsub.Adj u v ∨
      (Cslib.FreeM.eval (pathOracle G) (reconnectSkel T Hsub n (T.verts.erase r))).Adj u v ↔
      G.Adj u v
    rw [hHsub_adj, hHconn_adj]
    constructor
    · rintro (⟨-, -, -, -, huv⟩ | ⟨-, huv⟩) <;> exact huv
    · intro huv
      have hvr : v ≠ r := fun hr => (hG.root_unique r).mpr rfl u (hr ▸ huv)
      by_cases hvT : v ∈ T.verts
      · exact Or.inr ⟨(hinv.hasse.nodup.mem_erase_iff).mpr ⟨hvr, hvT⟩, huv⟩
      · left
        refine ⟨anchor v, (hanchor v).1, ?_, ?_, huv⟩
        · rw [hbucket_eq (anchor v)]
          by_cases huEq : u = anchor v
          · exact huEq ▸ Finset.mem_insert_self _ _
          · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_, ?_⟩)
            · intro huT
              have h1 := (hanchor v).2.2 u huT (.single huv)
              have hav : Relation.ReflTransGen G.Adj (anchor v) v := (hanchor v).2.1
              have hau : Relation.ReflTransGen G.Adj (anchor v) u := by
                rcases Relation.ReflTransGen.cases_tail hav with hEq | ⟨w, haw, hwv⟩
                · exact absurd (hEq ▸ (hanchor v).1) hvT
                · exact ((hG.existsUnique_parent hvr).unique hwv huv) ▸ haw
              exact huEq (hG.isDAG.antisymm_reflTransGen h1 hau)
            · have hav : Relation.ReflTransGen G.Adj (anchor v) v := (hanchor v).2.1
              have hau : Relation.ReflTransGen G.Adj (anchor v) u := by
                rcases Relation.ReflTransGen.cases_tail hav with hEq | ⟨w, haw, hwv⟩
                · exact absurd (hEq ▸ (hanchor v).1) hvT
                · exact ((hG.existsUnique_parent hvr).unique hwv huv) ▸ haw
              have h1 := (hanchor u).2.2 (anchor v) (hanchor v).1 hau
              have h2 := (hanchor v).2.2 (anchor u) (hanchor u).1 ((hanchor u).2.1.tail huv)
              exact hG.isDAG.antisymm_reflTransGen h2 h1
        · rw [hbucket_eq (anchor v)]
          exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvT, rfl⟩)
  · have hT_len : (T.verts.erase r).length ≤ n :=
      (List.length_erase_le).trans hinv.hasse.nodup.length_le_card
    have h1 : Cslib.FreeM.countQueries (pathOracle G) (buildSkelAux r l n ⟨[r], fun _ => r⟩ ws) ≤
        n * l * (Nat.log 2 n + 2) := by
      calc _ ≤ ws.length * (l * (Nat.log 2 n + 2)) := hq_skel
        _ ≤ n * (l * (Nat.log 2 n + 2)) := Nat.mul_le_mul_right _ hws_len
        _ = n * l * (Nat.log 2 n + 2) := by ring
    have h2 : Cslib.FreeM.countQueries (pathOracle G) (assignAnchors T r n outside) ≤
        n * l * (Nat.log 2 n + 2) := by
      calc _ ≤ outside.length * (l * (Nat.log 2 n + 1)) := hq_assign
        _ ≤ n * (l * (Nat.log 2 n + 2)) :=
            Nat.mul_le_mul hout_len (Nat.mul_le_mul_left l (by omega))
        _ = n * l * (Nat.log 2 n + 2) := by ring
    have h3 : Cslib.FreeM.countQueries (pathOracle G) (learnAllSubtrees bucket hmem_b T.verts) ≤
        2 * d * n * (h + 1) := by
      calc _ ≤ 2 * d * (T.verts.map fun a => (bucket a).card).sum * h := hq_sub
        _ ≤ 2 * d * n * h := Nat.mul_le_mul_right h (Nat.mul_le_mul_left (2 * d) hsum_buckets)
        _ ≤ 2 * d * n * (h + 1) := Nat.mul_le_mul_left _ (by omega)
    have h4 : Cslib.FreeM.countQueries (pathOracle G)
        (reconnectSkel T Hsub n (T.verts.erase r)) ≤ d * n * (h + 1) := by
      calc _ ≤ (T.verts.erase r).length * (d * (h + 1)) := hq_conn
        _ ≤ n * (d * (h + 1)) := Nat.mul_le_mul_right _ hT_len
        _ = d * n * (h + 1) := by ring
    change Cslib.FreeM.countQueries (pathOracle G) (buildSkelAux r l n ⟨[r], fun _ => r⟩ ws) +
        (Cslib.FreeM.countQueries (pathOracle G) (assignAnchors T r n outside) +
        (Cslib.FreeM.countQueries (pathOracle G) (learnAllSubtrees bucket hmem_b T.verts) +
        Cslib.FreeM.countQueries (pathOracle G) (reconnectSkel T Hsub n (T.verts.erase r)))) ≤ _
    calc _ ≤ n * l * (Nat.log 2 n + 2) + (n * l * (Nat.log 2 n + 2) +
              (2 * d * n * (h + 1) + d * n * (h + 1))) :=
            Nat.add_le_add h1 (Nat.add_le_add h2 (Nat.add_le_add h3 h4))
      _ = 2 * n * l * (Nat.log 2 n + 2) + 3 * d * n * (h + 1) := by ring

/-- Optimal choice of skeleton leaf budget `l = max 1 ⌊√(n / max 1 ⌊log₂ n⌋)⌋`. -/
def optLeafParam (n : ℕ) : ℕ :=
  max 1 (Nat.sqrt (n / max 1 (Nat.log 2 n)))

/-- Deterministic arbitrary-height tree learning algorithm from a known root `r`. -/
noncomputable def learnArbitraryTreeFromRoot {V : Type} [Fintype V] [DecidableEq V] (r : V) :
    Cslib.FreeM (PathQuery V) (Digraph V) :=
  learnArbitraryTreeFromRootParam (optLeafParam (Fintype.card V)) r

/-- Deterministic arbitrary-height directed rooted tree learning algorithm (unknown root). -/
noncomputable def learnArbitraryTreeProg {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] :
    Cslib.FreeM (PathQuery V) (V × Digraph V) := do
  let r ← findRootProg
  let G ← learnArbitraryTreeFromRoot r
  pure (r, G)

/-- Analytic bound turning the parameterized query complexity into `C(d) * n^(3/2) * √(log n)` for
all `n ≥ 2`. -/
private theorem optLeafParam_bound {d n : ℕ} (hn : 2 ≤ n) :
    ((2 * n * optLeafParam n * (Nat.log 2 n + 2) +
      3 * d * n * (n / (optLeafParam n + 1) + 1) : ℕ) : ℝ) ≤
      (24 + 12 * (d : ℝ)) * (n : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Real.log (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog2_pos : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by omega) (by simpa using hn)
  set L := Nat.log 2 n
  have hL_max : max 1 L = L := max_eq_right hlog2_pos
  have h2pow : (2 : ℝ) ^ L ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hL_le_log : (L : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
    have h := Real.log_le_log (by positivity) h2pow
    rwa [Real.log_pow] at h
  have hlog2_lb : (1 / 2 : ℝ) ≤ Real.log 2 := half_le_log_two
  have hL_le_2log : (L : ℝ) ≤ 2 * Real.log (n : ℝ) := by nlinarith
  have hlog_pos : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := by
    have h1 : (1 : ℝ) ≤ L := by exact_mod_cast hlog2_pos
    nlinarith
  have hsqrt_log_pos : 0 < Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_pos.mpr (by linarith)
  have hsqrt_n_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hn32 : (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) * Real.sqrt (n : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hn_pos.le (by norm_num)]
    norm_num
  set l := optLeafParam n
  have hl_eq : l = max 1 (Nat.sqrt (n / L)) := by
    change max 1 (Nat.sqrt (n / max 1 L)) = max 1 (Nat.sqrt (n / L))
    rw [hL_max]
  have hl_le : (l : ℝ) ≤ Real.sqrt ((n : ℝ) / (L : ℝ)) + 1 := by
    rw [hl_eq]
    by_cases h1 : Nat.sqrt (n / L) ≤ 1
    · rw [max_eq_left h1]
      have : (0 : ℝ) ≤ Real.sqrt ((n : ℝ) / (L : ℝ)) := Real.sqrt_nonneg _
      push_cast; linarith
    · rw [max_eq_right (by omega)]
      have hsq : ((Nat.sqrt (n / L) : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) / (L : ℝ) := by
        have hnat : Nat.sqrt (n / L) * Nat.sqrt (n / L) ≤ n / L := Nat.sqrt_le (n / L)
        have hdiv : ((n / L : ℕ) : ℝ) ≤ (n : ℝ) / (L : ℝ) := Nat.cast_div_le
        have hnatR : ((Nat.sqrt (n / L) : ℕ) : ℝ) ^ 2 ≤ ((n / L : ℕ) : ℝ) := by
          rw [sq]; exact_mod_cast hnat
        exact hnatR.trans hdiv
      have hle_sqrt : ((Nat.sqrt (n / L) : ℕ) : ℝ) ≤ Real.sqrt ((n : ℝ) / (L : ℝ)) :=
        Real.le_sqrt_of_sq_le hsq
      linarith
  have hL_pos_R : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hterm1 : (l : ℝ) * ((L : ℝ) + 2) ≤
      12 * Real.sqrt (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) := by
    have hL2 : (L : ℝ) + 2 ≤ 3 * (L : ℝ) := by
      have : (1 : ℝ) ≤ L := by exact_mod_cast hlog2_pos
      linarith
    have hmul : Real.sqrt ((n : ℝ) / (L : ℝ)) * (L : ℝ) =
        Real.sqrt (n : ℝ) * Real.sqrt (L : ℝ) := by
      have hsqL : Real.sqrt (L : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hL_pos_R
      rw [Real.sqrt_div hn_pos.le, div_mul_eq_mul_div]
      nth_rw 1 [← Real.mul_self_sqrt hL_pos_R.le]
      field_simp
    have hsqrtL_le : Real.sqrt (L : ℝ) ≤ 2 * Real.sqrt (Real.log (n : ℝ)) := by
      calc Real.sqrt (L : ℝ) ≤ Real.sqrt (2 * Real.log (n : ℝ)) := Real.sqrt_le_sqrt hL_le_2log
        _ = Real.sqrt 2 * Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_mul (by norm_num) _
        _ ≤ 2 * Real.sqrt (Real.log (n : ℝ)) := by
            have : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
            nlinarith
    have hL_le_n : (L : ℝ) ≤ (n : ℝ) := by
      have hnat : L ≤ n :=
        (Nat.lt_two_pow_self (n := L)).le.trans (Nat.pow_log_le_self 2 (by omega))
      exact_mod_cast hnat
    have hL_le_sq : (L : ℝ) ≤ Real.sqrt (n : ℝ) * Real.sqrt (L : ℝ) := by
      nth_rw 1 [← Real.mul_self_sqrt hL_pos_R.le]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hL_le_n) (Real.sqrt_nonneg _)
    calc (l : ℝ) * ((L : ℝ) + 2)
        ≤ (Real.sqrt ((n : ℝ) / (L : ℝ)) + 1) * (3 * (L : ℝ)) :=
          mul_le_mul hl_le hL2 (by positivity) (by positivity)
      _ = 3 * (Real.sqrt ((n : ℝ) / (L : ℝ)) * (L : ℝ) + (L : ℝ)) := by ring
      _ = 3 * (Real.sqrt (n : ℝ) * Real.sqrt (L : ℝ) + (L : ℝ)) := by rw [hmul]
      _ ≤ 3 * (Real.sqrt (n : ℝ) * Real.sqrt (L : ℝ) +
          Real.sqrt (n : ℝ) * Real.sqrt (L : ℝ)) := by linarith
      _ = 6 * Real.sqrt (n : ℝ) * Real.sqrt (L : ℝ) := by ring
      _ ≤ 6 * Real.sqrt (n : ℝ) * (2 * Real.sqrt (Real.log (n : ℝ))) := by nlinarith
      _ = 12 * Real.sqrt (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) := by ring
  have hterm2 : ((n / (l + 1) : ℕ) : ℝ) + 1 ≤
      4 * Real.sqrt (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) := by
    have hl1_sq : n / L < (l + 1) ^ 2 := by
      have hge : Nat.sqrt (n / L) ≤ l := by rw [hl_eq]; exact le_max_right _ _
      have hlt := Nat.lt_succ_sqrt (n / L)
      calc n / L < (Nat.sqrt (n / L) + 1) * (Nat.sqrt (n / L) + 1) := hlt
        _ ≤ (l + 1) * (l + 1) := Nat.mul_le_mul (by omega) (by omega)
        _ = (l + 1) ^ 2 := by ring
    have hdiv_ge : (n : ℝ) / (L : ℝ) - 1 ≤ ((n / L : ℕ) : ℝ) := by
      have hnat : n < (n / L + 1) * L := by
        have := Nat.div_add_mod n L
        have := Nat.mod_lt n (by omega : 0 < L)
        nlinarith
      have hR : (n : ℝ) < (((n / L : ℕ) : ℝ) + 1) * (L : ℝ) := by exact_mod_cast hnat
      rw [sub_le_iff_le_add]
      exact (div_le_iff₀ hL_pos_R).mpr hR.le
    have hdiv_le_l1 : ((n / (l + 1) : ℕ) : ℝ) ≤ (n : ℝ) / ((l : ℝ) + 1) := by
      have := Nat.cast_div_le (α := ℝ) (m := n) (n := l + 1)
      simpa using this
    have hn_div_le : (n : ℝ) / ((l : ℝ) + 1) ≤
        2 * Real.sqrt (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) := by
      have hl1_pos : (0 : ℝ) < (l : ℝ) + 1 := by positivity
      rw [div_le_iff₀ hl1_pos]
      by_cases hnL : n < 2 * L
      · have hnR : (n : ℝ) ≤ 4 * Real.log (n : ℝ) := by
          have : (n : ℝ) < 2 * (L : ℝ) := by exact_mod_cast hnL
          linarith
        have hsq_n : Real.sqrt (n : ℝ) ≤ 2 * Real.sqrt (Real.log (n : ℝ)) := by
          calc Real.sqrt (n : ℝ) ≤ Real.sqrt (4 * Real.log (n : ℝ)) := Real.sqrt_le_sqrt hnR
            _ = Real.sqrt 4 * Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_mul (by norm_num) _
            _ = 2 * Real.sqrt (Real.log (n : ℝ)) := by
                rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        have hl1_ge1 : (1 : ℝ) ≤ (l : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) l]
        calc (n : ℝ) = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
              (Real.mul_self_sqrt hn_pos.le).symm
          _ ≤ Real.sqrt (n : ℝ) * (2 * Real.sqrt (Real.log (n : ℝ))) := by nlinarith
          _ = 2 * Real.sqrt (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) * 1 := by ring
          _ ≤ 2 * Real.sqrt (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) * ((l : ℝ) + 1) := by
              exact mul_le_mul_of_nonneg_left hl1_ge1 (by positivity)
      · have h2L : 2 * L ≤ n := by omega
        have hdiv_pos : (n : ℝ) / (2 * (L : ℝ)) ≤ ((n / L : ℕ) : ℝ) := by
          have h1 : (n : ℝ) / (L : ℝ) ≥ 2 := by
            rw [ge_iff_le, le_div_iff₀ hL_pos_R]
            exact_mod_cast h2L
          have h2 : (n : ℝ) / (2 * (L : ℝ)) = ((n : ℝ) / (L : ℝ)) / 2 := by ring
          linarith
        have hl1_lb : Real.sqrt ((n : ℝ) / (2 * (L : ℝ))) ≤ (l : ℝ) + 1 := by
          refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
          have hsqR : ((n / L : ℕ) : ℝ) ≤ ((l : ℝ) + 1) ^ 2 := by exact_mod_cast hl1_sq.le
          exact hdiv_pos.trans hsqR
        have h2L_le : (2 * (L : ℝ)) ≤ 4 * Real.log (n : ℝ) := by linarith
        have hsqrt_prod : Real.sqrt (2 * (L : ℝ)) ≤ 2 * Real.sqrt (Real.log (n : ℝ)) := by
          calc Real.sqrt (2 * (L : ℝ)) ≤ Real.sqrt (4 * Real.log (n : ℝ)) :=
                Real.sqrt_le_sqrt h2L_le
            _ = 2 * Real.sqrt (Real.log (n : ℝ)) := by
                rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
                  Real.sqrt_sq (by norm_num)]
        calc (n : ℝ)
            = Real.sqrt (n : ℝ) * Real.sqrt (2 * (L : ℝ)) *
                Real.sqrt ((n : ℝ) / (2 * (L : ℝ))) := by
              have hsq2L : Real.sqrt (2 * (L : ℝ)) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
              rw [Real.sqrt_div hn_pos.le]
              field_simp
              exact (Real.sq_sqrt hn_pos.le).symm
          _ ≤ Real.sqrt (n : ℝ) * (2 * Real.sqrt (Real.log (n : ℝ))) * ((l : ℝ) + 1) := by
              have hA : Real.sqrt (n : ℝ) * Real.sqrt (2 * (L : ℝ)) ≤
                  Real.sqrt (n : ℝ) * (2 * Real.sqrt (Real.log (n : ℝ))) := by nlinarith
              exact mul_le_mul hA hl1_lb (Real.sqrt_nonneg _) (by positivity)
          _ = 2 * Real.sqrt (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) * ((l : ℝ) + 1) := by ring
    have h1_le : (1 : ℝ) ≤ 2 * Real.sqrt (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) := by
      have hsn : (1 : ℝ) ≤ Real.sqrt (n : ℝ) :=
        Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ n))
      have hsl : (1 / 2 : ℝ) ≤ Real.sqrt (Real.log (n : ℝ)) := by
        refine Real.le_sqrt_of_sq_le ?_
        linarith
      nlinarith
    linarith
  push_cast
  rw [hn32]
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hA : 2 * (n : ℝ) * (l : ℝ) * ((L : ℝ) + 2) ≤
      24 * ((n : ℝ) * Real.sqrt (n : ℝ)) * Real.sqrt (Real.log (n : ℝ)) := by
    have := mul_le_mul_of_nonneg_left hterm1 (show (0 : ℝ) ≤ 2 * (n : ℝ) by positivity)
    linarith
  have hB : 3 * (d : ℝ) * (n : ℝ) * (((n / (l + 1) : ℕ) : ℝ) + 1) ≤
      12 * (d : ℝ) * ((n : ℝ) * Real.sqrt (n : ℝ)) * Real.sqrt (Real.log (n : ℝ)) := by
    have := mul_le_mul_of_nonneg_left hterm2 (show (0 : ℝ) ≤ 3 * (d : ℝ) * (n : ℝ) by positivity)
    linarith
  linarith

/-- **Theorem `thm:arbitrary` (`main.tex:448-450`, Appendix A `main.tex:940-947`)**: One can
deterministically learn a fixed-degree directed rooted tree of arbitrary height using
`O(n^{3/2} √(log n))` path queries (explicitly at most `(25 + 12 d) n^{3/2} √(log n)` for `n ≥ 2`).
-/
theorem learn_arbitrary_directed_tree {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} {r : V} (hG : IsArborescence G r) {d : ℕ}
    (hdeg : MaxDegreeLe G d) (hn : 2 ≤ Fintype.card V) :
    Cslib.FreeM.eval (pathOracle G) (learnArbitraryTreeProg (V := V)) = (r, G) ∧
    (Cslib.FreeM.countQueries (pathOracle G) (learnArbitraryTreeProg (V := V)) : ℝ) ≤
      (25 + 12 * (d : ℝ)) * (Fintype.card V : ℝ) ^ (3 / 2 : ℝ) *
        Real.sqrt (Real.log (Fintype.card V : ℝ)) := by
  have hr : Cslib.FreeM.eval (pathOracle G) (findRootProg (V := V)) = r :=
    eval_findRootProg_rooted hG.toIsRootedDAG
  have hl1 : 1 ≤ optLeafParam (Fintype.card V) := le_max_left 1 _
  obtain ⟨he, hq⟩ := learn_arbitrary_directed_tree_from_root_param hG hdeg hl1
  refine ⟨?_, ?_⟩
  · simp [learnArbitraryTreeProg, learnArbitraryTreeFromRoot, hr, he]
  · simp only [learnArbitraryTreeProg, learnArbitraryTreeFromRoot, Cslib.FreeM.countQueries_bind,
      hr, countQueries_findRootProg, Cslib.FreeM.countQueries_pure, Nat.add_zero]
    have hbound := optLeafParam_bound (d := d) hn
    set l0 := optLeafParam (Fintype.card V)
    have hqR : (Cslib.FreeM.countQueries (pathOracle G)
        (learnArbitraryTreeFromRootParam l0 r) : ℝ) ≤
        ((2 * Fintype.card V * l0 * (Nat.log 2 (Fintype.card V) + 2) +
          3 * d * Fintype.card V * (Fintype.card V / (l0 + 1) + 1) : ℕ) : ℝ) := by
      exact_mod_cast hq
    have hrootR : ((Fintype.card V - 1 : ℕ) : ℝ) ≤
        (Fintype.card V : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Real.log (Fintype.card V : ℝ)) := by
      have hn_pos : (0 : ℝ) < Fintype.card V := by positivity
      have hn32 : (Fintype.card V : ℝ) ^ (3 / 2 : ℝ) =
          (Fintype.card V : ℝ) * Real.sqrt (Fintype.card V : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hn_pos.le (by norm_num)]
        norm_num
      have hlog : (1 / 2 : ℝ) ≤ Real.log (Fintype.card V : ℝ) := by
        have h2 : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
        linarith [Real.log_le_log (by norm_num) h2, half_le_log_two]
      have hsqrt_prod : (1 : ℝ) ≤ Real.sqrt (Fintype.card V : ℝ) *
          Real.sqrt (Real.log (Fintype.card V : ℝ)) := by
        have h2 : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
        have hprod : (1 : ℝ) ≤ (Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ) := by
          nlinarith
        rw [← Real.sqrt_mul hn_pos.le]
        exact Real.one_le_sqrt.mpr hprod
      have hsub : ((Fintype.card V - 1 : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) := by
        exact_mod_cast Nat.sub_le (Fintype.card V) 1
      rw [hn32, mul_assoc]
      nlinarith
    push_cast
    linarith

/-- **Theorem `thm:alg_reduction` (arbitrary-height part, `main.tex:459-461, 1008-1014`)**: Any
fixed-degree undirected tree `T` of arbitrary height can be deterministically learned using
`O(n^{3/2} √(log n))` separator queries. -/
theorem learn_undirected_tree_arbitrary {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {d : ℕ}
    (hdeg : ∀ v : V, T.degree v ≤ d) (hn : 2 ≤ Fintype.card V) :
    Cslib.FreeM.eval (sepOracle T)
      (learnUndirectedTreeOfDirected learnArbitraryTreeFromRoot) = T ∧
    (Cslib.FreeM.countQueries (sepOracle T)
      (learnUndirectedTreeOfDirected learnArbitraryTreeFromRoot) : ℝ) ≤
      (24 + 12 * (d : ℝ)) * (Fintype.card V : ℝ) ^ (3 / 2 : ℝ) *
        Real.sqrt (Real.log (Fintype.card V : ℝ)) := by
  have hl1 : 1 ≤ optLeafParam (Fintype.card V) := le_max_left 1 _
  have hspec := learnUndirectedTreeOfDirected_spec learnArbitraryTreeFromRoot hT (fun r =>
    learn_arbitrary_directed_tree_from_root_param (orientTree_isArborescence hT r)
      (orientTree_maxDegreeLe hT r hdeg) hl1)
  refine ⟨hspec.1, ?_⟩
  set l0 := optLeafParam (Fintype.card V)
  have hR : (Cslib.FreeM.countQueries (sepOracle T)
      (learnUndirectedTreeOfDirected learnArbitraryTreeFromRoot) : ℝ) ≤
      ((2 * Fintype.card V * l0 * (Nat.log 2 (Fintype.card V) + 2) +
        3 * d * Fintype.card V * (Fintype.card V / (l0 + 1) + 1) : ℕ) : ℝ) := by
    exact_mod_cast hspec.2
  exact hR.trans (optLeafParam_bound (d := d) hn)

/-- **Theorem `thm:alg_reduction` (`main.tex:459-461, 1008-1014`)**: Combined deterministic
separator-query learning theorem for fixed-degree undirected trees of height `h` (`O(n h)`
queries) and arbitrary height (`O(n^{3/2} √(log n))` queries). -/
theorem thm_alg_reduction {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {d : ℕ}
    (hdeg : ∀ v : V, T.degree v ≤ d) :
    (∀ h : ℕ, UndirectedTreeHeightLe hT h →
      Cslib.FreeM.eval (sepOracle T) (learnUndirectedTreeOfDirected learnShortTreeFromRoot) = T ∧
      Cslib.FreeM.countQueries (sepOracle T)
        (learnUndirectedTreeOfDirected learnShortTreeFromRoot) ≤ 4 * d * Fintype.card V * h) ∧
    (2 ≤ Fintype.card V →
      Cslib.FreeM.eval (sepOracle T)
        (learnUndirectedTreeOfDirected learnArbitraryTreeFromRoot) = T ∧
      (Cslib.FreeM.countQueries (sepOracle T)
        (learnUndirectedTreeOfDirected learnArbitraryTreeFromRoot) : ℝ) ≤
        (24 + 12 * (d : ℝ)) * (Fintype.card V : ℝ) ^ (3 / 2 : ℝ) *
          Real.sqrt (Real.log (Fintype.card V : ℝ))) :=
  ⟨fun _ hh => learn_undirected_tree_short hT hdeg hh,
   fun hn => learn_undirected_tree_arbitrary hT hdeg hn⟩

end ArbitraryHeightAlg

end Papers.arxiv_2208_04216
