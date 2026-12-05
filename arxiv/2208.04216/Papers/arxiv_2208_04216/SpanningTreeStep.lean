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

public import Papers.arxiv_2208_04216.LearnSeparator
public import Papers.arxiv_2208_04216.RootAndParent
import CslibFrontier.Probability.Product
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algorithm 5 (`learn-spanning-tree`): Definitions, Step Mechanics, and Structural Invariants

This module defines the synchronized parallel-round divide-and-conquer spanning-tree learner
**Algorithm 5 (`alg:spanning-tree`, `main.tex:1022-1059`)** of Afshar and Goodrich
(`arXiv:2208.04216`) and proves its deterministic query bounds, parallel-round bounds, and
structural `ValidSpanState` invariant. Probabilistic convergence and **Theorem
`thm:DAG-complexity`** are proved in `SpanningTree.lean`.

## Main definitions

- `liftSubtype`: lifts `ParQueryAlg (U × U) α` on `U ⊆ V` to `ParQueryAlg (V × V) α`.
- `IsPathFaithful`: reachability in `inducedDigraph G U` agrees with reachability in `G`.
- `bruteForceArborescence`: 1-round `|U|²`-query base-case arborescence learner for `|U| ≤ g`.
- `SpanState`, `UnivSepTape`, `CompStepTape`, `SyncStepTape`, `SyncIterTape`: state and
  pre-sampled random tapes for synchronized parallel steps.
- `stepCompDet`, `stepAllDet`, `iterSyncDet`, `learnSpanningTreeDet`, `learnSpanningTreeWithN`,
  `learnSpanningTreeAlg`: **Algorithm 5 (`alg:spanning-tree`)**.
- `ValidSpanState`: structural invariant preserved across every synchronized step.

## Main results

- `split_component_props`: splitting a path-faithful rooted component at a non-root vertex yields
  two disjoint path-faithful rooted components preserving degree and path-count bounds.
- `eval_bruteForceArborescence_spec`: correctness of the quadratic base-case learner.
- `numQueries_stepAllDet_le`, `numRounds_stepAllDet_le`: deterministic per-step query (`O(|V|)`)
  and parallel-round (`≤ 18`) bounds.
- `validSpanState_init`, `validSpanState_stepAllDet`, `ValidSpanState.isArborescence_of_nil`:
  preservation of `ValidSpanState` and spanning-arborescence extraction upon termination.
-/

public section

namespace Papers.arxiv_2208_04216

open scoped ENNReal

/-! ## Subtype Lifting and Path-Faithful Induced Components -/

section SubtypeLift

variable {V : Type}

/-- Lift a parallel-round query algorithm operating on a subset `U : Finset V` to an algorithm on
`V` by mapping each pair `(u, v) : U × U` to `(u.1, v.1) : V × V`. -/
def liftSubtype {U : Finset V} {α : Type*} :
    ParQueryAlg (U × U) α → ParQueryAlg (V × V) α
  | .ret a => .ret a
  | .round batch cont =>
      .round (batch.map fun p => (p.1.1, p.2.1)) fun ans => liftSubtype (cont ans)

/-- A vertex subset `U ⊆ V` is path-faithful in `G` if reachability inside `inducedDigraph G U`
coincides with reachability in `G`. -/
@[expose] def IsPathFaithful (G : Digraph V) (U : Finset V) : Prop :=
  ∀ u v : U, pathQuery (inducedDigraph G U) u v = pathQuery G u.1 v.1

theorem eval_liftSubtype {G : Digraph V} {U : Finset V} (hpf : IsPathFaithful G U) {α : Type*}
    (p : ParQueryAlg (U × U) α) :
    ParQueryAlg.eval (pairPathOracle G) (liftSubtype p) =
      ParQueryAlg.eval (pairPathOracle (inducedDigraph G U)) p := by
  induction p with
  | ret a => simp [liftSubtype]
  | round batch cont ih =>
    simp only [liftSubtype, ParQueryAlg.eval_round, List.map_map]
    have hmap : batch.map ((pairPathOracle G) ∘ fun p : U × U => (p.1.1, p.2.1)) =
        batch.map (pairPathOracle (inducedDigraph G U)) := by
      refine List.map_congr_left fun e _ => ?_
      exact (hpf e.1 e.2).symm
    rw [hmap]
    exact ih (batch.map (pairPathOracle (inducedDigraph G U)))

theorem numQueries_liftSubtype {U : Finset V} {α : Type*} (oracle : V × V → Bool)
    (p : ParQueryAlg (U × U) α) :
    ParQueryAlg.numQueries oracle (liftSubtype p) =
      ParQueryAlg.numQueries (fun e : U × U => oracle (e.1.1, e.2.1)) p := by
  induction p with
  | ret a => simp [liftSubtype]
  | round batch cont ih =>
    simp only [liftSubtype, ParQueryAlg.numQueries_round, List.length_map, List.map_map]
    exact congrArg (batch.length + ·) (ih (batch.map fun e : U × U => oracle (e.1.1, e.2.1)))

theorem numRounds_liftSubtype {U : Finset V} {α : Type*} (oracle : V × V → Bool)
    (p : ParQueryAlg (U × U) α) :
    ParQueryAlg.numRounds oracle (liftSubtype p) =
      ParQueryAlg.numRounds (fun e : U × U => oracle (e.1.1, e.2.1)) p := by
  induction p with
  | ret a => simp [liftSubtype]
  | round batch cont ih =>
    simp only [liftSubtype, ParQueryAlg.numRounds_round, List.map_map]
    exact congrArg (1 + ·) (ih (batch.map fun e : U × U => oracle (e.1.1, e.2.1)))

/-- In a rooted DAG with unique root `r`, bounded paths from `r` implies bounded root paths to
every vertex. -/
theorem IsRootedDAG.hasBoundedRootPaths_of_fromRoot {W : Type*} {G : Digraph W} {r : W} {c : ℕ}
    (hG : IsRootedDAG G r) (hbd : HasBoundedPathsFromRoot G r c) (v : W) :
    HasBoundedRootPaths G v c := by
  obtain ⟨P, hPcard, hP⟩ := hbd v
  refine ⟨P, hPcard, fun r' hr' p hp => ?_⟩
  rw [(hG.root_unique r').mp hr'] at hp
  exact hP p hp

/-- The full vertex set `Finset.univ` is path-faithful in `G`. -/
theorem isPathFaithful_univ [Fintype V] (G : Digraph V) :
    IsPathFaithful G Finset.univ := by
  intro u v
  rw [pathQuery_eq_iff]
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ hbc ih => exact ih.tail hbc
  · intro h
    have haux : ∀ {a b : V}, Relation.ReflTransGen G.Adj a b →
        Relation.ReflTransGen (inducedDigraph G Finset.univ).Adj
          ⟨a, Finset.mem_univ a⟩ ⟨b, Finset.mem_univ b⟩ := by
      intro a b hab
      induction hab with
      | refl => exact .refl
      | tail _ hbc ih => exact ih.tail hbc
    exact haux h

private theorem isChain_map {α β : Type*} {R : α → α → Prop} {S : β → β → Prop}
    {f : α → β} (hf : ∀ a b, R a b → S (f a) (f b)) :
    ∀ {l : List α}, l.IsChain R → (l.map f).IsChain S
  | [], _ => .nil
  | [_], _ => .singleton _
  | a :: b :: t, h => by
    rw [List.isChain_cons_cons] at h
    exact List.isChain_cons_cons.mpr ⟨hf a b h.1, isChain_map hf h.2⟩

/-- Splitting a path-faithful rooted component `(U, rU)` at `w ∈ U` (`w ≠ rU`) yields two valid
path-faithful rooted components `(V₁, w)` and `(V₂, rU)`. -/
theorem split_component_props [Finite V] [DecidableEq V] {G : Digraph V} {U : Finset V} {rU w : V}
    {d c : ℕ} (hrU : rU ∈ U) (hwU : w ∈ U) (hwr : w ≠ rU)
    (hpf : IsPathFaithful G U)
    (hroot : IsRootedDAG (inducedDigraph G U) ⟨rU, hrU⟩)
    (hdeg : MaxDegreeLe (inducedDigraph G U) d)
    (hbd : HasBoundedPathsFromRoot (inducedDigraph G U) ⟨rU, hrU⟩ c) :
    let V₁ := U.filter fun z => pathQuery G w z = true
    let V₂ := U \ V₁
    have hw1 : w ∈ V₁ := Finset.mem_filter.mpr ⟨hwU, pathQuery_eq_true.mpr .refl⟩
    have hr2 : rU ∈ V₂ := by
      refine Finset.mem_sdiff.mpr ⟨hrU, fun h => ?_⟩
      have hreach_G : Relation.ReflTransGen G.Adj w rU :=
        pathQuery_eq_true.mp (Finset.mem_filter.mp h).2
      have hreach_U : Relation.ReflTransGen (inducedDigraph G U).Adj ⟨w, hwU⟩ ⟨rU, hrU⟩ :=
        pathQuery_eq_true.mp ((hpf ⟨w, hwU⟩ ⟨rU, hrU⟩).trans (pathQuery_eq_true.mpr hreach_G))
      have hEq := hroot.isDAG.antisymm_reflTransGen hreach_U (hroot.reachable_from_root ⟨w, hwU⟩)
      exact hwr (congrArg Subtype.val hEq)
    V₁ ⊆ U ∧ V₂ ⊆ U ∧ Disjoint V₁ V₂ ∧
    IsPathFaithful G V₁ ∧ IsRootedDAG (inducedDigraph G V₁) ⟨w, hw1⟩ ∧
    MaxDegreeLe (inducedDigraph G V₁) d ∧
    HasBoundedPathsFromRoot (inducedDigraph G V₁) ⟨w, hw1⟩ c ∧
    IsPathFaithful G V₂ ∧ IsRootedDAG (inducedDigraph G V₂) ⟨rU, hr2⟩ ∧
    MaxDegreeLe (inducedDigraph G V₂) d ∧
    HasBoundedPathsFromRoot (inducedDigraph G V₂) ⟨rU, hr2⟩ c := by
  intro V₁ V₂ hw1 hr2
  classical
  let _ : Fintype V := Fintype.ofFinite V
  set GU := inducedDigraph G U
  set w' : U := ⟨w, hwU⟩
  set r' : U := ⟨rU, hrU⟩
  have hmem_V₁ : ∀ x : U, x.1 ∈ V₁ ↔ x ∈ descendants GU w' := by
    intro x
    simp only [V₁, Finset.mem_filter, x.2, true_and, mem_descendants, ← pathQuery_eq_true, GU, w']
    rw [hpf w' x]
  have hmem_V₂ : ∀ x : U, x.1 ∈ V₂ ↔ x ∈ Finset.univ \ descendants GU w' := by
    intro x
    simp only [V₂, Finset.mem_sdiff, x.2, true_and, Finset.mem_univ, hmem_V₁ x]
  have hsub1 : V₁ ⊆ U := Finset.filter_subset _ U
  have hsub2 : V₂ ⊆ U := Finset.sdiff_subset
  let e₁ : V₁ ≃ descendants GU w' :=
    { toFun := fun x => ⟨⟨x.1, hsub1 x.2⟩, (hmem_V₁ ⟨x.1, hsub1 x.2⟩).mp x.2⟩
      invFun := fun y => ⟨y.1.1, (hmem_V₁ y.1).mpr y.2⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext (Subtype.ext rfl) }
  let e₂ : V₂ ≃ (Finset.univ \ descendants GU w' : Finset U) :=
    { toFun := fun x => ⟨⟨x.1, hsub2 x.2⟩, (hmem_V₂ ⟨x.1, hsub2 x.2⟩).mp x.2⟩
      invFun := fun y => ⟨y.1.1, (hmem_V₂ y.1).mpr y.2⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext (Subtype.ext rfl) }
  have hadj1 : ∀ a b : V₁,
      (inducedDigraph G V₁).Adj a b ↔
        (inducedDigraph GU (descendants GU w')).Adj (e₁ a) (e₁ b) :=
    fun _ _ => Iff.rfl
  have hadj2 : ∀ a b : V₂,
      (inducedDigraph G V₂).Adj a b ↔
        (inducedDigraph GU (Finset.univ \ descendants GU w')).Adj (e₂ a) (e₂ b) :=
    fun _ _ => Iff.rfl
  have hrtg1 : ∀ a b : V₁, Relation.ReflTransGen (inducedDigraph G V₁).Adj a b ↔
      Relation.ReflTransGen (inducedDigraph GU (descendants GU w')).Adj (e₁ a) (e₁ b) := by
    intro a b
    constructor
    · intro h
      induction h with
      | refl => exact .refl
      | tail _ hbc ih => exact ih.tail ((hadj1 _ _).mp hbc)
    · intro h
      have haux : ∀ {x y : descendants GU w'},
          Relation.ReflTransGen (inducedDigraph GU (descendants GU w')).Adj x y →
          Relation.ReflTransGen (inducedDigraph G V₁).Adj (e₁.symm x) (e₁.symm y) := by
        intro x y hxy
        induction hxy with
        | refl => exact .refl
        | tail _ hbc ih => exact ih.tail hbc
      have h' := haux h
      rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h'
  have hrtg2 : ∀ a b : V₂, Relation.ReflTransGen (inducedDigraph G V₂).Adj a b ↔
      Relation.ReflTransGen (inducedDigraph GU (Finset.univ \ descendants GU w')).Adj
        (e₂ a) (e₂ b) := by
    intro a b
    constructor
    · intro h
      induction h with
      | refl => exact .refl
      | tail _ hbc ih => exact ih.tail ((hadj2 _ _).mp hbc)
    · intro h
      have haux : ∀ {x y : (Finset.univ \ descendants GU w' : Finset U)},
          Relation.ReflTransGen (inducedDigraph GU (Finset.univ \ descendants GU w')).Adj x y →
          Relation.ReflTransGen (inducedDigraph G V₂).Adj (e₂.symm x) (e₂.symm y) := by
        intro x y hxy
        induction hxy with
        | refl => exact .refl
        | tail _ hbc ih => exact ih.tail hbc
      have h' := haux h
      rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h'
  have hpf1 : IsPathFaithful G V₁ := by
    intro a b
    rw [← hpf ⟨a.1, hsub1 a.2⟩ ⟨b.1, hsub1 b.2⟩, pathQuery_eq_iff, hrtg1 a b]
    exact induced_descendants_reflTransGen_iff (e₁ a) (e₁ b)
  have hpf2 : IsPathFaithful G V₂ := by
    intro a b
    rw [← hpf ⟨a.1, hsub2 a.2⟩ ⟨b.1, hsub2 b.2⟩, pathQuery_eq_iff, hrtg2 a b]
    exact induced_compl_descendants_reflTransGen_iff (e₂ a) (e₂ b)
  have hroot1_sub := split_descendants_isRootedDAG hroot.isDAG w'
  have hroot1 : IsRootedDAG (inducedDigraph G V₁) ⟨w, hw1⟩ := by
    refine ⟨⟨fun x hx => ?_⟩, fun x => ?_⟩
    · have hlift : ∀ {a b : V₁}, Relation.TransGen (inducedDigraph G V₁).Adj a b →
          Relation.TransGen GU.Adj ⟨a.1, hsub1 a.2⟩ ⟨b.1, hsub1 b.2⟩ := by
        intro a b hab
        induction hab with
        | single h => exact .single h
        | tail _ hbc ih => exact ih.tail hbc
      exact hroot.isDAG.irrefl ⟨x.1, hsub1 x.2⟩ (hlift hx)
    · constructor
      · intro hx
        have h' : IsRoot (inducedDigraph GU (descendants GU w')) (e₁ x) :=
          fun u hu => hx (e₁.symm u) hu
        have hEq := (hroot1_sub.root_unique (e₁ x)).mp h'
        exact Subtype.ext (congrArg (fun z : descendants GU w' => z.1.1) hEq)
      · intro hx u hu
        subst hx
        exact (hroot1_sub.root_unique (e₁ ⟨w, hw1⟩)).mpr (Subtype.ext rfl) (e₁ u) hu
  have hwr' : w' ≠ r' := fun h => hwr (congrArg Subtype.val h)
  have hroot2_sub := split_compl_isRootedDAG hroot hwr'
  have hroot2 : IsRootedDAG (inducedDigraph G V₂) ⟨rU, hr2⟩ := by
    refine ⟨⟨fun x hx => ?_⟩, fun x => ?_⟩
    · have hlift : ∀ {a b : V₂}, Relation.TransGen (inducedDigraph G V₂).Adj a b →
          Relation.TransGen GU.Adj ⟨a.1, hsub2 a.2⟩ ⟨b.1, hsub2 b.2⟩ := by
        intro a b hab
        induction hab with
        | single h => exact .single h
        | tail _ hbc ih => exact ih.tail hbc
      exact hroot.isDAG.irrefl ⟨x.1, hsub2 x.2⟩ (hlift hx)
    · constructor
      · intro hx
        have h' : IsRoot (inducedDigraph GU (Finset.univ \ descendants GU w')) (e₂ x) :=
          fun u hu => hx (e₂.symm u) hu
        have hEq := (hroot2_sub.root_unique (e₂ x)).mp h'
        exact Subtype.ext
          (congrArg (fun z : (Finset.univ \ descendants GU w' : Finset U) => z.1.1) hEq)
      · intro hx u hu
        subst hx
        exact (hroot2_sub.root_unique (e₂ ⟨rU, hr2⟩)).mpr (Subtype.ext rfl) (e₂ u) hu
  have hdeg1 : MaxDegreeLe (inducedDigraph G V₁) d := by
    have h := hdeg.induced (descendants GU w')
    intro v
    have hin : inDegree (inducedDigraph G V₁) v =
        inDegree (inducedDigraph GU (descendants GU w')) (e₁ v) := by
      rw [inDegree_eq_card_parents, inDegree_eq_card_parents]
      refine Finset.card_bij (fun u _ => e₁ u) (fun u hu => ?_)
        (fun _ _ _ _ hEq => e₁.injective hEq) (fun y hy => ?_)
      · exact mem_parents.mpr ((hadj1 u v).mp (mem_parents.mp hu))
      · have h' := mem_parents.mp hy
        exact ⟨e₁.symm y, mem_parents.mpr h', Equiv.apply_symm_apply e₁ y⟩
    have hout : outDegree (inducedDigraph G V₁) v =
        outDegree (inducedDigraph GU (descendants GU w')) (e₁ v) := by
      rw [outDegree_eq_card_children, outDegree_eq_card_children]
      refine Finset.card_bij (fun u _ => e₁ u) (fun u hu => ?_)
        (fun _ _ _ _ hEq => e₁.injective hEq) (fun y hy => ?_)
      · exact mem_children.mpr ((hadj1 v u).mp (mem_children.mp hu))
      · have h' := mem_children.mp hy
        exact ⟨e₁.symm y, mem_children.mpr h', Equiv.apply_symm_apply e₁ y⟩
    rw [hin, hout]
    exact h (e₁ v)
  have hdeg2 : MaxDegreeLe (inducedDigraph G V₂) d := by
    have h := hdeg.induced (Finset.univ \ descendants GU w')
    intro v
    have hin : inDegree (inducedDigraph G V₂) v =
        inDegree (inducedDigraph GU (Finset.univ \ descendants GU w')) (e₂ v) := by
      rw [inDegree_eq_card_parents, inDegree_eq_card_parents]
      refine Finset.card_bij (fun u _ => e₂ u) (fun u hu => ?_)
        (fun _ _ _ _ hEq => e₂.injective hEq) (fun y hy => ?_)
      · exact mem_parents.mpr ((hadj2 u v).mp (mem_parents.mp hu))
      · have h' := mem_parents.mp hy
        exact ⟨e₂.symm y, mem_parents.mpr h', Equiv.apply_symm_apply e₂ y⟩
    have hout : outDegree (inducedDigraph G V₂) v =
        outDegree (inducedDigraph GU (Finset.univ \ descendants GU w')) (e₂ v) := by
      rw [outDegree_eq_card_children, outDegree_eq_card_children]
      refine Finset.card_bij (fun u _ => e₂ u) (fun u hu => ?_)
        (fun _ _ _ _ hEq => e₂.injective hEq) (fun y hy => ?_)
      · exact mem_children.mpr ((hadj2 v u).mp (mem_children.mp hu))
      · have h' := mem_children.mp hy
        exact ⟨e₂.symm y, mem_children.mpr h', Equiv.apply_symm_apply e₂ y⟩
    rw [hin, hout]
    exact h (e₂ v)
  have hbd1 : HasBoundedPathsFromRoot (inducedDigraph G V₁) ⟨w, hw1⟩ c := by
    have hsub_bd := split_descendants_hasBoundedPaths (w := w') hroot hbd
    intro v
    obtain ⟨P, hPcard, hP⟩ := hsub_bd (e₁ v)
    refine ⟨P.image (List.map e₁.symm), Finset.card_image_le.trans hPcard, fun p hp => ?_⟩
    have hp' : (inducedDigraph GU (descendants GU w')).IsDipath
        (e₁ ⟨w, hw1⟩) (e₁ v) (p.map e₁) := by
      refine ⟨hp.1.map e₁.injective, ?_, ?_, ?_⟩
      · cases p with
        | nil => simp [Digraph.IsDipath] at hp
        | cons a as => simpa [Digraph.IsDipath] using congrArg (Option.map e₁) hp.2.1
      · rw [List.getLast?_map, hp.2.2.1]; rfl
      · exact isChain_map (fun a b hab => (hadj1 a b).mp hab) hp.2.2.2
    have hmem : p.map e₁ ∈ P := hP _ hp'
    refine Finset.mem_image.mpr ⟨p.map e₁, hmem, ?_⟩
    rw [List.map_map]
    exact List.map_id'' (fun x => Equiv.symm_apply_apply e₁ x) p
  have hbd2 : HasBoundedPathsFromRoot (inducedDigraph G V₂) ⟨rU, hr2⟩ c := by
    have hsub_bd := split_compl_hasBoundedPaths hroot hwr' hbd
    intro v
    obtain ⟨P, hPcard, hP⟩ := hsub_bd (e₂ v)
    refine ⟨P.image (List.map e₂.symm), Finset.card_image_le.trans hPcard, fun p hp => ?_⟩
    have hp' : (inducedDigraph GU (Finset.univ \ descendants GU w')).IsDipath
        (e₂ ⟨rU, hr2⟩) (e₂ v) (p.map e₂) := by
      refine ⟨hp.1.map e₂.injective, ?_, ?_, ?_⟩
      · cases p with
        | nil => simp [Digraph.IsDipath] at hp
        | cons a as => simpa [Digraph.IsDipath] using congrArg (Option.map e₂) hp.2.1
      · rw [List.getLast?_map, hp.2.2.1]; rfl
      · exact isChain_map (fun a b hab => (hadj2 a b).mp hab) hp.2.2.2
    have hmem : p.map e₂ ∈ P := hP _ hp'
    refine Finset.mem_image.mpr ⟨p.map e₂, hmem, ?_⟩
    rw [List.map_map]
    exact List.map_id'' (fun x => Equiv.symm_apply_apply e₂ x) p
  exact ⟨hsub1, hsub2, Finset.disjoint_sdiff, hpf1, hroot1, hdeg1, hbd1, hpf2, hroot2, hdeg2, hbd2⟩

end SubtypeLift

/-! ## Base-Case Brute-Force Arborescence Learner (`|U| ≤ g`) -/

section BruteForceArborescence

variable {V : Type}

/-- 1-round quadratic (`|U|²` queries) base-case arborescence learner for a rooted component
`(U, rU)`: queries all pairs in `U × U`, and for each `v ∈ U \ {rU}` picks the first maximal
strict ancestor `u ∈ U` of `v` as its parent, returning the edge list `{(u, v)}`. -/
noncomputable def bruteForceArborescence [DecidableEq V] (U : Finset V) (rU : V) :
    ParQueryAlg (V × V) (List (V × V)) :=
  let L := U.toList
  let pairs := L.flatMap fun a => L.map fun b => (a, b)
  (ParQueryAlg.queryBatch pairs).map fun ans =>
    let hits := (pairs.zip ans).filterMap fun p => if p.2 then some p.1 else none
    (U.erase rU).toList.filterMap fun v =>
      let strictAnc := L.filter fun a => decide (a ≠ v ∧ (a, v) ∈ hits)
      match strictAnc.find? fun u => strictAnc.all fun b => decide (b = u ∨ (u, b) ∉ hits) with
      | some u => some (u, v)
      | none => none

theorem numQueries_bruteForceArborescence [DecidableEq V] (oracle : V × V → Bool)
    (U : Finset V) (rU : V) :
    ParQueryAlg.numQueries oracle (bruteForceArborescence U rU) = U.card * U.card := by
  simp only [bruteForceArborescence, ParQueryAlg.numQueries_map, ParQueryAlg.numQueries_queryBatch,
    List.length_flatMap, List.length_map, List.map_const', List.sum_replicate, smul_eq_mul,
    Finset.length_toList]

theorem numRounds_bruteForceArborescence [DecidableEq V] (oracle : V × V → Bool)
    (U : Finset V) (rU : V) :
    ParQueryAlg.numRounds oracle (bruteForceArborescence U rU) = 1 := by
  simp [bruteForceArborescence]

/-- Correctness of `bruteForceArborescence`: every returned edge `(u, v)` is a genuine edge of
`G` with `u, v ∈ U`, `v ≠ rU`, and every `v ∈ U \ {rU}` receives a unique incoming edge. -/
theorem eval_bruteForceArborescence_spec [Finite V] [DecidableEq V] {G : Digraph V} {U : Finset V}
    {rU : V} (hrU : rU ∈ U) (hpf : IsPathFaithful G U)
    (hroot : IsRootedDAG (inducedDigraph G U) ⟨rU, hrU⟩) :
    let es := ParQueryAlg.eval (pairPathOracle G) (bruteForceArborescence U rU)
    (∀ e ∈ es, G.Adj e.1 e.2 ∧ e.2 ∈ U ∧ e.2 ≠ rU) ∧
    (∀ v ∈ U, v ≠ rU → ∃! u : V, (u, v) ∈ es) := by
  classical
  simp only [bruteForceArborescence, ParQueryAlg.eval_map, ParQueryAlg.eval_queryBatch]
  set L := U.toList
  set pairs := L.flatMap fun a => L.map fun b => (a, b)
  set hits := (pairs.zip (pairs.map (pairPathOracle G))).filterMap
    fun p => if p.2 then some p.1 else none
  have hhits : ∀ a b : V, (a, b) ∈ hits ↔ a ∈ U ∧ b ∈ U ∧ Relation.ReflTransGen G.Adj a b := by
    intro a b
    rw [mem_filterMap_zip_map_iff]
    simp only [pairs, List.mem_flatMap, List.mem_map, Prod.mk.injEq, L, Finset.mem_toList,
      pairPathOracle_eq_pathQuery, pathQuery_eq_true]
    constructor
    · rintro ⟨⟨a', ha', b', hb', rfl, rfl⟩, hab⟩; exact ⟨ha', hb', hab⟩
    · rintro ⟨ha, hb, hab⟩; exact ⟨⟨a, ha, b, hb, rfl, rfl⟩, hab⟩
  have hreach_U : ∀ a b : U, Relation.ReflTransGen (inducedDigraph G U).Adj a b ↔
      Relation.ReflTransGen G.Adj a.1 b.1 := fun a b =>
    pathQuery_eq_iff.mp (hpf a b)
  set pick : V → Option (V × V) := fun v =>
    let strictAnc := L.filter fun a => decide (a ≠ v ∧ (a, v) ∈ hits)
    match strictAnc.find? fun u => strictAnc.all fun b => decide (b = u ∨ (u, b) ∉ hits) with
    | some u => some (u, v)
    | none => none
  have hpick_spec : ∀ v ∈ U, v ≠ rU → ∃ u : V, pick v = some (u, v) ∧ G.Adj u v := by
    intro v hvU hvr
    set strictAnc := L.filter fun a => decide (a ≠ v ∧ (a, v) ∈ hits)
    have hmem_sa : ∀ a : V, a ∈ strictAnc ↔
        a ∈ U ∧ a ≠ v ∧ Relation.ReflTransGen G.Adj a v := by
      intro a
      simp only [strictAnc, List.mem_filter, L, Finset.mem_toList, decide_eq_true_eq, hhits]
      exact ⟨fun ⟨ha, hne, _, _, h⟩ => ⟨ha, hne, h⟩, fun ⟨ha, hne, h⟩ => ⟨ha, hne, ha, hvU, h⟩⟩
    set pred : V → Bool := fun u => strictAnc.all fun b => decide (b = u ∨ (u, b) ∉ hits)
    have hpred_iff : ∀ u ∈ strictAnc, pred u = true ↔
        ∀ b ∈ strictAnc, b ≠ u → ¬Relation.ReflTransGen G.Adj u b := by
      intro u hu
      have huU : u ∈ U := (hmem_sa u).mp hu |>.1
      simp only [pred, List.all_eq_true, decide_eq_true_eq, hhits]
      constructor
      · intro h b hb hne hub
        have hbU : b ∈ U := (hmem_sa b).mp hb |>.1
        exact ((h b hb).resolve_left hne) ⟨huU, hbU, hub⟩
      · intro h b hb
        by_cases hEq : b = u
        · exact Or.inl hEq
        · exact Or.inr fun hc => h b hb hEq hc.2.2
    cases hfind : strictAnc.find? pred with
    | some u =>
      have hu_sa : u ∈ strictAnc := List.mem_of_find?_eq_some hfind
      obtain ⟨huU, huv_ne, huv_reach⟩ := (hmem_sa u).mp hu_sa
      have hmax : ∀ b ∈ strictAnc, b ≠ u → ¬Relation.ReflTransGen G.Adj u b :=
        (hpred_iff u hu_sa).mp (List.find?_some hfind)
      have huv_tr : Relation.TransGen (inducedDigraph G U).Adj ⟨u, huU⟩ ⟨v, hvU⟩ :=
        (hroot.isDAG.transGen_iff_reflTransGen_ne).mpr
          ⟨(hreach_U ⟨u, huU⟩ ⟨v, hvU⟩).mpr huv_reach, fun h => huv_ne (congrArg Subtype.val h)⟩
      obtain ⟨w, huw, hwv⟩ := Relation.TransGen.head'_iff.mp huv_tr
      have hwv_eq : w = ⟨v, hvU⟩ := by
        by_contra hne
        have hw_sa : w.1 ∈ strictAnc := (hmem_sa w.1).mpr
          ⟨w.2, fun h => hne (Subtype.ext h), (hreach_U w ⟨v, hvU⟩).mp hwv⟩
        have hwu_ne : w.1 ≠ u := by
          intro h
          have hEq : w = ⟨u, huU⟩ := Subtype.ext h
          subst hEq
          exact hroot.isDAG.not_adj_self _ huw
        exact hmax w.1 hw_sa hwu_ne ((hreach_U ⟨u, huU⟩ w).mp (.single huw))
      have hadj : G.Adj u v := by simpa [hwv_eq] using huw
      refine ⟨u, ?_, hadj⟩
      simp only [pick, strictAnc, pred, hfind]
    | none =>
      exfalso
      have hne_fin : (Finset.univ.filter fun a : U => a.1 ∈ strictAnc).Nonempty := by
        have hrv : Relation.ReflTransGen G.Adj rU v :=
          (hreach_U ⟨rU, hrU⟩ ⟨v, hvU⟩).mp (hroot.reachable_from_root ⟨v, hvU⟩)
        exact ⟨⟨rU, hrU⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hmem_sa rU).mpr ⟨hrU, Ne.symm hvr, hrv⟩⟩⟩
      obtain ⟨u, hu_mem, hu_max⟩ := hroot.isDAG.exists_maximal_in_finset hne_fin
      have hu_sa : u.1 ∈ strictAnc := (Finset.mem_filter.mp hu_mem).2
      have hpu : pred u.1 = true := (hpred_iff u.1 hu_sa).mpr fun b hb hne hub => by
        have hbU : b ∈ U := (hmem_sa b).mp hb |>.1
        exact hu_max ⟨b, hbU⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
          (fun h => hne (congrArg Subtype.val h)) ((hreach_U u ⟨b, hbU⟩).mpr hub)
      exact List.find?_eq_none.mp hfind u.1 hu_sa hpu
  constructor
  · intro e he
    rw [List.mem_filterMap] at he
    obtain ⟨v, hv_mem, hpick⟩ := he
    have hv_er := Finset.mem_erase.mp (Finset.mem_toList.mp hv_mem)
    obtain ⟨u, hu_pick, hadj⟩ := hpick_spec v hv_er.2 hv_er.1
    rw [hu_pick] at hpick
    cases hpick
    exact ⟨hadj, hv_er.2, hv_er.1⟩
  · intro v hvU hvr
    obtain ⟨u, hu_pick, -⟩ := hpick_spec v hvU hvr
    refine ⟨u, ?_, ?_⟩
    · dsimp only
      rw [List.mem_filterMap]
      exact ⟨v, Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hvr, hvU⟩), hu_pick⟩
    · intro u' hu'
      rw [List.mem_filterMap] at hu'
      obtain ⟨v', hv'_mem, hpick'⟩ := hu'
      have hv'_er := Finset.mem_erase.mp (Finset.mem_toList.mp hv'_mem)
      obtain ⟨u₀, hu₀_pick, -⟩ := hpick_spec v' hv'_er.2 hv'_er.1
      rw [hu₀_pick] at hpick'
      have hEq : (u₀, v') = (u', v) := Option.some.inj hpick'
      rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      rw [hu_pick] at hu₀_pick
      exact (Prod.mk.inj (Option.some.inj hu₀_pick)).1.symm

end BruteForceArborescence

/-! ## Synchronized Parallel-Round Algorithm 5 (`alg:spanning-tree`) -/

section SpanningTreeAlg

variable {V : Type}

/-- State of synchronized parallel Algorithm 5: active disjoint rooted components `(U, rU)` and
accumulated spanning-tree edge list `edges`. -/
abbrev SpanState (V : Type) :=
  List (Finset V × V) × List (V × V)

/-- Base-case component threshold `g(c, d)` above which both `learnSeparator` and `learnParent`
meet their high-probability guarantees with failure probability at most `1 / 64`. -/
noncomputable def spanBaseThreshold (c d : ℕ) : ℕ :=
  max (sepThreshold c d) (max (rootEpsThreshold (max 1 (c : ℝ)) (1 / 4) + 1) (max (4 * d) 64))

theorem spanBaseThreshold_ge_sep (c d : ℕ) : sepThreshold c d ≤ spanBaseThreshold c d :=
  le_max_left _ _

theorem spanBaseThreshold_ge_rootEps (c d : ℕ) :
    rootEpsThreshold (max 1 (c : ℝ)) (1 / 4) + 1 ≤ spanBaseThreshold c d :=
  le_trans (le_max_left _ _) (le_max_right _ _)

theorem spanBaseThreshold_ge_64 (c d : ℕ) : 64 ≤ spanBaseThreshold c d :=
  le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)

/-- Sample size `m(|U|) = ⌈4 √|U|⌉₊` for a component of size `k`. -/
noncomputable def spanM (k : ℕ) : ℕ :=
  ⌈4 * Real.sqrt (k : ℝ)⌉₊

theorem spanM_eq (k : ℕ) : spanM k = ⌈4 * Real.sqrt (k : ℝ)⌉₊ := by rfl

/-- Degree-estimation sample size `K(d, |U|) = ⌈24 (d + 2)^4 log |U|⌉₊`. -/
noncomputable def spanK (d k : ℕ) : ℕ :=
  ⌈24 * ((d : ℝ) + 2) ^ 4 * Real.log (k : ℝ)⌉₊

theorem spanK_eq (d k : ℕ) : spanK d k = ⌈24 * ((d : ℝ) + 2) ^ 4 * Real.log (k : ℝ)⌉₊ := by rfl

/-- Universal separator random tape on a finite vertex type `U`. -/
abbrev UnivSepTape (U : Type) (m K : ℕ) :=
  StepTape U m × (U → Fin K → U) × (U → Fin K → U)

/-- Pre-sampled random tape for one component `U`: random vertex `v : U`, universal separator tape,
and `5`-iteration `learn-parent` tape. -/
abbrev CompStepTape (V : Type) (d : ℕ) (U : {U : Finset V // U.Nonempty}) :=
  U.1 × UnivSepTape U.1 (spanM U.1.card) (spanK d U.1.card) × ShrinkTape U.1 (spanM U.1.card) 5

/-- Pre-sampled random tape for one synchronized step across all nonempty subsets `U ⊆ V`. -/
abbrev SyncStepTape (V : Type) (d : ℕ) :=
  ∀ U : {U : Finset V // U.Nonempty}, CompStepTape V d U

/-- Pre-sampled random tape for `T` independent synchronized steps. -/
@[expose] def SyncIterTape (V : Type) (d : ℕ) : ℕ → Type
  | 0 => PUnit
  | T + 1 => SyncStepTape V d × SyncIterTape V d T

private theorem finite_shrinkTape {W : Type} [Finite W] {m : ℕ} :
    ∀ T : ℕ, Finite (ShrinkTape W m T)
  | 0 => inferInstanceAs (Finite PUnit)
  | T + 1 =>
      let _ := finite_shrinkTape (W := W) (m := m) T
      inferInstanceAs (Finite (StepTape W m × ShrinkTape W m T))

local instance instFiniteShrinkTape {W : Type} [Finite W] {m T : ℕ} :
    Finite (ShrinkTape W m T) :=
  finite_shrinkTape T

/-- Product distribution on `UnivSepTape U m K`. -/
noncomputable def univSepTapePMF (U : Type) [Fintype U] [Nonempty U] (m K : ℕ) :
    PMF (UnivSepTape U m K) :=
  let μX : PMF (U → Fin K → U) :=
    Cslib.Probability.PMF.pi fun _ : U =>
      sampleFinset (Finset.univ : Finset U) Finset.univ_nonempty K
  (stepTapePMF U m).bind fun S_all => μX.bind fun X₁ => μX.map fun X₂ => (S_all, X₁, X₂)

theorem univSepTapePMF_eq (U : Type) [Fintype U] [Nonempty U] (m K : ℕ) :
    univSepTapePMF U m K =
      let μX : PMF (U → Fin K → U) :=
        Cslib.Probability.PMF.pi fun _ : U =>
          sampleFinset (Finset.univ : Finset U) Finset.univ_nonempty K
      (stepTapePMF U m).bind fun S_all => μX.bind fun X₁ => μX.map fun X₂ => (S_all, X₁, X₂) := by
  rfl

/-- Product distribution on `CompStepTape V d U`. -/
noncomputable def compStepTapePMF (V : Type) (d : ℕ) (U : {U : Finset V // U.Nonempty}) :
    PMF (CompStepTape V d U) :=
  have : Nonempty U.1 := ⟨⟨U.2.choose, U.2.choose_spec⟩⟩
  (Cslib.Probability.PMF.uniformOfFintype U.1).bind fun v =>
    (univSepTapePMF U.1 (spanM U.1.card) (spanK d U.1.card)).bind fun st =>
      (shrinkTapePMF U.1 (spanM U.1.card) 5).map fun pt => (v, st, pt)

theorem compStepTapePMF_eq (V : Type) (d : ℕ) (U : {U : Finset V // U.Nonempty})
    [Nonempty U.1] :
    compStepTapePMF V d U =
      (Cslib.Probability.PMF.uniformOfFintype U.1).bind fun v =>
        (univSepTapePMF U.1 (spanM U.1.card) (spanK d U.1.card)).bind fun st =>
          (shrinkTapePMF U.1 (spanM U.1.card) 5).map fun pt => (v, st, pt) := by
  rfl

/-- Product distribution on `SyncStepTape V d`. -/
noncomputable def syncStepTapePMF (V : Type) [Fintype V] (d : ℕ) : PMF (SyncStepTape V d) :=
  let _ : ∀ U : {U : Finset V // U.Nonempty}, Finite (CompStepTape V d U) := fun U =>
    let _ := finite_shrinkTape (W := U.1) (m := spanM U.1.card) 5
    inferInstance
  Cslib.Probability.PMF.pi fun U : {U : Finset V // U.Nonempty} => compStepTapePMF V d U

/-- Product distribution on `SyncIterTape V d T`. -/
noncomputable def syncIterTapePMF (V : Type) [Fintype V] (d : ℕ) :
    (T : ℕ) → PMF (SyncIterTape V d T)
  | 0 => PMF.pure PUnit.unit
  | T + 1 =>
      (syncStepTapePMF V d).bind fun ω₀ =>
        (syncIterTapePMF V d T).map fun ωs => (ω₀, ωs)

theorem syncIterTapePMF_zero (V : Type) [Fintype V] (d : ℕ) :
    syncIterTapePMF V d 0 = PMF.pure PUnit.unit := by rfl

theorem syncIterTapePMF_succ (V : Type) [Fintype V] (d : ℕ) (T : ℕ) :
    syncIterTapePMF V d (T + 1) =
      (syncStepTapePMF V d).bind fun ω₀ =>
        (syncIterTapePMF V d T).map fun ωs => (ω₀, ωs) := by rfl

theorem mem_support_syncIterTapePMF_succ {V : Type} [Fintype V] {d T : ℕ}
    {ω₀ : SyncStepTape V d} {ωs : SyncIterTape V d T}
    (hω : (ω₀, ωs) ∈ (syncIterTapePMF V d (T + 1)).support) :
    ω₀ ∈ (syncStepTapePMF V d).support ∧ ωs ∈ (syncIterTapePMF V d T).support := by
  change (ω₀, ωs) ∈ ((syncStepTapePMF V d).bind fun ω₀ =>
    (syncIterTapePMF V d T).map fun ωs => (ω₀, ωs)).support at hω
  rw [PMF.mem_support_bind_iff] at hω
  obtain ⟨a, ha, hm⟩ := hω
  rw [PMF.mem_support_map_iff] at hm
  obtain ⟨b, hb, hEq⟩ := hm
  cases hEq
  exact ⟨ha, hb⟩

theorem syncStepTapePMF_map_eval (V : Type) [Fintype V] (d : ℕ)
    (U : {U : Finset V // U.Nonempty}) :
    (syncStepTapePMF V d).map (fun ω => ω U) = compStepTapePMF V d U := by
  exact Cslib.Probability.PMF.pi_map_eval _ U

theorem mem_support_syncStepTapePMF_iff {V : Type} [Fintype V] {d : ℕ}
    (ω : SyncStepTape V d) :
    ω ∈ (syncStepTapePMF V d).support ↔
      ∀ U : {U : Finset V // U.Nonempty}, ω U ∈ (compStepTapePMF V d U).support := by
  simp only [syncStepTapePMF, Cslib.Probability.PMF.mem_support_pi_iff]

theorem mem_support_compStepTapePMF_snd_snd {V : Type} {d : ℕ}
    {U : {U : Finset V // U.Nonempty}} {ω : CompStepTape V d U}
    (hω : ω ∈ (compStepTapePMF V d U).support) :
    ω.2.2 ∈ (shrinkTapePMF U.1 (spanM U.1.card) 5).support := by
  unfold compStepTapePMF at hω
  rw [PMF.mem_support_bind_iff] at hω
  obtain ⟨v, -, h1⟩ := hω
  rw [PMF.mem_support_bind_iff] at h1
  obtain ⟨st, -, h2⟩ := h1
  rw [PMF.mem_support_map_iff] at h2
  obtain ⟨pt, hpt, hEq⟩ := h2
  cases hEq
  exact hpt

/-- One parallel step on a single component `(U, rU)`:
- If `|U| ≤ g`, run `bruteForceArborescence U rU` (resolving the component completely).
- If `|U| > g` and `rU ∈ U`, pick `v` from the tape, find `Y = A_U(v)`, run `learnSeparatorDet`,
  check if the returned `w` is a near-separator via `V₁ = D_U(w)`, and if so run `learnParentDet`
  to find a certified parent `u ≠ w`, splitting `(U, rU)` into `(V₁, w)` and `(V₂, rU)` with edge
  `(u, w)`. -/
noncomputable def stepCompDet [DecidableEq V] (d c g : ℕ) (ω : SyncStepTape V d)
    (comp : Finset V × V) : ParQueryAlg (V × V) (SpanState V) :=
  let U := comp.1
  let rU := comp.2
  if U.card ≤ g then
    (bruteForceArborescence U rU).map fun es => ([], es)
  else if hrU : rU ∈ U then
    let hUne : U.Nonempty := ⟨rU, hrU⟩
    let cTape := ω ⟨U, hUne⟩
    let v : U := cTape.1
    let m := spanM U.card
    let K := spanK d U.card
    (liftSubtype (U := U) (queryAncestorsIn Finset.univ v)).bind fun Y =>
      if hYne : Y.Nonempty then
        let sepTape : SepTape U m K := (cTape.2.1.1 ⟨Y, hYne⟩, cTape.2.1.2.1, cTape.2.1.2.2)
        (liftSubtype (U := U) (learnSeparatorDet d c m K ⟨rU, hrU⟩ v Y sepTape)).bind fun ow =>
          match ow with
          | none => .ret ([(U, rU)], [])
          | some w =>
              (queryDescendantsIn U w.1).bind fun V₁ =>
                if U.card ≤ V₁.card * (d + 2) ∧ V₁.card * (d + 2) ≤ U.card * (d + 1) then
                  (liftSubtype (U := U) (learnParentDet w m 5 cTape.2.2)).map fun u =>
                    if u ≠ w then
                      ([(V₁, w.1), (U \ V₁, rU)], [(u.1, w.1)])
                    else
                      ([(U, rU)], [])
                else
                  .ret ([(U, rU)], [])
      else
        .ret ([(U, rU)], [])
  else
    .ret ([(U, rU)], [])

theorem eval_stepCompDet_of_le [DecidableEq V] (G : Digraph V) {d c g : ℕ}
    (ω : SyncStepTape V d) (comp : Finset V × V) (hsmall : comp.1.card ≤ g) :
    ParQueryAlg.eval (pairPathOracle G) (stepCompDet d c g ω comp) =
      ([], ParQueryAlg.eval (pairPathOracle G) (bruteForceArborescence comp.1 comp.2)) := by
  dsimp only [stepCompDet]
  rw [ite_eq_left hsmall, ParQueryAlg.eval_map]

theorem eval_stepCompDet_split [DecidableEq V] {G : Digraph V} {d c g : ℕ}
    {ω : SyncStepTape V d} {comp : Finset V × V}
    (hnot_small : ¬comp.1.card ≤ g) (hrU : comp.2 ∈ comp.1) (hpf : IsPathFaithful G comp.1)
    (hYne : (ancestors (inducedDigraph G comp.1) (ω ⟨comp.1, ⟨comp.2, hrU⟩⟩).1).Nonempty)
    {w : comp.1}
    (hsep : ParQueryAlg.eval (pairPathOracle (inducedDigraph G comp.1))
      (learnSeparatorDet d c (spanM comp.1.card) (spanK d comp.1.card) ⟨comp.2, hrU⟩
        (ω ⟨comp.1, ⟨comp.2, hrU⟩⟩).1
        (ancestors (inducedDigraph G comp.1) (ω ⟨comp.1, ⟨comp.2, hrU⟩⟩).1)
        ((ω ⟨comp.1, ⟨comp.2, hrU⟩⟩).2.1.1 ⟨_, hYne⟩,
          (ω ⟨comp.1, ⟨comp.2, hrU⟩⟩).2.1.2.1,
          (ω ⟨comp.1, ⟨comp.2, hrU⟩⟩).2.1.2.2)) = some w)
    (hnear : let V₁ := comp.1.filter fun z => pathQuery G w.1 z = true
      comp.1.card ≤ V₁.card * (d + 2) ∧ V₁.card * (d + 2) ≤ comp.1.card * (d + 1))
    (hne : ParQueryAlg.eval (pairPathOracle (inducedDigraph G comp.1))
      (learnParentDet w (spanM comp.1.card) 5 (ω ⟨comp.1, ⟨comp.2, hrU⟩⟩).2.2) ≠ w) :
    let V₁ := comp.1.filter fun z => pathQuery G w.1 z = true
    (ParQueryAlg.eval (pairPathOracle G) (stepCompDet d c g ω comp)).1 =
      [(V₁, w.1), (comp.1 \ V₁, comp.2)] := by
  classical
  dsimp only [stepCompDet]
  rw [ite_eq_right hnot_small, dite_eq_left hrU]
  simp only [ParQueryAlg.eval_bind, eval_liftSubtype hpf]
  have hY_eq : ParQueryAlg.eval (pairPathOracle (inducedDigraph G comp.1))
      (queryAncestorsIn Finset.univ (ω ⟨comp.1, ⟨comp.2, hrU⟩⟩).1) =
      ancestors (inducedDigraph G comp.1) (ω ⟨comp.1, ⟨comp.2, hrU⟩⟩).1 := by
    rw [eval_queryAncestorsIn]
    ext x; simp
  simp only [hY_eq, dite_eq_left hYne, ParQueryAlg.eval_bind, eval_liftSubtype hpf]
  rw [hsep]
  simp only [ParQueryAlg.eval_bind, eval_queryDescendantsIn, ite_eq_left hnear,
    ParQueryAlg.eval_map, eval_liftSubtype hpf, ite_eq_left hne]

/-- One synchronized parallel step on all active components via `ParQueryAlg.parList`. -/
noncomputable def stepAllDet [DecidableEq V] (d c g : ℕ) (ω : SyncStepTape V d)
    (st : SpanState V) : ParQueryAlg (V × V) (SpanState V) :=
  (ParQueryAlg.parList (st.1.map (stepCompDet d c g ω))).map fun res =>
    (res.flatMap Prod.fst, st.2 ++ res.flatMap Prod.snd)

theorem eval_stepAllDet [DecidableEq V] (G : Digraph V) (d c g : ℕ) (ω : SyncStepTape V d)
    (st : SpanState V) :
    ParQueryAlg.eval (pairPathOracle G) (stepAllDet d c g ω st) =
      let res := st.1.map fun comp => ParQueryAlg.eval (pairPathOracle G) (stepCompDet d c g ω comp)
      (res.flatMap Prod.fst, st.2 ++ res.flatMap Prod.snd) := by
  simp only [stepAllDet, ParQueryAlg.eval_map, ParQueryAlg.eval_parList, List.map_map,
    Function.comp_def]

/-- `T` synchronized parallel steps starting from state `st`. -/
noncomputable def iterSyncDet [DecidableEq V] (d c g : ℕ) :
    (T : ℕ) → SyncIterTape V d T → SpanState V → ParQueryAlg (V × V) (SpanState V)
  | 0, _, st => .ret st
  | T + 1, (ω₀, ωs), st =>
      (stepAllDet d c g ω₀ st).bind fun st' => iterSyncDet d c g T ωs st'

theorem eval_iterSyncDet_zero [DecidableEq V] (G : Digraph V) (d c g : ℕ)
    (ω : SyncIterTape V d 0) (st : SpanState V) :
    ParQueryAlg.eval (pairPathOracle G) (iterSyncDet d c g 0 ω st) = st := by
  simp [iterSyncDet]

theorem eval_iterSyncDet_succ [DecidableEq V] (G : Digraph V) (d c g T : ℕ)
    (ω₀ : SyncStepTape V d) (ωs : SyncIterTape V d T) (st : SpanState V) :
    ParQueryAlg.eval (pairPathOracle G) (iterSyncDet d c g (T + 1) (ω₀, ωs) st) =
      ParQueryAlg.eval (pairPathOracle G)
        (iterSyncDet d c g T ωs
          (ParQueryAlg.eval (pairPathOracle G) (stepAllDet d c g ω₀ st))) := by
  simp [iterSyncDet]

theorem numQueries_iterSyncDet_zero [DecidableEq V] (oracle : V × V → Bool) (d c g : ℕ)
    (ω : SyncIterTape V d 0) (st : SpanState V) :
    ParQueryAlg.numQueries oracle (iterSyncDet d c g 0 ω st) = 0 := by
  simp [iterSyncDet]

theorem numQueries_iterSyncDet_succ [DecidableEq V] (oracle : V × V → Bool) (d c g T : ℕ)
    (ω₀ : SyncStepTape V d) (ωs : SyncIterTape V d T) (st : SpanState V) :
    ParQueryAlg.numQueries oracle (iterSyncDet d c g (T + 1) (ω₀, ωs) st) =
      ParQueryAlg.numQueries oracle (stepAllDet d c g ω₀ st) +
        ParQueryAlg.numQueries oracle
          (iterSyncDet d c g T ωs (ParQueryAlg.eval oracle (stepAllDet d c g ω₀ st))) := by
  simp [iterSyncDet]

theorem numRounds_iterSyncDet_zero [DecidableEq V] (oracle : V × V → Bool) (d c g : ℕ)
    (ω : SyncIterTape V d 0) (st : SpanState V) :
    ParQueryAlg.numRounds oracle (iterSyncDet d c g 0 ω st) = 0 := by
  simp [iterSyncDet]

theorem numRounds_iterSyncDet_succ [DecidableEq V] (oracle : V × V → Bool) (d c g T : ℕ)
    (ω₀ : SyncStepTape V d) (ωs : SyncIterTape V d T) (st : SpanState V) :
    ParQueryAlg.numRounds oracle (iterSyncDet d c g (T + 1) (ω₀, ωs) st) =
      ParQueryAlg.numRounds oracle (stepAllDet d c g ω₀ st) +
        ParQueryAlg.numRounds oracle
          (iterSyncDet d c g T ωs (ParQueryAlg.eval oracle (stepAllDet d c g ω₀ st))) := by
  simp [iterSyncDet]

/-- Edge list viewed as a `Digraph V`. -/
@[expose] def edgeListDigraph (edges : List (V × V)) : Digraph V where
  Adj u v := (u, v) ∈ edges

@[simp] theorem edgeListDigraph_adj (edges : List (V × V)) (u v : V) :
    (edgeListDigraph edges).Adj u v ↔ (u, v) ∈ edges := Iff.rfl

/-- Full deterministic body of **Algorithm 5 (`alg:spanning-tree`, `main.tex:1022-1059`)**
for `T` synchronized rounds from root `r` on a pre-sampled tape `ω`. -/
noncomputable def learnSpanningTreeDet [Fintype V] [DecidableEq V] (d c g T : ℕ) (r : V)
    (ω : SyncIterTape V d T) : ParQueryAlg (V × V) (Digraph V) :=
  (iterSyncDet d c g T ω ([(Finset.univ, r)], [])).map fun st => edgeListDigraph st.2

theorem eval_learnSpanningTreeDet [Fintype V] [DecidableEq V] (G : Digraph V) (d c g T : ℕ)
    (r : V) (ω : SyncIterTape V d T) :
    ParQueryAlg.eval (pairPathOracle G) (learnSpanningTreeDet d c g T r ω) =
      edgeListDigraph (ParQueryAlg.eval (pairPathOracle G)
        (iterSyncDet d c g T ω ([(Finset.univ, r)], []))).2 := by
  simp [learnSpanningTreeDet]

theorem numQueries_learnSpanningTreeDet [Fintype V] [DecidableEq V] (oracle : V × V → Bool)
    (d c g T : ℕ) (r : V) (ω : SyncIterTape V d T) :
    ParQueryAlg.numQueries oracle (learnSpanningTreeDet d c g T r ω) =
      ParQueryAlg.numQueries oracle (iterSyncDet d c g T ω ([(Finset.univ, r)], [])) := by
  simp [learnSpanningTreeDet]

theorem numRounds_learnSpanningTreeDet [Fintype V] [DecidableEq V] (oracle : V × V → Bool)
    (d c g T : ℕ) (r : V) (ω : SyncIterTape V d T) :
    ParQueryAlg.numRounds oracle (learnSpanningTreeDet d c g T r ω) =
      ParQueryAlg.numRounds oracle (iterSyncDet d c g T ω ([(Finset.univ, r)], [])) := by
  simp [learnSpanningTreeDet]

/-- Number of synchronized steps `T(d, α, N)` for Algorithm 5 (`O(log N)` for constant `d, α`). -/
noncomputable def spanNumSteps (d α N : ℕ) : ℕ :=
  max 1 ⌈8 * (d : ℝ) * (((d : ℝ) + 2) + (α : ℝ) + 3) * Real.log (N : ℝ)⌉₊

theorem spanNumSteps_eq (d α N : ℕ) :
    spanNumSteps d α N =
      max 1 ⌈8 * (d : ℝ) * (((d : ℝ) + 2) + (α : ℝ) + 3) * Real.log (N : ℝ)⌉₊ := by rfl

/-- Randomized parallel **Algorithm 5 (`alg:spanning-tree`, `main.tex:1022-1059`)** parameterized
by target failure exponent `α ≥ 1` and ambient vertex-count scale `N ≥ |V|` (so failure
probability is at most `1 / N^α` even when invoked on induced subgraphs of size `|V| ≤ N`). -/
noncomputable def learnSpanningTreeWithN [Fintype V] [DecidableEq V] (d c α N : ℕ) (r : V) :
    RandParAlg (V × V) (Digraph V) :=
  let g := spanBaseThreshold c d
  let T := spanNumSteps d α N
  (syncIterTapePMF V d T).map (learnSpanningTreeDet d c g T r)

theorem learnSpanningTreeWithN_eq [Fintype V] [DecidableEq V] (d c α N : ℕ) (r : V) :
    learnSpanningTreeWithN d c α N r =
      (syncIterTapePMF V d (spanNumSteps d α N)).map
        (learnSpanningTreeDet d c (spanBaseThreshold c d) (spanNumSteps d α N) r) := by rfl

/-- Randomized parallel **Algorithm 5 (`alg:spanning-tree`, `main.tex:1022-1059`)** parameterized
by target failure exponent `α ≥ 1` at native scale `N = |V|`. -/
noncomputable def learnSpanningTreeAlg [Fintype V] [DecidableEq V] (d c α : ℕ) (r : V) :
    RandParAlg (V × V) (Digraph V) :=
  learnSpanningTreeWithN d c α (Fintype.card V) r

theorem learnSpanningTreeAlg_eq [Fintype V] [DecidableEq V] (d c α : ℕ) (r : V) :
    learnSpanningTreeAlg d c α r = learnSpanningTreeWithN d c α (Fintype.card V) r := by rfl

end SpanningTreeAlg

/-! ## Deterministic Query, Round, and Structural Invariant Proofs -/

section DeterministicInvariants

variable {V : Type}

/-- Query bound on a single component step: at most `max g (2 c + 196) * |U|` queries
deterministically (whenever `g ≥ spanBaseThreshold c d`). -/
theorem numQueries_stepCompDet_le [DecidableEq V] (oracle : V × V → Bool) {d c g : ℕ}
    (hg : spanBaseThreshold c d ≤ g) (ω : SyncStepTape V d) (comp : Finset V × V) :
    ParQueryAlg.numQueries oracle (stepCompDet d c g ω comp) ≤
      max g (2 * c + 196) * comp.1.card := by
  dsimp only [stepCompDet]
  split_ifs with hsmall hrU
  · simp only [ParQueryAlg.numQueries_map, numQueries_bruteForceArborescence]
    calc comp.1.card * comp.1.card ≤ g * comp.1.card := Nat.mul_le_mul_right _ hsmall
      _ ≤ max g (2 * c + 196) * comp.1.card := Nat.mul_le_mul_right _ (le_max_left _ _)
  · have hsep : sepThreshold c d ≤ comp.1.card := by
      have : sepThreshold c d ≤ spanBaseThreshold c d := le_max_left _ _
      omega
    obtain ⟨h64, -, -, -, hm2K, hm2sq, -⟩ := sepThreshold_spec hsep
    have hm_sq : spanM comp.1.card * spanM comp.1.card ≤ 25 * comp.1.card :=
      ceil_four_sqrt_sq_le (by omega)
    simp only [ParQueryAlg.numQueries_bind, numQueries_liftSubtype, numQueries_queryAncestorsIn,
      Finset.card_univ, Fintype.card_coe]
    split_ifs with hYne
    · simp only [ParQueryAlg.numQueries_bind, numQueries_liftSubtype]
      have htot : comp.1.card + ((2 * c + 38) * comp.1.card + 157 * comp.1.card) ≤
          max g (2 * c + 196) * comp.1.card := by
        have h1 : comp.1.card + ((2 * c + 38) * comp.1.card + 157 * comp.1.card) =
            (2 * c + 196) * comp.1.card := by ring
        rw [h1]
        exact Nat.mul_le_mul_right _ (le_max_right _ _)
      refine le_trans ?_ htot
      refine Nat.add_le_add_left (Nat.add_le_add ?_ ?_) comp.1.card
      · have hsep_q := numQueries_learnSeparatorDet_le
          (fun e : comp.1 × comp.1 => oracle (e.1.1, e.2.1)) d c (spanM comp.1.card)
          (spanK d comp.1.card) ⟨comp.2, hrU⟩ (ω ⟨comp.1, ⟨comp.2, hrU⟩⟩).1
          (ParQueryAlg.eval oracle
            (liftSubtype (U := comp.1) (queryAncestorsIn Finset.univ
              (ω ⟨comp.1, ⟨comp.2, hrU⟩⟩).1)))
          ((ω ⟨comp.1, ⟨comp.2, hrU⟩⟩).2.1.1 ⟨_, hYne⟩,
            (ω ⟨comp.1, ⟨comp.2, hrU⟩⟩).2.1.2.1, (ω ⟨comp.1, ⟨comp.2, hrU⟩⟩).2.1.2.2)
        simp only [Fintype.card_coe] at hsep_q
        have h1 : (spanM comp.1.card + 2) * spanK d comp.1.card ≤ comp.1.card := hm2K
        have h2 : (spanM comp.1.card + 2) * (spanM comp.1.card + 2) ≤ 36 * comp.1.card := hm2sq
        calc _ ≤ (spanM comp.1.card + 2) * spanK d comp.1.card +
              (spanM comp.1.card + 2) * (spanM comp.1.card + 2) +
              2 * c * comp.1.card + comp.1.card := hsep_q
          _ ≤ comp.1.card + 36 * comp.1.card + 2 * c * comp.1.card + comp.1.card := by omega
          _ = (2 * c + 38) * comp.1.card := by ring
      · cases ParQueryAlg.eval oracle
            (liftSubtype (U := comp.1) (learnSeparatorDet d c (spanM comp.1.card)
              (spanK d comp.1.card) ⟨comp.2, hrU⟩ (ω ⟨comp.1, ⟨comp.2, hrU⟩⟩).1
              (ParQueryAlg.eval oracle
                (liftSubtype (U := comp.1) (queryAncestorsIn Finset.univ
                  (ω ⟨comp.1, ⟨comp.2, hrU⟩⟩).1)))
              ((ω ⟨comp.1, ⟨comp.2, hrU⟩⟩).2.1.1 ⟨_, hYne⟩,
                (ω ⟨comp.1, ⟨comp.2, hrU⟩⟩).2.1.2.1, (ω ⟨comp.1, ⟨comp.2, hrU⟩⟩).2.1.2.2))) with
        | none => simp
        | some w =>
          simp only [ParQueryAlg.numQueries_bind, numQueries_queryDescendantsIn]
          split_ifs
          · simp only [ParQueryAlg.numQueries_map, numQueries_liftSubtype]
            have hpq := numQueries_learnParentDet_le
              (fun e : comp.1 × comp.1 => oracle (e.1.1, e.2.1)) w (spanM comp.1.card) 5
              (ω ⟨comp.1, ⟨comp.2, hrU⟩⟩).2.2
            simp only [Fintype.card_coe] at hpq
            omega
          · simp; omega
    · simp only [ParQueryAlg.numQueries_ret, add_zero]
      have hle_max : 1 * comp.1.card ≤ max g (2 * c + 196) * comp.1.card :=
        Nat.mul_le_mul_right _ (le_trans (by omega) (le_max_right _ _))
      omega
  · simp

/-- Round bound on a single component step: at most `18` parallel rounds deterministically. -/
theorem numRounds_stepCompDet_le [DecidableEq V] (oracle : V × V → Bool) (d c g : ℕ)
    (ω : SyncStepTape V d) (comp : Finset V × V) :
    ParQueryAlg.numRounds oracle (stepCompDet d c g ω comp) ≤ 18 := by
  dsimp only [stepCompDet]
  split_ifs with hsmall hrU
  · simp [numRounds_bruteForceArborescence]
  · simp only [ParQueryAlg.numRounds_bind, numRounds_liftSubtype, numRounds_queryAncestorsIn]
    split_ifs with hYne
    · simp only [ParQueryAlg.numRounds_bind, numRounds_liftSubtype]
      refine le_trans (Nat.add_le_add_left (Nat.add_le_add ?_ ?_) 1) (by omega : 1 + (4 + 13) ≤ 18)
      · exact numRounds_learnSeparatorDet_le
          (fun e : comp.1 × comp.1 => oracle (e.1.1, e.2.1)) d c (spanM comp.1.card)
          (spanK d comp.1.card) ⟨comp.2, hrU⟩ (ω ⟨comp.1, ⟨comp.2, hrU⟩⟩).1
          (ParQueryAlg.eval oracle
            (liftSubtype (U := comp.1) (queryAncestorsIn Finset.univ
              (ω ⟨comp.1, ⟨comp.2, hrU⟩⟩).1)))
          ((ω ⟨comp.1, ⟨comp.2, hrU⟩⟩).2.1.1 ⟨_, hYne⟩,
            (ω ⟨comp.1, ⟨comp.2, hrU⟩⟩).2.1.2.1, (ω ⟨comp.1, ⟨comp.2, hrU⟩⟩).2.1.2.2)
      · cases ParQueryAlg.eval oracle
            (liftSubtype (U := comp.1) (learnSeparatorDet d c (spanM comp.1.card)
              (spanK d comp.1.card) ⟨comp.2, hrU⟩ (ω ⟨comp.1, ⟨comp.2, hrU⟩⟩).1
              (ParQueryAlg.eval oracle
                (liftSubtype (U := comp.1) (queryAncestorsIn Finset.univ
                  (ω ⟨comp.1, ⟨comp.2, hrU⟩⟩).1)))
              ((ω ⟨comp.1, ⟨comp.2, hrU⟩⟩).2.1.1 ⟨_, hYne⟩,
                (ω ⟨comp.1, ⟨comp.2, hrU⟩⟩).2.1.2.1, (ω ⟨comp.1, ⟨comp.2, hrU⟩⟩).2.1.2.2))) with
        | none => simp
        | some w =>
          simp only [ParQueryAlg.numRounds_bind, numRounds_queryDescendantsIn]
          split_ifs
          · simp only [ParQueryAlg.numRounds_map, numRounds_liftSubtype]
            have hpr := numRounds_learnParentDet_le
              (fun e : comp.1 × comp.1 => oracle (e.1.1, e.2.1)) w (spanM comp.1.card) 5
              (ω ⟨comp.1, ⟨comp.2, hrU⟩⟩).2.2
            omega
          · simp
    · simp
  · simp

/-- Sum of cardinalities of pairwise disjoint subsets of `V` is at most `Fintype.card V`. -/
private theorem sum_card_le_of_pairwise_disjoint [Fintype V] :
    ∀ (L : List (Finset V × V)),
      (L.Pairwise fun c₁ c₂ => Disjoint c₁.1 c₂.1) →
      (L.map fun c => c.1.card).sum ≤ Fintype.card V := by
  classical
  have haux : ∀ (L : List (Finset V × V)),
      (L.Pairwise fun c₁ c₂ => Disjoint c₁.1 c₂.1) →
      (L.map fun c => c.1.card).sum =
        (L.foldr (fun (c : Finset V × V) (acc : Finset V) => c.1 ∪ acc) (∅ : Finset V)).card := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons a as ih =>
      intro hpw
      rw [List.pairwise_cons] at hpw
      have hdisj : Disjoint a.1
          (as.foldr (fun (c : Finset V × V) (acc : Finset V) => c.1 ∪ acc) (∅ : Finset V)) := by
        rw [Finset.disjoint_left]
        intro x hxa hxu
        have hmem : ∀ {M : List (Finset V × V)},
            x ∈ M.foldr (fun (c : Finset V × V) (acc : Finset V) => c.1 ∪ acc) (∅ : Finset V) →
            ∃ c ∈ M, x ∈ c.1 := by
          intro M
          induction M with
          | nil => intro h; simp at h
          | cons b bs ihb =>
            intro h
            rcases Finset.mem_union.mp h with hxb | hxbs
            · exact ⟨b, List.mem_cons_self, hxb⟩
            · obtain ⟨c, hc, hxc⟩ := ihb hxbs
              exact ⟨c, List.mem_cons_of_mem b hc, hxc⟩
        obtain ⟨c, hc, hxc⟩ := hmem hxu
        exact Finset.disjoint_left.mp (hpw.1 c hc) hxa hxc
      simp only [List.map_cons, List.sum_cons, List.foldr_cons,
        Finset.card_union_of_disjoint hdisj, ih hpw.2]
  intro L hpw
  rw [haux L hpw]
  exact Finset.card_le_univ _

/-- Query bound for one synchronized step on pairwise disjoint active components. -/
theorem numQueries_stepAllDet_le [Fintype V] [DecidableEq V] (oracle : V × V → Bool) {d c g : ℕ}
    (hg : spanBaseThreshold c d ≤ g) (ω : SyncStepTape V d) (st : SpanState V)
    (hdisj : st.1.Pairwise fun c₁ c₂ => Disjoint c₁.1 c₂.1) :
    ParQueryAlg.numQueries oracle (stepAllDet d c g ω st) ≤
      max g (2 * c + 196) * Fintype.card V := by
  simp only [stepAllDet, ParQueryAlg.numQueries_map, ParQueryAlg.numQueries_parList, List.map_map]
  have hsum : (st.1.map ((ParQueryAlg.numQueries oracle) ∘ stepCompDet d c g ω)).sum ≤
      (st.1.map fun comp => max g (2 * c + 196) * comp.1.card).sum := by
    have haux : ∀ L : List (Finset V × V),
        (L.map ((ParQueryAlg.numQueries oracle) ∘ stepCompDet d c g ω)).sum ≤
          (L.map fun comp => max g (2 * c + 196) * comp.1.card).sum := by
      intro L
      induction L with
      | nil => simp
      | cons a as ih =>
        simp only [List.map_cons, List.sum_cons, Function.comp_apply]
        exact Nat.add_le_add (numQueries_stepCompDet_le oracle hg ω a) ih
    exact haux st.1
  have hfact : (st.1.map fun comp => max g (2 * c + 196) * comp.1.card).sum =
      max g (2 * c + 196) * (st.1.map fun comp => comp.1.card).sum := by
    induction st.1 with
    | nil => simp
    | cons a as ih => simp [ih, Nat.mul_add]
  exact hsum.trans (hfact ▸ Nat.mul_le_mul_left _ (sum_card_le_of_pairwise_disjoint st.1 hdisj))

/-- Round bound for one synchronized step: at most `18` parallel rounds deterministically. -/
theorem numRounds_stepAllDet_le [DecidableEq V] (oracle : V × V → Bool) (d c g : ℕ)
    (ω : SyncStepTape V d) (st : SpanState V) :
    ParQueryAlg.numRounds oracle (stepAllDet d c g ω st) ≤ 18 := by
  simp only [stepAllDet, ParQueryAlg.numRounds_map]
  refine ParQueryAlg.numRounds_parList_le oracle _ fun p hp => ?_
  obtain ⟨comp, -, rfl⟩ := List.mem_map.mp hp
  exact numRounds_stepCompDet_le oracle d c g ω comp

/-- Structural validity invariant preserved across every synchronized step of Algorithm 5. -/
structure ValidSpanState [Fintype V] (G : Digraph V) (r : V) (d c : ℕ) (st : SpanState V) : Prop
    where
  edges_sub : ∀ e ∈ st.2, G.Adj e.1 e.2
  comp_valid : ∀ comp ∈ st.1,
    ∃ hrU : comp.2 ∈ comp.1,
      IsPathFaithful G comp.1 ∧
      IsRootedDAG (inducedDigraph G comp.1) ⟨comp.2, hrU⟩ ∧
      MaxDegreeLe (inducedDigraph G comp.1) d ∧
      HasBoundedPathsFromRoot (inducedDigraph G comp.1) ⟨comp.2, hrU⟩ c
  comp_disj : st.1.Pairwise fun c₁ c₂ => Disjoint c₁.1 c₂.1
  no_in_edge : ∀ v : V, (v = r ∨ ∃ comp ∈ st.1, v ∈ comp.1 ∧ v ≠ comp.2) →
    ∀ u : V, (u, v) ∉ st.2
  uniq_in_edge : ∀ v : V, v ≠ r → (∀ comp ∈ st.1, v ∈ comp.1 → v = comp.2) →
    ∃! u : V, (u, v) ∈ st.2

/-- Initial state `([(univ, r)], [])` satisfies `ValidSpanState`. -/
theorem validSpanState_init [Fintype V] {G : Digraph V} {r : V} {d c : ℕ}
    (hG : IsRootedDAG G r) (hdeg : MaxDegreeLe G d) (hbd : HasBoundedPathsFromRoot G r c) :
    ValidSpanState G r d c ([(Finset.univ, r)], []) := by
  classical
  refine ⟨fun _ h => by simp at h, ?_, by simp, fun _ _ _ h => by simp at h, ?_⟩
  · intro comp hcomp
    simp only [List.mem_singleton] at hcomp
    subst hcomp
    refine ⟨Finset.mem_univ r, isPathFaithful_univ G, ?_, hdeg.induced Finset.univ, ?_⟩
    · refine ⟨hG.isDAG.induced Finset.univ, fun x => ?_⟩
      constructor
      · intro hx
        have hr' : IsRoot G x.1 := fun u hu => hx ⟨u, Finset.mem_univ u⟩ hu
        exact Subtype.ext ((hG.root_unique x.1).mp hr')
      · intro hx u hu
        subst hx
        exact (hG.root_unique r).mpr rfl u.1 hu
    · intro v
      obtain ⟨P, hPcard, hP⟩ := hbd v.1
      let lift : List V → List (Finset.univ : Finset V) :=
        List.map fun x => ⟨x, Finset.mem_univ x⟩
      refine ⟨P.image lift, Finset.card_image_le.trans hPcard, fun p hp => ?_⟩
      have hmap : G.IsDipath r v.1 (p.map Subtype.val) := isDipath_induced_map hp
      refine Finset.mem_image.mpr ⟨p.map Subtype.val, hP _ hmap, ?_⟩
      change (p.map Subtype.val).map (fun x => ⟨x, Finset.mem_univ x⟩) = p
      rw [List.map_map]
      exact List.map_id'' (fun x => Subtype.ext rfl) p
  · intro v hvr hall
    exfalso
    exact hvr (hall (Finset.univ, r) List.mem_cons_self (Finset.mem_univ v))

/-- Whenever `ValidSpanState` holds with `st.1 = []` (no active components left), the accumulated
edges `edgeListDigraph st.2` form a spanning arborescence of `G` rooted at `r`. -/
theorem ValidSpanState.isArborescence_of_nil [Fintype V] {G : Digraph V} {r : V} {d c : ℕ}
    (hG : IsRootedDAG G r) {st : SpanState V} (hval : ValidSpanState G r d c st)
    (hnil : st.1 = []) :
    edgeListDigraph st.2 ≤ G ∧ IsArborescence (edgeListDigraph st.2) r := by
  have hle : edgeListDigraph st.2 ≤ G := fun u v h => hval.edges_sub (u, v) h
  have hDAG : IsDAG (edgeListDigraph st.2) := hG.isDAG.mono hle
  refine ⟨hle, isArborescence_iff_reverse_isInArborescence.mpr ⟨?_, ?_, ?_⟩⟩
  · intro u hu
    exact hval.no_in_edge r (Or.inl rfl) u hu
  · intro v hvr
    exact hval.uniq_in_edge v hvr (fun comp hcomp => by simp [hnil] at hcomp)
  · intro v
    obtain ⟨r', hr', hreach⟩ := hDAG.exists_root_ancestor v
    have hr'_eq : r' = r := by
      by_contra hne
      obtain ⟨u, hu, -⟩ := hval.uniq_in_edge r' hne (fun comp hcomp => by simp [hnil] at hcomp)
      exact hr' u hu
    subst hr'_eq
    exact (Relation.reflTransGen_swap (r := (edgeListDigraph st.2).Adj)).mpr hreach

/-- Component-level soundness of `stepCompDet` on any tape in `syncStepTapePMF.support`. -/
theorem stepCompDet_sound [Fintype V] [DecidableEq V] {G : Digraph V} {d c g : ℕ}
    {ω : SyncStepTape V d} (hω : ω ∈ (syncStepTapePMF V d).support)
    {comp : Finset V × V}
    (hcomp : ∃ hrU : comp.2 ∈ comp.1,
      IsPathFaithful G comp.1 ∧
      IsRootedDAG (inducedDigraph G comp.1) ⟨comp.2, hrU⟩ ∧
      MaxDegreeLe (inducedDigraph G comp.1) d ∧
      HasBoundedPathsFromRoot (inducedDigraph G comp.1) ⟨comp.2, hrU⟩ c) :
    let res := ParQueryAlg.eval (pairPathOracle G) (stepCompDet d c g ω comp)
    (∀ e ∈ res.2, G.Adj e.1 e.2 ∧ e.2 ∈ comp.1 ∧ e.2 ≠ comp.2) ∧
    (∀ c' ∈ res.1, c'.1 ⊆ comp.1 ∧
      ∃ hr' : c'.2 ∈ c'.1,
        IsPathFaithful G c'.1 ∧
        IsRootedDAG (inducedDigraph G c'.1) ⟨c'.2, hr'⟩ ∧
        MaxDegreeLe (inducedDigraph G c'.1) d ∧
        HasBoundedPathsFromRoot (inducedDigraph G c'.1) ⟨c'.2, hr'⟩ c) ∧
    (res.1.Pairwise fun c₁ c₂ => Disjoint c₁.1 c₂.1) ∧
    (∀ v ∈ comp.1, v ≠ comp.2 →
      ((∃ c' ∈ res.1, v ∈ c'.1 ∧ v ≠ c'.2) ∧ ∀ u : V, (u, v) ∉ res.2) ∨
      ((∀ c' ∈ res.1, v ∈ c'.1 → v = c'.2) ∧ ∃! u : V, (u, v) ∈ res.2)) ∧
    (∀ c' ∈ res.1, comp.2 ∈ c'.1 → c'.2 = comp.2) := by
  obtain ⟨hrU, hpf, hroot, hdeg, hbd⟩ := hcomp
  dsimp only [stepCompDet]
  by_cases hsmall : comp.1.card ≤ g
  · rw [ite_eq_left hsmall]
    simp only [ParQueryAlg.eval_map]
    obtain ⟨hedges, huniq⟩ := eval_bruteForceArborescence_spec hrU hpf hroot
    refine ⟨hedges, fun _ h => by simp at h, by simp, fun v hv hvr => Or.inr
      ⟨fun _ h => by simp at h, huniq v hv hvr⟩, fun _ h => by simp at h⟩
  · rw [ite_eq_right hsmall, dite_eq_left hrU]
    simp only [ParQueryAlg.eval_bind, eval_liftSubtype hpf]
    set hUne : comp.1.Nonempty := ⟨comp.2, hrU⟩
    set cTape := ω ⟨comp.1, hUne⟩
    set v : comp.1 := cTape.1
    set m := spanM comp.1.card
    set K := spanK d comp.1.card
    set Y := ParQueryAlg.eval (pairPathOracle (inducedDigraph G comp.1))
      (queryAncestorsIn Finset.univ v)
    have hnoop :
        (∀ e ∈ ([] : List (V × V)), G.Adj e.1 e.2 ∧ e.2 ∈ comp.1 ∧ e.2 ≠ comp.2) ∧
        (∀ c' ∈ [(comp.1, comp.2)], c'.1 ⊆ comp.1 ∧
          ∃ hr' : c'.2 ∈ c'.1, IsPathFaithful G c'.1 ∧
            IsRootedDAG (inducedDigraph G c'.1) ⟨c'.2, hr'⟩ ∧
            MaxDegreeLe (inducedDigraph G c'.1) d ∧
            HasBoundedPathsFromRoot (inducedDigraph G c'.1) ⟨c'.2, hr'⟩ c) ∧
        (([(comp.1, comp.2)] : List (Finset V × V)).Pairwise fun c₁ c₂ => Disjoint c₁.1 c₂.1) ∧
        (∀ x ∈ comp.1, x ≠ comp.2 →
          ((∃ c' ∈ [(comp.1, comp.2)], x ∈ c'.1 ∧ x ≠ c'.2) ∧ ∀ u : V, (u, x) ∉ []) ∨
          ((∀ c' ∈ [(comp.1, comp.2)], x ∈ c'.1 → x = c'.2) ∧ ∃! u : V, (u, x) ∈ [])) ∧
        (∀ c' ∈ [(comp.1, comp.2)], comp.2 ∈ c'.1 → c'.2 = comp.2) :=
      ⟨fun _ h => by simp at h,
        fun c' hc' => by
          rw [List.mem_singleton.mp hc']
          exact ⟨Finset.Subset.refl _, hrU, hpf, hroot, hdeg, hbd⟩,
        by simp,
        fun x hx hxr => Or.inl
          ⟨⟨(comp.1, comp.2), List.mem_cons_self, hx, hxr⟩, fun _ h => by simp at h⟩,
        fun c' hc' _ => by rw [List.mem_singleton.mp hc']⟩
    by_cases hYne : Y.Nonempty
    · rw [dite_eq_left hYne]
      simp only [ParQueryAlg.eval_bind, eval_liftSubtype hpf]
      set sepTape : SepTape comp.1 m K := (cTape.2.1.1 ⟨Y, hYne⟩, cTape.2.1.2.1, cTape.2.1.2.2)
      cases how : ParQueryAlg.eval (pairPathOracle (inducedDigraph G comp.1))
          (learnSeparatorDet d c m K ⟨comp.2, hrU⟩ v Y sepTape) with
      | none => simp only [ParQueryAlg.eval_ret]; exact hnoop
      | some w =>
        simp only [ParQueryAlg.eval_bind, eval_queryDescendantsIn]
        set V₁ := comp.1.filter fun z => pathQuery G w.1 z = true
        by_cases hnear : comp.1.card ≤ V₁.card * (d + 2) ∧ V₁.card * (d + 2) ≤ comp.1.card * (d + 1)
        · rw [ite_eq_left hnear]
          simp only [ParQueryAlg.eval_map, eval_liftSubtype hpf]
          set u := ParQueryAlg.eval (pairPathOracle (inducedDigraph G comp.1))
            (learnParentDet w m 5 cTape.2.2)
          by_cases huw : u ≠ w
          · rw [ite_eq_left huw]
            have hV1_lt : V₁.card < comp.1.card := by
              have : V₁.card * (d + 2) < comp.1.card * (d + 2) := by
                have hpos : 0 < comp.1.card := Finset.Nonempty.card_pos hUne
                nlinarith
              exact Nat.lt_of_mul_lt_mul_right this
            have hwr : w.1 ≠ comp.2 := by
              intro hEq
              have hV1_eq : V₁ = comp.1 := by
                ext z
                simp only [V₁, Finset.mem_filter, and_iff_left_iff_imp]
                intro hz
                rw [hEq, ← hpf ⟨comp.2, hrU⟩ ⟨z, hz⟩, pathQuery_eq_true]
                exact hroot.reachable_from_root ⟨z, hz⟩
              rw [hV1_eq] at hV1_lt
              exact Nat.lt_irrefl _ hV1_lt
            have hw_not_root : ¬IsRoot (inducedDigraph G comp.1) w := fun hr =>
              hwr (congrArg Subtype.val ((hroot.root_unique w).mp hr))
            have hm1 : 1 ≤ m := by
              have hpos : 0 < comp.1.card := Finset.Nonempty.card_pos hUne
              have h1 : (1 : ℝ) ≤ Real.sqrt (comp.1.card : ℝ) :=
                Real.one_le_sqrt.mpr (by exact_mod_cast hpos)
              have h4 : (1 : ℝ) ≤ (m : ℝ) := le_trans (by linarith) (Nat.le_ceil _)
              exact_mod_cast h4
            have hpt_supp := mem_support_compStepTapePMF_snd_snd
              ((mem_support_syncStepTapePMF_iff ω).mp hω ⟨comp.1, hUne⟩)
            have hadj : G.Adj u.1 w.1 :=
              learnParentDet_ne_imp_adj hroot.isDAG hw_not_root hm1 hpt_supp huw
            obtain ⟨hsub1, hsub2, -, hpf1, hroot1, hdeg1, hbd1, hpf2, hroot2, hdeg2, hbd2⟩ :=
              split_component_props hrU w.2 hwr hpf hroot hdeg hbd
            have hw1 : w.1 ∈ V₁ := Finset.mem_filter.mpr ⟨w.2, pathQuery_eq_true.mpr .refl⟩
            have hr2 : comp.2 ∈ comp.1 \ V₁ := by
              refine Finset.mem_sdiff.mpr ⟨hrU, fun h => ?_⟩
              have hreach_U : Relation.ReflTransGen (inducedDigraph G comp.1).Adj w ⟨comp.2, hrU⟩ :=
                pathQuery_eq_true.mp ((hpf w ⟨comp.2, hrU⟩).trans (Finset.mem_filter.mp h).2)
              exact hwr (congrArg Subtype.val
                (hroot.isDAG.antisymm_reflTransGen hreach_U (hroot.reachable_from_root w)))
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · intro e he
              rw [List.mem_singleton.mp he]
              exact ⟨hadj, w.2, hwr⟩
            · intro c' hc'
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
              rcases hc' with rfl | rfl
              · exact ⟨hsub1, hw1, hpf1, hroot1, hdeg1, hbd1⟩
              · exact ⟨hsub2, hr2, hpf2, hroot2, hdeg2, hbd2⟩
            · exact List.pairwise_cons.mpr
                ⟨fun _ h => by rw [List.mem_singleton.mp h]; exact Finset.disjoint_sdiff,
                  List.pairwise_singleton _ _⟩
            · intro x hxU hxr
              by_cases hxw : x = w.1
              · subst hxw
                refine Or.inr ⟨?_, u.1, List.mem_cons_self, fun u' hu' =>
                  (Prod.mk.inj (List.mem_singleton.mp hu')).1⟩
                intro c' hc' hxc'
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
                rcases hc' with rfl | rfl
                · rfl
                · exact absurd hw1 (Finset.mem_sdiff.mp hxc').2
              · refine Or.inl ⟨?_, fun u' hu' => hxw (Prod.mk.inj (List.mem_singleton.mp hu')).2⟩
                by_cases hx1 : x ∈ V₁
                · exact ⟨(V₁, w.1), List.mem_cons_self, hx1, hxw⟩
                · exact ⟨(comp.1 \ V₁, comp.2), List.mem_cons_of_mem _ List.mem_cons_self,
                    Finset.mem_sdiff.mpr ⟨hxU, hx1⟩, hxr⟩
            · intro c' hc' hrc'
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
              rcases hc' with rfl | rfl
              · exact absurd hrc' (Finset.mem_sdiff.mp hr2).2
              · rfl
          · rw [ite_eq_right huw]; exact hnoop
        · rw [ite_eq_right hnear]; simp only [ParQueryAlg.eval_ret]; exact hnoop
    · rw [dite_eq_right hYne]; simp only [ParQueryAlg.eval_ret]; exact hnoop

/-- One synchronized step `stepAllDet` preserves `ValidSpanState` on every tape in support. -/
theorem validSpanState_stepAllDet [Fintype V] [DecidableEq V] {G : Digraph V} {r : V} {d c g : ℕ}
    (hG : IsRootedDAG G r) {ω : SyncStepTape V d} (hω : ω ∈ (syncStepTapePMF V d).support)
    {st : SpanState V} (hval : ValidSpanState G r d c st) :
    ValidSpanState G r d c (ParQueryAlg.eval (pairPathOracle G) (stepAllDet d c g ω st)) := by
  simp only [stepAllDet, ParQueryAlg.eval_map, ParQueryAlg.eval_parList, List.map_map]
  set stepRes := st.1.map fun comp => ParQueryAlg.eval (pairPathOracle G) (stepCompDet d c g ω comp)
  have hcomp_sound : ∀ comp ∈ st.1,
      let res := ParQueryAlg.eval (pairPathOracle G) (stepCompDet d c g ω comp)
      (∀ e ∈ res.2, G.Adj e.1 e.2 ∧ e.2 ∈ comp.1 ∧ e.2 ≠ comp.2) ∧
      (∀ c' ∈ res.1, c'.1 ⊆ comp.1 ∧
        ∃ hr' : c'.2 ∈ c'.1, IsPathFaithful G c'.1 ∧
          IsRootedDAG (inducedDigraph G c'.1) ⟨c'.2, hr'⟩ ∧
          MaxDegreeLe (inducedDigraph G c'.1) d ∧
          HasBoundedPathsFromRoot (inducedDigraph G c'.1) ⟨c'.2, hr'⟩ c) ∧
      (res.1.Pairwise fun c₁ c₂ => Disjoint c₁.1 c₂.1) ∧
      (∀ v ∈ comp.1, v ≠ comp.2 →
        ((∃ c' ∈ res.1, v ∈ c'.1 ∧ v ≠ c'.2) ∧ ∀ u : V, (u, v) ∉ res.2) ∨
        ((∀ c' ∈ res.1, v ∈ c'.1 → v = c'.2) ∧ ∃! u : V, (u, v) ∈ res.2)) ∧
      (∀ c' ∈ res.1, comp.2 ∈ c'.1 → c'.2 = comp.2) :=
    fun comp hcomp => stepCompDet_sound hω (hval.comp_valid comp hcomp)
  have hflat_mem_1 : ∀ c', c' ∈ stepRes.flatMap Prod.fst ↔
      ∃ comp ∈ st.1, c' ∈ (ParQueryAlg.eval (pairPathOracle G) (stepCompDet d c g ω comp)).1 := by
    intro c'
    simp only [stepRes, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨_, ⟨comp, hcomp, rfl⟩, hc'⟩; exact ⟨comp, hcomp, hc'⟩
    · rintro ⟨comp, hcomp, hc'⟩; exact ⟨_, ⟨comp, hcomp, rfl⟩, hc'⟩
  have hflat_mem_2 : ∀ e, e ∈ stepRes.flatMap Prod.snd ↔
      ∃ comp ∈ st.1, e ∈ (ParQueryAlg.eval (pairPathOracle G) (stepCompDet d c g ω comp)).2 := by
    intro e
    simp only [stepRes, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨_, ⟨comp, hcomp, rfl⟩, he⟩; exact ⟨comp, hcomp, he⟩
    · rintro ⟨comp, hcomp, he⟩; exact ⟨_, ⟨comp, hcomp, rfl⟩, he⟩
  have hdisj_flat : ∀ (L : List (Finset V × V)),
      (L.Pairwise fun c₁ c₂ => Disjoint c₁.1 c₂.1) →
      (∀ comp ∈ L, comp ∈ st.1) →
      ((L.map fun comp => ParQueryAlg.eval (pairPathOracle G) (stepCompDet d c g ω comp)).flatMap
        Prod.fst).Pairwise fun c₁ c₂ => Disjoint c₁.1 c₂.1 := by
    intro L
    induction L with
    | nil => intro _ _; simp
    | cons a as ih =>
      intro hpw hsub
      rw [List.pairwise_cons] at hpw
      simp only [List.map_cons, List.flatMap_cons, List.pairwise_append]
      have ha_s := hcomp_sound a (hsub a List.mem_cons_self)
      refine ⟨ha_s.2.2.1, ih hpw.2 fun b hb => hsub b (List.mem_cons_of_mem a hb), ?_⟩
      intro c₁ hc₁ c₂ hc₂
      rw [List.mem_flatMap] at hc₂
      obtain ⟨_, hb_map, hc₂_in⟩ := hc₂
      obtain ⟨b, hb_as, rfl⟩ := List.mem_map.mp hb_map
      have hb_s := hcomp_sound b (hsub b (List.mem_cons_of_mem a hb_as))
      exact (hpw.1 b hb_as).mono (ha_s.2.1 c₁ hc₁).1 (hb_s.2.1 c₂ hc₂_in).1
  refine ⟨?_, ?_, hdisj_flat st.1 hval.comp_disj (fun _ h => h), ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he_old | he_new
    · exact hval.edges_sub e he_old
    · obtain ⟨comp, hcomp, he_c⟩ := (hflat_mem_2 e).mp he_new
      exact (hcomp_sound comp hcomp).1 e he_c |>.1
  · intro c' hc'
    obtain ⟨comp, hcomp, hc'_in⟩ := (hflat_mem_1 c').mp hc'
    exact (hcomp_sound comp hcomp).2.1 c' hc'_in |>.2
  · intro v hv u hu
    rcases List.mem_append.mp hu with hu_old | hu_new
    · rcases hv with rfl | ⟨c', hc', hvc', hvne⟩
      · exact hval.no_in_edge v (Or.inl rfl) u hu_old
      · obtain ⟨comp, hcomp, hc'_in⟩ := (hflat_mem_1 c').mp hc'
        have hvU : v ∈ comp.1 := (hcomp_sound comp hcomp).2.1 c' hc'_in |>.1 hvc'
        have hv_ne_rU : v ≠ comp.2 := by
          intro hEq
          subst hEq
          exact hvne ((hcomp_sound comp hcomp).2.2.2.2 c' hc'_in hvc').symm
        exact hval.no_in_edge v (Or.inr ⟨comp, hcomp, hvU, hv_ne_rU⟩) u hu_old
    · obtain ⟨comp, hcomp, he_c⟩ := (hflat_mem_2 (u, v)).mp hu_new
      have hv_props := (hcomp_sound comp hcomp).1 (u, v) he_c
      rcases hv with rfl | ⟨c', hc', hvc', hvne⟩
      · exact (hG.root_unique v).mpr rfl u hv_props.1
      · obtain ⟨comp', hcomp', hc'_in⟩ := (hflat_mem_1 c').mp hc'
        have hvU' : v ∈ comp'.1 := (hcomp_sound comp' hcomp').2.1 c' hc'_in |>.1 hvc'
        have hcomp_eq : comp = comp' := by
          by_contra hne
          have hdisj : Disjoint comp.1 comp'.1 := by
            rcases List.pairwise_iff_getElem.mp hval.comp_disj with hpw
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hcomp
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hcomp'
            rcases Nat.lt_trichotomy i j with hlt | rfl | hgt
            · exact hpw i j hi hj hlt
            · exact absurd rfl hne
            · exact (hpw j i hj hi hgt).symm
          exact Finset.disjoint_left.mp hdisj hv_props.2.1 hvU'
        subst hcomp_eq
        rcases (hcomp_sound comp hcomp).2.2.2.1 v hv_props.2.1 hv_props.2.2 with
          ⟨-, hno⟩ | ⟨hall, -⟩
        · exact hno u he_c
        · exact hvne (hall c' hc'_in hvc')
  · intro v hvr hall_new
    by_cases hex_old : ∃ comp ∈ st.1, v ∈ comp.1 ∧ v ≠ comp.2
    · obtain ⟨comp, hcomp, hvU, hvne⟩ := hex_old
      have hno_old : ∀ u : V, (u, v) ∉ st.2 :=
        hval.no_in_edge v (Or.inr ⟨comp, hcomp, hvU, hvne⟩)
      have hcase := (hcomp_sound comp hcomp).2.2.2.1 v hvU hvne
      have hnot_left : ¬∃ c' ∈ (ParQueryAlg.eval (pairPathOracle G) (stepCompDet d c g ω comp)).1,
          v ∈ c'.1 ∧ v ≠ c'.2 := by
        rintro ⟨c', hc', hvc', hvne'⟩
        exact hvne' (hall_new c' ((hflat_mem_1 c').mpr ⟨comp, hcomp, hc'⟩) hvc')
      rcases hcase with ⟨hex', -⟩ | ⟨-, u₀, hu₀, huniq₀⟩
      · exact absurd hex' hnot_left
      · refine ⟨u₀, List.mem_append_right _ ((hflat_mem_2 (u₀, v)).mpr ⟨comp, hcomp, hu₀⟩), ?_⟩
        intro u' hu'
        rcases List.mem_append.mp hu' with h_old | h_new
        · exact absurd h_old (hno_old u')
        · obtain ⟨comp', hcomp', he'⟩ := (hflat_mem_2 (u', v)).mp h_new
          have hvU' := ((hcomp_sound comp' hcomp').1 (u', v) he').2.1
          have hcomp_eq : comp' = comp := by
            by_contra hne
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hcomp'
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hcomp
            have hdisj : Disjoint st.1[i].1 st.1[j].1 := by
              rcases Nat.lt_trichotomy i j with hlt | rfl | hgt
              · exact List.pairwise_iff_getElem.mp hval.comp_disj i j hi hj hlt
              · exact absurd rfl hne
              · exact (List.pairwise_iff_getElem.mp hval.comp_disj j i hj hi hgt).symm
            exact Finset.disjoint_left.mp hdisj hvU' hvU
          subst hcomp_eq
          exact huniq₀ u' he'
    · push Not at hex_old
      obtain ⟨u₀, hu₀, huniq₀⟩ := hval.uniq_in_edge v hvr hex_old
      refine ⟨u₀, List.mem_append_left _ hu₀, ?_⟩
      intro u' hu'
      rcases List.mem_append.mp hu' with h_old | h_new
      · exact huniq₀ u' h_old
      · obtain ⟨comp, hcomp, he'⟩ := (hflat_mem_2 (u', v)).mp h_new
        have hp := (hcomp_sound comp hcomp).1 (u', v) he'
        exact absurd (hex_old comp hcomp hp.2.1) hp.2.2

end DeterministicInvariants

end Papers.arxiv_2208_04216
