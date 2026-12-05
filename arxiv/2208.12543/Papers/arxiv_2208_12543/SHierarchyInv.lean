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

public import Papers.arxiv_2208_12543.SHierarchyStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stack-Machine Invariants for `lem:fat-compute`

Defines the step-count bounds (`branchStepBound`, `solveStepBound`), state-size invariants
(`VertOk`, `ListOk`, `TreeOkSub`, `TreeOk`, `FrameOk`, `TaskOk`, `StateOk`), list-dedup helpers
(`list_dedup_length_le`, `list_dedup_subset`), and proves the output-size invariants
(`dfsSolveFat_sub_and_ok`) for the DFS `k`-fat elimination tree finder.
-/

namespace Papers.arxiv_2208_12543

open Cslib Cslib.Complexity Turing.MultiTapeTM

/-! ### Part 1: Step-count bounds and state-size invariants -/

/-- Upper bound on the number of stack-machine steps taken by `dfsBranchFat` at remaining budget
`r`, given recursive solve step bound `S` and obstruction size bound `B`. -/
@[expose] public def branchStepBound (S B : ℕ) : ℕ → ℕ
  | 0 => 2 * S + 3
  | r + 1 => (2 * S + 3) + B * (branchStepBound S B r + 1)

public theorem branchStepBound_zero (S B : ℕ) : branchStepBound S B 0 = 2 * S + 3 := rfl

public theorem branchStepBound_succ (S B r : ℕ) :
    branchStepBound S B (r + 1) = (2 * S + 3) + B * (branchStepBound S B r + 1) := rfl

/-- Upper bound on the number of stack-machine steps taken by `dfsSolveFat` at depth `d'` and
bag budget `k`. -/
@[expose] public def solveStepBound : ℕ → ℕ → ℕ
  | 0, _ => 1
  | d' + 1, k => 2 + branchStepBound (solveStepBound d' k) (dfsObsBound d' k) k

public theorem solveStepBound_zero (k : ℕ) : solveStepBound 0 k = 1 := rfl

public theorem solveStepBound_succ (d' k : ℕ) :
    solveStepBound (d' + 1) k = 2 + branchStepBound (solveStepBound d' k) (dfsObsBound d' k) k :=
  rfl

/-- Vertex validity predicate: `v` is a vertex of `G` or the default sentinel `0`. -/
@[expose] public def VertOk (G : Cslib.Complexity.Graph) (v : ℕ) : Prop :=
  v ∈ G.vertices ∨ v = 0

/-- List-of-vertices size and membership invariant: length `≤ B` and every entry satisfies
`VertOk G`. -/
@[expose] public def ListOk (G : Cslib.Complexity.Graph) (B : ℕ) (L : List ℕ) : Prop :=
  L.length ≤ B ∧ ∀ v ∈ L, VertOk G v

/-- Size and entry-validity invariant for a `FatElimData` produced at depth `d'` on `n` vertices. -/
@[expose] public def TreeOkSub (G : Cslib.Complexity.Graph) (d' n : ℕ) (T : FatElimData) : Prop :=
  T.length ≤ (d' + 1) * n + 1 ∧
  ∀ e ∈ T, e.1 ≤ T.length ∧ ListOk G G.vertices.length e.2

/-- Top-level size and entry-validity invariant for a `FatElimData` of depth `≤ d` on `G`. -/
@[expose] public def TreeOk (G : Cslib.Complexity.Graph) (d : ℕ) (T : FatElimData) : Prop :=
  TreeOkSub G (d + 1) G.vertices.length T

/-- Size and validity invariant for a single stack frame `FatFrame` of the fat-elimination
stack machine. -/
@[expose] public def FrameOk (G : Cslib.Complexity.Graph) (d k : ℕ) : FatFrame → Prop
  | Sum.inl (seen, m) =>
    seen.length ≤ 1 + G.vertices.length * G.vertices.length ∧
    m ≤ G.vertices.length ∧
    ∀ p ∈ seen, VertOk G p.1 ∧ VertOk G p.2
  | Sum.inr (Sum.inl (((d', S'), (remDepth, U)), (pending, accTrees))) =>
    d' ≤ d ∧ remDepth ≤ k ∧
    ListOk G G.vertices.length S' ∧
    ListOk G G.vertices.length U ∧
    pending.length ≤ G.vertices.length ∧
    (∀ C ∈ pending, ListOk G G.vertices.length C) ∧
    accTrees.length ≤ G.vertices.length ∧
    (∀ T ∈ accTrees, TreeOk G d T)
  | Sum.inr (Sum.inr (((d', S'), (r, U)), (pending, accObs))) =>
    d' ≤ d ∧ r ≤ k ∧
    ListOk G G.vertices.length S' ∧
    ListOk G G.vertices.length U ∧
    ListOk G (G.vertices.length + 1) pending ∧
    ListOk G (G.vertices.length + 1) accObs

/-- Size and validity invariant for the active task `FatTask` of the fat-elimination stack
machine. -/
@[expose] public def TaskOk (G : Cslib.Complexity.Graph) (d k : ℕ) : FatTask → Prop
  | Sum.inl (d', S) => d' ≤ d ∧ ListOk G G.vertices.length S
  | Sum.inr (Sum.inl ((d', S'), (remDepth, U))) =>
    d' ≤ d ∧ remDepth ≤ k ∧
    ListOk G G.vertices.length S' ∧
    ListOk G G.vertices.length U
  | Sum.inr (Sum.inr (Sum.inl T)) => TreeOk G d T
  | Sum.inr (Sum.inr (Sum.inr obs)) => ListOk G (G.vertices.length + 1) obs

/-- Global state-size invariant for a configuration `FatState` of the fat-elimination stack
machine. -/
@[expose] public def StateOk (G : Cslib.Complexity.Graph) (d kmax : ℕ) (st : FatState) : Prop :=
  st.1.1.1 = G ∧ st.1.1.2 ≤ kmax ∧ st.1.2.1 = d ∧
  TaskOk G d kmax st.2.1 ∧
  st.2.2.length ≤ (d + 1) * (kmax + 2) + 2 ∧
  ∀ f ∈ st.2.2, FrameOk G d kmax f

/-! ### Part 2: Elementary helper lemmas on lists, `componentsOf`, `mergeFat`, BFS -/

public lemma nodup_length_le_of_subset {α : Type*} {A B : List α}
    (hA : A.Nodup) (hsub : ∀ x ∈ A, x ∈ B) : A.length ≤ B.length := by
  classical
  have h1 : A.toFinset ⊆ B.toFinset := fun x hx =>
    List.mem_toFinset.mpr (hsub x (List.mem_toFinset.mp hx))
  have h2 := Finset.card_le_card h1
  rw [List.toFinset_card_of_nodup hA] at h2
  exact h2.trans (List.toFinset_card_le B)

public lemma list_dedup_length_le {α : Type*} [DecidableEq α] (L : List α) :
    L.dedup.length ≤ L.length :=
  List.Sublist.length_le (List.dedup_sublist L)

public lemma list_dedup_subset {α : Type*} [DecidableEq α] (L : List α) {x : α}
    (hx : x ∈ L.dedup) : x ∈ L :=
  List.mem_dedup.mp hx

public lemma componentsOf_sum_length_le {G : Cslib.Complexity.Graph} {S : List ℕ}
    (hS : S.Nodup) : ((componentsOf G S).map List.length).sum ≤ S.length := by
  have hsub : ∀ C ∈ componentsOf G S, List.Sublist C S := fun _ hC => mem_componentsOf_sublist hC
  have hdisj := componentsOf_disjoint (G := G) hS
  have hgen : ∀ (L : List (List ℕ)), (∀ C ∈ L, List.Sublist C S) →
      L.Pairwise (fun C₁ C₂ => ∀ x, x ∈ C₁ → x ∉ C₂) →
      (L.map List.length).sum ≤ S.length := by
    intro L hL hP
    have hnd_flat : L.flatten.Nodup := by
      induction L with
      | nil => exact List.nodup_nil
      | cons C rest ih =>
        simp only [List.flatten_cons, List.nodup_append]
        have hCsub := hL C List.mem_cons_self
        have hP' := List.pairwise_cons.mp hP
        refine ⟨hS.sublist hCsub, ih (fun X hX => hL X (List.mem_cons_of_mem C hX)) hP'.2,
          fun a ha b hb hab => ?_⟩
        subst hab
        obtain ⟨C', hC', ha'⟩ := List.mem_flatten.mp hb
        exact hP'.1 C' hC' a ha ha'
    have hsub_flat : ∀ x ∈ L.flatten, x ∈ S := by
      intro x hx
      obtain ⟨C, hC, hxC⟩ := List.mem_flatten.mp hx
      exact (hL C hC).subset hxC
    have hlen_flat : L.flatten.length = (L.map List.length).sum := List.length_flatten
    rw [← hlen_flat]
    exact nodup_length_le_of_subset hnd_flat hsub_flat
  exact hgen (componentsOf G S) hsub hdisj

public lemma componentsOf_length_le {G : Cslib.Complexity.Graph} {S : List ℕ}
    (hS : S.Nodup) : (componentsOf G S).length ≤ S.length := by
  have h1 : (componentsOf G S).length ≤ ((componentsOf G S).map List.length).sum := by
    have hge : ∀ L : List (List ℕ),
        (∀ C ∈ L, 1 ≤ C.length) → L.length ≤ (L.map List.length).sum := by
      intro L hL
      induction L with
      | nil => simp
      | cons C rest ih =>
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        have h1 := hL C List.mem_cons_self
        have h2 := ih fun X hX => hL X (List.mem_cons_of_mem C hX)
        omega
    exact hge _ fun C hC => List.length_pos_of_ne_nil (mem_componentsOf_nonempty hC)
  exact h1.trans (componentsOf_sum_length_le hS)

private lemma growConnected_sub_and_len (G : Cslib.Complexity.Graph) (U : List ℕ) (r : ℕ) :
    (growConnected G U r).length ≤ r + 1 ∧ ∀ v ∈ growConnected G U r, v ∈ U := by
  induction r with
  | zero =>
    refine ⟨by cases U <;> simp [growConnected_zero], fun v hv => List.mem_of_mem_take hv⟩
  | succ r ih =>
    dsimp only [growConnected_zero, growConnected_succ]
    cases hf : U.find? fun v =>
        !((growConnected G U r).any (· == v)) &&
          (growConnected G U r).any fun u => isAdjB G u v with
    | none => exact ⟨by dsimp only; omega, ih.2⟩
    | some v =>
      refine ⟨by simp; omega, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact List.mem_of_find?_eq_some hf
      · exact ih.2 x hx'

public lemma bfsLayers_ok (G : Cslib.Complexity.Graph) (S : List ℕ) (m : ℕ)
    (hS : ∀ v ∈ S, VertOk G v) :
    let bfs := bfsLayers G S m
    bfs.1.length ≤ 1 + m * S.length ∧
    (∀ p ∈ bfs.1, VertOk G p.1 ∧ VertOk G p.2) ∧
    (∀ v ∈ bfs.2, VertOk G v) := by
  dsimp only [bfsLayers_eq]
  set r := S.headD 0
  have hr : VertOk G r := by
    cases h : S with
    | nil => exact Or.inr (by simp [r, h])
    | cons x xs =>
      have : r = x := by simp [r, h]
      rw [this]
      exact hS x (by simp [h])
  induction m with
  | zero =>
    refine ⟨by simp, fun p hp => ?_, fun v hv => ?_⟩
    · rw [List.mem_singleton.mp hp]; exact ⟨hr, hr⟩
    · rw [List.mem_singleton.mp hv]; exact hr
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    set st := (bfsStep G S r)^[m] ([(r, r)], [r])
    obtain ⟨h1, h2, h3⟩ := ih
    dsimp only [bfsStep_eq]
    set nv := S.filter fun v =>
      !(st.1.any fun p => p.1 == v) && st.2.any fun u => isAdjB G u v
    have hnv_le : nv.length ≤ S.length := List.length_filter_le _ _
    have hnv_ok : ∀ v ∈ nv, VertOk G v := fun v hv => hS v (List.mem_filter.mp hv).1
    refine ⟨?_, ?_, hnv_ok⟩
    · simp only [List.length_append, List.length_map]
      calc st.1.length + nv.length ≤ (1 + m * S.length) + S.length := Nat.add_le_add h1 hnv_le
        _ = 1 + (m + 1) * S.length := by ring
    · intro p hp
      rcases List.mem_append.mp hp with hp1 | hp2
      · exact h2 p hp1
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp2
        refine ⟨hnv_ok v hv, ?_⟩
        cases hf : st.2.find? fun u => isAdjB G u v with
        | none => exact hr
        | some u => exact h3 u (List.mem_of_find?_eq_some hf)

private lemma bfsPath_ok (G : Cslib.Complexity.Graph) (seen : List (ℕ × ℕ))
    (hseen : ∀ p ∈ seen, VertOk G p.1 ∧ VertOk G p.2) :
    ∀ steps v, VertOk G v →
      (bfsPath seen steps v).length ≤ steps + 1 ∧ ∀ x ∈ bfsPath seen steps v, VertOk G x := by
  intro steps
  induction steps with
  | zero =>
    intro v hv
    exact ⟨by simp [bfsPath_zero], fun x hx => by rw [List.mem_singleton.mp hx]; exact hv⟩
  | succ s ih =>
    intro v hv
    dsimp only [bfsPath_zero, bfsPath_succ]
    split_ifs
    · exact ⟨by simp, fun x hx => by rw [List.mem_singleton.mp hx]; exact hv⟩
    · have hp_ok : VertOk G (bfsParent seen v) := by
        dsimp only [bfsParent_eq]
        cases hf : seen.find? fun q => q.1 == v with
        | none => exact hv
        | some q => exact (hseen q (List.mem_of_find?_eq_some hf)).2
      obtain ⟨hlen, hsub⟩ := ih (bfsParent seen v) hp_ok
      refine ⟨by simp; omega, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hv
      · exact hsub x hx'

private lemma connectToRoot_ok (G : Cslib.Complexity.Graph) (seen : List (ℕ × ℕ)) (m : ℕ)
    (W : List ℕ) (hseen : ∀ p ∈ seen, VertOk G p.1 ∧ VertOk G p.2)
    (hW : ∀ w ∈ W, VertOk G w) :
    ListOk G (G.vertices.length + 1) (connectToRoot seen m W) := by
  have hmem : ∀ x ∈ connectToRoot seen m W, VertOk G x := by
    intro x hx
    rw [connectToRoot_eq, List.mem_dedup, List.mem_flatMap] at hx
    obtain ⟨w, hw, hxP⟩ := hx
    exact (bfsPath_ok G seen hseen m w (hW w hw)).2 x hxP
  have hlen : (connectToRoot seen m W).length ≤ G.vertices.length + 1 := by
    have hnd : (connectToRoot seen m W).Nodup := List.nodup_dedup _
    have hsub : ∀ x ∈ connectToRoot seen m W, x ∈ 0 :: G.vertices := fun x hx => by
      rcases hmem x hx with h1 | rfl
      · exact List.mem_cons_of_mem 0 h1
      · exact List.mem_cons_self
    exact (nodup_length_le_of_subset hnd hsub).trans (by simp)
  exact ⟨hlen, hmem⟩

public lemma mergeFat_treeOk (G : Cslib.Complexity.Graph) (d' n : ℕ)
    (U : List ℕ) (hU : ListOk G G.vertices.length U)
    (trees : List FatElimData) (cs : List (List ℕ))
    (hlen_eq : trees.length = cs.length)
    (hcs_sum : (cs.map List.length).sum ≤ n)
    (hcs_len : cs.length ≤ n)
    (htrees : ∀ i (hi : i < trees.length), TreeOkSub G d' (cs.getD i []).length trees[i]) :
    TreeOkSub G (d' + 1) n (mergeFat U trees) := by
  have hfold : ∀ (L : List FatElimData),
      (∀ T ∈ L, ∀ e ∈ T, e.1 ≤ T.length ∧ ListOk G G.vertices.length e.2) →
      let acc := L.foldl (fun (acc : FatElimData) (T : FatElimData) =>
        let off := acc.length + 1
        acc ++ (List.range T.length).map fun i =>
          let e := T.getD i (0, [])
          (if i == 0 then 0 else off + e.1, e.2)) []
      acc.length = (L.map List.length).sum ∧
      ∀ e ∈ acc, e.1 ≤ acc.length + 1 ∧ ListOk G G.vertices.length e.2 := by
    intro L hL
    dsimp only
    induction L using List.reverseRecOn with
    | nil => simp
    | append_singleton L T ih =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.map_append, List.map_singleton,
        List.sum_append, List.sum_singleton]
      obtain ⟨hl, he⟩ := ih fun X hX => hL X (List.mem_append_left _ hX)
      set acc := L.foldl (fun (acc : FatElimData) (T : FatElimData) =>
        let off := acc.length + 1
        acc ++ (List.range T.length).map fun i =>
          let e := T.getD i (0, [])
          (if i == 0 then 0 else off + e.1, e.2)) []
      have hlen_new : (acc ++ (List.range T.length).map fun i =>
          let e := T.getD i (0, [])
          (if i == 0 then 0 else acc.length + 1 + e.1, e.2)).length = acc.length + T.length := by
        simp
      refine ⟨by rw [hlen_new, hl], fun e he' => ?_⟩
      rcases List.mem_append.mp he' with he1 | he2
      · obtain ⟨h1, h2⟩ := he e he1
        exact ⟨by rw [hlen_new]; omega, h2⟩
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he2
        have hi' : i < T.length := List.mem_range.mp hi
        have hmemT : T.getD i (0, []) ∈ T := by
          rw [list_getD_eq _ _ hi']; exact List.getElem_mem hi'
        obtain ⟨he1, he2⟩ := hL T (by simp) _ hmemT
        refine ⟨?_, he2⟩
        dsimp only
        split_ifs
        · omega
        · rw [hlen_new]; omega
  obtain ⟨hf_len, hf_ent⟩ := hfold trees (fun T hT => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hT
    exact (htrees i hi).2)
  have hsum_trees : (trees.map List.length).sum ≤ (d' + 1) * n + n := by
    have haux : ∀ (ts : List FatElimData) (cs' : List (List ℕ)), ts.length = cs'.length →
        (∀ i (hi : i < ts.length), ts[i].length ≤ (d' + 1) * (cs'.getD i []).length + 1) →
        (ts.map List.length).sum ≤ (d' + 1) * (cs'.map List.length).sum + cs'.length := by
      intro ts
      induction ts with
      | nil => intro cs' h _; cases cs' <;> simp at h ⊢
      | cons T ts' ih =>
        intro cs' h hall
        cases cs' with
        | nil => simp at h
        | cons C cs'' =>
          simp only [List.length_cons, Nat.succ.injEq] at h
          have h0 := hall 0 (by simp)
          simp only [List.getElem_cons_zero, List.getD_cons_zero] at h0
          have hrest := ih cs'' h fun i hi => by
            have := hall (i + 1) (by simp; omega)
            simpa only [List.getElem_cons_succ, List.getD_cons_succ] using this
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          nlinarith
    have h1 := haux trees cs hlen_eq (fun i hi => (htrees i hi).1)
    nlinarith
  have hm_len : (mergeFat U trees).length = 1 + (trees.map List.length).sum := by
    dsimp only [mergeFat_eq]; rw [List.length_cons, hf_len]; omega
  refine ⟨by rw [hm_len]; nlinarith, fun e he => ?_⟩
  dsimp only [mergeFat_eq] at he
  rcases List.mem_cons.mp he with rfl | he'
  · exact ⟨by omega, hU⟩
  · obtain ⟨h1, h2⟩ := hf_ent e he'
    exact ⟨by rw [hm_len]; omega, h2⟩

public lemma dfsSolveFat_sub_and_ok :
    ∀ (d' : ℕ) (G : Cslib.Complexity.Graph) (k : ℕ) (S : List ℕ), (∀ v ∈ S, v ∈ G.vertices) →
      S.length ≤ G.vertices.length →
      (∀ T, dfsSolveFat d' G k S = Sum.inl T → TreeOkSub G d' S.length T) ∧
      (∀ O, dfsSolveFat d' G k S = Sum.inr O →
        (∀ v ∈ O, v ∈ S) ∧ ListOk G (G.vertices.length + 1) O) := by
  intro d'
  induction d' with
  | zero =>
    intro G k S hS hSlen
    rw [dfsSolveFat]
    split_ifs with hle
    · refine ⟨fun T hT => ?_, fun _ h => nomatch h⟩
      rcases Sum.inl.inj hT with rfl
      refine ⟨by simp, fun e he => ?_⟩
      rw [List.mem_singleton.mp he]
      exact ⟨by simp, (list_dedup_length_le S).trans hSlen,
        fun v hv => Or.inl (hS v (list_dedup_subset S hv))⟩
    · refine ⟨(fun _ h => nomatch h), fun O hO => ?_⟩
      rcases Sum.inr.inj hO with rfl
      obtain ⟨hgl, hgs⟩ := growConnected_sub_and_len G S.dedup (min k S.dedup.length)
      have hsub : ∀ v ∈ growConnected G S.dedup (min k S.dedup.length), v ∈ S :=
        fun v hv => list_dedup_subset S (hgs v hv)
      refine ⟨hsub, ?_, fun v hv => Or.inl (hS v (hsub v hv))⟩
      have h1 : min k S.dedup.length ≤ S.dedup.length := Nat.min_le_right _ _
      have h2 := list_dedup_length_le S
      omega
  | succ d' ih =>
    intro G k S hS hSlen
    rw [dfsSolveFat]
    dsimp only
    set S' := S.dedup
    have hS'sub : ∀ v ∈ S', v ∈ S := fun v hv => list_dedup_subset S hv
    have hS'G : ∀ v ∈ S', v ∈ G.vertices := fun v hv => hS v (hS'sub v hv)
    have hS'len : S'.length ≤ S.length := list_dedup_length_le S
    have hS'nd : S'.Nodup := List.nodup_dedup S
    by_cases hemp : S'.isEmpty = true
    · simp only [hemp, ↓reduceIte]
      exact ⟨fun T hT => by rcases Sum.inl.inj hT with rfl; exact ⟨by simp, fun _ h => nomatch h⟩,
        fun _ h => nomatch h⟩
    · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
      set L := cappedPow2 ((d' + 2) * k) (S'.length + 1)
      set m := min L S'.length
      set bfs := bfsLayers G S' m
      have hbfs := bfsLayers_ok G S' m (fun v hv => Or.inl (hS'G v hv))
      have hS'ne : S' ≠ [] := fun h => hemp (by simp [h])
      have hbfs_in_S' : ∀ p ∈ bfs.1, p.1 ∈ S' ∧ p.2 ∈ S' := by
        have hinv := bfsLayers_inv (G := G) hS'nd hS'ne m
        exact hinv.seen_sub
      have hfront_in_S' : ∀ v ∈ bfs.2, v ∈ S' := by
        have hinv := bfsLayers_inv (G := G) hS'nd hS'ne m
        intro v hv
        obtain ⟨⟨p, hp, rfl⟩, _⟩ := (hinv.front_iff v).mp hv
        exact (hinv.seen_sub p hp).1
      by_cases hcond : (decide (L ≤ S'.length) && !bfs.2.isEmpty) = true
      · simp only [hcond, ↓reduceIte]
        refine ⟨(fun _ h => nomatch h), fun O hO => ?_⟩
        rcases Sum.inr.inj hO with rfl
        have hLle : L ≤ S'.length := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond; exact hcond.1
        have hhead_mem : bfs.2.headD 0 ∈ S' := by
          have hfne : bfs.2 ≠ [] := by
            simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hcond
            exact hcond.2
          cases hf : bfs.2 with
          | nil => exact (hfne hf).elim
          | cons x xs =>
            simp only [List.headD_cons]
            exact hfront_in_S' x (by simp [hf])
        have hpath_in : ∀ t v, v ∈ S' → ∀ x ∈ bfsPath bfs.1 t v, x ∈ S' := by
          intro t
          induction t with
          | zero => intro v hv x hx; rw [List.mem_singleton.mp hx]; exact hv
          | succ t iht =>
            intro v hv x hx
            dsimp only [bfsPath_zero, bfsPath_succ] at hx
            split_ifs at hx
            · rw [List.mem_singleton.mp hx]; exact hv
            · rcases List.mem_cons.mp hx with rfl | hx'
              · exact hv
              · have hpS' : bfsParent bfs.1 v ∈ S' := by
                  dsimp only [bfsParent_eq]
                  cases hf : bfs.1.find? fun q => q.1 == v with
                  | none => exact hv
                  | some q => exact (hbfs_in_S' q (List.mem_of_find?_eq_some hf)).2
                exact iht _ hpS' x hx'
        obtain ⟨hplen, hpok⟩ := bfsPath_ok G bfs.1 hbfs.2.1 L (bfs.2.headD 0)
          (Or.inl (hS'G _ hhead_mem))
        exact ⟨fun x hx => hS'sub x (hpath_in L _ hhead_mem x hx), by omega, hpok⟩
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        -- Helper for `dfsBranchFat`
        have hbr : ∀ remDepth U, U.Nodup → (∀ v ∈ U, v ∈ S') →
            (∀ T, dfsBranchFat d' G k S' remDepth U = Sum.inl T →
              TreeOkSub G (d' + 1) S'.length T) ∧
            (∀ O, dfsBranchFat d' G k S' remDepth U = Sum.inr O → ∀ v ∈ O, v ∈ S') := by
          intro remDepth
          induction remDepth with
          | zero =>
            intro U hUnd hUsub
            rw [dfsBranchFat]
            dsimp only
            set rem := S'.filter fun v => !(U.any (· == v))
            have hrem_nd : rem.Nodup := hS'nd.filter _
            have hrem_sub : ∀ v ∈ rem, v ∈ S' := fun v hv => (List.mem_filter.mp hv).1
            set comps := componentsOf G rem
            set results := comps.map fun C => dfsSolveFat d' G k C
            cases hfind : results.find? Sum.isRight with
            | some r =>
              cases r with
              | inl _ =>
                have := List.find?_some hfind
                simp [Sum.isRight] at this
              | inr obs =>
                refine ⟨(fun _ h => nomatch h), fun O hO => ?_⟩
                rcases Sum.inr.inj hO with rfl
                have hmem_res := List.mem_of_find?_eq_some hfind
                obtain ⟨C, hC, hCeq⟩ := List.mem_map.mp hmem_res
                have hCsub : ∀ v ∈ C, v ∈ S' := fun v hv =>
                  hrem_sub v ((mem_componentsOf_sublist hC).subset hv)
                have hClen : C.length ≤ G.vertices.length :=
                  ((mem_componentsOf_sublist hC).length_le.trans (List.length_filter_le _ _)).trans
                    (hS'len.trans hSlen)
                exact fun v hv => hCsub v
                  (((ih G k C (fun x hx => hS'G x (hCsub x hx)) hClen).2 obs hCeq).1 v hv)
            | none =>
              refine ⟨fun T hT => ?_, fun _ h => nomatch h⟩
              rcases Sum.inl.inj hT with rfl
              have hall_left : ∀ C ∈ comps, ∃ T', dfsSolveFat d' G k C = Sum.inl T' := by
                intro C hC
                cases hres : dfsSolveFat d' G k C with
                | inl T' => exact ⟨T', rfl⟩
                | inr obs =>
                  have hno := List.find?_eq_none.mp hfind (Sum.inr obs)
                    (List.mem_map.mpr ⟨C, hC, hres⟩)
                  simp [Sum.isRight] at hno
              set trees := results.filterMap fun r =>
                match r with | Sum.inl T => some T | _ => none
              have htrees_len : trees.length = comps.length := by
                have hgen : ∀ L : List (List ℕ),
                    (∀ C ∈ L, ∃ T', dfsSolveFat d' G k C = Sum.inl T') →
                    ((L.map fun C => dfsSolveFat d' G k C).filterMap fun r =>
                      match r with | Sum.inl T => some T | _ => none).length = L.length := by
                  intro L hL
                  induction L with
                  | nil => rfl
                  | cons C rest ihL =>
                    obtain ⟨T', hT'⟩ := hL C List.mem_cons_self
                    simp only [List.map_cons, hT', List.filterMap_cons, List.length_cons]
                    exact congrArg Nat.succ (ihL fun X hX => hL X (List.mem_cons_of_mem C hX))
                exact hgen comps hall_left
              have htrees_ok : ∀ i (hi : i < trees.length),
                  TreeOkSub G d' (comps.getD i []).length trees[i] := by
                have hgen : ∀ (L : List (List ℕ)),
                    (∀ C ∈ L, ∃ T', dfsSolveFat d' G k C = Sum.inl T') →
                    (∀ C ∈ L, ∀ v ∈ C, v ∈ G.vertices) →
                    (∀ C ∈ L, C.length ≤ G.vertices.length) →
                    ∀ i (hi : i < ((L.map fun C => dfsSolveFat d' G k C).filterMap fun r =>
                      match r with | Sum.inl T => some T | _ => none).length),
                      TreeOkSub G d' (L.getD i []).length
                        (((L.map fun C => dfsSolveFat d' G k C).filterMap fun r =>
                          match r with | Sum.inl T => some T | _ => none)[i]) := by
                  intro L
                  induction L with
                  | nil => intro _ _ _ i hi; simp at hi
                  | cons C rest ihL =>
                    intro hL hsub hlen i hi
                    obtain ⟨T', hT'⟩ := hL C List.mem_cons_self
                    cases i with
                    | zero =>
                      simp only [List.map_cons, hT', List.filterMap_cons,
                        List.getElem_cons_zero, List.getD_cons_zero]
                      exact (ih G k C (hsub C List.mem_cons_self)
                        (hlen C List.mem_cons_self)).1 T' hT'
                    | succ i =>
                      simp only [List.map_cons, hT', List.filterMap_cons,
                        List.getElem_cons_succ, List.getD_cons_succ]
                      exact ihL (fun X hX => hL X (List.mem_cons_of_mem C hX))
                        (fun X hX => hsub X (List.mem_cons_of_mem C hX))
                        (fun X hX => hlen X (List.mem_cons_of_mem C hX)) i (by
                          simp only [List.map_cons, hT', List.filterMap_cons,
                            List.length_cons] at hi; omega)
                exact hgen comps hall_left
                  (fun C hC v hv => hS'G v (hrem_sub v ((mem_componentsOf_sublist hC).subset hv)))
                  (fun C hC =>
                    ((mem_componentsOf_sublist hC).length_le.trans
                      (List.length_filter_le _ _)).trans (hS'len.trans hSlen))
              have hUok : ListOk G G.vertices.length U :=
                ⟨(nodup_length_le_of_subset hUnd hUsub).trans (hS'len.trans hSlen),
                  fun v hv => Or.inl (hS'G v (hUsub v hv))⟩
              exact mergeFat_treeOk G d' S'.length U hUok trees comps htrees_len
                ((componentsOf_sum_length_le hrem_nd).trans (List.length_filter_le _ _))
                ((componentsOf_length_le hrem_nd).trans (List.length_filter_le _ _))
                htrees_ok
          | succ r ihr =>
            intro U hUnd hUsub
            rw [dfsBranchFat]
            dsimp only
            set rem := S'.filter fun v => !(U.any (· == v))
            have hrem_nd : rem.Nodup := hS'nd.filter _
            have hrem_sub : ∀ v ∈ rem, v ∈ S' ∧ v ∉ U := by
              intro v hv
              have hm := List.mem_filter.mp hv
              simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at hm
              exact ⟨hm.1, fun h => hm.2 v h rfl⟩
            set comps := componentsOf G rem
            set results := comps.map fun C => dfsSolveFat d' G k C
            cases hfind : results.find? Sum.isRight with
            | some res =>
              cases res with
              | inl _ =>
                have := List.find?_some hfind; simp [Sum.isRight] at this
              | inr obs =>
                have hmem_res := List.mem_of_find?_eq_some hfind
                obtain ⟨C, hC, hCeq⟩ := List.mem_map.mp hmem_res
                have hCsub : ∀ v ∈ C, v ∈ S' ∧ v ∉ U := fun v hv =>
                  hrem_sub v ((mem_componentsOf_sublist hC).subset hv)
                have hClen : C.length ≤ G.vertices.length :=
                  ((mem_componentsOf_sublist hC).length_le.trans (List.length_filter_le _ _)).trans
                    (hS'len.trans hSlen)
                have hobs_sub : ∀ v ∈ obs, v ∈ S' ∧ v ∉ U := fun v hv =>
                  hCsub v (((ih G k C (fun x hx => hS'G x (hCsub x hx).1) hClen).2 obs hCeq).1 v hv)
                have hfold_ok : ∀ (vs : List ℕ) (acc : FatElimData ⊕ List ℕ),
                    (∀ v ∈ vs, v ∈ S' ∧ v ∉ U) →
                    (∀ T, acc = Sum.inl T → TreeOkSub G (d' + 1) S'.length T) →
                    (∀ O, acc = Sum.inr O → ∀ v ∈ O, v ∈ S') →
                    let out := vs.foldl (fun acc v =>
                      match acc with
                      | Sum.inl T => Sum.inl T
                      | Sum.inr accObs =>
                        match dfsBranchFat d' G k S' r (v :: U) with
                        | Sum.inl T => Sum.inl T
                        | Sum.inr subObs => Sum.inr (accObs ++ subObs).dedup) acc
                    (∀ T, out = Sum.inl T → TreeOkSub G (d' + 1) S'.length T) ∧
                    (∀ O, out = Sum.inr O → ∀ v ∈ O, v ∈ S') := by
                  intro vs
                  induction vs with
                  | nil => intro acc _ h1 h2; exact ⟨h1, h2⟩
                  | cons v vs' ihv =>
                    intro acc hvs h1 h2
                    simp only [List.foldl_cons]
                    cases acc with
                    | inl T =>
                      exact ihv (Sum.inl T) (fun x hx => hvs x (List.mem_cons_of_mem v hx))
                        (fun T' h => (Sum.inl.inj h) ▸ h1 T rfl) (fun _ h => nomatch h)
                    | inr accObs =>
                      have hv := hvs v List.mem_cons_self
                      have hsub' := ihr (v :: U) (List.nodup_cons.mpr ⟨hv.2, hUnd⟩)
                        (fun x hx => by
                          rcases List.mem_cons.mp hx with rfl | hxU
                          · exact hv.1
                          · exact hUsub x hxU)
                      cases hcall : dfsBranchFat d' G k S' r (v :: U) with
                      | inl T =>
                        exact ihv (Sum.inl T) (fun x hx => hvs x (List.mem_cons_of_mem v hx))
                          (fun T' h => (Sum.inl.inj h) ▸ hsub'.1 T hcall) (fun _ h => nomatch h)
                      | inr subObs =>
                        refine ihv (Sum.inr (accObs ++ subObs).dedup)
                          (fun x hx => hvs x (List.mem_cons_of_mem v hx))
                          (fun _ h => nomatch h) (fun O hO x hx => ?_)
                        rcases Sum.inr.inj hO with rfl
                        rcases List.mem_append.mp (List.mem_dedup.mp hx) with hx1 | hx2
                        · exact h2 accObs rfl x hx1
                        · exact hsub'.2 subObs hcall x hx2
                exact hfold_ok obs (Sum.inr obs) hobs_sub (fun _ h => nomatch h)
                  (fun O hO v hv => by rcases Sum.inr.inj hO with rfl; exact (hobs_sub v hv).1)
            | none =>
              refine ⟨fun T hT => ?_, fun _ h => nomatch h⟩
              rcases Sum.inl.inj hT with rfl
              have hall_left : ∀ C ∈ comps, ∃ T', dfsSolveFat d' G k C = Sum.inl T' := by
                intro C hC
                cases hres : dfsSolveFat d' G k C with
                | inl T' => exact ⟨T', rfl⟩
                | inr obs =>
                  have hno := List.find?_eq_none.mp hfind (Sum.inr obs)
                    (List.mem_map.mpr ⟨C, hC, hres⟩)
                  simp [Sum.isRight] at hno
              set trees := results.filterMap fun r =>
                match r with | Sum.inl T => some T | _ => none
              have htrees_len : trees.length = comps.length := by
                have hgen : ∀ L : List (List ℕ),
                    (∀ C ∈ L, ∃ T', dfsSolveFat d' G k C = Sum.inl T') →
                    ((L.map fun C => dfsSolveFat d' G k C).filterMap fun r =>
                      match r with | Sum.inl T => some T | _ => none).length = L.length := by
                  intro L hL
                  induction L with
                  | nil => rfl
                  | cons C rest ihL =>
                    obtain ⟨T', hT'⟩ := hL C List.mem_cons_self
                    simp only [List.map_cons, hT', List.filterMap_cons, List.length_cons]
                    exact congrArg Nat.succ (ihL fun X hX => hL X (List.mem_cons_of_mem C hX))
                exact hgen comps hall_left
              have htrees_ok : ∀ i (hi : i < trees.length),
                  TreeOkSub G d' (comps.getD i []).length trees[i] := by
                have hgen : ∀ (L : List (List ℕ)),
                    (∀ C ∈ L, ∃ T', dfsSolveFat d' G k C = Sum.inl T') →
                    (∀ C ∈ L, ∀ v ∈ C, v ∈ G.vertices) →
                    (∀ C ∈ L, C.length ≤ G.vertices.length) →
                    ∀ i (hi : i < ((L.map fun C => dfsSolveFat d' G k C).filterMap fun r =>
                      match r with | Sum.inl T => some T | _ => none).length),
                      TreeOkSub G d' (L.getD i []).length
                        (((L.map fun C => dfsSolveFat d' G k C).filterMap fun r =>
                          match r with | Sum.inl T => some T | _ => none)[i]) := by
                  intro L
                  induction L with
                  | nil => intro _ _ _ i hi; simp at hi
                  | cons C rest ihL =>
                    intro hL hsub hlen i hi
                    obtain ⟨T', hT'⟩ := hL C List.mem_cons_self
                    cases i with
                    | zero =>
                      simp only [List.map_cons, hT', List.filterMap_cons,
                        List.getElem_cons_zero, List.getD_cons_zero]
                      exact (ih G k C (hsub C List.mem_cons_self)
                        (hlen C List.mem_cons_self)).1 T' hT'
                    | succ i =>
                      simp only [List.map_cons, hT', List.filterMap_cons,
                        List.getElem_cons_succ, List.getD_cons_succ]
                      exact ihL (fun X hX => hL X (List.mem_cons_of_mem C hX))
                        (fun X hX => hsub X (List.mem_cons_of_mem C hX))
                        (fun X hX => hlen X (List.mem_cons_of_mem C hX)) i (by
                          simp only [List.map_cons, hT', List.filterMap_cons,
                            List.length_cons] at hi; omega)
                exact hgen comps hall_left
                  (fun C hC v hv => hS'G v (hrem_sub v ((mem_componentsOf_sublist hC).subset hv)).1)
                  (fun C hC =>
                    ((mem_componentsOf_sublist hC).length_le.trans
                      (List.length_filter_le _ _)).trans (hS'len.trans hSlen))
              have hUok : ListOk G G.vertices.length U :=
                ⟨(nodup_length_le_of_subset hUnd hUsub).trans (hS'len.trans hSlen),
                  fun v hv => Or.inl (hS'G v (hUsub v hv))⟩
              exact mergeFat_treeOk G d' S'.length U hUok trees comps htrees_len
                ((componentsOf_sum_length_le hrem_nd).trans (List.length_filter_le _ _))
                ((componentsOf_length_le hrem_nd).trans (List.length_filter_le _ _))
                htrees_ok
        obtain ⟨hbr_inl, hbr_inr⟩ := hbr k [] List.nodup_nil (fun _ h => nomatch h)
        cases hres : dfsBranchFat d' G k S' k [] with
        | inl T =>
          refine ⟨fun T' hT' => ?_, fun _ h => nomatch h⟩
          rcases Sum.inl.inj hT' with rfl
          obtain ⟨h1, h2⟩ := hbr_inl T hres
          exact ⟨h1.trans (by nlinarith), h2⟩
        | inr obsVerts =>
          refine ⟨(fun _ h => nomatch h), fun O hO => ?_⟩
          rcases Sum.inr.inj hO with rfl
          have hobs_sub := hbr_inr obsVerts hres
          have hpath_in : ∀ t v, v ∈ S' → ∀ x ∈ bfsPath bfs.1 t v, x ∈ S' := by
            intro t
            induction t with
            | zero => intro v hv x hx; rw [List.mem_singleton.mp hx]; exact hv
            | succ t iht =>
              intro v hv x hx
              dsimp only [bfsPath_zero, bfsPath_succ] at hx
              split_ifs at hx
              · rw [List.mem_singleton.mp hx]; exact hv
              · rcases List.mem_cons.mp hx with rfl | hx'
                · exact hv
                · have hpS' : bfsParent bfs.1 v ∈ S' := by
                    dsimp only [bfsParent_eq]
                    cases hf : bfs.1.find? fun q => q.1 == v with
                    | none => exact hv
                    | some q => exact (hbfs_in_S' q (List.mem_of_find?_eq_some hf)).2
                  exact iht _ hpS' x hx'
          refine ⟨fun x hx => ?_, connectToRoot_ok G bfs.1 m obsVerts hbfs.2.1
              (fun w hw => Or.inl (hS'G w (hobs_sub w hw)))⟩
          rw [connectToRoot_eq, List.mem_dedup, List.mem_flatMap] at hx
          obtain ⟨w, hw, hxP⟩ := hx
          exact hS'sub x (hpath_in m w (hobs_sub w hw) x hxP)

/-! ### Part 3: Stack-machine simulation (`sim_solve` and `sim_branch`) -/

public lemma iterate_comp_ok {α : Type*} (f : α → α) {P : α → Prop} {x y z : α} {t₁ t₂ : ℕ}
    (h1 : f^[t₁] x = y ∧ ∀ n ≤ t₁, P (f^[n] x))
    (h2 : f^[t₂] y = z ∧ ∀ n ≤ t₂, P (f^[n] y)) :
    f^[t₁ + t₂] x = z ∧ ∀ n ≤ t₁ + t₂, P (f^[n] x) := by
  refine ⟨by rw [add_comm, Function.iterate_add_apply, h1.1, h2.1], fun n hn => ?_⟩
  by_cases hle : n ≤ t₁
  · exact h1.2 n hle
  · have hsub : n = (n - t₁) + t₁ := by omega
    rw [hsub, Function.iterate_add_apply, h1.1]
    exact h2.2 (n - t₁) (by omega)


end Papers.arxiv_2208_12543
