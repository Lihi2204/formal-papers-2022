module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mayank Singhal, Suman Banerjee,
   "Envy\mbox{-}free Trip Planning in Group Trip Planning Query Problem", arXiv:2207.07836,
   https://arxiv.org/abs/2207.07836. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.Query.FreeM
public import CslibFrontier.Foundations.Analysis.Asymptotics.CostBound
public import Papers.arxiv_2207_07836.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# GNN Query-Based Approximate Approach and Complexity (Section 3.2, Theorem 3)

This module formalizes Section 3.2 (`main.tex:257-280`) of Singhal and Banerjee,
*"Envy-free Trip Planning in Group Trip Planning Query Problem"* (`arXiv:2207.07836`):

* **Distance-table lookup model (`Cslib.FreeM`)**: Following `main.tex:276` (*"between every POIs,
  the shortest path distance has been computed and stored in a matrix. Now, to analyze this
  methodology we need to find out how many table loop ups are required"*), we formalize the
  distance-matrix oracle as `DistQuery V` and implement the GNN query (`gnnQueryM`), NN query
  (`nnQueryM`), and full GNN-based approximate trip planner (`gnnApproxM`) as `Cslib.FreeM`
  programs. The structural query count `Cslib.FreeM.countQueries` is proved to equal
  `b · n_1 + ∑_{j=2}^{k-1} n_j + b · n_k ≤ b · (n_1 + n_k) + n`.
* **Time-and-space execution (`Cslib.Algorithms.Lean.TimeM TimeSpaceCost`)**: `gnnApprox` executes
  the identical sequence of `2` GNN queries and `k - 2` NN queries (`main.tex:258-275`), matching
  `gnnApproxM.eval` identically while tracking elementary operations (`≤ 2 · b · (n_1 + n_k) +
  5 · n + 4`) and streaming auxiliary working space (`≤ 5`, hence `O(1)` uniformly in `k`, `b`,
  and `n`; or `k + 5 = O(1)` for fixed constant `k` when buffering the `k`-element output).
* **Theorem 3 (, `main.tex:278-280`)**: Both exact non-asymptotic bounds and
  asymptotic `Cslib.CostIsBigO` time bound `O(b · (n_1 + n_k) + n)` (`gnnApprox_time_isBigO`) and
  space bound `O(1)` (`gnnApprox_space_isBigO`).

## Main definitions

* `Papers.arxiv_2207_07836.DistQuery`: distance-matrix lookup query functor for `Cslib.FreeM`.
* `Papers.arxiv_2207_07836.gnnQueryM`, `Papers.arxiv_2207_07836.nnQueryM`,
  `Papers.arxiv_2207_07836.gnnApproxM`: structural query programs in `Cslib.FreeM`.
* `Papers.arxiv_2207_07836.gnnApprox`: time-and-space-tracked GNN approximate planner in
  `TimeM TimeSpaceCost`.
* `Papers.arxiv_2207_07836.FinGNNInstance`: finite nonempty-category GTP instance family for
  `Cslib.CostIsBigO`.

## Main results

* `Papers.arxiv_2207_07836.gnnApproxM_countQueries_eq`,
  `Papers.arxiv_2207_07836.gnnApproxM_countQueries_le`: exact and upper-bounded distance-table
  lookup counts.
* `Papers.arxiv_2207_07836.gnnApproxM_spec`: GNN and NN minimality specification matching
  `main.tex:262-274`.
* `Papers.arxiv_2207_07836.ret_gnnApprox_eq_eval`: exact output agreement between `gnnApprox`
  and `gnnApproxM`.
* `Papers.arxiv_2207_07836.gnnApprox_time_le`, `Papers.arxiv_2207_07836.gnnApprox_space_le`:
  exact non-asymptotic bounds.
* `Papers.arxiv_2207_07836.gnnApprox_time_isBigO`,
  `Papers.arxiv_2207_07836.gnnApprox_space_isBigO`: Theorem 3 (`Th:3`).
-/

public section

namespace Papers.arxiv_2207_07836

open Asymptotics Cslib Cslib.Algorithms.Lean Cslib.FreeM Filter

universe u

/-- Extract a nonempty list `(head, tail)` from a nonempty `Finset V`. -/
private noncomputable def finsetHeadTail {V : Type u} {s : Finset V} (hs : s.Nonempty) :
    { p : V × List V // p.1 :: p.2 = s.toList } :=
  match h : s.toList with
  | [] => absurd (Finset.toList_eq_nil.mp h) hs.ne_empty
  | c₀ :: cs => ⟨(c₀, cs), rfl⟩

/-! ### Structural Distance-Table Lookup Model (`Cslib.FreeM`) -/

/-- Distance-matrix lookup query between two vertices of a road network (`main.tex:276`). -/
inductive DistQuery (V : Type) : Type → Type where
  /-- Look up the precomputed shortest-path distance `DIST[u, v]`. -/
  | dist (u v : V) : DistQuery V ℝ

/-- Issue a single distance-table lookup query in `Cslib.FreeM`. -/
def askDist {V : Type} (u v : V) : FreeM (DistQuery V) ℝ :=
  FreeM.lift (.dist u v)

/-- The road-network distance-table oracle answering each `DistQuery.dist u v` with
`shortestPathDist G u v`. -/
noncomputable def distOracle {V : Type} (G : RoadNetwork V) :
    {ι : Type} → DistQuery V ι → ι
  | _, .dist u v => shortestPathDist G u v

section QueryAlgorithms

variable {V : Type}

/-- Sum the distances from every target in `targets` to a candidate POI `v` via `FreeM` queries. -/
def sumDistToTargetsM (v : V) : List V → FreeM (DistQuery V) ℝ
  | [] => pure 0
  | t :: ts => do
    let d ← askDist t v
    let s ← sumDistToTargetsM v ts
    pure (d + s)

theorem eval_sumDistToTargetsM (G : RoadNetwork V) (v : V) (targets : List V) :
    (sumDistToTargetsM v targets).eval (distOracle G) =
      (targets.map fun t ↦ shortestPathDist G t v).sum := by
  induction targets with
  | nil => simp [sumDistToTargetsM]
  | cons t ts ih =>
    simp only [sumDistToTargetsM, askDist, eval_bind, eval_lift, eval_pure, ih, distOracle,
      List.map_cons, List.sum_cons]

theorem countQueries_sumDistToTargetsM (oracle : {ι : Type} → DistQuery V ι → ι)
    (v : V) (targets : List V) :
    (sumDistToTargetsM v targets).countQueries oracle = targets.length := by
  induction targets with
  | nil => simp [sumDistToTargetsM]
  | cons t ts ih =>
    simp only [sumDistToTargetsM, askDist, countQueries_bind, countQueries_lift,
      countQueries_pure, ih, List.length_cons]
    omega

private noncomputable def gnnScanM (targets : List V) :
    List V → V → ℝ → FreeM (DistQuery V) V
  | [], bestV, _ => pure bestV
  | v :: vs, bestV, bestD => by
    classical
    exact do
      let d ← sumDistToTargetsM v targets
      if d < bestD then gnnScanM targets vs v d else gnnScanM targets vs bestV bestD

private theorem eval_gnnScanM_spec (G : RoadNetwork V) (targets : List V)
    (vs : List V) (bestV : V) (bestD : ℝ)
    (hbestD : bestD = (targets.map fun t ↦ shortestPathDist G t bestV).sum) :
    let res := (gnnScanM targets vs bestV bestD).eval (distOracle G)
    (res = bestV ∨ res ∈ vs) ∧
    (targets.map fun t ↦ shortestPathDist G t res).sum ≤ bestD ∧
    ∀ v ∈ vs, (targets.map fun t ↦ shortestPathDist G t res).sum ≤
      (targets.map fun t ↦ shortestPathDist G t v).sum := by
  classical
  induction vs generalizing bestV bestD with
  | nil =>
    dsimp only
    rw [gnnScanM, eval_pure]
    exact ⟨Or.inl rfl, hbestD.symm.le, fun _ h ↦ by cases h⟩
  | cons v vs ih =>
    simp only [gnnScanM, eval_bind, eval_sumDistToTargetsM]
    set dv := (targets.map fun t ↦ shortestPathDist G t v).sum
    by_cases hlt : dv < bestD
    · simp only [hlt, ↓reduceIte]
      obtain ⟨hmem, hle_dv, hle_vs⟩ := ih v dv rfl
      refine ⟨?_, hle_dv.trans hlt.le, ?_⟩
      · rcases hmem with heq | hm
        · exact Or.inr (by rw [heq]; exact List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem v hm)
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hm
        · exact hle_dv
        · exact hle_vs w hm
    · simp only [hlt, ↓reduceIte]
      obtain ⟨hmem, hle_best, hle_vs⟩ := ih bestV bestD hbestD
      refine ⟨?_, hle_best, ?_⟩
      · rcases hmem with heq | hm
        · exact Or.inl heq
        · exact Or.inr (List.mem_cons_of_mem v hm)
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hm
        · exact hle_best.trans (not_lt.mp hlt)
        · exact hle_vs w hm

private theorem countQueries_gnnScanM (oracle : {ι : Type} → DistQuery V ι → ι)
    (targets : List V) (vs : List V) (bestV : V) (bestD : ℝ) :
    (gnnScanM targets vs bestV bestD).countQueries oracle = targets.length * vs.length := by
  classical
  induction vs generalizing bestV bestD with
  | nil => simp [gnnScanM]
  | cons v vs ih =>
    simp only [gnnScanM, countQueries_bind, countQueries_sumDistToTargetsM, List.length_cons]
    split_ifs <;> rw [ih] <;> ring

/-- Group Nearest Neighbor (GNN) query in `Cslib.FreeM`: among candidates `c₀ :: cs`, returns a
POI minimizing the aggregate distance `∑ t ∈ targets, dist(t, v)` (`main.tex:258, 262, 274`). -/
noncomputable def gnnQueryM (targets : List V) (c₀ : V) (cs : List V) : FreeM (DistQuery V) V := do
  let d₀ ← sumDistToTargetsM c₀ targets
  gnnScanM targets cs c₀ d₀

/-- Output specification of `gnnQueryM`: returns a member of `c₀ :: cs` minimizing aggregate
distance to `targets`. -/
theorem eval_gnnQueryM_spec (G : RoadNetwork V) (targets : List V) (c₀ : V) (cs : List V) :
    (gnnQueryM targets c₀ cs).eval (distOracle G) ∈ c₀ :: cs ∧
    ∀ v ∈ c₀ :: cs,
      (targets.map fun t ↦ shortestPathDist G t ((gnnQueryM targets c₀ cs).eval (distOracle G))).sum
        ≤ (targets.map fun t ↦ shortestPathDist G t v).sum := by
  unfold gnnQueryM
  simp only [eval_bind, eval_sumDistToTargetsM]
  obtain ⟨hmem, hle0, hle_cs⟩ := eval_gnnScanM_spec G targets cs c₀ _ rfl
  refine ⟨?_, ?_⟩
  · rcases hmem with heq | hm
    · rw [heq]
      exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem c₀ hm
  · intro v hv
    rcases List.mem_cons.mp hv with rfl | hm
    · exact hle0
    · exact hle_cs v hm

/-- Structural lookup count of a GNN query: exactly `|targets| · |candidates|` lookups
(`main.tex:276`). -/
theorem countQueries_gnnQueryM (oracle : {ι : Type} → DistQuery V ι → ι)
    (targets : List V) (c₀ : V) (cs : List V) :
    (gnnQueryM targets c₀ cs).countQueries oracle = targets.length * (c₀ :: cs).length := by
  unfold gnnQueryM
  simp only [countQueries_bind, countQueries_sumDistToTargetsM, countQueries_gnnScanM,
    List.length_cons]
  ring

private noncomputable def nnScanM (anchor : V) :
    List V → V → ℝ → FreeM (DistQuery V) V
  | [], bestV, _ => pure bestV
  | v :: vs, bestV, bestD => by
    classical
    exact do
      let d ← askDist anchor v
      if d < bestD then nnScanM anchor vs v d else nnScanM anchor vs bestV bestD

private theorem eval_nnScanM_spec (G : RoadNetwork V) (anchor : V)
    (vs : List V) (bestV : V) (bestD : ℝ)
    (hbestD : bestD = shortestPathDist G anchor bestV) :
    let res := (nnScanM anchor vs bestV bestD).eval (distOracle G)
    (res = bestV ∨ res ∈ vs) ∧
    shortestPathDist G anchor res ≤ bestD ∧
    ∀ v ∈ vs, shortestPathDist G anchor res ≤ shortestPathDist G anchor v := by
  classical
  induction vs generalizing bestV bestD with
  | nil =>
    dsimp only
    rw [nnScanM, eval_pure]
    exact ⟨Or.inl rfl, hbestD.symm.le, fun _ h ↦ by cases h⟩
  | cons v vs ih =>
    simp only [nnScanM, askDist, eval_bind, eval_lift, distOracle]
    by_cases hlt : shortestPathDist G anchor v < bestD
    · simp only [hlt, ↓reduceIte]
      obtain ⟨hmem, hle_v, hle_vs⟩ := ih v (shortestPathDist G anchor v) rfl
      refine ⟨?_, hle_v.trans hlt.le, ?_⟩
      · rcases hmem with heq | hm
        · exact Or.inr (by rw [heq]; exact List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem v hm)
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hm
        · exact hle_v
        · exact hle_vs w hm
    · simp only [hlt, ↓reduceIte]
      obtain ⟨hmem, hle_best, hle_vs⟩ := ih bestV bestD hbestD
      refine ⟨?_, hle_best, ?_⟩
      · rcases hmem with heq | hm
        · exact Or.inl heq
        · exact Or.inr (List.mem_cons_of_mem v hm)
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hm
        · exact hle_best.trans (not_lt.mp hlt)
        · exact hle_vs w hm

private theorem countQueries_nnScanM (oracle : {ι : Type} → DistQuery V ι → ι)
    (anchor : V) (vs : List V) (bestV : V) (bestD : ℝ) :
    (nnScanM anchor vs bestV bestD).countQueries oracle = vs.length := by
  classical
  induction vs generalizing bestV bestD with
  | nil => simp [nnScanM]
  | cons v vs ih =>
    simp only [nnScanM, askDist, countQueries_bind, countQueries_lift, List.length_cons]
    split_ifs <;> rw [ih] <;> omega

/-- Nearest Neighbor (NN) query in `Cslib.FreeM`: among candidates `c₀ :: cs`, returns a POI
minimizing `dist(anchor, v)` (`main.tex:258, 264-272`). -/
noncomputable def nnQueryM (anchor : V) (c₀ : V) (cs : List V) : FreeM (DistQuery V) V := do
  let d₀ ← askDist anchor c₀
  nnScanM anchor cs c₀ d₀

/-- Output specification of `nnQueryM`: returns a member of `c₀ :: cs` minimizing distance from
`anchor`. -/
theorem eval_nnQueryM_spec (G : RoadNetwork V) (anchor : V) (c₀ : V) (cs : List V) :
    (nnQueryM anchor c₀ cs).eval (distOracle G) ∈ c₀ :: cs ∧
    ∀ v ∈ c₀ :: cs,
      shortestPathDist G anchor ((nnQueryM anchor c₀ cs).eval (distOracle G)) ≤
        shortestPathDist G anchor v := by
  unfold nnQueryM
  simp only [askDist, eval_bind, eval_lift, distOracle]
  obtain ⟨hmem, hle0, hle_cs⟩ := eval_nnScanM_spec G anchor cs c₀ _ rfl
  refine ⟨?_, ?_⟩
  · rcases hmem with heq | hm
    · rw [heq]
      exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem c₀ hm
  · intro v hv
    rcases List.mem_cons.mp hv with rfl | hm
    · exact hle0
    · exact hle_cs v hm

/-- Structural lookup count of an NN query: exactly `|candidates|` lookups (`main.tex:276`). -/
theorem countQueries_nnQueryM (oracle : {ι : Type} → DistQuery V ι → ι)
    (anchor : V) (c₀ : V) (cs : List V) :
    (nnQueryM anchor c₀ cs).countQueries oracle = (c₀ :: cs).length := by
  unfold nnQueryM
  simp only [askDist, countQueries_bind, countQueries_lift, countQueries_nnScanM, List.length_cons]
  omega

private noncomputable def nnChainM {k : ℕ} (cats : Fin k → Finset V)
    (hne : ∀ i : Fin k, (cats i).Nonempty) :
    (m : ℕ) → (hm : m < k) → V → FreeM (DistQuery V) (Fin (m + 1) → V)
  | 0, _, v0 => pure fun _ ↦ v0
  | m + 1, hm, v0 => do
    let prev ← nnChainM cats hne m (by omega) v0
    let ht := finsetHeadTail (hne ⟨m + 1, hm⟩)
    let vm ← nnQueryM (prev ⟨m, Nat.lt_succ_self m⟩) ht.1.1 ht.1.2
    pure (Fin.snoc (α := fun _ ↦ V) prev vm)

private theorem countQueries_nnChainM (oracle : {ι : Type} → DistQuery V ι → ι)
    {k : ℕ} (cats : Fin k → Finset V) (hne : ∀ i : Fin k, (cats i).Nonempty) :
    ∀ (m : ℕ) (hm : m < k) (v0 : V),
      (nnChainM cats hne m hm v0).countQueries oracle =
        ∑ j : Fin m, (cats ⟨j.1 + 1, by omega⟩).card
  | 0, _, _ => by simp [nnChainM]
  | m + 1, hm, v0 => by
    simp only [nnChainM, countQueries_bind, countQueries_pure, Nat.add_zero,
      countQueries_nnChainM oracle cats hne m (by omega) v0, countQueries_nnQueryM]
    have hlen : ((finsetHeadTail (hne ⟨m + 1, hm⟩)).1.1 ::
        (finsetHeadTail (hne ⟨m + 1, hm⟩)).1.2).length = (cats ⟨m + 1, hm⟩).card := by
      rw [(finsetHeadTail (hne ⟨m + 1, hm⟩)).2, Finset.length_toList]
    rw [hlen, Fin.sum_univ_castSucc]
    rfl

private theorem eval_nnChainM_spec (G : RoadNetwork V)
    {k : ℕ} (cats : Fin k → Finset V) (hne : ∀ i : Fin k, (cats i).Nonempty) :
    ∀ (m : ℕ) (hm : m < k) (v0 : V),
      let f := (nnChainM cats hne m hm v0).eval (distOracle G)
      f ⟨0, Nat.zero_lt_succ m⟩ = v0 ∧
      (∀ (j : Fin m),
        f ⟨j.1 + 1, by omega⟩ ∈ cats ⟨j.1 + 1, by omega⟩ ∧
        ∀ v ∈ cats ⟨j.1 + 1, by omega⟩,
          shortestPathDist G (f ⟨j.1, by omega⟩) (f ⟨j.1 + 1, by omega⟩) ≤
            shortestPathDist G (f ⟨j.1, by omega⟩) v)
  | 0, _, v0 => by
    dsimp only
    rw [nnChainM, eval_pure]
    exact ⟨rfl, fun j ↦ j.elim0⟩
  | m + 1, hm, v0 => by
    dsimp only
    rw [nnChainM, eval_bind]
    simp only [eval_bind, eval_pure]
    have hih := eval_nnChainM_spec G cats hne m (by omega) v0
    set prev := (nnChainM cats hne m (by omega) v0).eval (distOracle G)
    set ht := finsetHeadTail (hne ⟨m + 1, hm⟩)
    set vm := (nnQueryM (prev ⟨m, Nat.lt_succ_self m⟩) ht.1.1 ht.1.2).eval (distOracle G)
    have hvm_spec := eval_nnQueryM_spec G (prev ⟨m, Nat.lt_succ_self m⟩) ht.1.1 ht.1.2
    have hmem_iff : ∀ v : V, v ∈ ht.1.1 :: ht.1.2 ↔ v ∈ cats ⟨m + 1, hm⟩ := by
      intro v
      rw [ht.2, Finset.mem_toList]
    refine ⟨?_, ?_⟩
    · have h0 : (⟨0, Nat.zero_lt_succ (m + 1)⟩ : Fin (m + 2)) =
          Fin.castSucc ⟨0, Nat.zero_lt_succ m⟩ := rfl
      rw [h0, Fin.snoc_castSucc]
      exact hih.1
    · intro j
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ j.2) with hlt | heq
      · have hj1 : (⟨j.1 + 1, by omega⟩ : Fin (m + 2)) =
            Fin.castSucc ⟨j.1 + 1, by omega⟩ := rfl
        have hj0 : (⟨j.1, by omega⟩ : Fin (m + 2)) =
            Fin.castSucc ⟨j.1, by omega⟩ := rfl
        rw [hj1, hj0, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hih.2 ⟨j.1, hlt⟩
      · have hj_last : (⟨j.1 + 1, by omega⟩ : Fin (m + 2)) = Fin.last (m + 1) := by
          ext; simp [heq]
        have hj_prev : (⟨j.1, by omega⟩ : Fin (m + 2)) =
            Fin.castSucc ⟨m, Nat.lt_succ_self m⟩ := by
          ext; simp [heq]
        have hcat_eq : (⟨j.1 + 1, by omega⟩ : Fin k) = ⟨m + 1, hm⟩ := by
          ext; simp [heq]
        rw [hj_last, hj_prev, Fin.snoc_last, Fin.snoc_castSucc, hcat_eq]
        exact ⟨(hmem_iff vm).mp hvm_spec.1, fun v hv ↦ hvm_spec.2 v ((hmem_iff v).mpr hv)⟩

/-- Full GNN Query-Based Approach (`main.tex:258-275`) as a `Cslib.FreeM (DistQuery V)` program
for `k ≥ 2` nonempty categories: performs `2` GNN queries (categories `1` and `k`) and `k - 2`
NN queries (categories `2, …, k - 1`). -/
noncomputable def gnnApproxM {k b : ℕ} (I : GTPInstance V k b) (hk : 2 ≤ k)
    (hne : ∀ i : Fin k, (I.categories i).Nonempty) : FreeM (DistQuery V) (Fin k → V) := do
  let ht₀ := finsetHeadTail (hne ⟨0, by omega⟩)
  let v₁ ← gnnQueryM (List.ofFn I.sources) ht₀.1.1 ht₀.1.2
  let prefixPois ← nnChainM I.categories hne (k - 2) (by omega) v₁
  let htk := finsetHeadTail (hne ⟨k - 1, by omega⟩)
  let vk ← gnnQueryM (List.ofFn I.destinations) htk.1.1 htk.1.2
  pure fun i ↦
    if hi : i.1 < k - 1 then prefixPois ⟨i.1, by omega⟩ else vk

/-- Exact distance-table lookup count of the GNN Query-Based Approach (`main.tex:276`):
`b · n_1 + ∑_{j=2}^{k-1} n_j + b · n_k`. -/
theorem gnnApproxM_countQueries_eq {k b : ℕ} (I : GTPInstance V k b) (hk : 2 ≤ k)
    (hne : ∀ i : Fin k, (I.categories i).Nonempty)
    (oracle : {ι : Type} → DistQuery V ι → ι) :
    (gnnApproxM I hk hne).countQueries oracle =
      b * (I.categories ⟨0, by omega⟩).card +
      (∑ j : Fin (k - 2), (I.categories ⟨j.1 + 1, by omega⟩).card) +
      b * (I.categories ⟨k - 1, by omega⟩).card := by
  unfold gnnApproxM
  simp only [countQueries_bind, countQueries_pure, Nat.add_zero, countQueries_gnnQueryM,
    countQueries_nnChainM, List.length_ofFn]
  have hlen₀ : ((finsetHeadTail (hne ⟨0, by omega⟩)).1.1 ::
      (finsetHeadTail (hne ⟨0, by omega⟩)).1.2).length = (I.categories ⟨0, by omega⟩).card := by
    rw [(finsetHeadTail (hne ⟨0, by omega⟩)).2, Finset.length_toList]
  have hlenk : ((finsetHeadTail (hne ⟨k - 1, by omega⟩)).1.1 ::
      (finsetHeadTail (hne ⟨k - 1, by omega⟩)).1.2).length =
      (I.categories ⟨k - 1, by omega⟩).card := by
    rw [(finsetHeadTail (hne ⟨k - 1, by omega⟩)).2, Finset.length_toList]
  rw [hlen₀, hlenk]
  omega

/-- Upper bound on the structural distance-table lookup count of `gnnApproxM` (`main.tex:276`):
`≤ b · (n_1 + n_k) + n`. -/
theorem gnnApproxM_countQueries_le [Fintype V] {k b : ℕ} (I : GTPInstance V k b) (hk : 2 ≤ k)
    (hne : ∀ i : Fin k, (I.categories i).Nonempty)
    (oracle : {ι : Type} → DistQuery V ι → ι) :
    (gnnApproxM I hk hne).countQueries oracle ≤
      b * ((I.categories ⟨0, by omega⟩).card + (I.categories ⟨k - 1, by omega⟩).card) +
        Fintype.card V := by
  rw [gnnApproxM_countQueries_eq]
  have hmid : ∑ j : Fin (k - 2), (I.categories ⟨j.1 + 1, by omega⟩).card ≤
      ∑ i : Fin k, (I.categories i).card := by
    let emb : Fin (k - 2) ↪ Fin k :=
      ⟨fun j ↦ ⟨j.1 + 1, by omega⟩, fun a b h ↦ Fin.ext (by
        have := congrArg Fin.val h; dsimp at this; omega)⟩
    have hsum : ∑ j : Fin (k - 2), (I.categories ⟨j.1 + 1, by omega⟩).card =
        ∑ i ∈ Finset.univ.map emb, (I.categories i).card :=
      (Finset.sum_map Finset.univ emb (fun i ↦ (I.categories i).card)).symm
    rw [hsum]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  have hle_n : ∑ i : Fin k, (I.categories i).card ≤ Fintype.card V := I.sum_card_categories_le
  have hdistrib : b * ((I.categories ⟨0, by omega⟩).card + (I.categories ⟨k - 1, by omega⟩).card) =
      b * (I.categories ⟨0, by omega⟩).card + b * (I.categories ⟨k - 1, by omega⟩).card :=
    Nat.mul_add _ _ _
  omega

/-- Complete output specification of `gnnApproxM` matching the equations in `main.tex:262-274`:
`v''_1 = GNN(U_S, V_1)`, `v''_j = NN(v''_{j-1}, V_j)` for `2 ≤ j ≤ k - 1`, and
`v''_k = GNN(U_D, V_k)`. -/
theorem gnnApproxM_spec {k b : ℕ} (I : GTPInstance V k b) (hk : 2 ≤ k)
    (hne : ∀ i : Fin k, (I.categories i).Nonempty) :
    (gnnApproxM I hk hne).eval (distOracle I.roadNetwork) ∈ I.poiCombinations ∧
    (∀ v ∈ I.categories ⟨0, by omega⟩,
      ∑ u : Fin b,
        shortestPathDist I.roadNetwork (I.sources u)
          ((gnnApproxM I hk hne).eval (distOracle I.roadNetwork) ⟨0, by omega⟩) ≤
        ∑ u : Fin b, shortestPathDist I.roadNetwork (I.sources u) v) ∧
    (∀ (j : Fin (k - 2)) (v : V), v ∈ I.categories ⟨j.1 + 1, by omega⟩ →
      shortestPathDist I.roadNetwork
          ((gnnApproxM I hk hne).eval (distOracle I.roadNetwork) ⟨j.1, by omega⟩)
          ((gnnApproxM I hk hne).eval (distOracle I.roadNetwork) ⟨j.1 + 1, by omega⟩) ≤
        shortestPathDist I.roadNetwork
          ((gnnApproxM I hk hne).eval (distOracle I.roadNetwork) ⟨j.1, by omega⟩) v) ∧
    (∀ v ∈ I.categories ⟨k - 1, by omega⟩,
      ∑ u : Fin b,
        shortestPathDist I.roadNetwork
          ((gnnApproxM I hk hne).eval (distOracle I.roadNetwork) ⟨k - 1, by omega⟩)
          (I.destinations u) ≤
        ∑ u : Fin b, shortestPathDist I.roadNetwork v (I.destinations u)) := by
  set ht₀ := finsetHeadTail (hne ⟨0, by omega⟩)
  set htk := finsetHeadTail (hne ⟨k - 1, by omega⟩)
  set v₁ := (gnnQueryM (List.ofFn I.sources) ht₀.1.1 ht₀.1.2).eval (distOracle I.roadNetwork)
  set pref := (nnChainM I.categories hne (k - 2) (by omega) v₁).eval (distOracle I.roadNetwork)
  set vk := (gnnQueryM (List.ofFn I.destinations) htk.1.1 htk.1.2).eval (distOracle I.roadNetwork)
  have hv₁_spec := eval_gnnQueryM_spec I.roadNetwork (List.ofFn I.sources) ht₀.1.1 ht₀.1.2
  have hpref_spec := eval_nnChainM_spec I.roadNetwork I.categories hne (k - 2) (by omega) v₁
  have hvk_spec := eval_gnnQueryM_spec I.roadNetwork (List.ofFn I.destinations) htk.1.1 htk.1.2
  have hmem₀ : ∀ v, v ∈ ht₀.1.1 :: ht₀.1.2 ↔ v ∈ I.categories ⟨0, by omega⟩ := fun v ↦ by
    rw [ht₀.2, Finset.mem_toList]
  have hmemk : ∀ v, v ∈ htk.1.1 :: htk.1.2 ↔ v ∈ I.categories ⟨k - 1, by omega⟩ := fun v ↦ by
    rw [htk.2, Finset.mem_toList]
  have hρ_eq : (gnnApproxM I hk hne).eval (distOracle I.roadNetwork) =
      fun i : Fin k ↦ if hi : i.1 < k - 1 then pref ⟨i.1, by omega⟩ else vk := by
    unfold gnnApproxM
    simp only [eval_bind, eval_pure]
    rfl
  rw [hρ_eq]
  have hsum_ofFn : ∀ (f : Fin b → V) (w : V),
      ((List.ofFn f).map fun t ↦ shortestPathDist I.roadNetwork t w).sum =
        ∑ u : Fin b, shortestPathDist I.roadNetwork (f u) w := by
    intro f w
    rw [List.ofFn_eq_map, List.map_map, ← Fin.sum_univ_def]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [I.mem_poiCombinations]
    rintro ⟨val, hval⟩
    by_cases hi : val < k - 1
    · simp only [hi, ↓reduceDIte]
      rcases Nat.eq_zero_or_pos val with rfl | hipos
      · have hpref0 : pref ⟨0, by omega⟩ = v₁ := hpref_spec.1
        rw [hpref0]
        exact (hmem₀ v₁).mp hv₁_spec.1
      · obtain ⟨m, rfl⟩ : ∃ m, val = m + 1 := ⟨val - 1, by omega⟩
        exact (hpref_spec.2 ⟨m, by omega⟩).1
    · simp only [hi, ↓reduceDIte]
      have hcat : (⟨val, hval⟩ : Fin k) = ⟨k - 1, by omega⟩ := Fin.ext (by simp; omega)
      rw [hcat]
      exact (hmemk vk).mp hvk_spec.1
  · intro v hv
    have h0lt : (0 : ℕ) < k - 1 := by omega
    simp only [h0lt, ↓reduceDIte]
    have hpref0 : pref ⟨0, by omega⟩ = v₁ := hpref_spec.1
    rw [hpref0, ← hsum_ofFn I.sources v₁, ← hsum_ofFn I.sources v]
    exact hv₁_spec.2 v ((hmem₀ v).mpr hv)
  · intro j v hv
    have hj0 : j.1 < k - 1 := by omega
    have hj1 : j.1 + 1 < k - 1 := by omega
    simp only [hj0, hj1, ↓reduceDIte]
    exact (hpref_spec.2 j).2 v hv
  · intro v hv
    have hnotlt : ¬ (k - 1) < k - 1 := Nat.lt_irrefl _
    simp only [hnotlt, ↓reduceDIte]
    have hcomm : ∀ w : V,
        ∑ u : Fin b, shortestPathDist I.roadNetwork w (I.destinations u) =
          ∑ u : Fin b, shortestPathDist I.roadNetwork (I.destinations u) w := by
      intro w
      refine Finset.sum_congr rfl fun u _ ↦ shortestPathDist_comm I.roadNetwork w (I.destinations u)
    rw [hcomm vk, hcomm v, ← hsum_ofFn I.destinations vk, ← hsum_ofFn I.destinations v]
    exact hvk_spec.2 v ((hmemk v).mpr hv)

end QueryAlgorithms

/-! ### Time-and-Space Execution (`TimeM TimeSpaceCost`) and Theorem 3 -/

section TimedGNN

variable {V : Type u}

private noncomputable def sumDistTimed (G : RoadNetwork V) (v : V) :
    List V → ℝ → TimeM TimeSpaceCost ℝ
  | [], acc => pure acc
  | t :: ts, acc => do
    TimeSpaceCost.step 2 2
    sumDistTimed G v ts (acc + shortestPathDist G t v)

private theorem ret_sumDistTimed (G : RoadNetwork V) (v : V) (ts : List V) (acc : ℝ) :
    (sumDistTimed G v ts acc).ret = acc + (ts.map fun t ↦ shortestPathDist G t v).sum := by
  induction ts generalizing acc with
  | nil => simp [sumDistTimed]
  | cons t ts ih =>
    simp only [sumDistTimed, TimeM.ret_bind, ih, List.map_cons, List.sum_cons, add_assoc]

private theorem time_sumDistTimed (G : RoadNetwork V) (v : V) (ts : List V) (acc : ℝ) :
    (sumDistTimed G v ts acc).time.time = 2 * ts.length := by
  induction ts generalizing acc with
  | nil => simp [sumDistTimed]
  | cons t ts ih =>
    simp only [sumDistTimed, TimeM.time_bind, TimeSpaceCost.add_time, TimeSpaceCost.time_step, ih,
      List.length_cons]
    omega

private theorem peakSpace_sumDistTimed (G : RoadNetwork V) (v : V) (ts : List V) (acc : ℝ) :
    (sumDistTimed G v ts acc).time.peakSpace ≤ 2 := by
  induction ts generalizing acc with
  | nil => simp [sumDistTimed]
  | cons t ts ih =>
    simp only [sumDistTimed, TimeM.time_bind, TimeSpaceCost.add_peakSpace,
      TimeSpaceCost.peakSpace_step, max_le_iff]
    exact ⟨le_rfl, ih _⟩

private noncomputable def gnnScanTimed (G : RoadNetwork V) (targets : List V) :
    List V → V → ℝ → TimeM TimeSpaceCost V
  | [], bestV, _ => pure bestV
  | v :: vs, bestV, bestD => by
    classical
    exact TimeSpaceCost.bindU (TimeSpaceCost.withSpace 2 (sumDistTimed G v targets 0)) fun d ↦
      TimeSpaceCost.bindU (TimeSpaceCost.step 2 4) fun _ ↦
        if d < bestD then gnnScanTimed G targets vs v d else gnnScanTimed G targets vs bestV bestD

private theorem ret_gnnScanTimed_eq_eval {V : Type} (G : RoadNetwork V) (targets : List V)
    (vs : List V) (bestV : V) (bestD : ℝ) :
    (gnnScanTimed G targets vs bestV bestD).ret =
      (gnnScanM targets vs bestV bestD).eval (distOracle G) := by
  classical
  induction vs generalizing bestV bestD with
  | nil => simp [gnnScanTimed, gnnScanM]
  | cons v vs ih =>
    simp only [gnnScanTimed, gnnScanM, TimeSpaceCost.ret_bindU, TimeSpaceCost.ret_withSpace,
      ret_sumDistTimed, zero_add, eval_bind, eval_sumDistToTargetsM]
    split_ifs <;> exact ih _ _

private theorem time_gnnScanTimed (G : RoadNetwork V) (targets : List V)
    (vs : List V) (bestV : V) (bestD : ℝ) :
    (gnnScanTimed G targets vs bestV bestD).time.time = (2 * targets.length + 2) * vs.length := by
  classical
  induction vs generalizing bestV bestD with
  | nil => simp [gnnScanTimed]
  | cons v vs ih =>
    simp only [gnnScanTimed, TimeSpaceCost.time_bindU, TimeSpaceCost.time_withSpace,
      time_sumDistTimed, TimeSpaceCost.time_step, List.length_cons]
    split_ifs <;> rw [ih] <;> ring

private theorem peakSpace_gnnScanTimed (G : RoadNetwork V) (targets : List V)
    (vs : List V) (bestV : V) (bestD : ℝ) :
    (gnnScanTimed G targets vs bestV bestD).time.peakSpace ≤ 4 := by
  classical
  induction vs generalizing bestV bestD with
  | nil => simp [gnnScanTimed]
  | cons v vs ih =>
    simp only [gnnScanTimed, TimeSpaceCost.peakSpace_bindU, TimeSpaceCost.peakSpace_withSpace,
      TimeSpaceCost.peakSpace_step, max_le_iff]
    refine ⟨Nat.add_le_add_left (peakSpace_sumDistTimed G v targets 0) 2, le_rfl, ?_⟩
    split_ifs <;> exact ih _ _

/-- Timed and space-tracked GNN query using `≤ 4` working cells. -/
noncomputable def gnnQueryTimed (G : RoadNetwork V) (targets : List V) (c₀ : V) (cs : List V) :
    TimeM TimeSpaceCost V :=
  TimeSpaceCost.bindU (sumDistTimed G c₀ targets 0) fun d₀ ↦
    TimeSpaceCost.bindU (TimeSpaceCost.step 1 3) fun _ ↦
      gnnScanTimed G targets cs c₀ d₀

private theorem ret_gnnQueryTimed_eq_eval {V : Type} (G : RoadNetwork V) (targets : List V)
    (c₀ : V) (cs : List V) :
    (gnnQueryTimed G targets c₀ cs).ret = (gnnQueryM targets c₀ cs).eval (distOracle G) := by
  unfold gnnQueryTimed gnnQueryM
  simp only [TimeSpaceCost.ret_bindU, ret_sumDistTimed, zero_add, eval_bind,
    eval_sumDistToTargetsM]
  exact ret_gnnScanTimed_eq_eval G targets cs c₀ _

private theorem time_gnnQueryTimed (G : RoadNetwork V) (targets : List V) (c₀ : V) (cs : List V) :
    (gnnQueryTimed G targets c₀ cs).time.time ≤
      (2 * targets.length + 2) * (c₀ :: cs).length := by
  unfold gnnQueryTimed
  simp only [TimeSpaceCost.time_bindU, time_sumDistTimed, TimeSpaceCost.time_step,
    time_gnnScanTimed, List.length_cons]
  nlinarith

private theorem peakSpace_gnnQueryTimed (G : RoadNetwork V) (targets : List V) (c₀ : V)
    (cs : List V) :
    (gnnQueryTimed G targets c₀ cs).time.peakSpace ≤ 4 := by
  unfold gnnQueryTimed
  simp only [TimeSpaceCost.peakSpace_bindU, TimeSpaceCost.peakSpace_step, max_le_iff]
  exact ⟨(peakSpace_sumDistTimed G c₀ targets 0).trans (by omega), by omega,
    peakSpace_gnnScanTimed G targets cs c₀ _⟩

private noncomputable def nnScanTimed (G : RoadNetwork V) (anchor : V) :
    List V → V → ℝ → TimeM TimeSpaceCost V
  | [], bestV, _ => pure bestV
  | v :: vs, bestV, bestD => by
    classical
    exact TimeSpaceCost.bindU (TimeSpaceCost.step 2 4) fun _ ↦
      let d := shortestPathDist G anchor v
      if d < bestD then nnScanTimed G anchor vs v d else nnScanTimed G anchor vs bestV bestD

private theorem ret_nnScanTimed_eq_eval {V : Type} (G : RoadNetwork V) (anchor : V)
    (vs : List V) (bestV : V) (bestD : ℝ) :
    (nnScanTimed G anchor vs bestV bestD).ret =
      (nnScanM anchor vs bestV bestD).eval (distOracle G) := by
  classical
  induction vs generalizing bestV bestD with
  | nil => simp [nnScanTimed, nnScanM]
  | cons v vs ih =>
    simp only [nnScanTimed, nnScanM, askDist, TimeSpaceCost.ret_bindU, eval_bind, eval_lift,
      distOracle]
    by_cases hlt : shortestPathDist G anchor v < bestD <;>
      simp only [hlt, ↓reduceIte] <;> exact ih _ _

private theorem time_nnScanTimed (G : RoadNetwork V) (anchor : V)
    (vs : List V) (bestV : V) (bestD : ℝ) :
    (nnScanTimed G anchor vs bestV bestD).time.time = 2 * vs.length := by
  classical
  induction vs generalizing bestV bestD with
  | nil => simp [nnScanTimed]
  | cons v vs ih =>
    simp only [nnScanTimed, TimeSpaceCost.time_bindU, TimeSpaceCost.time_step, List.length_cons]
    split_ifs <;> rw [ih] <;> omega

private theorem peakSpace_nnScanTimed (G : RoadNetwork V) (anchor : V)
    (vs : List V) (bestV : V) (bestD : ℝ) :
    (nnScanTimed G anchor vs bestV bestD).time.peakSpace ≤ 4 := by
  classical
  induction vs generalizing bestV bestD with
  | nil => simp [nnScanTimed]
  | cons v vs ih =>
    simp only [nnScanTimed, TimeSpaceCost.peakSpace_bindU, TimeSpaceCost.peakSpace_step, max_le_iff]
    refine ⟨le_rfl, ?_⟩
    split_ifs <;> exact ih _ _

/-- Timed and space-tracked NN query using `≤ 4` working cells. -/
noncomputable def nnQueryTimed (G : RoadNetwork V) (anchor : V) (c₀ : V) (cs : List V) :
    TimeM TimeSpaceCost V :=
  TimeSpaceCost.bindU (TimeSpaceCost.step 2 3) fun _ ↦
    nnScanTimed G anchor cs c₀ (shortestPathDist G anchor c₀)

private theorem ret_nnQueryTimed_eq_eval {V : Type} (G : RoadNetwork V) (anchor : V)
    (c₀ : V) (cs : List V) :
    (nnQueryTimed G anchor c₀ cs).ret = (nnQueryM anchor c₀ cs).eval (distOracle G) := by
  unfold nnQueryTimed nnQueryM
  simp only [askDist, TimeSpaceCost.ret_bindU, eval_bind, eval_lift, distOracle]
  exact ret_nnScanTimed_eq_eval G anchor cs c₀ _

private theorem time_nnQueryTimed (G : RoadNetwork V) (anchor : V) (c₀ : V) (cs : List V) :
    (nnQueryTimed G anchor c₀ cs).time.time = 2 * (c₀ :: cs).length := by
  unfold nnQueryTimed
  simp only [TimeSpaceCost.time_bindU, TimeSpaceCost.time_step, time_nnScanTimed, List.length_cons]
  omega

private theorem peakSpace_nnQueryTimed (G : RoadNetwork V) (anchor : V) (c₀ : V) (cs : List V) :
    (nnQueryTimed G anchor c₀ cs).time.peakSpace ≤ 4 := by
  unfold nnQueryTimed
  simp only [TimeSpaceCost.peakSpace_bindU, TimeSpaceCost.peakSpace_step, max_le_iff]
  exact ⟨by omega, peakSpace_nnScanTimed G anchor cs c₀ _⟩

private noncomputable def nnChainTimed (G : RoadNetwork V) {k : ℕ} (cats : Fin k → Finset V)
    (hne : ∀ i : Fin k, (cats i).Nonempty) :
    (m : ℕ) → (hm : m < k) → V → TimeM TimeSpaceCost (Fin (m + 1) → V)
  | 0, _, v0 => pure fun _ ↦ v0
  | m + 1, hm, v0 =>
    TimeSpaceCost.bindU (nnChainTimed G cats hne m (by omega) v0) fun prev ↦
      let ht := finsetHeadTail (hne ⟨m + 1, hm⟩)
      TimeSpaceCost.bindU
        (TimeSpaceCost.withSpace 1 (nnQueryTimed G (prev ⟨m, Nat.lt_succ_self m⟩) ht.1.1 ht.1.2))
        fun vm ↦ pure (Fin.snoc (α := fun _ ↦ V) prev vm)

private theorem ret_nnChainTimed_eq_eval {V : Type} (G : RoadNetwork V)
    {k : ℕ} (cats : Fin k → Finset V) (hne : ∀ i : Fin k, (cats i).Nonempty) :
    ∀ (m : ℕ) (hm : m < k) (v0 : V),
      (nnChainTimed G cats hne m hm v0).ret =
        (nnChainM cats hne m hm v0).eval (distOracle G)
  | 0, _, _ => rfl
  | m + 1, hm, v0 => by
    simp only [nnChainTimed, nnChainM, TimeSpaceCost.ret_bindU, TimeSpaceCost.ret_withSpace,
      TimeM.ret_pure, eval_bind, eval_pure,
      ret_nnChainTimed_eq_eval G cats hne m (by omega) v0]
    congr 1
    exact ret_nnQueryTimed_eq_eval G _ _ _

private theorem time_nnChainTimed (G : RoadNetwork V) {k : ℕ} (cats : Fin k → Finset V)
    (hne : ∀ i : Fin k, (cats i).Nonempty) :
    ∀ (m : ℕ) (hm : m < k) (v0 : V),
      (nnChainTimed G cats hne m hm v0).time.time =
        2 * ∑ j : Fin m, (cats ⟨j.1 + 1, by omega⟩).card
  | 0, _, _ => by simp [nnChainTimed]
  | m + 1, hm, v0 => by
    simp only [nnChainTimed, TimeSpaceCost.time_bindU, TimeSpaceCost.time_withSpace,
      TimeM.time_pure, TimeSpaceCost.zero_time, Nat.add_zero,
      time_nnChainTimed G cats hne m (by omega) v0, time_nnQueryTimed]
    have hlen : ((finsetHeadTail (hne ⟨m + 1, hm⟩)).1.1 ::
        (finsetHeadTail (hne ⟨m + 1, hm⟩)).1.2).length = (cats ⟨m + 1, hm⟩).card := by
      rw [(finsetHeadTail (hne ⟨m + 1, hm⟩)).2, Finset.length_toList]
    rw [hlen, Fin.sum_univ_castSucc, Nat.mul_add]
    rfl

private theorem peakSpace_nnChainTimed (G : RoadNetwork V) {k : ℕ} (cats : Fin k → Finset V)
    (hne : ∀ i : Fin k, (cats i).Nonempty) :
    ∀ (m : ℕ) (hm : m < k) (v0 : V),
      (nnChainTimed G cats hne m hm v0).time.peakSpace ≤ 5
  | 0, _, _ => by simp [nnChainTimed]
  | m + 1, hm, v0 => by
    simp only [nnChainTimed, TimeSpaceCost.peakSpace_bindU, TimeSpaceCost.peakSpace_withSpace,
      TimeM.time_pure, TimeSpaceCost.zero_peakSpace, Nat.max_zero, max_le_iff]
    refine ⟨peakSpace_nnChainTimed G cats hne m (by omega) v0, ?_⟩
    have hq := peakSpace_nnQueryTimed G
      ((nnChainTimed G cats hne m (by omega) v0).ret ⟨m, by omega⟩)
      (finsetHeadTail (hne ⟨m + 1, hm⟩)).1.1 (finsetHeadTail (hne ⟨m + 1, hm⟩)).1.2
    omega

/-- Full GNN Query-Based Approach (`main.tex:258-277`) in `TimeM TimeSpaceCost`: executes the
exact sequence `v''_1 = GNN(U_S, V_1)`, `v''_2 = NN(v''_1, V_2)`, …, `v''_{k-1} = NN(v''_{k-2},
V_{k-1})`, `v''_k = GNN(U_D, V_k)` while tracking elementary time steps and streaming auxiliary
working space (`O(1)`). -/
noncomputable def gnnApprox {k b : ℕ} (I : GTPInstance V k b) (hk : 2 ≤ k)
    (hne : ∀ i : Fin k, (I.categories i).Nonempty) : TimeM TimeSpaceCost (Fin k → V) :=
  let ht₀ := finsetHeadTail (hne ⟨0, by omega⟩)
  TimeSpaceCost.bindU (gnnQueryTimed I.roadNetwork (List.ofFn I.sources) ht₀.1.1 ht₀.1.2) fun v₁ ↦
    TimeSpaceCost.bindU (nnChainTimed I.roadNetwork I.categories hne (k - 2) (by omega) v₁)
      fun prefixPois ↦
        let htk := finsetHeadTail (hne ⟨k - 1, by omega⟩)
        TimeSpaceCost.bindU
          (gnnQueryTimed I.roadNetwork (List.ofFn I.destinations) htk.1.1 htk.1.2) fun vk ↦
            pure fun i ↦
              if hi : i.1 < k - 1 then prefixPois ⟨i.1, by omega⟩ else vk

/-- `gnnApprox` produces the exact same POI tuple as `gnnApproxM.eval`. -/
theorem ret_gnnApprox_eq_eval {V : Type} {k b : ℕ} (I : GTPInstance V k b) (hk : 2 ≤ k)
    (hne : ∀ i : Fin k, (I.categories i).Nonempty) :
    (gnnApprox I hk hne).ret = (gnnApproxM I hk hne).eval (distOracle I.roadNetwork) := by
  unfold gnnApprox gnnApproxM
  simp only [TimeSpaceCost.ret_bindU, TimeM.ret_pure, eval_bind, eval_pure,
    ret_gnnQueryTimed_eq_eval, ret_nnChainTimed_eq_eval]

/-- Exact non-asymptotic time bound for the GNN Query-Based Approach (`main.tex:276-280`):
`≤ 2 · (b · (n_1 + n_k) + n)` elementary steps for every finite GTP instance with `k ≥ 2`. -/
theorem gnnApprox_time_le [Fintype V] {k b : ℕ} (I : GTPInstance V k b) (hk : 2 ≤ k)
    (hne : ∀ i : Fin k, (I.categories i).Nonempty) :
    (gnnApprox I hk hne).time.time ≤
      2 * (b * ((I.categories ⟨0, by omega⟩).card + (I.categories ⟨k - 1, by omega⟩).card) +
        Fintype.card V) := by
  unfold gnnApprox
  simp only [TimeSpaceCost.time_bindU, TimeM.time_pure, TimeSpaceCost.zero_time, Nat.add_zero,
    time_nnChainTimed]
  have ht₀ := time_gnnQueryTimed I.roadNetwork (List.ofFn I.sources)
    (finsetHeadTail (hne ⟨0, by omega⟩)).1.1 (finsetHeadTail (hne ⟨0, by omega⟩)).1.2
  have htk := time_gnnQueryTimed I.roadNetwork (List.ofFn I.destinations)
    (finsetHeadTail (hne ⟨k - 1, by omega⟩)).1.1 (finsetHeadTail (hne ⟨k - 1, by omega⟩)).1.2
  have hlen₀ : ((finsetHeadTail (hne ⟨0, by omega⟩)).1.1 ::
      (finsetHeadTail (hne ⟨0, by omega⟩)).1.2).length = (I.categories ⟨0, by omega⟩).card := by
    rw [(finsetHeadTail (hne ⟨0, by omega⟩)).2, Finset.length_toList]
  have hlenk : ((finsetHeadTail (hne ⟨k - 1, by omega⟩)).1.1 ::
      (finsetHeadTail (hne ⟨k - 1, by omega⟩)).1.2).length =
      (I.categories ⟨k - 1, by omega⟩).card := by
    rw [(finsetHeadTail (hne ⟨k - 1, by omega⟩)).2, Finset.length_toList]
  rw [hlen₀, List.length_ofFn] at ht₀
  rw [hlenk, List.length_ofFn] at htk
  have hsum_all :
      (I.categories ⟨0, by omega⟩).card +
      (∑ j : Fin (k - 2), (I.categories ⟨j.1 + 1, by omega⟩).card) +
      (I.categories ⟨k - 1, by omega⟩).card =
      ∑ i : Fin k, (I.categories i).card := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    have heq : (∑ j : Fin (m + 2 - 2), (I.categories ⟨j.1 + 1, by omega⟩).card) =
        ∑ x : Fin m, (I.categories (Fin.succ (Fin.castSucc x))).card := by
      refine Finset.sum_equiv (finCongr (Nat.add_sub_cancel m 2)) (fun _ ↦ by simp) fun j _ ↦ ?_
      congr 1
    have h0 : (⟨0, by omega⟩ : Fin (m + 2)) = 0 := rfl
    have hlast : (⟨m + 2 - 1, by omega⟩ : Fin (m + 2)) = Fin.succ (Fin.last m) := by
      ext; simp
    rw [h0, heq, hlast]
    ring
  have hsum_le_n : ∑ i : Fin k, (I.categories i).card ≤ Fintype.card V := I.sum_card_categories_le
  have hmul :
      (2 * b + 2) * (I.categories ⟨0, by omega⟩).card +
      2 * (∑ j : Fin (k - 2), (I.categories ⟨j.1 + 1, by omega⟩).card) +
      (2 * b + 2) * (I.categories ⟨k - 1, by omega⟩).card =
      2 * (b * ((I.categories ⟨0, by omega⟩).card + (I.categories ⟨k - 1, by omega⟩).card) +
        ((I.categories ⟨0, by omega⟩).card +
          (∑ j : Fin (k - 2), (I.categories ⟨j.1 + 1, by omega⟩).card) +
          (I.categories ⟨k - 1, by omega⟩).card)) := by
    ring
  omega

/-- Exact non-asymptotic working-space bound for the GNN Query-Based Approach (`main.tex:277-280`):
at most `5` scalar working cells, uniformly across all `k ≥ 2`, `b`, and `n`. -/
theorem gnnApprox_space_le {k b : ℕ} (I : GTPInstance V k b) (hk : 2 ≤ k)
    (hne : ∀ i : Fin k, (I.categories i).Nonempty) :
    (gnnApprox I hk hne).time.peakSpace ≤ 5 := by
  unfold gnnApprox
  simp only [TimeSpaceCost.peakSpace_bindU, TimeM.time_pure, TimeSpaceCost.zero_peakSpace,
    Nat.max_zero, max_le_iff]
  exact ⟨(peakSpace_gnnQueryTimed _ _ _ _).trans (by omega),
    peakSpace_nnChainTimed _ _ _ _ _ _,
    (peakSpace_gnnQueryTimed _ _ _ _).trans (by omega)⟩

end TimedGNN

/-! ### Asymptotic `Cslib.CostIsBigO` Formulations of Theorem 3 -/

/-- A finite GTP query instance with `k ≥ 2` nonempty categories, serving as the input domain for
Theorem 3's asymptotic `Cslib.CostIsBigO` complexity bounds (`main.tex:278-280`). -/
structure FinGNNInstance where
  /-- Number of POI categories `k ≥ 2`. -/
  numCategories : ℕ
  /-- At least two categories exist so the first and last categories are distinct. -/
  two_le_categories : 2 ≤ numCategories
  /-- Number of POIs `n = |V|` in the road network. -/
  numVertices : ℕ
  /-- Number of group members `b = |U|`. -/
  groupSize : ℕ
  /-- The underlying GTP query instance on `Fin numVertices`. -/
  query : GTPInstance (Fin numVertices) numCategories groupSize
  /-- Every category contains at least one POI. -/
  categories_nonempty : ∀ i : Fin numCategories, (query.categories i).Nonempty

/-- Size tuple `(b, n_1, n_k, n)` extracted from a `FinGNNInstance` for Theorem 3 (`Th:3`). -/
def FinGNNInstance.sizeTuple (a : FinGNNInstance) : ℕ × ℕ × ℕ × ℕ :=
  (a.groupSize,
    (a.query.categories ⟨0, by have := a.two_le_categories; omega⟩).card,
    (a.query.categories ⟨a.numCategories - 1, by have := a.two_le_categories; omega⟩).card,
    a.numVertices)

/-- **Theorem 3, Time Complexity (, `main.tex:278-280`)**: The time requirement of
the GNN Query-Based Approach is `O(b · (n_1 + n_k) + n)` uniformly across all `k ≥ 2`. -/
theorem gnnApprox_time_isBigO :
    CostIsBigO Filter.atTop
      (fun p : ℕ × ℕ × ℕ × ℕ ↦ (p.1 : ℝ) * ((p.2.1 : ℝ) + (p.2.2.1 : ℝ)) + (p.2.2.2 : ℝ))
      FinGNNInstance.sizeTuple
      (fun a : FinGNNInstance ↦
        (gnnApprox a.query a.two_le_categories a.categories_nonempty).time.time) := by
  let F : ℕ × ℕ × ℕ × ℕ → ℕ := fun p ↦ 2 * (p.1 * (p.2.1 + p.2.2.1) + p.2.2.2)
  refine CostIsBigO.of_le_nat (F := F) ?_ ?_ ?_
  · intro p q hpq
    dsimp only [F]
    have h1 : p.1 ≤ q.1 := hpq.1
    have h2 : p.2.1 ≤ q.2.1 := hpq.2.1
    have h3 : p.2.2.1 ≤ q.2.2.1 := hpq.2.2.1
    have h4 : p.2.2.2 ≤ q.2.2.2 := hpq.2.2.2
    have hsum : p.2.1 + p.2.2.1 ≤ q.2.1 + q.2.2.1 := Nat.add_le_add h2 h3
    have hmul : p.1 * (p.2.1 + p.2.2.1) ≤ q.1 * (q.2.1 + q.2.2.1) := Nat.mul_le_mul h1 hsum
    omega
  · refine IsBigO.of_bound (2 : ℝ) ?_
    filter_upwards with p
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
    simp only [F, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
    exact le_rfl
  · intro a
    simpa only [F, FinGNNInstance.sizeTuple, Fintype.card_fin] using
      gnnApprox_time_le a.query a.two_le_categories a.categories_nonempty

/-- **Theorem 3, Space Complexity (, `main.tex:278-280`)**: The auxiliary working
space requirement of the GNN Query-Based Approach is `O(1)`. -/
theorem gnnApprox_space_isBigO :
    CostIsBigO Filter.atTop
      (fun _ : ℕ × ℕ × ℕ × ℕ ↦ (1 : ℝ))
      FinGNNInstance.sizeTuple
      (fun a : FinGNNInstance ↦
        (gnnApprox a.query a.two_le_categories a.categories_nonempty).time.peakSpace) := by
  refine CostIsBigO.of_le_nat (F := fun _ ↦ 5) (fun _ _ _ ↦ le_rfl) ?_ ?_
  · refine IsBigO.of_bound (5 : ℝ) ?_
    filter_upwards with _
    simp
  · intro a
    exact gnnApprox_space_le a.query a.two_le_categories a.categories_nonempty

end Papers.arxiv_2207_07836
