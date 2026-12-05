module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fedor V. Fomin, Petr A. Golovach, Tanmay
   Inamdar, Nidhi Purohit, Saket Saurabh, "Exact Exponential Algorithms for Clustering
   Problems", arXiv:2208.06847, https://arxiv.org/abs/2208.06847. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_06847.Defs
public import CslibFrontier.Computability.Complexity.FineGrained
public import CslibFrontier.Computability.Complexity.FineGrained.Randomized
public import CslibFrontier.Computability.Complexity.Problems.SetCover
public import Mathlib.Combinatorics.SimpleGraph.Metric
import CslibFrontier.Computability.Complexity.FineGrained.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Foundations.Data.List.EraseDups
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Set Cover Conjecture Hardness for Facility-Location Clustering (Section 5)

Formalizes Section 5 (`main.tex:895-974`) of Fomin, Golovach, Inamdar, Purohit, and Saurabh,
*Exact Exponential Algorithms for Clustering Problems* (`arXiv:2208.06847`):

* **`DeltaSetCover Δ`** (`main.tex:918`): `SetCover` restricted to instances whose candidate sets
  each have cardinality at most `Δ`.
* **`SetCoverConjecture`** (`main.tex:921-923`, Cygan et al. 2016): for every fixed `ε > 0`, there
  exists `Δ > 0` such that no algorithm (even randomized with bounded error) solves `Δ`-Set Cover
  in time `O(2^{(1 - ε) n} · poly(L))`, where `n = |U|` is the number of distinct universe elements.
* **Bipartite incidence metric (`main.tex:935-942`)**: proves both the shortest-path extended
  distance characterization (`edist = 1 ↔ u_i ∈ S_j` and `3 ≤ edist ↔ u_i ∉ S_j`) on the bipartite
  incidence graph `G = (X ∪ F, E)` and constructs the genuine finite `{0, 1, 2, 3}`-metric matrix
  `setCoverMetricMatrix` on `X ∪ F` (handling connected and disconnected graphs uniformly).
* **Theorem 3 (`main.tex:928-930, 973`)**: polynomial-time client-preserving reductions
  `setCoverToKMedianFacility` and `deltaSetCoverToKMedianFacility`, proving both unconditional
  randomized/deterministic exponential-time transfers and conditional SeCoCo lower bounds for
  `MetricKMedianFacility`, `KMedianFacility`, and `MetricKMeansFacility`.
-/

public section

namespace Papers.arxiv_2208_06847

open Cslib.Complexity Finset SimpleGraph Turing.MultiTapeTM ComputableInPolyTime

/-! ### `Δ`-Set Cover and the Set Cover Conjecture (`main.tex:911-923`) -/

/-- Number of distinct universe elements `n = |U|` in a `SetCover` instance (`main.tex:912`). -/
@[expose] def setCoverNumElements (p : SetSystem × ℕ) : ℕ :=
  p.1.ground.eraseDups.length

/-- `setCoverNumElements` equals the cardinality of `S.ground.toFinset`. -/
theorem setCoverNumElements_eq_card (p : SetSystem × ℕ) :
    setCoverNumElements p = p.1.ground.toFinset.card :=
  List.length_eraseDups p.1.ground

/-- **`Δ`-Set Cover (`main.tex:918`)**: `SetCover` restricted to instances where every candidate
set has at most `Δ` distinct elements. -/
def DeltaSetCover (Δ : ℕ) : Set (SetSystem × ℕ) :=
  {p | (∀ A ∈ p.1.sets, A.toFinset.card ≤ Δ) ∧ p ∈ SetCover}

/-- Membership characterization for `DeltaSetCover`. -/
theorem mem_deltaSetCover_iff {Δ : ℕ} {p : SetSystem × ℕ} :
    p ∈ DeltaSetCover Δ ↔ (∀ A ∈ p.1.sets, A.toFinset.card ≤ Δ) ∧ p ∈ SetCover :=
  Iff.rfl

/-- **Set Cover Conjecture (SeCoCo, `main.tex:921-923`, Cygan et al. 2016)**: for every fixed
`ε > 0`, there exists `Δ > 0` such that no algorithm (even randomized with bounded two-sided error)
solves `Δ`-Set Cover in time `O(2^{(1 - ε) n} · poly(L))`, where `n` is the universe size. -/
def SetCoverConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ Δ : ℕ, 0 < Δ ∧
    ¬ SolvesWithErrorInExpTime (PromiseProblem.ofSet (DeltaSetCover Δ)) encSetCover
        ErrorModel.bounded setCoverNumElements (1 - ε)

/-! ### Bipartite Incidence Graph Shortest-Path Distance (`main.tex:935-942`) -/

/-- Adjacency relation of the bipartite incidence graph `G = (X ∪ F, E)` (`main.tex:935-940`):
client `i` is adjacent to facility `j` iff `U[i] ∈ S[j]`. -/
@[expose] def setCoverBipAdj (U : List ℕ) (S : List (List ℕ)) :
    Fin U.length ⊕ Fin S.length → Fin U.length ⊕ Fin S.length → Prop
  | .inl i, .inr j => U[i.1] ∈ S[j.1]
  | .inr j, .inl i => U[i.1] ∈ S[j.1]
  | _, _ => False

/-- The bipartite incidence simple graph `G = (X ∪ F, E)` (`main.tex:935-940`). -/
@[expose] def setCoverBipartite (U : List ℕ) (S : List (List ℕ)) :
    SimpleGraph (Fin U.length ⊕ Fin S.length) where
  Adj := setCoverBipAdj U S
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u h ↦ by cases u <;> exact h⟩

private theorem setCoverBipartite_walk_parity {U : List ℕ} {S : List (List ℕ)}
    {u v : Fin U.length ⊕ Fin S.length} (p : (setCoverBipartite U S).Walk u v) :
    (u.isLeft = v.isLeft → Even p.length) ∧ (u.isLeft ≠ v.isLeft → Odd p.length) := by
  induction p with
  | nil =>
    exact ⟨fun _ ↦ ⟨0, rfl⟩, fun h ↦ absurd rfl h⟩
  | @cons a b c hab p ih =>
    have hflip : a.isLeft ≠ b.isLeft := by
      cases a <;> cases b
      · exact False.elim hab
      · simp
      · simp
      · exact False.elim hab
    constructor
    · intro hac
      have hbc : b.isLeft ≠ c.isLeft := by
        cases ha : a.isLeft <;> cases hb : b.isLeft <;> cases hc : c.isLeft <;> simp_all
      obtain ⟨k, hk⟩ := ih.2 hbc
      exact ⟨k + 1, by simp only [SimpleGraph.Walk.length_cons]; omega⟩
    · intro hac
      have hbc : b.isLeft = c.isLeft := by
        cases ha : a.isLeft <;> cases hb : b.isLeft <;> cases hc : c.isLeft <;> simp_all
      obtain ⟨k, hk⟩ := ih.1 hbc
      exact ⟨k, by simp only [SimpleGraph.Walk.length_cons]; omega⟩

/-- Shortest-path characterization on the bipartite incidence graph (`main.tex:939-942`):
* `edist (inl i) (inr j) = 1 ↔ U[i] ∈ S[j]`,
* `3 ≤ edist (inl i) (inr j) ↔ U[i] ∉ S[j]` (every walk between opposite parts has odd length). -/
theorem setCoverBipartite_edist_iff (U : List ℕ) (S : List (List ℕ))
    (i : Fin U.length) (j : Fin S.length) :
    ((setCoverBipartite U S).edist (.inl i) (.inr j) = 1 ↔ U[i.1] ∈ S[j.1]) ∧
      (3 ≤ (setCoverBipartite U S).edist (.inl i) (.inr j) ↔ U[i.1] ∉ S[j.1]) := by
  have h1 : (setCoverBipartite U S).edist (.inl i) (.inr j) = 1 ↔ U[i.1] ∈ S[j.1] :=
    SimpleGraph.edist_eq_one_iff_adj
  refine ⟨h1, ?_⟩
  constructor
  · intro h3 hmem
    rw [h1.mpr hmem] at h3
    exact absurd h3 (by decide)
  · intro hnmem
    cases h : (setCoverBipartite U S).edist (.inl i) (.inr j) with
    | top => exact le_top
    | coe m =>
      have hreach : (setCoverBipartite U S).Reachable (.inl i) (.inr j) :=
        SimpleGraph.edist_ne_top_iff_reachable.mp (by rw [h]; exact ENat.natCast_ne_top m)
      obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
      have hlen_eq : p.length = m := by
        have hcoe : (p.length : ℕ∞) = (m : ℕ∞) := by
          rw [hp, hreach.coe_dist_eq_edist, h]
        exact_mod_cast hcoe
      have hodd : Odd p.length := (setCoverBipartite_walk_parity p).2 (by simp)
      have hm_ne1 : m ≠ 1 := fun hm1 ↦ hnmem (h1.mp (h.trans (by simp [hm1])))
      obtain ⟨k, hk⟩ := hodd
      exact_mod_cast (by omega : 3 ≤ m)

/-! ### Finite `{0, 1, 2, 3}`-Bipartite Metric Matrix (`main.tex:935-942`) -/

/-- Distance matrix on `X ∪ F` (`n = U.length` clients followed by `m = S.length` facilities):
`0` on the diagonal, `2` between distinct same-side vertices, `1` for incident `(client, facility)`
pairs (`U[i] ∈ S[j]`), and `3` for non-incident `(client, facility)` pairs. Always defines a
genuine finite metric space on `X ∪ F` and agrees with `setCoverBipartite_edist_iff` on all
client-facility pairs. -/
@[expose] def setCoverMetricMatrix (U : List ℕ) (S : List (List ℕ)) : List (List ℕ) :=
  let n := U.length
  let m := S.length
  let clientRows := (List.range n).map fun i ↦
    let u := U.getD i 0
    (List.range n).map (fun i' ↦ if i = i' then 0 else 2) ++
      S.map (fun A ↦ if decide (u ∈ A) then 1 else 3)
  let facRows := (List.range m).map fun j ↦
    let A := S.getD j []
    U.map (fun u ↦ if decide (u ∈ A) then 1 else 3) ++
      (List.range m).map (fun j' ↦ if j = j' then 0 else 2)
  clientRows ++ facRows

/-- Row count of `setCoverMetricMatrix U S` is `U.length + S.length`. -/
theorem length_setCoverMetricMatrix (U : List ℕ) (S : List (List ℕ)) :
    (setCoverMetricMatrix U S).length = U.length + S.length := by
  simp [setCoverMetricMatrix]

/-- Every row of `setCoverMetricMatrix U S` has length `U.length + S.length`. -/
theorem row_length_setCoverMetricMatrix {U : List ℕ} {S : List (List ℕ)} {row : List ℕ}
    (hrow : row ∈ setCoverMetricMatrix U S) : row.length = U.length + S.length := by
  simp only [setCoverMetricMatrix, List.mem_append, List.mem_map, List.mem_range] at hrow
  rcases hrow with ⟨i, _, rfl⟩ | ⟨j, _, rfl⟩ <;> simp

private theorem setCoverMetricMatrix_clientRow (U : List ℕ) (S : List (List ℕ))
    {i : ℕ} (hi : i < U.length) :
    (setCoverMetricMatrix U S).getD i [] =
      (List.range U.length).map (fun i' ↦ if i = i' then 0 else 2) ++
        S.map fun A ↦ if decide (U.getD i 0 ∈ A) then 1 else 3 := by
  unfold setCoverMetricMatrix; dsimp only
  have hrow_lt : i < ((List.range U.length).map fun i ↦
      (List.range U.length).map (fun i' ↦ if i = i' then 0 else 2) ++
        S.map fun A ↦ if decide (U.getD i 0 ∈ A) then 1 else 3).length := by simp [hi]
  have htot : i < (((List.range U.length).map fun i ↦
      (List.range U.length).map (fun i' ↦ if i = i' then 0 else 2) ++
        S.map fun A ↦ if decide (U.getD i 0 ∈ A) then 1 else 3) ++
      (List.range S.length).map fun j ↦
        U.map (fun u ↦ if decide (u ∈ S.getD j []) then 1 else 3) ++
          (List.range S.length).map fun j' ↦ if j = j' then 0 else 2).length := by simp; omega
  rw [List.getD_eq_getElem _ _ htot, List.getElem_append_left hrow_lt,
    List.getElem_map, List.getElem_range]

private theorem setCoverMetricMatrix_facRow (U : List ℕ) (S : List (List ℕ))
    {j : ℕ} (hj : j < S.length) :
    (setCoverMetricMatrix U S).getD (U.length + j) [] =
      U.map (fun u ↦ if decide (u ∈ S.getD j []) then 1 else 3) ++
        (List.range S.length).map fun j' ↦ if j = j' then 0 else 2 := by
  unfold setCoverMetricMatrix; dsimp only
  have hrow_ge : ((List.range U.length).map fun i ↦
      (List.range U.length).map (fun i' ↦ if i = i' then 0 else 2) ++
        S.map fun A ↦ if decide (U.getD i 0 ∈ A) then 1 else 3).length ≤ U.length + j := by simp
  have htot : U.length + j < (((List.range U.length).map fun i ↦
      (List.range U.length).map (fun i' ↦ if i = i' then 0 else 2) ++
        S.map fun A ↦ if decide (U.getD i 0 ∈ A) then 1 else 3) ++
      (List.range S.length).map fun j ↦
        U.map (fun u ↦ if decide (u ∈ S.getD j []) then 1 else 3) ++
          (List.range S.length).map fun j' ↦ if j = j' then 0 else 2).length := by simp; omega
  rw [List.getD_eq_getElem _ _ htot, List.getElem_append_right hrow_ge]
  simp only [List.length_map, List.length_range, Nat.add_sub_cancel_left, List.getElem_map,
    List.getElem_range]

/-- Client-client entry of `setCoverMetricMatrix U S`. -/
theorem matDist_setCoverMetricMatrix_cc (U : List ℕ) (S : List (List ℕ))
    {i i' : ℕ} (hi : i < U.length) (hi' : i' < U.length) :
    matDist (setCoverMetricMatrix U S) i i' = if i = i' then 0 else 2 := by
  rw [matDist_eq_getD, setCoverMetricMatrix_clientRow U S hi]
  have hcol_tot : i' < ((List.range U.length).map (fun i' ↦ if i = i' then 0 else 2) ++
      S.map fun A ↦ if decide (U.getD i 0 ∈ A) then 1 else 3).length := by simp; omega
  have hcol_lt : i' < ((List.range U.length).map fun i' ↦ if i = i' then 0 else 2).length := by
    simp [hi']
  rw [List.getD_eq_getElem _ _ hcol_tot, List.getElem_append_left hcol_lt,
    List.getElem_map, List.getElem_range]

/-- Client-facility entry of `setCoverMetricMatrix U S`. -/
theorem matDist_setCoverMetricMatrix_cf (U : List ℕ) (S : List (List ℕ))
    {i j : ℕ} (hi : i < U.length) (hj : j < S.length) :
    matDist (setCoverMetricMatrix U S) i (U.length + j) =
      if decide (U[i] ∈ S[j]) then 1 else 3 := by
  rw [matDist_eq_getD, setCoverMetricMatrix_clientRow U S hi]
  have hcol_tot : U.length + j < ((List.range U.length).map (fun i' ↦ if i = i' then 0 else 2) ++
      S.map fun A ↦ if decide (U.getD i 0 ∈ A) then 1 else 3).length := by simp; omega
  have hcol_ge : ((List.range U.length).map fun i' ↦ if i = i' then 0 else 2).length ≤
      U.length + j := by simp
  rw [List.getD_eq_getElem _ _ hcol_tot, List.getElem_append_right hcol_ge]
  simp only [List.length_map, List.length_range, Nat.add_sub_cancel_left, List.getElem_map,
    List.getD_eq_getElem _ _ hi]

/-- Facility-client entry of `setCoverMetricMatrix U S`. -/
theorem matDist_setCoverMetricMatrix_fc (U : List ℕ) (S : List (List ℕ))
    {j i : ℕ} (hj : j < S.length) (hi : i < U.length) :
    matDist (setCoverMetricMatrix U S) (U.length + j) i =
      if decide (U[i] ∈ S[j]) then 1 else 3 := by
  rw [matDist_eq_getD, setCoverMetricMatrix_facRow U S hj]
  have hcol_tot : i < (U.map (fun u ↦ if decide (u ∈ S.getD j []) then 1 else 3) ++
      (List.range S.length).map fun j' ↦ if j = j' then 0 else 2).length := by simp; omega
  have hcol_lt : i < (U.map fun u ↦ if decide (u ∈ S.getD j []) then 1 else 3).length := by
    simp [hi]
  rw [List.getD_eq_getElem _ _ hcol_tot, List.getElem_append_left hcol_lt, List.getElem_map]
  simp only [List.getD_eq_getElem _ _ hj]

/-- Facility-facility entry of `setCoverMetricMatrix U S`. -/
theorem matDist_setCoverMetricMatrix_ff (U : List ℕ) (S : List (List ℕ))
    {j j' : ℕ} (hj : j < S.length) (hj' : j' < S.length) :
    matDist (setCoverMetricMatrix U S) (U.length + j) (U.length + j') =
      if j = j' then 0 else 2 := by
  rw [matDist_eq_getD, setCoverMetricMatrix_facRow U S hj]
  have hcol_tot : U.length + j' < (U.map (fun u ↦ if decide (u ∈ S.getD j []) then 1 else 3) ++
      (List.range S.length).map fun j' ↦ if j = j' then 0 else 2).length := by simp; omega
  have hcol_ge : (U.map fun u ↦ if decide (u ∈ S.getD j []) then 1 else 3).length ≤
      U.length + j' := by simp
  rw [List.getD_eq_getElem _ _ hcol_tot, List.getElem_append_right hcol_ge]
  simp only [List.length_map, Nat.add_sub_cancel_left, List.getElem_map, List.getElem_range]

/-- `setCoverMetricMatrix U S` is always a genuine finite metric (`IsMetricDist`). -/
theorem isMetricDist_setCoverMetricMatrix (U : List ℕ) (S : List (List ℕ)) :
    IsMetricDist (setCoverMetricMatrix U S) := by
  set n := U.length
  set m := S.length
  have hlen : (setCoverMetricMatrix U S).length = n + m := length_setCoverMetricMatrix U S
  have hpos : ∀ a < n + m, ∀ b < n + m, a ≠ b → 1 ≤ matDist (setCoverMetricMatrix U S) a b := by
    intro a ha b hb hne
    by_cases ha' : a < n <;> by_cases hb' : b < n
    · rw [matDist_setCoverMetricMatrix_cc U S ha' hb']; simp [hne]
    · obtain ⟨j, rfl⟩ : ∃ j, b = n + j := ⟨b - n, by omega⟩
      rw [matDist_setCoverMetricMatrix_cf U S ha' (by omega)]; split_ifs <;> omega
    · obtain ⟨j, rfl⟩ : ∃ j, a = n + j := ⟨a - n, by omega⟩
      rw [matDist_setCoverMetricMatrix_fc U S (by omega) hb']; split_ifs <;> omega
    · obtain ⟨j, rfl⟩ : ∃ j, a = n + j := ⟨a - n, by omega⟩
      obtain ⟨j', rfl⟩ : ∃ j', b = n + j' := ⟨b - n, by omega⟩
      rw [matDist_setCoverMetricMatrix_ff U S (by omega) (by omega)]
      have hjj : j ≠ j' := by omega
      simp [hjj]
  rw [isMetricDist_iff, isValidDist_iff]
  refine ⟨⟨fun row hrow ↦ (row_length_setCoverMetricMatrix hrow).trans hlen.symm, ?_, ?_⟩, ?_, ?_⟩
  · intro a ha
    rw [hlen] at ha
    by_cases ha' : a < n
    · rw [matDist_setCoverMetricMatrix_cc U S ha' ha']; simp
    · obtain ⟨j, rfl⟩ : ∃ j, a = n + j := ⟨a - n, by omega⟩
      rw [matDist_setCoverMetricMatrix_ff U S (by omega) (by omega)]; simp
  · intro a ha b hb
    rw [hlen] at ha hb
    by_cases ha' : a < n <;> by_cases hb' : b < n
    · rw [matDist_setCoverMetricMatrix_cc U S ha' hb', matDist_setCoverMetricMatrix_cc U S hb' ha']
      by_cases hab : a = b <;> simp [hab, Ne.symm]
    · obtain ⟨j, rfl⟩ : ∃ j, b = n + j := ⟨b - n, by omega⟩
      rw [matDist_setCoverMetricMatrix_cf U S ha' (by omega),
        matDist_setCoverMetricMatrix_fc U S (by omega) ha']
    · obtain ⟨j, rfl⟩ : ∃ j, a = n + j := ⟨a - n, by omega⟩
      rw [matDist_setCoverMetricMatrix_fc U S (by omega) hb',
        matDist_setCoverMetricMatrix_cf U S hb' (by omega)]
    · obtain ⟨j, rfl⟩ : ∃ j, a = n + j := ⟨a - n, by omega⟩
      obtain ⟨j', rfl⟩ : ∃ j', b = n + j' := ⟨b - n, by omega⟩
      rw [matDist_setCoverMetricMatrix_ff U S (by omega) (by omega),
        matDist_setCoverMetricMatrix_ff U S (by omega) (by omega)]
      by_cases hjj : j = j' <;> simp [hjj, Ne.symm]
  · intro a ha b hb hne
    rw [hlen] at ha hb
    exact hpos a ha b hb hne
  · intro a ha b hb c hc
    rw [hlen] at ha hb hc
    by_cases hac : a = c
    · subst hac
      by_cases ha' : a < n
      · rw [matDist_setCoverMetricMatrix_cc U S ha' ha']; simp
      · obtain ⟨j, rfl⟩ : ∃ j, a = n + j := ⟨a - n, by omega⟩
        rw [matDist_setCoverMetricMatrix_ff U S (by omega) (by omega)]; simp
    · by_cases hab : a = b
      · subst hab; omega
      · by_cases hbc : b = c
        · subst hbc; omega
        · have hp1 := hpos a ha b hb hab
          have hp2 := hpos b hb c hc hbc
          by_cases ha' : a < n <;> by_cases hc' : c < n
          · rw [matDist_setCoverMetricMatrix_cc U S ha' hc']
            simp only [hac, ↓reduceIte]; omega
          · obtain ⟨jc, rfl⟩ : ∃ j, c = n + j := ⟨c - n, by omega⟩
            rw [matDist_setCoverMetricMatrix_cf U S ha' (by omega)]
            by_cases hb' : b < n
            · rw [matDist_setCoverMetricMatrix_cc U S ha' hb']
              simp only [hab, ↓reduceIte]; split_ifs <;> omega
            · obtain ⟨jb, rfl⟩ : ∃ j, b = n + j := ⟨b - n, by omega⟩
              rw [matDist_setCoverMetricMatrix_ff U S (by omega) (by omega)]
              have hjj : jb ≠ jc := by omega
              simp only [hjj, ↓reduceIte]; split_ifs <;> omega
          · obtain ⟨ja, rfl⟩ : ∃ j, a = n + j := ⟨a - n, by omega⟩
            rw [matDist_setCoverMetricMatrix_fc U S (by omega) hc']
            by_cases hb' : b < n
            · rw [matDist_setCoverMetricMatrix_cc U S hb' hc']
              simp only [hbc, ↓reduceIte]; split_ifs <;> omega
            · obtain ⟨jb, rfl⟩ : ∃ j, b = n + j := ⟨b - n, by omega⟩
              rw [matDist_setCoverMetricMatrix_ff U S (by omega) (by omega)]
              have hjj : ja ≠ jb := by omega
              simp only [hjj, ↓reduceIte]; split_ifs <;> omega
          · obtain ⟨ja, rfl⟩ : ∃ j, a = n + j := ⟨a - n, by omega⟩
            obtain ⟨jc, rfl⟩ : ∃ j, c = n + j := ⟨c - n, by omega⟩
            rw [matDist_setCoverMetricMatrix_ff U S (by omega) (by omega)]
            have hjj : ja ≠ jc := by omega
            simp only [hjj, ↓reduceIte]; omega

/-! ### Reduction from `SetCover` and `Δ`-Set Cover (`main.tex:931-973`) -/

/-- Fixed metric YES instance of `MetricKMedianFacility` (`0` clients, `0` facilities). -/
@[expose] def facilityYesInst : KMedianFacilityInstance :=
  ⟨0, 0, [], 1, 0⟩

/-- Fixed metric NO instance of `MetricKMedianFacility` and `MetricKMeansFacility` (`1` client at
distance `3` from `1` facility, budget `1`). -/
@[expose] def facilityNoInst : KMedianFacilityInstance :=
  ⟨1, 1, [[0, 3], [3, 0]], 1, 1⟩

/-- Polynomial-time client-preserving reduction from `SetCover` to `MetricKMedianFacility` and
`MetricKMeansFacility` (`main.tex:932-973`). -/
@[expose] def setCoverToKMedianFacility (p : SetSystem × ℕ) : KMedianFacilityInstance :=
  let U := p.1.ground.eraseDups
  let n := U.length
  let m := p.1.sets.length
  if n = 0 then facilityYesInst
  else if p.2 = 0 ∨ m = 0 then facilityNoInst
  else ⟨n, m, setCoverMetricMatrix U p.1.sets, p.2, n⟩

/-- Polynomial-time check whether every set in `S.sets` has at most `Δ` distinct elements. -/
@[expose] def allSetsBoundedBool (Δ : ℕ) (S : SetSystem) : Bool :=
  S.sets.all fun A ↦ decide (A.eraseDups.length ≤ Δ)

theorem allSetsBoundedBool_eq_true_iff (Δ : ℕ) (S : SetSystem) :
    allSetsBoundedBool Δ S = true ↔ ∀ A ∈ S.sets, A.toFinset.card ≤ Δ := by
  simp only [allSetsBoundedBool, List.all_eq_true, decide_eq_true_eq, List.length_eraseDups]

/-- Reduction from `DeltaSetCover Δ` to `MetricKMedianFacility` (and `MetricKMeansFacility`). -/
@[expose] def deltaSetCoverToKMedianFacility (Δ : ℕ) (p : SetSystem × ℕ) :
    KMedianFacilityInstance :=
  if allSetsBoundedBool Δ p.1 then setCoverToKMedianFacility p else facilityNoInst

private theorem isMetricDist_facilityYesInst : IsMetricDist facilityYesInst.dist := by
  rw [← isMetricDistBool_eq_true_iff]; decide

private theorem isMetricDist_facilityNoInst : IsMetricDist facilityNoInst.dist := by
  rw [← isMetricDistBool_eq_true_iff]; decide

private theorem facilityYesInst_mem :
    facilityYesInst ∈ MetricKMedianFacility ∧ facilityYesInst ∈ MetricKMeansFacility := by
  let cl : FacilityClustering (Fin facilityYesInst.numClients) (Fin facilityYesInst.numFacilities)
      facilityYesInst.k :=
    ⟨∅, by decide, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  constructor
  · rw [mem_metricKMedianFacility_iff]
    exact ⟨isMetricDist_facilityYesInst, rfl, le_rfl, cl,
      by rw [FacilityClustering.cost_eq_sum]; simp [facilityYesInst]⟩
  · rw [mem_metricKMeansFacility_iff]
    exact ⟨isMetricDist_facilityYesInst, rfl, le_rfl, cl,
      by rw [FacilityClustering.cost_eq_sum]; simp [facilityYesInst]⟩

private theorem facilityNoInst_not_mem :
    facilityNoInst ∉ MetricKMedianFacility ∧ facilityNoInst ∉ MetricKMeansFacility := by
  constructor
  · rw [mem_metricKMedianFacility_iff]
    rintro ⟨-, -, -, cl, hcost⟩
    have hval : cl.cost facilityNoInst.clientFacDist = 3 := by
      change ∑ x : Fin 1, matDist [[0, 3], [3, 0]] x.1 (1 + (cl.assign x).1) = 3
      rw [Fin.sum_univ_one]
      have h0 : (cl.assign (0 : Fin 1)).1 = 0 := Nat.lt_one_iff.mp (cl.assign (0 : Fin 1)).isLt
      rw [h0, matDist_eq_getD]
      rfl
    change cl.cost facilityNoInst.clientFacDist ≤ 1 at hcost
    omega
  · rw [mem_metricKMeansFacility_iff]
    rintro ⟨-, -, -, cl, hcost⟩
    have hval : cl.cost (fun i j ↦ facilityNoInst.clientFacDist i j *
        facilityNoInst.clientFacDist i j) = 9 := by
      change ∑ x : Fin 1, matDist [[0, 3], [3, 0]] x.1 (1 + (cl.assign x).1) *
          matDist [[0, 3], [3, 0]] x.1 (1 + (cl.assign x).1) = 9
      rw [Fin.sum_univ_one]
      have h0 : (cl.assign (0 : Fin 1)).1 = 0 := Nat.lt_one_iff.mp (cl.assign (0 : Fin 1)).isLt
      rw [h0, matDist_eq_getD]
      rfl
    change cl.cost (fun i j ↦ facilityNoInst.clientFacDist i j *
      facilityNoInst.clientFacDist i j) ≤ 1 at hcost
    omega

/-- `setCoverToKMedianFacility p` always produces a genuine finite metric space. -/
theorem isMetricDist_setCoverToKMedianFacility (p : SetSystem × ℕ) :
    IsMetricDist (setCoverToKMedianFacility p).dist := by
  unfold setCoverToKMedianFacility
  dsimp only
  split_ifs
  · exact isMetricDist_facilityYesInst
  · exact isMetricDist_facilityNoInst
  · exact isMetricDist_setCoverMetricMatrix _ _

/-- Client count of `setCoverToKMedianFacility p` is at most `setCoverNumElements p`. -/
theorem numClients_setCoverToKMedianFacility_le (p : SetSystem × ℕ) :
    (setCoverToKMedianFacility p).numClients ≤ setCoverNumElements p := by
  unfold setCoverToKMedianFacility setCoverNumElements
  dsimp only
  split_ifs with h0
  · simp [facilityYesInst]
  · simp [facilityNoInst]; omega
  · exact le_rfl

/-- Client count of `deltaSetCoverToKMedianFacility Δ p` is at most `setCoverNumElements p + 1`. -/
theorem numClients_deltaSetCoverToKMedianFacility_le (Δ : ℕ) (p : SetSystem × ℕ) :
    (deltaSetCoverToKMedianFacility Δ p).numClients ≤ setCoverNumElements p + 1 := by
  unfold deltaSetCoverToKMedianFacility
  split_ifs
  · exact (numClients_setCoverToKMedianFacility_le p).trans (Nat.le_add_right _ _)
  · simp [facilityNoInst]

/-- Core equivalence (`main.tex:944-966`) for any cost function `f : ℕ → ℕ` with `f 1 = 1` and
`2 ≤ f 3` (simultaneously covering `$k$-median Facility Location` and `$k$-means Facility
Location`). -/
private theorem setCover_iff_facility_cost {S : SetSystem} {k : ℕ}
    (f : ℕ → ℕ) (hf1 : f 1 = 1) (hf3 : 2 ≤ f 3) :
    (S, k) ∈ SetCover ↔
      ∃ cl : FacilityClustering (Fin S.ground.eraseDups.length) (Fin S.sets.length) k,
        cl.cost (fun i j ↦ f (matDist (setCoverMetricMatrix S.ground.eraseDups S.sets)
          i.1 (S.ground.eraseDups.length + j.1))) ≤ S.ground.eraseDups.length := by
  classical
  set U := S.ground.eraseDups
  rw [mem_SetCover_iff]
  constructor
  · rintro ⟨C, hCcov, hCcard⟩
    have hcov_i : ∀ i : Fin U.length, ∃ j ∈ C, U[i.1] ∈ S.sets[j.1] := fun i ↦ by
      have hu : U[i.1] ∈ S.ground :=
        List.mem_eraseDups.mp (List.getElem_mem i.isLt)
      obtain ⟨j, hjC, huj⟩ := hCcov U[i.1] hu
      exact ⟨j, hjC, huj⟩
    let assign : Fin U.length → Fin S.sets.length := fun i ↦ (hcov_i i).choose
    let cl : FacilityClustering (Fin U.length) (Fin S.sets.length) k :=
      ⟨C, hCcard, assign, fun i ↦ (hcov_i i).choose_spec.1⟩
    refine ⟨cl, ?_⟩
    rw [FacilityClustering.cost_eq_sum]
    have hterm : ∀ i : Fin U.length,
        f (matDist (setCoverMetricMatrix U S.sets) i.1 (U.length + (cl.assign i).1)) = 1 := by
      intro i
      rw [matDist_setCoverMetricMatrix_cf U S.sets i.isLt (cl.assign i).isLt]
      have hmem : U[i.1] ∈ S.sets[(cl.assign i).1] := (hcov_i i).choose_spec.2
      simp [hmem, hf1]
    simp [hterm]
  · rintro ⟨cl, hcost⟩
    have hge1 : ∀ i : Fin U.length,
        1 ≤ f (matDist (setCoverMetricMatrix U S.sets) i.1 (U.length + (cl.assign i).1)) := by
      intro i
      rw [matDist_setCoverMetricMatrix_cf U S.sets i.isLt (cl.assign i).isLt]
      split_ifs <;> omega
    have heq1 : ∀ i : Fin U.length,
        f (matDist (setCoverMetricMatrix U S.sets) i.1 (U.length + (cl.assign i).1)) = 1 := by
      intro i
      by_contra hne
      have hge2 : 2 ≤ f (matDist (setCoverMetricMatrix U S.sets) i.1
          (U.length + (cl.assign i).1)) := by
        have := hge1 i; omega
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun x : Fin U.length ↦
          f (matDist (setCoverMetricMatrix U S.sets) x.1 (U.length + (cl.assign x).1)))
        (Finset.mem_univ i)
      have hrest : (Finset.univ.erase i).card ≤
          ∑ x ∈ Finset.univ.erase i,
            f (matDist (setCoverMetricMatrix U S.sets) x.1 (U.length + (cl.assign x).1)) := by
        calc (Finset.univ.erase i).card
            = ∑ _x ∈ Finset.univ.erase i, 1 := by simp
          _ ≤ ∑ x ∈ Finset.univ.erase i,
                f (matDist (setCoverMetricMatrix U S.sets) x.1 (U.length + (cl.assign x).1)) :=
              Finset.sum_le_sum fun x _ ↦ hge1 x
      have her := Finset.card_erase_add_one (Finset.mem_univ i)
      rw [Finset.card_univ, Fintype.card_fin] at her
      rw [FacilityClustering.cost_eq_sum] at hcost
      omega
    refine ⟨cl.centers, ?_, cl.card_centers_le⟩
    intro u hu
    have huU : u ∈ U := List.mem_eraseDups.mpr hu
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp huU
    let fi : Fin U.length := ⟨i, hi⟩
    have h1 := heq1 fi
    rw [matDist_setCoverMetricMatrix_cf U S.sets fi.isLt (cl.assign fi).isLt] at h1
    split_ifs at h1 with hmem
    · exact ⟨cl.assign fi, cl.assign_mem fi, decide_eq_true_eq.mp hmem⟩
    · omega

/-- Exact reduction equivalence of `setCoverToKMedianFacility` for `MetricKMedianFacility`,
`KMedianFacility`, and `MetricKMeansFacility`. -/
theorem setCoverToKMedianFacility_mem_iff (p : SetSystem × ℕ) :
    (p ∈ SetCover ↔ setCoverToKMedianFacility p ∈ MetricKMedianFacility) ∧
    (p ∈ SetCover ↔ setCoverToKMedianFacility p ∈ KMedianFacility) ∧
    (p ∈ SetCover ↔ setCoverToKMedianFacility p ∈ MetricKMeansFacility) := by
  obtain ⟨S, k⟩ := p
  have hmet := isMetricDist_setCoverToKMedianFacility (S, k)
  have hsub : setCoverToKMedianFacility (S, k) ∈ MetricKMedianFacility ↔
      setCoverToKMedianFacility (S, k) ∈ KMedianFacility := by
    rw [mem_metricKMedianFacility_iff, mem_kMedianFacility_iff]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hmet, h⟩⟩
  suffices h : (⟨S, k⟩ ∈ SetCover ↔ setCoverToKMedianFacility (S, k) ∈ MetricKMedianFacility) ∧
      (⟨S, k⟩ ∈ SetCover ↔ setCoverToKMedianFacility (S, k) ∈ MetricKMeansFacility) by
    exact ⟨h.1, h.1.trans hsub, h.2⟩
  unfold setCoverToKMedianFacility
  dsimp only
  split_ifs with hn0 hkm
  · have hsc : (S, k) ∈ SetCover := by
      rw [mem_SetCover_iff]
      refine ⟨∅, fun u hu ↦ ?_, Nat.zero_le k⟩
      have hu' : u ∈ S.ground.eraseDups := List.mem_eraseDups.mpr hu
      rw [List.length_eq_zero_iff.mp hn0] at hu'
      simp at hu'
    exact ⟨⟨fun _ ↦ facilityYesInst_mem.1, fun _ ↦ hsc⟩,
      ⟨fun _ ↦ facilityYesInst_mem.2, fun _ ↦ hsc⟩⟩
  · have hsc : (S, k) ∉ SetCover := by
      rw [mem_SetCover_iff]
      rintro ⟨C, hcov, hcard⟩
      obtain ⟨u, hu⟩ := List.exists_mem_of_length_pos (Nat.pos_of_ne_zero hn0)
      obtain ⟨j, hjC, _⟩ := hcov u (List.mem_eraseDups.mp hu)
      rcases hkm with hk0 | hm0
      · have hC0 : C = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp (hcard.trans_eq hk0))
        rw [hC0] at hjC; simp at hjC
      · have := j.isLt; omega
    exact ⟨⟨fun h ↦ absurd h hsc, fun h ↦ absurd h facilityNoInst_not_mem.1⟩,
      ⟨fun h ↦ absurd h hsc, fun h ↦ absurd h facilityNoInst_not_mem.2⟩⟩
  · push Not at hkm
    have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hkm.1
    have hmetM := isMetricDist_setCoverMetricMatrix S.ground.eraseDups S.sets
    have hlenM := length_setCoverMetricMatrix S.ground.eraseDups S.sets
    constructor
    · rw [mem_metricKMedianFacility_iff]
      simp only [hmetM, hlenM, hk, true_and]
      exact setCover_iff_facility_cost id rfl (by decide)
    · rw [mem_metricKMeansFacility_iff]
      simp only [hmetM, hlenM, hk, true_and]
      exact setCover_iff_facility_cost (fun t ↦ t * t) rfl (by decide)

/-- Exact reduction equivalence of `deltaSetCoverToKMedianFacility Δ` for `MetricKMedianFacility`,
`KMedianFacility`, and `MetricKMeansFacility`. -/
theorem deltaSetCoverToKMedianFacility_mem_iff (Δ : ℕ) (p : SetSystem × ℕ) :
    (p ∈ DeltaSetCover Δ ↔ deltaSetCoverToKMedianFacility Δ p ∈ MetricKMedianFacility) ∧
    (p ∈ DeltaSetCover Δ ↔ deltaSetCoverToKMedianFacility Δ p ∈ KMedianFacility) ∧
    (p ∈ DeltaSetCover Δ ↔ deltaSetCoverToKMedianFacility Δ p ∈ MetricKMeansFacility) := by
  unfold deltaSetCoverToKMedianFacility
  by_cases hbd : allSetsBoundedBool Δ p.1 = true
  · simp only [hbd, ↓reduceIte]
    have hbd' := (allSetsBoundedBool_eq_true_iff Δ p.1).mp hbd
    have hsc := setCoverToKMedianFacility_mem_iff p
    refine ⟨?_, ?_, ?_⟩
    · rw [mem_deltaSetCover_iff]; exact (and_iff_right hbd').trans hsc.1
    · rw [mem_deltaSetCover_iff]; exact (and_iff_right hbd').trans hsc.2.1
    · rw [mem_deltaSetCover_iff]; exact (and_iff_right hbd').trans hsc.2.2
  · simp only [hbd, Bool.false_eq_true, ↓reduceIte]
    have hnot : p ∉ DeltaSetCover Δ := fun h ↦
      hbd ((allSetsBoundedBool_eq_true_iff Δ p.1).mpr h.1)
    have hnoK : facilityNoInst ∉ KMedianFacility := fun h ↦
      facilityNoInst_not_mem.1 (by
        rw [mem_metricKMedianFacility_iff]
        exact ⟨isMetricDist_facilityNoInst, (mem_kMedianFacility_iff).mp h⟩)
    exact ⟨⟨fun h ↦ absurd h hnot, fun h ↦ absurd h facilityNoInst_not_mem.1⟩,
      ⟨fun h ↦ absurd h hnot, fun h ↦ absurd h hnoK⟩,
      ⟨fun h ↦ absurd h hnot, fun h ↦ absurd h facilityNoInst_not_mem.2⟩⟩

/-! ### Polynomial-Time Computability of the Reduction (`main.tex:969`) -/

private theorem computableInPolyTime_eraseDupsNat :
    ComputableInPolyTime (fun l : List ℕ ↦ l.eraseDups) (encList encNat) (encList encNat) := by
  have h := ComputableInPolyTime.eraseDupsByWithInput (encIn := encList encNat) (encA := encNat)
    (list := id) (r := fun _ a b ↦ decide (a = b)) (by fun_prop) (by fun_prop)
  refine h.of_enc_eq fun l ↦ congrArg (encList encNat) ?_
  rfl

private theorem computableInPolyTime_setCoverMetricMatrix :
    ComputableInPolyTime (fun p : List ℕ × List (List ℕ) ↦ setCoverMetricMatrix p.1 p.2)
      (encPair (encList encNat) (encList (encList encNat))) (encList (encList encNat)) := by
  have hlenU : ComputableInPolyTime (fun p : List ℕ × List (List ℕ) ↦ p.1.length)
      (encPair (encList encNat) (encList (encList encNat))) encUnary := by fun_prop
  have hlenS : ComputableInPolyTime (fun p : List ℕ × List (List ℕ) ↦ p.2.length)
      (encPair (encList encNat) (encList (encList encNat))) encUnary := by fun_prop
  have hrangeU : ComputableInPolyTime (fun p : List ℕ × List (List ℕ) ↦ List.range p.1.length)
      (encPair (encList encNat) (encList (encList encNat))) (encList encUnary) :=
    ComputableInPolyTime.unary_range' hlenU
  have hrangeS : ComputableInPolyTime (fun p : List ℕ × List (List ℕ) ↦ List.range p.2.length)
      (encPair (encList encNat) (encList (encList encNat))) (encList encUnary) :=
    ComputableInPolyTime.unary_range' hlenS
  have hclientRow : ComputableInPolyTime
      (fun q : (List ℕ × List (List ℕ)) × ℕ ↦
        (List.range q.1.1.length).map (fun i' ↦ if q.2 = i' then 0 else 2) ++
          q.1.2.map (fun A ↦ if decide (q.1.1.getD q.2 0 ∈ A) then 1 else 3))
      (encPair (encPair (encList encNat) (encList (encList encNat))) encUnary)
      (encList encNat) := by
    have hleft : ComputableInPolyTime
        (fun q : (List ℕ × List (List ℕ)) × ℕ ↦
          (List.range q.1.1.length).map fun i' ↦ if q.2 = i' then 0 else 2)
        (encPair (encPair (encList encNat) (encList (encList encNat))) encUnary)
        (encList encNat) := by
      refine ComputableInPolyTime.mapWithInput (hrangeU.comp (by fun_prop)) ?_
      have heq : ComputableInPolyTime
          (fun r : ((List ℕ × List (List ℕ)) × ℕ) × ℕ ↦ decide (r.1.2 = r.2))
          (encPair (encPair (encPair (encList encNat) (encList (encList encNat))) encUnary)
            encUnary) encBool := by fun_prop
      exact (ComputableInPolyTime.ite' heq (const 0) (const 2)).of_enc_eq fun r ↦
        congrArg encNat (by simp)
    have hright : ComputableInPolyTime
        (fun q : (List ℕ × List (List ℕ)) × ℕ ↦
          q.1.2.map fun A ↦ if decide (q.1.1.getD q.2 0 ∈ A) then 1 else 3)
        (encPair (encPair (encList encNat) (encList (encList encNat))) encUnary)
        (encList encNat) := by
      refine ComputableInPolyTime.mapWithInput (by fun_prop) ?_
      have hmemAny : ComputableInPolyTime
          (fun r : ((List ℕ × List (List ℕ)) × ℕ) × List ℕ ↦
            r.2.any fun x ↦ decide (x = r.1.1.1.getD r.1.2 0))
          (encPair (encPair (encPair (encList encNat) (encList (encList encNat))) encUnary)
            (encList encNat)) encBool := by
        refine ComputableInPolyTime.anyWithInput (by fun_prop) ?_
        exact ComputableInPolyTime.decide_eq' (by fun_prop) (by fun_prop)
      have hmem : ComputableInPolyTime
          (fun r : ((List ℕ × List (List ℕ)) × ℕ) × List ℕ ↦
            decide (r.1.1.1.getD r.1.2 0 ∈ r.2))
          (encPair (encPair (encPair (encList encNat) (encList (encList encNat))) encUnary)
            (encList encNat)) encBool := by
        refine hmemAny.of_enc_eq fun r ↦ congrArg encBool ?_
        rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_eq]
        simp only [decide_eq_true_eq, exists_eq_right]
      exact ComputableInPolyTime.ite' hmem (const 1) (const 3)
    exact ComputableInPolyTime.listAppend' hleft hright
  have hfacRow : ComputableInPolyTime
      (fun q : (List ℕ × List (List ℕ)) × ℕ ↦
        q.1.1.map (fun u ↦ if decide (u ∈ q.1.2.getD q.2 []) then 1 else 3) ++
          (List.range q.1.2.length).map (fun j' ↦ if q.2 = j' then 0 else 2))
      (encPair (encPair (encList encNat) (encList (encList encNat))) encUnary)
      (encList encNat) := by
    have hleft : ComputableInPolyTime
        (fun q : (List ℕ × List (List ℕ)) × ℕ ↦
          q.1.1.map fun u ↦ if decide (u ∈ q.1.2.getD q.2 []) then 1 else 3)
        (encPair (encPair (encList encNat) (encList (encList encNat))) encUnary)
        (encList encNat) := by
      refine ComputableInPolyTime.mapWithInput (by fun_prop) ?_
      have hmemAny : ComputableInPolyTime
          (fun r : ((List ℕ × List (List ℕ)) × ℕ) × ℕ ↦
            (r.1.1.2.getD r.1.2 []).any fun x ↦ decide (x = r.2))
          (encPair (encPair (encPair (encList encNat) (encList (encList encNat))) encUnary)
            encNat) encBool := by
        refine ComputableInPolyTime.anyWithInput (by fun_prop) ?_
        exact ComputableInPolyTime.decide_eq' (by fun_prop) (by fun_prop)
      have hmem : ComputableInPolyTime
          (fun r : ((List ℕ × List (List ℕ)) × ℕ) × ℕ ↦
            decide (r.2 ∈ r.1.1.2.getD r.1.2 []))
          (encPair (encPair (encPair (encList encNat) (encList (encList encNat))) encUnary)
            encNat) encBool := by
        refine hmemAny.of_enc_eq fun r ↦ congrArg encBool ?_
        rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_eq]
        simp only [decide_eq_true_eq, exists_eq_right]
      exact ComputableInPolyTime.ite' hmem (const 1) (const 3)
    have hright : ComputableInPolyTime
        (fun q : (List ℕ × List (List ℕ)) × ℕ ↦
          (List.range q.1.2.length).map fun j' ↦ if q.2 = j' then 0 else 2)
        (encPair (encPair (encList encNat) (encList (encList encNat))) encUnary)
        (encList encNat) := by
      refine ComputableInPolyTime.mapWithInput (hrangeS.comp (by fun_prop)) ?_
      have heq : ComputableInPolyTime
          (fun r : ((List ℕ × List (List ℕ)) × ℕ) × ℕ ↦ decide (r.1.2 = r.2))
          (encPair (encPair (encPair (encList encNat) (encList (encList encNat))) encUnary)
            encUnary) encBool := by fun_prop
      exact (ComputableInPolyTime.ite' heq (const 0) (const 2)).of_enc_eq fun r ↦
        congrArg encNat (by simp)
    exact ComputableInPolyTime.listAppend' hleft hright
  exact (ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.mapWithInput hrangeU hclientRow)
    (ComputableInPolyTime.mapWithInput hrangeS hfacRow)).of_enc_eq fun _ ↦ rfl

/-- `setCoverToKMedianFacility` is computable in polynomial time (`main.tex:969`). -/
theorem computableInPolyTime_setCoverToKMedianFacility :
    ComputableInPolyTime setCoverToKMedianFacility encSetCover encKMedianFacility := by
  have hU : ComputableInPolyTime (fun p : SetSystem × ℕ ↦ p.1.ground.eraseDups)
      encSetCover (encList encNat) :=
    computableInPolyTime_eraseDupsNat.comp (by fun_prop)
  have hS : ComputableInPolyTime (fun p : SetSystem × ℕ ↦ p.1.sets)
      encSetCover (encList (encList encNat)) := by fun_prop
  have hnB : ComputableInPolyTime (fun p : SetSystem × ℕ ↦ p.1.ground.eraseDups.length)
      encSetCover encNat :=
    ComputableInPolyTime.unary_to_binary.comp ((ComputableInPolyTime.length_list encNat).comp hU)
  have hmB : ComputableInPolyTime (fun p : SetSystem × ℕ ↦ p.1.sets.length)
      encSetCover encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length_list (encList encNat)).comp hS)
  have hkB : ComputableInPolyTime (fun p : SetSystem × ℕ ↦ p.2) encSetCover encNat := by fun_prop
  have hmat : ComputableInPolyTime
      (fun p : SetSystem × ℕ ↦ setCoverMetricMatrix p.1.ground.eraseDups p.1.sets)
      encSetCover (encList (encList encNat)) :=
    computableInPolyTime_setCoverMetricMatrix.comp (hU.prod hS)
  have hmain : ComputableInPolyTime
      (fun p : SetSystem × ℕ ↦
        KMedianFacilityInstance.mk p.1.ground.eraseDups.length p.1.sets.length
          (setCoverMetricMatrix p.1.ground.eraseDups p.1.sets) p.2 p.1.ground.eraseDups.length)
      encSetCover encKMedianFacility :=
    encKMedianFacility_mk_polyTime hnB hmB hmat hkB hnB
  have hc1 : ComputableInPolyTime
      (fun p : SetSystem × ℕ ↦ decide (p.1.ground.eraseDups.length = 0))
      encSetCover encBool :=
    ComputableInPolyTime.decide_eq' hnB (const 0)
  have hc2 : ComputableInPolyTime
      (fun p : SetSystem × ℕ ↦ decide (p.2 = 0) || decide (p.1.sets.length = 0))
      encSetCover encBool :=
    ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.decide_eq' hkB (const 0))
      (ComputableInPolyTime.decide_eq' hmB (const 0))
  have hfull := ComputableInPolyTime.ite' hc1 (const facilityYesInst)
    (ComputableInPolyTime.ite' hc2 (const facilityNoInst) hmain)
  refine hfull.of_enc_eq fun p ↦ congrArg encKMedianFacility ?_
  unfold setCoverToKMedianFacility
  simp only [Bool.or_eq_true, decide_eq_true_eq]

/-- `allSetsBoundedBool Δ` is computable in polynomial time. -/
theorem computableInPolyTime_allSetsBoundedBool (Δ : ℕ) :
    ComputableInPolyTime (allSetsBoundedBool Δ) encSetSystem encBool := by
  have hstep : ComputableInPolyTime
      (fun q : SetSystem × List ℕ ↦ decide (q.2.eraseDups.length ≤ Δ))
      (encPair encSetSystem (encList encNat)) encBool := by
    have hlen : ComputableInPolyTime (fun q : SetSystem × List ℕ ↦ q.2.eraseDups.length)
        (encPair encSetSystem (encList encNat)) encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.length_list encNat).comp
          (computableInPolyTime_eraseDupsNat.comp (by fun_prop)))
    exact ComputableInPolyTime.binary_le' hlen (const Δ)
  exact (ComputableInPolyTime.allWithInput (by fun_prop) hstep).of_enc_eq fun _ ↦ rfl

/-- `deltaSetCoverToKMedianFacility Δ` is computable in polynomial time. -/
theorem computableInPolyTime_deltaSetCoverToKMedianFacility (Δ : ℕ) :
    ComputableInPolyTime (deltaSetCoverToKMedianFacility Δ) encSetCover encKMedianFacility :=
  (ComputableInPolyTime.ite'
    ((computableInPolyTime_allSetsBoundedBool Δ).comp (by fun_prop))
    computableInPolyTime_setCoverToKMedianFacility
    (const facilityNoInst)).of_enc_eq fun _ ↦ rfl

/-! ### Theorem 3: SeCoCo Hardness of Facility-Location Clustering (`main.tex:928-973`) -/

private theorem solvesWithErrorInExpTime_mono_exp {α : Type} {enc : α ↪ List Bool}
    {Q : PromiseProblem α} {E : ErrorModel} {μ : α → ℕ} {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂)
    (h : SolvesWithErrorInExpTime Q enc E μ δ₁) :
    SolvesWithErrorInExpTime Q enc E μ δ₂ := by
  obtain ⟨e, he⟩ := h
  refine ⟨e, he.mono 1 (fun a ↦ ?_) (fun _ ↦ by positivity)⟩
  have hexp : (2 : ℝ) ^ (δ₁ * μ a) ≤ (2 : ℝ) ^ (δ₂ * μ a) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg _))
  have hmul : (2 : ℝ) ^ (δ₁ * μ a) * (((enc a).length : ℝ) + 1) ^ e ≤
      (2 : ℝ) ^ (δ₂ * μ a) * (((enc a).length : ℝ) + 1) ^ e :=
    mul_le_mul_of_nonneg_right hexp (by positivity)
  push_cast
  linarith

/-- Unconditional randomized exponential-time transfer from `MetricKMedianFacility` to
`DeltaSetCover Δ` (`main.tex:969-971`). -/
theorem deltaSetCover_solvesWithError_of_metricKMedianFacility {Δ : ℕ} {E : ErrorModel}
    {δ : ℝ} (hδ : 0 ≤ δ)
    (h : SolvesWithErrorInExpTime (PromiseProblem.ofSet MetricKMedianFacility) encKMedianFacility
      E KMedianFacilityInstance.numClients δ) :
    SolvesWithErrorInExpTime (PromiseProblem.ofSet (DeltaSetCover Δ)) encSetCover
      E setCoverNumElements δ := by
  have htr := h.of_promiseReduction
    (X := PromiseProblem.ofSet (DeltaSetCover Δ)) (μA := setCoverNumElements)
    (computableInPolyTime_deltaSetCoverToKMedianFacility Δ)
    (fun p hp ↦ (deltaSetCoverToKMedianFacility_mem_iff Δ p).1.mp hp)
    (fun p hp ↦ fun hmem ↦ hp ((deltaSetCoverToKMedianFacility_mem_iff Δ p).1.mpr hmem))
    (c := 1) (fun p ↦ by
      have := numClients_deltaSetCoverToKMedianFacility_le Δ p; omega) hδ
  simpa only [Nat.cast_one, one_mul] using htr

/-- Unconditional randomized exponential-time transfer from `MetricKMeansFacility` to
`DeltaSetCover Δ` (`main.tex:973`). -/
theorem deltaSetCover_solvesWithError_of_metricKMeansFacility {Δ : ℕ} {E : ErrorModel}
    {δ : ℝ} (hδ : 0 ≤ δ)
    (h : SolvesWithErrorInExpTime (PromiseProblem.ofSet MetricKMeansFacility) encKMedianFacility
      E KMedianFacilityInstance.numClients δ) :
    SolvesWithErrorInExpTime (PromiseProblem.ofSet (DeltaSetCover Δ)) encSetCover
      E setCoverNumElements δ := by
  have htr := h.of_promiseReduction
    (X := PromiseProblem.ofSet (DeltaSetCover Δ)) (μA := setCoverNumElements)
    (computableInPolyTime_deltaSetCoverToKMedianFacility Δ)
    (fun p hp ↦ (deltaSetCoverToKMedianFacility_mem_iff Δ p).2.2.mp hp)
    (fun p hp ↦ fun hmem ↦ hp ((deltaSetCoverToKMedianFacility_mem_iff Δ p).2.2.mpr hmem))
    (c := 1) (fun p ↦ by
      have := numClients_deltaSetCoverToKMedianFacility_le Δ p; omega) hδ
  simpa only [Nat.cast_one, one_mul] using htr

private theorem not_solvesWithError_of_SeCoCo_reduction
    {A : Set KMedianFacilityInstance} (hSeCoCo : SetCoverConjecture) {ε : ℝ} (hε : 0 < ε)
    (hred : ∀ {Δ : ℕ} {δ : ℝ}, 0 ≤ δ →
      SolvesWithErrorInExpTime (PromiseProblem.ofSet A) encKMedianFacility
        ErrorModel.bounded KMedianFacilityInstance.numClients δ →
      SolvesWithErrorInExpTime (PromiseProblem.ofSet (DeltaSetCover Δ)) encSetCover
        ErrorModel.bounded setCoverNumElements δ) :
    ¬ SolvesWithErrorInExpTime (PromiseProblem.ofSet A) encKMedianFacility
        ErrorModel.bounded KMedianFacilityInstance.numClients (1 - ε) := by
  intro h
  set ε' : ℝ := min ε (1 / 2)
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hδ'_nn : 0 ≤ 1 - ε' := by linarith [min_le_right ε (1 / 2 : ℝ)]
  have hδ_le : 1 - ε ≤ 1 - ε' := by linarith [min_le_left ε (1 / 2 : ℝ)]
  obtain ⟨Δ, -, hnot⟩ := hSeCoCo ε' hε'_pos
  exact hnot (hred hδ'_nn (solvesWithErrorInExpTime_mono_exp hδ_le h))

private theorem not_decidableInExpTime_of_not_solvesWithError
    {A : Set KMedianFacilityInstance} {ε : ℝ} (hε : 0 < ε)
    (hrand : ∀ {ε' : ℝ}, 0 < ε' →
      ¬ SolvesWithErrorInExpTime (PromiseProblem.ofSet A) encKMedianFacility
          ErrorModel.bounded KMedianFacilityInstance.numClients (1 - ε')) :
    ¬ DecidableInExpTime A encKMedianFacility KMedianFacilityInstance.numClients (1 - ε) := by
  intro h
  set ε' : ℝ := min ε (1 / 2)
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hδ'_nn : 0 ≤ 1 - ε' := by linarith [min_le_right ε (1 / 2 : ℝ)]
  have hδ_le : 1 - ε ≤ 1 - ε' := by linarith [min_le_left ε (1 / 2 : ℝ)]
  have hdet : DecidableInExpTime A encKMedianFacility KMedianFacilityInstance.numClients
      (1 - ε') := h.mono hδ_le
  have hprom : SolvesPromiseInExpTime (PromiseProblem.ofSet A)
      encKMedianFacility KMedianFacilityInstance.numClients (1 - ε') :=
    (solvesPromiseInExpTime_ofSet_iff).mpr hdet
  exact hrand hε'_pos (hprom.solvesWithErrorInExpTime hδ'_nn ErrorModel.bounded)

/-- **Theorem 3 (`main.tex:928-930`) — randomized bounded-error form**: Assuming the Set Cover
Conjecture (`SetCoverConjecture`), for every fixed `ε > 0`, no randomized bounded-error algorithm
solves `MetricKMedianFacility` in time `O(2^{(1 - ε) n} · poly(L))`, where `n` is the number of
clients. -/
theorem metricKMedianFacility_not_solvesWithError_of_SeCoCo
    (hSeCoCo : SetCoverConjecture) {ε : ℝ} (hε : 0 < ε) :
    ¬ SolvesWithErrorInExpTime (PromiseProblem.ofSet MetricKMedianFacility) encKMedianFacility
        ErrorModel.bounded KMedianFacilityInstance.numClients (1 - ε) :=
  not_solvesWithError_of_SeCoCo_reduction hSeCoCo hε fun hδ h ↦
    deltaSetCover_solvesWithError_of_metricKMedianFacility hδ h

/-- **Theorem 3 (`main.tex:928-930`) — deterministic form**: Assuming SeCoCo, for every fixed
`ε > 0`, `MetricKMedianFacility` is not decidable in deterministic time
`O(2^{(1 - ε) n} · poly(L))`. -/
theorem metricKMedianFacility_not_decidableInExpTime_of_SeCoCo
    (hSeCoCo : SetCoverConjecture) {ε : ℝ} (hε : 0 < ε) :
    ¬ DecidableInExpTime MetricKMedianFacility encKMedianFacility
        KMedianFacilityInstance.numClients (1 - ε) :=
  not_decidableInExpTime_of_not_solvesWithError hε fun hε' ↦
    metricKMedianFacility_not_solvesWithError_of_SeCoCo hSeCoCo hε'

/-- **Theorem 3 (`main.tex:928-930`) for general `KMedianFacility`** (randomized bounded-error):
follows immediately since `setCoverToKMedianFacility` always outputs a metric instance. -/
theorem kMedianFacility_not_solvesWithError_of_SeCoCo
    (hSeCoCo : SetCoverConjecture) {ε : ℝ} (hε : 0 < ε) :
    ¬ SolvesWithErrorInExpTime (PromiseProblem.ofSet KMedianFacility) encKMedianFacility
        ErrorModel.bounded KMedianFacilityInstance.numClients (1 - ε) :=
  not_solvesWithError_of_SeCoCo_reduction hSeCoCo hε fun {Δ _} hδ h ↦ by
    have htr := h.of_promiseReduction
      (X := PromiseProblem.ofSet (DeltaSetCover Δ)) (μA := setCoverNumElements)
      (computableInPolyTime_deltaSetCoverToKMedianFacility Δ)
      (fun p hp ↦ (deltaSetCoverToKMedianFacility_mem_iff Δ p).2.1.mp hp)
      (fun p hp ↦ fun hmem ↦ hp ((deltaSetCoverToKMedianFacility_mem_iff Δ p).2.1.mpr hmem))
      (c := 1) (fun p ↦ by
        have := numClients_deltaSetCoverToKMedianFacility_le Δ p; omega) hδ
    simpa only [Nat.cast_one, one_mul] using htr

/-- **Theorem 3 (`main.tex:973`) for `$k$-means Facility Location`** (randomized bounded-error):
Assuming SeCoCo, for every fixed `ε > 0`, no randomized bounded-error algorithm solves
`MetricKMeansFacility` in time `O(2^{(1 - ε) n} · poly(L))`. -/
theorem metricKMeansFacility_not_solvesWithError_of_SeCoCo
    (hSeCoCo : SetCoverConjecture) {ε : ℝ} (hε : 0 < ε) :
    ¬ SolvesWithErrorInExpTime (PromiseProblem.ofSet MetricKMeansFacility) encKMedianFacility
        ErrorModel.bounded KMedianFacilityInstance.numClients (1 - ε) :=
  not_solvesWithError_of_SeCoCo_reduction hSeCoCo hε fun hδ h ↦
    deltaSetCover_solvesWithError_of_metricKMeansFacility hδ h

/-- **Theorem 3 (`main.tex:973`) for `$k$-means Facility Location`** (deterministic form). -/
theorem metricKMeansFacility_not_decidableInExpTime_of_SeCoCo
    (hSeCoCo : SetCoverConjecture) {ε : ℝ} (hε : 0 < ε) :
    ¬ DecidableInExpTime MetricKMeansFacility encKMedianFacility
        KMedianFacilityInstance.numClients (1 - ε) :=
  not_decidableInExpTime_of_not_solvesWithError hε fun hε' ↦
    metricKMeansFacility_not_solvesWithError_of_SeCoCo hSeCoCo hε'

/-- Non-degenerate concrete witness for `setCoverToKMedianFacility`: on the 3-element universe
`{0, 1, 2}` with sets `{0, 1}` and `{1, 2}`, `k = 2` is a YES instance of `2`-Set Cover (hence maps
into both `MetricKMedianFacility` and `MetricKMeansFacility`), while `k = 1` is a NO instance. -/
theorem witness_setCoverToKMedianFacility_nondegenerate :
    let S : SetSystem := ⟨[0, 1, 2], [[0, 1], [1, 2]]⟩
    deltaSetCoverToKMedianFacility 2 (S, 2) ∈ MetricKMedianFacility ∧
      deltaSetCoverToKMedianFacility 2 (S, 2) ∈ MetricKMeansFacility ∧
      deltaSetCoverToKMedianFacility 2 (S, 1) ∉ MetricKMedianFacility ∧
      deltaSetCoverToKMedianFacility 2 (S, 1) ∉ MetricKMeansFacility := by
  intro S
  have hbd : ∀ A ∈ S.sets, A.toFinset.card ≤ 2 := by
    intro A hA
    simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hA
    rcases hA with rfl | rfl <;> decide
  have hyes : (S, 2) ∈ DeltaSetCover 2 := by
    refine ⟨hbd, Finset.univ, ?_, by decide⟩
    intro u hu
    simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact ⟨0, Finset.mem_univ _, by simp [S]⟩
    · exact ⟨0, Finset.mem_univ _, by simp [S]⟩
    · exact ⟨1, Finset.mem_univ _, by simp [S]⟩
  have hno : (S, 1) ∉ DeltaSetCover 2 := by
    rintro ⟨-, C, hcov, hcard⟩
    obtain ⟨i0, hi0, h0⟩ := hcov 0 (by simp [S])
    obtain ⟨i2, hi2, h2⟩ := hcov 2 (by simp [S])
    have heq : i0 = i2 := Finset.card_le_one.mp hcard i0 hi0 i2 hi2
    subst heq
    fin_cases i0 <;> simp [S] at h0 h2
  exact ⟨(deltaSetCoverToKMedianFacility_mem_iff 2 (S, 2)).1.mp hyes,
    (deltaSetCoverToKMedianFacility_mem_iff 2 (S, 2)).2.2.mp hyes,
    fun h ↦ hno ((deltaSetCoverToKMedianFacility_mem_iff 2 (S, 1)).1.mpr h),
    fun h ↦ hno ((deltaSetCoverToKMedianFacility_mem_iff 2 (S, 1)).2.2.mpr h)⟩

end Papers.arxiv_2208_06847
