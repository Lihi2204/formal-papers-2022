module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuxuan Wang, Jinyao Xie, Jiongzhi Zheng,
   Kun He, "An Efficient Algorithm for the Partitioning Min-Max Weighted Matching Problem",
   arXiv:2201.10049, https://arxiv.org/abs/2201.10049. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.MaxFlow.Hungarian
public import Papers.arxiv_2201_10049.KM
public import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The KM-M Algorithm, Theorem 5.1, and Witnesses (`arXiv:2201.10049`, Sections 5.2 & 6.1)

Formalizes the incremental Kuhn–Munkres matching algorithm **KM-M** (Algorithm 4,
`main.tex:591-610`), its main correctness proof (**Theorem 5.1**, `thm:km-m`, `main.tex:666-680`),
the `CslibFrontier.Algorithms.Lean.MaxFlow.Hungarian` (`hgPhase`) bridge, the rectangular-to-square
zero-padding reduction (`main.tex:689`), the unpadded rectangular (`n₁ < n₂`) counterexample, and
non-degenerate intended-domain witnesses.

## Main definitions

* `updateEdgeWeight`: single-edge weight modification `c_{uv} ↦ c'_{uv}`.
* `unmatchLeft`: removes the matched edge incident to left vertex `u` (`Π \ {e_{uv}}`).
* `kmMRematch`, `kmM`: Algorithm 4 (`KM-M`, `main.tex:591-610`).
* `kmMHgPhase`: single-phase KM-M rematching directly via `Cslib.Algorithms.Lean.MaxFlow.hgPhase`.
* `padRectGraph`, `padRectCost`: zero-weight padding reduction from `n₁ ≤ n₂` to `n₂ × n₂`
  (`main.tex:689`).
* `kmRectAlgorithm`, `kmMRectRematch`: literal unpadded rectangular KM / KM-M on `Fin m × Fin r`
  used to witness the necessity of `n₁ = n₂` (or padding) for literal Algorithm 4.

## Main results

* `kmOuter_unmatchLeft_of_weight_decrease`: dual feasibility and remaining-edge tightness survive
  unmatching `e_{uv}` after decreasing its maximization weight (increasing its cost,
  `main.tex:673`).
* `maxWeightPerfectMatching_le_of_edge_decrease`, `minCostPerfectMatching_ge_of_edge_increase`:
  monotonicity of optimal matching value under single-edge weight degradation (`main.tex:677-678`).
* `kmM_correct_maxWeight`, `kmM_correct_minCost`, `kmM_correct_hundred_cmax`: **Theorem 5.1**
  (`thm:km-m`, `main.tex:666-669`) for general ordered abelian groups (`ℚ`, `ℤ`, `ℝ`), arbitrary
  complete or sparse square bipartite graphs, and the exact `10² c_max` update of `MP_{KM-M}`.
* `kmM_hgPhase_correct`: Theorem 5.1 directly on `Cslib.Algorithms.Lean.MaxFlow.hgPhase`.
* `rectangular_to_square_padding_minCost`: exact cost-preserving reduction from `n₁ ≤ n₂` to
  `n₂ × n₂` (`main.tex:689`).
* `unpadded_rectangular_kmM_suboptimal`: compiling `2 × 3` counterexample showing literal unpadded
  rectangular KM-M returns cost `15 > 11`.
* `kmM_sparse_3x3_witness`, `pmmwm_nonvacuity_witness`: unconditional non-degenerate witnesses.
-/

public section

namespace Papers.arxiv_2201_10049

open Cslib.Algorithms.Lean.MaxFlow

/-! ### Edge-weight update and Algorithm 4 (`KM-M`, `main.tex:591-610`) -/

section KMMAlgorithm

variable {L R α : Type*}

/-- Update the weight (or cost) of a single pair `(u, v)` to `wNew`, leaving all other edges
unchanged (`main.tex:668`). -/
@[expose] def updateEdgeWeight [DecidableEq L] [DecidableEq R]
    (w : L × R → α) (u : L) (v : R) (wNew : α) : L × R → α :=
  fun e => if e = (u, v) then wNew else w e

@[simp]
theorem updateEdgeWeight_self [DecidableEq L] [DecidableEq R]
    (w : L × R → α) (u : L) (v : R) (wNew : α) :
    updateEdgeWeight w u v wNew (u, v) = wNew := by
  simp [updateEdgeWeight]

theorem updateEdgeWeight_ne [DecidableEq L] [DecidableEq R]
    (w : L × R → α) {u : L} {v : R} (wNew : α) {e : L × R} (hne : e ≠ (u, v)) :
    updateEdgeWeight w u v wNew e = w e := by
  simp [updateEdgeWeight, hne]

variable {n : ℕ}

/-- Remove the edge incident to left vertex `u` from a mate table (`Π ← Π \ {e_{uv}}`,
Algorithm 4 lines 3–4, `main.tex:599-600`). -/
@[expose] def unmatchLeft (mate : Fin n → Option (Fin n)) (u : Fin n) : Fin n → Option (Fin n) :=
  fun j => if mate j = some u then none else mate j

theorem unmatchLeft_eq_update {G : Fin n × Fin n → Bool} {mate : Fin n → Option (Fin n)}
    (hM : IsMatching G (kmMatching mate)) {u v : Fin n} (huv : mate v = some u) :
    unmatchLeft mate u = Function.update mate v none := by
  funext j
  unfold unmatchLeft
  rcases eq_or_ne j v with rfl | hne
  · simp [huv]
  · rw [Function.update_of_ne hne]
    split_ifs with hju
    · exact absurd (hM.2.1 u j v (mem_kmMatching.mpr hju) (mem_kmMatching.mpr huv)) hne
    · rfl

theorem kmMatching_unmatchLeft {G : Fin n × Fin n → Bool} {mate : Fin n → Option (Fin n)}
    (hM : IsMatching G (kmMatching mate)) {u v : Fin n} (huv : mate v = some u) :
    kmMatching (unmatchLeft mate u) = (kmMatching mate).erase (u, v) := by
  rw [unmatchLeft_eq_update hM huv]
  ext ⟨i, j⟩
  rw [mem_kmMatching, Finset.mem_erase, mem_kmMatching]
  rcases eq_or_ne j v with rfl | hne
  · simp only [Function.update_self, reduceCtorEq, false_iff, not_and]
    intro hne' hm
    exact hne' (Prod.ext (Option.some.inj (hm.symm.trans huv)) rfl)
  · rw [Function.update_of_ne hne]
    have hpair : (i, j) ≠ (u, v) := fun h => hne (congrArg Prod.snd h)
    simp [hpair]

theorem matchedLeft_unmatchLeft {G : Fin n × Fin n → Bool} {mate : Fin n → Option (Fin n)}
    (hM : IsMatching G (kmMatching mate)) {u v : Fin n} (huv : mate v = some u) :
    matchedLeft (kmMatching (unmatchLeft mate u)) = (matchedLeft (kmMatching mate)).erase u := by
  rw [kmMatching_unmatchLeft hM huv]
  ext i
  rw [mem_matchedLeft, Finset.mem_erase, mem_matchedLeft]
  constructor
  · rintro ⟨j, hj⟩
    rw [Finset.mem_erase] at hj
    refine ⟨fun heq => hj.1 (Prod.ext heq ?_), j, hj.2⟩
    subst heq
    exact hM.2.1 i j v hj.2 (mem_kmMatching.mpr huv)
  · rintro ⟨hne, j, hj⟩
    exact ⟨j, Finset.mem_erase.mpr ⟨fun heq => hne (congrArg Prod.fst heq), hj⟩⟩

variable [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α]

/-- Incremental single-vertex rematching core of KM-M: unmatch `u` and run one `kmMatch` phase
on `(G, w')` reusing the previous labels `(prev.exU, prev.exV)` (Algorithm 4 lines 3–4,
`main.tex:599-600`). -/
@[expose] def kmMRematch (G : Fin n × Fin n → Bool) (w' : Fin n × Fin n → α)
    (prev : KMOutput n α) (u : Fin n) : KMOutput n α :=
  let mate' := unmatchLeft prev.mate u
  let s := kmMatch G w' prev.exU prev.exV mate' u
  { matching := kmMatching s.mate, mate := s.mate, exU := s.exU, exV := s.exV }

/-- **Algorithm 4 (`KM-M`, `main.tex:591-610`)**: if `prev.matching` is nonempty, unmatch `u` and
rematch only `u` via `kmMRematch`; otherwise run the full KM algorithm `kmAlgorithm G w'`. -/
@[expose] def kmM (G : Fin n × Fin n → Bool) (w' : Fin n × Fin n → α)
    (prev : KMOutput n α) (u : Fin n) : KMOutput n α :=
  if prev.matching.Nonempty then kmMRematch G w' prev u else kmAlgorithm G w'

end KMMAlgorithm

/-! ### Proof of Theorem 5.1 (`thm:km-m`, `main.tex:666-680`) -/

section Theorem5_1

variable {n : ℕ} {α : Type*} [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α]

omit [IsOrderedAddMonoid α] in
/-- **Proof Step 1 of Theorem 5.1 (`main.tex:673`)**: when the maximization weight of a single
matched edge `(u, v) ∈ Π` is decreased (`wNew ≤ w (u, v)`, equivalently cost is increased) and
`(u, v)` is removed from `Π`, the previous feasible label `(exU, exV)` remains feasible for the
updated weights and every remaining matched edge stays tight, leaving only `u` unmatched. -/
theorem kmOuter_unmatchLeft_of_weight_decrease
    {G : Fin n × Fin n → Bool} {w : Fin n × Fin n → α}
    {exU exV : Fin n → α} {mate : Fin n → Option (Fin n)}
    (h : KMOuter G w exU exV mate) {u v : Fin n} (huv : mate v = some u)
    {wNew : α} (hle : wNew ≤ w (u, v)) :
    let w' := updateEdgeWeight w u v wNew
    let mate' := unmatchLeft mate u
    KMOuter G w' exU exV mate' ∧
      u ∉ matchedLeft (kmMatching mate') ∧
      insert u (matchedLeft (kmMatching mate')) = matchedLeft (kmMatching mate) := by
  have hmatch' : IsMatching G (kmMatching (unmatchLeft mate u)) := by
    rw [kmMatching_unmatchLeft h.matching huv]
    refine ⟨fun e he => h.matching.1 e (Finset.mem_of_mem_erase he),
      fun i j₁ j₂ h₁ h₂ =>
        h.matching.2.1 i j₁ j₂ (Finset.mem_of_mem_erase h₁) (Finset.mem_of_mem_erase h₂),
      fun i₁ i₂ j h₁ h₂ =>
        h.matching.2.2 i₁ i₂ j (Finset.mem_of_mem_erase h₁) (Finset.mem_of_mem_erase h₂)⟩
  have hfeas' : IsFeasibleLabel G (updateEdgeWeight w u v wNew) exU exV := by
    intro i j hG
    rcases eq_or_ne (i, j) (u, v) with heq | hne
    · cases heq
      rw [updateEdgeWeight_self]
      exact hle.trans (h.feas u v hG)
    · rw [updateEdgeWeight_ne w wNew hne]
      exact h.feas i j hG
  have htight' : ∀ i j, unmatchLeft mate u j = some i →
      exU i + exV j = updateEdgeWeight w u v wNew (i, j) := by
    intro i j hm
    have hmem : (i, j) ∈ (kmMatching mate).erase (u, v) := by
      rw [← kmMatching_unmatchLeft h.matching huv]
      exact mem_kmMatching.mpr hm
    rw [Finset.mem_erase, mem_kmMatching] at hmem
    rw [updateEdgeWeight_ne w wNew hmem.1]
    exact h.tight i j hmem.2
  have hu_mem : u ∈ matchedLeft (kmMatching mate) :=
    mem_matchedLeft.mpr ⟨v, mem_kmMatching.mpr huv⟩
  refine ⟨⟨hmatch', hfeas', htight'⟩, ?_, ?_⟩
  · rw [matchedLeft_unmatchLeft h.matching huv]
    exact Finset.notMem_erase u _
  · rw [matchedLeft_unmatchLeft h.matching huv]
    exact Finset.insert_erase hu_mem

/-- **Proof Step 2 of Theorem 5.1 (`main.tex:677-678`)**: decreasing the maximization weight of
one edge cannot increase the maximum perfect matching weight (following the paper's two-case
argument depending on whether `(u, v)` belongs to the new matching). -/
theorem maxWeightPerfectMatching_le_of_edge_decrease
    {L R : Type*} [DecidableEq L] [DecidableEq R] [Fintype L] [Fintype R]
    {G : L × R → Bool} {w : L × R → α} {u : L} {v : R} {wNew : α}
    (hle : wNew ≤ w (u, v))
    {M M' : Finset (L × R)}
    (hM : IsMaxWeightPerfectMatching G w M)
    (hM' : IsMaxWeightPerfectMatching G (updateEdgeWeight w u v wNew) M') :
    matchingWeight (updateEdgeWeight w u v wNew) M' ≤ matchingWeight w M := by
  have hpoint : ∀ e ∈ M', updateEdgeWeight w u v wNew e ≤ w e := by
    intro e _
    by_cases he : e = (u, v)
    · subst he; simpa [updateEdgeWeight] using hle
    · rw [updateEdgeWeight_ne w wNew he]
  calc matchingWeight (updateEdgeWeight w u v wNew) M'
      ≤ matchingWeight w M' := Finset.sum_le_sum hpoint
    _ ≤ matchingWeight w M := hM.2 M' hM'.1

/-- Cost-minimization dual of Step 2 (`main.tex:677-678`): increasing the cost of one edge cannot
decrease the minimum perfect matching cost. -/
theorem minCostPerfectMatching_ge_of_edge_increase
    {L R : Type*} [DecidableEq L] [DecidableEq R] [Fintype L] [Fintype R]
    {G : L × R → Bool} {c : L × R → α} {u : L} {v : R} {cNew : α}
    (hle : c (u, v) ≤ cNew)
    {M M' : Finset (L × R)}
    (hM : IsMinCostPerfectMatching G c M)
    (hM' : IsMinCostPerfectMatching G (updateEdgeWeight c u v cNew) M') :
    matchingCost c M ≤ matchingCost (updateEdgeWeight c u v cNew) M' := by
  have hpoint : ∀ e ∈ M', c e ≤ updateEdgeWeight c u v cNew e := by
    intro e _
    by_cases he : e = (u, v)
    · subst he; simpa [updateEdgeWeight] using hle
    · rw [updateEdgeWeight_ne c cNew he]
  calc matchingCost c M
      ≤ matchingCost c M' := hM.2 M' hM'.1
    _ ≤ matchingCost (updateEdgeWeight c u v cNew) M' := Finset.sum_le_sum hpoint

/-- **Theorem 5.1 (`thm:km-m`, general maximization form, `main.tex:666-669`)**: given a finite
square bipartite graph `G = (U, V, E)` and a maximum-weight perfect matching `Π` with feasible
labels `(exU, exV)` from KM (`KMOuter` + `matchedLeft = univ`), decreasing the weight of one
matched edge `(u, v) ∈ Π` to `wNew ≤ w (u, v)`, removing `(u, v)` from `Π`, and rematching `u`
alone via `kmM` produces a maximum-weight perfect matching of the updated graph, certified by
updated feasible labels and complementary slackness, with total weight not exceeding the old
optimum. -/
theorem kmM_correct_maxWeight
    {G : Fin n × Fin n → Bool} {w : Fin n × Fin n → α} {prev : KMOutput n α}
    (hOuter : KMOuter G w prev.exU prev.exV prev.mate)
    (hMatchEq : prev.matching = kmMatching prev.mate)
    (hSat : matchedLeft prev.matching = Finset.univ)
    {u v : Fin n} (huv : (u, v) ∈ prev.matching)
    {wNew : α} (hle : wNew ≤ w (u, v)) :
    let w' := updateEdgeWeight w u v wNew
    let out := kmM G w' prev u
    KMOuter G w' out.exU out.exV out.mate ∧
      out.matching = kmMatching out.mate ∧
      IsMaxWeightPerfectMatching G w' out.matching ∧
      IsFeasibleLabel G w' out.exU out.exV ∧
      IsPerfectMatching (equivalenceSubgraph G w' out.exU out.exV) out.matching ∧
      matchingWeight w' out.matching = (∑ i, out.exU i) + (∑ j, out.exV j) ∧
      matchingWeight w' out.matching ≤ matchingWeight w prev.matching := by
  intro w' out
  have hne : prev.matching.Nonempty := ⟨(u, v), huv⟩
  have hout_eq : out = kmMRematch G w' prev u := by
    simp only [out, kmM, ite_eq_left hne]
  have hmate_uv : prev.mate v = some u := mem_kmMatching.mp (hMatchEq ▸ huv)
  have hSat' : matchedLeft (kmMatching prev.mate) = Finset.univ := hMatchEq ▸ hSat
  obtain ⟨hOldOpt, _, _, hOldSum⟩ := kmOuter_final hOuter hSat'
  have hPM : ∃ M₀ : Finset (Fin n × Fin n), IsPerfectMatching G M₀ := ⟨_, hOldOpt.1⟩
  obtain ⟨hOuter', hu_free, hIns⟩ := kmOuter_unmatchLeft_of_weight_decrease hOuter hmate_uv hle
  obtain ⟨hO_res, hL_res, hSum_le⟩ := kmMatch_spec hPM hOuter' hu_free
  have hL_univ : matchedLeft (kmMatching (kmMRematch G w' prev u).mate) = Finset.univ := by
    change matchedLeft (kmMatching (kmMatch G w' prev.exU prev.exV
      (unmatchLeft prev.mate u) u).mate) = Finset.univ
    rw [hL_res, hIns, hSat']
  obtain ⟨hOpt, hFeas, hEqSub, hNewSum⟩ := kmOuter_final hO_res hL_univ
  have hWle : matchingWeight w' (kmMRematch G w' prev u).matching ≤
      matchingWeight w prev.matching := by
    rw [hMatchEq, hOldSum]
    change matchingWeight w' (kmMatching (kmMatch G w' prev.exU prev.exV
      (unmatchLeft prev.mate u) u).mate) ≤ _
    rw [hNewSum]
    exact hSum_le
  rw [hout_eq]
  exact ⟨hO_res, rfl, hOpt, hFeas, hEqSub, hNewSum, hWle⟩

/-- **Theorem 5.1 (`thm:km-m`, cost-minimization form, `main.tex:666-669` & `main.tex:467`)**:
increasing the cost of a single matched edge `(u, v)` from `c (u, v)` to `cNew ≥ c (u, v)` and
calling `kmM` on negated costs `-c'` yields a minimum-cost perfect matching of `(G, c')` while
maintaining the `KMOuter` invariant for subsequent `MP_{KM-M}` iterations. -/
theorem kmM_correct_minCost
    {G : Fin n × Fin n → Bool} {c : Fin n × Fin n → α} {prev : KMOutput n α}
    (hOuter : KMOuter G (fun e => -c e) prev.exU prev.exV prev.mate)
    (hMatchEq : prev.matching = kmMatching prev.mate)
    (hSat : matchedLeft prev.matching = Finset.univ)
    {u v : Fin n} (huv : (u, v) ∈ prev.matching)
    {cNew : α} (hle : c (u, v) ≤ cNew) :
    let c' := updateEdgeWeight c u v cNew
    let out := kmM G (fun e => -c' e) prev u
    KMOuter G (fun e => -c' e) out.exU out.exV out.mate ∧
      out.matching = kmMatching out.mate ∧
      IsMinCostPerfectMatching G c' out.matching ∧
      IsFeasibleLabel G (fun e => -c' e) out.exU out.exV ∧
      matchingCost c prev.matching ≤ matchingCost c' out.matching := by
  intro c' out
  have hneg_eq : (fun e => -c' e) = updateEdgeWeight (fun e => -c e) u v (-cNew) := by
    funext e
    by_cases he : e = (u, v)
    · subst he; simp [c', updateEdgeWeight]
    · simp [c', updateEdgeWeight, he]
  have hneg_le : -cNew ≤ -c (u, v) := neg_le_neg hle
  obtain ⟨hO, hMeq, hMax, hFeas, _, _, hWle⟩ :=
    kmM_correct_maxWeight hOuter hMatchEq hSat huv hneg_le
  rw [← hneg_eq] at hO hMeq hMax hFeas hWle
  refine ⟨hO, hMeq, (isMaxWeightPerfectMatching_neg_iff_isMinCostPerfectMatching G c' _).mp hMax,
    hFeas, ?_⟩
  rw [matchingWeight_neg, matchingWeight_neg, neg_le_neg_iff] at hWle
  exact hWle

/-- **Theorem 5.1 (`thm:km-m`, exact `10² c_max` specialization for `MP_{KM-M}`,
`main.tex:666-669`)**: starting from a KM-computed optimal matching on a square bipartite graph
with rational edge costs `c : Fin n × Fin n → ℚ` bounded by `100 * cMax` (in particular, all
original nonnegative costs `0 ≤ c e ≤ cMax` as well as all subsequent `MP_{KM-M}` iterations
where penalized edges have weight `100 * cMax`), updating a matched edge `(u, v)` to `100 * cMax`
and running `kmM` yields a minimum-cost perfect matching of the updated graph. -/
theorem kmM_correct_hundred_cmax
    {G : Fin n × Fin n → Bool} {c : Fin n × Fin n → ℚ} {cMax : ℚ}
    (hBound : ∀ e, G e = true → c e ≤ 100 * cMax)
    {prev : KMOutput n ℚ}
    (hOuter : KMOuter G (fun e => -c e) prev.exU prev.exV prev.mate)
    (hMatchEq : prev.matching = kmMatching prev.mate)
    (hSat : matchedLeft prev.matching = Finset.univ)
    {u v : Fin n} (huv : (u, v) ∈ prev.matching) :
    let c' := updateEdgeWeight c u v (100 * cMax)
    let out := kmM G (fun e => -c' e) prev u
    KMOuter G (fun e => -c' e) out.exU out.exV out.mate ∧
      out.matching = kmMatching out.mate ∧
      IsMinCostPerfectMatching G c' out.matching ∧
      ∀ e, G e = true → c' e ≤ 100 * cMax := by
  have hGuv : G (u, v) = true := hOuter.matching.1 (u, v) (hMatchEq ▸ huv)
  have hle : c (u, v) ≤ 100 * cMax := hBound (u, v) hGuv
  obtain ⟨hO, hMeq, hMin, _, _⟩ := kmM_correct_minCost hOuter hMatchEq hSat huv hle
  refine ⟨hO, hMeq, hMin, fun e hGe => ?_⟩
  by_cases he : e = (u, v)
  · subst he; simp [updateEdgeWeight]
  · rw [updateEdgeWeight_ne c (100 * cMax) he]
    exact hBound e hGe

/-- Corollary for the very first `MP_{KM-M}` update straight out of `kmMinCost G c` with
nonnegative rational costs `0 ≤ c e ≤ cMax` (`main.tex:666-669`). -/
theorem kmM_after_kmMinCost_hundred_cmax
    {G : Fin n × Fin n → Bool}
    (hPM : ∃ M₀ : Finset (Fin n × Fin n), IsPerfectMatching G M₀)
    {c : Fin n × Fin n → ℚ} {cMax : ℚ}
    (hNonneg : ∀ e, G e = true → 0 ≤ c e)
    (hMax : ∀ e, G e = true → c e ≤ cMax)
    {u v : Fin n} (huv : (u, v) ∈ (kmMinCost G c).matching) :
    let c' := updateEdgeWeight c u v (100 * cMax)
    let out := kmM G (fun e => -c' e) (kmMinCost G c) u
    IsMinCostPerfectMatching G c' out.matching := by
  obtain ⟨hO, hMin, _, _⟩ := kmMinCost_correct hPM c
  have hSat : matchedLeft (kmMinCost G c).matching = Finset.univ := hMin.1.2.1
  have hBound : ∀ e, G e = true → c e ≤ 100 * cMax := fun e hGe => by
    have h0 := hNonneg e hGe
    have hm := hMax e hGe
    linarith
  exact (kmM_correct_hundred_cmax hBound hO rfl hSat huv).2.2.1

end Theorem5_1

/-! ### Bridge to `CslibFrontier.Algorithms.Lean.MaxFlow.Hungarian` (`hgPhase`) -/

section CslibHungarianBridge

variable {n : ℕ}

private theorem hgLoop_spec_pub {c : Fin n × Fin n → ℤ} {r : Fin n} :
    ∀ (fuel : ℕ) (s : HgState n), HgInv c r s.y s.z s.mate s.used s.tree s.minv s.path →
      (mateMatching s.mate).card < fuel + usedCount s.used →
      HgOuter c (hgLoop c fuel s).y (hgLoop c fuel s).z (hgLoop c fuel s).mate ∧
        matchedLeft (mateMatching (hgLoop c fuel s).mate) =
          insert r (matchedLeft (mateMatching s.mate)) := by
  intro fuel s h hfuel
  induction fuel generalizing s with
  | zero =>
    have := usedCount_le h.matching h.used_mate
    omega
  | succ fuel ih =>
    simp only [hgLoop]
    cases ha : hgArgmin s with
    | none =>
      have h1 := usedCount_all (hgArgmin_none ha)
      have h2 := usedCount_le h.matching h.used_mate
      have h3 := card_lt_of_root_free h.matching h.root_free
      omega
    | some j₁ =>
      obtain ⟨hj₁, hmin⟩ := hgArgmin_some ha
      have hD := hgInv_dual h hj₁ hmin
      have hz := minv_dual_self s hj₁
      simp only [hgDual_mate]
      cases hm : vget s.mate j₁ with
      | none =>
        exact hgAugment hD hj₁ hz hm
      | some i₀ =>
        refine ih _ (hgInv_extend (s := hgDual s (vget s.minv j₁)) hD hj₁ hz hm) ?_
        rw [hgExtend_used, hgDual_used, usedCount_vset hj₁, hgExtend_mate, hgDual_mate]
        omega

/-- Public specification of a single `Cslib.Algorithms.Lean.MaxFlow.hgPhase` augmenting step. -/
theorem hgPhase_spec_pub {c : Fin n × Fin n → ℤ}
    {y z : Vector ℤ n} {mate : Vector (Option (Fin n)) n} {r : Fin n}
    (h : HgOuter c y z mate) (hr : r ∉ matchedLeft (mateMatching mate)) :
    HgOuter c (hgPhase c y z mate r).y (hgPhase c y z mate r).z (hgPhase c y z mate r).mate ∧
      matchedLeft (mateMatching (hgPhase c y z mate r).mate) =
        insert r (matchedLeft (mateMatching mate)) := by
  have hI := hgInv_init h hr
  have hlt := card_lt_of_root_free h.matching (r := r) (fun j hj => hr
    (mem_matchedLeft.mpr ⟨j, mem_mateMatching.mpr hj⟩))
  have h0 : usedCount (hgInit c y z mate r).used = 0 := by simp [usedCount, hgInit_used]
  exact hgLoop_spec_pub n _ hI (by rw [h0, hgInit_mate]; omega)

/-- Single-phase KM-M rematching implemented directly by unmatching column `v` and running one
`Cslib.Algorithms.Lean.MaxFlow.hgPhase` from row `u`. -/
@[expose] def kmMHgPhase (c' : Fin n × Fin n → ℤ)
    (y z : Vector ℤ n) (mate : Vector (Option (Fin n)) n) (u v : Fin n) : HgState n :=
  hgPhase c' y z (vset mate v none) u

/-- **Theorem 5.1 on `Cslib.Algorithms.Lean.MaxFlow.hgPhase`**: starting from any `HgOuter`
optimal matching state `(y, z, mate)` covering all rows, increasing the cost of matched edge
`(u, v)` to `cNew ≥ c (u, v)`, unmatching column `v`, and executing a single `hgPhase` from `u`
yields a minimum-cost perfect matching of `c'` together with certifying feasible potentials. -/
theorem kmM_hgPhase_correct {c : Fin n × Fin n → ℤ}
    {y z : Vector ℤ n} {mate : Vector (Option (Fin n)) n}
    (hOuter : HgOuter c y z mate)
    (hSat : matchedLeft (mateMatching mate) = Finset.univ)
    {u v : Fin n} (huv : vget mate v = some u)
    {cNew : ℤ} (hle : c (u, v) ≤ cNew) :
    let c' := updateEdgeWeight c u v cNew
    let res := kmMHgPhase c' y z mate u v
    HgOuter c' res.y res.z res.mate ∧
      IsMinCostPerfectMatching (fun _ => true) c' (mateMatching res.mate) ∧
      IsFeasiblePotential (fun _ => true) c' (vget res.y) (vget res.z) ∧
      matchingCost c' (mateMatching res.mate) = ∑ i, vget res.y i + ∑ j, vget res.z j := by
  intro c' res
  have hmem' : ∀ i j, (i, j) ∈ mateMatching (vset mate v none) ↔
      (i, j) ≠ (u, v) ∧ (i, j) ∈ mateMatching mate := by
    intro i j
    rw [mem_mateMatching, mem_mateMatching]
    rcases eq_or_ne j v with rfl | hne
    · simp only [vget_vset_self, reduceCtorEq, false_iff, not_and]
      intro hne' hm
      exact hne' (Prod.ext (Option.some.inj (hm.symm.trans huv)) rfl)
    · rw [vget_vset_ne _ _ hne.symm]
      have hpair : (i, j) ≠ (u, v) := fun h => hne (congrArg Prod.snd h)
      simp [hpair]
  have hM' : IsMatching (fun _ => true) (mateMatching (vset mate v none)) := by
    refine ⟨fun _ _ => rfl, fun i j₁ j₂ h₁ h₂ => ?_, fun i₁ i₂ j h₁ h₂ => ?_⟩
    · exact hOuter.matching.2.1 i j₁ j₂ ((hmem' i j₁).mp h₁).2 ((hmem' i j₂).mp h₂).2
    · exact hOuter.matching.2.2 i₁ i₂ j ((hmem' i₁ j).mp h₁).2 ((hmem' i₂ j).mp h₂).2
  have hOuter' : HgOuter c' y z (vset mate v none) := by
    refine ⟨hM', fun i j => ?_, fun i j hm => ?_⟩
    · unfold hgRed
      by_cases he : (i, j) = (u, v)
      · cases he
        have hf := hOuter.feas u v
        unfold hgRed at hf
        simp only [c', updateEdgeWeight_self]
        omega
      · simp only [c', updateEdgeWeight_ne c cNew he]
        exact hOuter.feas i j
    · have hpair := (hmem' i j).mp (mem_mateMatching.mpr hm)
      unfold hgRed
      simp only [c', updateEdgeWeight_ne c cNew hpair.1]
      exact hOuter.tight i j (mem_mateMatching.mp hpair.2)
  have hu_free : u ∉ matchedLeft (mateMatching (vset mate v none)) := by
    intro hmem
    obtain ⟨j, hj⟩ := mem_matchedLeft.mp hmem
    have hp := (hmem' u j).mp hj
    have hjv : j = v := hOuter.matching.2.1 u j v hp.2 (mem_mateMatching.mpr huv)
    exact hp.1 (Prod.ext rfl hjv)
  have hIns : insert u (matchedLeft (mateMatching (vset mate v none))) = Finset.univ := by
    ext i
    simp only [Finset.mem_insert, Finset.mem_univ, iff_true]
    by_cases hi : i = u
    · exact .inl hi
    · right
      obtain ⟨j, hj⟩ := mem_matchedLeft.mp (hSat ▸ Finset.mem_univ i)
      refine mem_matchedLeft.mpr ⟨j, (hmem' i j).mpr ⟨fun heq => hi (congrArg Prod.fst heq), hj⟩⟩
  obtain ⟨hO_res, hL_res⟩ := hgPhase_spec_pub hOuter' hu_free
  have hL_univ : matchedLeft (mateMatching res.mate) = Finset.univ := by
    simpa [res, kmMHgPhase, hIns] using hL_res
  have hR_univ : matchedRight (mateMatching res.mate) = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    have hO' : HgOuter c' res.y res.z res.mate := hO_res
    rw [card_matchedRight hO'.matching, ← card_matchedLeft hO'.matching, hL_univ,
      Finset.card_univ]
  have hP : IsPerfectMatching (fun _ => true) (mateMatching res.mate) :=
    ⟨hO_res.matching, hL_univ, hR_univ⟩
  have hFeas : IsFeasiblePotential (fun _ => true) c' (vget res.y) (vget res.z) := fun i j _ =>
    sub_nonneg.mp (sub_sub (c' (i, j)) (vget res.y i) (vget res.z j) ▸ hO_res.feas i j)
  have hTight : ∀ e ∈ mateMatching res.mate, vget res.y e.1 + vget res.z e.2 = c' e :=
    fun ⟨i, j⟩ he =>
      (sub_eq_zero.mp (sub_sub (c' (i, j)) (vget res.y i) (vget res.z j) ▸
        hO_res.tight i j (mem_mateMatching.mp he))).symm
  exact ⟨hO_res, hP.isMinCostPerfectMatching_of_tight hFeas hTight, hFeas,
    ((hP.potential_eq_cost_iff hFeas).mpr hTight).symm⟩

end CslibHungarianBridge

/-! ### Rectangular-to-Square Zero-Padding Reduction (`main.tex:689`) -/

section RectangularPadding

variable {n₁ n₂ : ℕ} {α : Type*} [AddCommMonoid α]

/-- Zero-weight padded square bipartite graph of size `n₂ × n₂` obtained from a rectangular
`n₁ × n₂` graph (`n₁ ≤ n₂`) by adding `n₂ - n₁` dummy left vertices adjacent to all of `V`
(`main.tex:689`). -/
@[expose] def padRectGraph (G : Fin n₁ × Fin n₂ → Bool) : Fin n₂ × Fin n₂ → Bool :=
  fun e => if h : e.1.val < n₁ then G (⟨e.1.val, h⟩, e.2) else true

/-- Zero-weight padded cost matrix of size `n₂ × n₂` (`main.tex:689`). -/
@[expose] def padRectCost (c : Fin n₁ × Fin n₂ → α) : Fin n₂ × Fin n₂ → α :=
  fun e => if h : e.1.val < n₁ then c (⟨e.1.val, h⟩, e.2) else 0

/-- Restrict a matching on `Fin n₂ × Fin n₂` to the real rows `Fin n₁ × Fin n₂`. -/
@[expose] def restrictPadMatching (hle : n₁ ≤ n₂) (M' : Finset (Fin n₂ × Fin n₂)) :
    Finset (Fin n₁ × Fin n₂) :=
  Finset.univ.filter fun e => (Fin.castLE hle e.1, e.2) ∈ M'

theorem mem_restrictPadMatching (hle : n₁ ≤ n₂) (M' : Finset (Fin n₂ × Fin n₂))
    (e : Fin n₁ × Fin n₂) :
    e ∈ restrictPadMatching hle M' ↔ (Fin.castLE hle e.1, e.2) ∈ M' := by
  simp [restrictPadMatching]

/-- Every perfect matching of the zero-padded square graph restricts to a `U`-saturating matching
of the original rectangular graph with identical total cost (`main.tex:689`). -/
theorem restrictPadMatching_spec (hle : n₁ ≤ n₂) (G : Fin n₁ × Fin n₂ → Bool)
    (c : Fin n₁ × Fin n₂ → α) {M' : Finset (Fin n₂ × Fin n₂)}
    (hM' : IsPerfectMatching (padRectGraph G) M') :
    IsUSaturatingMatching G (restrictPadMatching hle M') ∧
      matchingCost c (restrictPadMatching hle M') = matchingCost (padRectCost c) M' := by
  refine ⟨⟨⟨fun ⟨u, v⟩ he => ?_, fun u v₁ v₂ h₁ h₂ => ?_, fun u₁ u₂ v h₁ h₂ => ?_⟩, ?_⟩, ?_⟩
  · rw [mem_restrictPadMatching] at he
    have hG := hM'.1.1 _ he
    simpa [padRectGraph, u.isLt] using hG
  · rw [mem_restrictPadMatching] at h₁ h₂
    exact hM'.1.2.1 (Fin.castLE hle u) v₁ v₂ h₁ h₂
  · rw [mem_restrictPadMatching] at h₁ h₂
    exact Fin.ext (by simpa using congrArg Fin.val (hM'.1.2.2 _ _ v h₁ h₂))
  · refine Finset.eq_univ_of_forall fun u => ?_
    obtain ⟨v, hv⟩ := mem_matchedLeft.mp (hM'.2.1 ▸ Finset.mem_univ (Fin.castLE hle u))
    exact mem_matchedLeft.mpr ⟨v, (mem_restrictPadMatching hle M' (u, v)).mpr hv⟩
  · unfold matchingCost
    have hsplit : ∑ e ∈ M', padRectCost c e =
        ∑ e ∈ M'.filter (fun e => e.1.val < n₁), padRectCost c e := by
      rw [← Finset.sum_filter_add_sum_filter_not M' (fun e : Fin n₂ × Fin n₂ => e.1.val < n₁)]
      have hzero : ∑ e ∈ M'.filter (fun e => ¬ e.1.val < n₁), padRectCost c e = 0 :=
        Finset.sum_eq_zero fun e he => by
          have hnot := (Finset.mem_filter.mp he).2
          simp [padRectCost, hnot]
      rw [hzero, add_zero]
    rw [hsplit]
    refine Finset.sum_bij (fun e _ => (Fin.castLE hle e.1, e.2))
      (fun e he => Finset.mem_filter.mpr ⟨(mem_restrictPadMatching hle M' e).mp he, e.1.isLt⟩)
      (fun e₁ _ e₂ _ h => Prod.ext (Fin.ext (by simpa using congrArg (fun p => p.1.val) h))
        (Prod.mk.inj h).2)
      (fun e he => by
        obtain ⟨heM, hlt⟩ := Finset.mem_filter.mp he
        exact ⟨(⟨e.1.val, hlt⟩, e.2), (mem_restrictPadMatching hle M' _).mpr
          (by simpa [Fin.castLE] using heM), by ext <;> rfl⟩)
      (fun e _ => by simp [padRectCost, e.1.isLt])

/-- Every `U`-saturating matching of a rectangular `n₁ × n₂` graph (`n₁ ≤ n₂`) extends to a
perfect matching of the zero-padded `n₂ × n₂` square graph with identical total cost
(`main.tex:689`). -/
theorem exists_padMatching_of_isUSaturating (hle : n₁ ≤ n₂) (G : Fin n₁ × Fin n₂ → Bool)
    (c : Fin n₁ × Fin n₂ → α) {M : Finset (Fin n₁ × Fin n₂)}
    (hM : IsUSaturatingMatching G M) :
    ∃ M' : Finset (Fin n₂ × Fin n₂),
      IsPerfectMatching (padRectGraph G) M' ∧
      restrictPadMatching hle M' = M ∧
      matchingCost (padRectCost c) M' = matchingCost c M := by
  classical
  let dummyRows : Finset (Fin n₂) := Finset.univ.filter fun i => ¬ i.val < n₁
  let freeCols : Finset (Fin n₂) := Finset.univ \ matchedRight M
  have hcard_dummy : dummyRows.card = n₂ - n₁ := by
    have hlt_card : (Finset.univ.filter fun i : Fin n₂ => i.val < n₁).card = n₁ := by
      refine (Finset.card_bij (fun (u : Fin n₁) _ => Fin.castLE hle u)
        (fun u _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isLt⟩)
        (fun u₁ _ u₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun i hi => ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _,
          by ext; rfl⟩)).symm.trans ?_
      simp
    have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n₂)))
      (p := fun i => i.val < n₁)
    rw [Finset.card_univ, Fintype.card_fin, hlt_card] at hadd
    change (Finset.univ.filter fun i : Fin n₂ => ¬ i.val < n₁).card = n₂ - n₁
    omega
  have hcard_free : freeCols.card = n₂ - n₁ := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      card_matchedRight hM.1, hM.card_eq, Fintype.card_fin]
  have hcard_eq : dummyRows.card = freeCols.card := hcard_dummy.trans hcard_free.symm
  let e : dummyRows ≃ freeCols := Finset.equivOfCardEq hcard_eq
  let Mreal : Finset (Fin n₂ × Fin n₂) := M.image fun p => (Fin.castLE hle p.1, p.2)
  let Mdummy : Finset (Fin n₂ × Fin n₂) :=
    dummyRows.attach.image fun i => (i.1, (e i).1)
  let M' : Finset (Fin n₂ × Fin n₂) := Mreal ∪ Mdummy
  have hmem_M' : ∀ i j : Fin n₂, (i, j) ∈ M' ↔
      (∃ (h : i.val < n₁), (⟨i.val, h⟩, j) ∈ M) ∨
      (∃ (hi : i ∈ dummyRows), (e ⟨i, hi⟩).1 = j) := by
    intro i j
    simp only [M', Mreal, Mdummy, Finset.mem_union, Finset.mem_image, Finset.mem_attach, true_and,
      Prod.mk.injEq]
    constructor
    · rintro (⟨⟨u, v⟩, huv, rfl, rfl⟩ | ⟨⟨i', hi'⟩, rfl, rfl⟩)
      · exact .inl ⟨u.isLt, by simpa using huv⟩
      · exact .inr ⟨hi', rfl⟩
    · rintro (⟨hi, hmem⟩ | ⟨hi, hjeq⟩)
      · exact .inl ⟨(⟨i.val, hi⟩, j), hmem, Fin.ext rfl, rfl⟩
      · exact .inr ⟨⟨i, hi⟩, rfl, hjeq⟩
  have hM'_perf : IsPerfectMatching (padRectGraph G) M' := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · intro ⟨i, j⟩ hij
      rcases (hmem_M' i j).mp hij with ⟨hi, hmem⟩ | ⟨hi, _⟩
      · simp only [padRectGraph, hi, ↓reduceDIte]
        exact hM.1.1 _ hmem
      · have hnot : ¬ i.val < n₁ := (Finset.mem_filter.mp hi).2
        simp [padRectGraph, hnot]
    · intro i j₁ j₂ h₁ h₂
      rcases (hmem_M' i j₁).mp h₁ with ⟨hi, hm₁⟩ | ⟨hi, he₁⟩
      · rcases (hmem_M' i j₂).mp h₂ with ⟨_, hm₂⟩ | ⟨hi', _⟩
        · exact hM.1.2.1 ⟨i.val, hi⟩ j₁ j₂ hm₁ hm₂
        · exact absurd hi (Finset.mem_filter.mp hi').2
      · rcases (hmem_M' i j₂).mp h₂ with ⟨hi', _⟩ | ⟨_, he₂⟩
        · exact absurd hi' (Finset.mem_filter.mp hi).2
        · exact he₁.symm.trans he₂
    · intro i₁ i₂ j h₁ h₂
      rcases (hmem_M' i₁ j).mp h₁ with ⟨hi₁, hm₁⟩ | ⟨hi₁, he₁⟩
      · rcases (hmem_M' i₂ j).mp h₂ with ⟨hi₂, hm₂⟩ | ⟨hi₂, he₂⟩
        · have hveq : (⟨i₁.val, hi₁⟩ : Fin n₁) = ⟨i₂.val, hi₂⟩ :=
            hM.1.2.2 ⟨i₁.val, hi₁⟩ ⟨i₂.val, hi₂⟩ j hm₁ hm₂
          exact Fin.ext (congrArg (@Fin.val n₁) hveq)
        · have hj_free : j ∈ freeCols := he₂ ▸ (e ⟨i₂, hi₂⟩).2
          have hj_m : j ∈ matchedRight M := mem_matchedRight.mpr ⟨⟨i₁.val, hi₁⟩, hm₁⟩
          exact absurd hj_m (Finset.mem_sdiff.mp hj_free).2
      · rcases (hmem_M' i₂ j).mp h₂ with ⟨hi₂, hm₂⟩ | ⟨hi₂, he₂⟩
        · have hj_free : j ∈ freeCols := he₁ ▸ (e ⟨i₁, hi₁⟩).2
          have hj_m : j ∈ matchedRight M := mem_matchedRight.mpr ⟨⟨i₂.val, hi₂⟩, hm₂⟩
          exact absurd hj_m (Finset.mem_sdiff.mp hj_free).2
        · have hsub : e ⟨i₁, hi₁⟩ = e ⟨i₂, hi₂⟩ := Subtype.ext (he₁.trans he₂.symm)
          exact congrArg Subtype.val (e.injective hsub)
    · refine Finset.eq_univ_of_forall fun i => ?_
      by_cases hi : i.val < n₁
      · obtain ⟨j, hj⟩ := mem_matchedLeft.mp (hM.2 ▸ Finset.mem_univ (⟨i.val, hi⟩ : Fin n₁))
        exact mem_matchedLeft.mpr ⟨j, (hmem_M' i j).mpr (.inl ⟨hi, hj⟩)⟩
      · have hid : i ∈ dummyRows := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        exact mem_matchedLeft.mpr ⟨(e ⟨i, hid⟩).1, (hmem_M' i _).mpr (.inr ⟨hid, rfl⟩)⟩
    · refine Finset.eq_univ_of_forall fun j => ?_
      by_cases hj : j ∈ matchedRight M
      · obtain ⟨u, hu⟩ := mem_matchedRight.mp hj
        exact mem_matchedRight.mpr ⟨Fin.castLE hle u, (hmem_M' _ j).mpr (.inl ⟨u.isLt, hu⟩)⟩
      · have hjf : j ∈ freeCols := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩
        let i := e.symm ⟨j, hjf⟩
        refine mem_matchedRight.mpr ⟨i.1, (hmem_M' i.1 j).mpr (.inr ⟨i.2, ?_⟩)⟩
        exact congrArg Subtype.val (e.apply_symm_apply ⟨j, hjf⟩)
  have hrest : restrictPadMatching hle M' = M := by
    ext ⟨u, v⟩
    rw [mem_restrictPadMatching, hmem_M']
    constructor
    · rintro (⟨_, hm⟩ | ⟨hi, _⟩)
      · exact hm
      · exact absurd u.isLt (Finset.mem_filter.mp hi).2
    · exact fun hm => .inl ⟨u.isLt, hm⟩
  refine ⟨M', hM'_perf, hrest, ?_⟩
  have hcost := (restrictPadMatching_spec hle G c hM'_perf).2
  rw [hrest] at hcost
  exact hcost.symm

/-- **Rectangular-to-square optimization equivalence (`main.tex:689`)**: a perfect matching `M'`
of the zero-padded square graph `(padRectGraph G, padRectCost c)` has minimum cost iff its
restriction to `Fin n₁ × Fin n₂` is a minimum-cost `U`-saturating matching of `(G, c)`. -/
theorem rectangular_to_square_padding_minCost [LE α] (hle : n₁ ≤ n₂)
    (G : Fin n₁ × Fin n₂ → Bool) (c : Fin n₁ × Fin n₂ → α)
    {M' : Finset (Fin n₂ × Fin n₂)} (hM' : IsPerfectMatching (padRectGraph G) M') :
    IsMinCostPerfectMatching (padRectGraph G) (padRectCost c) M' ↔
      IsUSaturatingMatching G (restrictPadMatching hle M') ∧
        ∀ M : Finset (Fin n₁ × Fin n₂), IsUSaturatingMatching G M →
          matchingCost c (restrictPadMatching hle M') ≤ matchingCost c M := by
  obtain ⟨hSat, hCostEq⟩ := restrictPadMatching_spec hle G c hM'
  constructor
  · intro hMin
    refine ⟨hSat, fun M hM => ?_⟩
    obtain ⟨M₂, hM₂_perf, _, hM₂_cost⟩ := exists_padMatching_of_isUSaturating hle G c hM
    rw [hCostEq, ← hM₂_cost]
    exact hMin.2 M₂ hM₂_perf
  · rintro ⟨_, hOpt⟩
    refine ⟨hM', fun M₂ hM₂ => ?_⟩
    obtain ⟨hSat₂, hCostEq₂⟩ := restrictPadMatching_spec hle G c hM₂
    rw [← hCostEq, ← hCostEq₂]
    exact hOpt (restrictPadMatching hle M₂) hSat₂

end RectangularPadding

/-! ### Formalization Note 2: Unpadded Rectangular (`n₁ < n₂`) Counterexample -/

section UnpaddedRectangularCounterexample

/-- Concrete `2 × 3` cost matrix with positive integer weights in `[1, 100]` (`c_max = 100`,
`10² c_max = 10000`): row 0 has costs `[1, 100, 10]` and row 1 has costs `[1, 5, 100]`. -/
@[expose] def rectCounterCost : Fin 2 × Fin 3 → ℤ
  | (⟨0, _⟩, ⟨0, _⟩) => 1
  | (⟨0, _⟩, ⟨1, _⟩) => 100
  | (⟨0, _⟩, ⟨2, _⟩) => 10
  | (⟨1, _⟩, ⟨0, _⟩) => 1
  | (⟨1, _⟩, ⟨1, _⟩) => 5
  | (⟨1, _⟩, ⟨2, _⟩) => 100

/-- Updated `2 × 3` cost matrix after setting edge `(0, 0)` from `1` to `10² c_max = 10000`. -/
@[expose] def rectCounterCost' : Fin 2 × Fin 3 → ℤ :=
  updateEdgeWeight rectCounterCost 0 0 10000

/-- **Formalization note witness (Theorem 5.1, `main.tex:666-669` vs `main.tex:303`)**: on the
unpadded rectangular complete bipartite graph `K_{2,3}` (`|U| = 2 < 3 = |V|`), the KM state
`Π₀ = {(0, 0), (1, 1)}`, `exU = [-5, -5]`, `exV = [4, 0, 0]` is an exact KM optimum (minimum
cost `6`, feasible label for `-rectCounterCost`, every matched edge tight, and `exV 2 = 0` on
the unmatched right vertex `2`); yet after updating edge `(0, 0) ∈ Π₀` to `10² c_max = 10000`,
removing `(0, 0)`, and running Algorithm 2 (`MATCH`) on `u = 0`, the resulting tight matching
`Π₁ = {(0, 2), (1, 1)}` has cost `15`, strictly worse than the valid `U`-saturating matching
`Π* = {(0, 2), (1, 0)}` of cost `11`. Thus the square condition `|U| = |V|` (implicit in the
proof's "perfect matching" on `main.tex:658-660` and the zero-padding reduction on `main.tex:689`)
is essential for literal Algorithm 4. -/
theorem unpadded_rectangular_kmM_suboptimal :
    let exU₀ : Fin 2 → ℤ := ![(-5 : ℤ), -5]
    let exV₀ : Fin 3 → ℤ := ![(4 : ℤ), 0, 0]
    let Pi₀ : Finset (Fin 2 × Fin 3) := {(0, 0), (1, 1)}
    let exU₁ : Fin 2 → ℤ := ![(-10 : ℤ), -5]
    let Pi₁ : Finset (Fin 2 × Fin 3) := {(0, 2), (1, 1)}
    let PiStar : Finset (Fin 2 × Fin 3) := {(0, 2), (1, 0)}
    -- 1. All original costs are in `[1, 100]` (`c_max = 100`, `10² c_max = 10000`).
    (∀ e : Fin 2 × Fin 3, 1 ≤ rectCounterCost e ∧ rectCounterCost e ≤ 100) ∧
    -- 2. Initial KM state `(Pi₀, exU₀, exV₀)` is feasible, tight, and optimal on `K_{2,3}`.
    IsUSaturatingMatching (fun _ => true) Pi₀ ∧
    IsFeasibleLabel (fun _ => true) (fun e => -rectCounterCost e) exU₀ exV₀ ∧
    (∀ e ∈ Pi₀, exU₀ e.1 + exV₀ e.2 = -rectCounterCost e) ∧
    (∀ M : Finset (Fin 2 × Fin 3), IsUSaturatingMatching (fun _ => true) M →
      matchingCost rectCounterCost Pi₀ ≤ matchingCost rectCounterCost M) ∧
    -- 3. After `rectCounterCost (0, 0) ↦ 10000`, `exU₁` is obtained by Algorithm 2's `Δ = 5`
    --    adjustment on `u = 0` (`vis = {0}`), `(exU₁, exV₀)` is feasible for `-rectCounterCost'`,
    --    and `Pi₁ = {(0, 2), (1, 1)}` is tight in the updated equivalence subgraph,
    IsFeasibleLabel (fun _ => true) (fun e => -rectCounterCost' e) exU₁ exV₀ ∧
    IsUSaturatingMatching (equivalenceSubgraph (fun _ => true)
      (fun e => -rectCounterCost' e) exU₁ exV₀) Pi₁ ∧
    (∀ v : Fin 3, (5 : ℤ) ≤ exU₀ 0 + exV₀ v - (-rectCounterCost' (0, v))) ∧
    exU₀ 0 + exV₀ 2 - (-rectCounterCost' (0, 2)) = 5 ∧
    -- 4. Yet `Pi₁` is strictly suboptimal: `cost(PiStar) = 11 < 15 = cost(Pi₁)`.
    IsUSaturatingMatching (fun _ => true) PiStar ∧
    matchingCost rectCounterCost' PiStar = 11 ∧
    matchingCost rectCounterCost' Pi₁ = 15 ∧
    matchingCost rectCounterCost' PiStar < matchingCost rectCounterCost' Pi₁ := by
  intro exU₀ exV₀ Pi₀ exU₁ Pi₁ PiStar
  have hfeas₀ : IsFeasibleLabel (fun _ => true) (fun e => -rectCounterCost e) exU₀ exV₀ := by
    intro u v _
    fin_cases u <;> fin_cases v <;> decide
  have hopt₀ : ∀ M : Finset (Fin 2 × Fin 3), IsUSaturatingMatching (fun _ => true) M →
      matchingCost rectCounterCost Pi₀ ≤ matchingCost rectCounterCost M := by
    intro M hM
    have hpot := hM.1.sum_matched_potential_le_cost
      ((isFeasibleLabel_neg_iff_isFeasiblePotential _ rectCounterCost exU₀ exV₀).mp hfeas₀)
    rw [hM.2] at hpot
    have hv_le : ∑ v : Fin 3, (-exV₀ v) ≤ ∑ v ∈ matchedRight M, (-exV₀ v) := by
      have hsub : matchedRight M ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_sdiff hsub]
      have hnonpos : ∑ v ∈ Finset.univ \ matchedRight M, (-exV₀ v) ≤ 0 :=
        Finset.sum_nonpos fun v _ => by fin_cases v <;> decide
      linarith
    have hsum_val : (∑ u : Fin 2, (-exU₀ u)) + (∑ v : Fin 3, (-exV₀ v)) = 6 := by decide
    have hcost₀ : matchingCost rectCounterCost Pi₀ = 6 := by decide
    linarith
  refine ⟨by decide, ?_, hfeas₀, by decide, hopt₀, ?_, ?_, by decide, by decide, ?_,
    by decide, by decide, by decide⟩
  · refine ⟨⟨fun _ _ => rfl, ?_, ?_⟩, ?_⟩ <;> decide
  · intro u v _
    fin_cases u <;> fin_cases v <;> decide
  · refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;> decide
  · refine ⟨⟨fun _ _ => rfl, ?_, ?_⟩, ?_⟩ <;> decide

end UnpaddedRectangularCounterexample

/-! ### Unconditional Non-Degenerate Intended-Domain Witnesses -/

section NonVacuityWitnesses

/-- Non-complete sparse `3 × 3` bipartite graph (`7` of `9` edges; pairs `(0, 2)` and `(2, 1)`
are absent). -/
@[expose] def sparse3x3Graph : Fin 3 × Fin 3 → Bool
  | (⟨0, _⟩, ⟨2, _⟩) => false
  | (⟨2, _⟩, ⟨1, _⟩) => false
  | _ => true

/-- Positive rational edge weights on `sparse3x3Graph` with `c_max = 10` (`10² c_max = 1000`). -/
@[expose] def sparse3x3Cost (e : Fin 3 × Fin 3) : ℚ :=
  match e.1.val, e.2.val with
  | 0, 0 => 1
  | 0, 1 => 4
  | 1, 0 => 9
  | 1, 1 => 2
  | 1, 2 => 5
  | 2, 0 => 6
  | 2, 2 => 3
  | _, _ => 0

/-- **Non-degenerate intended-domain witness for `kmMinCost` and Theorem 5.1 (`kmM`)**: on the
non-complete sparse `3 × 3` bipartite graph `sparse3x3Graph` with rational costs `sparse3x3Cost`
(`c_max = 10`), `kmMinCost` returns the unique optimal matching `{(0, 0), (1, 1), (2, 2)}` of cost
`6`, and after penalizing `(0, 0)` to `10² c_max = 1000`, `kmM` executes a non-trivial
augmenting-path rematching returning the unique new minimum-cost perfect matching
`{(0, 1), (1, 2), (2, 0)}` of cost `15`. -/
theorem kmM_sparse_3x3_witness :
    let prev := kmMinCost sparse3x3Graph sparse3x3Cost
    let c' := updateEdgeWeight sparse3x3Cost 0 0 (100 * 10)
    let out := kmM sparse3x3Graph (fun e => -c' e) prev 0
    (∃ e, sparse3x3Graph e = false) ∧
    (∀ e, sparse3x3Graph e = true → 0 ≤ sparse3x3Cost e ∧ sparse3x3Cost e ≤ 10) ∧
    (0, 0) ∈ prev.matching ∧
    IsMinCostPerfectMatching sparse3x3Graph sparse3x3Cost prev.matching ∧
    matchingCost sparse3x3Cost prev.matching = 6 ∧
    IsMinCostPerfectMatching sparse3x3Graph c' out.matching ∧
    matchingCost c' out.matching = 15 := by
  let M₀ : Finset (Fin 3 × Fin 3) := {(0, 0), (1, 1), (2, 2)}
  let M₁ : Finset (Fin 3 × Fin 3) := {(0, 1), (1, 2), (2, 0)}
  have hM₀ : IsPerfectMatching sparse3x3Graph M₀ := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩ <;> decide
  have hM₁ : IsPerfectMatching sparse3x3Graph M₁ := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩ <;> decide
  have hPM : ∃ M : Finset (Fin 3 × Fin 3), IsPerfectMatching sparse3x3Graph M := ⟨M₀, hM₀⟩
  have hNonneg : ∀ e, sparse3x3Graph e = true → 0 ≤ sparse3x3Cost e := by
    intro ⟨u, v⟩ h
    fin_cases u <;> fin_cases v <;> decide
  have hMax : ∀ e, sparse3x3Graph e = true → sparse3x3Cost e ≤ 10 := by
    intro ⟨u, v⟩ h
    fin_cases u <;> fin_cases v <;> decide
  have hMinPrev : IsMinCostPerfectMatching sparse3x3Graph sparse3x3Cost
      (kmMinCost sparse3x3Graph sparse3x3Cost).matching :=
    (kmMinCost_correct hPM sparse3x3Cost).2.1
  -- Classify all perfect matchings of `sparse3x3Graph` via permutations of `Fin 3`.
  have hclass : ∀ M : Finset (Fin 3 × Fin 3), IsPerfectMatching sparse3x3Graph M →
      M = M₀ ∨ M = M₁ ∨ M = {(0, 1), (1, 0), (2, 2)} := by
    intro M hM
    obtain ⟨σ, rfl⟩ := exists_eq_permMatching hM
    have h0 : sparse3x3Graph (0, σ 0) = true := hM.1.1 _ (mem_permMatching.mpr rfl)
    have h1 : sparse3x3Graph (1, σ 1) = true := hM.1.1 _ (mem_permMatching.mpr rfl)
    have h2 : sparse3x3Graph (2, σ 2) = true := hM.1.1 _ (mem_permMatching.mpr rfl)
    have hinj01 : σ 0 ≠ σ 1 := fun h => by have := σ.injective h; omega
    have hinj02 : σ 0 ≠ σ 2 := fun h => by have := σ.injective h; omega
    have hinj12 : σ 1 ≠ σ 2 := fun h => by have := σ.injective h; omega
    generalize hσ0 : σ 0 = a0 at h0 hinj01 hinj02
    generalize hσ1 : σ 1 = a1 at h1 hinj01 hinj12
    generalize hσ2 : σ 2 = a2 at h2 hinj02 hinj12
    have hcase : ∀ (b0 b1 b2 : Fin 3), σ 0 = b0 → σ 1 = b1 → σ 2 = b2 →
        permMatching σ = {(0, b0), (1, b1), (2, b2)} := by
      intro b0 b1 b2 hb0 hb1 hb2
      ext ⟨u, v⟩
      rw [mem_permMatching]
      fin_cases u <;> fin_cases v <;> simp [hb0, hb1, hb2, eq_comm]
    fin_cases a0 <;> fin_cases a1 <;> fin_cases a2 <;>
      first
      | exact absurd rfl hinj01
      | exact absurd rfl hinj02
      | exact absurd rfl hinj12
      | exact absurd h0 (by decide)
      | exact absurd h2 (by decide)
      | exact .inl (hcase _ _ _ hσ0 hσ1 hσ2)
      | exact .inr (.inl (hcase _ _ _ hσ0 hσ1 hσ2))
      | exact .inr (.inr (hcase _ _ _ hσ0 hσ1 hσ2))
  have hsum3 : ∀ (f : Fin 3 × Fin 3 → ℚ) (e₁ e₂ e₃ : Fin 3 × Fin 3),
      e₁ ≠ e₂ → e₁ ≠ e₃ → e₂ ≠ e₃ →
      matchingCost f {e₁, e₂, e₃} = f e₁ + f e₂ + f e₃ := by
    intro f e₁ e₂ e₃ h12 h13 h23
    unfold matchingCost
    rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23, add_assoc]
  have hcostM₀ : matchingCost sparse3x3Cost M₀ = 6 := by
    rw [hsum3 sparse3x3Cost (0, 0) (1, 1) (2, 2) (by decide) (by decide) (by decide)]
    change (1 : ℚ) + 2 + 3 = 6; norm_num
  have hcostM₁ : matchingCost sparse3x3Cost M₁ = 15 := by
    rw [hsum3 sparse3x3Cost (0, 1) (1, 2) (2, 0) (by decide) (by decide) (by decide)]
    change (4 : ℚ) + 5 + 6 = 15; norm_num
  have hcostM₂ : matchingCost sparse3x3Cost {(0, 1), (1, 0), (2, 2)} = 16 := by
    rw [hsum3 sparse3x3Cost (0, 1) (1, 0) (2, 2) (by decide) (by decide) (by decide)]
    change (4 : ℚ) + 9 + 3 = 16; norm_num
  have hprev_eq : (kmMinCost sparse3x3Graph sparse3x3Cost).matching = M₀ := by
    rcases hclass _ hMinPrev.1 with h | h | h
    · exact h
    · have hle := hMinPrev.2 M₀ hM₀
      rw [h, hcostM₁, hcostM₀] at hle; norm_num at hle
    · have hle := hMinPrev.2 M₀ hM₀
      rw [h, hcostM₂, hcostM₀] at hle; norm_num at hle
  have h00 : (0, 0) ∈ (kmMinCost sparse3x3Graph sparse3x3Cost).matching := by
    rw [hprev_eq]; decide
  have hMinOut : IsMinCostPerfectMatching sparse3x3Graph
      (updateEdgeWeight sparse3x3Cost 0 0 (100 * 10))
      (kmM sparse3x3Graph (fun e => -(updateEdgeWeight sparse3x3Cost 0 0 (100 * 10) e))
        (kmMinCost sparse3x3Graph sparse3x3Cost) 0).matching :=
    kmM_after_kmMinCost_hundred_cmax hPM hNonneg hMax h00
  have hcostM₀' : matchingCost (updateEdgeWeight sparse3x3Cost 0 0 (100 * 10)) M₀ = 1005 := by
    rw [hsum3 _ (0, 0) (1, 1) (2, 2) (by decide) (by decide) (by decide)]
    change (100 * 10 : ℚ) + 2 + 3 = 1005; norm_num
  have hcostM₁' : matchingCost (updateEdgeWeight sparse3x3Cost 0 0 (100 * 10)) M₁ = 15 := by
    rw [hsum3 _ (0, 1) (1, 2) (2, 0) (by decide) (by decide) (by decide)]
    change (4 : ℚ) + 5 + 6 = 15; norm_num
  have hcostM₂' : matchingCost (updateEdgeWeight sparse3x3Cost 0 0 (100 * 10))
      {(0, 1), (1, 0), (2, 2)} = 16 := by
    rw [hsum3 _ (0, 1) (1, 0) (2, 2) (by decide) (by decide) (by decide)]
    change (4 : ℚ) + 9 + 3 = 16; norm_num
  have hout_eq : (kmM sparse3x3Graph (fun e => -(updateEdgeWeight sparse3x3Cost 0 0 (100 * 10) e))
      (kmMinCost sparse3x3Graph sparse3x3Cost) 0).matching = M₁ := by
    rcases hclass _ hMinOut.1 with h | h | h
    · have hle := hMinOut.2 M₁ hM₁
      rw [h, hcostM₀', hcostM₁'] at hle; norm_num at hle
    · exact h
    · have hle := hMinOut.2 M₁ hM₁
      rw [h, hcostM₂', hcostM₁'] at hle; norm_num at hle
  exact ⟨⟨(0, 2), rfl⟩, fun e h => ⟨hNonneg e h, hMax e h⟩, h00, hMinPrev,
    hprev_eq ▸ hcostM₀, hMinOut, hout_eq ▸ hcostM₁'⟩

/-- **Non-degenerate intended-domain witness for PMMWM & repaired binary ILP**: `sparse3x3Graph`
with `m = 2` partitions of capacity `ū = 2` admits a concrete feasible `(P, M)` and binary ILP
solution `z` with matching `{(0, 0), (1, 1), (2, 2)}` and objective value `3`. -/
theorem pmmwm_nonvacuity_witness :
    ∃ (inst : PMMWMInstance (Fin 3) (Fin 3) ℚ)
      (P : BoundedPartition (Fin 3) inst.numParts inst.partCap)
      (M : Finset (Fin 3 × Fin 3)),
      inst.numParts = 2 ∧
      inst.partCap = 2 ∧
      IsUSaturatingMatching inst.adj M ∧
      IsFeasiblePMMWMILP inst.adj inst.numParts inst.partCap (pmmwmIndicator P M) ∧
      pmmwmObjective inst.cost inst.numParts_pos P M = 3 := by
  let inst : PMMWMInstance (Fin 3) (Fin 3) ℚ :=
    { adj := sparse3x3Graph
      cost := sparse3x3Cost
      numParts := 2
      partCap := 2
      numParts_pos := by decide
      cost_nonneg := fun ⟨u, v⟩ h => by
        fin_cases u <;> fin_cases v <;> decide }
  let P : BoundedPartition (Fin 3) 2 2 :=
    { assign := ![0, 0, 1]
      card_le := by decide }
  let M : Finset (Fin 3 × Fin 3) := {(0, 0), (1, 1), (2, 2)}
  have hM : IsUSaturatingMatching inst.adj M := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;> decide
  refine ⟨inst, P, M, rfl, rfl, hM, isFeasiblePMMWMILP_pmmwmIndicator P hM, ?_⟩
  have hw0 : partitionWeight sparse3x3Cost P M 0 = 3 := by
    have hf : M.filter (fun e => P.assign e.1 = 0) = {(0, 0), (1, 1)} := by decide
    rw [partitionWeight_eq_matchingCost_filter, hf]
    simp only [matchingCost, Finset.sum_pair (by decide : ((0 : Fin 3), (0 : Fin 3)) ≠ (1, 1))]
    change (1 : ℚ) + 2 = 3; norm_num
  have hw1 : partitionWeight sparse3x3Cost P M 1 = 3 := by
    have hf : M.filter (fun e => P.assign e.1 = 1) = {(2, 2)} := by decide
    rw [partitionWeight_eq_matchingCost_filter, hf]
    simp only [matchingCost, Finset.sum_singleton]
    rfl
  apply le_antisymm
  · rw [pmmwmObjective_le_iff]
    intro k
    fin_cases k
    · exact hw0.le
    · exact hw1.le
  · exact hw0 ▸ partitionWeight_le_pmmwmObjective sparse3x3Cost (by decide) P M 0

end NonVacuityWitnesses

end Papers.arxiv_2201_10049
