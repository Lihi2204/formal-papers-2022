module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Liu, Yonglong Li, Pengfei Huang, Paul H.
   Siegel, "Rate-Constrained Shaping Codes for Finite-State Channels With Cost",
   arXiv:2205.03731 (v1), https://arxiv.org/abs/2205.03731v1. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_03731.Codes
public import Papers.arxiv_2205_03731.PerronChannel

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-State Word-Valued Sources (`arXiv:2205.03731v1`, Section III.B)

This module formalizes Section III.B of Liu–Li–Huang–Siegel (`arXiv:2205.03731v1`): the asymptotic
edge and outgoing-state distributions (`asymptoticEdgeProb`, `asymptoticStateProb`), stationary edge
flow verification, asymptotic average cost `asymptoticAvgCost` and total cost `totalCost`, the
concatenated edge process (`cumCodewordLength`, `blockOfEdgeIndex`, `wordValuedEdgeAt`,
`wordValuedEdgePrefix`), and Lemma 2 (`state::lemma:asymptotic_occurrence`) plus Eq. (19).

## Source correspondence

- `paper.tex:564-619`: finite-state word-valued source and Lemma 2.
- `paper.tex:656-668, 759-763`: `asymptoticStateProb` and
  `totalCost`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_03731

open scoped BigOperators Topology
open Filter MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability

section AsymptoticDistributions

/-- Number of edges in `es` whose starting (outgoing) vertex is `v`. -/
def countOutVertexOcc {W : Type*} [DecidableEq W] (v : W) (es : List (W × W)) : ℕ :=
  (es.map Prod.fst).count v

lemma countOutVertexOcc_def {W : Type*} [DecidableEq W] (v : W) (es : List (W × W)) :
    countOutVertexOcc v es = (es.map Prod.fst).count v := by simp only [countOutVertexOcc]

@[simp] lemma countOutVertexOcc_nil {W : Type*} [DecidableEq W] (v : W) :
    countOutVertexOcc v [] = 0 := by simp [countOutVertexOcc_def]

@[simp] lemma countOutVertexOcc_append {W : Type*} [DecidableEq W] (v : W)
    (es₁ es₂ : List (W × W)) :
    countOutVertexOcc v (es₁ ++ es₂) = countOutVertexOcc v es₁ + countOutVertexOcc v es₂ := by
  simp [countOutVertexOcc_def, List.count_append]

/-- Outgoing vertex count equals the sum of edge counts over all terminal vertices. -/
lemma countOutVertexOcc_eq_sum_countEdgeOcc {W : Type*} [Fintype W] [DecidableEq W]
    (v : W) (es : List (W × W)) :
    countOutVertexOcc v es = ∑ j : W, countEdgeOcc (v, j) es := by
  induction es with
  | nil => simp [countEdgeOcc_def]
  | cons a es ih =>
    simp only [countOutVertexOcc_def, countEdgeOcc_def, List.map_cons, List.count_cons,
      beq_iff_eq] at ih ⊢
    rw [ih, Finset.sum_add_distrib]; congr 1
    by_cases ha : a.1 = v
    · have hsum : (∑ j : W, if a = (v, j) then 1 else 0) = 1 := by
        rw [Finset.sum_eq_single a.2 (fun j _ hj ↦ by simp [Prod.ext_iff, hj.symm])
          (fun h ↦ False.elim (h (Finset.mem_univ _)))]
        simp [Prod.ext_iff, ha]
      simp [ha, hsum]
    · simp [ha, Prod.ext_iff]

variable {V : Type*} [Fintype V] {ch : CostlyChannel V} {X : Type*} [Fintype X] {q : ℕ}

/-- Asymptotic edge occurrence probability $\hat{P}_e = \mathbb{E}[N_e] / \mathbb{E}[L]$
(`paper.tex:609`). -/
def asymptoticEdgeProb (φ : FSCode ch X q) (src : IIDSource X)
    {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) (e : V × V) : ℝ :=
  expectedEdgeCount φ src hVG e / expectedCodewordLength φ src hVG

lemma asymptoticEdgeProb_def (φ : FSCode ch X q) (src : IIDSource X)
    {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) : asymptoticEdgeProb φ src hVG =
      fun e ↦ expectedEdgeCount φ src hVG e / expectedCodewordLength φ src hVG := by
  ext e; simp only [asymptoticEdgeProb]

@[simp] lemma asymptoticEdgeProb_apply (φ : FSCode ch X q) (src : IIDSource X)
    {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) (e : V × V) :
    asymptoticEdgeProb φ src hVG e =
      expectedEdgeCount φ src hVG e / expectedCodewordLength φ src hVG := by
  simp only [asymptoticEdgeProb]

lemma asymptoticEdgeProb_nonneg (φ : FSCode ch X q) (src : IIDSource X)
    {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) (e : V × V) :
    0 ≤ asymptoticEdgeProb φ src hVG e := by
  rw [asymptoticEdgeProb_apply]; exact div_nonneg (expectedEdgeCount_nonneg φ src hVG e)
    (le_trans zero_le_one (expectedCodewordLength_ge_one φ src hVG))

lemma asymptoticEdgeProb_eq_zero_of_not_adj (φ : FSCode ch X q) (src : IIDSource X)
    {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) {i j : V} (hij : ¬ ch.graph.Adj i j) :
    asymptoticEdgeProb φ src hVG (i, j) = 0 := by
  classical
  rw [asymptoticEdgeProb_apply, expectedEdgeCount_def, Finset.sum_eq_zero fun p _ ↦ ?_, zero_div]
  have hnot : (i, j) ∉ walkEdges ch (φ.codewalk p.1.1 p.2) := fun hmem ↦
    hij (((isValidEdgeSeq_def ch _).mp (isValidEdgeSeq_walkEdges ch _)).1 (i, j) hmem)
  rw [countEdgeOcc_def, List.count_eq_zero.mpr hnot, Nat.cast_zero, mul_zero]

/-- `asymptoticEdgeProb φ src hVG` is a probability distribution on `V × V`. -/
lemma isProbDist_asymptoticEdgeProb (φ : FSCode ch X q) (src : IIDSource X)
    {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) :
    IsProbDist (asymptoticEdgeProb φ src hVG) := by
  refine isProbDist_iff.mpr ⟨asymptoticEdgeProb_nonneg φ src hVG, ?_⟩
  simp_rw [asymptoticEdgeProb_apply, ← Finset.sum_div,
    sum_expectedEdgeCount_eq_expectedCodewordLength φ src hVG]
  exact div_self (ne_of_gt (lt_of_lt_of_le zero_lt_one (expectedCodewordLength_ge_one φ src hVG)))

/-- `asymptoticEdgeProb φ src hVG` is a stationary edge flow on the channel `ch`. -/
theorem isStationaryEdgeFlow_asymptoticEdgeProb (φ : FSCode ch X q) (src : IIDSource X)
    {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) :
    IsStationaryEdgeFlow ch (asymptoticEdgeProb φ src hVG) := by
  rw [isStationaryEdgeFlow_def]
  refine ⟨isProbDist_asymptoticEdgeProb φ src hVG,
    fun _ _ hij ↦ asymptoticEdgeProb_eq_zero_of_not_adj φ src hVG hij, fun i ↦ ?_⟩
  simp_rw [asymptoticEdgeProb_apply, ← Finset.sum_div,
    expectedEdgeCount_flowConservation φ src hVG i]

/-- Asymptotic vertex occurrence probability $\hat{P}_{v_i} = \sum_j \hat{P}_{e_{ij}}$
(`paper.tex:666`). -/
def asymptoticStateProb (φ : FSCode ch X q) (src : IIDSource X)
    {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) (v : V) : ℝ :=
  edgeFlowVertexMarginal (asymptoticEdgeProb φ src hVG) v

lemma asymptoticStateProb_def (φ : FSCode ch X q) (src : IIDSource X)
    {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) :
    asymptoticStateProb φ src hVG = edgeFlowVertexMarginal (asymptoticEdgeProb φ src hVG) := by
  ext v; simp only [asymptoticStateProb]

@[simp] lemma asymptoticStateProb_apply (φ : FSCode ch X q) (src : IIDSource X)
    {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) (v : V) :
    asymptoticStateProb φ src hVG v = ∑ j : V, asymptoticEdgeProb φ src hVG (v, j) := by
  simp only [asymptoticStateProb, edgeFlowVertexMarginal_apply]

/-- `asymptoticStateProb φ src hVG` is a probability distribution on `V`. -/
lemma isProbDist_asymptoticStateProb (φ : FSCode ch X q) (src : IIDSource X)
    {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) :
    IsProbDist (asymptoticStateProb φ src hVG) := by
  rw [asymptoticStateProb_def]
  exact (isStationaryEdgeFlow_asymptoticEdgeProb φ src hVG).isProbDist_vertexMarginal

end AsymptoticDistributions

section AsymptoticCostAndTotalCost

variable {V : Type*} [Fintype V] {ch : CostlyChannel V} {X : Type*} [Fintype X] {q : ℕ}

/-- Asymptotic average channel cost $A(\phi) = \sum_{e} \hat{P}_e w(e)$ (`paper.tex:615`). -/
def asymptoticAvgCost (φ : FSCode ch X q) (src : IIDSource X)
    {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) : ℝ :=
  edgeFlowAvgCost ch (asymptoticEdgeProb φ src hVG)

lemma asymptoticAvgCost_def (φ : FSCode ch X q) (src : IIDSource X)
    {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) :
    asymptoticAvgCost φ src hVG = edgeFlowAvgCost ch (asymptoticEdgeProb φ src hVG) := by
  simp only [asymptoticAvgCost]

lemma asymptoticAvgCost_eq_sum_prod (φ : FSCode ch X q) (src : IIDSource X)
    {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) : asymptoticAvgCost φ src hVG =
      ∑ e : V × V, asymptoticEdgeProb φ src hVG e * ch.cost e.1 e.2 := by
  rw [asymptoticAvgCost_def, edgeFlowAvgCost_eq_sum_prod]

/-- Expression of `asymptoticAvgCost` as expected codeword walk cost divided by expected codeword
length. -/
lemma asymptoticAvgCost_eq_expectedWalkCost_div (φ : FSCode ch X q) (src : IIDSource X)
    {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) :
    asymptoticAvgCost φ src hVG =
      (∑ p : StateSub VG × (Fin q → X),
        codewordStationaryDist φ src hVG p * walkCost ch (φ.codewalk p.1.1 p.2)) /
        expectedCodewordLength φ src hVG := by
  classical
  rw [asymptoticAvgCost_eq_sum_prod]
  simp_rw [asymptoticEdgeProb_apply, div_mul_eq_mul_div, ← Finset.sum_div]; congr 1
  simp_rw [expectedEdgeCount_def, Finset.sum_mul, Finset.sum_comm (s := Finset.univ)
    (t := (Finset.univ : Finset (StateSub VG × (Fin q → X)))), mul_assoc, ← Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← edgeSeqCost_walkEdges ch (φ.codewalk p.1.1 p.2), edgeSeqCost_eq_sum_countEdgeOcc]

/-- Total cost per source symbol $T(\phi) = f \cdot A(\phi)$ (`paper.tex:760`). -/
def totalCost (φ : FSCode ch X q) (src : IIDSource X)
    {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) : ℝ :=
  expansionFactor φ src hVG * asymptoticAvgCost φ src hVG

lemma totalCost_def (φ : FSCode ch X q) (src : IIDSource X)
    {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) :
    totalCost φ src hVG = expansionFactor φ src hVG * asymptoticAvgCost φ src hVG := by
  simp only [totalCost]

/-- Total cost per source symbol equals the stationary expected codeword walk cost divided by `q`.
-/
theorem totalCost_eq_expectedWalkCost_div (φ : FSCode ch X q) (src : IIDSource X)
    {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) (hq : 1 ≤ q) :
    totalCost φ src hVG = (∑ p : StateSub VG × (Fin q → X),
      codewordStationaryDist φ src hVG p * walkCost ch (φ.codewalk p.1.1 p.2)) / (q : ℝ) := by
  have hL := (lt_of_lt_of_le zero_lt_one (expectedCodewordLength_ge_one φ src hVG)).ne'
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
  rw [totalCost_def, expansionFactor_def, asymptoticAvgCost_eq_expectedWalkCost_div]
  field_simp [hL, hq_pos.ne']

end AsymptoticCostAndTotalCost

section WordValuedEdgeSequence

variable {V : Type*} [Fintype V] {ch : CostlyChannel V} {X : Type*} {q : ℕ}

private lemma list_getElem_congr {α : Type*} {l₁ l₂ : List α} (hl : l₁ = l₂) {i j : ℕ}
    (hij : i = j) (h₁ : i < l₁.length) (h₂ : j < l₂.length) : l₁[i]'h₁ = l₂[j]'h₂ :=
  hl ▸ hij ▸ rfl

/-- Cumulative codeword length $S_m = \sum_{i=0}^{m-1} L(\phi(v_i, x_i))$ along input `xs`. -/
def cumCodewordLength (φ : FSCode ch X q) (xs : ℕ → (Fin q → X)) : ℕ → ℕ
  | 0 => 0
  | m + 1 => cumCodewordLength φ xs m + (φ.codewalk (encodeStateSeq φ xs m) (xs m)).length

@[simp] lemma cumCodewordLength_zero (φ : FSCode ch X q) (xs : ℕ → (Fin q → X)) :
    cumCodewordLength φ xs 0 = 0 := by simp only [cumCodewordLength]

@[simp] lemma cumCodewordLength_succ (φ : FSCode ch X q) (xs : ℕ → (Fin q → X)) (m : ℕ) :
    cumCodewordLength φ xs (m + 1) = cumCodewordLength φ xs m +
      (φ.codewalk (encodeStateSeq φ xs m) (xs m)).length := by simp only [cumCodewordLength]

lemma cumCodewordLength_eq_sum (φ : FSCode ch X q) (xs : ℕ → (Fin q → X)) : ∀ m : ℕ,
    cumCodewordLength φ xs m =
      ∑ i ∈ Finset.range m, (φ.codewalk (encodeStateSeq φ xs i) (xs i)).length
  | 0 => by simp
  | m + 1 => by rw [cumCodewordLength_succ, cumCodewordLength_eq_sum φ xs m, Finset.sum_range_succ]

lemma strictMono_cumCodewordLength (φ : FSCode ch X q) (xs : ℕ → (Fin q → X)) :
    StrictMono (cumCodewordLength φ xs) :=
  strictMono_nat_of_lt_succ fun _ ↦ Nat.lt_add_of_pos_right (φ.pos_length _ _)

lemma le_cumCodewordLength (φ : FSCode ch X q) (xs : ℕ → (Fin q → X)) (m : ℕ) :
    m ≤ cumCodewordLength φ xs m := (strictMono_cumCodewordLength φ xs).id_le m

private lemma exists_lt_cumCodewordLength (φ : FSCode ch X q) (xs : ℕ → (Fin q → X)) (k : ℕ) :
    ∃ m : ℕ, k < cumCodewordLength φ xs (m + 1) :=
  ⟨k, Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (le_cumCodewordLength φ xs (k + 1))⟩

/-- Unique codeword block index `m` such that
`cumCodewordLength φ xs m ≤ k < cumCodewordLength φ xs (m + 1)`. -/
def blockOfEdgeIndex (φ : FSCode ch X q) (xs : ℕ → (Fin q → X)) (k : ℕ) : ℕ :=
  Nat.find (exists_lt_cumCodewordLength φ xs k)

lemma lt_cumCodewordLength_blockOfEdgeIndex_succ (φ : FSCode ch X q) (xs : ℕ → (Fin q → X))
    (k : ℕ) : k < cumCodewordLength φ xs (blockOfEdgeIndex φ xs k + 1) :=
  Nat.find_spec (exists_lt_cumCodewordLength φ xs k)

lemma cumCodewordLength_blockOfEdgeIndex_le (φ : FSCode ch X q) (xs : ℕ → (Fin q → X))
    (k : ℕ) : cumCodewordLength φ xs (blockOfEdgeIndex φ xs k) ≤ k := by
  cases h : blockOfEdgeIndex φ xs k with
  | zero => simp
  | succ m => exact Nat.le_of_not_gt (Nat.find_min (exists_lt_cumCodewordLength φ xs k)
      (show m < Nat.find (exists_lt_cumCodewordLength φ xs k) by
        change m < blockOfEdgeIndex φ xs k; omega))

lemma blockOfEdgeIndex_eq_iff (φ : FSCode ch X q) (xs : ℕ → (Fin q → X)) (k m : ℕ) :
    blockOfEdgeIndex φ xs k = m ↔
      cumCodewordLength φ xs m ≤ k ∧ k < cumCodewordLength φ xs (m + 1) := by
  refine ⟨fun h ↦ h ▸ ⟨cumCodewordLength_blockOfEdgeIndex_le φ xs k,
    lt_cumCodewordLength_blockOfEdgeIndex_succ φ xs k⟩, fun ⟨hle, hlt⟩ ↦ ?_⟩
  have h1 := cumCodewordLength_blockOfEdgeIndex_le φ xs k
  have h2 := lt_cumCodewordLength_blockOfEdgeIndex_succ φ xs k
  have hm := (strictMono_cumCodewordLength φ xs).monotone
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h <;>
    [have := hm (Nat.add_one_le_iff.mpr h); have := hm (Nat.add_one_le_iff.mpr h)] <;> omega

lemma blockOfEdgeIndex_cumCodewordLength_add (φ : FSCode ch X q) (xs : ℕ → (Fin q → X))
    {m i : ℕ} (hi : i < (φ.codewalk (encodeStateSeq φ xs m) (xs m)).length) :
    blockOfEdgeIndex φ xs (cumCodewordLength φ xs m + i) = m :=
  (blockOfEdgeIndex_eq_iff φ xs _ m).mpr
    ⟨Nat.le_add_right _ _, by rw [cumCodewordLength_succ]; omega⟩

lemma tendsto_blockOfEdgeIndex_atTop (φ : FSCode ch X q) (xs : ℕ → (Fin q → X)) :
    Tendsto (blockOfEdgeIndex φ xs) atTop atTop :=
  tendsto_atTop_atTop.mpr fun M ↦ ⟨cumCodewordLength φ xs M, fun n hn ↦ Nat.lt_succ_iff.mp
    ((strictMono_cumCodewordLength φ xs).lt_iff_lt.mp
      (lt_of_le_of_lt hn (lt_cumCodewordLength_blockOfEdgeIndex_succ φ xs n)))⟩

/-- The `k`-th edge $E_{k+1}$ in the concatenated finite-state word-valued edge sequence. -/
def wordValuedEdgeAt (φ : FSCode ch X q) (xs : ℕ → (Fin q → X)) (k : ℕ) : V × V :=
  let m := blockOfEdgeIndex φ xs k
  (encodeWordSeq φ xs m)[k - cumCodewordLength φ xs m]'(by
    have h1 : cumCodewordLength φ xs m ≤ k := cumCodewordLength_blockOfEdgeIndex_le φ xs k
    have h2 : k < cumCodewordLength φ xs (m + 1) :=
      lt_cumCodewordLength_blockOfEdgeIndex_succ φ xs k
    rw [encodeWordSeq_def, length_walkEdges]; rw [cumCodewordLength_succ] at h2; omega)

lemma wordValuedEdgeAt_cumCodewordLength_add (φ : FSCode ch X q) (xs : ℕ → (Fin q → X))
    {m i : ℕ} (hi : i < (encodeWordSeq φ xs m).length) :
    wordValuedEdgeAt φ xs (cumCodewordLength φ xs m + i) = (encodeWordSeq φ xs m)[i]'hi := by
  have hm := blockOfEdgeIndex_cumCodewordLength_add φ xs
    (by simpa [encodeWordSeq_def, length_walkEdges] using hi)
  exact list_getElem_congr (congrArg (encodeWordSeq φ xs) hm)
    (by rw [hm, Nat.add_sub_cancel_left]) _ hi

/-- Length-`n` prefix $E_1^n$ of the concatenated finite-state word-valued edge sequence. -/
def wordValuedEdgePrefix (φ : FSCode ch X q) (xs : ℕ → (Fin q → X)) (n : ℕ) : List (V × V) :=
  List.ofFn fun k : Fin n ↦ wordValuedEdgeAt φ xs k.1

lemma wordValuedEdgePrefix_def (φ : FSCode ch X q) (xs : ℕ → (Fin q → X)) (n : ℕ) :
    wordValuedEdgePrefix φ xs n = List.ofFn fun k : Fin n ↦ wordValuedEdgeAt φ xs k.1 := by
  simp only [wordValuedEdgePrefix]

@[simp] lemma length_wordValuedEdgePrefix (φ : FSCode ch X q) (xs : ℕ → (Fin q → X)) (n : ℕ) :
    (wordValuedEdgePrefix φ xs n).length = n := by simp [wordValuedEdgePrefix_def]

@[simp] lemma wordValuedEdgePrefix_zero (φ : FSCode ch X q) (xs : ℕ → (Fin q → X)) :
    wordValuedEdgePrefix φ xs 0 = [] := by simp [wordValuedEdgePrefix_def]

lemma getElem_wordValuedEdgePrefix (φ : FSCode ch X q) (xs : ℕ → (Fin q → X)) {n k : ℕ}
    (hk : k < (wordValuedEdgePrefix φ xs n).length) :
    (wordValuedEdgePrefix φ xs n)[k]'hk = wordValuedEdgeAt φ xs k := by
  simp [wordValuedEdgePrefix_def]

lemma take_wordValuedEdgePrefix (φ : FSCode ch X q) (xs : ℕ → (Fin q → X)) {n₁ n₂ : ℕ}
    (hle : n₁ ≤ n₂) : (wordValuedEdgePrefix φ xs n₂).take n₁ = wordValuedEdgePrefix φ xs n₁ := by
  refine List.ext_getElem (by simp [hle]) fun k hk₁ hk₂ ↦ ?_
  have hk₂' : k < (wordValuedEdgePrefix φ xs n₂).length := by simp at hk₁ ⊢; omega
  rw [List.getElem_take, getElem_wordValuedEdgePrefix φ xs hk₂',
    getElem_wordValuedEdgePrefix φ xs hk₂]

private lemma prefix_wordValuedEdgePrefix_of_le (φ : FSCode ch X q) (xs : ℕ → (Fin q → X))
    {n₁ n₂ : ℕ} (hle : n₁ ≤ n₂) : wordValuedEdgePrefix φ xs n₁ <+: wordValuedEdgePrefix φ xs n₂ :=
  take_wordValuedEdgePrefix φ xs hle ▸ List.take_prefix n₁ _

private lemma length_flatMap_encodeWordSeq (φ : FSCode ch X q) (xs : ℕ → (Fin q → X)) : ∀ m : ℕ,
    ((List.range m).flatMap (encodeWordSeq φ xs)).length = cumCodewordLength φ xs m
  | 0 => by simp
  | m + 1 => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
      length_flatMap_encodeWordSeq φ xs m, cumCodewordLength_succ, encodeWordSeq_def,
      length_walkEdges]

/-- Concatenating the first `m` codewords agrees with `wordValuedEdgePrefix` at
`cumCodewordLength φ xs m`. -/
lemma wordValuedEdgePrefix_cumCodewordLength (φ : FSCode ch X q) (xs : ℕ → (Fin q → X)) :
    ∀ m : ℕ, wordValuedEdgePrefix φ xs (cumCodewordLength φ xs m) =
      (List.range m).flatMap (encodeWordSeq φ xs)
  | 0 => by simp
  | m + 1 => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
      ← wordValuedEdgePrefix_cumCodewordLength φ xs m]
    refine List.ext_getElem (by simp [cumCodewordLength_succ, encodeWordSeq_def,
        length_walkEdges]) fun k hk₁ _ ↦ ?_
    have hk_lt : k < cumCodewordLength φ xs (m + 1) := by simpa using hk₁
    rw [getElem_wordValuedEdgePrefix φ xs hk₁]
    by_cases hk_m : k < cumCodewordLength φ xs m
    · have hk_p : k < (wordValuedEdgePrefix φ xs (cumCodewordLength φ xs m)).length := by
        simpa using hk_m
      rw [List.getElem_append_left hk_p, getElem_wordValuedEdgePrefix φ xs hk_p]
    · have hlen_m := length_wordValuedEdgePrefix φ xs (cumCodewordLength φ xs m)
      rw [List.getElem_append_right (by omega)]
      have hi : k - cumCodewordLength φ xs m < (encodeWordSeq φ xs m).length := by
        rw [encodeWordSeq_def, length_walkEdges]; rw [cumCodewordLength_succ] at hk_lt; omega
      have hj : k - (wordValuedEdgePrefix φ xs (cumCodewordLength φ xs m)).length <
          (encodeWordSeq φ xs m).length := by rw [hlen_m]; exact hi
      exact (congrArg (wordValuedEdgeAt φ xs) (by omega)).trans
        ((wordValuedEdgeAt_cumCodewordLength_add φ xs hi).trans
          (list_getElem_congr rfl (by rw [hlen_m]) hi hj))

/-- When `cumCodewordLength φ xs m ≤ n < cumCodewordLength φ xs (m + 1)`, `wordValuedEdgePrefix`
consists of the first `m` codewords followed by a prefix of the `m`-th codeword. -/
lemma wordValuedEdgePrefix_eq_take (φ : FSCode ch X q) (xs : ℕ → (Fin q → X)) {m n : ℕ}
    (hle : cumCodewordLength φ xs m ≤ n) (hlt : n < cumCodewordLength φ xs (m + 1)) :
    wordValuedEdgePrefix φ xs n = (List.range m).flatMap (encodeWordSeq φ xs) ++
      (encodeWordSeq φ xs m).take (n - cumCodewordLength φ xs m) := by
  rw [← take_wordValuedEdgePrefix φ xs hlt.le, wordValuedEdgePrefix_cumCodewordLength,
    List.range_succ, List.flatMap_append, List.flatMap_singleton, List.take_append,
    length_flatMap_encodeWordSeq,
    List.take_of_length_le (by rw [length_flatMap_encodeWordSeq]; exact hle)]

private lemma walkEdges_head_last_of_pos {s t : V} (p : ArrowWalk ch.graph.AdjHom s t)
    (hp : 0 < p.length) : (walkEdges ch p).head?.map Prod.fst = some s ∧
      (walkEdges ch p).getLast?.map Prod.snd = some t := by
  let _ : Quiver V := ⟨ch.graph.AdjHom⟩
  induction p with
  | nil => simp at hp
  | @cons u t' q e ih =>
    cases q with
    | nil => simp
    | @cons w _ q' e₁ =>
      refine ⟨?_, by simp⟩
      rw [walkEdges_cons, List.head?_append_of_ne_nil _ (List.ne_nil_of_length_pos (by simp))]
      exact (ih (by simp)).1

private lemma isValidEdgeSeq_flatMap_encodeWordSeq (φ : FSCode ch X q) (xs : ℕ → (Fin q → X)) :
    ∀ m : ℕ, IsValidEdgeSeq ch ((List.range m).flatMap (encodeWordSeq φ xs)) ∧
      (0 < m → ((List.range m).flatMap (encodeWordSeq φ xs)).getLast?.map Prod.snd =
        some (encodeStateSeq φ xs m))
  | 0 => by simp [isValidEdgeSeq_def]
  | m + 1 => by
    obtain ⟨hval, hlast⟩ := isValidEdgeSeq_flatMap_encodeWordSeq φ xs m
    rw [isValidEdgeSeq_def] at hval
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, isValidEdgeSeq_def]
    have hcur := (isValidEdgeSeq_def ch _).mp
      (isValidEdgeSeq_walkEdges ch (φ.codewalk (encodeStateSeq φ xs m) (xs m)))
    obtain ⟨hhead, hlast_cur⟩ := walkEdges_head_last_of_pos
      (φ.codewalk (encodeStateSeq φ xs m) (xs m)) (φ.pos_length _ _)
    rw [← encodeWordSeq_def] at hcur hhead hlast_cur
    have hne : encodeWordSeq φ xs m ≠ [] := List.ne_nil_of_length_pos
      (by rw [encodeWordSeq_def, length_walkEdges]; exact φ.pos_length _ _)
    refine ⟨⟨fun e he ↦ (List.mem_append.mp he).elim (hval.1 e) (hcur.1 e), ?_⟩, fun _ ↦ ?_⟩
    · refine hval.2.append hcur.2 fun x hx y hy ↦ ?_
      cases m with
      | zero => simp at hx
      | succ m' =>
        have hlast_m := hlast (Nat.succ_pos m')
        rw [Option.mem_def] at hx hy; rw [hx, Option.map_some, Option.some.injEq] at hlast_m
        exact hlast_m.trans (by simpa [hy] using hhead : y.1 = encodeStateSeq φ xs (m' + 1)).symm
    · rw [List.getLast?_append_of_ne_nil _ hne]; simpa [encodeStateSeq_succ] using hlast_cur

/-- Every finite prefix of the word-valued edge sequence is a valid directed edge sequence in
`ch.graph`. -/
theorem isValidEdgeSeq_wordValuedEdgePrefix (φ : FSCode ch X q) (xs : ℕ → (Fin q → X)) (n : ℕ) :
    IsValidEdgeSeq ch (wordValuedEdgePrefix φ xs n) := by
  have hpref : wordValuedEdgePrefix φ xs n <+: (List.range n).flatMap (encodeWordSeq φ xs) :=
    wordValuedEdgePrefix_cumCodewordLength φ xs n ▸
      prefix_wordValuedEdgePrefix_of_le φ xs (le_cumCodewordLength φ xs n)
  obtain ⟨t, ht⟩ := hpref
  have hvalid := (isValidEdgeSeq_def ch _).mp (isValidEdgeSeq_flatMap_encodeWordSeq φ xs n).1
  rw [← ht] at hvalid; rw [isValidEdgeSeq_def]
  exact ⟨fun e he ↦ hvalid.1 e (List.mem_append_left t he), (List.isChain_append.mp hvalid.2).1⟩

private lemma seq_cum_congr (φ : FSCode ch X q) {xs ys : ℕ → (Fin q → X)} : ∀ m : ℕ,
    (∀ i < m, xs i = ys i) → encodeStateSeq φ xs m = encodeStateSeq φ ys m ∧
      cumCodewordLength φ xs m = cumCodewordLength φ ys m
  | 0, _ => by simp
  | m + 1, h => by
    obtain ⟨hs, hc⟩ := seq_cum_congr φ m fun i hi ↦ h i (Nat.lt_succ_of_lt hi)
    have hm := h m (Nat.lt_succ_self m)
    exact ⟨by rw [encodeStateSeq_succ, encodeStateSeq_succ, hs, hm],
      by rw [cumCodewordLength_succ, cumCodewordLength_succ, hc, hs, hm]⟩

private lemma walkEdges_codewalk_congr (φ : FSCode ch X q) {s₁ s₂ : V} (hs : s₁ = s₂)
    {w₁ w₂ : Fin q → X} (hw : w₁ = w₂) :
    walkEdges ch (φ.codewalk s₁ w₁) = walkEdges ch (φ.codewalk s₂ w₂) := hs ▸ hw ▸ rfl

private lemma wordValuedEdgePrefix_congr (φ : FSCode ch X q) {xs ys : ℕ → (Fin q → X)} (n : ℕ)
    (h : ∀ i < n, xs i = ys i) : wordValuedEdgePrefix φ xs n = wordValuedEdgePrefix φ ys n := by
  refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
  have hk_n : k < n := by simpa using hk₁
  rw [getElem_wordValuedEdgePrefix φ xs hk₁, getElem_wordValuedEdgePrefix φ ys hk₂]
  let m := blockOfEdgeIndex φ xs k
  have hm_le : m ≤ k := (le_cumCodewordLength φ xs m).trans
    (cumCodewordLength_blockOfEdgeIndex_le φ xs k)
  obtain ⟨hs, hc1⟩ := seq_cum_congr φ m fun i hi ↦ h i (by omega)
  have hc2 := (seq_cum_congr φ (m + 1) fun i hi ↦ h i (by omega)).2
  have hm_eq : blockOfEdgeIndex φ ys k = m := (blockOfEdgeIndex_eq_iff φ ys k m).mpr
    ⟨hc1 ▸ cumCodewordLength_blockOfEdgeIndex_le φ xs k,
     hc2 ▸ lt_cumCodewordLength_blockOfEdgeIndex_succ φ xs k⟩
  have hword : encodeWordSeq φ xs m = encodeWordSeq φ ys m := by
    rw [encodeWordSeq_def, encodeWordSeq_def]; exact walkEdges_codewalk_congr φ hs (h m (by omega))
  dsimp only [wordValuedEdgeAt]
  exact list_getElem_congr (by rw [hm_eq, hword]) (by rw [hm_eq, hc1]) _ _

/-- For every horizon `n`, `xs ↦ wordValuedEdgePrefix φ xs n` is measurable. -/
lemma measurable_wordValuedEdgePrefix [Finite X] [MeasurableSpace V]
    [MeasurableSpace X] [MeasurableSingletonClass X] (φ : FSCode ch X q) (n : ℕ) :
    Measurable (fun xs : ℕ → (Fin q → X) ↦ wordValuedEdgePrefix φ xs n) := by
  by_cases hNE : Nonempty (Fin q → X)
  · obtain ⟨w₀⟩ := hNE
    let extend : (Fin n → (Fin q → X)) → ℕ → (Fin q → X) :=
      fun w i ↦ if hi : i < n then w ⟨i, hi⟩ else w₀
    have hcomp : (fun xs : ℕ → (Fin q → X) ↦ wordValuedEdgePrefix φ xs n) =
        (fun w : Fin n → (Fin q → X) ↦ wordValuedEdgePrefix φ (extend w) n) ∘
          (fun xs (i : Fin n) ↦ xs i.1) := by
      ext1 xs; exact wordValuedEdgePrefix_congr φ n fun i hi ↦ by simp [extend, hi]
    rw [hcomp]
    exact Measurable.of_discrete.comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1)
  · intro s _; convert MeasurableSet.empty; ext xs; exact False.elim (hNE ⟨xs 0⟩)

end WordValuedEdgeSequence

section AsymptoticOccurrenceLemma2

variable {V : Type*} [Fintype V] {ch : CostlyChannel V} {X : Type*} [Fintype X] {q : ℕ}

private lemma sum_range_observable_eq_sum_visitCount {α : Type*} [Fintype α]
    (z : ℕ → α) (g : α → ℝ) (M : ℕ) :
    ∑ m ∈ Finset.range M, g (z m) = ∑ p : α, (visitCount z p M : ℝ) * g p := by
  classical
  have hterm (m : ℕ) : g (z m) = ∑ p : α, if z m = p then g p else 0 := by simp [eq_comm]
  simp_rw [hterm, Finset.sum_comm (s := Finset.range M) (t := (Finset.univ : Finset α))]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [visitCount_eq_count, Nat.count_eq_card_filter_range, Finset.card_filter,
    Nat.cast_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun m _ ↦ by split_ifs <;> simp

omit [Fintype X] in
private lemma walkEdges_encodeCodewordSubSeq (φ : FSCode ch X q) {VG : Finset V}
    (hVG : IsClosedIrredStateSet φ VG) (xs : ℕ → (Fin q → X)) (m : ℕ) :
    walkEdges ch (φ.codewalk (encodeCodewordSubSeq φ hVG xs m).1.1
        (encodeCodewordSubSeq φ hVG xs m).2) =
      walkEdges ch (φ.codewalk (encodeStateSeq φ xs m) (xs m)) :=
  walkEdges_codewalk_congr φ (by rw [encodeCodewordSubSeq_def]) (by rw [encodeCodewordSubSeq_def])

private theorem ae_tendsto_codewordObservable_div [MeasurableSpace X] [MeasurableSingletonClass X]
    (φ : FSCode ch X q) (src : IIDSource X) {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG)
    (g : StateSub VG × (Fin q → X) → ℝ) :
    ∀ᵐ xs ∂Measure.infinitePi (fun _ : ℕ ↦ (wordPMF src q).toMeasure),
      Tendsto (fun M : ℕ ↦ (∑ m ∈ Finset.range M, g (encodeCodewordSubSeq φ hVG xs m)) / M)
        atTop (𝓝 (∑ p : StateSub VG × (Fin q → X), codewordStationaryDist φ src hVG p * g p)) := by
  classical
  let _ : MeasurableSpace V := ⊤; have _ : DiscreteMeasurableSpace V := ⟨fun _ ↦ trivial⟩
  let μ := Measure.infinitePi (fun _ : ℕ ↦ (wordPMF src q).toMeasure)
  let ν := (initCodewordDist_isProbDist φ src hVG).toPMF.toMeasure
  have hU := codewordTransitionMatrix_isUnichain φ src hVG
  have hκ := (Matrix.isUnichain_iff_isUnichain_toKernel_of_isStochasticMatrix
    (codewordTransitionMatrix_isStochasticMatrix φ src hVG)).mp hU
  have hLaw := encodeCodewordSeq_hasLaw_markovChainLaw φ src hVG
  have hp : ∀ p : StateSub VG × (Fin q → X), ∀ᵐ xs ∂μ,
      Tendsto (fun M : ℕ ↦ (visitCount (encodeCodewordSubSeq φ hVG xs) p M : ℝ) / M)
        atTop (𝓝 (codewordStationaryDist φ src hVG p)) := fun p ↦ by
    have hκ_ae := hLaw.map_eq ▸ hκ.ae_tendsto_visitCount_div_markovChainLaw ν p
    have hstat : hκ.stationary.real {p} = codewordStationaryDist φ src hVG p := by
      rw [← hU.stationary_eq_toKernel_stationary p, codewordStationaryDist_eq φ src hVG p,
        ← codewordStationaryDist_apply]
    filter_upwards [ae_of_ae_map hLaw.aemeasurable hκ_ae] with xs hxs
    have hshift : shift (StateSub VG × (Fin q → X)) (encodeCodewordSubSeq φ hVG xs) =
        fun k ↦ encodeCodewordSubSeq φ hVG xs (k + 1) := funext fun k ↦ shift_iterate_apply 1 k _
    rw [hstat, ← hshift] at hxs
    exact (tendsto_visitCount_shift_iterate_div_iff (encodeCodewordSubSeq φ hVG xs) p 1 _).mp hxs
  filter_upwards [ae_all_iff.mpr hp] with xs hxs
  refine (tendsto_finsetSum Finset.univ fun p _ ↦
    (hxs p).mul (tendsto_const_nhds (x := g p))).congr fun M ↦ ?_
  rw [sum_range_observable_eq_sum_visitCount (encodeCodewordSubSeq φ hVG xs) g M, Finset.sum_div]
  exact Finset.sum_congr rfl fun p _ ↦ by ring

/-- Almost-sure convergence of `cumCodewordLength φ xs M / M` to `expectedCodewordLength φ src hVG`
under the i.i.d. source measure. -/
theorem ae_tendsto_cumCodewordLength_div [MeasurableSpace X] [MeasurableSingletonClass X]
    (φ : FSCode ch X q) (src : IIDSource X) {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) :
    ∀ᵐ xs ∂Measure.infinitePi (fun _ : ℕ ↦ (wordPMF src q).toMeasure),
      Tendsto (fun M : ℕ ↦ (cumCodewordLength φ xs M : ℝ) / M)
        atTop (𝓝 (expectedCodewordLength φ src hVG)) := by
  have h := ae_tendsto_codewordObservable_div φ src hVG
    (fun p ↦ ((φ.codewalk p.1.1 p.2).length : ℝ))
  rw [← expectedCodewordLength_def] at h
  filter_upwards [h] with xs hxs
  refine hxs.congr fun M ↦ ?_
  simp only [cumCodewordLength_eq_sum, Nat.cast_sum, ← length_walkEdges ch,
    walkEdges_encodeCodewordSubSeq]

/-- Almost-sure convergence of `blockOfEdgeIndex φ xs n / n` to
`(expectedCodewordLength φ src hVG)⁻¹` under the i.i.d. source measure. -/
theorem ae_tendsto_blockOfEdgeIndex_div [MeasurableSpace X] [MeasurableSingletonClass X]
    (φ : FSCode ch X q) (src : IIDSource X) {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) :
    ∀ᵐ xs ∂Measure.infinitePi (fun _ : ℕ ↦ (wordPMF src q).toMeasure),
      Tendsto (fun n : ℕ ↦ (blockOfEdgeIndex φ xs n : ℝ) / n)
        atTop (𝓝 (expectedCodewordLength φ src hVG)⁻¹) := by
  have hL_pos := lt_of_lt_of_le zero_lt_one (expectedCodewordLength_ge_one φ src hVG)
  filter_upwards [ae_tendsto_cumCodewordLength_div φ src hVG] with xs hxs
  have hm_top := tendsto_blockOfEdgeIndex_atTop φ xs
  have h_ratio : Tendsto (fun n ↦ ((blockOfEdgeIndex φ xs n + 1 : ℕ) : ℝ) /
      (blockOfEdgeIndex φ xs n : ℝ)) atTop (𝓝 1) := by
    simpa only [add_zero] using ((tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hm_top))).congr'
      ((hm_top.eventually_ge_atTop 1).mono fun n hn ↦ by
        have hm_ne : (blockOfEdgeIndex φ xs n : ℝ) ≠ 0 := by positivity
        dsimp only [Function.comp_apply]; push_cast; field_simp [hm_ne])
  have hhigh : Tendsto (fun n ↦ (cumCodewordLength φ xs (blockOfEdgeIndex φ xs n + 1) : ℝ) /
      (blockOfEdgeIndex φ xs n : ℝ)) atTop (𝓝 (expectedCodewordLength φ src hVG)) := by
    simpa only [mul_one] using ((hxs.comp ((tendsto_add_atTop_nat 1).comp hm_top)).mul
      h_ratio).congr' ((hm_top.eventually_ge_atTop 1).mono fun n hn ↦ by
        have hm1_ne : ((blockOfEdgeIndex φ xs n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        exact div_mul_div_cancel₀ hm1_ne)
  have h_div_m : Tendsto (fun n : ℕ ↦ (n : ℝ) / (blockOfEdgeIndex φ xs n : ℝ))
      atTop (𝓝 (expectedCodewordLength φ src hVG)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (hxs.comp hm_top) hhigh
      (Eventually.of_forall fun n : ℕ ↦ div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (cumCodewordLength_blockOfEdgeIndex_le φ xs n)) (Nat.cast_nonneg _))
      (Eventually.of_forall fun n : ℕ ↦ div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (lt_cumCodewordLength_blockOfEdgeIndex_succ φ xs n).le)
        (Nat.cast_nonneg _))
  simpa [inv_div] using h_div_m.inv₀ hL_pos.ne'

omit [Fintype V] in
private lemma countEdgeOcc_flatMap_range [DecidableEq V] (e : V × V) (f : ℕ → List (V × V)) :
    ∀ m : ℕ, countEdgeOcc e ((List.range m).flatMap f) =
      ∑ i ∈ Finset.range m, countEdgeOcc e (f i)
  | 0 => by simp [countEdgeOcc_def]
  | m + 1 => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, countEdgeOcc_append,
      countEdgeOcc_flatMap_range e f m, Finset.sum_range_succ]

omit [Fintype V] in
private lemma countEdgeOcc_mono_prefix [DecidableEq V] {e : V × V} {l₁ l₂ : List (V × V)}
    (h : l₁ <+: l₂) : countEdgeOcc e l₁ ≤ countEdgeOcc e l₂ := by
  obtain ⟨t, rfl⟩ := h; rw [countEdgeOcc_append]; exact Nat.le_add_right _ _

/-- **Lemma 2, almost-sure edge frequency convergence**: almost surely under `wordPMF src q`,
the empirical edge frequency `countEdgeOcc e (wordValuedEdgePrefix φ xs n) / n` converges to
`asymptoticEdgeProb φ src hVG e`. -/
theorem ae_tendsto_countEdgeOcc_div [DecidableEq V]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (φ : FSCode ch X q) (src : IIDSource X) {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG)
    (e : V × V) :
    ∀ᵐ xs ∂Measure.infinitePi (fun _ : ℕ ↦ (wordPMF src q).toMeasure),
      Tendsto (fun n : ℕ ↦ (countEdgeOcc e (wordValuedEdgePrefix φ xs n) : ℝ) / n)
        atTop (𝓝 (asymptoticEdgeProb φ src hVG e)) := by
  have hobs := ae_tendsto_codewordObservable_div φ src hVG
    (fun p ↦ (countEdgeOcc e (walkEdges ch (φ.codewalk p.1.1 p.2)) : ℝ))
  filter_upwards [hobs, ae_tendsto_blockOfEdgeIndex_div φ src hVG] with xs hxs_obs hxs_blk
  have hm_top := tendsto_blockOfEdgeIndex_atTop φ xs
  have hsum_lim : Tendsto (fun M : ℕ ↦
      (countEdgeOcc e ((List.range M).flatMap (encodeWordSeq φ xs)) : ℝ) / M)
      atTop (𝓝 (expectedEdgeCount φ src hVG e)) := by
    rw [expectedEdgeCount_def]; refine hxs_obs.congr fun M ↦ ?_
    simp only [countEdgeOcc_flatMap_range, Nat.cast_sum, encodeWordSeq_def,
      walkEdges_encodeCodewordSubSeq]
  have hblock_lim (b : ℕ → ℕ) (hb_top : Tendsto b atTop atTop)
      (hb_div : Tendsto (fun n ↦ (b n : ℝ) / n) atTop (𝓝 (expectedCodewordLength φ src hVG)⁻¹)) :
      Tendsto (fun n ↦ (countEdgeOcc e (wordValuedEdgePrefix φ xs
        (cumCodewordLength φ xs (b n))) : ℝ) / n)
        atTop (𝓝 (asymptoticEdgeProb φ src hVG e)) := by
    simpa only [← div_eq_mul_inv, ← asymptoticEdgeProb_apply] using
      ((hsum_lim.comp hb_top).mul hb_div).congr' ((hb_top.eventually_ge_atTop 1).mono fun n hn ↦ by
        have hb_ne : (b n : ℝ) ≠ 0 := by positivity
        dsimp only [Function.comp_apply]
        rw [wordValuedEdgePrefix_cumCodewordLength, div_mul_div_cancel₀ hb_ne])
  have hblk1 : Tendsto (fun n ↦ ((blockOfEdgeIndex φ xs n + 1 : ℕ) : ℝ) / n)
      atTop (𝓝 (expectedCodewordLength φ src hVG)⁻¹) := by
    simpa only [add_zero] using (hxs_blk.add
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).congr'
      ((eventually_ge_atTop 1).mono fun n hn ↦ by
        have hn_ne : (n : ℝ) ≠ 0 := by positivity
        dsimp only [Function.comp_apply]; push_cast; field_simp [hn_ne])
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (hblock_lim (blockOfEdgeIndex φ xs) hm_top hxs_blk)
    (hblock_lim (fun n ↦ blockOfEdgeIndex φ xs n + 1)
      ((tendsto_add_atTop_nat 1).comp hm_top) hblk1)
    (Eventually.of_forall fun n : ℕ ↦ div_le_div_of_nonneg_right (Nat.cast_le.mpr
      (countEdgeOcc_mono_prefix (prefix_wordValuedEdgePrefix_of_le φ xs
        (cumCodewordLength_blockOfEdgeIndex_le φ xs n)))) (Nat.cast_nonneg _))
    (Eventually.of_forall fun n : ℕ ↦ div_le_div_of_nonneg_right (Nat.cast_le.mpr
      (countEdgeOcc_mono_prefix (prefix_wordValuedEdgePrefix_of_le φ xs
        (lt_cumCodewordLength_blockOfEdgeIndex_succ φ xs n).le))) (Nat.cast_nonneg _))

omit [Fintype X] in
private lemma countEdgeOcc_wordValuedEdgePrefix_le [DecidableEq V]
    (φ : FSCode ch X q) (xs : ℕ → (Fin q → X)) (e : V × V) (n : ℕ) :
    (countEdgeOcc e (wordValuedEdgePrefix φ xs n) : ℝ) ≤ n := by
  exact_mod_cast (countEdgeOcc_def e _ ▸ List.count_le_length.trans_eq
    (length_wordValuedEdgePrefix φ xs n))

private lemma integrable_countEdgeOcc_wordValuedEdgePrefix [DecidableEq V]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (φ : FSCode ch X q) (src : IIDSource X) (e : V × V) (n : ℕ) :
    Integrable (fun xs ↦ (countEdgeOcc e (wordValuedEdgePrefix φ xs n) : ℝ))
      (Measure.infinitePi (fun _ : ℕ ↦ (wordPMF src q).toMeasure)) := by
  let _ : MeasurableSpace V := ⊤; have _ : DiscreteMeasurableSpace V := ⟨fun _ ↦ trivial⟩
  have hm : Measurable (fun xs ↦ (countEdgeOcc e (wordValuedEdgePrefix φ xs n) : ℝ)) :=
    (Measurable.of_discrete (f := fun l : List (V × V) ↦ (countEdgeOcc e l : ℝ))).comp
      (measurable_wordValuedEdgePrefix φ n)
  exact Integrable.of_bound hm.aestronglyMeasurable (n : ℝ) (Eventually.of_forall fun xs ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact countEdgeOcc_wordValuedEdgePrefix_le φ xs e n)

/-- **Lemma 2 (`state::lemma:asymptotic_occurrence`, `paper.tex:609`)**:
$\lim_{n \to \infty} \frac{1}{n} \mathbb{E}[N_e(E_1^n)] = \hat{P}_e =
\mathbb{E}[N_e] / \mathbb{E}[L]$. -/
theorem tendsto_asymptoticEdgeProb [DecidableEq V]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (φ : FSCode ch X q) (src : IIDSource X) {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG)
    (e : V × V) :
    Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * ∫ xs : ℕ → (Fin q → X),
        (countEdgeOcc e (wordValuedEdgePrefix φ xs n) : ℝ)
          ∂Measure.infinitePi (fun _ : ℕ ↦ (wordPMF src q).toMeasure))
      atTop (𝓝 (asymptoticEdgeProb φ src hVG e)) := by
  have hdom := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun n ↦ ((integrable_countEdgeOcc_wordValuedEdgePrefix φ src e n).div_const
      (n : ℝ)).aestronglyMeasurable)
    (integrable_const (1 : ℝ))
    (fun n ↦ Eventually.of_forall fun xs ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
      by_cases hn : n = 0
      · simp [hn]
      · exact (div_le_one (by positivity)).mpr (countEdgeOcc_wordValuedEdgePrefix_le φ xs e n))
    (ae_tendsto_countEdgeOcc_div φ src hVG e)
  rw [integral_const, probReal_univ, one_smul] at hdom
  exact hdom.congr fun n ↦ by rw [integral_div, div_eq_inv_mul, one_div]

/-- **Lemma 2 (`state::lemma:asymptotic_occurrence`, `paper.tex:615`)**:
$\lim_{n \to \infty} \frac{1}{n} \mathbb{E}[W(E_1^n)] = A(\phi) = \sum_{e} \hat{P}_e w(e)$. -/
theorem tendsto_asymptoticAvgCost [MeasurableSpace X] [MeasurableSingletonClass X]
    (φ : FSCode ch X q) (src : IIDSource X) {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) :
    Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * ∫ xs : ℕ → (Fin q → X),
        edgeSeqCost ch (wordValuedEdgePrefix φ xs n)
          ∂Measure.infinitePi (fun _ : ℕ ↦ (wordPMF src q).toMeasure))
      atTop (𝓝 (asymptoticAvgCost φ src hVG)) := by
  classical
  have hsum_lim := tendsto_finsetSum Finset.univ fun e _ ↦
    (tendsto_asymptoticEdgeProb φ src hVG e).mul (tendsto_const_nhds (x := ch.cost e.1 e.2))
  rw [← asymptoticAvgCost_eq_sum_prod] at hsum_lim
  refine hsum_lim.congr fun n ↦ ?_
  simp only [edgeSeqCost_eq_sum_countEdgeOcc]
  rw [integral_finsetSum _ fun e _ ↦
    (integrable_countEdgeOcc_wordValuedEdgePrefix φ src e n).mul_const _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [integral_mul_const]; ring

/-- **Vertex occurrence frequency (`paper.tex:659, 666`)**:
$\lim_{n \to \infty} \frac{1}{n} \mathbb{E}[N_v(E_1^n)] = \hat{P}_v = \sum_j \hat{P}_{e_{vj}}$. -/
theorem tendsto_asymptoticStateProb [DecidableEq V]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (φ : FSCode ch X q) (src : IIDSource X) {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG)
    (v : V) :
    Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * ∫ xs : ℕ → (Fin q → X),
        (countOutVertexOcc v (wordValuedEdgePrefix φ xs n) : ℝ)
          ∂Measure.infinitePi (fun _ : ℕ ↦ (wordPMF src q).toMeasure))
      atTop (𝓝 (asymptoticStateProb φ src hVG v)) := by
  have hsum_lim := tendsto_finsetSum Finset.univ fun j _ ↦
    tendsto_asymptoticEdgeProb φ src hVG (v, j)
  rw [← asymptoticStateProb_apply] at hsum_lim
  refine hsum_lim.congr fun n ↦ ?_
  simp only [countOutVertexOcc_eq_sum_countEdgeOcc, Nat.cast_sum]
  rw [integral_finsetSum _ fun j _ ↦
    integrable_countEdgeOcc_wordValuedEdgePrefix φ src (v, j) n, Finset.mul_sum]

end AsymptoticOccurrenceLemma2

end Papers.arxiv_2205_03731

end
