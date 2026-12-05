module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishwanath R. Singireddy, Manjanna Basappa,
   "Max-Min $k$-Dispersion on a Convex Polygon", arXiv:2205.02021,
   https://arxiv.org/abs/2205.02021. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Query.BinarySearch
public import Papers.arxiv_2205_02021.Prelims

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4: Binary Search, Refutations, and Small-`k` 2-Way Greedy

This module formalizes our complete mathematical audit of Section 4 (`main.tex:606-719`) of
Singireddy and Basappa, *"Max-Min $k$-Dispersion on a Convex Polygon"* (`arXiv:2205.02021`):

## Part A: Algorithm 1 Binary Search over `C'` (`main.tex:633, 672-693`)

* `algorithm1_l685_update_false`: the literal YES-branch update in Algorithm 1 (`main.tex:685`),
  `X_{i+1} ← X_i \ {e ∈ X_i | e ≤ 2r}`, deletes `2 * r_max` whenever the tested median equals
  `2 * r_max` (disproved on `unitSquarePolygon` with `k = 3`, `2r = 1`).
* `algorithm1_binary_search`: repaired binary search on the sorted list of `C' = distSet P`
  using `Cslib.Query.lowerBoundQ` (`CslibFrontier.Algorithms.Lean.Query.BinarySearch`), returning
  the exact optimal radius `rMax P k` in at most
  `Nat.log 2 (distSet P).card + 1 ≤ 2 * Nat.log 2 n + 2` calls to a `Decision` oracle.

## Part B: Refutations of the Section 4 Decision Procedure & Paper's Claim 4.1 (`main.tex:638-705`)

* `sec4_preprocessing_l638_false`: the preprocessing candidate-vertex rule (`main.tex:638`) uses
  strict inequalities `|v_s u_{β+1}| > 2r` (or `|v_s u_{β-1}| > 2r`), yielding an empty candidate
  list for every vertex on a strictly convex equilateral triangle (`n = 3`, `k = 2 < 3`, `r = 1/2`,
  `2r = 1 ∈ C'`).
* `claim_4_1_paper_candidates_false`: refutation of Claim 4.1 (`main.tex:663-667`) under the
  paper's L638 candidate-vertex definition, paired with standing-hypothesis non-vacuity witness
  `claim_4_1_hypotheses_nonvacuous`.
* `sec4_line_unimodality_l645_false`: refutation of the L645 line-distance unimodality filtering
  claim (`main.tex:645`) on a strictly convex 4-gon where the unique minimizer of perpendicular
  distance to `ℓ_{p, up}` has Euclidean distance `> 2r` from `v_p` while another already-packed
  disk center has Euclidean distance `< 2r` from `v_p`.
* `lemma_4_2_charging_false`: refutation of the Lemma 4.2 proof part (ii) charging argument
  (`main.tex:705`), exhibiting a strictly convex 4-gon where a single radius-`r` disk intersects
  two distinct disks of an optimal packing.

## Part C: Repaired Abstract 2-Way Greedy Search (`main.tex:618`)

* `AbstractTwoWayReachable`: the repaired 2-way greedy search tree (`main.tex:618`) that scans the
  open clockwise/counter-clockwise arc for the first vertex at distance `≥ 2r` from all
  previously placed centers.
* `abstractTwoWayReachable_isDiskPacking`: soundness of the abstract 2-way greedy tree for all `k`.
* `claim_4_1_abstract_k_le_three`: unconditional completeness of the repaired abstract 2-way
  greedy tree for `k ≤ 3` (via the crossing-diagonal inequality `convex_quad_diag_ineq`).

Downstream results Lemma 4.2 (`main.tex:697`) and Theorem 4.3 (`main.tex:714`) depend strictly on
the refuted Section 4 decision procedure (and on general-`k` Claim 4.1, whose 1-sentence proof in
`main.tex:669` is invalid) and are therefore omitted as downstream of refuted claims.
-/

public section

namespace Papers.arxiv_2205_02021

open Cslib.Algorithms.Lean (lowerBound lowerBound_spec)
open Cslib.Query (ProbeQuery lowerBoundQ eval_lowerBoundQ countQueries_lowerBoundQ_le)

/-! ### Part A: Algorithm 1 Binary Search over `C'` (`main.tex:672-693`) -/

/-- The literal YES-branch candidate-set update of Algorithm 1 (`main.tex:685`):
`X_{i+1} ← X_i \ {e ∈ X_i | e ≤ 2r}`. -/
@[expose] noncomputable def algo1YesUpdateLiteral (X : Finset ℝ) (r : ℝ) : Finset ℝ :=
  X.filter fun e => ¬ (e ≤ 2 * r)

/-- **Counterexample to Algorithm 1 line 685 (`main.tex:685`)**:
on `unitSquarePolygon` (`n = 4`, `k = 3 < 4`), `2 * rMax = 1 ∈ distSet unitSquarePolygon` and
`Decision unitSquarePolygon 3 (1 / 2)` holds, yet the literal YES-branch update deletes
`2 * rMax = 1` from `distSet unitSquarePolygon`. -/
theorem algorithm1_l685_update_false :
    ∃ (P : Polygon Plane 4), IsStrictlyConvexCW P ∧
      2 * rMax P 3 ∈ distSet P ∧
      Decision P 3 (rMax P 3) ∧
      2 * rMax P 3 ∉ algo1YesUpdateLiteral (distSet P) (rMax P 3) := by
  refine ⟨unitSquarePolygon, unitSquarePolygon_isStrictlyConvexCW,
    observation_3_2_mem unitSquarePolygon (by decide) (by decide) (by decide),
    (decision_iff_le_rMax unitSquarePolygon (by decide) (by decide) _).mpr
      ⟨rMax_nonneg _ _, le_rfl⟩, ?_⟩
  simp [algo1YesUpdateLiteral]

/-- Oracle for `Cslib.Query.lowerBoundQ` querying `Decision P k (L[m]! / 2)` on the sorted list
`L` of distinct distances `C' = distSet P`. -/
@[expose] noncomputable def decisionProbeOracle {n : ℕ} (P : Polygon Plane n) (k : ℕ)
    (L : List ℝ) : {ι : Type} → ProbeQuery ι → ι
  | _, .probe m => by
    classical
    exact if h : m < L.length then decide (Decision P k (L[m] / 2)) else false

/-- **Repaired Algorithm 1 Binary Search over `C'`** (`main.tex:603, 633, 672-693`):
given a convex `n`-gon `P` (`3 ≤ n`) and `2 ≤ k ≤ n`, running `Cslib.Query.lowerBoundQ` on the
sorted list `L = (distSet P).sort (· ≤ ·)` against `decisionProbeOracle P k L`
1. makes at most `Nat.log 2 (distSet P).card + 1` calls to `Decision`, which is at most
   `2 * Nat.log 2 n + 2` (`O(log n)`), and
2. returns an index `idx` with `0 < idx ≤ L.length` such that `L[idx - 1] / 2 = rMax P k`. -/
theorem algorithm1_binary_search {n k : ℕ} (P : Polygon Plane n) (hn : 3 ≤ n)
    (hk : 2 ≤ k) (hkn : k ≤ n) :
    let L := (distSet P).sort (· ≤ ·)
    let prog := lowerBoundQ 0 L.length
    let idx := prog.eval (decisionProbeOracle P k L)
    prog.countQueries (decisionProbeOracle P k L) ≤ Nat.log 2 (distSet P).card + 1 ∧
    prog.countQueries (decisionProbeOracle P k L) ≤ 2 * Nat.log 2 n + 2 ∧
    ∃ hpos : 0 < idx, ∃ hle : idx ≤ L.length,
      L[idx - 1]'(by omega) / 2 = rMax P k := by
  classical
  set L := (distSet P).sort (· ≤ ·)
  set prog := lowerBoundQ 0 L.length
  have hlen : L.length = (distSet P).card := Finset.length_sort (· ≤ ·)
  -- 1. Query bounds from `Cslib.Query.countQueries_lowerBoundQ_le`.
  have hq1 : prog.countQueries (decisionProbeOracle P k L) ≤ Nat.log 2 (distSet P).card + 1 := by
    have h := countQueries_lowerBoundQ_le (decisionProbeOracle P k L) 0 L.length
    simpa [prog, hlen] using h
  have hq2 : prog.countQueries (decisionProbeOracle P k L) ≤ 2 * Nat.log 2 n + 2 := by
    have hcard : (distSet P).card ≤ n * n :=
      le_trans (observation_3_2_card_le P hn).2 (Nat.mul_le_mul_left n (Nat.sub_le n 2))
    have hlog_le : Nat.log 2 (distSet P).card ≤ Nat.log 2 (n * n) := Nat.log_mono_right hcard
    have hlog_sq : Nat.log 2 (n * n) ≤ 2 * Nat.log 2 n + 1 := by
      have hn_lt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
      have hsq_lt : n * n < 2 ^ (2 * Nat.log 2 n + 2) := by
        calc n * n < 2 ^ (Nat.log 2 n + 1) * 2 ^ (Nat.log 2 n + 1) :=
              Nat.mul_lt_mul'' hn_lt hn_lt
          _ = 2 ^ (2 * Nat.log 2 n + 2) := by rw [← pow_add]; congr 1; omega
      have hlt_log : Nat.log 2 (n * n) < 2 * Nat.log 2 n + 2 :=
        (Nat.log_lt_iff_lt_pow (by decide) (by nlinarith)).mpr hsq_lt
      omega
    omega
  -- 2. Antitonicity of the probe predicate on sorted `L`.
  have hsorted : L.Pairwise (· ≤ ·) := Finset.pairwise_sort (distSet P) (· ≤ ·)
  have hnonneg : ∀ (m : ℕ) (hm : m < L.length), 0 ≤ L[m] := by
    intro m hm
    have hmem : L[m] ∈ distSet P := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hm)
    obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hmem
    rw [← hp]
    exact dist_nonneg
  have hle_get : ∀ {i j : ℕ} (hi : i < L.length) (hj : j < L.length), i ≤ j → L[i] ≤ L[j] := by
    intro i j hi hj hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hsorted i j hi hj hlt
  set t : ℕ → Bool := fun m => decisionProbeOracle P k L (.probe m)
  have ht_eq : ∀ (m : ℕ) (hm : m < L.length),
      t m = true ↔ L[m] / 2 ≤ rMax P k := by
    intro m hm
    simp only [t, decisionProbeOracle, hm, ↓reduceDIte, decide_eq_true_eq,
      decision_iff_le_rMax P hk hkn]
    exact ⟨fun h => h.2, fun h => ⟨div_nonneg (hnonneg m hm) (by norm_num), h⟩⟩
  have hmono : ∀ m m', 0 ≤ m → m ≤ m' → m' < L.length → t m' = true → t m = true := by
    intro m m' _ hmm' hm' htm'
    have hm : m < L.length := lt_of_le_of_lt hmm' hm'
    rw [ht_eq m hm]
    rw [ht_eq m' hm'] at htm'
    have hle' := hle_get hm hm' hmm'
    linarith
  obtain ⟨_, hlb_le, hlb_true, hlb_false⟩ := lowerBound_spec t hmono
  simp only [Nat.max_eq_right (Nat.zero_le _)] at hlb_le
  have heval_eq : prog.eval (decisionProbeOracle P k L) = lowerBound t 0 L.length :=
    eval_lowerBoundQ (decisionProbeOracle P k L) 0 L.length
  -- `2 * rMax P k ∈ L`, so it appears at some index `j₀ < L.length`.
  have hmem_opt : 2 * rMax P k ∈ L :=
    (Finset.mem_sort (· ≤ ·)).mpr (observation_3_2_mem P hn hk hkn)
  obtain ⟨j0, hj0_lt, hj0_eq⟩ := List.getElem_of_mem hmem_opt
  have hj0_true : t j0 = true := by
    rw [ht_eq j0 hj0_lt, hj0_eq]; linarith
  have hj0_lt_lb : j0 < lowerBound t 0 L.length := by
    by_contra hge
    push Not at hge
    have hf := hlb_false j0 hge hj0_lt
    rw [hj0_true] at hf; cases hf
  have hpos : 0 < lowerBound t 0 L.length := lt_of_le_of_lt (Nat.zero_le j0) hj0_lt_lb
  have hlast_le : L[lowerBound t 0 L.length - 1]'(by omega) / 2 ≤ rMax P k := by
    rw [← ht_eq (lowerBound t 0 L.length - 1) (by omega)]
    exact hlb_true (lowerBound t 0 L.length - 1) (Nat.zero_le _) (by omega)
  have hlast_ge : rMax P k ≤ L[lowerBound t 0 L.length - 1]'(by omega) / 2 := by
    have hle' := hle_get hj0_lt (by omega : lowerBound t 0 L.length - 1 < L.length) (by omega)
    rw [hj0_eq] at hle'
    linarith
  refine ⟨hq1, hq2, ?_, ?_, ?_⟩
  · rw [heval_eq]; exact hpos
  · rw [heval_eq]; exact hlb_le
  · have hidx_eq : prog.eval (decisionProbeOracle P k L) - 1 = lowerBound t 0 L.length - 1 :=
      congrArg (· - 1) heval_eq
    have helem :
        L[prog.eval (decisionProbeOracle P k L) - 1]'(by omega) =
        L[lowerBound t 0 L.length - 1]'(by omega) := by
      congr 1
    rw [helem]
    linarith

/-! ### Part B: Refutations of the Section 4 Decision Subroutines & Paper's Claim 4.1 -/

/-- The paper's preprocessing candidate-vertex predicate (`main.tex:638`):
for vertex `v_s`, a vertex `u` is a candidate center vertex if `|v_s u| ≥ 2r` and its adjacent
polygon neighbors `(u - 1, u + 1)` strictly straddle `2r` (`< 2r` on one side and `> 2r` on the
other). -/
@[expose] def l638Candidate {n : ℕ} (P : Polygon Plane n) (r : ℝ) (s u : Fin n) : Prop :=
  if h : 0 < n then
    let uPrev : Fin n := ⟨(u.val + n - 1) % n, Nat.mod_lt _ h⟩
    let uNext : Fin n := ⟨(u.val + 1) % n, Nat.mod_lt _ h⟩
    2 * r ≤ dist (P s) (P u) ∧
    ((dist (P s) (P uPrev) < 2 * r ∧ 2 * r < dist (P s) (P uNext)) ∨
     (2 * r < dist (P s) (P uPrev) ∧ dist (P s) (P uNext) < 2 * r))
  else False

/-- Existence of a root-leaf packing path of length `k` whose every step after the root selects a
vertex from the paper's L638 candidate lists (`main.tex:638, 663-667`). -/
@[expose] def HasPaperCandidatePath {n : ℕ} (P : Polygon Plane n) (k : ℕ) (r : ℝ) : Prop :=
  ∃ seq : Fin k → Fin n,
    Function.Injective seq ∧
    IsDiskPacking P (Finset.univ.image seq) r ∧
    ∀ (j : Fin k), 0 < j.val →
      ∃ (prev : Fin k), prev.val < j.val ∧ l638Candidate P r (seq prev) (seq j)

/-- Strictly convex clockwise equilateral triangle of side length `1`:
`(0, 0), (1/2, √3 / 2), (1, 0)`. -/
@[expose] noncomputable def equilateralTriangle : Polygon Plane 3 :=
  ⟨![mkPt 0 0, mkPt (1 / 2) (Real.sqrt 3 / 2), mkPt 1 0]⟩

theorem equilateralTriangle_isStrictlyConvexCW : IsStrictlyConvexCW equilateralTriangle := by
  refine ⟨by decide, fun i j l hc => ?_⟩
  have hsqrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  fin_cases i <;> fin_cases j <;> fin_cases l
  all_goals
    rw [isCyclicOrder_iff_val] at hc
    dsimp only at hc
    first
    | (exfalso; omega)
    | (rw [cross2_coords]
       simp only [equilateralTriangle, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk,
         Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
         Matrix.tail_cons, mkPt_zero, mkPt_one, Fin.isValue]; linarith)

/-- Distance calculation on `equilateralTriangle` for all distinct vertex pairs. -/
theorem equilateralTriangle_dist_one {i j : Fin 3} (hne : i ≠ j) :
    dist (equilateralTriangle i) (equilateralTriangle j) = 1 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases i <;> fin_cases j
  all_goals
    first
    | (exfalso; exact hne rfl)
    | (rw [dist_eq_sqrt, ← Real.sqrt_one]
       congr 1
       simp only [equilateralTriangle, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk,
         Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
         Matrix.tail_cons, mkPt_zero, mkPt_one, Fin.isValue]
       nlinarith only [hsq])

/-- **Refutation of Section 4 Preprocessing (`main.tex:638`)**:
on the strictly convex equilateral triangle `equilateralTriangle` (`n = 3`), with `k = 2 < 3`,
`r = 1 / 2`, and `2 * r = 1 ∈ distSet equilateralTriangle`, `Decision` holds, yet the L638
candidate set is empty for every vertex `s : Fin 3`. -/
theorem sec4_preprocessing_l638_false :
    IsStrictlyConvexCW equilateralTriangle ∧
    2 * (1 / 2 : ℝ) ∈ distSet equilateralTriangle ∧
    Decision equilateralTriangle 2 (1 / 2) ∧
    ∀ s u : Fin 3, ¬ l638Candidate equilateralTriangle (1 / 2) s u := by
  refine ⟨equilateralTriangle_isStrictlyConvexCW, ?_, ?_, ?_⟩
  · have h1 := dist_mem_distSet equilateralTriangle (by decide) (i := 0) (j := 1) (by decide)
    rw [equilateralTriangle_dist_one (by decide)] at h1
    simpa using h1
  · refine ⟨{0, 1}, by decide, by norm_num, fun i hi j hj hne => ?_⟩
    rw [equilateralTriangle_dist_one hne]; norm_num
  · intro s u hc
    unfold l638Candidate at hc
    rw [dite_eq_left (by decide : 0 < 3)] at hc
    obtain ⟨_, hstraddle⟩ := hc
    have hle1 : ∀ x : Fin 3, dist (equilateralTriangle s) (equilateralTriangle x) ≤ 1 := by
      intro x
      by_cases h : s = x
      · subst h; rw [dist_self]; norm_num
      · rw [equilateralTriangle_dist_one h]
    rcases hstraddle with ⟨_, hgt⟩ | ⟨hgt, _⟩
    · linarith [hle1 ⟨(u.val + 1) % 3, Nat.mod_lt _ (by decide)⟩]
    · linarith [hle1 ⟨(u.val + 3 - 1) % 3, Nat.mod_lt _ (by decide)⟩]

/-- **Refutation of Claim 4.1 (`main.tex:663-667`) under the paper's candidate-vertex definition**:
Claim 4.1 asserts that whenever `Decision P k r` holds (with `2 ≤ k < n`, `0 < r`,
`2 * r ∈ distSet P`), there exists a root-leaf path in the 2-way search tree packing every next
disk at one of the paper's candidate vertices (`main.tex:638`). This is false on
`equilateralTriangle` (`n = 3`, `k = 2`, `r = 1 / 2`). -/
theorem claim_4_1_paper_candidates_false :
    ¬ (∀ (n k : ℕ) (P : Polygon Plane n) (r : ℝ),
        IsStrictlyConvexCW P → 2 ≤ k → k < n → 0 < r → 2 * r ∈ distSet P →
        Decision P k r → HasPaperCandidatePath P k r) := by
  intro hall
  obtain ⟨hconv, hmem, hdec, hnone⟩ := sec4_preprocessing_l638_false
  have hpath := hall 3 2 equilateralTriangle (1 / 2) hconv (by decide) (by decide)
    (by norm_num) hmem hdec
  obtain ⟨seq, _, _, hstep⟩ := hpath
  obtain ⟨prev, _, hcand⟩ := hstep ⟨1, by decide⟩ (by decide)
  exact hnone (seq prev) (seq ⟨1, by decide⟩) hcand

/-- Standing-hypothesis non-vacuity witness for `claim_4_1_paper_candidates_false`:
there exists a strictly convex clockwise 5-gon (`convexPentagon5`), `k = 3` (`2 ≤ 3 < 5`), and
`r = 1 > 0` with `2 * r ∈ distSet P` and `Decision P 3 1` (and even nonempty L638 candidates). -/
theorem claim_4_1_hypotheses_nonvacuous :
    ∃ (P : Polygon Plane 5) (r : ℝ),
      IsStrictlyConvexCW P ∧ 2 ≤ (3 : ℕ) ∧ (3 : ℕ) < 5 ∧ 0 < r ∧
      2 * r ∈ distSet P ∧ Decision P 3 r := by
  refine ⟨convexPentagon5, 1, convexPentagon5_isStrictlyConvexCW, by decide, by decide,
    by norm_num, ?_, convexPentagon5_decision_three_one⟩
  have hmem := dist_mem_distSet convexPentagon5 (by decide) (i := 0) (j := 1) (by decide)
  rw [convexPentagon5_dist_zero_one] at hmem
  simpa using hmem

/-- Squared perpendicular distance from point `q` to the line through distinct points `u, v`. -/
@[expose] noncomputable def distToLineSq (q u v : Plane) : ℝ :=
  cross2 u v q ^ 2 / dist u v ^ 2

/-- Strictly convex clockwise 4-gon `((9, 0), (19/2, 10), (10, 10), (10, 0))` refuting the L645
line-distance unimodality filtering claim. -/
@[expose] noncomputable def lineUnimodalityCounterexample : Polygon Plane 4 :=
  ⟨![mkPt 9 0, mkPt (19 / 2) 10, mkPt 10 10, mkPt 10 0]⟩

theorem lineUnimodalityCounterexample_isStrictlyConvexCW :
    IsStrictlyConvexCW lineUnimodalityCounterexample := by
  refine ⟨by decide, fun i j l hc => ?_⟩
  fin_cases i <;> fin_cases j <;> fin_cases l
  all_goals
    rw [isCyclicOrder_iff_val] at hc
    dsimp only at hc
    first
    | (exfalso; omega)
    | (rw [cross2_coords]
       simp only [lineUnimodalityCounterexample, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk,
         Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
         Matrix.tail_cons, mkPt_zero, mkPt_one, Fin.isValue]
       norm_num)

/-- **Refutation of Section 4 Line-Distance Filtering (`main.tex:645`)**:
it is false that for every strictly convex clockwise `n`-gon `P`, valid radius-`r` packing `S`,
and distinct vertices `u, v`, if the packed center `dMin ∈ S` minimizing perpendicular distance
to the line `uv` has Euclidean distance `≥ 2r` from `v`, then every `d ∈ S` has distance `≥ 2r`
from `v`. Disproved on `lineUnimodalityCounterexample` with `S = {0, 1}`, `r = 1`, `u = 2`,
`v = 3`, `dMin = 1`: `dMin = 1` minimizes `distToLineSq` and has `dist (P 3) (P 1) > 2`, yet
`dist (P 3) (P 0) = 1 < 2`. -/
theorem sec4_line_unimodality_l645_false :
    ¬ (∀ (n : ℕ) (P : Polygon Plane n) (r : ℝ) (S : Finset (Fin n)) (u v dMin : Fin n),
        IsStrictlyConvexCW P → IsDiskPacking P S r → u ≠ v → dMin ∈ S →
        (∀ d ∈ S, distToLineSq (P dMin) (P u) (P v) ≤ distToLineSq (P d) (P u) (P v)) →
        2 * r ≤ dist (P v) (P dMin) →
        ∀ d ∈ S, 2 * r ≤ dist (P v) (P d)) := by
  intro hall
  have hpack : IsDiskPacking lineUnimodalityCounterexample {0, 1} 1 := by
    refine ⟨by norm_num, fun i hi j hj hne => ?_⟩
    fin_cases i <;> fin_cases j
    all_goals
      first
      | (exfalso; simp_all; done)
      | (rw [dist_eq_sqrt, Real.le_sqrt (by norm_num) (by norm_num [lineUnimodalityCounterexample])]
         norm_num [lineUnimodalityCounterexample])
  have hline :
      distToLineSq (lineUnimodalityCounterexample 1) (lineUnimodalityCounterexample 2)
        (lineUnimodalityCounterexample 3) <
      distToLineSq (lineUnimodalityCounterexample 0) (lineUnimodalityCounterexample 2)
        (lineUnimodalityCounterexample 3) := by
    unfold distToLineSq
    rw [dist_sq_eq, cross2_coords, cross2_coords]
    norm_num [lineUnimodalityCounterexample]
  have hmin : ∀ d ∈ ({0, 1} : Finset (Fin 4)),
      distToLineSq (lineUnimodalityCounterexample 1) (lineUnimodalityCounterexample 2)
        (lineUnimodalityCounterexample 3) ≤
      distToLineSq (lineUnimodalityCounterexample d) (lineUnimodalityCounterexample 2)
        (lineUnimodalityCounterexample 3) := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact hline.le
    · exact le_rfl
  have hfar :
      2 * (1 : ℝ) ≤ dist (lineUnimodalityCounterexample 3) (lineUnimodalityCounterexample 1) := by
    rw [dist_eq_sqrt, Real.le_sqrt (by norm_num) (by norm_num [lineUnimodalityCounterexample])]
    norm_num [lineUnimodalityCounterexample]
  have hclose :
      dist (lineUnimodalityCounterexample 3) (lineUnimodalityCounterexample 0) < 2 * (1 : ℝ) := by
    rw [dist_eq_sqrt, Real.sqrt_lt' (by norm_num)]
    norm_num [lineUnimodalityCounterexample]
  have hcontra := hall 4 lineUnimodalityCounterexample 1 {0, 1} 2 3 1
    lineUnimodalityCounterexample_isStrictlyConvexCW hpack (by decide) (by decide) hmin hfar 0
    (by decide)
  linarith

/-- Strictly convex clockwise rotated square `((0, 0), (1, 1), (2, 0), (1, -1))` refuting the
Lemma 4.2 proof part (ii) charging argument (`main.tex:705`). -/
@[expose] def diamondSquare : Polygon Plane 4 :=
  ⟨![mkPt 0 0, mkPt 1 1, mkPt 2 0, mkPt 1 (-1)]⟩

theorem diamondSquare_isStrictlyConvexCW : IsStrictlyConvexCW diamondSquare := by
  refine ⟨by decide, fun i j l hc => ?_⟩
  fin_cases i <;> fin_cases j <;> fin_cases l
  all_goals
    rw [isCyclicOrder_iff_val] at hc
    dsimp only at hc
    first
    | (exfalso; omega)
    | (rw [cross2_coords]
       simp only [diamondSquare, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk,
         Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
         Matrix.tail_cons, mkPt_zero, mkPt_one, Fin.isValue]
       norm_num)

/-- **Refutation of Lemma 4.2 Proof Part (ii) Charging Argument (`main.tex:705`)**:
it is false that for every strictly convex clockwise polygon `P` and valid radius-`r` packing `S`
(`0 < r`), a radius-`r` disk centered at a vertex `v` can intersect at most one disk of `S`.
Disproved on `diamondSquare` with `S = {0, 2}`, `r = 1`, `v = 1`: `dist (P 1) (P 0) = √2 < 2`
and `dist (P 1) (P 2) = √2 < 2`. -/
theorem lemma_4_2_charging_false :
    ¬ (∀ (n : ℕ) (P : Polygon Plane n) (r : ℝ) (S : Finset (Fin n)) (v : Fin n),
        IsStrictlyConvexCW P → IsDiskPacking P S r → 0 < r →
        ∀ d₁ ∈ S, ∀ d₂ ∈ S,
          dist (P v) (P d₁) < 2 * r → dist (P v) (P d₂) < 2 * r → d₁ = d₂) := by
  intro hall
  have hpack : IsDiskPacking diamondSquare {0, 2} 1 := by
    refine ⟨by norm_num, fun i hi j hj hne => ?_⟩
    fin_cases i <;> fin_cases j
    all_goals
      first
      | (exfalso; simp_all; done)
      | (rw [dist_eq_sqrt, Real.le_sqrt (by norm_num) (by norm_num [diamondSquare])]
         norm_num [diamondSquare])
  have hd0 : dist (diamondSquare 1) (diamondSquare 0) < 2 * (1 : ℝ) := by
    rw [dist_eq_sqrt, Real.sqrt_lt' (by norm_num)]
    norm_num [diamondSquare]
  have hd2 : dist (diamondSquare 1) (diamondSquare 2) < 2 * (1 : ℝ) := by
    rw [dist_eq_sqrt, Real.sqrt_lt' (by norm_num)]
    norm_num [diamondSquare]
  have h02 : (0 : Fin 4) = 2 :=
    hall 4 diamondSquare 1 {0, 2} 1 diamondSquare_isStrictlyConvexCW hpack (by norm_num)
      0 (by decide) 2 (by decide) hd0 hd2
  exact absurd h02 (by decide)

/-! ### Part C: Repaired Abstract 2-Way Greedy Search (`main.tex:618`) & Completeness for `k ≤ 3` -/

/-- Clockwise cyclic distance from `a` to `b` in `Fin n`: `0` if `a = b`, otherwise in
`{1, ..., n - 1}`. -/
@[expose] def cwSteps {n : ℕ} (a b : Fin n) : ℕ :=
  (b.val + n - a.val) % n

/-- `u` is the first vertex strictly clockwise from `up` (strictly before `low` when `up ≠ low`)
at distance at least `2 * r` from every vertex in `placed`. -/
@[expose] def IsFirstValidCW {n : ℕ} (P : Polygon Plane n) (r : ℝ)
    (placed : Finset (Fin n)) (up low u : Fin n) : Prop :=
  0 < cwSteps up u ∧
  (up = low ∨ cwSteps up u < cwSteps up low) ∧
  (∀ p ∈ placed, 2 * r ≤ dist (P u) (P p)) ∧
  ∀ v : Fin n, 0 < cwSteps up v → cwSteps up v < cwSteps up u →
    ∃ p ∈ placed, dist (P v) (P p) < 2 * r

/-- `u'` is the first vertex strictly counter-clockwise from `low` (strictly before `up` when
`up ≠ low`) at distance at least `2 * r` from every vertex in `placed`. -/
@[expose] def IsFirstValidCCW {n : ℕ} (P : Polygon Plane n) (r : ℝ)
    (placed : Finset (Fin n)) (up low u' : Fin n) : Prop :=
  0 < cwSteps u' low ∧
  (up = low ∨ cwSteps u' low < cwSteps up low) ∧
  (∀ p ∈ placed, 2 * r ≤ dist (P u') (P p)) ∧
  ∀ v : Fin n, 0 < cwSteps v low → cwSteps v low < cwSteps u' low →
    ∃ p ∈ placed, dist (P v) (P p) < 2 * r

/-- States `(placed, up, low)` reachable in the repaired abstract 2-way greedy search tree
(`main.tex:618`), starting from any single root vertex `s : Fin n`. -/
inductive AbstractTwoWayReachable {n : ℕ} (P : Polygon Plane n) (r : ℝ) :
    Finset (Fin n) → Fin n → Fin n → Prop where
  | root (s : Fin n) (hr : 0 ≤ r) :
      AbstractTwoWayReachable P r {s} s s
  | stepCW {placed : Finset (Fin n)} {up low u : Fin n}
      (h : AbstractTwoWayReachable P r placed up low)
      (hstep : IsFirstValidCW P r placed up low u) (hu : u ∉ placed) :
      AbstractTwoWayReachable P r (insert u placed) u low
  | stepCCW {placed : Finset (Fin n)} {up low u' : Fin n}
      (h : AbstractTwoWayReachable P r placed up low)
      (hstep : IsFirstValidCCW P r placed up low u') (hu' : u' ∉ placed) :
      AbstractTwoWayReachable P r (insert u' placed) up u'

/-- **Soundness of the repaired abstract 2-way greedy search tree**:
every reachable state `placed` is a valid congruent disk packing of radius `r`. -/
theorem abstractTwoWayReachable_isDiskPacking {n : ℕ} {P : Polygon Plane n} {r : ℝ}
    {placed : Finset (Fin n)} {up low : Fin n}
    (h : AbstractTwoWayReachable P r placed up low) :
    IsDiskPacking P placed r := by
  induction h with
  | root s hr =>
    exact ⟨hr, fun i hi j hj hne => by
      simp only [Finset.mem_singleton] at hi hj; exact absurd (hi.trans hj.symm) hne⟩
  | stepCW _ hstep _ ih =>
    refine ⟨ih.1, fun i hi j hj hne => ?_⟩
    simp only [Finset.mem_insert] at hi hj
    rcases hi with rfl | hi <;> rcases hj with rfl | hj
    · exact absurd rfl hne
    · exact hstep.2.2.1 j hj
    · rw [dist_comm]; exact hstep.2.2.1 i hi
    · exact ih.2 i hi j hj hne
  | stepCCW _ hstep _ ih =>
    refine ⟨ih.1, fun i hi j hj hne => ?_⟩
    simp only [Finset.mem_insert] at hi hj
    rcases hi with rfl | hi <;> rcases hj with rfl | hj
    · exact absurd rfl hne
    · exact hstep.2.2.1 j hj
    · rw [dist_comm]; exact hstep.2.2.1 i hi
    · exact ih.2 i hi j hj hne

/-- **Crossing-diagonals inequality for strictly convex quadrilaterals**:
for any four cyclically ordered vertices `a, b, c, d` of a strictly convex CW polygon, the sum of
the two diagonals is at least the sum of either pair of opposite sides:
`dist (P a) (P b) + dist (P c) (P d) ≤ dist (P a) (P c) + dist (P b) (P d)`. -/
theorem convex_quad_diag_ineq {n : ℕ} {P : Polygon Plane n} (hP : IsStrictlyConvexCW P)
    {a b c d : Fin n} (h4 : IsCyclic4 a b c d) :
    dist (P a) (P b) + dist (P c) (P d) ≤ dist (P a) (P c) + dist (P b) (P d) := by
  set pa := P a; set pb := P b; set pc := P c; set pd := P d
  set s1 := -cross2 pb pc pd
  set s2 := -cross2 pd pa pb
  set t1 := -cross2 pa pb pc
  set t2 := -cross2 pc pd pa
  have hs1 : 0 < s1 := neg_pos.mpr (hP.2 b c d h4.2.1)
  have hs2 : 0 < s2 := neg_pos.mpr (hP.2 d a b h4.2.2.2)
  have ht1 : 0 < t1 := neg_pos.mpr (hP.2 a b c h4.1)
  have ht2 : 0 < t2 := neg_pos.mpr (hP.2 c d a h4.2.2.1)
  obtain ⟨hsum, hvec⟩ := convex_quad_barycentric_eq pa pb pc pd
  set S := s1 + s2
  have hSpos : 0 < S := add_pos hs1 hs2
  have hSt : t1 + t2 = S := by linarith
  set X : Plane := (s1 / S) • pa + (s2 / S) • pc
  have hX_bd : X = (t2 / S) • pb + (t1 / S) • pd := by
    have hmul : S • X = s1 • pa + s2 • pc := by
      simp only [X, smul_add, smul_smul, mul_div_cancel₀ _ hSpos.ne']
    have hmul2 : S • ((t2 / S) • pb + (t1 / S) • pd) = t2 • pb + t1 • pd := by
      simp only [smul_add, smul_smul, mul_div_cancel₀ _ hSpos.ne']
    have hEq : S • X = S • ((t2 / S) • pb + (t1 / S) • pd) := by rw [hmul, hmul2]; exact hvec
    exact smul_right_injective Plane hSpos.ne' hEq
  have hdist_ac : dist pa X + dist X pc = dist pa pc := by
    have h1 : pa - X = (s2 / S) • (pa - pc) := by
      have hpa : pa = (s1 / S + s2 / S) • pa := by
        rw [← add_div, div_self hSpos.ne', one_smul]
      conv_lhs => rw [hpa]
      simp only [X, add_smul, smul_sub]; abel
    have h2 : X - pc = (s1 / S) • (pa - pc) := by
      have hpc : pc = (s1 / S + s2 / S) • pc := by
        rw [← add_div, div_self hSpos.ne', one_smul]
      conv_lhs => rw [hpc]
      simp only [X, add_smul, smul_sub]; abel
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, h1, h2, norm_smul, norm_smul,
      Real.norm_of_nonneg (div_nonneg hs2.le hSpos.le),
      Real.norm_of_nonneg (div_nonneg hs1.le hSpos.le), ← add_mul, ← add_div,
      add_comm s2 s1, div_self hSpos.ne', one_mul]
  have hdist_bd : dist pb X + dist X pd = dist pb pd := by
    have h1 : pb - X = (t1 / S) • (pb - pd) := by
      have hpb : pb = (t2 / S + t1 / S) • pb := by
        rw [← add_div, add_comm t2 t1, hSt, div_self hSpos.ne', one_smul]
      conv_lhs => rw [hpb]
      rw [hX_bd]; simp only [add_smul, smul_sub]; abel
    have h2 : X - pd = (t2 / S) • (pb - pd) := by
      have hpd : pd = (t2 / S + t1 / S) • pd := by
        rw [← add_div, add_comm t2 t1, hSt, div_self hSpos.ne', one_smul]
      conv_lhs => rw [hpd]
      rw [hX_bd]; simp only [add_smul, smul_sub]; abel
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, h1, h2, norm_smul, norm_smul,
      Real.norm_of_nonneg (div_nonneg ht1.le hSpos.le),
      Real.norm_of_nonneg (div_nonneg ht2.le hSpos.le), ← add_mul, ← add_div,
      hSt, div_self hSpos.ne', one_mul]
  have htri1 : dist pa pb ≤ dist pa X + dist X pb := dist_triangle pa X pb
  have htri2 : dist pc pd ≤ dist pc X + dist X pd := dist_triangle pc X pd
  rw [dist_comm X pb] at htri1
  rw [dist_comm pc X] at htri2
  linarith

private theorem cwSteps_pos_of_ne {n : ℕ} {a b : Fin n} (hne : a ≠ b) : 0 < cwSteps a b := by
  have ha := a.isLt; have hb := b.isLt
  have hv : a.val ≠ b.val := fun h => hne (Fin.ext h)
  unfold cwSteps
  by_cases hlt : a.val < b.val
  · have h1 : b.val + n - a.val = (b.val - a.val) + n := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

private theorem cwSteps_lt_iff_cyclic {n : ℕ} {a b c : Fin n}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    cwSteps a b < cwSteps a c ↔ IsCyclicOrder a b c := by
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  have hv1 : a.val ≠ b.val := fun h => hab (Fin.ext h)
  have hv2 : b.val ≠ c.val := fun h => hbc (Fin.ext h)
  have hv3 : c.val ≠ a.val := fun h => hca (Fin.ext h)
  have hcw : ∀ x : Fin n,
      cwSteps a x = if a.val ≤ x.val then x.val - a.val else x.val + n - a.val := by
    intro x
    have hx := x.isLt
    unfold cwSteps
    split_ifs with hle
    · have h1 : x.val + n - a.val = (x.val - a.val) + n := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_of_lt (by omega)]
  rw [hcw b, hcw c, isCyclicOrder_iff_val]
  split_ifs <;> omega

private theorem exists_firstValidCW {n : ℕ} (P : Polygon Plane n) (r : ℝ)
    (placed : Finset (Fin n)) (up low w : Fin n)
    (hw_pos : 0 < cwSteps up w) (hw_arc : up = low ∨ cwSteps up w < cwSteps up low)
    (hw_ok : ∀ p ∈ placed, 2 * r ≤ dist (P w) (P p)) :
    ∃ u : Fin n, cwSteps up u ≤ cwSteps up w ∧ IsFirstValidCW P r placed up low u := by
  classical
  set cand := (Finset.univ : Finset (Fin n)).filter fun v =>
    0 < cwSteps up v ∧ cwSteps up v ≤ cwSteps up w ∧ ∀ p ∈ placed, 2 * r ≤ dist (P v) (P p)
  have hcand_ne : cand.Nonempty :=
    ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_pos, le_rfl, hw_ok⟩⟩
  obtain ⟨u, hu_mem, hu_min⟩ := Finset.exists_min_image cand (fun v => cwSteps up v) hcand_ne
  obtain ⟨_, hu_pos, hu_le, hu_ok⟩ := Finset.mem_filter.mp hu_mem
  refine ⟨u, hu_le, hu_pos, ?_, hu_ok, ?_⟩
  · rcases hw_arc with rfl | hlt
    · exact Or.inl rfl
    · exact Or.inr (lt_of_le_of_lt hu_le hlt)
  · intro v hv_pos hv_lt
    by_contra hall
    push Not at hall
    have hv_mem : v ∈ cand :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_pos, le_trans (le_of_lt hv_lt) hu_le, hall⟩
    have hle := hu_min v hv_mem
    omega

/-- **Completeness of the repaired abstract 2-way greedy tree for `k ≤ 3`** (`main.tex:618`):
for every strictly convex clockwise polygon `P`, `k ∈ {1, 2, 3}`, and `0 ≤ r`, `Decision P k r`
holds if and only if some starting vertex `s` reaches a packing of size `k` in the repaired
abstract 2-way greedy search tree. (For `k = 3`, starting at the clockwise-first endpoint of a
shortest side of an optimal triangle and expanding clockwise twice succeeds via
`convex_quad_diag_ineq`.) -/
theorem claim_4_1_abstract_k_le_three {n k : ℕ} {P : Polygon Plane n}
    (hP : IsStrictlyConvexCW P) (hk1 : 1 ≤ k) (hk3 : k ≤ 3) (r : ℝ) :
    Decision P k r ↔
      ∃ placed up low, placed.card = k ∧ AbstractTwoWayReachable P r placed up low := by
  constructor
  · rintro ⟨S, hScard, hpack⟩
    have hr0 : 0 ≤ r := hpack.1
    interval_cases k
    · -- `k = 1`
      obtain ⟨s, _⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      exact ⟨{s}, s, s, Finset.card_singleton s, AbstractTwoWayReachable.root s hr0⟩
    · -- `k = 2`
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
      have hroot := AbstractTwoWayReachable.root (P := P) a hr0
      obtain ⟨u, _, hstep⟩ := exists_firstValidCW P r {a} a a b (cwSteps_pos_of_ne hab)
        (Or.inl rfl) (fun p hp => by
          rw [Finset.mem_singleton.mp hp, dist_comm]; exact hpack.2 a ha b hb hab)
      have hua : u ∉ ({a} : Finset (Fin n)) := by
        simp only [Finset.mem_singleton]
        intro h; subst h; have := hstep.1; simp [cwSteps] at this
      exact ⟨insert u {a}, u, a, by rw [Finset.card_insert_of_notMem hua, Finset.card_singleton],
        AbstractTwoWayReachable.stepCW hroot hstep hua⟩
    · -- `k = 3`
      obtain ⟨a, b, c, hab, hbc, hca, hSeq⟩ :
          ∃ a b c : Fin n, a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ S = {a, b, c} := by
        rw [Finset.card_eq_three] at hScard
        obtain ⟨a, b, c, h1, h2, h3, hEq⟩ := hScard
        exact ⟨a, b, c, h1, h3, Ne.symm h2, hEq⟩
      -- Orient `{a, b, c}` in cyclic order `IsCyclicOrder x y z` with `dist (P x) (P y)` minimal!
      have hex_min : ∃ x y z : Fin n,
          IsCyclicOrder x y z ∧ x ∈ S ∧ y ∈ S ∧ z ∈ S ∧
          dist (P x) (P y) ≤ dist (P y) (P z) := by
        -- First orient `(a, b, c)` into cyclic order `(p, q, s)`.
        obtain ⟨p, q, s, hcyc, hp, hq, hs⟩ :
            ∃ p q s : Fin n, IsCyclicOrder p q s ∧ p ∈ S ∧ q ∈ S ∧ s ∈ S := by
          rcases isCyclicOrder_or_swap hab hbc hca with hc | hc
          · exact ⟨a, b, c, hc, by simp [hSeq], by simp [hSeq], by simp [hSeq]⟩
          · exact ⟨a, c, b, hc, by simp [hSeq], by simp [hSeq], by simp [hSeq]⟩
        -- Choose the cyclically rotated triple whose first edge `(x, y)` is shortest.
        by_cases h1 : dist (P p) (P q) ≤ dist (P q) (P s)
        · exact ⟨p, q, s, hcyc, hp, hq, hs, h1⟩
        · by_cases h2 : dist (P q) (P s) ≤ dist (P s) (P p)
          · exact ⟨q, s, p, hcyc.rotate, hq, hs, hp, h2⟩
          · exact ⟨s, p, q, hcyc.rotate.rotate, hs, hp, hq, by linarith⟩
      obtain ⟨x, y, z, hcyc, hxS, hyS, hzS, hmin_xy⟩ := hex_min
      have hxy : x ≠ y := hcyc.ne_left
      have hyz : y ≠ z := hcyc.ne_mid
      have hzx : z ≠ x := hcyc.ne_right
      have hroot := AbstractTwoWayReachable.root (P := P) x hr0
      -- Step 1: CW from `x` picks first valid `u` with `cwSteps x u ≤ cwSteps x y`.
      obtain ⟨u, hu_le, hstep1⟩ := exists_firstValidCW P r {x} x x y (cwSteps_pos_of_ne hxy)
        (Or.inl rfl) (fun p hp => by
          rw [Finset.mem_singleton.mp hp, dist_comm]; exact hpack.2 x hxS y hyS hxy)
      have hux : u ≠ x := by
        intro h; subst h; have := hstep1.1; simp [cwSteps] at this
      have hux_not : u ∉ ({x} : Finset (Fin n)) := by simp [hux]
      have hreach2 := AbstractTwoWayReachable.stepCW hroot hstep1 hux_not
      -- Prove `2 * r ≤ dist (P z) (P u)` and `0 < cwSteps u z < cwSteps u x`!
      have hxy_lt_xz : cwSteps x y < cwSteps x z := (cwSteps_lt_iff_cyclic hxy hyz hzx).mpr hcyc
      have hu_lt_xz : cwSteps x u < cwSteps x z := lt_of_le_of_lt hu_le hxy_lt_xz
      have huz : u ≠ z := by intro h; subst h; exact lt_irrefl _ hu_lt_xz
      have hdist_zu : 2 * r ≤ dist (P z) (P u) := by
        by_cases huy : u = y
        · rw [huy]; exact hpack.2 z hzS y hyS hyz.symm
        · -- `x, u, y, z` are in strict cyclic order `IsCyclic4 x u y z`!
          have hu_lt_xy : cwSteps x u < cwSteps x y := by
            refine lt_of_le_of_ne hu_le fun heq => huy ?_
            have ha := x.isLt; have hu' := u.isLt; have hy' := y.isLt
            unfold cwSteps at heq
            have h1 : ∀ v : Fin n, (v.val + n - x.val) % n =
                if x.val ≤ v.val then v.val - x.val else v.val + n - x.val := by
              intro v; have hv := v.isLt
              split_ifs with hle
              · have : v.val + n - x.val = (v.val - x.val) + n := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              · rw [Nat.mod_eq_of_lt (by omega)]
            rw [h1 u, h1 y] at heq
            apply Fin.ext
            split_ifs at heq <;> omega
          have hcyc_xuy : IsCyclicOrder x u y :=
            (cwSteps_lt_iff_cyclic hux.symm huy hxy.symm).mp hu_lt_xy
          have hcyc_xuz : IsCyclicOrder x u z :=
            (cwSteps_lt_iff_cyclic hux.symm huz hzx).mp hu_lt_xz
          have h4 : IsCyclic4 x u y z := by
            have h1 := isCyclicOrder_iff_val.mp hcyc
            have h2 := isCyclicOrder_iff_val.mp hcyc_xuy
            have h3 := isCyclicOrder_iff_val.mp hcyc_xuz
            refine isCyclic4_of_orders hcyc_xuy ?_ ?_ ?_ <;> (rw [isCyclicOrder_iff_val]; omega)
          have hdiag := convex_quad_diag_ineq hP h4
          have hxu : 2 * r ≤ dist (P x) (P u) := by
            rw [dist_comm]; exact hstep1.2.2.1 x (Finset.mem_singleton_self x)
          rw [dist_comm (P z) (P u)]
          linarith
      -- Step 2: CW from `u` (before `x`) reaches `z` (or an earlier valid vertex `v`)!
      have hcw_uz_lt_ux : cwSteps u z < cwSteps u x := by
        have hcyc_xuz : IsCyclicOrder x u z :=
          (cwSteps_lt_iff_cyclic hux.symm huz hzx).mp hu_lt_xz
        exact (cwSteps_lt_iff_cyclic huz hzx hux.symm).mpr hcyc_xuz.rotate
      obtain ⟨v, _, hstep2⟩ := exists_firstValidCW P r (insert u {x}) u x z
        (cwSteps_pos_of_ne huz) (Or.inr hcw_uz_lt_ux) (fun p hp => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with hp | hp
          · rw [hp]; exact hdist_zu
          · rw [hp]; exact hpack.2 z hzS x hxS hzx)
      have hv_not : v ∉ insert u ({x} : Finset (Fin n)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨?_, ?_⟩
        · intro h; subst h; have := hstep2.1; simp [cwSteps] at this
        · intro h; subst h
          rcases hstep2.2.1 with hux' | hlt
          · exact hux hux'
          · exact lt_irrefl _ hlt
      have hreach3 := AbstractTwoWayReachable.stepCW hreach2 hstep2 hv_not
      refine ⟨insert v (insert u {x}), v, x, ?_, hreach3⟩
      rw [Finset.card_insert_of_notMem hv_not, Finset.card_insert_of_notMem hux_not,
        Finset.card_singleton]
  · rintro ⟨placed, up, low, hcard, hreach⟩
    exact ⟨placed, hcard, abstractTwoWayReachable_isDiskPacking hreach⟩

end Papers.arxiv_2205_02021
