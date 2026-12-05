module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen Dai, Lek-Heng Lim, "Rank-constrained
   Hyperbolic Programming", arXiv:2207.11299, https://arxiv.org/abs/2207.11299. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Reduction.Turing
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import Papers.arxiv_2207_11299.RankSDP

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complexity of Rank-Constrained SDP (Section 2.1)

Formalizes Theorem 2.1 (`thm:00`) and Corollary 2.2 (`cor:sdp_feasible`) of Zhen Dai and
Lek-Heng Lim, *"Rank-Constrained Hyperbolic Programming"* (`arXiv:2207.11299`):

- **Theorem 2.1 (`thm:00`)**: for any polynomial-time computable rank bound $r : \mathbb{Z}^+ \to
  \mathbb{Z}^+$ satisfying $r(m) < 2^{1/2 - \varepsilon}\sqrt{m}$ for all $m \ge M$,
  rank-constrained SDP optimization (`ratRankSDPLanguage r`) is $\mathrm{NP}$-hard.
- **Corollary 2.2 (`cor:sdp_feasible`)**: pure equality-constrained rank-constrained SDP
  feasibility (`ratRankSDPFeasLanguage r`, Eq. `eq:sdp_feasibility`) is $\mathrm{NP}$-Turing-hard
  (via a polynomial-time disjunctive truth-table reduction from `SimpleMaxCut`) under the same
  condition on $r$.

## Main declarations

- `Papers.arxiv_2207_11299.RatRankSDPInstance`,
  `Papers.arxiv_2207_11299.encRatRankSDPInstance`,
  `Papers.arxiv_2207_11299.ratRankSDPLanguage`,
  `Papers.arxiv_2207_11299.rankSDP_npHard`.
- `Papers.arxiv_2207_11299.RatRankSDPFeasInstance`,
  `Papers.arxiv_2207_11299.encRatRankSDPFeasInstance`,
  `Papers.arxiv_2207_11299.ratRankSDPFeasLanguage`,
  `Papers.arxiv_2207_11299.rankSDPFeas_npTuringHard`.
- `Papers.arxiv_2207_11299.rankSDP_nondegenerate_witness`.

## Source correspondence

- `main.tex` (Section 2.1, lines 247–602).
-/

@[expose] public section

namespace Papers.arxiv_2207_11299

open Matrix Turing.MultiTapeTM
open scoped BigOperators

/-! ### Rational rank-constrained SDP instances and encodings -/

/-- A rational rank-constrained SDP optimization instance (decision form `tr(A X) ≤ threshold`):
`dim` is the matrix dimension `N`, `obj` is the `N × N` symmetric objective matrix `A`,
`constraints` lists `(A_i, b_i)` for `i = 1, ..., m`, and `threshold` is the target bound. -/
structure RatRankSDPInstance where
  /-- Matrix dimension `N` (encoded in unary). -/
  dim : ℕ
  /-- Objective matrix `A ∈ ℚ^{N × N}`. -/
  obj : List (List ℚ)
  /-- Equality constraints `(A_i, b_i)` (`m = constraints.length`). -/
  constraints : List (List (List ℚ) × ℚ)
  /-- Objective decision threshold `γ`. -/
  threshold : ℚ

/-- Canonical binary encoding of `RatRankSDPInstance`. -/
enc_structure encRatRankSDPInstance : RatRankSDPInstance where
  dim : encUnary,
  obj : (encList (encList encRat)),
  constraints : (encList (encPair (encList (encList encRat)) encRat)),
  threshold : encRat

attribute [local fun_prop] encRatRankSDPInstance_dim_polyTime encRatRankSDPInstance_obj_polyTime
  encRatRankSDPInstance_constraints_polyTime encRatRankSDPInstance_threshold_polyTime
  encRatRankSDPInstance_mk_polyTime

/-- Decode a `List (List ℚ)` into a `Matrix (Fin N) (Fin N) ℚ` (zero-padded). -/
def ratMatOfList (N : ℕ) (rows : List (List ℚ)) : Matrix (Fin N) (Fin N) ℚ :=
  Matrix.of fun i j ↦ (rows.getD i.1 []).getD j.1 0

/-- Real matrix obtained by casting `ratMatOfList N rows` entrywise to `ℝ`. -/
def realMatOfList (N : ℕ) (rows : List (List ℚ)) : Matrix (Fin N) (Fin N) ℝ :=
  (ratMatOfList N rows).map (Rat.cast : ℚ → ℝ)

/-- Decision language for rank-constrained SDP with rank bound `r(m)` (`m = constraints.length`):
symmetric `A, A_i` and existence of `X ≽ 0` with `rank(X) ≤ r(m)`, `tr(A_i X) = b_i`, and
`tr(A X) ≤ threshold`. -/
def ratRankSDPLanguage (r : ℕ → ℕ) : Set RatRankSDPInstance :=
  {I | (ratMatOfList I.dim I.obj).IsSymm ∧
       (∀ k : Fin I.constraints.length,
         (ratMatOfList I.dim (I.constraints[k.1]).1).IsSymm) ∧
       ∃ X : Matrix (Fin I.dim) (Fin I.dim) ℝ,
         IsRankSDPFeasible
           (fun k : Fin I.constraints.length ↦ realMatOfList I.dim (I.constraints[k.1]).1)
           (fun k : Fin I.constraints.length ↦ ((I.constraints[k.1]).2 : ℝ))
           (r I.constraints.length) X ∧
         (realMatOfList I.dim I.obj * X).trace ≤ (I.threshold : ℝ)}

/-- Construct a dense `N × N` rational matrix list from an entry function `f : ℕ → ℕ → ℚ`. -/
def mkRatMatList (N : ℕ) (f : ℕ → ℕ → ℚ) : List (List ℚ) :=
  (List.range N).map fun i ↦ (List.range N).map fun j ↦ f i j

theorem ratMatOfList_mkRatMatList (N : ℕ) (f : ℕ → ℕ → ℚ) (i j : Fin N) :
    ratMatOfList N (mkRatMatList N f) i j = f i.1 j.1 := by
  simp only [ratMatOfList, mkRatMatList, Matrix.of_apply]
  have hi : i.1 < ((List.range N).map fun a ↦ (List.range N).map fun b ↦ f a b).length := by
    simp [i.2]
  rw [List.getD_eq_getElem _ _ hi]
  simp only [List.getElem_map, List.getElem_range]
  have hj : j.1 < ((List.range N).map fun b ↦ f i.1 b).length := by simp [j.2]
  rw [List.getD_eq_getElem _ _ hj]
  simp only [List.getElem_map, List.getElem_range]

/-- Unweighted Max-Cut weight matrix `W'` padded with `r'` zero rows/columns, as a rational
`List (List ℚ)` of size `(r' + n) × (r' + n)`. -/
def maxCutPaddedObjList (G : Cslib.Complexity.Graph) (r' : ℕ) : List (List ℚ) :=
  let n := G.distinctVertices.length
  let N := r' + n
  mkRatMatList N fun p q ↦
    if decide (r' ≤ p) && decide (r' ≤ q) then
      let i := p - r'
      let j := q - r'
      if decide (i = j) then
        let deg : ℕ := (List.range n).countP fun k ↦
          !decide (k = i) && simpleMaxCutAdjBool G i k
        Neg.neg ((deg : ℚ) / 4)
      else if simpleMaxCutAdjBool G i j then (1 / 4 : ℚ) else 0
    else 0

theorem realMatOfList_maxCutPaddedObjList (G : Cslib.Complexity.Graph) (r' : ℕ) :
    realMatOfList (r' + G.distinctVertices.length) (maxCutPaddedObjList G r') =
      padBlockMatrix (r' := r')
        (maxCutSDPWeight (graphWeightMatrix (simpleGraphOfCslibGraph G))) := by
  set n := G.distinctVertices.length
  ext a b
  simp only [realMatOfList, Matrix.map_apply, maxCutPaddedObjList, ratMatOfList_mkRatMatList,
    padBlockMatrix_apply]
  by_cases ha : r' ≤ a.1 <;> by_cases hb : r' ≤ b.1
  · simp only [ha, hb, decide_true, Bool.true_and, ↓reduceDIte]
    set i : Fin n := ⟨a.1 - r', by omega⟩
    set j : Fin n := ⟨b.1 - r', by omega⟩
    simp only [maxCutSDPWeight_apply, graphWeightMatrix_apply]
    by_cases hij : i = j
    · have hval : a.1 - r' = b.1 - r' := congrArg Fin.val hij
      simp only [hij, hval, ↓reduceIte, decide_true]
      have hdeg :
          ((List.range n).countP (fun k ↦ !decide (k = j.1) && simpleMaxCutAdjBool G j.1 k) : ℝ) =
            ∑ k : Fin n,
              if k = j then 0 else if (simpleGraphOfCslibGraph G).Adj j k then 1 else 0 := by
        rw [List.countP_eq_length_filter]
        have hsum :
            (∑ k : Fin n, if k = j then (0 : ℝ) else
              if (simpleGraphOfCslibGraph G).Adj j k then 1 else 0) =
            ((Finset.univ.filter fun k : Fin n ↦
              k ≠ j ∧ (simpleGraphOfCslibGraph G).Adj j k).card : ℝ) := by
          rw [Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hkj : k = j <;> by_cases hadj : (simpleGraphOfCslibGraph G).Adj j k <;>
            simp [hkj, hadj]
        rw [hsum]
        norm_cast
        rw [← List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
        refine Finset.card_bij (fun k hk ↦ ⟨k, by
          rw [List.mem_toFinset, List.mem_filter, List.mem_range] at hk; exact hk.1⟩) ?_ ?_ ?_
        · intro k hk
          rw [List.mem_toFinset, List.mem_filter, List.mem_range] at hk
          rw [Finset.mem_filter]
          have hk' := Bool.and_eq_true_iff.mp hk.2
          refine ⟨Finset.mem_univ _, fun hkj ↦ by
            have hne : k ≠ j.1 := by simpa using hk'.1
            exact hne (congrArg Fin.val hkj), ?_⟩
          have hdec := simpleMaxCutAdjBool_eq_decide G j ⟨k, hk.1⟩
          exact of_decide_eq_true (hdec.symm.trans hk'.2)
        · intro k₁ _ k₂ _ h; exact congrArg Fin.val h
        · intro k hk
          rw [Finset.mem_filter] at hk
          refine ⟨k.1, ?_, rfl⟩
          rw [List.mem_toFinset, List.mem_filter, List.mem_range]
          have hne : k.1 ≠ j.1 := fun h ↦ hk.2.1 (Fin.ext h)
          have hdec := simpleMaxCutAdjBool_eq_decide G j k
          exact ⟨k.2, by simp [hne, hdec, hk.2.2]⟩
      push_cast
      rw [hdeg]
      ring
    · have hval : a.1 - r' ≠ b.1 - r' := fun h ↦ hij (Fin.ext h)
      simp only [hij, hval, ↓reduceIte, decide_false]
      rw [simpleMaxCutAdjBool_eq_decide G i j]
      by_cases hadj : (simpleGraphOfCslibGraph G).Adj i j <;> simp [hadj]
  · simp [ha, hb]
  · simp [ha, hb]
  · simp [ha, hb]

/-- The list of `m` symmetric equality constraints `(A_k, b_k)` for the rank-increment Max-Cut SDP
of dimension `N = r' + n`. -/
def maxCutRankSDPConstraints (N r' m : ℕ) : List (List (List ℚ) × ℚ) :=
  let diagCs : List (List (List ℚ) × ℚ) :=
    (List.range N).map fun p ↦
      (mkRatMatList N fun a b ↦ if decide (a = p) && decide (b = p) then 1 else 0, (1 : ℚ))
  let offCs : List (List (List ℚ) × ℚ) :=
    (List.range r').flatMap fun i ↦
      ((List.range N).filter fun j ↦ decide (i < j)).map fun j ↦
        (mkRatMatList N fun a b ↦
          if (decide (a = i) && decide (b = j)) || (decide (a = j) && decide (b = i))
          then 1 else 0, (0 : ℚ))
  let base := diagCs ++ offCs
  let padCount := m - base.length
  let zeroMat := mkRatMatList N fun _ _ ↦ (0 : ℚ)
  base ++ List.replicate padCount (zeroMat, (0 : ℚ))

theorem length_offDiag_constraints (N r' : ℕ) (h : r' ≤ N) :
    ((List.range r').flatMap fun i ↦
      ((List.range N).filter fun j ↦ decide (i < j)).map fun j ↦ (i, j)).length =
      r' * N - r' * (r' + 1) / 2 := by
  have h1 : ((List.range r').flatMap fun i ↦
      ((List.range N).filter fun j ↦ decide (i < j)).map fun j ↦ (i, j)).length =
      ((List.range r').map fun i ↦ N - 1 - i).sum := by
    rw [List.length_flatMap]; congr 1
    refine List.map_congr_left fun i hi ↦ ?_
    rw [List.mem_range] at hi; rw [List.length_map]
    have hcard : ((List.range N).filter fun j ↦ decide (i < j)).length =
        (Finset.Ico (i + 1) N).card := by
      rw [← List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
      congr 1; ext j
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Finset.mem_Ico,
        decide_eq_true_eq]; omega
    rw [hcard, Nat.card_Ico]; omega
  rw [h1]
  have hsum : ∀ k ≤ N, ((List.range k).map fun i ↦ N - 1 - i).sum = k * N - k * (k + 1) / 2 := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, ih (by omega)]
      have h2 : (k + 1) * (k + 2) / 2 = k * (k + 1) / 2 + (k + 1) := by
        rw [show (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) by ring,
          Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
      have hle1 : k * (k + 1) / 2 ≤ k * N := by
        have : k * (k + 1) ≤ 2 * (k * N) := by nlinarith
        omega
      have h3 : (k + 1) * N = k * N + N := by ring
      rw [h2]; omega
  exact hsum r' h

private lemma length_maxCut_offDiag (N r' : ℕ) (h : r' ≤ N) :
    ((List.range r').flatMap fun i ↦
      ((List.range N).filter fun j ↦ decide (i < j)).map fun j ↦
        (mkRatMatList N fun a b ↦
          if (decide (a = i) && decide (b = j)) || (decide (a = j) && decide (b = i))
          then (1 : ℚ) else 0, (0 : ℚ))).length =
    r' * N - r' * (r' + 1) / 2 := by
  have hlen_eq :
      ((List.range r').flatMap fun i ↦
        ((List.range N).filter fun j ↦ decide (i < j)).map fun j ↦
          (mkRatMatList N fun a b ↦
            if (decide (a = i) && decide (b = j)) || (decide (a = j) && decide (b = i))
            then (1 : ℚ) else 0, (0 : ℚ))).length =
      ((List.range r').flatMap fun i ↦
        ((List.range N).filter fun j ↦ decide (i < j)).map fun j ↦ (i, j)).length := by
    simp only [List.length_flatMap, List.length_map]
  rw [hlen_eq, length_offDiag_constraints N r' h]

private lemma maxCut_tri_arith {n r r' N : ℕ} (hr' : r' + 1 = r) (hN : N = r' + n) :
    (1 ≤ n → N + (r' * N - r' * (r' + 1) / 2) = (n - 1) * r + r * (r + 1) / 2) ∧
      N + (r' * N - r' * (r' + 1) / 2) + 1 ≤ n * r + r * (r + 1) / 2 := by
  have h2 : r' * (r' + 1) = 2 * (r' * (r' + 1) / 2) := by
    obtain ⟨k, hk⟩ := Nat.even_mul_succ_self r'; omega
  have hle : r' * (r' + 1) / 2 ≤ r' * N := by
    rcases (show r' + 1 ≤ 2 * N ∨ r' = 0 by omega) with h1 | rfl
    · have : r' * (r' + 1) ≤ 2 * (r' * N) :=
        (Nat.mul_le_mul_left r' h1).trans_eq (by ring)
      omega
    · simp
  have htri : r * (r + 1) / 2 = r' * (r' + 1) / 2 + r := by
    rw [show r * (r + 1) = r' * (r' + 1) + 2 * r by nlinarith,
      Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
  refine ⟨fun hn ↦ ?_, ?_⟩
  · have hn' : n - 1 + 1 = n := by omega
    have : N + r' * N = (n - 1) * r + r + r' * (r' + 1) / 2 + r' * (r' + 1) / 2 := by nlinarith
    omega
  · have : N + r' * N = n * r + r' * (r' + 1) / 2 + r' * (r' + 1) / 2 := by nlinarith
    omega

theorem length_maxCutRankSDPConstraints (n r m : ℕ) (hr : 1 ≤ r) (hn : 1 ≤ n)
    (hcount : (n - 1) * r + r * (r + 1) / 2 ≤ m) :
    (maxCutRankSDPConstraints (r - 1 + n) (r - 1) m).length = m := by
  set r' := r - 1
  set N := r' + n
  dsimp only [maxCutRankSDPConstraints]
  rw [List.length_append, List.length_replicate, List.length_append, List.length_map,
    List.length_range, length_maxCut_offDiag N r' (by omega)]
  have := (maxCut_tri_arith (n := n) (r := r) (r' := r') (N := N) (by omega) rfl).1 hn
  omega

theorem isSymm_maxCutRankSDPConstraints (N r' m : ℕ)
    (k : Fin (maxCutRankSDPConstraints N r' m).length) :
    (ratMatOfList N ((maxCutRankSDPConstraints N r' m)[k.1]).1).IsSymm := by
  have hmem : (maxCutRankSDPConstraints N r' m)[k.1] ∈ maxCutRankSDPConstraints N r' m :=
    List.getElem_mem k.2
  set pair := (maxCutRankSDPConstraints N r' m)[k.1]
  change (ratMatOfList N pair.1).IsSymm
  dsimp only [maxCutRankSDPConstraints] at hmem
  rcases List.mem_append.mp hmem with hbase | hpad
  · rcases List.mem_append.mp hbase with hdiag | hoff
    · rcases List.mem_map.mp hdiag with ⟨p, _, hp⟩
      rw [← hp]; dsimp only; ext a b; simp [ratMatOfList_mkRatMatList, and_comm]
    · rcases List.mem_flatMap.mp hoff with ⟨i, _, hi⟩
      rcases List.mem_map.mp hi with ⟨j, _, hj⟩
      rw [← hj]; dsimp only; ext a b; simp [ratMatOfList_mkRatMatList, and_comm, or_comm]
  · rw [List.mem_replicate] at hpad; rw [hpad.2]; ext a b; simp [ratMatOfList_mkRatMatList]

private theorem trace_diag_constraint {N : ℕ} (X' : Matrix (Fin N) (Fin N) ℝ) (p : Fin N) :
    (realMatOfList N (mkRatMatList N fun a b ↦
        if decide (a = p.1) && decide (b = p.1) then (1 : ℚ) else 0) * X').trace = X' p p := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, realMatOfList, Matrix.map_apply,
    ratMatOfList_mkRatMatList]
  rw [Finset.sum_eq_single p]
  · rw [Finset.sum_eq_single p]
    · simp
    · intro b _ hbp; have : b.1 ≠ p.1 := fun h ↦ hbp (Fin.ext h); simp [this]
    · intro h; exact absurd (Finset.mem_univ p) h
  · intro a _ hap
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    have : a.1 ≠ p.1 := fun h ↦ hap (Fin.ext h)
    simp [this]
  · intro h; exact absurd (Finset.mem_univ p) h

private theorem trace_off_constraint {N : ℕ} (X' : Matrix (Fin N) (Fin N) ℝ) (hX : X'.IsSymm)
    (i j : Fin N) (hij : i.1 ≠ j.1) :
    (realMatOfList N (mkRatMatList N fun a b ↦
        if (decide (a = i.1) && decide (b = j.1)) || (decide (a = j.1) && decide (b = i.1))
        then (1 : ℚ) else 0) * X').trace = 2 * X' i j := by
  have hij' : i ≠ j := fun h ↦ hij (congrArg Fin.val h)
  have hji : j.1 ≠ i.1 := Ne.symm hij
  have hsym_ij : X' j i = X' i j := congrFun (congrFun hX i) j
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, realMatOfList, Matrix.map_apply,
    ratMatOfList_mkRatMatList]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij'.symm, Finset.mem_univ j⟩)]
  have hrest : ∑ a ∈ (Finset.univ.erase i).erase j, ∑ b : Fin N,
      ((if (decide (a.1 = i.1) && decide (b.1 = j.1)) || (decide (a.1 = j.1) && decide (b.1 = i.1))
        then (1 : ℚ) else 0 : ℚ) : ℝ) * X' b a = 0 :=
    Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b _ ↦ by
      have ha1 : a.1 ≠ i.1 := fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1 (Fin.ext h)
      have ha2 : a.1 ≠ j.1 := fun h ↦ (Finset.mem_erase.mp ha).1 (Fin.ext h)
      simp [ha1, ha2]
  rw [hrest, add_zero, Finset.sum_eq_single j, Finset.sum_eq_single i]
  · simp [hij, hji, hsym_ij]; ring
  · intro b _ hbi; simp [hji, show b.1 ≠ i.1 from fun h ↦ hbi (Fin.ext h)]
  · intro h; exact absurd (Finset.mem_univ i) h
  · intro b _ hbj; simp [hij, show b.1 ≠ j.1 from fun h ↦ hbj (Fin.ext h)]
  · intro h; exact absurd (Finset.mem_univ j) h

private lemma isSymm_of_posSemidef {N : ℕ} {X : Matrix (Fin N) (Fin N) ℝ}
    (h : X.PosSemidef) : X.IsSymm := by
  simpa [Matrix.IsSymm, Matrix.IsHermitian] using h.isHermitian

theorem isRankSDPFeasible_maxCutRankSDPConstraints_iff {n r m : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n)
    (_hcount : (n - 1) * r + r * (r + 1) / 2 ≤ m)
    (X' : Matrix (Fin (r - 1 + n)) (Fin (r - 1 + n)) ℝ) :
    IsRankSDPFeasible
      (fun k : Fin (maxCutRankSDPConstraints (r - 1 + n) (r - 1) m).length ↦
        realMatOfList (r - 1 + n) ((maxCutRankSDPConstraints (r - 1 + n) (r - 1) m)[k.1]).1)
      (fun k : Fin (maxCutRankSDPConstraints (r - 1 + n) (r - 1) m).length ↦
        (((maxCutRankSDPConstraints (r - 1 + n) (r - 1) m)[k.1]).2 : ℝ))
      r X' ↔
    ∃ X : Matrix (Fin n) (Fin n) ℝ,
      X' = rankIncrementBlock (r' := r - 1) X ∧
      X.PosSemidef ∧ (∀ i : Fin n, X i i = 1) ∧ X.rank ≤ 1 := by
  let r' := r - 1
  let N := r' + n
  constructor
  · rintro ⟨⟨hpsd, hcon⟩, hrank⟩
    have hsym : X'.IsSymm := isSymm_of_posSemidef hpsd
    have hmem_con : ∀ pair ∈ maxCutRankSDPConstraints N r' m,
        (realMatOfList N pair.1 * X').trace = (pair.2 : ℝ) := by
      intro pair hpair
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hpair
      rw [← hget]; exact hcon ⟨k, hk⟩
    have hdiag : ∀ p : Fin N, X' p p = 1 := by
      intro p
      have hm_diag : (mkRatMatList N fun a b ↦
          if decide (a = p.1) && decide (b = p.1) then (1 : ℚ) else 0, (1 : ℚ)) ∈
          maxCutRankSDPConstraints N r' m := by
        dsimp only [maxCutRankSDPConstraints]
        refine List.mem_append_left _ (List.mem_append_left _ ?_)
        exact List.mem_map.mpr ⟨p.1, List.mem_range.mpr p.2, rfl⟩
      have h1 := hmem_con _ hm_diag
      rw [trace_diag_constraint X' p] at h1
      simpa using h1
    have hoff : ∀ (i j : Fin N), i.1 < r' → i.1 < j.1 → X' i j = 0 := by
      intro i j hi hij
      have hm_off : (mkRatMatList N fun a b ↦
          if (decide (a = i.1) && decide (b = j.1)) || (decide (a = j.1) && decide (b = i.1))
          then (1 : ℚ) else 0, (0 : ℚ)) ∈ maxCutRankSDPConstraints N r' m := by
        dsimp only [maxCutRankSDPConstraints]
        refine List.mem_append_left _ (List.mem_append_right _ ?_)
        refine List.mem_flatMap.mpr ⟨i.1, List.mem_range.mpr hi, ?_⟩
        refine List.mem_map.mpr ⟨j.1, ?_, rfl⟩
        rw [List.mem_filter, List.mem_range]
        exact ⟨j.2, decide_eq_true hij⟩
      have h2 := hmem_con _ hm_off
      rw [trace_off_constraint X' hsym i j (by omega)] at h2
      push_cast at h2; linarith
    let X : Matrix (Fin n) (Fin n) ℝ := X'.submatrix (Fin.natAdd r') (Fin.natAdd r')
    have hX' : X' = rankIncrementBlock (r' := r') X :=
      eq_rankIncrementBlock_of_constraints hsym hdiag hoff
    have hX_psd : X.PosSemidef :=
      (posSemidef_rankIncrementBlock_iff (r' := r') (X := X)).mp (hX' ▸ hpsd)
    refine ⟨X, hX', hX_psd, fun i ↦ ?_, ?_⟩
    · simpa [X, Matrix.submatrix_apply] using hdiag (Fin.natAdd r' i)
    · have hrr := rank_rankIncrementBlock (r' := r') X
      rw [← hX'] at hrr
      have : r' + 1 = r := by omega
      omega
  · rintro ⟨X, rfl, hpsd, hdiag, hrank⟩
    refine ⟨⟨posSemidef_rankIncrementBlock_iff.mpr hpsd, fun k ↦ ?_⟩, ?_⟩
    · have hmem : (maxCutRankSDPConstraints N r' m)[k.1] ∈ maxCutRankSDPConstraints N r' m :=
        List.getElem_mem k.2
      set pair := (maxCutRankSDPConstraints N r' m)[k.1]
      change (realMatOfList N pair.1 * rankIncrementBlock (r' := r') X).trace = (pair.2 : ℝ)
      dsimp only [maxCutRankSDPConstraints] at hmem
      rcases List.mem_append.mp hmem with hbase | hpad
      · rcases List.mem_append.mp hbase with hd | ho
        · rcases List.mem_map.mp hd with ⟨p, hp, hpeq⟩
          rw [List.mem_range] at hp; rw [← hpeq]; dsimp only
          rw [trace_diag_constraint _ ⟨p, hp⟩]
          simp only [rankIncrementBlock_apply, Rat.cast_one]
          by_cases hpr : r' ≤ p
          · simp only [hpr, ↓reduceDIte]; exact hdiag ⟨p - r', by omega⟩
          · simp [hpr]
        · rcases List.mem_flatMap.mp ho with ⟨i, hi, hio⟩
          rcases List.mem_map.mp hio with ⟨j, hj, hjeq⟩
          rw [List.mem_range] at hi; rw [List.mem_filter, List.mem_range] at hj
          have hij : i < j := of_decide_eq_true hj.2
          rw [← hjeq]; dsimp only
          rw [trace_off_constraint _ (isSymm_of_posSemidef
            (posSemidef_rankIncrementBlock_iff.mpr hpsd)) ⟨i, by omega⟩ ⟨j, hj.1⟩
            (by simp; omega)]
          rw [rankIncrementBlock_apply]; simp [show ¬ r' ≤ i by omega, show i ≠ j by omega]
      · rw [List.mem_replicate] at hpad; rw [hpad.2]; simp only [Rat.cast_zero]
        have hzero : realMatOfList N (mkRatMatList N fun _ _ ↦ (0 : ℚ)) = 0 := by
          ext a b; simp [realMatOfList, ratMatOfList_mkRatMatList]
        rw [hzero, Matrix.zero_mul, Matrix.trace_zero]
    · rw [rank_rankIncrementBlock]
      have : r' + 1 = r := by omega
      omega

/-- Exact brute-force cut value of a `Cslib.Complexity.Graph` for a bitmask `mask : ℕ` (used only
for bounded `n < C` in Theorem 2.1). -/
def bruteForceCutVal (G : Cslib.Complexity.Graph) (mask : ℕ) : ℕ :=
  let n := G.distinctVertices.length
  ((List.range n).flatMap fun i ↦
    (List.range n).map fun j ↦ (i, j)).countP fun p ↦
      simpleMaxCutAdjBool G p.1 p.2 && Nat.testBit mask p.1 && !Nat.testBit mask p.2

theorem bruteForceCutVal_eq_card_interedges (G : Cslib.Complexity.Graph) (mask : ℕ) :
    let n := G.distinctVertices.length
    let S : Finset (Fin n) := Finset.univ.filter fun i ↦ Nat.testBit mask i.1 = true
    bruteForceCutVal G mask = ((simpleGraphOfCslibGraph G).interedges S Sᶜ).card := by
  dsimp only [bruteForceCutVal]
  set n := G.distinctVertices.length
  set S : Finset (Fin n) := Finset.univ.filter fun i ↦ Nat.testBit mask i.1 = true
  rw [List.countP_eq_length_filter]
  have hnodup :
      (((List.range n).flatMap fun i ↦ (List.range n).map fun j ↦ (i, j)).filter fun p ↦
        simpleMaxCutAdjBool G p.1 p.2 && Nat.testBit mask p.1 && !Nat.testBit mask p.2).Nodup := by
    refine List.Nodup.filter _ ?_
    rw [List.nodup_flatMap]
    refine ⟨fun i _ ↦ (List.nodup_range).map fun a b h ↦ by simpa using h, ?_⟩
    rw [List.pairwise_iff_getElem]
    intro a b _ _ hab
    simp only [List.disjoint_iff_ne, List.mem_map, List.mem_range]
    rintro _ ⟨j₁, _, rfl⟩ _ ⟨j₂, _, rfl⟩ heq
    have : a = b := by simpa using congrArg Prod.fst heq
    omega
  rw [← List.toFinset_card_of_nodup hnodup]
  have hmem_bounds : ∀ p ∈ (((List.range n).flatMap fun i ↦
      (List.range n).map fun j ↦ (i, j)).filter fun p ↦
        simpleMaxCutAdjBool G p.1 p.2 && Nat.testBit mask p.1 &&
          !Nat.testBit mask p.2).toFinset, p.1 < n ∧ p.2 < n := by
    intro p hp
    rw [List.mem_toFinset, List.mem_filter, List.mem_flatMap] at hp
    rcases hp.1 with ⟨i, hi, hj_mem⟩
    rcases List.mem_map.mp hj_mem with ⟨j, hj_range, rfl⟩
    exact ⟨List.mem_range.mp hi, List.mem_range.mp hj_range⟩
  refine Finset.card_bij (fun p hp ↦ (⟨p.1, (hmem_bounds p hp).1⟩, ⟨p.2, (hmem_bounds p hp).2⟩))
    ?_ ?_ ?_
  · intro p hp
    have hb := hmem_bounds p hp
    rw [List.mem_toFinset, List.mem_filter] at hp
    rw [SimpleGraph.mem_interedges_iff]
    have hcond := hp.2
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
    have hdec := simpleMaxCutAdjBool_eq_decide G ⟨p.1, hb.1⟩ ⟨p.2, hb.2⟩
    rw [hcond.1.1] at hdec
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcond.1.2⟩,
      Finset.mem_compl.mpr ?_, of_decide_eq_true hdec.symm⟩
    simp [S, hcond.2]
  · intro p₁ _ p₂ _ heq
    exact Prod.ext (congrArg (fun x : Fin n × Fin n ↦ x.1.1) heq)
      (congrArg (fun x : Fin n × Fin n ↦ x.2.1) heq)
  · rintro ⟨i, j⟩ hij
    rw [SimpleGraph.mem_interedges_iff] at hij
    refine ⟨(i.1, j.1), ?_, rfl⟩
    rw [List.mem_toFinset, List.mem_filter, List.mem_flatMap]
    refine ⟨⟨i.1, List.mem_range.mpr i.2, List.mem_map.mpr ⟨j.1, List.mem_range.mpr j.2, rfl⟩⟩,
      ?_⟩
    have hbi : Nat.testBit mask i.1 = true := (Finset.mem_filter.mp hij.1).2
    have hbj : Nat.testBit mask j.1 = false := by
      have hnmem := Finset.mem_compl.mp hij.2.1
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true] at hnmem
      exact hnmem
    have hdec := simpleMaxCutAdjBool_eq_decide G i j
    simp [hdec, hij.2.2, hbi, hbj]

/-- Brute-force Max-Cut decision for graphs with `n < C` vertices. -/
def bruteForceMaxCut (C : ℕ) (I : SimpleMaxCutInstance) : Bool :=
  (List.range (2 ^ C)).any fun mask ↦ decide (I.bound ≤ bruteForceCutVal I.graph mask)

theorem bruteForceMaxCut_eq_true_iff (C : ℕ) (I : SimpleMaxCutInstance)
    (hn : I.graph.distinctVertices.length < C) :
    bruteForceMaxCut C I = true ↔ I ∈ SimpleMaxCut := by
  rw [mem_simpleMaxCut_iff_le_maxWeightedCut]
  dsimp only [bruteForceMaxCut]
  rw [List.any_eq_true]
  constructor
  · rintro ⟨mask, _, hle⟩
    have hle' := of_decide_eq_true hle
    rw [bruteForceCutVal_eq_card_interedges] at hle'
    have hcut : weightedCutVal (graphWeightMatrix (simpleGraphOfCslibGraph I.graph))
        (Finset.univ.filter fun i ↦ Nat.testBit mask i.1 = true) =
        (((simpleGraphOfCslibGraph I.graph).interedges _ _).card : ℝ) :=
      weightedCutVal_graphWeightMatrix _ _
    exact (Nat.cast_le.mpr hle').trans (hcut ▸ weightedCutVal_le_maxWeightedCut _ _)
  · intro hle
    obtain ⟨S, hS⟩ :=
      exists_weightedCutVal_eq_maxWeightedCut (graphWeightMatrix (simpleGraphOfCslibGraph I.graph))
    rw [← hS, weightedCutVal_graphWeightMatrix] at hle
    have hcard : I.bound ≤ ((simpleGraphOfCslibGraph I.graph).interedges S Sᶜ).card := by
      exact_mod_cast hle
    let mask : ℕ := ∑ i ∈ S, 2 ^ i.1
    have hmask_lt : mask < 2 ^ C := by
      have hsub : mask < 2 ^ I.graph.distinctVertices.length := by
        have hle_all : mask ≤ ∑ i : Fin I.graph.distinctVertices.length, 2 ^ i.1 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ ↦ by positivity
        have hgeom : ∑ i : Fin I.graph.distinctVertices.length, 2 ^ i.1 <
            2 ^ I.graph.distinctVertices.length := by
          rw [Fin.sum_univ_eq_sum_range (fun k ↦ 2 ^ k)]
          have hpos : 0 < 2 ^ I.graph.distinctVertices.length := by positivity
          have hg := Nat.geomSum_eq (show 2 ≤ 2 from le_rfl) I.graph.distinctVertices.length
          simp only [Nat.reduceSub, Nat.div_one] at hg
          omega
        omega
      exact hsub.trans_le (Nat.pow_le_pow_right (by norm_num) (le_of_lt hn))
    have htest : ∀ i : Fin I.graph.distinctVertices.length,
        Nat.testBit mask i.1 = decide (i ∈ S) := by
      intro i
      have hsum_eq : mask = ∑ j : Fin I.graph.distinctVertices.length,
          if j ∈ S then 2 ^ j.1 else 0 := by
        simp only [mask, Finset.sum_ite_mem, Finset.univ_inter]
      let fS : ℕ → Bool := fun k ↦
        if hk : k < I.graph.distinctVertices.length then decide ((⟨k, hk⟩ : Fin _) ∈ S) else false
      have hsum_range : mask = ∑ j ∈ Finset.range I.graph.distinctVertices.length,
          if fS j then 2 ^ j else 0 := by
        rw [hsum_eq]
        trans (∑ j : Fin I.graph.distinctVertices.length, if fS j.1 then 2 ^ j.1 else 0)
        · exact Finset.sum_congr rfl fun j _ ↦ by simp [fS, j.2]
        · exact Fin.sum_univ_eq_sum_range (fun k ↦ if fS k then 2 ^ k else 0) _
      rw [hsum_range]
      have hbit : ∀ (N : ℕ) (f : ℕ → Bool) (k : ℕ),
          Nat.testBit (∑ j ∈ Finset.range N, if f j then 2 ^ j else 0) k =
            (decide (k < N) && f k) := by
        intro N f
        induction N with
        | zero => intro k; simp
        | succ N ih =>
          intro k
          rw [Finset.sum_range_succ]
          by_cases hk : k = N
          · subst hk
            have hlt : ∑ j ∈ Finset.range k, (if f j then 2 ^ j else 0) < 2 ^ k := by
              have hle : ∑ j ∈ Finset.range k, (if f j then 2 ^ j else 0) ≤
                  ∑ j ∈ Finset.range k, 2 ^ j :=
                Finset.sum_le_sum fun j _ ↦ by split_ifs <;> simp
              have hg := Nat.geomSum_eq (show 2 ≤ 2 from le_rfl) k
              simp only [Nat.reduceSub, Nat.div_one] at hg
              have hpow : 0 < 2 ^ k := Nat.two_pow_pos k
              omega
            by_cases hfk : f k = true
            · simp only [hfk, ↓reduceIte, lt_add_iff_pos_right, zero_lt_one, decide_true,
                Bool.true_and]
              rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod,
                Nat.add_div_right _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hlt]
              decide
            · have hfk' : f k = false := Bool.eq_false_iff.mpr hfk
              simp only [hfk', Bool.false_eq_true, ↓reduceIte, add_zero, lt_add_iff_pos_right,
                zero_lt_one, decide_true, Bool.true_and]
              exact Nat.testBit_lt_two_pow hlt
          · by_cases hltN : k < N
            · have htb_lt : ∀ s : ℕ, (s + 2 ^ N).testBit k = s.testBit k := fun s ↦ by
                have hpow_eq : 2 ^ N = 2 ^ (N - k) * 2 ^ k := by
                  rw [← pow_add, Nat.sub_add_cancel (by omega)]
                obtain ⟨q, hq⟩ : 2 ∣ 2 ^ (N - k) := dvd_pow_self 2 (by omega)
                rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow,
                  Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_comm 1, Nat.and_one_is_mod,
                  Nat.and_one_is_mod, hpow_eq, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k), hq,
                  Nat.add_mul_mod_self_left]
              by_cases hfN : f N = true
              · simp only [hfN, ↓reduceIte, htb_lt, ih k, hltN, show k < N + 1 by omega,
                  decide_true, Bool.true_and]
              · have hfN' : f N = false := Bool.eq_false_iff.mpr hfN
                simp only [hfN', Bool.false_eq_true, ↓reduceIte, add_zero, ih k, hltN,
                  show k < N + 1 by omega, decide_true, Bool.true_and]
            · have hsum_lt : (∑ j ∈ Finset.range N, if f j then 2 ^ j else 0) +
                  (if f N then 2 ^ N else 0) < 2 ^ k := by
                have h1 : ∑ j ∈ Finset.range N, (if f j then 2 ^ j else 0) ≤
                    ∑ j ∈ Finset.range N, 2 ^ j :=
                  Finset.sum_le_sum fun j _ ↦ by split_ifs <;> simp
                have h2 : (if f N then 2 ^ N else 0) ≤ 2 ^ N := by split_ifs <;> simp
                have hg := Nat.geomSum_eq (show 2 ≤ 2 from le_rfl) N
                simp only [Nat.reduceSub, Nat.div_one] at hg
                have hpow : 2 ^ (N + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
                have hpow2 : 2 ^ (N + 1) = 2 ^ N + 2 ^ N := by rw [Nat.pow_succ]; omega
                have hpowN : 0 < 2 ^ N := Nat.two_pow_pos N
                omega
              have hlt1 : ¬ k < N + 1 := by omega
              simp [Nat.testBit_lt_two_pow hsum_lt, hlt1]
      rw [hbit I.graph.distinctVertices.length fS i.1]
      simp [fS, i.2]
    have hS_eq : (Finset.univ.filter fun i : Fin I.graph.distinctVertices.length ↦
        Nat.testBit mask i.1 = true) = S := by
      ext i
      simp [htest i]
    refine ⟨mask, List.mem_range.mpr hmask_lt, decide_eq_true ?_⟩
    rw [bruteForceCutVal_eq_card_interedges, hS_eq]
    exact hcard

/-- Fixed trivially feasible rank-constrained SDP instance (always in `ratRankSDPLanguage r`). -/
def trivialYesRankSDP : RatRankSDPInstance :=
  ⟨1, [[(0 : ℚ)]], [([[(0 : ℚ)]], (0 : ℚ))], (0 : ℚ)⟩

/-- Fixed trivially infeasible rank-constrained SDP instance (never in `ratRankSDPLanguage r`). -/
def trivialNoRankSDP : RatRankSDPInstance :=
  ⟨0, [], [([], (1 : ℚ))], (0 : ℚ)⟩

theorem trivialYesRankSDP_mem (r : ℕ → ℕ) : trivialYesRankSDP ∈ ratRankSDPLanguage r := by
  refine ⟨?_, ?_, 0, ⟨⟨Matrix.PosSemidef.zero, fun k ↦ ?_⟩, ?_⟩, ?_⟩
  · ext a b; fin_cases a; fin_cases b; rfl
  · intro k; fin_cases k; ext a b; fin_cases a; fin_cases b; rfl
  · fin_cases k; rw [Matrix.mul_zero, Matrix.trace_zero]; simp [trivialYesRankSDP]
  · simp [Matrix.rank_zero]
  · rw [Matrix.mul_zero, Matrix.trace_zero]; norm_num [trivialYesRankSDP]

theorem trivialNoRankSDP_not_mem (r : ℕ → ℕ) : trivialNoRankSDP ∉ ratRankSDPLanguage r := by
  rintro ⟨_, _, X, ⟨⟨_, hcon⟩, _⟩, _⟩
  have h0 := hcon ⟨0, by decide⟩
  have htr : (realMatOfList trivialNoRankSDP.dim (trivialNoRankSDP.constraints[0]).1 * X).trace =
      0 := by
    dsimp only [Matrix.trace, Matrix.diag, trivialNoRankSDP]; exact Finset.sum_empty
  rw [htr] at h0; change (0 : ℝ) = ((1 : ℚ) : ℝ) at h0; norm_num at h0

/-- The polynomial-time many-one reduction from `SimpleMaxCut` to `ratRankSDPLanguage r` for
Theorem 2.1 (`thm:00`). -/
def simpleMaxCutToRankSDP (M₁ K C : ℕ) (r : ℕ → ℕ) (I : SimpleMaxCutInstance) :
    RatRankSDPInstance :=
  let n := I.graph.distinctVertices.length
  if decide (n < C) then
    if bruteForceMaxCut C I then trivialYesRankSDP else trivialNoRankSDP
  else
    let m := ((List.range ((K * n) ^ 2 + 1)).filter fun m' ↦
      decide (n - 1 ≤ m') && decide (sdpPhi M₁ r m' = n)).headD 0
    let rm := r m
    let r' := rm - 1
    let N := r' + n
    ⟨N, maxCutPaddedObjList I.graph r', maxCutRankSDPConstraints N r' m, -(I.bound : ℚ)⟩

section PolyTime
open Turing.MultiTapeTM ComputableInPolyTime

attribute [local irreducible] encRatRankSDPInstance Cslib.Complexity.encSimpleMaxCut
  Cslib.Complexity.encGraph encRat encIntBin encNat encUnary encPair encList encBool encBits
  simpleMaxCutAdjBool

private theorem computableInPolyTime_sdpRTilde (M₁ : ℕ) {r : ℕ → ℕ}
    (hr : ComputableInPolyTime r encUnary encUnary) :
    ComputableInPolyTime (sdpRTilde M₁ r) encUnary encUnary := by
  rw [show sdpRTilde M₁ r = fun m ↦
      (let vals : List ℕ := 1 :: ((List.range (m + 1)).filter fun i ↦ decide (M₁ ≤ i)).map r
       (vals.filter fun x ↦ vals.all fun y ↦ decide (y ≤ x)).headD 1) from
      funext (sdpRTilde_apply M₁ r)]
  have h1 : ComputableInPolyTime (fun m : ℕ ↦ (List.range (m + 1)).filter fun i ↦ decide (M₁ ≤ i))
      encUnary (encList encUnary) := filterWithInput (by fun_prop) (by fun_prop)
  have hvals : ComputableInPolyTime
      (fun m : ℕ ↦ (1 : ℕ) :: ((List.range (m + 1)).filter fun i ↦ decide (M₁ ≤ i)).map r)
      encUnary (encList encUnary) :=
    (cons encUnary).comp ((const 1).prod (mapWith (hr.comp (snd encUnary encUnary)) id' h1))
  have hall : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ ↦ decide (q.2 ≤ q.1.2))
      (encPair (encPair encUnary encUnary) encUnary) encBool := by fun_prop
  have hfilt : ComputableInPolyTime
      (fun m : ℕ ↦
        let vals := (1 : ℕ) :: ((List.range (m + 1)).filter fun i ↦ decide (M₁ ≤ i)).map r
        vals.filter fun x ↦ vals.all fun y ↦ decide (y ≤ x))
      encUnary (encList encUnary) :=
    filterWithInput hvals (allWith hall id' (hvals.comp (fst encUnary encUnary)))
  exact listHeadDWithInput hfilt (const 1)

private theorem computableInPolyTime_sdpPhi (M₁ : ℕ) {r : ℕ → ℕ}
    (hr : ComputableInPolyTime r encUnary encUnary) :
    ComputableInPolyTime (sdpPhi M₁ r) encUnary encUnary := by
  have hrt := computableInPolyTime_sdpRTilde M₁ hr
  have hrt_bin := unary_to_binary.comp hrt
  have htri_bin := binary_div' (binary_mul' hrt_bin (binary_add' hrt_bin (const 1))) (const 2)
  have hquot_bin :=
    binary_add' (binary_div' (binary_sub' unary_to_binary htri_bin) hrt_bin) (const 1)
  exact (binary_min_unary' (by fun_prop) hquot_bin).of_enc_eq fun m ↦
    congrArg encUnary (Nat.min_eq_right (sdpPhi_le_succ M₁ r m)).symm

private theorem computableInPolyTime_mkRatMatList {α : Type} {encA : α ↪ List Bool}
    {N : α → ℕ} {f : α → ℕ → ℕ → ℚ}
    (hN : ComputableInPolyTime N encA encUnary)
    (hf : ComputableInPolyTime (fun p : (α × ℕ) × ℕ ↦ f p.1.1 p.1.2 p.2)
      (encPair (encPair encA encUnary) encUnary) encRat) :
    ComputableInPolyTime (fun a ↦ mkRatMatList (N a) (f a)) encA (encList (encList encRat)) := by
  unfold mkRatMatList
  refine mapWithInput (range.comp hN) ?_
  refine mapWithInput (range.comp (hN.comp (fst encA encUnary))) ?_
  exact hf

private theorem computableInPolyTime_maxCutPaddedObjList :
    ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ ↦ maxCutPaddedObjList p.1 p.2)
      (encPair Cslib.Complexity.encGraph encUnary) (encList (encList encRat)) := by
  unfold maxCutPaddedObjList
  have hN : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ ↦ p.2 + p.1.distinctVertices.length)
      (encPair Cslib.Complexity.encGraph encUnary) encUnary := by fun_prop
  refine computableInPolyTime_mkRatMatList hN ?_
  let encQ := encPair (encPair (encPair Cslib.Complexity.encGraph encUnary) encUnary) encUnary
  have hcond1 : ComputableInPolyTime
      (fun q : ((Cslib.Complexity.Graph × ℕ) × ℕ) × ℕ ↦
        decide (q.1.1.2 ≤ q.1.2) && decide (q.1.1.2 ≤ q.2)) encQ encBool := by fun_prop
  have hdeg : ComputableInPolyTime
      (fun q : ((Cslib.Complexity.Graph × ℕ) × ℕ) × ℕ ↦
        (List.range q.1.1.1.distinctVertices.length).countP fun k ↦
          !decide (k = q.1.2 - q.1.1.2) && simpleMaxCutAdjBool q.1.1.1 (q.1.2 - q.1.1.2) k)
      encQ encUnary := by
    refine countPWithInput (by fun_prop) ?_
    have h1 : ComputableInPolyTime
        (fun r : ((((Cslib.Complexity.Graph × ℕ) × ℕ) × ℕ) × ℕ) ↦
          !decide (r.2 = r.1.1.2 - r.1.1.1.2)) (encPair encQ encUnary) encBool := by fun_prop
    have h2 : ComputableInPolyTime
        (fun r : ((((Cslib.Complexity.Graph × ℕ) × ℕ) × ℕ) × ℕ) ↦
          simpleMaxCutAdjBool r.1.1.1.1 (r.1.1.2 - r.1.1.1.2) r.2)
        (encPair encQ encUnary) encBool := by
      have harg : ComputableInPolyTime
          (fun r : ((((Cslib.Complexity.Graph × ℕ) × ℕ) × ℕ) × ℕ) ↦
            (r.1.1.1.1, (r.1.1.2 - r.1.1.1.2, r.2)))
          (encPair encQ encUnary)
          (encPair Cslib.Complexity.encGraph (encPair encUnary encUnary)) := by fun_prop
      exact computableInPolyTime_simpleMaxCutAdjBool.comp harg
    exact bool_and' h1 h2
  have hdiag_val : ComputableInPolyTime
      (fun q : ((Cslib.Complexity.Graph × ℕ) × ℕ) × ℕ ↦
        -((((List.range q.1.1.1.distinctVertices.length).countP fun k ↦
          !decide (k = q.1.2 - q.1.1.2) && simpleMaxCutAdjBool q.1.1.1 (q.1.2 - q.1.1.2) k : ℕ) :
          ℚ) / 4)) encQ encRat :=
    rat_neg' (rat_div' (rat_natCast.comp (unary_to_binary.comp hdeg)) (const 4))
  have hadj : ComputableInPolyTime
      (fun q : ((Cslib.Complexity.Graph × ℕ) × ℕ) × ℕ ↦
        simpleMaxCutAdjBool q.1.1.1 (q.1.2 - q.1.1.2) (q.2 - q.1.1.2)) encQ encBool := by
    have harg : ComputableInPolyTime
        (fun q : ((Cslib.Complexity.Graph × ℕ) × ℕ) × ℕ ↦
          (q.1.1.1, (q.1.2 - q.1.1.2, q.2 - q.1.1.2)))
        encQ (encPair Cslib.Complexity.encGraph (encPair encUnary encUnary)) := by fun_prop
    exact computableInPolyTime_simpleMaxCutAdjBool.comp harg
  have hcond2 : ComputableInPolyTime
      (fun q : ((Cslib.Complexity.Graph × ℕ) × ℕ) × ℕ ↦
        decide (q.1.2 - q.1.1.2 = q.2 - q.1.1.2)) encQ encBool := by fun_prop
  have hinner := ite' hcond2 hdiag_val (ite' hadj (const (1 / 4 : ℚ)) (const 0))
  exact ite' hcond1 hinner (const 0)

private theorem computableInPolyTime_maxCutRankSDPConstraints :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ ↦ maxCutRankSDPConstraints p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary)
      (encList (encPair (encList (encList encRat)) encRat)) := by
  unfold maxCutRankSDPConstraints
  let encP := encPair (encPair encUnary encUnary) encUnary
  have hdiag : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ ↦
        (List.range p.1.1).map fun q ↦
          (mkRatMatList p.1.1 fun a b ↦ if decide (a = q) && decide (b = q) then (1 : ℚ) else 0,
            (1 : ℚ)))
      encP (encList (encPair (encList (encList encRat)) encRat)) := by
    refine mapWithInput (by fun_prop) ?_
    exact (computableInPolyTime_mkRatMatList (by fun_prop)
      (ite' (by fun_prop) (const 1) (const 0))).prod (const 1)
  have hoff : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ ↦
        (List.range p.1.2).flatMap fun i ↦
          ((List.range p.1.1).filter fun j ↦ decide (i < j)).map fun j ↦
            (mkRatMatList p.1.1 fun a b ↦
              if (decide (a = i) && decide (b = j)) || (decide (a = j) && decide (b = i))
              then (1 : ℚ) else 0, (0 : ℚ)))
      encP (encList (encPair (encList (encList encRat)) encRat)) := by
    refine flatMapWithInput (by fun_prop) ?_
    refine mapWithInput (filterWithInput (by fun_prop) (by fun_prop)) ?_
    exact (computableInPolyTime_mkRatMatList (by fun_prop)
      (ite' (by fun_prop) (const 1) (const 0))).prod (const 0)
  have hbase := (listAppend _).comp (hdiag.prod hoff)
  have hN_p : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ ↦ p.1.1) encP encUnary := by fun_prop
  have hzero : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ ↦ (mkRatMatList p.1.1 fun _ _ ↦ (0 : ℚ), (0 : ℚ)))
      encP (encPair (encList (encList encRat)) encRat) :=
    (computableInPolyTime_mkRatMatList (f := fun _ _ _ ↦ (0 : ℚ)) hN_p (const 0)).prod (const 0)
  have hm_p : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ ↦ p.2) encP encUnary := by fun_prop
  have hpad := replicate (unary_sub' hm_p ((length_list _).comp hbase)) hzero
  exact (listAppend _).comp (hbase.prod hpad)

private theorem computableInPolyTime_bruteForceMaxCut (C : ℕ) :
    ComputableInPolyTime (bruteForceMaxCut C) Cslib.Complexity.encSimpleMaxCut encBool := by
  unfold bruteForceMaxCut
  refine anyWithInput (encA := encUnary) (const (List.range (2 ^ C))) ?_
  have hcut : ComputableInPolyTime
      (fun p : SimpleMaxCutInstance × ℕ ↦ bruteForceCutVal p.1.graph p.2)
      (encPair Cslib.Complexity.encSimpleMaxCut encUnary) encUnary := by
    unfold bruteForceCutVal
    have hpairs : ComputableInPolyTime
        (fun p : SimpleMaxCutInstance × ℕ ↦
          (List.range p.1.graph.distinctVertices.length).flatMap fun i ↦
            (List.range p.1.graph.distinctVertices.length).map fun j ↦ (i, j))
        (encPair Cslib.Complexity.encSimpleMaxCut encUnary)
        (encList (encPair encUnary encUnary)) := by
      refine flatMapWithInput (by fun_prop) ?_
      refine mapWithInput (by fun_prop) ?_
      fun_prop
    refine countPWithInput hpairs ?_
    let encQ :=
      encPair (encPair Cslib.Complexity.encSimpleMaxCut encUnary) (encPair encUnary encUnary)
    have hadj : ComputableInPolyTime
        (fun q : (SimpleMaxCutInstance × ℕ) × (ℕ × ℕ) ↦
          simpleMaxCutAdjBool q.1.1.graph q.2.1 q.2.2) encQ encBool := by
      have harg : ComputableInPolyTime
          (fun q : (SimpleMaxCutInstance × ℕ) × (ℕ × ℕ) ↦ (q.1.1.graph, (q.2.1, q.2.2)))
          encQ (encPair Cslib.Complexity.encGraph (encPair encUnary encUnary)) := by fun_prop
      exact computableInPolyTime_simpleMaxCutAdjBool.comp harg
    have hbit1 : ComputableInPolyTime
        (fun q : (SimpleMaxCutInstance × ℕ) × (ℕ × ℕ) ↦ Nat.testBit q.1.2 q.2.1) encQ encBool :=
      unary_testBit' (by fun_prop) (by fun_prop)
    have hbit2 : ComputableInPolyTime
        (fun q : (SimpleMaxCutInstance × ℕ) × (ℕ × ℕ) ↦ !Nat.testBit q.1.2 q.2.2) encQ encBool :=
      bool_not.comp (unary_testBit' (by fun_prop) (by fun_prop))
    exact bool_and' (bool_and' hadj hbit1) hbit2
  exact binary_le' (by fun_prop) (unary_to_binary.comp hcut)

private theorem computableInPolyTime_simpleMaxCutToRankSDP (M₁ K C : ℕ) {r : ℕ → ℕ}
    (hr : ComputableInPolyTime r encUnary encUnary) :
    ComputableInPolyTime (simpleMaxCutToRankSDP M₁ K C r)
      Cslib.Complexity.encSimpleMaxCut encRatRankSDPInstance := by
  unfold simpleMaxCutToRankSDP
  have hcond : ComputableInPolyTime
      (fun I : SimpleMaxCutInstance ↦ decide (I.graph.distinctVertices.length < C))
      Cslib.Complexity.encSimpleMaxCut encBool := by fun_prop
  have hsmall : ComputableInPolyTime
      (fun I : SimpleMaxCutInstance ↦
        if bruteForceMaxCut C I then trivialYesRankSDP else trivialNoRankSDP)
      Cslib.Complexity.encSimpleMaxCut encRatRankSDPInstance :=
    ite' (computableInPolyTime_bruteForceMaxCut C) (const trivialYesRankSDP)
      (const trivialNoRankSDP)
  have hm : ComputableInPolyTime
      (fun I : SimpleMaxCutInstance ↦
        let n := I.graph.distinctVertices.length
        ((List.range ((K * n) ^ 2 + 1)).filter fun m' ↦
          decide (n - 1 ≤ m') && decide (sdpPhi M₁ r m' = n)).headD 0)
      Cslib.Complexity.encSimpleMaxCut encUnary := by
    have hfilt : ComputableInPolyTime
        (fun I : SimpleMaxCutInstance ↦
          let n := I.graph.distinctVertices.length
          (List.range ((K * n) ^ 2 + 1)).filter fun m' ↦
            decide (n - 1 ≤ m') && decide (sdpPhi M₁ r m' = n))
        Cslib.Complexity.encSimpleMaxCut (encList encUnary) := by
      refine filterWithInput (by fun_prop) ?_
      have hphi := (computableInPolyTime_sdpPhi M₁ hr).comp
        (snd Cslib.Complexity.encSimpleMaxCut encUnary)
      have hn_p : ComputableInPolyTime
          (fun p : SimpleMaxCutInstance × ℕ ↦ p.1.graph.distinctVertices.length)
          (encPair Cslib.Complexity.encSimpleMaxCut encUnary) encUnary := by fun_prop
      have h2 : ComputableInPolyTime
          (fun p : SimpleMaxCutInstance × ℕ ↦
            decide (sdpPhi M₁ r p.2 = p.1.graph.distinctVertices.length))
          (encPair Cslib.Complexity.encSimpleMaxCut encUnary) encBool :=
        (unary_beq hphi hn_p).of_enc_eq fun p ↦ congrArg encBool (Bool.eq_iff_iff.mpr (by simp))
      exact bool_and' (by fun_prop) h2
    exact listHeadDWithInput hfilt (const 0)
  have hn_I : ComputableInPolyTime (fun I : SimpleMaxCutInstance ↦ I.graph.distinctVertices.length)
      Cslib.Complexity.encSimpleMaxCut encUnary := by fun_prop
  have hbound : ComputableInPolyTime (fun I : SimpleMaxCutInstance ↦ I.bound)
      Cslib.Complexity.encSimpleMaxCut encNat := by fun_prop
  have hr' := unary_sub' (hr.comp hm) (const 1)
  have hN := unary_add' hr' hn_I
  have hobj := computableInPolyTime_maxCutPaddedObjList.comp
    ((by fun_prop : ComputableInPolyTime (fun I : SimpleMaxCutInstance ↦ I.graph) _ _).prod hr')
  have hcon := computableInPolyTime_maxCutRankSDPConstraints.comp ((hN.prod hr').prod hm)
  have hthr := rat_neg' (rat_natCast.comp hbound)
  exact ite' hcond hsmall (encRatRankSDPInstance_mk_polyTime hN hobj hcon hthr)

end PolyTime

/-- **Theorem 2.1 (`thm:00`)**: for any polynomial-time computable rank bound
`r : ℕ → ℕ` with `r(m) ≥ 1` (`m ≥ 1`) satisfying `r(m) < 2^{1/2 - ε} √m` for all `m ≥ M`,
rank-constrained SDP optimization (`ratRankSDPLanguage r`) is $\mathrm{NP}$-hard. -/
theorem rankSDP_npHard {r : ℕ → ℕ} (hr_pos : ∀ m, 1 ≤ m → 1 ≤ r m)
    (hr_bound : ∃ (M : ℕ) (ε : ℝ), 0 < ε ∧
      ∀ m ≥ M, (r m : ℝ) < (2 : ℝ) ^ ((1 / 2 : ℝ) - ε) * Real.sqrt (m : ℝ))
    (hr_poly : Turing.MultiTapeTM.ComputableInPolyTime r
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary) :
    Cslib.Complexity.NPHard encRatRankSDPInstance (ratRankSDPLanguage r) := by
  obtain ⟨M₁, K, C, hM₁, hK, hCM₁, htri_all, hfound⟩ := exists_sdpPhi_constants hr_bound
  refine simpleMaxCut_npComplete.2.trans ⟨simpleMaxCutToRankSDP M₁ K C r,
    computableInPolyTime_simpleMaxCutToRankSDP M₁ K C hr_poly, fun I ↦ ?_⟩
  dsimp only [simpleMaxCutToRankSDP]
  set n := I.graph.distinctVertices.length
  by_cases hlt : n < C
  · simp only [hlt, decide_true, ↓reduceIte]
    cases hbf : bruteForceMaxCut C I
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨fun h ↦ absurd ((bruteForceMaxCut_eq_true_iff C I hlt).mpr h) (by simp [hbf]),
        fun h ↦ absurd h (trivialNoRankSDP_not_mem r)⟩
    · simp only [↓reduceIte]
      exact ⟨fun _ ↦ trivialYesRankSDP_mem r,
        fun _ ↦ (bruteForceMaxCut_eq_true_iff C I hlt).mp hbf⟩
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hnC : C ≤ n := Nat.le_of_not_lt hlt
    have hn1 : 1 ≤ n := by omega
    obtain ⟨m₀, hm₀_lo, hm₀_hi, hphi₀, _, _⟩ := hfound n hnC
    let flist := (List.range ((K * n) ^ 2 + 1)).filter fun m' ↦
      decide (n - 1 ≤ m') && decide (sdpPhi M₁ r m' = n)
    have hm₀_mem : m₀ ∈ flist := by
      rw [List.mem_filter, List.mem_range]; exact ⟨by omega, by simp [hm₀_lo, hphi₀]⟩
    have hm_spec : flist.headD 0 ∈ flist := by
      cases hf : flist with
      | nil => rw [hf] at hm₀_mem; cases hm₀_mem
      | cons hd tl => simp
    set m := flist.headD 0
    rw [List.mem_filter, List.mem_range] at hm_spec
    have hm_lo : n - 1 ≤ m := of_decide_eq_true (Bool.and_eq_true_iff.mp hm_spec.2).1
    have hphi_m : sdpPhi M₁ r m = n := of_decide_eq_true (Bool.and_eq_true_iff.mp hm_spec.2).2
    have hm_M₁ : M₁ ≤ m := by omega
    have hrm_pos : 1 ≤ r m := hr_pos m (by omega)
    have hcount_m : (n - 1) * r m + r m * (r m + 1) / 2 ≤ m := by
      set rt := sdpRTilde M₁ r m
      have hrm_le : r m ≤ rt := le_sdpRTilde M₁ r hm_M₁ le_rfl
      have htri_m : rt * (rt + 1) / 2 ≤ m := htri_all m hm_M₁
      have hdiv_eq : (m - rt * (rt + 1) / 2) / rt = n - 1 := by
        rw [sdpPhi_apply] at hphi_m; dsimp only [rt] at *; omega
      have hmul_le : (n - 1) * rt ≤ m - rt * (rt + 1) / 2 := by
        rw [← hdiv_eq]; exact Nat.div_mul_le_self _ _
      have h1 : (n - 1) * r m ≤ (n - 1) * rt := Nat.mul_le_mul_left _ hrm_le
      have h2 : r m * (r m + 1) / 2 ≤ rt * (rt + 1) / 2 :=
        Nat.div_le_div_right (Nat.mul_le_mul hrm_le (Nat.add_le_add_right hrm_le 1))
      omega
    have hlen_m : (maxCutRankSDPConstraints (r m - 1 + n) (r m - 1) m).length = m :=
      length_maxCutRankSDPConstraints n (r m) m hrm_pos hn1 hcount_m
    have hrm_eq : r (maxCutRankSDPConstraints (r m - 1 + n) (r m - 1) m).length = r m :=
      congrArg r hlen_m
    rw [mem_simpleMaxCut_iff_le_maxWeightedCut]
    set G := simpleGraphOfCslibGraph I.graph
    set w := graphWeightMatrix G
    have hw : w.IsSymm := isSymm_graphWeightMatrix G
    dsimp only [ratRankSDPLanguage, Set.mem_ofPred_eq]
    rw [hrm_eq]
    constructor
    · intro hle
      obtain ⟨S, hS⟩ := exists_weightedCutVal_eq_maxWeightedCut w
      let x := signVecOfFinset S
      let X := Matrix.vecMulVec x x
      refine ⟨?_, ?_, rankIncrementBlock (r' := r m - 1) X, ?_, ?_⟩
      · have hsym_real :
            (realMatOfList (r m - 1 + n) (maxCutPaddedObjList I.graph (r m - 1))).IsSymm := by
          rw [realMatOfList_maxCutPaddedObjList]
          exact isSymm_padBlockMatrix (isSymm_maxCutSDPWeight hw)
        ext a b
        have := congrFun (congrFun hsym_real a) b
        simp only [realMatOfList, Matrix.transpose_apply, Matrix.map_apply] at this
        exact Rat.cast_injective this
      · intro k; exact isSymm_maxCutRankSDPConstraints _ _ _ k
      · rw [isRankSDPFeasible_maxCutRankSDPConstraints_iff hrm_pos hn1 hcount_m]
        refine ⟨X, rfl, posSemidef_vecMulVec_self x, fun i ↦ ?_, rank_vecMulVec_self_le_one x⟩
        have hsq := (isSignVec_iff_sq_eq_one (x := x)).mp (isSignVec_signVecOfFinset S) i
        simpa only [X, Matrix.vecMulVec_apply, ← sq] using hsq
      · rw [realMatOfList_maxCutPaddedObjList, trace_padBlockMatrix_rankIncrementBlock,
          trace_maxCutSDPWeight_vecMulVec_self hw (isSignVec_signVecOfFinset S),
          finsetOfSignVec_signVecOfFinset, hS]
        push_cast; linarith
    · rintro ⟨_, _, X', hfeas, htr⟩
      rw [isRankSDPFeasible_maxCutRankSDPConstraints_iff hrm_pos hn1 hcount_m] at hfeas
      obtain ⟨X, rfl, hpsd, hdiag, hrank⟩ := hfeas
      obtain ⟨x, hx, rfl⟩ := exists_signVec_of_posSemidef_diag_one_rank_le_one hpsd hdiag hrank
      rw [realMatOfList_maxCutPaddedObjList, trace_padBlockMatrix_rankIncrementBlock,
        trace_maxCutSDPWeight_vecMulVec_self hw hx] at htr
      have hcut := weightedCutVal_le_maxWeightedCut w (finsetOfSignVec x)
      push_cast at htr; linarith

/-! ### Corollary 2.2 (`cor:sdp_feasible`): Feasibility of rank-constrained SDP -/

/-- A rational equality-only rank-constrained SDP feasibility instance
(Eq. `eq:sdp_feasibility`). -/
structure RatRankSDPFeasInstance where
  /-- Matrix dimension `N` (encoded in unary). -/
  dim : ℕ
  /-- Equality constraints `(A_i, b_i)` (`m = constraints.length`). -/
  constraints : List (List (List ℚ) × ℚ)

/-- Canonical binary encoding of `RatRankSDPFeasInstance`. -/
enc_structure encRatRankSDPFeasInstance : RatRankSDPFeasInstance where
  dim : encUnary,
  constraints : (encList (encPair (encList (encList encRat)) encRat))

attribute [local fun_prop] encRatRankSDPFeasInstance_dim_polyTime
  encRatRankSDPFeasInstance_constraints_polyTime encRatRankSDPFeasInstance_mk_polyTime

/-- Decision language for pure equality-constrained rank-constrained SDP feasibility
(Eq. `eq:sdp_feasibility`). -/
def ratRankSDPFeasLanguage (r : ℕ → ℕ) : Set RatRankSDPFeasInstance :=
  {I | (∀ k : Fin I.constraints.length,
         (ratMatOfList I.dim (I.constraints[k.1]).1).IsSymm) ∧
       ∃ X : Matrix (Fin I.dim) (Fin I.dim) ℝ,
         IsRankSDPFeasible
           (fun k : Fin I.constraints.length ↦ realMatOfList I.dim (I.constraints[k.1]).1)
           (fun k : Fin I.constraints.length ↦ ((I.constraints[k.1]).2 : ℝ))
           (r I.constraints.length) X}

/-- Fixed trivially feasible equality-only SDP instance. -/
def trivialYesRankSDPFeas : RatRankSDPFeasInstance :=
  ⟨1, [([[(0 : ℚ)]], (0 : ℚ))]⟩

/-- Fixed trivially infeasible equality-only SDP instance. -/
def trivialNoRankSDPFeas : RatRankSDPFeasInstance :=
  ⟨0, [([], (1 : ℚ))]⟩

theorem trivialYesRankSDPFeas_mem (r : ℕ → ℕ) :
    trivialYesRankSDPFeas ∈ ratRankSDPFeasLanguage r := by
  refine ⟨fun k ↦ ?_, 0, ⟨Matrix.PosSemidef.zero, fun k ↦ ?_⟩, ?_⟩
  · fin_cases k; ext a b; fin_cases a; fin_cases b; rfl
  · fin_cases k; rw [Matrix.mul_zero, Matrix.trace_zero]; simp [trivialYesRankSDPFeas]
  · simp [Matrix.rank_zero]

theorem trivialNoRankSDPFeas_not_mem (r : ℕ → ℕ) :
    trivialNoRankSDPFeas ∉ ratRankSDPFeasLanguage r := by
  rintro ⟨_, X, ⟨_, hcon⟩, _⟩
  have h0 := hcon ⟨0, by decide⟩
  have htr : (realMatOfList trivialNoRankSDPFeas.dim
      (trivialNoRankSDPFeas.constraints[0]).1 * X).trace = 0 := by
    dsimp only [Matrix.trace, Matrix.diag, trivialNoRankSDPFeas]; exact Finset.sum_empty
  rw [htr] at h0; change (0 : ℝ) = ((1 : ℚ) : ℝ) at h0; norm_num at h0

/-- Variant of `maxCutRankSDPConstraints` appending the exact objective equality `tr(W' X') = -t`,
keeping total length `m` (budgeted via `sdpPhi M₁ r m = n + 1`). -/
def maxCutRankSDPFeasConstraints (G : Cslib.Complexity.Graph) (N r' m t : ℕ) :
    List (List (List ℚ) × ℚ) :=
  let diagCs : List (List (List ℚ) × ℚ) :=
    (List.range N).map fun p ↦
      (mkRatMatList N fun a b ↦ if decide (a = p) && decide (b = p) then 1 else 0, (1 : ℚ))
  let offCs : List (List (List ℚ) × ℚ) :=
    (List.range r').flatMap fun i ↦
      ((List.range N).filter fun j ↦ decide (i < j)).map fun j ↦
        (mkRatMatList N fun a b ↦
          if (decide (a = i) && decide (b = j)) || (decide (a = j) && decide (b = i))
          then 1 else 0, (0 : ℚ))
  let base := diagCs ++ offCs ++ [(maxCutPaddedObjList G r', -(t : ℚ))]
  let padCount := m - base.length
  let zeroMat := mkRatMatList N fun _ _ ↦ (0 : ℚ)
  base ++ List.replicate padCount (zeroMat, (0 : ℚ))

/-- Query generator for Corollary 2.2: tests whether unweighted Max-Cut attains exact integer
cut value `I.bound + q`. -/
def simpleMaxCutFeasQuery (M₁ K C : ℕ) (r : ℕ → ℕ) (p : SimpleMaxCutInstance × ℕ) :
    RatRankSDPFeasInstance :=
  let I := p.1
  let q := p.2
  let n := I.graph.distinctVertices.length
  if decide (n + 1 < C) then
    if bruteForceMaxCut C I then trivialYesRankSDPFeas else trivialNoRankSDPFeas
  else
    let m := ((List.range ((K * (n + 1)) ^ 2 + 1)).filter fun m' ↦
      decide (n ≤ m') && decide (sdpPhi M₁ r m' = n + 1)).headD 0
    let rm := r m
    let r' := rm - 1
    let N := r' + n
    ⟨N, maxCutRankSDPFeasConstraints I.graph N r' m (I.bound + q)⟩

/-- Query count for Corollary 2.2 (`1` for `n + 1 < C`, else `n^2 + 1 - I.bound`). -/
def simpleMaxCutFeasCount (C : ℕ) (I : SimpleMaxCutInstance) : ℕ :=
  let n := I.graph.distinctVertices.length
  if decide (n + 1 < C) then 1
  else n ^ 2 + 1 - I.bound

section PolyTimeFeas
open Turing.MultiTapeTM ComputableInPolyTime

attribute [local irreducible] encRatRankSDPFeasInstance Cslib.Complexity.encSimpleMaxCut
  Cslib.Complexity.encGraph encRat encIntBin encNat encUnary encPair encList encBool encBits
  simpleMaxCutAdjBool

private theorem computableInPolyTime_simpleMaxCutFeasCount (C : ℕ) :
    ComputableInPolyTime (simpleMaxCutFeasCount C) Cslib.Complexity.encSimpleMaxCut encUnary := by
  unfold simpleMaxCutFeasCount
  have htop_u : ComputableInPolyTime
      (fun I : SimpleMaxCutInstance ↦ I.graph.distinctVertices.length ^ 2 + 1)
      Cslib.Complexity.encSimpleMaxCut encUnary := by fun_prop
  have hsub_b : ComputableInPolyTime
      (fun I : SimpleMaxCutInstance ↦ I.graph.distinctVertices.length ^ 2 + 1 - I.bound)
      Cslib.Complexity.encSimpleMaxCut encNat :=
    binary_sub' (unary_to_binary.comp htop_u) (by fun_prop)
  have hsmall := (binary_min_unary' htop_u hsub_b).of_enc_eq fun I ↦
    congrArg encUnary (Nat.min_eq_right (Nat.sub_le _ _)).symm
  exact ite' (by fun_prop) (const 1) hsmall

private theorem computableInPolyTime_maxCutRankSDPFeasConstraints :
    ComputableInPolyTime
      (fun p : ((Cslib.Complexity.Graph × ℕ) × (ℕ × ℕ)) × ℕ ↦
        maxCutRankSDPFeasConstraints p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair (encPair Cslib.Complexity.encGraph encUnary) (encPair encUnary encUnary))
        encNat)
      (encList (encPair (encList (encList encRat)) encRat)) := by
  unfold maxCutRankSDPFeasConstraints
  let encP := encPair (encPair (encPair Cslib.Complexity.encGraph encUnary)
    (encPair encUnary encUnary)) encNat
  have hdiag : ComputableInPolyTime
      (fun p : ((Cslib.Complexity.Graph × ℕ) × (ℕ × ℕ)) × ℕ ↦
        (List.range p.1.1.2).map fun q ↦
          (mkRatMatList p.1.1.2 fun a b ↦
            if decide (a = q) && decide (b = q) then (1 : ℚ) else 0, (1 : ℚ)))
      encP (encList (encPair (encList (encList encRat)) encRat)) := by
    refine mapWithInput (by fun_prop) ?_
    exact (computableInPolyTime_mkRatMatList (by fun_prop)
      (ite' (by fun_prop) (const 1) (const 0))).prod (const 1)
  have hoff : ComputableInPolyTime
      (fun p : ((Cslib.Complexity.Graph × ℕ) × (ℕ × ℕ)) × ℕ ↦
        (List.range p.1.2.1).flatMap fun i ↦
          ((List.range p.1.1.2).filter fun j ↦ decide (i < j)).map fun j ↦
            (mkRatMatList p.1.1.2 fun a b ↦
              if (decide (a = i) && decide (b = j)) || (decide (a = j) && decide (b = i))
              then (1 : ℚ) else 0, (0 : ℚ)))
      encP (encList (encPair (encList (encList encRat)) encRat)) := by
    refine flatMapWithInput (by fun_prop) ?_
    refine mapWithInput (filterWithInput (by fun_prop) (by fun_prop)) ?_
    exact (computableInPolyTime_mkRatMatList (by fun_prop)
      (ite' (by fun_prop) (const 1) (const 0))).prod (const 0)
  have hobj_pair : ComputableInPolyTime
      (fun p : ((Cslib.Complexity.Graph × ℕ) × (ℕ × ℕ)) × ℕ ↦
        (maxCutPaddedObjList p.1.1.1 p.1.2.1, -(p.2 : ℚ)))
      encP (encPair (encList (encList encRat)) encRat) := by
    have harg : ComputableInPolyTime
        (fun p : ((Cslib.Complexity.Graph × ℕ) × (ℕ × ℕ)) × ℕ ↦ (p.1.1.1, p.1.2.1))
        encP (encPair Cslib.Complexity.encGraph encUnary) := by fun_prop
    exact (computableInPolyTime_maxCutPaddedObjList.comp harg).prod
      (rat_neg' (rat_natCast.comp (snd _ encNat)))
  have hbase := (listAppend _).comp
    (((listAppend _).comp (hdiag.prod hoff)).prod ((cons _).comp (hobj_pair.prod (const []))))
  have hN_p : ComputableInPolyTime (fun p : ((Cslib.Complexity.Graph × ℕ) × (ℕ × ℕ)) × ℕ ↦
      p.1.1.2) encP encUnary := by fun_prop
  have hzero : ComputableInPolyTime
      (fun p : ((Cslib.Complexity.Graph × ℕ) × (ℕ × ℕ)) × ℕ ↦
        (mkRatMatList p.1.1.2 fun _ _ ↦ (0 : ℚ), (0 : ℚ)))
      encP (encPair (encList (encList encRat)) encRat) :=
    (computableInPolyTime_mkRatMatList (f := fun _ _ _ ↦ (0 : ℚ)) hN_p (const 0)).prod (const 0)
  have hm_p : ComputableInPolyTime (fun p : ((Cslib.Complexity.Graph × ℕ) × (ℕ × ℕ)) × ℕ ↦
      p.1.2.2) encP encUnary := by fun_prop
  have hpad := replicate (unary_sub' hm_p ((length_list _).comp hbase)) hzero
  exact (listAppend _).comp (hbase.prod hpad)

private theorem computableInPolyTime_simpleMaxCutFeasQuery (M₁ K C : ℕ) {r : ℕ → ℕ}
    (hr : ComputableInPolyTime r encUnary encUnary) :
    ComputableInPolyTime (simpleMaxCutFeasQuery M₁ K C r)
      (encPair Cslib.Complexity.encSimpleMaxCut encUnary) encRatRankSDPFeasInstance := by
  unfold simpleMaxCutFeasQuery
  let encIn := encPair Cslib.Complexity.encSimpleMaxCut encUnary
  have hcond : ComputableInPolyTime
      (fun p : SimpleMaxCutInstance × ℕ ↦ decide (p.1.graph.distinctVertices.length + 1 < C))
      encIn encBool := by fun_prop
  have hsmall : ComputableInPolyTime
      (fun p : SimpleMaxCutInstance × ℕ ↦
        if bruteForceMaxCut C p.1 then trivialYesRankSDPFeas else trivialNoRankSDPFeas)
      encIn encRatRankSDPFeasInstance :=
    ite' ((computableInPolyTime_bruteForceMaxCut C).comp
        (fst Cslib.Complexity.encSimpleMaxCut encUnary))
      (const trivialYesRankSDPFeas) (const trivialNoRankSDPFeas)
  have hm : ComputableInPolyTime
      (fun p : SimpleMaxCutInstance × ℕ ↦
        let n := p.1.graph.distinctVertices.length
        ((List.range ((K * (n + 1)) ^ 2 + 1)).filter fun m' ↦
          decide (n ≤ m') && decide (sdpPhi M₁ r m' = n + 1)).headD 0)
      encIn encUnary := by
    have hfilt : ComputableInPolyTime
        (fun p : SimpleMaxCutInstance × ℕ ↦
          let n := p.1.graph.distinctVertices.length
          (List.range ((K * (n + 1)) ^ 2 + 1)).filter fun m' ↦
            decide (n ≤ m') && decide (sdpPhi M₁ r m' = n + 1))
        encIn (encList encUnary) := by
      refine filterWithInput (by fun_prop) ?_
      have hphi := (computableInPolyTime_sdpPhi M₁ hr).comp (snd encIn encUnary)
      have hn1_q : ComputableInPolyTime
          (fun q : (SimpleMaxCutInstance × ℕ) × ℕ ↦ q.1.1.graph.distinctVertices.length + 1)
          (encPair encIn encUnary) encUnary := by fun_prop
      have h2 : ComputableInPolyTime
          (fun q : (SimpleMaxCutInstance × ℕ) × ℕ ↦
            decide (sdpPhi M₁ r q.2 = q.1.1.graph.distinctVertices.length + 1))
          (encPair encIn encUnary) encBool :=
        (unary_beq hphi hn1_q).of_enc_eq fun q ↦ congrArg encBool (Bool.eq_iff_iff.mpr (by simp))
      exact bool_and' (by fun_prop) h2
    exact listHeadDWithInput hfilt (const 0)
  have hn_p : ComputableInPolyTime
      (fun p : SimpleMaxCutInstance × ℕ ↦ p.1.graph.distinctVertices.length) encIn encUnary := by
    fun_prop
  have hbound : ComputableInPolyTime (fun p : SimpleMaxCutInstance × ℕ ↦ p.1.bound) encIn encNat :=
    by fun_prop
  have hr' := unary_sub' (hr.comp hm) (const 1)
  have hN := unary_add' hr' hn_p
  have ht :=
    binary_add' hbound (unary_to_binary.comp (snd Cslib.Complexity.encSimpleMaxCut encUnary))
  have hgraph : ComputableInPolyTime (fun p : SimpleMaxCutInstance × ℕ ↦ p.1.graph)
      encIn Cslib.Complexity.encGraph := by fun_prop
  have hcon := computableInPolyTime_maxCutRankSDPFeasConstraints.comp
    (((hgraph.prod hN).prod (hr'.prod hm)).prod ht)
  exact ite' hcond hsmall (encRatRankSDPFeasInstance_mk_polyTime hN hcon)

end PolyTimeFeas

/-- **Corollary 2.2 (`cor:sdp_feasible`)**: pure equality-constrained rank-constrained SDP
feasibility (`ratRankSDPFeasLanguage r`, Eq. `eq:sdp_feasibility`) is $\mathrm{NP}$-Turing-hard
(via a polynomial-time disjunctive truth-table reduction from `SimpleMaxCut`) whenever
$r(m) < 2^{1/2 - \varepsilon}\sqrt{m}$ for all $m \ge M$. -/
theorem rankSDPFeas_npTuringHard {r : ℕ → ℕ} (hr_pos : ∀ m, 1 ≤ m → 1 ≤ r m)
    (hr_bound : ∃ (M : ℕ) (ε : ℝ), 0 < ε ∧
      ∀ m ≥ M, (r m : ℝ) < (2 : ℝ) ^ ((1 / 2 : ℝ) - ε) * Real.sqrt (m : ℝ))
    (hr_poly : Turing.MultiTapeTM.ComputableInPolyTime r
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary) :
    Cslib.Complexity.NPTuringHard encRatRankSDPFeasInstance (ratRankSDPFeasLanguage r) := by
  obtain ⟨M₁, K, C, hM₁, hK, hCM₁, htri_all, hfound⟩ := exists_sdpPhi_constants hr_bound
  have hdtt : Cslib.Complexity.PolyTimeDTTReducible
      encSimpleMaxCut encRatRankSDPFeasInstance SimpleMaxCut (ratRankSDPFeasLanguage r) := by
    refine ⟨simpleMaxCutFeasCount C, simpleMaxCutFeasQuery M₁ K C r,
      ⟨computableInPolyTime_simpleMaxCutFeasCount C,
        computableInPolyTime_simpleMaxCutFeasQuery M₁ K C hr_poly⟩, fun I ↦ ?_⟩
    set n := I.graph.distinctVertices.length with hn_def
    by_cases hlt : n + 1 < C
    · simp only [simpleMaxCutFeasCount, simpleMaxCutFeasQuery, ← hn_def, hlt, decide_true,
        ↓reduceIte]
      have hnC : n < C := by omega
      rcases Bool.eq_false_or_eq_true (bruteForceMaxCut C I) with hbf | hbf
      · simp only [hbf, ↓reduceIte]
        exact ⟨fun _ ↦ ⟨0, Nat.zero_lt_one, trivialYesRankSDPFeas_mem r⟩,
          fun _ ↦ (bruteForceMaxCut_eq_true_iff C I hnC).mp hbf⟩
      · simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        exact ⟨fun h ↦ absurd ((bruteForceMaxCut_eq_true_iff C I hnC).mpr h) (by simp [hbf]),
          fun ⟨_, _, hq⟩ ↦ absurd hq (trivialNoRankSDPFeas_not_mem r)⟩
    · simp only [simpleMaxCutFeasCount, simpleMaxCutFeasQuery, ← hn_def, hlt, decide_false,
        Bool.false_eq_true, ↓reduceIte]
      have hn1C : C ≤ n + 1 := Nat.le_of_not_lt hlt
      obtain ⟨m₀, hm₀_lo, hm₀_hi, hphi₀, _, _⟩ := hfound (n + 1) hn1C
      let flist := (List.range ((K * (n + 1)) ^ 2 + 1)).filter fun m' ↦
        decide (n ≤ m') && decide (sdpPhi M₁ r m' = n + 1)
      have hm₀_mem : m₀ ∈ flist := by
        rw [List.mem_filter, List.mem_range]
        exact ⟨by omega, by simp [show n ≤ m₀ by omega, hphi₀]⟩
      have hm_spec : flist.headD 0 ∈ flist := by
        cases hf : flist with
        | nil => rw [hf] at hm₀_mem; cases hm₀_mem
        | cons hd tl => simp
      set m := flist.headD 0
      rw [List.mem_filter, List.mem_range] at hm_spec
      have hm_lo : n ≤ m := of_decide_eq_true (Bool.and_eq_true_iff.mp hm_spec.2).1
      have hphi_m : sdpPhi M₁ r m = n + 1 := of_decide_eq_true (Bool.and_eq_true_iff.mp hm_spec.2).2
      have hm_M₁ : M₁ ≤ m := by omega
      have hrm_pos : 1 ≤ r m := hr_pos m (by omega)
      have hcount_feas : n * r m + r m * (r m + 1) / 2 ≤ m := by
        set rt := sdpRTilde M₁ r m
        have hrm_le : r m ≤ rt := le_sdpRTilde M₁ r hm_M₁ le_rfl
        have htri_m : rt * (rt + 1) / 2 ≤ m := htri_all m hm_M₁
        have hdiv_eq : (m - rt * (rt + 1) / 2) / rt = n := by
          rw [sdpPhi_apply] at hphi_m; dsimp only [rt] at *; omega
        have hmul_le : n * rt ≤ m - rt * (rt + 1) / 2 := by
          rw [← hdiv_eq]; exact Nat.div_mul_le_self _ _
        have h1 : n * r m ≤ n * rt := Nat.mul_le_mul_left _ hrm_le
        have h2 : r m * (r m + 1) / 2 ≤ rt * (rt + 1) / 2 :=
          Nat.div_le_div_right (Nat.mul_le_mul hrm_le (Nat.add_le_add_right hrm_le 1))
        omega
      set r' := r m - 1
      set N := r' + n
      set G := simpleGraphOfCslibGraph I.graph
      set w := graphWeightMatrix G
      have hw : w.IsSymm := isSymm_graphWeightMatrix G
      have hlen_t : ∀ t : ℕ, (maxCutRankSDPFeasConstraints I.graph N r' m t).length = m := by
        intro t
        dsimp only [maxCutRankSDPFeasConstraints]
        rw [List.length_append, List.length_replicate, List.length_append, List.length_append,
          List.length_map, List.length_range, List.length_singleton,
          length_maxCut_offDiag N r' (by omega)]
        have := (maxCut_tri_arith (n := n) (r := r m) (r' := r') (N := N) (by omega) rfl).2
        omega
      have hfeas_iff : ∀ t : ℕ,
          (⟨N, maxCutRankSDPFeasConstraints I.graph N r' m t⟩ : RatRankSDPFeasInstance) ∈
            ratRankSDPFeasLanguage r ↔
          ∃ S : Finset (Fin n), (G.interedges S Sᶜ).card = t := by
        intro t
        have hrt_eq : r (maxCutRankSDPFeasConstraints I.graph N r' m t).length = r m :=
          congrArg r (hlen_t t)
        dsimp only [ratRankSDPFeasLanguage, Set.mem_ofPred_eq]
        rw [hrt_eq]
        constructor
        · rintro ⟨_, X', ⟨hpsd, hcon⟩, hrank⟩
          have hsym : X'.IsSymm := isSymm_of_posSemidef hpsd
          have hmem_con : ∀ pair ∈ maxCutRankSDPFeasConstraints I.graph N r' m t,
              (realMatOfList N pair.1 * X').trace = (pair.2 : ℝ) := by
            intro pair hpair
            obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hpair
            rw [← hget]; exact hcon ⟨k, hk⟩
          have hdiag : ∀ p : Fin N, X' p p = 1 := fun p ↦ by
            have hm_d : (mkRatMatList N fun a b ↦
                if decide (a = p.1) && decide (b = p.1) then (1 : ℚ) else 0, (1 : ℚ)) ∈
                maxCutRankSDPFeasConstraints I.graph N r' m t := by
              dsimp only [maxCutRankSDPFeasConstraints]
              exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
                (List.mem_map.mpr ⟨p.1, List.mem_range.mpr p.2, rfl⟩)))
            have h1 := hmem_con _ hm_d; rw [trace_diag_constraint X' p] at h1; simpa using h1
          have hoff : ∀ (i j : Fin N), i.1 < r' → i.1 < j.1 → X' i j = 0 := fun i j hi hij ↦ by
            have hm_o : (mkRatMatList N fun a b ↦
                if (decide (a = i.1) && decide (b = j.1)) || (decide (a = j.1) && decide (b = i.1))
                then (1 : ℚ) else 0, (0 : ℚ)) ∈
                maxCutRankSDPFeasConstraints I.graph N r' m t := by
              dsimp only [maxCutRankSDPFeasConstraints]
              refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
                (List.mem_flatMap.mpr
                  ⟨i.1, List.mem_range.mpr hi, List.mem_map.mpr ⟨j.1, ?_, rfl⟩⟩)))
              rw [List.mem_filter, List.mem_range]; exact ⟨j.2, decide_eq_true hij⟩
            have h2 := hmem_con _ hm_o
            rw [trace_off_constraint X' hsym i j (by omega)] at h2; push_cast at h2; linarith
          let X : Matrix (Fin n) (Fin n) ℝ := X'.submatrix (Fin.natAdd r') (Fin.natAdd r')
          have hX' : X' = rankIncrementBlock (r' := r') X :=
            eq_rankIncrementBlock_of_constraints hsym hdiag hoff
          have hX_psd : X.PosSemidef := posSemidef_rankIncrementBlock_iff.mp (hX' ▸ hpsd)
          have hX_diag : ∀ i : Fin n, X i i = 1 := fun i ↦ by
            simpa [X, Matrix.submatrix_apply] using hdiag (Fin.natAdd r' i)
          have hX_rank : X.rank ≤ 1 := by
            have hrr := rank_rankIncrementBlock (r' := r') X; rw [← hX'] at hrr
            have : r' + 1 = r m := by omega
            omega
          obtain ⟨x, hx, hX_eq⟩ :=
            exists_signVec_of_posSemidef_diag_one_rank_le_one hX_psd hX_diag hX_rank
          have hm_obj : (maxCutPaddedObjList I.graph r', -(t : ℚ)) ∈
              maxCutRankSDPFeasConstraints I.graph N r' m t :=
            List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))
          have hobj := hmem_con _ hm_obj
          rw [hX', hX_eq, realMatOfList_maxCutPaddedObjList,
            trace_padBlockMatrix_rankIncrementBlock,
            trace_maxCutSDPWeight_vecMulVec_self hw hx, weightedCutVal_graphWeightMatrix] at hobj
          refine ⟨finsetOfSignVec x, ?_⟩
          push_cast at hobj; exact_mod_cast (neg_inj.mp hobj)
        · rintro ⟨S, hS⟩
          let x := signVecOfFinset S
          let X := Matrix.vecMulVec x x
          have hzero : realMatOfList N (mkRatMatList N fun _ _ ↦ (0 : ℚ)) = 0 := by
            ext a b; simp [realMatOfList, ratMatOfList_mkRatMatList]
          refine ⟨fun k ↦ ?_, rankIncrementBlock (r' := r') X, ⟨?_, fun k ↦ ?_⟩, ?_⟩
          · have hmem : (maxCutRankSDPFeasConstraints I.graph N r' m t)[k.1] ∈
                maxCutRankSDPFeasConstraints I.graph N r' m t := List.getElem_mem k.2
            set pair := (maxCutRankSDPFeasConstraints I.graph N r' m t)[k.1]
            change (ratMatOfList N pair.1).IsSymm
            dsimp only [maxCutRankSDPFeasConstraints] at hmem
            rcases List.mem_append.mp hmem with hbase | hpad
            · rcases List.mem_append.mp hbase with hd_o | hobj_m
              · rcases List.mem_append.mp hd_o with hd | ho
                · rcases List.mem_map.mp hd with ⟨p, _, hp⟩
                  rw [← hp]; dsimp only; ext a b; simp [ratMatOfList_mkRatMatList, and_comm]
                · rcases List.mem_flatMap.mp ho with ⟨i, _, hi⟩
                  rcases List.mem_map.mp hi with ⟨j, _, hj⟩
                  rw [← hj]; dsimp only; ext a b
                  simp [ratMatOfList_mkRatMatList, and_comm, or_comm]
              · rw [List.mem_singleton] at hobj_m; rw [hobj_m]
                have hsym_real : (realMatOfList N (maxCutPaddedObjList I.graph r')).IsSymm := by
                  rw [realMatOfList_maxCutPaddedObjList]
                  exact isSymm_padBlockMatrix (isSymm_maxCutSDPWeight hw)
                ext a b
                have := congrFun (congrFun hsym_real a) b
                simp only [realMatOfList, Matrix.transpose_apply, Matrix.map_apply] at this
                exact Rat.cast_injective this
            · rw [List.mem_replicate] at hpad; rw [hpad.2]
              ext a b; simp [ratMatOfList_mkRatMatList]
          · exact posSemidef_rankIncrementBlock_iff.mpr (posSemidef_vecMulVec_self x)
          · have hmem : (maxCutRankSDPFeasConstraints I.graph N r' m t)[k.1] ∈
                maxCutRankSDPFeasConstraints I.graph N r' m t := List.getElem_mem k.2
            set pair := (maxCutRankSDPFeasConstraints I.graph N r' m t)[k.1]
            change (realMatOfList N pair.1 * rankIncrementBlock (r' := r') X).trace = (pair.2 : ℝ)
            dsimp only [maxCutRankSDPFeasConstraints] at hmem
            rcases List.mem_append.mp hmem with hbase | hpad
            · rcases List.mem_append.mp hbase with hd_o | hobj_m
              · rcases List.mem_append.mp hd_o with hd | ho
                · rcases List.mem_map.mp hd with ⟨p, hp, hpeq⟩
                  rw [List.mem_range] at hp; rw [← hpeq]; dsimp only
                  rw [trace_diag_constraint _ ⟨p, hp⟩]
                  simp only [rankIncrementBlock_apply, Rat.cast_one]
                  by_cases hpr : r' ≤ p
                  · simp only [hpr, ↓reduceDIte]
                    have hsq := (isSignVec_iff_sq_eq_one (x := x)).mp
                      (isSignVec_signVecOfFinset S) ⟨p - r', by omega⟩
                    simpa only [X, Matrix.vecMulVec_apply, ← sq] using hsq
                  · simp [hpr]
                · rcases List.mem_flatMap.mp ho with ⟨i, hi, hio⟩
                  rcases List.mem_map.mp hio with ⟨j, hj, hjeq⟩
                  rw [List.mem_range] at hi; rw [List.mem_filter, List.mem_range] at hj
                  have hij : i < j := of_decide_eq_true hj.2
                  rw [← hjeq]; dsimp only
                  rw [trace_off_constraint _ (isSymm_of_posSemidef
                    (posSemidef_rankIncrementBlock_iff.mpr (posSemidef_vecMulVec_self x)))
                    ⟨i, by omega⟩ ⟨j, hj.1⟩ (by simp; omega)]
                  rw [rankIncrementBlock_apply]
                  simp [show ¬ r' ≤ i by omega, show i ≠ j by omega]
              · rw [List.mem_singleton] at hobj_m; rw [hobj_m]; dsimp only
                rw [realMatOfList_maxCutPaddedObjList, trace_padBlockMatrix_rankIncrementBlock,
                  trace_maxCutSDPWeight_vecMulVec_self hw (isSignVec_signVecOfFinset S),
                  finsetOfSignVec_signVecOfFinset, weightedCutVal_graphWeightMatrix, hS]
                push_cast; rfl
            · rw [List.mem_replicate] at hpad; rw [hpad.2]; simp only [Rat.cast_zero]
              rw [hzero, Matrix.zero_mul, Matrix.trace_zero]
          · rw [rank_rankIncrementBlock]
            have hxr : X.rank ≤ 1 := rank_vecMulVec_self_le_one x
            have : r' + 1 = r m := by omega
            omega
      constructor
      · intro hmem
        rw [mem_simpleMaxCut_iff_le_maxWeightedCut] at hmem
        obtain ⟨S, hS⟩ := exists_weightedCutVal_eq_maxWeightedCut w
        rw [← hS, weightedCutVal_graphWeightMatrix] at hmem
        have hcard_ge : I.bound ≤ (G.interedges S Sᶜ).card := by exact_mod_cast hmem
        have hcard_le : (G.interedges S Sᶜ).card ≤ n ^ 2 := by
          simpa [sq] using Finset.card_le_card (Finset.subset_univ (G.interedges S Sᶜ))
        refine ⟨(G.interedges S Sᶜ).card - I.bound, by omega, ?_⟩
        rw [Nat.add_sub_cancel' hcard_ge]; exact (hfeas_iff _).mpr ⟨S, rfl⟩
      · rintro ⟨q, _, hfeas_q⟩
        obtain ⟨S, hS⟩ := (hfeas_iff (I.bound + q)).mp hfeas_q
        rw [mem_simpleMaxCut_iff_le_maxWeightedCut]
        have hle : (I.bound : ℝ) ≤ weightedCutVal w S := by
          rw [weightedCutVal_graphWeightMatrix G S, hS]; exact_mod_cast Nat.le_add_right I.bound q
        exact hle.trans (weightedCutVal_le_maxWeightedCut w S)
  exact simpleMaxCut_npComplete.2.polyTimeTuringHard_of_turing hdtt.polyTimeTuringReducible

/-! ### Non-degenerate intended-domain witness -/

/-- Non-degenerate witness on $K_2$ (`Fin 2`, `r(m) = 2`) verifying that the rank-`1` Max-Cut
SDP, the rank-`1` clique-number SDP (with $\omega(K_2) = 2$), and `ratRankSDPLanguage (fun _ ↦ 2)`
are simultaneously inhabited by genuine non-degenerate instances. -/
theorem rankSDP_nondegenerate_witness :
    let K₂ : SimpleGraph (Fin 2) := ⊤
    (∃ X : Matrix (Fin 2) (Fin 2) ℝ,
      IsRankSDPFeasible (fun i : Fin 2 ↦ Matrix.single i i (1 : ℝ)) (fun _ ↦ 1) 1 X ∧
      (maxCutSDPWeight (graphWeightMatrix K₂) * X).trace = -1) ∧
    (∃ X : Matrix (Fin 3) (Fin 3) ℝ,
      IsCliqueRankSDPFeasible X ∧ (cliqueSDPMatrix K₂ * X).trace = -(1 / 2 : ℝ)) ∧
    (trivialYesRankSDP ∈ ratRankSDPLanguage (fun _ ↦ 2)) := by
  intro K₂
  have hw : (graphWeightMatrix K₂).IsSymm := isSymm_graphWeightMatrix K₂
  refine ⟨?_, ?_, trivialYesRankSDP_mem (fun _ ↦ 2)⟩
  · have hcut : maxWeightedCut (graphWeightMatrix K₂) = 1 := by
      apply le_antisymm
      · rw [maxWeightedCut_le_iff]; intro S; rw [weightedCutVal_graphWeightMatrix]
        exact_mod_cast (show (K₂.interedges S Sᶜ).card ≤ 1 by fin_cases S <;> decide)
      · have h1 := weightedCutVal_le_maxWeightedCut (graphWeightMatrix K₂) {0}
        rw [weightedCutVal_graphWeightMatrix, show (K₂.interedges {0} {0}ᶜ).card = 1 by decide]
          at h1
        exact_mod_cast h1
    obtain ⟨X, hX, htr⟩ := (isLeast_maxCut_rank1_sdp hw).1; exact ⟨X, hX, by linarith⟩
  · have hclique : K₂.cliqueNum = 2 := by simp [K₂]
    obtain ⟨X, hX, htr⟩ := (isLeast_clique_rank1_sdp (by decide : 0 < 2) K₂).1
    exact ⟨X, hX, by rw [htr, hclique]; norm_num⟩

end Papers.arxiv_2207_11299
