module

/- Source paper attribution (adapted work):
   Adapted from: Ivan Jokić and Piet Van Mieghem, "Number of paths in a graph",
   arXiv:2209.08840 (v1), https://arxiv.org/abs/2209.08840.
   Copyright (c) 2022 Ivan Jokić and Piet Van Mieghem, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4
   formalization adapted from the preprint; no endorsement by the original
   authors is implied.
-/

public import Papers.arxiv_2209_08840.AvoidAndSubsetPaths
public import Papers.arxiv_2209_08840.InclusionExclusionPaths
public import Papers.arxiv_2209_08840.SingleVisitPaths
public import Papers.arxiv_2209_08840.TotalPathCount
import Papers.arxiv_2209_08840.ExplicitPathMatrices
import Papers.arxiv_2209_08840.RecursiveExcessAppendix

/-!
# Concrete Graph Witnesses and Joint-Hypothesis Non-Vacuity

Concrete numerical and structural non-vacuity witnesses on connected simple graphs (`K₅`, `K₆`,
`P₄`, `C₄`, and `K₃`) for Ivan Jokić and Piet Van Mieghem, *Number of paths in a graph*
(`arXiv:2209.08840v1`).

## Main declarations

- **Concrete intended-domain witnesses**:
  `Papers.arxiv_2209_08840.pathMatrix_top_fin_five_entries`,
  `Papers.arxiv_2209_08840.pathMatrix_top_fin_six_entries`,
  `Papers.arxiv_2209_08840.determinePathsFin_pathGraph_four`,
  `Papers.arxiv_2209_08840.card_unorientedPosPath_pathGraph_four`,
  `Papers.arxiv_2209_08840.hamiltonian_cycleGraph_four_witness`,
  `Papers.arxiv_2209_08840.closedWalkMatrix_trace_top_fin_three`.
- **Joint standing-hypothesis non-vacuity witness**:
  `Papers.arxiv_2209_08840.standing_hypotheses_nonvacuity_witness`.

## Source correspondence

Corresponds to `20220919_Network_Paths_ArXiv.tex`
(`arXiv:2209.08840v1`), Sections 3–6 and Appendix A: concrete numerical witnesses on `K₅`, `K₆`,
`P₄`, `C₄`, and `K₃` via `Papers.arxiv_2209_08840.pathMatrix`,
`Papers.arxiv_2209_08840.determinePathsFin`, `Papers.arxiv_2209_08840.UnorientedPosPath`,
`Papers.arxiv_2209_08840.pathMatrix_card_sub_one_eq_bax`,
`Papers.arxiv_2209_08840.pathMatrix_three`, and
`Papers.arxiv_2209_08840.sum_repeatWalkMatrix_zero_eq_sum_adjEigenvalues_pow`, plus
`Papers.arxiv_2209_08840.standing_hypotheses_nonvacuity_witness` on `pathGraph 4`.

## Formalization Notes

None.
-/

public section

open SimpleGraph
open scoped Matrix

namespace Papers.arxiv_2209_08840

/-! ### Helper Lemmas -/

private lemma pathMatrix_diag_eq_zero {V : Type*} (G : SimpleGraph V) (R : Type*) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] [AddMonoidWithOne R] {k : ℕ} (hk : 1 ≤ k) (u : V) :
    pathMatrix G R k u u = 0 := by
  rw [pathMatrix_apply]
  have hemp : pathFinset G k u u = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro w hw; rw [mem_pathFinset_iff] at hw
    have h0 : w.length = 0 := Walk.Nil.length_eq_zero (Walk.isPath_iff_nil.mp hw.1)
    omega
  simp [hemp]

private lemma pathMatrix_nat_eq_cast_int {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (k : ℕ) (u v : V) :
    ((pathMatrix G ℕ k u v : ℕ) : ℤ) = pathMatrix G ℤ k u v := by
  rw [pathMatrix_apply, pathMatrix_apply, Nat.cast_id]

private lemma pathMatrix_eq_nat_of_int_eq {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {k : ℕ} {u v : V} {m : ℕ}
    (h : pathMatrix G ℤ k u v = (m : ℤ)) :
    pathMatrix G ℕ k u v = m := by
  rw [← Int.natCast_inj, pathMatrix_nat_eq_cast_int, h]

private lemma adjMatrix_pow_top_fin_five :
    let K₅ : SimpleGraph (Fin 5) := ⊤; let A := K₅.adjMatrix ℤ
    let D : Matrix (Fin 5) (Fin 5) ℤ := 1
    (A ^ 2) 0 1 = 3 ∧ ((D ⊙ (A ^ 2)) * A) 0 1 = 4 ∧ (D ⊙ (A ^ 3)) 0 1 = 0 ∧
      (A * (D ⊙ (A ^ 2))) 0 1 = 4 ∧ (A ^ 3) 0 1 = 13 ∧
      ((D ⊙ (A ^ 2)) * A ^ 2) 0 1 = 12 ∧ ((D ⊙ (A ^ 3)) * A) 0 1 = 12 ∧
      (D ⊙ (A ^ 4)) 0 1 = 0 ∧ (A * (D ⊙ (A ^ 2)) * A) 0 1 = 12 ∧
      (A * (D ⊙ (A ^ 3))) 0 1 = 12 ∧ (A ^ 2 * (D ⊙ (A ^ 2))) 0 1 = 12 ∧
      ((D ⊙ (A ^ 2)) ^ 2) 0 1 = 0 ∧ (A ⊙ (A ^ 2)) 0 1 = 3 ∧
      (D ⊙ (A * (D ⊙ (A ^ 2)) * A)) 0 1 = 0 ∧ (D ⊙ (A ^ 2)) 0 1 = 0 ∧ (A ^ 4) 0 1 = 51 := by
  decide

private lemma adjMatrix_pow_top_fin_six :
    let K₆ : SimpleGraph (Fin 6) := ⊤; let A := K₆.adjMatrix ℤ
    let D : Matrix (Fin 6) (Fin 6) ℤ := 1
    (A ^ 2) 0 1 = 4 ∧ ((D ⊙ (A ^ 2)) * A) 0 1 = 5 ∧ (D ⊙ (A ^ 3)) 0 1 = 0 ∧
      (A * (D ⊙ (A ^ 2))) 0 1 = 5 ∧ (A ^ 3) 0 1 = 21 ∧
      ((D ⊙ (A ^ 2)) * A ^ 2) 0 1 = 20 ∧ ((D ⊙ (A ^ 3)) * A) 0 1 = 20 ∧
      (D ⊙ (A ^ 4)) 0 1 = 0 ∧ (A * (D ⊙ (A ^ 2)) * A) 0 1 = 20 ∧
      (A * (D ⊙ (A ^ 3))) 0 1 = 20 ∧ (A ^ 2 * (D ⊙ (A ^ 2))) 0 1 = 20 ∧
      ((D ⊙ (A ^ 2)) ^ 2) 0 1 = 0 ∧ (A ⊙ (A ^ 2)) 0 1 = 4 ∧
      (D ⊙ (A * (D ⊙ (A ^ 2)) * A)) 0 1 = 0 ∧ (D ⊙ (A ^ 2)) 0 1 = 0 ∧ (A ^ 4) 0 1 = 104 := by
  decide

/-! ### 1. Concrete Non-Degenerate Intended-Domain Witnesses -/

section ConcreteWitnesses

/-- Concrete numerical path counts on `K₅ = (⊤ : SimpleGraph (Fin 5))`: the `(0, 1)` entries of
`P_1, P_2, P_3, P_4` equal `1, 3, 6, 6`, and the `(0, 0)` diagonal entries vanish. -/
theorem pathMatrix_top_fin_five_entries :
    let K₅ : SimpleGraph (Fin 5) := ⊤
    pathMatrix K₅ ℕ 1 0 1 = 1 ∧ pathMatrix K₅ ℕ 2 0 1 = 3 ∧
      pathMatrix K₅ ℕ 3 0 1 = 6 ∧ pathMatrix K₅ ℕ 4 0 1 = 6 ∧
      pathMatrix K₅ ℕ 1 0 0 = 0 ∧ pathMatrix K₅ ℕ 2 0 0 = 0 ∧
      pathMatrix K₅ ℕ 3 0 0 = 0 ∧ pathMatrix K₅ ℕ 4 0 0 = 0 := by
  intro K₅
  rcases adjMatrix_pow_top_fin_five with
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩
  have ha : K₅.adjMatrix ℤ 0 1 = 1 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pathMatrix_one]; decide
  · apply pathMatrix_eq_nat_of_int_eq K₅
    rw [pathMatrix_two]; simp only [Matrix.sub_apply]; rw [h1, h15]; norm_num
  · apply pathMatrix_eq_nat_of_int_eq K₅
    rw [pathMatrix_three]; simp only [Matrix.add_apply, Matrix.sub_apply]
    rw [h5, h2, h3, h4, ha]; norm_num
  · apply pathMatrix_eq_nat_of_int_eq K₅
    rw [pathMatrix_four]; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply]
    rw [h16, h6, h7, h8, h9, h10, h11, h12, h13, h14, h1, h15]; norm_num
  all_goals exact pathMatrix_diag_eq_zero K₅ ℕ (by decide) 0

/-- Concrete numerical path counts on `K₆ = (⊤ : SimpleGraph (Fin 6))`: the `(0, 1)` entries of
`P_3` and `P_4` equal `12` and `24`. -/
theorem pathMatrix_top_fin_six_entries :
    let K₆ : SimpleGraph (Fin 6) := ⊤
    pathMatrix K₆ ℕ 3 0 1 = 12 ∧ pathMatrix K₆ ℕ 4 0 1 = 24 := by
  intro K₆
  rcases adjMatrix_pow_top_fin_six with
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩
  have ha : K₆.adjMatrix ℤ 0 1 = 1 := by decide
  refine ⟨?_, ?_⟩
  · apply pathMatrix_eq_nat_of_int_eq K₆
    rw [pathMatrix_three]; simp only [Matrix.add_apply, Matrix.sub_apply]
    rw [h5, h2, h3, h4, ha]; norm_num
  · apply pathMatrix_eq_nat_of_int_eq K₆
    rw [pathMatrix_four]; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply]
    rw [h16, h6, h7, h8, h9, h10, h11, h12, h13, h14, h1, h15]; norm_num

private lemma pathGraph_four_pathMatrix_int :
    let G := pathGraph 4
    pathMatrix G ℤ 1 = G.adjMatrix ℤ ∧
      pathMatrix G ℤ 2 = G.adjMatrix ℤ ^ 2 - (1 : Matrix (Fin 4) (Fin 4) ℤ) ⊙ (G.adjMatrix ℤ ^ 2) ∧
      pathMatrix G ℤ 3 =
        G.adjMatrix ℤ ^ 3 -
          ((1 : Matrix (Fin 4) (Fin 4) ℤ) ⊙ (G.adjMatrix ℤ ^ 2)) * G.adjMatrix ℤ -
          (1 : Matrix (Fin 4) (Fin 4) ℤ) ⊙ (G.adjMatrix ℤ ^ 3) -
          G.adjMatrix ℤ * ((1 : Matrix (Fin 4) (Fin 4) ℤ) ⊙ (G.adjMatrix ℤ ^ 2)) +
          G.adjMatrix ℤ :=
  ⟨pathMatrix_one _ _, pathMatrix_two _ _, pathMatrix_three _ _⟩

/-- Exact values of `Papers.arxiv_2209_08840.determinePathsFin` and
`Papers.arxiv_2209_08840.pathMatrix` on `pathGraph 4`: `determinePathsFin G k` agrees with
`pathMatrix G ℕ k` for `k = 1, 2, 3`, the `(0, 3)` entries are `0, 0, 1`, and the entry sums equal
`6, 4, 2`. -/
theorem determinePathsFin_pathGraph_four :
    let G := pathGraph 4
    (determinePathsFin G 1 = pathMatrix G ℕ 1 ∧
      determinePathsFin G 2 = pathMatrix G ℕ 2 ∧
      determinePathsFin G 3 = pathMatrix G ℕ 3) ∧
    (determinePathsFin G 1 0 3 = 0 ∧ determinePathsFin G 2 0 3 = 0 ∧
      determinePathsFin G 3 0 3 = 1) ∧
    (pathMatrix G ℕ 1 0 3 = 0 ∧ pathMatrix G ℕ 2 0 3 = 0 ∧
      pathMatrix G ℕ 3 0 3 = 1) ∧
    (allOnesVec (Fin 4) ℕ ⬝ᵥ (determinePathsFin G 1 *ᵥ allOnesVec (Fin 4) ℕ) = 6 ∧
      allOnesVec (Fin 4) ℕ ⬝ᵥ (determinePathsFin G 2 *ᵥ allOnesVec (Fin 4) ℕ) = 4 ∧
      allOnesVec (Fin 4) ℕ ⬝ᵥ (determinePathsFin G 3 *ᵥ allOnesVec (Fin 4) ℕ) = 2) := by
  intro G
  have hdet (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k < 4) : determinePathsFin G k = pathMatrix G ℕ k :=
    determinePathsFin_eq_pathMatrix G hk1 hk2
  have h1 := hdet 1 (by decide) (by decide)
  have h2 := hdet 2 (by decide) (by decide)
  have h3 := hdet 3 (by decide) (by decide)
  have hp : pathMatrix G ℕ 1 0 3 = 0 ∧ pathMatrix G ℕ 2 0 3 = 0 ∧
      pathMatrix G ℕ 3 0 3 = 1 :=
    ⟨by rw [pathMatrix_one]; decide,
      pathMatrix_eq_nat_of_int_eq G (by rw [pathMatrix_two]; decide),
      pathMatrix_eq_nat_of_int_eq G (by rw [pathMatrix_three]; decide)⟩
  have hd : determinePathsFin G 1 0 3 = 0 ∧ determinePathsFin G 2 0 3 = 0 ∧
      determinePathsFin G 3 0 3 = 1 := by rw [h1, h2, h3]; exact hp
  have hsum_cast (k : ℕ) :
      ((allOnesVec (Fin 4) ℕ ⬝ᵥ (pathMatrix G ℕ k *ᵥ allOnesVec (Fin 4) ℕ) : ℕ) : ℤ) =
        ∑ u : Fin 4, ∑ v : Fin 4, pathMatrix G ℤ k u v := by
    simp only [dotProduct, Matrix.mulVec, allOnesVec_apply, one_mul, mul_one, Nat.cast_sum,
      pathMatrix_nat_eq_cast_int]
  have hs1 : allOnesVec (Fin 4) ℕ ⬝ᵥ (determinePathsFin G 1 *ᵥ allOnesVec (Fin 4) ℕ) = 6 := by
    rw [h1, ← Int.natCast_inj, hsum_cast 1, pathGraph_four_pathMatrix_int.1]; decide
  have hs2 : allOnesVec (Fin 4) ℕ ⬝ᵥ (determinePathsFin G 2 *ᵥ allOnesVec (Fin 4) ℕ) = 4 := by
    rw [h2, ← Int.natCast_inj, hsum_cast 2, pathGraph_four_pathMatrix_int.2.1]; decide
  have hs3 : allOnesVec (Fin 4) ℕ ⬝ᵥ (determinePathsFin G 3 *ᵥ allOnesVec (Fin 4) ℕ) = 2 := by
    rw [h3, ← Int.natCast_inj, hsum_cast 3, pathGraph_four_pathMatrix_int.2.2]; decide
  exact ⟨⟨h1, h2, h3⟩, hd, hp, ⟨hs1, hs2, hs3⟩⟩

/-- The path graph `pathGraph 4` has exactly `6` unoriented positive-length simple paths
(`3` of length `1`, `2` of length `2`, and `1` of length `3`). -/
theorem card_unorientedPosPath_pathGraph_four :
    Fintype.card (UnorientedPosPath (pathGraph 4)) = 6 := by
  have h2 := two_mul_card_unorientedPosPath_eq_sum_determinePaths (pathGraph 4)
    ⟨List.nodup_finRange 4, List.mem_finRange⟩
  have hIco : Finset.Ico 1 (Fintype.card (Fin 4)) = ({1, 2, 3} : Finset ℕ) := by decide
  rw [hIco] at h2
  have hsums := determinePathsFin_pathGraph_four.2.2.2
  have hdet : ∀ k : ℕ, determinePaths (pathGraph 4) (List.finRange 4) k =
      determinePathsFin (pathGraph 4) k :=
    fun k ↦ (determinePathsFin_def (pathGraph 4) k).symm
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton, hdet] at h2
  rw [hsums.1, hsums.2.1, hsums.2.2] at h2
  omega

/-- Hamiltonian and length-`2` path witness on `cycleGraph 4` via both Bax's formula
(`Papers.arxiv_2209_08840.pathMatrix_card_sub_one_eq_bax`) and
`Papers.arxiv_2209_08840.pathMatrix_three`: `P_3 0 1 = 1` (the single path `0-3-2-1`),
`P_3 0 2 = 0` (by bipartite parity), and `P_2 0 2 = 2` (`0-1-2` and `0-3-2`). -/
theorem hamiltonian_cycleGraph_four_witness :
    let C₄ := cycleGraph 4
    pathMatrix C₄ ℤ 3 0 1 = 1 ∧ pathMatrix C₄ ℤ 3 0 2 = 0 ∧
      pathMatrix C₄ ℤ 2 0 2 = 2 ∧
      (∑ S ∈ (Finset.univ : Finset (Fin 4)).powerset, (-1 : ℤ) ^ S.card •
        (Matrix.diagonal (allOnesVec (Fin 4) ℤ - ∑ m ∈ S, basisVec ℤ m) *
          C₄.adjMatrix ℤ *
          Matrix.diagonal (allOnesVec (Fin 4) ℤ - ∑ m ∈ S, basisVec ℤ m)) ^ 3) 0 1 = 1 := by
  intro C₄
  have h3_mat := pathMatrix_three C₄ ℤ
  have h3_01 : pathMatrix C₄ ℤ 3 0 1 = 1 := by rw [h3_mat]; decide
  refine ⟨h3_01, by rw [h3_mat]; decide, by rw [pathMatrix_two]; decide, ?_⟩
  have h := congrFun (congrFun (pathMatrix_card_sub_one_eq_bax C₄ ℤ (by decide)) 0) 1
  simpa using h.symm.trans h3_01

private lemma trace_adjMatrix_pow_top_fin_three_two :
    (((⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ) ^ 2).trace = 6 := by
  have hcast : (((⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ) ^ 2).trace =
      ((((⊤ : SimpleGraph (Fin 3)).adjMatrix ℕ) ^ 2).trace : ℝ) := by
    simp only [Matrix.trace, Matrix.diag_apply, sq, Matrix.mul_apply, Nat.cast_sum, Nat.cast_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i = j <;> simp [hij]
  rw [hcast, show (((⊤ : SimpleGraph (Fin 3)).adjMatrix ℕ) ^ 2).trace = 6 from by decide]
  norm_num

private lemma trace_adjMatrix_pow_top_fin_three_three :
    (((⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ) ^ 3).trace = 6 := by
  simpa using trace_adjMatrix_cube_completeGraph_fin_three

/-- Verification of `Papers.arxiv_2209_08840.sum_repeatWalkMatrix_zero_eq_sum_adjEigenvalues_pow`
on `K₃ = (⊤ : SimpleGraph (Fin 3))` for `k = 2` and `k = 3`, where both closed-walk sums and
spectral moments equal `6`. -/
theorem closedWalkMatrix_trace_top_fin_three :
    let K₃ : SimpleGraph (Fin 3) := ⊤
    (∑ u : Fin 3, ∑ v : Fin 3, repeatWalkMatrix K₃ ℝ 2 0 2 u v = 6 ∧
      ∑ i : Fin (Fintype.card (Fin 3)), K₃.adjEigenvalues i ^ 2 = 6) ∧
    (∑ u : Fin 3, ∑ v : Fin 3, repeatWalkMatrix K₃ ℝ 3 0 3 u v = 6 ∧
      ∑ i : Fin (Fintype.card (Fin 3)), K₃.adjEigenvalues i ^ 3 = 6) := by
  intro K₃
  have hsum (k : ℕ) :
      ∑ u : Fin 3, ∑ v : Fin 3, repeatWalkMatrix K₃ ℝ k 0 k u v =
        ((K₃.adjMatrix ℝ) ^ k).trace := by
    rw [← trace_repeatWalkMatrix_zero_eq_trace_adjMatrix_pow K₃ ℝ k, Matrix.trace]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Matrix.diag_apply, closedWalkMatrix_eq_one_hadamard, Matrix.one_hadamard]
    simp [Matrix.diagonal_apply]
  have hw2 := (hsum 2).trans trace_adjMatrix_pow_top_fin_three_two
  have hw3 := (hsum 3).trans trace_adjMatrix_pow_top_fin_three_three
  exact ⟨⟨hw2, (sum_repeatWalkMatrix_zero_eq_sum_adjEigenvalues_pow K₃ 2).symm.trans hw2⟩,
    ⟨hw3, (sum_repeatWalkMatrix_zero_eq_sum_adjEigenvalues_pow K₃ 3).symm.trans hw3⟩⟩

end ConcreteWitnesses

/-! ### 2. Joint-Hypothesis Non-Vacuity Witness -/

section JointNonVacuity

/-- Unconditional joint-hypothesis non-vacuity witness on `G := pathGraph 4` (`N = 4`, `k = 2`,
`1 ≤ k ≤ N - 1`, `order := List.finRange 4`), simultaneously witnessing the paper's standing
hypotheses, main matrix/algorithmic theorems, and non-trivial path and walk counts. -/
theorem standing_hypotheses_nonvacuity_witness :
    let G := pathGraph 4
    let order := List.finRange 4
    (1 ≤ 2 ∧ 2 ≤ Fintype.card (Fin 4) - 1) ∧
    (order.Nodup ∧ ∀ v : Fin 4, v ∈ order) ∧
    Nonempty (PosPath G) ∧ Nonempty (UnorientedPosPath G) ∧
    pathMatrix G ℤ 2 0 2 = 1 ∧ repeatWalkMatrix G ℤ 2 0 2 0 0 = 1 ∧
    singleVisitWalkMatrix G ℤ 2 1 0 2 = 1 ∧ avoidWalkMatrix G ℤ 3 1 0 3 = 0 ∧
    (pathMatrix G ℤ 2 =
      G.adjMatrix ℤ ^ 2 -
        walkSetMatrix G ℤ
          (fun u v ↦ (repeatPairs 2).biUnion fun p ↦ repeatWalkFinset G 2 p.1 p.2 u v)) ∧
    (pathMatrix G ℤ 2 =
      G.adjMatrix ℤ ^ 2 -
        ∑ m ∈ Finset.Icc 1 (2 * (2 - 1) / 2), (-1 : ℤ) ^ (m - 1) •
          ∑ S ∈ (repeatPairs 2).powersetCard m, repeatInterMatrix G ℤ 2 S) ∧
    (pathMatrix G ℤ 2 =
      pathMatrix G ℤ (2 - 1) * G.adjMatrix ℤ - recursiveExcessMatrix G ℤ 2) ∧
    (singleVisitWalkMatrix G ℤ 2 1 =
      outEdgeMatrix G ℤ 1 * avoidAdjMatrix G ℤ 1 ^ (2 - 1) +
        (∑ p ∈ Finset.Ico 1 2,
          avoidAdjMatrix G ℤ 1 ^ (p - 1) * inEdgeMatrix G ℤ 1 * outEdgeMatrix G ℤ 1 *
            avoidAdjMatrix G ℤ 1 ^ (2 - p - 1)) +
        avoidAdjMatrix G ℤ 1 ^ (2 - 1) * inEdgeMatrix G ℤ 1) ∧
    (pathMatrix G ℤ 2 = ∑ f : Fin (2 + 1) ↪ Fin 4, seqEdgeProd G ℤ f) ∧
    (pathMatrix G ℤ (Fintype.card (Fin 4) - 1) =
      ∑ S ∈ (Finset.univ : Finset (Fin 4)).powerset, (-1 : ℤ) ^ S.card •
        (Matrix.diagonal (allOnesVec (Fin 4) ℤ - ∑ m ∈ S, basisVec ℤ m) * G.adjMatrix ℤ *
          Matrix.diagonal (allOnesVec (Fin 4) ℤ - ∑ m ∈ S, basisVec ℤ m)) ^
          (Fintype.card (Fin 4) - 1)) ∧
    (pathMatrix G ℤ 2 =
      ∑ S ∈ (Finset.univ : Finset (Fin 4)).powersetCard (2 + 1),
        ∑ r ∈ Finset.range (2 + 1), (-1 : ℤ) ^ r • ∑ J ∈ S.powersetCard r,
          (Matrix.vecMulVec (∑ v ∈ S, basisVec ℤ v - ∑ v ∈ J, basisVec ℤ v)
            (∑ v ∈ S, basisVec ℤ v - ∑ v ∈ J, basisVec ℤ v) ⊙ G.adjMatrix ℤ) ^ 2) ∧
    (determinePaths G order 2 = pathMatrix G ℕ 2) ∧
    ((Fintype.card (UnorientedPosPath G) : ℝ) =
      (2 : ℝ)⁻¹ *
        ∑ m ∈ Finset.Ico 1 (Fintype.card (Fin 4)),
          allOnesVec (Fin 4) ℝ ⬝ᵥ (pathMatrix G ℝ m *ᵥ allOnesVec (Fin 4) ℝ)) ∧
    ((∑ S ∈ (repeatPairs 2).powersetCard 2, repeatInterMatrix G ℤ 2 S) -
        (∑ S ∈ (repeatPairs (2 - 1)).powersetCard 2, repeatInterMatrix G ℤ (2 - 1) S) *
          G.adjMatrix ℤ =
      ∑ i₁ ∈ Finset.Icc 0 (2 - 2), ∑ i₂ ∈ Finset.Icc i₁ (2 - 2),
        ∑ j₂ ∈ Finset.Icc (if i₂ = i₁ then 2 + 2 else i₂ + 2) (2 - 1), G.adjMatrix ℤ ^ i₁ *
          (1 ⊙ (G.adjMatrix ℤ ^ (i₂ - i₁) * (1 ⊙ (G.adjMatrix ℤ ^ (j₂ - i₂))) *
            G.adjMatrix ℤ ^ (2 - j₂))) +
      ∑ i₁ ∈ Finset.Icc 0 (2 - 2), ∑ j₁ ∈ Finset.Icc (i₁ + 2) (2 - 1),
        ∑ i₂ ∈ Finset.Icc i₁ (j₁ - 1), G.adjMatrix ℤ ^ i₁ * ((G.adjMatrix ℤ ^ (i₂ - i₁)) ⊙
          (G.adjMatrix ℤ ^ (j₁ - i₂)) ⊙ (G.adjMatrix ℤ ^ (2 - j₁))) +
      ∑ i₁ ∈ Finset.Icc 0 (2 - 4), ∑ j₁ ∈ Finset.Icc (i₁ + 2) (2 - 2), G.adjMatrix ℤ ^ i₁ *
        (1 ⊙ (G.adjMatrix ℤ ^ (j₁ - i₁))) * (1 ⊙ (G.adjMatrix ℤ ^ (2 - j₁))) +
      ∑ i₁ ∈ Finset.Icc 0 (2 - 2), ∑ j₁ ∈ Finset.Icc (i₁ + 2) (2 - 1),
        ∑ i₂ ∈ Finset.Icc (j₁ + 1) (2 - 2), G.adjMatrix ℤ ^ i₁ *
          (1 ⊙ (G.adjMatrix ℤ ^ (j₁ - i₁))) * G.adjMatrix ℤ ^ (i₂ - j₁) *
          (1 ⊙ (G.adjMatrix ℤ ^ (2 - i₂))) +
      ∑ i₁ ∈ Finset.Icc 0 (2 - 4), ∑ i₂ ∈ Finset.Icc (i₁ + 2) (2 - 2), G.adjMatrix ℤ ^ i₁ *
        (1 ⊙ (G.adjMatrix ℤ ^ (i₂ - i₁))) * (1 ⊙ (G.adjMatrix ℤ ^ (2 - i₂)))) := by
  intro G order
  have horder : order.Nodup ∧ ∀ v : Fin 4, v ∈ order :=
    ⟨List.nodup_finRange 4, List.mem_finRange⟩
  let p0 : PosPath G :=
    ⟨0, 1, Walk.cons (by decide : (pathGraph 4).Adj 0 1) Walk.nil,
      Walk.IsPath.cons Walk.IsPath.nil (by simp), by decide⟩
  have hp02 : pathMatrix G ℤ 2 0 2 = 1 := by rw [pathMatrix_two]; decide
  have hr00 : repeatWalkMatrix G ℤ 2 0 2 0 0 = 1 := by
    rw [closedWalkMatrix_eq_one_hadamard]; decide
  have hsv : singleVisitWalkMatrix G ℤ 2 1 0 2 = 1 := by
    rw [singleVisitWalkMatrix_eq G ℤ (by decide) 1, outEdgeMatrix_def, inEdgeMatrix_def,
      avoidAdjMatrix_def, inducedAdjMatrix_def, subsetMaskVec_def]
    decide
  have hav : avoidWalkMatrix G ℤ 3 1 0 3 = 0 := by
    rw [avoidWalkMatrix_eq_vecMulVec_pow G ℤ (by decide) 1]; decide
  exact ⟨⟨by decide, by decide⟩, horder, ⟨p0⟩, ⟨Quotient.mk (posPathSetoid G) p0⟩,
    hp02, hr00, hsv, hav,
    pathMatrix_eq_adjMatrix_pow_sub_repeatUnion G ℤ 2,
    pathMatrix_eq_adjMatrix_pow_sub_inclusion_exclusion G ℤ 2,
    pathMatrix_eq_mul_sub_recursiveExcess G ℤ (by decide),
    singleVisitWalkMatrix_eq G ℤ (by decide) 1,
    pathMatrix_eq_sum_embedding_seqEdgeProd G ℤ (by decide),
    pathMatrix_card_sub_one_eq_bax G ℤ (by decide),
    pathMatrix_eq_sum_powersetCard_sub_inclusion_exclusion G ℤ (by decide),
    determinePaths_eq_pathMatrix G horder (by decide) (by decide),
    card_unorientedPosPath_eq_half_sum_pathMatrix G ℝ,
    sum_powersetCard_two_repeatInterMatrix_sub_prev_mul_adjMatrix G ℤ 2⟩

end JointNonVacuity

end Papers.arxiv_2209_08840
