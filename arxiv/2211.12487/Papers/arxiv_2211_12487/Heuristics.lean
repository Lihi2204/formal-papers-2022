module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doruk Aksoy, David J. Gorsich, Shravan
   Veerapaneni, Alex A. Gorodetsky, "An Incremental Tensor Train Decomposition Algorithm",
   arXiv:2211.12487, https://arxiv.org/abs/2211.12487, DOI: https://doi.org/10.1137/22m1537734.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_12487.Analysis

/-!
# Core Occupancy, Observation Subselection, Relaxed Tolerance, and Skip-Update Criteria

Mathematical foundations for the performance heuristics of Section 3.3 of Doruk Aksoy, David J.
Gorsich, Shravan Veerapaneni, and Alex A. Gorodetsky, *"An Incremental Tensor Train Decomposition
Algorithm"* (`arXiv:2211.12487`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2211_12487.coreOccupancy`, `Papers.arxiv_2211_12487.coreOccupancy_nonneg`,
  `Papers.arxiv_2211_12487.coreOccupancy_le_one`: core occupancy ratio `r_{i} / (r_{i-1} * n_i)`
  (`\eqref{eq:coreoccupancy}`) and its `[0, 1]` bounds on left-orthogonal cores.
* `Papers.arxiv_2211_12487.obsRelErrors`, `Papers.arxiv_2211_12487.meanObsRelError`,
  `Papers.arxiv_2211_12487.batchRelError`,
  `Papers.arxiv_2211_12487.batchRelError_eq_sqrt_sum`: per-observation relative errors
  (`\eqref{eq:relerror}`) on canonical `Matrix.frobeniusNorm`, mean per-observation error, and
  batch relative error (`\eqref{eq:batchrelativeerror}`).
* `Papers.arxiv_2211_12487.selectedSet`, `Papers.arxiv_2211_12487.discardedSet`,
  `Papers.arxiv_2211_12487.subselectBatch`,
  `Papers.arxiv_2211_12487.batchFrobNorm_sq_subselectBatch`,
  `Papers.arxiv_2211_12487.batchFrobNorm_sq_partition`,
  `Papers.arxiv_2211_12487.subselectBatch_ne_zero_of_lt_meanObsRelError`: observation
  subselection (`\eqref{eq:subselectheuristic}`), Pythagorean norm partition, and strict nonzeroness
  of the selected sub-batch whenever `0 ≤ epsDes < meanObsRelError A Y`.
* `Papers.arxiv_2211_12487.relaxedTol`,
  `Papers.arxiv_2211_12487.relaxedTol_radicand_nonneg`,
  `Papers.arxiv_2211_12487.relaxedTol_eq_of_all_selected`,
  `Papers.arxiv_2211_12487.relaxedTol_sq_budget`,
  `Papers.arxiv_2211_12487.relaxedTolApprox`,
  `Papers.arxiv_2211_12487.relaxedTolApprox_eq_of_all_selected`: relaxed relative tolerance
  `ε_upd` (`\eqref{eq:epsilonmodification}`), non-negativity of its radicand, edge-case consistency
  when all observations are selected, exact Frobenius error-budget identity, and count-based
  surrogate (`\eqref{eq:epsilonmodification2}`).
* `Papers.arxiv_2211_12487.ttIce_skip_update_exact`,
  `Papers.arxiv_2211_12487.ttIce_skip_update_of_batchRelError_le`,
  `Papers.arxiv_2211_12487.ttIceUpdate_rank_eq_of_batchRelError_le_div_sqrt`: exact accuracy
  guarantee for the direct projection update `A.appendProjected Y` (`\eqref{eq:appendupdate}`) when
  `batchRelError A Y ≤ epsDes`, paired with the sharp `epsDes / √d` rank-invariance corollary for
  `ttIceUpdate` under `uniformTolerance`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2211.12487`):
* Section 3.3 (`\label{sec:heuristics}`, `\eqref{eq:coreoccupancy}`, `\eqref{eq:relerror}`,
  `\eqref{eq:subselectheuristic}`, `\eqref{eq:epsilonmodification}`,
  `\eqref{eq:epsilonmodification2}`, `\eqref{eq:batchrelativeerror}`, `\eqref{eq:appendupdate}`)

## Formalization Notes

See `README.md#formalization-notes` regarding lines 591–592 of Section 3.3:
`batchRelError A Y ≤ epsDes` suffices for `A.appendProjected Y`
(`ttIce_skip_update_of_batchRelError_le`), whereas under uniform per-mode tolerance
`uniformTolerance Y epsDes`, guaranteeing that Algorithm 1 itself leaves all `d` spatial cores
un-updated requires the tighter bound `batchRelError A Y ≤ epsDes / √d`
(`ttIceUpdate_rank_eq_of_batchRelError_le_div_sqrt`).
-/

public section

namespace Papers.arxiv_2211_12487

open scoped Matrix Matrix.Norms.Frobenius
open Matrix TensorTrain

section HeuristicMetrics

variable {d : ℕ} {n : Fin d → ℕ}

/-- Core occupancy ratio `r_{p+1} / (r_p * n_p)` of the `p`-th spatial core of `A`. -/
noncomputable def coreOccupancy (A : AccumTT d n) (p : Fin d) : ℝ :=
  (A.rank p.succ : ℝ) / ((A.rank p.castSucc * n p : ℕ) : ℝ)

/-- Definitional formula for `coreOccupancy`. -/
theorem coreOccupancy_def (A : AccumTT d n) (p : Fin d) :
    coreOccupancy A p = (A.rank p.succ : ℝ) / ((A.rank p.castSucc * n p : ℕ) : ℝ) := by rfl

/-- Core occupancy is always non-negative. -/
theorem coreOccupancy_nonneg (A : AccumTT d n) (p : Fin d) :
    0 ≤ coreOccupancy A p := by
  rw [coreOccupancy_def]
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Core occupancy of any left-orthogonal core is bounded above by `1`. -/
theorem coreOccupancy_le_one (A : AccumTT d n) (p : Fin d) :
    coreOccupancy A p ≤ 1 := by
  rw [coreOccupancy_def]
  by_cases h0 : A.rank p.castSucc * n p = 0
  · rw [h0, Nat.cast_zero, div_zero]; norm_num
  · have hpos : (0 : ℝ) < ((A.rank p.castSucc * n p : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    rw [div_le_one hpos]
    have horth := A.coreU_orth p
    have hcard : A.rank p.succ ≤ A.rank p.castSucc * n p := by
      have hinj : Function.Injective (A.coreU p).mulVec := by
        intro x y hxy
        have hmul := congrArg (A.coreU p)ᵀ.mulVec hxy
        simp only [Matrix.mulVec_mulVec, Matrix.isOrthonormalCols_iff.mp horth,
          Matrix.one_mulVec] at hmul
        exact hmul
      have hle := LinearMap.finrank_le_finrank_of_injective (f := (A.coreU p).mulVecLin) hinj
      simpa [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin] using hle
    exact_mod_cast hcard

/-- Per-observation relative projection errors
`j ↦ ‖Y(j) - (A.projectApprox Y)(j)‖_F / ‖Y(j)‖_F` measured in canonical `Matrix.frobeniusNorm`. -/
noncomputable def obsRelErrors (A : AccumTT d n) {m : ℕ} (Y : BatchTensor n m) : Fin m → ℝ :=
  fun j ↦
    Matrix.frobeniusNorm (fun i ↦ Y i j - A.projectApprox Y i j) /
      Matrix.frobeniusNorm (fun i ↦ Y i j)

/-- Definitional formula for `obsRelErrors`. -/
theorem obsRelErrors_def (A : AccumTT d n) {m : ℕ} (Y : BatchTensor n m) :
    obsRelErrors A Y =
      fun j ↦
        Matrix.frobeniusNorm (fun i ↦ Y i j - A.projectApprox Y i j) /
          Matrix.frobeniusNorm (fun i ↦ Y i j) := by rfl

@[simp, grind =]
theorem obsRelErrors_apply (A : AccumTT d n) {m : ℕ} (Y : BatchTensor n m) (j : Fin m) :
    obsRelErrors A Y j =
      Matrix.frobeniusNorm (fun i ↦ Y i j - A.projectApprox Y i j) /
        Matrix.frobeniusNorm (fun i ↦ Y i j) := by rfl

/-- Every per-observation relative error is non-negative. -/
theorem obsRelErrors_nonneg (A : AccumTT d n) {m : ℕ} (Y : BatchTensor n m) (j : Fin m) :
    0 ≤ obsRelErrors A Y j := by
  rw [obsRelErrors_apply]
  exact div_nonneg (Matrix.frobeniusNorm_nonneg _) (Matrix.frobeniusNorm_nonneg _)

/-- Arithmetic mean `(∑ j, obsRelErrors A Y j) / m` of the per-observation relative errors. -/
noncomputable def meanObsRelError (A : AccumTT d n) {m : ℕ} (Y : BatchTensor n m) : ℝ :=
  (∑ j : Fin m, obsRelErrors A Y j) / (m : ℝ)

/-- Definitional formula for `meanObsRelError`. -/
theorem meanObsRelError_def (A : AccumTT d n) {m : ℕ} (Y : BatchTensor n m) :
    meanObsRelError A Y = (∑ j : Fin m, obsRelErrors A Y j) / (m : ℝ) := by rfl

/-- Batch relative projection error `‖Y - A.projectApprox Y‖_F / ‖Y‖_F`. -/
noncomputable def batchRelError (A : AccumTT d n) {m : ℕ} (Y : BatchTensor n m) : ℝ :=
  batchFrobNorm (Y - A.projectApprox Y) / batchFrobNorm Y

/-- Definitional formula for `batchRelError`. -/
theorem batchRelError_def (A : AccumTT d n) {m : ℕ} (Y : BatchTensor n m) :
    batchRelError A Y = batchFrobNorm (Y - A.projectApprox Y) / batchFrobNorm Y := by rfl

/-- The batch relative error equals the square root of the ratio of summed squared per-observation
projection errors to summed squared per-observation Frobenius norms. -/
theorem batchRelError_eq_sqrt_sum (A : AccumTT d n) {m : ℕ} (Y : BatchTensor n m) :
    batchRelError A Y =
      Real.sqrt
        ((∑ j : Fin m, Matrix.frobeniusNorm (fun i ↦ Y i j - A.projectApprox Y i j) ^ 2) /
          (∑ j : Fin m, Matrix.frobeniusNorm (fun i ↦ Y i j) ^ 2)) := by
  have hnum : ∑ j : Fin m, Matrix.frobeniusNorm (fun i ↦ Y i j - A.projectApprox Y i j) ^ 2 =
      batchFrobNorm (Y - A.projectApprox Y) ^ 2 := by
    rw [batchFrobNorm_sq_eq_sum_obs]
    rfl
  rw [batchRelError_def, hnum, ← batchFrobNorm_sq_eq_sum_obs Y, Real.sqrt_div (sq_nonneg _),
    Real.sqrt_sq (batchFrobNorm_nonneg _), Real.sqrt_sq (batchFrobNorm_nonneg _)]

/-- Finset of selected observation indices `{j | epsDes < obsRelErrors A Y j}`. -/
noncomputable def selectedSet (A : AccumTT d n) {m : ℕ} (Y : BatchTensor n m) (epsDes : ℝ) :
    Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun j ↦ epsDes < obsRelErrors A Y j

/-- Finset of discarded observation indices `{j | obsRelErrors A Y j ≤ epsDes}`. -/
noncomputable def discardedSet (A : AccumTT d n) {m : ℕ} (Y : BatchTensor n m) (epsDes : ℝ) :
    Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun j ↦ obsRelErrors A Y j ≤ epsDes

@[simp]
theorem mem_selectedSet_iff (A : AccumTT d n) {m : ℕ} (Y : BatchTensor n m) (epsDes : ℝ)
    (j : Fin m) : j ∈ selectedSet A Y epsDes ↔ epsDes < obsRelErrors A Y j := by
  classical
  simp [selectedSet]

@[simp]
theorem mem_discardedSet_iff (A : AccumTT d n) {m : ℕ} (Y : BatchTensor n m) (epsDes : ℝ)
    (j : Fin m) : j ∈ discardedSet A Y epsDes ↔ obsRelErrors A Y j ≤ epsDes := by
  classical
  simp [discardedSet]

/-- Disjointness of `selectedSet` and `discardedSet`. -/
theorem disjoint_selectedSet_discardedSet (A : AccumTT d n) {m : ℕ} (Y : BatchTensor n m)
    (epsDes : ℝ) :
    Disjoint (selectedSet A Y epsDes) (discardedSet A Y epsDes) := by
  rw [Finset.disjoint_left]
  intro j h1 h2
  rw [mem_selectedSet_iff] at h1
  rw [mem_discardedSet_iff] at h2
  linarith

/-- Union of `selectedSet` and `discardedSet` covers `Finset.univ`. -/
theorem selectedSet_union_discardedSet (A : AccumTT d n) {m : ℕ} (Y : BatchTensor n m)
    (epsDes : ℝ) :
    selectedSet A Y epsDes ∪ discardedSet A Y epsDes = Finset.univ := by
  ext j
  simp only [Finset.mem_union, mem_selectedSet_iff, mem_discardedSet_iff, Finset.mem_univ,
    iff_true]
  exact lt_or_ge epsDes (obsRelErrors A Y j)

/-- Sub-batch restricted to a finset `S : Finset (Fin m)` of observation indices, ordered
canonically via `Finset.orderIsoOfFin`. -/
def subselectBatch {m : ℕ} (Y : BatchTensor n m) (S : Finset (Fin m)) :
    BatchTensor n S.card :=
  fun i j ↦ Y i (S.orderIsoOfFin rfl j)

/-- Definitional formula for `subselectBatch`. -/
theorem subselectBatch_def {m : ℕ} (Y : BatchTensor n m) (S : Finset (Fin m)) :
    subselectBatch Y S = fun i j ↦ Y i (S.orderIsoOfFin rfl j) := by rfl

@[simp, grind =]
theorem subselectBatch_apply {m : ℕ} (Y : BatchTensor n m) (S : Finset (Fin m))
    (i : SpatialIdx n) (j : Fin S.card) :
    subselectBatch Y S i j = Y i (S.orderIsoOfFin rfl j) := by rfl

/-- Squared Frobenius norm of `subselectBatch Y S` equals the sum of squared observation
`Matrix.frobeniusNorm`s over `S`. -/
theorem batchFrobNorm_sq_subselectBatch {m : ℕ} (Y : BatchTensor n m) (S : Finset (Fin m)) :
    batchFrobNorm (subselectBatch Y S) ^ 2 =
      ∑ j ∈ S, Matrix.frobeniusNorm (fun i ↦ Y i j) ^ 2 := by
  rw [batchFrobNorm_sq_eq_sum_obs]
  let e : Fin S.card ≃ S := (S.orderIsoOfFin rfl).toEquiv
  let f : Fin m → ℝ := fun j ↦ Matrix.frobeniusNorm (fun i ↦ Y i j) ^ 2
  calc ∑ j : Fin S.card, Matrix.frobeniusNorm (fun i ↦ subselectBatch Y S i j) ^ 2
      = ∑ s : S, f s.1 := e.sum_comp (fun s : S ↦ f s.1)
    _ = ∑ j ∈ S, f j := Finset.sum_coe_sort S f

/-- Exact Pythagorean partition of `‖Y‖_F^2` into selected and discarded observation subsets. -/
theorem batchFrobNorm_sq_partition (A : AccumTT d n) {m : ℕ} (Y : BatchTensor n m) (epsDes : ℝ) :
    batchFrobNorm Y ^ 2 =
      batchFrobNorm (subselectBatch Y (selectedSet A Y epsDes)) ^ 2 +
        batchFrobNorm (subselectBatch Y (discardedSet A Y epsDes)) ^ 2 := by
  rw [batchFrobNorm_sq_eq_sum_obs, batchFrobNorm_sq_subselectBatch,
    batchFrobNorm_sq_subselectBatch,
    ← Finset.sum_union (disjoint_selectedSet_discardedSet A Y epsDes),
    selectedSet_union_discardedSet A Y epsDes]

/-- Whenever `0 ≤ epsDes` and `epsDes < meanObsRelError A Y`, the selected sub-batch
`subselectBatch Y (selectedSet A Y epsDes)` is strictly nonzero (so its Frobenius norm is strictly
positive and `relaxedTol` does not divide by zero). -/
theorem subselectBatch_ne_zero_of_lt_meanObsRelError (A : AccumTT d n) {m : ℕ}
    (Y : BatchTensor n m) {epsDes : ℝ} (hepsDes : 0 ≤ epsDes)
    (hlt : epsDes < meanObsRelError A Y) :
    subselectBatch Y (selectedSet A Y epsDes) ≠ 0 := by
  have hm_ne : m ≠ 0 := by
    rintro rfl
    rw [meanObsRelError_def, Nat.cast_zero, div_zero] at hlt
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm_ne)
  have hex : ∃ j : Fin m, epsDes < obsRelErrors A Y j := by
    by_contra hnone
    push Not at hnone
    have hsum : ∑ j : Fin m, obsRelErrors A Y j ≤ (m : ℝ) * epsDes := by
      calc ∑ j : Fin m, obsRelErrors A Y j
          ≤ ∑ _j : Fin m, epsDes := Finset.sum_le_sum fun j _ ↦ hnone j
        _ = (m : ℝ) * epsDes := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hle : meanObsRelError A Y ≤ epsDes := by
      rw [meanObsRelError_def, div_le_iff₀ hm_pos]
      linarith
    linarith
  rcases hex with ⟨j, hj⟩
  have hmem : j ∈ selectedSet A Y epsDes := (mem_selectedSet_iff A Y epsDes j).mpr hj
  have hy_ne : (fun i ↦ Y i j) ≠ 0 := by
    intro hy0
    rw [obsRelErrors_apply, hy0, Matrix.frobeniusNorm_zero, div_zero] at hj
    linarith
  have hy_pos : 0 < Matrix.frobeniusNorm (fun i ↦ Y i j) ^ 2 :=
    sq_pos_of_pos (frobeniusNorm_pos_of_ne_zero hy_ne)
  have hsq_pos : 0 < batchFrobNorm (subselectBatch Y (selectedSet A Y epsDes)) ^ 2 := by
    rw [batchFrobNorm_sq_subselectBatch]
    exact lt_of_lt_of_le hy_pos
      (Finset.single_le_sum (f := fun s ↦ Matrix.frobeniusNorm (fun i ↦ Y i s) ^ 2)
        (fun s _ ↦ sq_nonneg _) hmem)
  intro hD0
  rw [hD0, batchFrobNorm_zero, zero_pow two_ne_zero] at hsq_pos
  exact lt_irrefl 0 hsq_pos

/-- Relaxed relative error tolerance `ε_upd` for the selected sub-batch `D`:
`√(((epsDes * ‖Y‖_F)^2 - ‖DC - A.projectApprox DC‖_F^2) / ‖D‖_F^2)`. -/
noncomputable def relaxedTol (A : AccumTT d n) {m : ℕ} (Y : BatchTensor n m) (epsDes : ℝ) : ℝ :=
  let D := subselectBatch Y (selectedSet A Y epsDes)
  let DC := subselectBatch Y (discardedSet A Y epsDes)
  Real.sqrt (((epsDes * batchFrobNorm Y) ^ 2 -
      batchFrobNorm (DC - A.projectApprox DC) ^ 2) / batchFrobNorm D ^ 2)

/-- Definitional formula for `relaxedTol`. -/
theorem relaxedTol_def (A : AccumTT d n) {m : ℕ} (Y : BatchTensor n m) (epsDes : ℝ) :
    relaxedTol A Y epsDes =
      let D := subselectBatch Y (selectedSet A Y epsDes)
      let DC := subselectBatch Y (discardedSet A Y epsDes)
      Real.sqrt (((epsDes * batchFrobNorm Y) ^ 2 -
          batchFrobNorm (DC - A.projectApprox DC) ^ 2) / batchFrobNorm D ^ 2) := by rfl

/-- Non-negativity of `relaxedTol`. -/
theorem relaxedTol_nonneg (A : AccumTT d n) {m : ℕ} (Y : BatchTensor n m) (epsDes : ℝ) :
    0 ≤ relaxedTol A Y epsDes := by
  rw [relaxedTol_def]
  exact Real.sqrt_nonneg _

/-- The numerator `(epsDes * ‖Y‖_F)^2 - ‖DC - A.projectApprox DC‖_F^2` inside `relaxedTol` is
always non-negative. -/
theorem relaxedTol_radicand_nonneg (A : AccumTT d n) {m : ℕ} (Y : BatchTensor n m)
    (epsDes : ℝ) :
    let DC := subselectBatch Y (discardedSet A Y epsDes)
    0 ≤ (epsDes * batchFrobNorm Y) ^ 2 - batchFrobNorm (DC - A.projectApprox DC) ^ 2 := by
  intro DC
  let SC := discardedSet A Y epsDes
  let D := subselectBatch Y (selectedSet A Y epsDes)
  have hproj_col : ∀ (j : Fin SC.card) (i : SpatialIdx n),
      A.projectApprox DC i j = A.projectApprox Y i (SC.orderIsoOfFin rfl j) := by
    intro j i
    rw [AccumTT.projectApprox_apply, AccumTT.projectApprox_apply]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [AccumTT.projectLatent_apply, AccumTT.projectLatent_apply]
    rfl
  have hDC_le : batchFrobNorm (DC - A.projectApprox DC) ^ 2 ≤
      epsDes ^ 2 * batchFrobNorm DC ^ 2 := by
    rw [batchFrobNorm_sq_eq_sum_obs, batchFrobNorm_sq_eq_sum_obs, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    let idx := SC.orderIsoOfFin rfl j
    have hrel : obsRelErrors A Y idx.1 ≤ epsDes :=
      (mem_discardedSet_iff A Y epsDes idx.1).mp idx.2
    have herr_eq :
        Matrix.frobeniusNorm (fun i ↦ (DC - A.projectApprox DC) i j) =
          Matrix.frobeniusNorm (fun i ↦ Y i idx.1 - A.projectApprox Y i idx.1) := by
      congr 1; funext i
      change DC i j - A.projectApprox DC i j = Y i idx.1 - A.projectApprox Y i idx.1
      rw [hproj_col j i]; rfl
    have hobs_eq :
        Matrix.frobeniusNorm (fun i ↦ DC i j) = Matrix.frobeniusNorm (fun i ↦ Y i idx.1) := rfl
    rw [herr_eq, hobs_eq]
    by_cases hy0 : (fun i ↦ Y i idx.1) = 0
    · have hproj0 : (fun i ↦ A.projectApprox Y i idx.1) = 0 := by
        funext i
        rw [AccumTT.projectApprox_apply, Pi.zero_apply]
        refine Finset.sum_eq_zero fun α _ ↦ ?_
        rw [AccumTT.projectLatent_apply]
        have hsum0 : ∑ k : SpatialIdx n, A.fullSpatialBasis k α * Y k idx.1 = 0 := by
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          have hk : Y k idx.1 = 0 := congrFun hy0 k
          rw [hk, mul_zero]
        rw [hsum0, mul_zero]
      have hdiff0 : (fun i ↦ Y i idx.1 - A.projectApprox Y i idx.1) = 0 := by
        funext i
        change Y i idx.1 - A.projectApprox Y i idx.1 = 0
        rw [congrFun hy0 i, congrFun hproj0 i, sub_self]
      rw [hdiff0, hy0, Matrix.frobeniusNorm_zero, zero_pow two_ne_zero, mul_zero]
    · have hypos : 0 < Matrix.frobeniusNorm (fun i ↦ Y i idx.1) :=
        frobeniusNorm_pos_of_ne_zero hy0
      rw [obsRelErrors_apply] at hrel
      have hmul : Matrix.frobeniusNorm (fun i ↦ Y i idx.1 - A.projectApprox Y i idx.1) ≤
          epsDes * Matrix.frobeniusNorm (fun i ↦ Y i idx.1) :=
        (div_le_iff₀ hypos).mp hrel
      have hsq := pow_le_pow_left₀ (Matrix.frobeniusNorm_nonneg _) hmul 2
      rwa [mul_pow] at hsq
  have hpart := batchFrobNorm_sq_partition A Y epsDes
  have hDC_le_Y : batchFrobNorm DC ^ 2 ≤ batchFrobNorm Y ^ 2 := by
    linarith [sq_nonneg (batchFrobNorm D)]
  have hmul_le : epsDes ^ 2 * batchFrobNorm DC ^ 2 ≤ (epsDes * batchFrobNorm Y) ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left hDC_le_Y (sq_nonneg epsDes)
  linarith

/-- Edge-case consistency of `relaxedTol`: when every observation in a nonzero batch `Y ≠ 0` is
selected (`∀ j, epsDes < obsRelErrors A Y j`) and `0 ≤ epsDes`, `relaxedTol A Y epsDes = epsDes`. -/
theorem relaxedTol_eq_of_all_selected (A : AccumTT d n) {m : ℕ} {Y : BatchTensor n m}
    (hY : Y ≠ 0) {epsDes : ℝ} (hepsDes : 0 ≤ epsDes)
    (hall : ∀ j : Fin m, epsDes < obsRelErrors A Y j) :
    relaxedTol A Y epsDes = epsDes := by
  have hsel : selectedSet A Y epsDes = Finset.univ := by
    ext j
    simp only [mem_selectedSet_iff, Finset.mem_univ, iff_true]
    exact hall j
  have hdis : discardedSet A Y epsDes = ∅ := by
    ext j
    simp only [mem_discardedSet_iff, Finset.notMem_empty, iff_false, not_le]
    exact hall j
  have hD_sq : batchFrobNorm (subselectBatch Y (selectedSet A Y epsDes)) ^ 2 =
      batchFrobNorm Y ^ 2 := by
    rw [batchFrobNorm_sq_subselectBatch, hsel, batchFrobNorm_sq_eq_sum_obs]
  have hDC_sq :
      batchFrobNorm (subselectBatch Y (discardedSet A Y epsDes) -
        A.projectApprox (subselectBatch Y (discardedSet A Y epsDes))) ^ 2 = 0 := by
    rw [batchFrobNorm_sq_eq_sum_obs]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    exfalso
    have hcard : (discardedSet A Y epsDes).card = 0 := by rw [hdis]; rfl
    exact Fin.elim0 (Fin.cast hcard j)
  have hYsq : batchFrobNorm Y ^ 2 ≠ 0 := pow_ne_zero 2 (batchFrobNorm_pos_of_ne_zero hY).ne'
  rw [relaxedTol_def]
  dsimp only
  rw [hD_sq, hDC_sq, sub_zero, mul_pow, mul_div_cancel_right₀ _ hYsq, Real.sqrt_sq hepsDes]

/-- Exact Frobenius squared-error budget identity for `relaxedTol`: whenever the selected sub-batch
`D` is nonzero,
`(relaxedTol A Y epsDes * ‖D‖_F)^2 + ‖DC - A.projectApprox DC‖_F^2 = (epsDes * ‖Y‖_F)^2`. -/
theorem relaxedTol_sq_budget (A : AccumTT d n) {m : ℕ} (Y : BatchTensor n m) (epsDes : ℝ)
    (hD_ne : subselectBatch Y (selectedSet A Y epsDes) ≠ 0) :
    (relaxedTol A Y epsDes * batchFrobNorm (subselectBatch Y (selectedSet A Y epsDes))) ^ 2 +
        batchFrobNorm (subselectBatch Y (discardedSet A Y epsDes) -
          A.projectApprox (subselectBatch Y (discardedSet A Y epsDes))) ^ 2 =
      (epsDes * batchFrobNorm Y) ^ 2 := by
  have hnum_nonneg := relaxedTol_radicand_nonneg A Y epsDes
  have hDsq : batchFrobNorm (subselectBatch Y (selectedSet A Y epsDes)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (batchFrobNorm_pos_of_ne_zero hD_ne).ne'
  rw [relaxedTol_def]
  dsimp only
  rw [mul_pow, Real.sq_sqrt (div_nonneg hnum_nonneg (sq_nonneg _)),
    div_mul_cancel₀ _ hDsq, sub_add_cancel]

/-- Count-based approximation `(epsDes * m - meanDC * |DC|) / |D|` of `relaxedTol` when batch
observations have comparable norms. -/
noncomputable def relaxedTolApprox (A : AccumTT d n) {m : ℕ} (Y : BatchTensor n m) (epsDes : ℝ) :
    ℝ :=
  let S := selectedSet A Y epsDes
  let SC := discardedSet A Y epsDes
  let meanDC := (∑ j ∈ SC, obsRelErrors A Y j) / (SC.card : ℝ)
  (epsDes * (m : ℝ) - meanDC * (SC.card : ℝ)) / (S.card : ℝ)

/-- Definitional formula for `relaxedTolApprox`. -/
theorem relaxedTolApprox_def (A : AccumTT d n) {m : ℕ} (Y : BatchTensor n m) (epsDes : ℝ) :
    relaxedTolApprox A Y epsDes =
      let S := selectedSet A Y epsDes
      let SC := discardedSet A Y epsDes
      let meanDC := (∑ j ∈ SC, obsRelErrors A Y j) / (SC.card : ℝ)
      (epsDes * (m : ℝ) - meanDC * (SC.card : ℝ)) / (S.card : ℝ) := by rfl

/-- Edge-case consistency of `relaxedTolApprox`: when `m ≠ 0` and every observation is selected,
`relaxedTolApprox A Y epsDes = epsDes`. -/
theorem relaxedTolApprox_eq_of_all_selected (A : AccumTT d n) {m : ℕ} (hm : m ≠ 0)
    (Y : BatchTensor n m) (epsDes : ℝ) (hall : ∀ j : Fin m, epsDes < obsRelErrors A Y j) :
    relaxedTolApprox A Y epsDes = epsDes := by
  have hsel : (selectedSet A Y epsDes).card = m := by
    have hs : selectedSet A Y epsDes = Finset.univ := by
      ext j
      simp only [mem_selectedSet_iff, Finset.mem_univ, iff_true]
      exact hall j
    rw [hs, Finset.card_univ, Fintype.card_fin]
  have hdis : (discardedSet A Y epsDes).card = 0 := by
    have hd : discardedSet A Y epsDes = ∅ := by
      ext j
      simp only [mem_discardedSet_iff, Finset.notMem_empty, iff_false, not_le]
      exact hall j
    rw [hd]; rfl
  have hm_cast : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  rw [relaxedTolApprox_def]
  dsimp only
  rw [hsel, hdis, Nat.cast_zero, mul_zero, sub_zero, mul_div_cancel_right₀ _ hm_cast]

/-- Skip-update accuracy guarantee: if the existing spatial cores of `A` already satisfy
`‖Y - A.projectApprox Y‖_F ≤ epsDes * ‖Y‖_F`, then `A.appendProjected Y` leaves all TT-ranks and
previously compressed observations unchanged while achieving `‖Y - Yhat‖_F ≤ epsDes * ‖Y‖_F`. -/
theorem ttIce_skip_update_exact (A : AccumTT d n) {m : ℕ} (Y : BatchTensor n m) {epsDes : ℝ}
    (hskip : batchFrobNorm (Y - A.projectApprox Y) ≤ epsDes * batchFrobNorm Y) :
    (A.appendProjected Y).rank = A.rank ∧
      (A.appendProjected Y).extractCols (Fin.castAdd m) = A.evalBatch ∧
      batchFrobNorm (Y - (A.appendProjected Y).extractCols (Fin.natAdd A.numObs)) ≤
        epsDes * batchFrobNorm Y := by
  refine ⟨rfl, A.appendProjected_extractOld Y, ?_⟩
  rw [A.appendProjected_extractNew Y]
  exact hskip

/-- Ratio-threshold skip-update guarantee: whenever `batchRelError A Y ≤ epsDes` (holding even for
`Y = 0`), `A.appendProjected Y` preserves all TT-ranks and prior observations while satisfying
`‖Y - Yhat‖_F ≤ epsDes * ‖Y‖_F`. -/
theorem ttIce_skip_update_of_batchRelError_le (A : AccumTT d n) {m : ℕ} (Y : BatchTensor n m)
    {epsDes : ℝ} (hrel : batchRelError A Y ≤ epsDes) :
    (A.appendProjected Y).rank = A.rank ∧
      (A.appendProjected Y).extractCols (Fin.castAdd m) = A.evalBatch ∧
      batchFrobNorm (Y - (A.appendProjected Y).extractCols (Fin.natAdd A.numObs)) ≤
        epsDes * batchFrobNorm Y := by
  refine ttIce_skip_update_exact A Y ?_
  by_cases hY : Y = 0
  · subst hY
    have hproj0 : A.projectApprox (0 : BatchTensor n m) = 0 := by
      funext i j
      rw [AccumTT.projectApprox_apply, Pi.zero_apply]
      refine Finset.sum_eq_zero fun α _ ↦ ?_
      rw [AccumTT.projectLatent_apply]
      simp
    rw [hproj0, sub_self, batchFrobNorm_zero, mul_zero]
  · rw [batchRelError_def] at hrel
    exact (div_le_iff₀ (batchFrobNorm_pos_of_ne_zero hY)).mp hrel

/-- Sharp rank-invariance corollary under `uniformTolerance`: whenever `0 ≤ epsDes` and
`batchRelError A Y ≤ epsDes / √d`, running `ttIceUpdate` with `uniformTolerance Y epsDes` adds zero
singular vectors across all `d` modes and leaves all TT-ranks unchanged. -/
theorem ttIceUpdate_rank_eq_of_batchRelError_le_div_sqrt (A : AccumTT d n) {m : ℕ}
    (Y : BatchTensor n m) {epsDes : ℝ} (hepsDes : 0 ≤ epsDes)
    (hrel : batchRelError A Y ≤ epsDes / Real.sqrt (d : ℝ)) :
    (ttIceUpdate A Y (uniformTolerance Y epsDes) (uniformTolerance_nonneg Y hepsDes)).rank =
      A.rank := by
  refine ttIceUpdate_rank_eq_of_proj_error_le A Y (uniformTolerance Y epsDes)
    (uniformTolerance_nonneg Y hepsDes) fun p ↦ ?_
  rw [uniformTolerance_apply]
  by_cases hY : Y = 0
  · subst hY
    have hproj0 : A.projectApprox (0 : BatchTensor n m) = 0 := by
      funext i j
      rw [AccumTT.projectApprox_apply, Pi.zero_apply]
      refine Finset.sum_eq_zero fun α _ ↦ ?_
      rw [AccumTT.projectLatent_apply]
      simp
    rw [hproj0, sub_self, batchFrobNorm_zero, mul_zero, zero_div]
  · rw [batchRelError_def] at hrel
    have hmul := (div_le_iff₀ (batchFrobNorm_pos_of_ne_zero hY)).mp hrel
    rwa [div_mul_eq_mul_div] at hmul

end HeuristicMetrics

end Papers.arxiv_2211_12487
