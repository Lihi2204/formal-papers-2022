module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifei Wang, Peng Chen, Mert Pilanci, Wuchen
   Li, "Optimal Neural Network Approximation of Wasserstein Gradient Direction via Convex
   Optimization", arXiv:2205.13098 (v1), https://arxiv.org/abs/2205.13098. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_13098.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2205_13098.RelaxedDualAndBidual

/-!
# Primal-to-Bidual Matrix Map and Counterexamples (`arXiv:2205.13098v1`)

Explicit lifting `(cvx_nn:p)` → `(cvx_nn:bidual)` (, `arxiv.tex:602-611`),
optimal objective bounds, and compiling counterexamples for the four source discrepancies
recorded in `Papers/arxiv_2205_13098/README.md` (`## Formalization Notes`).

## Main declarations

- `bidualLiftVec`, `neuronArrangement`, `mappedBidualPos`, `mappedBidualNeg`,
  `mappedBidualPosStrict`, `mappedBidualNegStrict`, `IsRelaxedBidualOptimal`;
- `thm_map_right`, `thm_map_strict`, `thm_map_optimal_bound_right`,
  `thm_map_optimal_bound_strict`;
- `erratum_prop_dual_relax_counterexample`, `erratum_prop_bidual_slater_counterexample`,
  `erratum_thm_map_counterexample`, `erratum_app_reg_upper_threshold_counterexample`.

## Source correspondence

- , `(607-611)` (`arxiv.tex:602-627, 1140-1199`)
- Counterexamples for `\ref{prop:dual_relax}`, `\ref{prop:bidual}`, `\ref{thm:map}`, and
  `\ref{app:reg}` (`arxiv.tex:504-549, 602-611, 920-932`)

## Formalization notes

See `Papers/arxiv_2205_13098/README.md` (`## Formalization Notes`). Under the original paper
conventions `ψ''(0) = 0` (`squaredReluSecondDerivLeft`) and `arrangementFinset X`,
`erratum_thm_map_counterexample` proves that `\ref{thm:map}` and `(607-611)` fail on hyperplane
boundary points; `thm_map_right` and `thm_map_strict` provide both sharp repairs.
-/

public section

namespace Papers.arxiv_2205_13098

open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### Rank-1 Lifting, Arrangements, and Primal-to-Bidual Maps -/

section PrimalToBidualDefs

/-- Rank-1 homogenized Gram lifting `S(w) = (w, 1)(w, 1)ᵀ` of `w : EuclideanSpace ℝ (Fin d)`. -/
def bidualLiftVec {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℝ := Optimization.homogenizeGram w.ofLp

lemma bidualLiftVec_def {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) :
    bidualLiftVec w = Optimization.homogenizeGram w.ofLp := by rfl

@[simp, grind =]
lemma bidualLiftVec_apply {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) (a b : Fin d ⊕ Unit) :
    bidualLiftVec w a b =
      Optimization.homogenizeVec w.ofLp a * Optimization.homogenizeVec w.ofLp b := by rfl

lemma isSymm_bidualLiftVec {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) : (bidualLiftVec w).IsSymm :=
  Optimization.isSymm_homogenizeGram w.ofLp

lemma posSemidef_bidualLiftVec {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) :
    (bidualLiftVec w).PosSemidef := Optimization.posSemidef_homogenizeGram w.ofLp

@[grind =]
lemma bidualLiftVec_corner {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) (u v : Unit) :
    bidualLiftVec w (Sum.inr u) (Sum.inr v) = 1 := Optimization.homogenizeGram_corner w.ofLp u v

lemma strictSignDiag_mem_strictArrangementFinset {d N : ℕ}
    (X : Matrix (Fin N) (Fin d) ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    strictSignDiag X w.ofLp ∈ strictArrangementFinset X :=
  mem_strictArrangementFinset_iff.mpr (isStrictSignDiag_iff.mpr ⟨w.ofLp, rfl⟩)

section MappedBidualSums

/-- Arrangement selection sending `w = 0` to `signDiag X (e_0)` (`0 < d`) and nonzero `w` to
`signDiag X w`. -/
noncomputable def neuronArrangement {d N : ℕ} (hd : 0 < d)
    (X : Matrix (Fin N) (Fin d) ℝ) (w : EuclideanSpace ℝ (Fin d)) : Matrix (Fin N) (Fin N) ℝ := by
  classical
  exact if w = 0 then signDiag X (Pi.single ⟨0, hd⟩ 1) else signDiag X w.ofLp

lemma neuronArrangement_zero {d N : ℕ} (hd : 0 < d)
    (X : Matrix (Fin N) (Fin d) ℝ) :
    neuronArrangement hd X 0 = signDiag X (Pi.single ⟨0, hd⟩ 1) := by simp [neuronArrangement]

lemma neuronArrangement_of_ne_zero {d N : ℕ} (hd : 0 < d)
    (X : Matrix (Fin N) (Fin d) ℝ) {w : EuclideanSpace ℝ (Fin d)} (hw : w ≠ 0) :
    neuronArrangement hd X w = signDiag X w.ofLp := by simp [neuronArrangement, hw]

lemma neuronArrangement_mem_arrangementFinset {d N : ℕ} (hd : 0 < d)
    (X : Matrix (Fin N) (Fin d) ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    neuronArrangement hd X w ∈ arrangementFinset X := by
  rw [mem_arrangementFinset_iff, isSignDiag_iff]
  by_cases hw : w = 0
  · refine ⟨Pi.single ⟨0, hd⟩ 1, fun h0 ↦ ?_, by rw [hw, neuronArrangement_zero]⟩
    have h1 := congrFun h0 ⟨0, hd⟩; simp at h1
  · exact ⟨w.ofLp, fun h0 ↦ hw (WithLp.ofLp_injective 2 (by simpa using h0)),
      neuronArrangement_of_ne_zero hd X hw⟩

/-- Positive bidual matrix `S^{(D, +)}` mapped from `(W, α)` over `arrangementFinset X`. -/
noncomputable def mappedBidualPos {d N m : ℕ} (hd : 0 < d)
    (X : Matrix (Fin N) (Fin d) ℝ) (W : Fin m → EuclideanSpace ℝ (Fin d)) (α : Fin m → ℝ)
    (D : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℝ :=
  ∑ i : Fin m, Set.indicator {D} (fun _ ↦ (max (α i) 0) • bidualLiftVec (W i))
    (neuronArrangement hd X (W i))

lemma mappedBidualPos_def {d N m : ℕ} (hd : 0 < d)
    (X : Matrix (Fin N) (Fin d) ℝ) (W : Fin m → EuclideanSpace ℝ (Fin d)) (α : Fin m → ℝ)
    (D : Matrix (Fin N) (Fin N) ℝ) : mappedBidualPos hd X W α D = ∑ i : Fin m,
      Set.indicator {D} (fun _ ↦ (max (α i) 0) • bidualLiftVec (W i))
        (neuronArrangement hd X (W i)) := by rfl

/-- Negative bidual matrix `S^{(D, -)}` mapped from `(W, α)` over `arrangementFinset X`. -/
noncomputable def mappedBidualNeg {d N m : ℕ} (hd : 0 < d)
    (X : Matrix (Fin N) (Fin d) ℝ) (W : Fin m → EuclideanSpace ℝ (Fin d)) (α : Fin m → ℝ)
    (D : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℝ :=
  ∑ i : Fin m, Set.indicator {D} (fun _ ↦ (max (-α i) 0) • bidualLiftVec (W i))
    (neuronArrangement hd X (W i))

lemma mappedBidualNeg_def {d N m : ℕ} (hd : 0 < d)
    (X : Matrix (Fin N) (Fin d) ℝ) (W : Fin m → EuclideanSpace ℝ (Fin d)) (α : Fin m → ℝ)
    (D : Matrix (Fin N) (Fin N) ℝ) : mappedBidualNeg hd X W α D = ∑ i : Fin m,
      Set.indicator {D} (fun _ ↦ (max (-α i) 0) • bidualLiftVec (W i))
        (neuronArrangement hd X (W i)) := by rfl

/-- Positive bidual matrix `S^{(D, +)}` mapped from `(W, α)` over `strictArrangementFinset X`. -/
noncomputable def mappedBidualPosStrict {d N m : ℕ}
    (X : Matrix (Fin N) (Fin d) ℝ) (W : Fin m → EuclideanSpace ℝ (Fin d)) (α : Fin m → ℝ)
    (D : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℝ :=
  ∑ i : Fin m, Set.indicator {D} (fun _ ↦ (max (α i) 0) • bidualLiftVec (W i))
    (strictSignDiag X (W i).ofLp)

lemma mappedBidualPosStrict_def {d N m : ℕ}
    (X : Matrix (Fin N) (Fin d) ℝ) (W : Fin m → EuclideanSpace ℝ (Fin d)) (α : Fin m → ℝ)
    (D : Matrix (Fin N) (Fin N) ℝ) : mappedBidualPosStrict X W α D = ∑ i : Fin m,
      Set.indicator {D} (fun _ ↦ (max (α i) 0) • bidualLiftVec (W i))
        (strictSignDiag X (W i).ofLp) := by rfl

/-- Negative bidual matrix `S^{(D, -)}` mapped from `(W, α)` over `strictArrangementFinset X`. -/
noncomputable def mappedBidualNegStrict {d N m : ℕ}
    (X : Matrix (Fin N) (Fin d) ℝ) (W : Fin m → EuclideanSpace ℝ (Fin d)) (α : Fin m → ℝ)
    (D : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℝ :=
  ∑ i : Fin m, Set.indicator {D} (fun _ ↦ (max (-α i) 0) • bidualLiftVec (W i))
    (strictSignDiag X (W i).ofLp)

lemma mappedBidualNegStrict_def {d N m : ℕ}
    (X : Matrix (Fin N) (Fin d) ℝ) (W : Fin m → EuclideanSpace ℝ (Fin d)) (α : Fin m → ℝ)
    (D : Matrix (Fin N) (Fin N) ℝ) : mappedBidualNegStrict X W α D = ∑ i : Fin m,
      Set.indicator {D} (fun _ ↦ (max (-α i) 0) • bidualLiftVec (W i))
        (strictSignDiag X (W i).ofLp) := by rfl

end MappedBidualSums

/-- Optimality predicate for the relaxed bi-dual SDP `(cvx_nn:bidual)`. -/
def IsRelaxedBidualOptimal {d N : ℕ}
    (S : Finset (Matrix (Fin N) (Fin N) ℝ)) (X Y : Matrix (Fin N) (Fin d) ℝ) (βTilde : ℝ)
    (Z : Matrix (Fin N) (Fin d) ℝ)
    (sPos sNeg : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℝ) : Prop :=
  IsRelaxedBidualFeasible S X Z sPos sNeg ∧ ∀ Z' sPos' sNeg',
    IsRelaxedBidualFeasible S X Z' sPos' sNeg' →
      relaxedBidualObj S Y Z βTilde sPos sNeg ≤ relaxedBidualObj S Y Z' βTilde sPos' sNeg'

lemma isRelaxedBidualOptimal_def {d N : ℕ}
    (S : Finset (Matrix (Fin N) (Fin N) ℝ)) (X Y : Matrix (Fin N) (Fin d) ℝ) (βTilde : ℝ)
    (Z : Matrix (Fin N) (Fin d) ℝ)
    (sPos sNeg : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℝ) :
    IsRelaxedBidualOptimal S X Y βTilde Z sPos sNeg = (IsRelaxedBidualFeasible S X Z sPos sNeg ∧
      ∀ Z' sPos' sNeg', IsRelaxedBidualFeasible S X Z' sPos' sNeg' →
        relaxedBidualObj S Y Z βTilde sPos sNeg ≤ relaxedBidualObj S Y Z' βTilde sPos' sNeg') := by
  rfl

@[simp, grind =]
lemma isRelaxedBidualOptimal_iff {d N : ℕ}
    {S : Finset (Matrix (Fin N) (Fin N) ℝ)} {X Y : Matrix (Fin N) (Fin d) ℝ} {βTilde : ℝ}
    {Z : Matrix (Fin N) (Fin d) ℝ}
    {sPos sNeg : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℝ} :
    IsRelaxedBidualOptimal S X Y βTilde Z sPos sNeg ↔ IsRelaxedBidualFeasible S X Z sPos sNeg ∧
      ∀ Z' sPos' sNeg', IsRelaxedBidualFeasible S X Z' sPos' sNeg' →
        relaxedBidualObj S Y Z βTilde sPos sNeg ≤
          relaxedBidualObj S Y Z' βTilde sPos' sNeg' := by rfl

end PrimalToBidualDefs

/-! ### Private Helper Identities for Primal-to-Bidual Lifting -/

section Helpers

private lemma posSemidef_sum {ι n : Type*} (s : Finset ι) (f : ι → Matrix n n ℝ)
    (hf : ∀ i ∈ s, (f i).PosSemidef) : (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.PosSemidef.zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]; exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma norm_sq_euclidean {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) :
    ‖w‖ ^ 2 = ∑ j : Fin d, (w.ofLp j) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun j _ ↦ by simp [sq_abs]

private lemma dotProduct_self_euclidean {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) :
    w.ofLp ⬝ᵥ w.ofLp = ‖w‖ ^ 2 := by
  rw [norm_sq_euclidean, dotProduct]; exact Finset.sum_congr rfl fun j _ ↦ (sq (w.ofLp j)).symm

private lemma symmTraceInner_bidualLiftVec_normBoundBlock {d : ℕ}
    (w : EuclideanSpace ℝ (Fin d)) :
    Matrix.symmTraceInner (bidualLiftVec w) (normBoundBlock d) = ‖w‖ ^ 2 - 1 := by
  have hmat : normBoundBlock d = Optimization.homogenizeQuadMatrix 1 0 (-1) := by
    ext (i | i) (j | j) <;> simp [normBoundBlock_def]
  rw [Matrix.symmTraceInner_comm, Matrix.symmTraceInner_def, hmat, bidualLiftVec_def,
    Optimization.trace_homogenizeQuadMatrix_mul_homogenizeGram, Matrix.one_mulVec,
    dotProduct_self_euclidean, zero_dotProduct, add_zero, sub_eq_add_neg]

private lemma symmTraceInner_bidualLiftVec_signBoundBlock {d N : ℕ}
    (D : Matrix (Fin N) (Fin N) ℝ) (X : Matrix (Fin N) (Fin d) ℝ) (n : Fin N)
    (w : EuclideanSpace ℝ (Fin d)) :
    Matrix.symmTraceInner (bidualLiftVec w) (signBoundBlock D X n) =
      2 * (1 - 2 * D n n) * ∑ j : Fin d, X n j * w.ofLp j := by
  classical
  have hmat : signBoundBlock D X n =
      Optimization.homogenizeQuadMatrix 0 ((2 * (1 - 2 * D n n)) • X n) 0 := by
    ext (i | i) (j | j) <;> simp [signBoundBlock_def] <;> ring
  rw [Matrix.symmTraceInner_comm, Matrix.symmTraceInner_def, hmat, bidualLiftVec_def,
    Optimization.trace_homogenizeQuadMatrix_mul_homogenizeGram, Matrix.zero_mulVec,
    dotProduct_zero, zero_add, add_zero, smul_dotProduct, smul_eq_mul, dotProduct]

private lemma symmTraceInner_bidualLiftVec_corner {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) :
    Matrix.symmTraceInner (bidualLiftVec w) (cornerMat d) = 1 := by
  simp [Matrix.symmTraceInner_def, Matrix.trace, Matrix.mul_apply, Fintype.sum_sum_type,
    cornerMat_def]

private lemma symmTraceInner_homogBiasQuadMat_bidualLiftVec {d N : ℕ}
    (D : Matrix (Fin N) (Fin N) ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    Matrix.symmTraceInner (homogBiasQuadMat (d := d) D) (bidualLiftVec w) =
      2 * D.trace * ‖w‖ ^ 2 := by
  have hmat : homogBiasQuadMat (d := d) D =
      Optimization.homogenizeQuadMatrix (biasQuadMat (d := d) D) 0 0 := by
    ext (i | i) (j | j) <;> simp [homogBiasQuadMat_def]
  rw [Matrix.symmTraceInner_def, hmat, bidualLiftVec_def,
    Optimization.trace_homogenizeQuadMatrix_mul_homogenizeGram, biasQuadMat_def,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
    dotProduct_self_euclidean, zero_dotProduct, add_zero, add_zero]

private lemma symmTraceInner_bidualLiftVec_homogDualQuadMat {d N : ℕ}
    (D : Matrix (Fin N) (Fin N) ℝ) (X Lam : Matrix (Fin N) (Fin d) ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    Matrix.symmTraceInner (bidualLiftVec w) (homogDualQuadMat D X Lam) =
      w.ofLp ⬝ᵥ (dualQuadMat D X Lam *ᵥ w.ofLp) := by
  have hmat : homogDualQuadMat D X Lam =
      Optimization.homogenizeQuadMatrix (dualQuadMat D X Lam) 0 0 := by
    ext (i | i) (j | j) <;> simp [homogDualQuadMat_def]
  rw [Matrix.symmTraceInner_comm, Matrix.symmTraceInner_def, hmat, bidualLiftVec_def,
    Optimization.trace_homogenizeQuadMatrix_mul_homogenizeGram, zero_dotProduct, add_zero, add_zero]

private lemma dotProduct_homogenizeVec_eq_symmTraceInner {d : ℕ} (w : EuclideanSpace ℝ (Fin d))
    (M : Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℝ) :
    star (Optimization.homogenizeVec w.ofLp) ⬝ᵥ (M *ᵥ Optimization.homogenizeVec w.ofLp) =
      Matrix.symmTraceInner (bidualLiftVec w) M := by
  rw [Matrix.symmTraceInner_def, Matrix.trace]
  simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.diag_apply, Matrix.mul_apply,
    bidualLiftVec_apply, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring

private lemma adjointDualQuad_apply {d N : ℕ} (D : Matrix (Fin N) (Fin N) ℝ)
    (X : Matrix (Fin N) (Fin d) ℝ) (S : Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℝ)
    (n : Fin N) (j : Fin d) : adjointDualQuad D X S n j =
      -2 * ∑ k : Fin d, (D * X) n k * S (Sum.inl k) (Sum.inl j) := by
  simp [adjointDualQuad_def, Matrix.mul_apply, Matrix.toBlocks₁₁]

private lemma adjointDualQuad_smul {d N : ℕ} (D : Matrix (Fin N) (Fin N) ℝ)
    (X : Matrix (Fin N) (Fin d) ℝ) (r : ℝ) (S : Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℝ) :
    adjointDualQuad D X (r • S) = r • adjointDualQuad D X S := by
  ext n j; simp only [adjointDualQuad_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma adjointDualQuad_sum {d N ι : ℕ} (D : Matrix (Fin N) (Fin N) ℝ)
    (X : Matrix (Fin N) (Fin d) ℝ) (f : Fin ι → Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℝ) :
    adjointDualQuad D X (∑ i : Fin ι, f i) = ∑ i : Fin ι, adjointDualQuad D X (f i) := by
  ext n j; simp only [adjointDualQuad_apply, Matrix.sum_apply, Finset.mul_sum]; rw [Finset.sum_comm]

private lemma adjointDualQuad_neg_bidualLiftVec {d N : ℕ} {D : Matrix (Fin N) (Fin N) ℝ}
    (hD : ∀ n k : Fin N, n ≠ k → D n k = 0) (X : Matrix (Fin N) (Fin d) ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (n : Fin N) (j : Fin d) :
    adjointDualQuad D X (-bidualLiftVec w) n j =
      2 * D n n * w.ofLp j * ∑ k : Fin d, X n k * w.ofLp k := by
  have hDX : ∀ k : Fin d, (D * X) n k = D n n * X n k := fun k ↦ by
    rw [Matrix.mul_apply]; exact Finset.sum_eq_single n
      (fun b _ hb ↦ by rw [hD n b hb.symm, zero_mul]) (fun hn ↦ (hn (Finset.mem_univ n)).elim)
  rw [adjointDualQuad_apply]; simp only [Matrix.neg_apply, bidualLiftVec_apply,
    Optimization.homogenizeVec_inl, hDX, mul_neg, Finset.sum_neg_distrib, neg_mul, neg_neg,
    Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma max_sub_max_neg (a : ℝ) : max a 0 - max (-a) 0 = a := by
  rcases le_total a 0 with ha | ha <;> simp [ha]

private lemma max_add_max_neg (a : ℝ) : max a 0 + max (-a) 0 = |a| := by
  rcases le_total a 0 with ha | ha <;> simp [ha, abs_of_nonpos, abs_of_nonneg]

section CoreMap

private lemma thm_map_core {d N m : ℕ}
    (S : Finset (Matrix (Fin N) (Fin N) ℝ)) (ψ'' : ℝ → ℝ)
    (X Y : Matrix (Fin N) (Fin d) ℝ) (βTilde : ℝ) (Z : Matrix (Fin N) (Fin d) ℝ)
    (W : Fin m → EuclideanSpace ℝ (Fin d)) (α : Fin m → ℝ)
    (arr : Fin m → Matrix (Fin N) (Fin N) ℝ) (hfeas : IsPrimalSlackFeasible X Z W α)
    (hmem : ∀ i : Fin m, arr i ∈ S) (hdiag : ∀ i : Fin m, ∀ n k : Fin N, n ≠ k → arr i n k = 0)
    (hderiv : ∀ (i : Fin m) (n : Fin N), W i = 0 ∨
      2 * arr i n n * (∑ k : Fin d, X n k * (W i).ofLp k) =
        squaredReluDeriv (∑ k : Fin d, X n k * (W i).ofLp k))
    (hsgn : ∀ (i : Fin m) (n : Fin N),
      (1 - 2 * arr i n n) * (∑ j : Fin d, X n j * (W i).ofLp j) ≤ 0)
    (hsec : ∀ (i : Fin m) (n : Fin N),
      W i = 0 ∨ 2 * arr i n n = ψ'' (∑ j : Fin d, (W i).ofLp j * X n j)) :
    let sPos := fun D ↦
      ∑ i : Fin m, Set.indicator {D} (fun _ ↦ (max (α i) 0) • bidualLiftVec (W i)) (arr i)
    let sNeg := fun D ↦
      ∑ i : Fin m, Set.indicator {D} (fun _ ↦ (max (-α i) 0) • bidualLiftVec (W i)) (arr i)
    IsRelaxedBidualFeasible S X Z sPos sNeg ∧
      relaxedBidualObj S Y Z βTilde sPos sNeg = primalSlackObj ψ'' X Y βTilde Z W α := by
  classical
  have hind : ∀ (c : Fin m → ℝ) (D : Matrix (Fin N) (Fin N) ℝ),
      (∑ i : Fin m, Set.indicator {D} (fun _ ↦ c i • bidualLiftVec (W i)) (arr i)) =
        ∑ i : Fin m, if arr i = D then c i • bidualLiftVec (W i) else 0 := fun c D ↦
    Finset.sum_congr rfl fun i _ ↦ by simp [Set.indicator_apply, Set.mem_singleton_iff]
  dsimp only; simp_rw [hind]
  rw [isPrimalSlackFeasible_iff] at hfeas
  rcases hfeas with ⟨hZ, hW⟩
  let sPos := fun D ↦ ∑ i : Fin m, if arr i = D then max (α i) 0 • bidualLiftVec (W i) else 0
  let sNeg := fun D ↦ ∑ i : Fin m, if arr i = D then max (-α i) 0 • bidualLiftVec (W i) else 0
  have hsSub : ∀ D, sPos D - sNeg D =
      ∑ i : Fin m, if arr i = D then α i • bidualLiftVec (W i) else 0 := fun D ↦ by
    simp only [sPos, sNeg, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> [rw [← sub_smul, max_sub_max_neg]; simp]
  have hZeq : Z = ∑ D ∈ S, adjointDualQuad D X (sNeg D - sPos D) := by
    have hsum : ∑ D ∈ S, adjointDualQuad D X (sNeg D - sPos D) = ∑ D ∈ S, ∑ i : Fin m,
        if arr i = D then α i • adjointDualQuad D X (-bidualLiftVec (W i)) else 0 :=
      Finset.sum_congr rfl fun D _ ↦ by
        rw [← neg_sub, hsSub D, ← Finset.sum_neg_distrib, adjointDualQuad_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          split_ifs <;> [rw [← smul_neg, adjointDualQuad_smul]; (ext; simp [adjointDualQuad_apply])]
    rw [hsum, Finset.sum_comm]; ext n j; simp only [Matrix.sum_apply]; rw [hZ n j]; symm
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single (arr i) (fun D _ hD ↦ by simp [hD.symm])
      (fun hm ↦ (hm (hmem i)).elim), ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
      Matrix.smul_apply, smul_eq_mul, adjointDualQuad_neg_bidualLiftVec (hdiag i) X (W i) n j]
    rcases hderiv i n with hw0 | hd_eq <;> [simp [hw0]; (rw [← hd_eq]; ring)]
  have hPSD : ∀ (c : Fin m → ℝ), (∀ i, 0 ≤ c i) → ∀ D,
      (∑ i : Fin m, if arr i = D then c i • bidualLiftVec (W i) else 0).PosSemidef :=
    fun c hc D ↦ posSemidef_sum _ _ fun i _ ↦ by
      split_ifs <;> [exact (posSemidef_bidualLiftVec (W i)).smul (hc i);
        exact Matrix.PosSemidef.zero]
  have hCone : ∀ (c : Fin m → ℝ), (∀ i, 0 ≤ c i) → ∀ D k, Matrix.symmTraceInner
      (∑ i : Fin m, if arr i = D then c i • bidualLiftVec (W i) else 0)
      (trustRegionConstraintBlock D X k) ≤ 0 := fun c hc D k ↦ by
    rw [Matrix.symmTraceInner_sum_left]; refine Finset.sum_nonpos fun i _ ↦ ?_
    split_ifs with hD
    · rw [Matrix.symmTraceInner_smul_left]; refine mul_nonpos_of_nonneg_of_nonpos (hc i) ?_
      cases k with
      | none => rw [trustRegionConstraintBlock_none, symmTraceInner_bidualLiftVec_normBoundBlock]
                nlinarith [hW i, norm_nonneg (W i)]
      | some n =>
        rw [trustRegionConstraintBlock_some, symmTraceInner_bidualLiftVec_signBoundBlock, ← hD]
        nlinarith [hsgn i n]
    · simp
  refine ⟨isRelaxedBidualFeasible_iff.mpr ⟨hZeq, fun D _ ↦ ⟨hPSD _ (fun i ↦ le_max_right _ _) D,
    hPSD _ (fun i ↦ le_max_right _ _) D, hCone _ (fun i ↦ le_max_right _ _) D,
    hCone _ (fun i ↦ le_max_right _ _) D⟩⟩, ?_⟩
  have hB : (∑ D ∈ S, Matrix.symmTraceInner (homogBiasQuadMat (d := d) D) (sPos D - sNeg D)) =
      ∑ n : Fin N, ∑ i : Fin m, α i * ‖W i‖ ^ 2 * ψ'' (∑ j : Fin d, (W i).ofLp j * X n j) := by
    have h1 : (∑ D ∈ S, Matrix.symmTraceInner (homogBiasQuadMat (d := d) D) (sPos D - sNeg D)) =
        ∑ D ∈ S, ∑ i : Fin m, if arr i = D then α i * (2 * D.trace * ‖W i‖ ^ 2) else 0 :=
      Finset.sum_congr rfl fun D _ ↦ by
        rw [hsSub D, Matrix.symmTraceInner_sum_right]
        exact Finset.sum_congr rfl fun i _ ↦ by
          split_ifs <;> [rw [Matrix.symmTraceInner_smul_right,
            symmTraceInner_homogBiasQuadMat_bidualLiftVec]; simp]
    rw [h1, Finset.sum_comm]
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans Finset.sum_comm
    rw [Finset.sum_eq_single (arr i) (fun D _ hD ↦ ite_eq_right_iff.mpr fun h ↦ (hD h.symm).elim)
      (fun hm ↦ (hm (hmem i)).elim), ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), Matrix.trace]
    simp only [Matrix.diag_apply, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun n _ ↦ by
      rcases hsec i n with hw0 | hsec_eq <;> [simp [hw0]; (rw [← hsec_eq]; ring)]
  have hC : (∑ D ∈ S, Matrix.symmTraceInner (sPos D + sNeg D) (cornerMat d)) =
      ∑ i : Fin m, |α i| := by
    have h1 : (∑ D ∈ S, Matrix.symmTraceInner (sPos D + sNeg D) (cornerMat d)) =
        ∑ D ∈ S, ∑ i : Fin m, if arr i = D then |α i| else 0 :=
      Finset.sum_congr rfl fun D _ ↦ by
        simp only [sPos, sNeg, ← Finset.sum_add_distrib, Matrix.symmTraceInner_sum_left]
        exact Finset.sum_congr rfl fun i _ ↦ by
          split_ifs <;> [rw [← add_smul, max_add_max_neg, Matrix.symmTraceInner_smul_left,
            symmTraceInner_bidualLiftVec_corner, mul_one]; simp]
    rw [h1, Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single (arr i) (fun D _ hD ↦ ite_eq_right_iff.mpr fun h ↦ (hD h.symm).elim)
      (fun hm ↦ (hm (hmem i)).elim), ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
  change relaxedBidualObj S Y Z βTilde sPos sNeg = primalSlackObj ψ'' X Y βTilde Z W α
  rw [relaxedBidualObj_def, primalSlackObj_def, norm_add_sq_real Z Y, real_inner_comm Z Y, hB, hC]
  ring

end CoreMap
end Helpers

/-! ### Main Theorems: `thm:map`, Optimal Bounds, and Primal–Dual Recovery -/

section MapTheorems

/-- **Primal-to-bidual matrix map (`thm:map`) under right second derivative (`ψ''(0) = 2`) and
standard arrangement set `arrangementFinset X`**: when `0 < d`, any feasible `(Z, W, α)` of
`(cvx_nn:p)` maps to a feasible `(Z, mappedBidualPos, mappedBidualNeg)` of `(cvx_nn:bidual)` with
identical objective value. -/
theorem thm_map_right {d N m : ℕ}
    (hd : 0 < d) (X Y : Matrix (Fin N) (Fin d) ℝ) (βTilde : ℝ) (Z : Matrix (Fin N) (Fin d) ℝ)
    (W : Fin m → EuclideanSpace ℝ (Fin d)) (α : Fin m → ℝ) (hfeas : IsPrimalSlackFeasible X Z W α) :
    IsRelaxedBidualFeasible (arrangementFinset X) X Z
        (mappedBidualPos hd X W α) (mappedBidualNeg hd X W α) ∧
      relaxedBidualObj (arrangementFinset X) Y Z βTilde
          (mappedBidualPos hd X W α) (mappedBidualNeg hd X W α) =
        primalSlackObj squaredReluSecondDerivRight X Y βTilde Z W α := by
  classical
  refine thm_map_core (arrangementFinset X) squaredReluSecondDerivRight X Y βTilde Z W α
    (fun i ↦ neuronArrangement hd X (W i)) hfeas
    (fun i ↦ neuronArrangement_mem_arrangementFinset hd X (W i)) ?_ ?_ ?_ ?_
  · intro i n k hnk
    have hmem := neuronArrangement_mem_arrangementFinset hd X (W i)
    rw [mem_arrangementFinset_iff, isSignDiag_iff] at hmem
    rcases hmem with ⟨w, _, hw⟩; rw [hw, signDiag_apply_ne X w hnk]
  · intro i n; by_cases hw : W i = 0
    · exact Or.inl hw
    · right
      rw [neuronArrangement_of_ne_zero hd X hw, signDiag_apply_eq]
      change 2 * (if 0 ≤ ∑ k : Fin d, X n k * (W i).ofLp k then 1 else 0) * _ = _
      by_cases hs : 0 ≤ ∑ k : Fin d, X n k * (W i).ofLp k <;>
        [simp [hs]; simp [hs, squaredReluDeriv_of_nonpos (not_le.mp hs).le]]
  · intro i n; by_cases hw : W i = 0
    · simp [hw]
    · rw [neuronArrangement_of_ne_zero hd X hw, signDiag_apply_eq]
      change (1 - 2 * (if 0 ≤ ∑ j : Fin d, X n j * (W i).ofLp j then 1 else 0)) * _ ≤ 0
      by_cases hs : 0 ≤ ∑ j : Fin d, X n j * (W i).ofLp j
      · simp only [hs, ↓reduceIte]; nlinarith
      · simp only [hs, ↓reduceIte]; linarith [not_le.mp hs]
  · intro i n; by_cases hw : W i = 0
    · exact Or.inl hw
    · right
      have hcomm : (X *ᵥ (W i).ofLp) n = ∑ j : Fin d, (W i).ofLp j * X n j := by
        simp [Matrix.mulVec, dotProduct, mul_comm]
      rw [neuronArrangement_of_ne_zero hd X hw, signDiag_apply_eq, hcomm]
      by_cases hs : 0 ≤ ∑ j : Fin d, (W i).ofLp j * X n j <;>
        [simp [hs]; simp [hs, squaredReluSecondDerivRight_of_neg (not_le.mp hs)]]

/-- **Primal-to-bidual matrix map (`thm:map`) under left second derivative (`ψ''(0) = 0`) and
strict arrangement set `strictArrangementFinset X`**: unconditionally in `d`, any feasible
`(Z, W, α)` of `(cvx_nn:p)` maps to a feasible `(Z, mappedBidualPosStrict,
mappedBidualNegStrict)` of `(cvx_nn:bidual)` with identical objective value. -/
theorem thm_map_strict {d N m : ℕ}
    (X Y : Matrix (Fin N) (Fin d) ℝ) (βTilde : ℝ) (Z : Matrix (Fin N) (Fin d) ℝ)
    (W : Fin m → EuclideanSpace ℝ (Fin d)) (α : Fin m → ℝ) (hfeas : IsPrimalSlackFeasible X Z W α) :
    IsRelaxedBidualFeasible (strictArrangementFinset X) X Z
        (mappedBidualPosStrict X W α) (mappedBidualNegStrict X W α) ∧
      relaxedBidualObj (strictArrangementFinset X) Y Z βTilde
          (mappedBidualPosStrict X W α) (mappedBidualNegStrict X W α) =
        primalSlackObj squaredReluSecondDerivLeft X Y βTilde Z W α := by
  classical
  refine thm_map_core (strictArrangementFinset X) squaredReluSecondDerivLeft X Y βTilde Z W α
    (fun i ↦ strictSignDiag X (W i).ofLp) hfeas
    (fun i ↦ strictSignDiag_mem_strictArrangementFinset X (W i))
    (fun i n k hnk ↦ strictSignDiag_apply_ne X (W i).ofLp hnk) ?_ ?_ ?_
  · intro i n; right; rw [strictSignDiag_apply_eq]
    change 2 * (if 0 < ∑ k : Fin d, X n k * (W i).ofLp k then 1 else 0) * _ = _
    by_cases hs : 0 < ∑ k : Fin d, X n k * (W i).ofLp k <;>
      [simp [hs, hs.le]; simp [hs, not_lt.mp hs]]
  · intro i n; rw [strictSignDiag_apply_eq]
    change (1 - 2 * (if 0 < ∑ j : Fin d, X n j * (W i).ofLp j then 1 else 0)) * _ ≤ 0
    by_cases hs : 0 < ∑ j : Fin d, X n j * (W i).ofLp j
    · simp only [hs, ↓reduceIte]; nlinarith
    · simp only [hs, ↓reduceIte]; linarith [not_lt.mp hs]
  · intro i n; right
    have hcomm : (X *ᵥ (W i).ofLp) n = ∑ j : Fin d, (W i).ofLp j * X n j := by
      simp [Matrix.mulVec, dotProduct, mul_comm]
    rw [strictSignDiag_apply_eq, hcomm]
    by_cases hs : 0 < ∑ j : Fin d, (W i).ofLp j * X n j <;> [simp [hs]; simp [hs, not_lt.mp hs]]

/-- Optimal objective bound `(607-611)` (`arxiv.tex:607-611`) under right second derivative
`squaredReluSecondDerivRight` and `arrangementFinset X` when `0 < d`. -/
theorem thm_map_optimal_bound_right {d N m : ℕ}
    (hd : 0 < d) (X Y : Matrix (Fin N) (Fin d) ℝ) (βTilde : ℝ) (ZTilde : Matrix (Fin N) (Fin d) ℝ)
    (sPosTilde sNegTilde : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℝ)
    (hopt : IsRelaxedBidualOptimal (arrangementFinset X) X Y βTilde ZTilde sPosTilde sNegTilde)
    (ZStar : Matrix (Fin N) (Fin d) ℝ) (WStar : Fin m → EuclideanSpace ℝ (Fin d))
    (αStar : Fin m → ℝ) (hfeas : IsPrimalSlackFeasible X ZStar WStar αStar) :
    relaxedBidualObj (arrangementFinset X) Y ZTilde βTilde sPosTilde sNegTilde ≤
      primalSlackObj squaredReluSecondDerivRight X Y βTilde ZStar WStar αStar := by
  obtain ⟨hmapFeas, hmapObj⟩ := thm_map_right hd X Y βTilde ZStar WStar αStar hfeas
  exact hmapObj ▸ (isRelaxedBidualOptimal_iff.mp hopt).2 ZStar (mappedBidualPos hd X WStar αStar)
    (mappedBidualNeg hd X WStar αStar) hmapFeas

/-- Optimal objective bound `(607-611)` (`arxiv.tex:607-611`) under left second derivative
`squaredReluSecondDerivLeft` and `strictArrangementFinset X`. -/
theorem thm_map_optimal_bound_strict {d N m : ℕ}
    (X Y : Matrix (Fin N) (Fin d) ℝ) (βTilde : ℝ) (ZTilde : Matrix (Fin N) (Fin d) ℝ)
    (sPosTilde sNegTilde : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℝ)
    (hopt : IsRelaxedBidualOptimal (strictArrangementFinset X) X Y βTilde ZTilde
      sPosTilde sNegTilde)
    (ZStar : Matrix (Fin N) (Fin d) ℝ) (WStar : Fin m → EuclideanSpace ℝ (Fin d))
    (αStar : Fin m → ℝ) (hfeas : IsPrimalSlackFeasible X ZStar WStar αStar) :
    relaxedBidualObj (strictArrangementFinset X) Y ZTilde βTilde sPosTilde sNegTilde ≤
      primalSlackObj squaredReluSecondDerivLeft X Y βTilde ZStar WStar αStar := by
  obtain ⟨hmapFeas, hmapObj⟩ := thm_map_strict X Y βTilde ZStar WStar αStar hfeas
  exact hmapObj ▸ (isRelaxedBidualOptimal_iff.mp hopt).2 ZStar (mappedBidualPosStrict X WStar αStar)
    (mappedBidualNegStrict X WStar αStar) hmapFeas

end MapTheorems

/-! ### Source Discrepancy Counterexamples -/

section ErrataCounterexamples

private lemma posSemidef_liftBlock_diagonal {d : ℕ} (a : Fin d → ℝ)
    (ha : ∀ i : Fin d, 0 ≤ a i) : (liftBlock (Matrix.diagonal a)).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · ext (i | i) (j | j)
    · by_cases h : i = j <;> [simp [liftBlock_def, h]; simp [liftBlock_def, h, Ne.symm h]]
    all_goals simp [liftBlock_def]
  · have hq : star v ⬝ᵥ (liftBlock (Matrix.diagonal a) *ᵥ v) =
        ∑ i : Fin d, a i * (v (Sum.inl i)) ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Finset.univ_unique,
        PUnit.default_eq_unit, Finset.sum_singleton, liftBlock_inl_inl, liftBlock_inl_inr,
        liftBlock_inr_inl, liftBlock_inr_inr, zero_mul, Finset.sum_const_zero, add_zero, mul_zero]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Matrix.diagonal_apply_ne _ hj.symm])
        (fun hi ↦ (hi (Finset.mem_univ i)).elim)]; simp [sq]; ring
    rw [hq]; exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha i) (sq_nonneg _)

private lemma normBoundBlock_add_cornerMat {d : ℕ} (β : ℝ) :
    β • normBoundBlock d + β • cornerMat d = liftBlock (β • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  ext (i | i) (j | j) <;> simp [normBoundBlock_def, cornerMat_def]

private lemma liftBlock_add {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    liftBlock A + liftBlock B = liftBlock (A + B) := by ext (i | i) (j | j) <;> simp

private lemma liftBlock_neg {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    -liftBlock A = liftBlock (-A) := by ext (i | i) (j | j) <;> simp

private lemma relaxedDualAt_diagonal {d N : ℕ}
    {D : Matrix (Fin N) (Fin N) ℝ} {X Lam : Matrix (Fin N) (Fin d) ℝ} {β : ℝ} (hβ : 0 ≤ β)
    (rβ : Matrix (Fin N) (Fin N) ℝ → Option (Fin N) → ℝ)
    (hrnone : rβ D none = β) (hrsome : ∀ n : Fin N, rβ D (some n) = 0)
    {q : Fin d → ℝ} (hq : dualQuadMat D X Lam + biasQuadMat (d := d) D = Matrix.diagonal q)
    (hlo : ∀ i, 0 ≤ β + q i) (hhi : ∀ i, 0 ≤ β - q i) :
    (∀ k, 0 ≤ rβ D k) ∧ (∀ k, 0 ≤ rβ D k) ∧
      (homogDualQuadMat D X Lam + homogBiasQuadMat (d := d) D +
        (∑ k : Option (Fin N), rβ D k • trustRegionConstraintBlock D X k) +
        β • cornerMat d).PosSemidef ∧
      (-(homogDualQuadMat D X Lam) - homogBiasQuadMat (d := d) D +
        (∑ k : Option (Fin N), rβ D k • trustRegionConstraintBlock D X k) +
        β • cornerMat d).PosSemidef := by
  have hrk : ∀ k : Option (Fin N), 0 ≤ rβ D k := by rintro (_ | n) <;> simp [hrnone, hrsome, hβ]
  have hblk : (∑ k : Option (Fin N), rβ D k • trustRegionConstraintBlock D X k) =
      β • normBoundBlock d := by
    rw [Fintype.sum_option, Finset.sum_eq_zero (fun n _ ↦ by simp [hrsome n]), add_zero, hrnone,
      trustRegionConstraintBlock_none]
  refine ⟨hrk, hrk, ?_, ?_⟩
  · have hM : homogDualQuadMat D X Lam + homogBiasQuadMat (d := d) D +
        (∑ k : Option (Fin N), rβ D k • trustRegionConstraintBlock D X k) + β • cornerMat d =
        liftBlock (Matrix.diagonal fun i ↦ β + q i) := by
      rw [hblk, add_assoc, normBoundBlock_add_cornerMat, homogDualQuadMat_def, homogBiasQuadMat_def,
        liftBlock_add, liftBlock_add, hq]
      congr 1; ext i j; by_cases h : i = j <;> simp [h, add_comm]
    rw [hM]; exact posSemidef_liftBlock_diagonal _ hlo
  · have hM : -(homogDualQuadMat D X Lam) - homogBiasQuadMat (d := d) D +
        (∑ k : Option (Fin N), rβ D k • trustRegionConstraintBlock D X k) + β • cornerMat d =
        liftBlock (Matrix.diagonal fun i ↦ β - q i) := by
      rw [hblk, add_assoc, normBoundBlock_add_cornerMat, homogDualQuadMat_def, homogBiasQuadMat_def,
        sub_eq_add_neg, liftBlock_neg, liftBlock_neg, liftBlock_add, liftBlock_add, ← neg_add, hq]
      congr 1; ext i j; by_cases h : i = j <;> simp [h, sub_eq_add_neg, add_comm]
    rw [hM]; exact posSemidef_liftBlock_diagonal _ hhi

private lemma quadForm_neg_dualLMI {d N : ℕ}
    (D : Matrix (Fin N) (Fin N) ℝ) (X Lam : Matrix (Fin N) (Fin d) ℝ)
    (r : Option (Fin N) → ℝ) (β : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    star (Optimization.homogenizeVec w.ofLp) ⬝ᵥ
        ((-(homogDualQuadMat D X Lam) - homogBiasQuadMat (d := d) D +
          (∑ k : Option (Fin N), r k • trustRegionConstraintBlock D X k) +
          β • cornerMat d) *ᵥ Optimization.homogenizeVec w.ofLp) =
      -(w.ofLp ⬝ᵥ (dualQuadMat D X Lam *ᵥ w.ofLp)) - 2 * D.trace * ‖w‖ ^ 2 +
        r none * (‖w‖ ^ 2 - 1) +
        (∑ n : Fin N, r (some n) * (2 * (1 - 2 * D n n) * ∑ j : Fin d, X n j * w.ofLp j)) +
        β := by
  rw [dotProduct_homogenizeVec_eq_symmTraceInner]
  simp only [Matrix.symmTraceInner_add_right, Matrix.symmTraceInner_sub_right,
    Matrix.symmTraceInner_neg_right, Matrix.symmTraceInner_sum_right,
    Matrix.symmTraceInner_smul_right, symmTraceInner_bidualLiftVec_homogDualQuadMat,
    Matrix.symmTraceInner_comm (bidualLiftVec w) (homogBiasQuadMat D),
    symmTraceInner_homogBiasQuadMat_bidualLiftVec, symmTraceInner_bidualLiftVec_corner, mul_one,
    Fintype.sum_option, trustRegionConstraintBlock_none, trustRegionConstraintBlock_some,
    symmTraceInner_bidualLiftVec_normBoundBlock, symmTraceInner_bidualLiftVec_signBoundBlock]; ring

private def erratum3x2X : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![-1, 0], ![0, 1]]

private lemma arrangement_3x2_bounds {D : Matrix (Fin 3) (Fin 3) ℝ}
    (hD : D ∈ arrangementFinset erratum3x2X) :
    (D 0 0 = 0 ∨ D 0 0 = 1) ∧ (D 1 1 = 0 ∨ D 1 1 = 1) ∧ (D 2 2 = 0 ∨ D 2 2 = 1) ∧
      1 ≤ D 0 0 + D 1 1 ∧ ∀ n k : Fin 3, n ≠ k → D n k = 0 := by
  rw [mem_arrangementFinset_iff, isSignDiag_iff] at hD; rcases hD with ⟨w, _, rfl⟩
  have h0 : signDiag erratum3x2X w 0 0 = if 0 ≤ w 0 then 1 else 0 := by
    simp [signDiag_apply_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_two, erratum3x2X]
  have h1 : signDiag erratum3x2X w 1 1 = if 0 ≤ -w 0 then 1 else 0 := by
    simp [signDiag_apply_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_two, erratum3x2X]
  have h2 : signDiag erratum3x2X w 2 2 = if 0 ≤ w 1 then 1 else 0 := by
    simp [signDiag_apply_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_two, erratum3x2X]
  refine ⟨by rw [h0]; split_ifs <;> simp, by rw [h1]; split_ifs <;> simp,
    by rw [h2]; split_ifs <;> simp, ?_, fun n k hnk ↦ signDiag_apply_ne erratum3x2X w hnk⟩
  rw [h0, h1]; by_cases ha : 0 ≤ w 0 <;> by_cases hb : 0 ≤ -w 0 <;> simp [ha, hb]; linarith

private lemma arrangement_3x2_relaxedDual_of_bounds (a c β : ℝ) (hβ : 0 ≤ β)
    (h1 : ∀ d0 d1 d2 : ℝ, (d0 = 0 ∨ d0 = 1) → (d1 = 0 ∨ d1 = 1) → (d2 = 0 ∨ d2 = 1) →
      1 ≤ d0 + d1 →
      0 ≤ β + 2 * (d0 + d1 + d2) - 2 * a * (d0 + d1) ∧
      0 ≤ β + 2 * (d0 + d1 + d2) - 2 * c * d2 ∧
      0 ≤ β - 2 * (d0 + d1 + d2) + 2 * a * (d0 + d1) ∧
      0 ≤ β - 2 * (d0 + d1 + d2) + 2 * c * d2) :
    let Lam : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![a, 0], ![-a, 0], ![0, c]]
    let rβ : Matrix (Fin 3) (Fin 3) ℝ → Option (Fin 3) → ℝ :=
      fun _ k ↦ match k with | none => β | some _ => 0
    IsRelaxedDualFeasible (arrangementFinset erratum3x2X) erratum3x2X β Lam rβ rβ := by
  intro Lam rβ
  refine isRelaxedDualFeasible_iff.mpr fun D hD ↦ ?_
  obtain ⟨h0, h1', h2, hsum, hdiag⟩ := arrangement_3x2_bounds hD
  obtain ⟨hb1, hb2, hb3, hb4⟩ := h1 (D 0 0) (D 1 1) (D 2 2) h0 h1' h2 hsum
  have hquad : dualQuadMat D erratum3x2X Lam + biasQuadMat (d := 2) D = Matrix.diagonal
      ![2 * (D 0 0 + D 1 1 + D 2 2) - 2 * a * (D 0 0 + D 1 1),
        2 * (D 0 0 + D 1 1 + D 2 2) - 2 * c * D 2 2] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [dualQuadMat_def, biasQuadMat_def, Matrix.trace, Fin.sum_univ_three, Matrix.mul_apply,
        Lam, erratum3x2X, hdiag 0 1 (by decide), hdiag 0 2 (by decide), hdiag 1 0 (by decide),
        hdiag 1 2 (by decide), hdiag 2 0 (by decide), hdiag 2 1 (by decide)] <;> ring
  exact relaxedDualAt_diagonal hβ rβ rfl (fun _ ↦ rfl) hquad
    (fun i ↦ by fin_cases i <;> simp <;> linarith) (fun i ↦ by fin_cases i <;> simp <;> linarith)

/-- **Erratum 1 counterexample (`prop:dual_relax`, `arxiv.tex:518-534`)**: under the paper's left
second-derivative convention `squaredReluSecondDerivLeft` (`ψ''(0) = 0`) and standard
arrangement set `arrangementFinset X`, the relaxed dual SDP `(cvx_nn:d_relax)` admits `Lam₀ = -Y`
with `dualObj Y Lam₀ = 0`, whereas every dual-feasible `Lam` of `(cvx_nn:d)` has
`dualObj Y Lam ≤ -1 / 2`. -/
theorem erratum_prop_dual_relax_counterexample :
    ∃ (X Y Lam₀ : Matrix (Fin 3) (Fin 2) ℝ)
      (rNeg rPos : Matrix (Fin 3) (Fin 3) ℝ → Option (Fin 3) → ℝ),
      IsRelaxedDualFeasible (arrangementFinset X) X 4 Lam₀ rNeg rPos ∧ dualObj Y Lam₀ = 0 ∧
        ∀ Lam : Matrix (Fin 3) (Fin 2) ℝ,
          IsDualFeasible squaredReluSecondDerivLeft X 4 Lam → dualObj Y Lam ≤ -(1 / 2 : ℝ) := by
  let Y : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![-1, 0], ![1, 0], ![0, -4]]
  let Lam₀ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![-1, 0], ![0, 4]]
  let r0 : Matrix (Fin 3) (Fin 3) ℝ → Option (Fin 3) → ℝ :=
    fun _ k ↦ match k with | none => 4 | some _ => 0
  have hrel : IsRelaxedDualFeasible (arrangementFinset erratum3x2X) erratum3x2X 4 Lam₀ r0 r0 :=
    arrangement_3x2_relaxedDual_of_bounds 1 4 4 (by norm_num) fun d0 d1 d2 hd0 hd1 hd2 hsum ↦ by
      rcases hd0 with rfl | rfl <;> rcases hd1 with rfl | rfl <;> rcases hd2 with rfl | rfl <;>
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  refine ⟨erratum3x2X, Y, Lam₀, r0, r0, hrel, ?_, ?_⟩
  · rw [dualObj_def, ← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul,
      Fin.sum_univ_three]
    simp [Fin.sum_univ_two, Lam₀, Y]
  · intro Lam hLam
    rw [isDualFeasible_iff] at hLam
    let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    have hnormsq : ‖w‖ ^ 2 = 1 := by rw [norm_sq_euclidean]; simp [Fin.sum_univ_two, w]
    have hbd := hLam w (by rw [PiLp.norm_eq_of_L2]; norm_num [w])
    have hterm :
        dualConstraintTerm squaredReluSecondDerivLeft erratum3x2X Lam w = 2 - 2 * Lam 2 1 := by
      rw [dualConstraintTerm_def, Fin.sum_univ_three]
      simp only [hnormsq, Fin.sum_univ_two, w, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num [erratum3x2X]; ring
    rw [hterm] at hbd; have hLam21 : Lam 2 1 ≤ 3 := by linarith [(abs_le.mp hbd).1]
    have hsq : 1 ≤ (Lam 2 1 + Y 2 1) ^ 2 := by nlinarith [show Y 2 1 = -4 by simp [Y]]
    have hfrob : (Lam 2 1 + Y 2 1) ^ 2 ≤ ‖Lam + Y‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, Fin.sum_univ_three]
      simp only [Fin.sum_univ_two, Matrix.add_apply]
      nlinarith [sq_nonneg (Lam 0 0 + Y 0 0), sq_nonneg (Lam 0 1 + Y 0 1),
        sq_nonneg (Lam 1 0 + Y 1 0), sq_nonneg (Lam 1 1 + Y 1 1), sq_nonneg (Lam 2 0 + Y 2 0)]
    rw [dualObj_def]; linarith

/-- **Erratum 2 counterexample (`prop:bidual`, `arxiv.tex:549`)**: for `X = I_2` and `β̃ = 1`,
`(cvx_nn:d_relax)` is infeasible and therefore `HasRelaxedDualSlater` fails. -/
theorem erratum_prop_bidual_slater_counterexample :
    let X : Matrix (Fin 2) (Fin 2) ℝ := 1
    ¬ IsRegLowerFeasible (arrangementFinset X) X 1 ∧
      ¬ HasRelaxedDualSlater (arrangementFinset X) X 1 := by
  intro X
  have hnot : ¬ IsRegLowerFeasible (arrangementFinset X) X 1 := by
    rw [isRegLowerFeasible_iff]
    rintro ⟨Lam, rNeg, rPos, hfeas⟩; let D := signDiag X ![1, -1]
    have hDmem : D ∈ arrangementFinset X := by
      rw [mem_arrangementFinset_iff, isSignDiag_iff]
      exact ⟨![1, -1], fun h0 ↦ one_ne_zero (congrFun h0 0), rfl⟩
    rcases isRelaxedDualFeasible_iff.mp hfeas D hDmem with ⟨_, hrPos, _, hMpos⟩
    have hD00 : D 0 0 = 1 := by
      simp [D, signDiag_apply_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_two, X]
    have hD11 : D 1 1 = 0 := by
      simp [D, signDiag_apply_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_two, X]
    let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -1]
    have hnonneg := hMpos.dotProduct_mulVec_nonneg (Optimization.homogenizeVec w.ofLp)
    rw [quadForm_neg_dualLMI D X Lam (rPos D) 1 w] at hnonneg
    have hnormsq : ‖w‖ ^ 2 = 1 := by rw [norm_sq_euclidean]; simp [Fin.sum_univ_two, w]
    have hquad : w.ofLp ⬝ᵥ (dualQuadMat D X Lam *ᵥ w.ofLp) = 0 := by
      simp [dotProduct, Matrix.mulVec, Matrix.mul_apply, dualQuadMat_def, Fin.sum_univ_two, w, D, X]
    have htr : D.trace = 1 := by simp [Matrix.trace, Fin.sum_univ_two, hD00, hD11]
    rw [hnormsq, hquad, htr] at hnonneg
    simp [Fin.sum_univ_two, w, X, hD00, hD11] at hnonneg; linarith [hrPos (some 1)]
  refine ⟨hnot, fun hsl ↦ hnot ?_⟩
  rw [hasRelaxedDualSlater_iff] at hsl; rcases hsl with ⟨Lam, rNeg, rPos, h⟩
  exact isRegLowerFeasible_iff.mpr ⟨Lam, rNeg, rPos, isRelaxedDualFeasible_iff.mpr fun D hD ↦
    ⟨fun k ↦ (h D hD).1 k |>.le, fun k ↦ (h D hD).2.1 k |>.le,
      (h D hD).2.2.1.posSemidef, (h D hD).2.2.2.posSemidef⟩⟩

/-- **Erratum 3 counterexample (`thm:map` and `(607-611)`, `arxiv.tex:602-611`)**: under
`(squaredReluSecondDerivLeft, arrangementFinset X)`, there exists a primal feasible point
`(Z, W, α)` with objective `-4418`, while every feasible bidual point `(Z', sPos', sNeg')` has
objective at least `-8649 / 2 = -4324.5 > -4418`. -/
theorem erratum_thm_map_counterexample :
    ∃ (X Y Z : Matrix (Fin 3) (Fin 2) ℝ) (W : Fin 1 → EuclideanSpace ℝ (Fin 2)) (α : Fin 1 → ℝ),
      IsPrimalSlackFeasible X Z W α ∧
        primalSlackObj squaredReluSecondDerivLeft X Y 10 Z W α = -4418 ∧
        ∀ (Z' : Matrix (Fin 3) (Fin 2) ℝ)
          (sPos' sNeg' : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 2 ⊕ Unit) (Fin 2 ⊕ Unit) ℝ),
          IsRelaxedBidualFeasible (arrangementFinset X) X Z' sPos' sNeg' →
            -(8649 / 2 : ℝ) ≤ relaxedBidualObj (arrangementFinset X) Y Z' 10 sPos' sNeg' := by
  let Y : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![0, 0], ![0, 0], ![0, -100]]
  let W : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![0, 1]
  let α : Fin 1 → ℝ := fun _ ↦ 47
  let Z : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![0, 0], ![0, 0], ![0, 94]]
  refine ⟨erratum3x2X, Y, Z, W, α, isPrimalSlackFeasible_iff.mpr ⟨?_, ?_⟩, ?_, ?_⟩
  · intro n j; fin_cases n <;> fin_cases j <;> norm_num [Z, α, W, erratum3x2X, Fin.sum_univ_two]
  · intro i; fin_cases i; rw [PiLp.norm_eq_of_L2]; norm_num [W]
  · have hWsq : ‖W 0‖ ^ 2 = 1 := by rw [norm_sq_euclidean]; simp [Fin.sum_univ_two, W]
    rw [primalSlackObj_def, ← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul,
      Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [Fin.sum_univ_three, Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue, hWsq, W,
      Matrix.cons_val_zero, Matrix.cons_val_one, Z, Y, α, erratum3x2X, Matrix.of_apply]
    norm_num [squaredReluSecondDerivLeft_def]
  · intro Z' sPos' sNeg' hBidual
    let Lam : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![0, 0], ![-(0 : ℝ), 0], ![0, 7]]
    let r0 : Matrix (Fin 3) (Fin 3) ℝ → Option (Fin 3) → ℝ :=
      fun _ k ↦ match k with | none => 10 | some _ => 0
    have hDual :
        IsRelaxedDualFeasible (arrangementFinset erratum3x2X) erratum3x2X 10 Lam r0 r0 :=
      arrangement_3x2_relaxedDual_of_bounds 0 7 10 (by norm_num) fun d0 d1 d2 hd0 hd1 hd2 hsum ↦ by
        rcases hd0 with rfl | rfl <;> rcases hd1 with rfl | rfl <;> rcases hd2 with rfl | rfl <;>
          exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    have hweak := prop_bidual_weak_duality (Y := Y)
      (fun _ hD ↦ isSymm_of_mem_arrangementFinset hD) hDual hBidual
    have hval : dualObj Y Lam = -(8649 / 2 : ℝ) := by
      rw [dualObj_def, ← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
      simp [Fin.sum_univ_three, Fin.sum_univ_two, Lam, Y]; norm_num
    linarith

private lemma erratum_1x1_relaxedDual (M : Matrix (Fin 1) (Fin 1) ℝ) (hM : |2 - 2 * M 0 0| ≤ 18) :
    let X : Matrix (Fin 1) (Fin 1) ℝ := 1
    let r18 : Matrix (Fin 1) (Fin 1) ℝ → Option (Fin 1) → ℝ :=
      fun _ k ↦ match k with | none => 18 | some _ => 0
    IsRelaxedDualFeasible (arrangementFinset X) X 18 M r18 r18 := by
  intro X r18
  refine isRelaxedDualFeasible_iff.mpr fun D hD ↦ ?_
  have hD0 : D 0 0 = 0 ∨ D 0 0 = 1 := by
    rw [mem_arrangementFinset_iff, isSignDiag_iff] at hD
    rcases hD with ⟨w, _, rfl⟩; simp only [signDiag_apply_eq]; split_ifs <;> simp
  rcases abs_le.mp hM with ⟨hlo, hhi⟩
  have hquad : dualQuadMat D X M + biasQuadMat (d := 1) D =
      Matrix.diagonal fun _ ↦ (2 - 2 * M 0 0) * D 0 0 := by
    ext i j; fin_cases i; fin_cases j
    simp [dualQuadMat_def, biasQuadMat_def, Matrix.trace, Matrix.mul_apply, X]; ring
  refine relaxedDualAt_diagonal (by norm_num) r18 rfl (fun _ ↦ rfl) hquad (fun _ ↦ ?_)
    (fun _ ↦ ?_) <;> (rcases hD0 with hD0 | hD0 <;> [simp [hD0]; (simp [hD0]; linarith)])

/-- **Erratum 4 counterexample (`app:reg`, `arxiv.tex:920-932`)**: for `N = d = 1`, `X = 1`,
`Y = 10 • 1`, the paper's un-negated upper-threshold SDP `IsRegFixedFeasible ... Y` is feasible
at `β̃ = 18`, yet at `β̃ = 18` every feasible solution of `(cvx_nn:d_relax)` has
`dualObj Y Lam ≤ -2` (attained at `Lam = -8 • 1`), not `0`. -/
theorem erratum_app_reg_upper_threshold_counterexample :
    let X : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Y : Matrix (Fin 1) (Fin 1) ℝ := (10 : ℝ) • 1
    IsRegFixedFeasible (arrangementFinset X) X Y 18 ∧
      (∀ (Lam : Matrix (Fin 1) (Fin 1) ℝ)
        (rNeg rPos : Matrix (Fin 1) (Fin 1) ℝ → Option (Fin 1) → ℝ),
        IsRelaxedDualFeasible (arrangementFinset X) X 18 Lam rNeg rPos → dualObj Y Lam ≤ -2) ∧
      ∃ rNeg rPos : Matrix (Fin 1) (Fin 1) ℝ → Option (Fin 1) → ℝ,
        IsRelaxedDualFeasible (arrangementFinset X) X 18 ((-8 : ℝ) • 1) rNeg rPos ∧
          dualObj Y ((-8 : ℝ) • 1) = -2 := by
  intro X Y
  let r18 : Matrix (Fin 1) (Fin 1) ℝ → Option (Fin 1) → ℝ :=
    fun _ k ↦ match k with | none => 18 | some _ => 0
  have hmem_one : (1 : Matrix (Fin 1) (Fin 1) ℝ) ∈ arrangementFinset X := by
    rw [mem_arrangementFinset_iff, isSignDiag_iff]
    refine ⟨![1], fun h0 ↦ one_ne_zero (congrFun h0 0), ?_⟩
    ext i j; fin_cases i; fin_cases j; simp [signDiag_apply_eq, Matrix.mulVec, dotProduct, X]
  refine ⟨isRegFixedFeasible_iff.mpr ⟨r18, r18, erratum_1x1_relaxedDual Y (by simp [Y]; norm_num)⟩,
    ?_, r18, r18, erratum_1x1_relaxedDual ((-8 : ℝ) • 1) (by simp; norm_num), ?_⟩
  · intro Lam rNeg rPos hLam
    rcases isRelaxedDualFeasible_iff.mp hLam 1 hmem_one with ⟨_, hrPos, _, hMpos⟩
    let w : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    have hnonneg := hMpos.dotProduct_mulVec_nonneg (Optimization.homogenizeVec w.ofLp)
    rw [quadForm_neg_dualLMI (1 : Matrix (Fin 1) (Fin 1) ℝ) X Lam (rPos 1) 18 w] at hnonneg
    have hnormsq : ‖w‖ ^ 2 = 1 := by rw [norm_sq_euclidean]; simp [w]
    have hquad : w.ofLp ⬝ᵥ (dualQuadMat (1 : Matrix (Fin 1) (Fin 1) ℝ) X Lam *ᵥ w.ofLp) =
        -2 * Lam 0 0 := by simp [dotProduct, Matrix.mulVec, dualQuadMat_def, w, X]; ring
    have htr : (1 : Matrix (Fin 1) (Fin 1) ℝ).trace = 1 := by simp [Matrix.trace]
    rw [hnormsq, hquad, htr] at hnonneg; simp [w, X] at hnonneg
    have hLam0 : -8 ≤ Lam 0 0 := by linarith [hrPos (some 0)]
    have hsq : 4 ≤ (Lam 0 0 + Y 0 0) ^ 2 := by nlinarith [show Y 0 0 = 10 by simp [Y]]
    rw [dualObj_def, ← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [Fin.sum_univ_one, Matrix.add_apply]; linarith
  · rw [dualObj_def, ← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    simp [Y]; norm_num

end ErrataCounterexamples

end Papers.arxiv_2205_13098
