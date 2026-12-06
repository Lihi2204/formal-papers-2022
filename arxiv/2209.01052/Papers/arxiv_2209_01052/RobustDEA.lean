module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Casey Garner, Allen Holder, "Classifying
   with Uncertain Data Envelopment Analysis", arXiv:2209.01052 (v1),
   https://arxiv.org/abs/2209.01052v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap

/-!
# Uncertain Data Envelopment Analysis and Capability

This module formalizes the input-oriented variable-returns-to-scale (VRS) data envelopment
analysis (DEA) linear program, concomitant row-wise ellipsoidal uncertainty sets, second-order
cone programming (SOCP) reformulation, general uncertainty monotonicity, box-uncertainty
capability, and full-column-rank capability via the Moore–Penrose pseudoinverse in Lean with
standard axioms.

## Main declarations

- `Papers.arxiv_2209_01052.deaMatrix`, `Papers.arxiv_2209_01052.deaB`,
  `Papers.arxiv_2209_01052.deaRhs`, `Papers.arxiv_2209_01052.deaCost`,
  `Papers.arxiv_2209_01052.etaHat`: canonical matrices, right-hand side, objective vector, and
  canonical feasible witness $\hat{\eta}$ of the dual VRS input-oriented DEA linear program.
- `Papers.arxiv_2209_01052.deaFeasibleSet`, `Papers.arxiv_2209_01052.deaEfficiency`,
  `Papers.arxiv_2209_01052.isLeast_deaEfficiency`: nominal DEA feasible polyhedron, efficiency
  score $E^t \in [0, 1]$, and attainment of the minimum by compactness.
- `Papers.arxiv_2209_01052.uncertaintyMatrix`, `Papers.arxiv_2209_01052.rowUncertaintySet`:
  concomitant uncertainty matrix $R_i = [R'_i \mid R''_i]$ and ellipsoidal row uncertainty set
  $\mathcal{U}^t_i(\sigma_i)$.
- `Papers.arxiv_2209_01052.generalRobustFeasibleSet`,
  `Papers.arxiv_2209_01052.generalRobustEfficiency`,
  `Papers.arxiv_2209_01052.isLeast_generalRobustEfficiency`,
  `Papers.arxiv_2209_01052.generalRobustEfficiency_mono_and_le_one`: robust DEA under arbitrary
  row uncertainty collections and monotonicity under set inclusion.
- `Papers.arxiv_2209_01052.robustFeasibleSet`, `Papers.arxiv_2209_01052.socpFeasibleSet`,
  `Papers.arxiv_2209_01052.robustFeasibleSet_eq_socpFeasibleSet`,
  `Papers.arxiv_2209_01052.robustEfficiency`,
  `Papers.arxiv_2209_01052.isLeast_robustEfficiency`,
  `Papers.arxiv_2209_01052.robustEfficiency_mono`,
  `Papers.arxiv_2209_01052.robustEfficiency_eq_one_of_le`: ellipsoidal robust DEA,
  Cauchy–Schwarz equivalence with the SOCP reformulation for $\sigma \ge 0$, attainment, bounds,
  and monotonicity.
- `Papers.arxiv_2209_01052.matrixOpNorm`, `Papers.arxiv_2209_01052.boxRowUncertaintySet`,
  `Papers.arxiv_2209_01052.exists_boxRobustEfficiency_eq_one`,
  `Papers.arxiv_2209_01052.norm_toLp_smul_le_sqrt_card`,
  `Papers.arxiv_2209_01052.exists_linf_unit_norm_gt_pow_card`,
  `Papers.arxiv_2209_01052.boxRowUncertaintySet_subset_rowUncertaintySet`: Euclidean matrix
  operator norm, box-uncertainty capability for $0 < N$, repaired $\ell_\infty$-to-$\ell_2$ bound,
  and pseudoinverse inclusion into ellipsoidal uncertainty sets.
- `Papers.arxiv_2209_01052.exists_forall_ge_robustEfficiency_eq_one_of_rank_eq_card`,
  `Papers.arxiv_2209_01052.exists_forall_ge_robustEfficiency_eq_one_of_isUnit`,
  `Papers.arxiv_2209_01052.exists_forall_ge_robustEfficiency_eq_one_identity`: capability of
  every object when each $R'_i$ has full column rank, with invertible and identity specializations
  and hypothesis-sharpness witnesses (`exists_forall_robustEfficiency_zero_uncertainty_lt_one`,
  `robustEfficiency_eq_zero_of_zero_inputs`).

## Source correspondence

- Section 2, Eq. (1) and Eq. (2) (`Classifying_with_Uncertain_Data_Envelopment.tex:195–233`):
  `deaMatrix`, `deaB`, `deaRhs`, `deaCost`, `etaHat`, `deaFeasibleSet`, `deaEfficiency`,
  `isLeast_deaEfficiency`, `deaEfficiency_nonneg`, `deaEfficiency_le_one`.
- Section 2, concomitant uncertainty and illustrative two-object example (Eq. (3), lines 255–338):
  `uncertaintyMatrix`, `uncertaintyMatrix_mulVec_etaHat`, `exampleInputs`, `exampleOutputs`,
  `deaMatrix_example`, `uncertaintyMatrix_example_input`, `perturbed_input_row_example`.
- Section 2, ellipsoidal robust DEA and SOCP reformulation (lines 340–356): `rowUncertaintySet`,
  `robustFeasibleSet`, `socpFeasibleSet`, `robustFeasibleSet_eq_socpFeasibleSet`,
  `robustEfficiency`, `robustEfficiency_eq_sInf_socpFeasibleSet`, `isLeast_robustEfficiency`.
- Section 2, Eq. (4) and Property 1 (lines 372–391, 483–484):
  `generalRobustFeasibleSet`, `generalRobustEfficiency`, `isLeast_generalRobustEfficiency`,
  `generalRobustEfficiency_mono_and_le_one`, `robustEfficiency_mono`,
  `robustEfficiency_eq_one_of_le`.
- Section 2, Theorem 1 (lines 367–448): `boxRowUncertaintySet`,
  `exists_boxRobustEfficiency_eq_one`, `norm_toLp_smul_le_sqrt_card`,
  `boxRowUncertaintySet_subset_rowUncertaintySet`,
  `exists_forall_ge_robustEfficiency_eq_one_of_rank_eq_card`,
  `exists_forall_ge_robustEfficiency_eq_one_of_isUnit`,
  `exists_forall_ge_robustEfficiency_eq_one_identity`.

## Formalization Notes

- In `arXiv:2209.01052v1`, Section 2, proof of Theorem 1
  (`Classifying_with_Uncertain_Data_Envelopment.tex:417`), for
  $v \in \{\hat{\sigma}_i u^T : \|u\|_\infty \le 1\}$ the intermediate estimate is written as
  $\|v\|_2 \le \hat{\sigma}_i^{|C^s|}$ (and carried into lines 420 and 433). When $|C^s| \ge 2$ and
  $0 < \hat{\sigma}_i < 1$, the power $\hat{\sigma}_i^{|C^s|}$ is smaller than $\hat{\sigma}_i$;
  for $|C^s| = 2$, $\hat{\sigma}_i = 1 / 2$, and $u = (1, 1)$, one has
  $\|v\|_2 = \sqrt{2} / 2 > 1 / 4 = (1 / 2)^2$, formalized in
  `exists_linf_unit_norm_gt_pow_card`. Replacing $\hat{\sigma}_i^{|C^s|}$ by the standard
  $\ell_\infty$-to-$\ell_2$ bound $\sqrt{|C^s|} \, \hat{\sigma}_i$
  (`norm_toLp_smul_le_sqrt_card`) yields Theorem 1 without altering its conclusion under the
  standing DEA assumption $N \ge 1$ (`0 < N`), whose sharpness is proved in
  `robustEfficiency_eq_zero_of_zero_inputs`.
-/

public section

namespace Papers.arxiv_2209_01052

open scoped Matrix

/-! ### Nominal VRS input-oriented DEA linear program -/

/-- Dual constraint matrix $A^t = \begin{bmatrix} -Y & y^t & 0 \\ X & 0 & -x^t \end{bmatrix}$
for evaluating object `t : C` in the input-oriented VRS DEA linear program with input matrix
`X : Matrix (Fin N) C ℝ` and output matrix `Y : Matrix (Fin M) C ℝ`. -/
@[nolint defsWithUnderscore]
def deaMatrix {M N : ℕ} {C : Type*} (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ)
    (t : C) : Matrix (Fin M ⊕ Fin N) (C ⊕ Fin 2) ℝ :=
  Matrix.of fun
    | .inl m, .inl s => -Y m s
    | .inl m, .inr k => if k = 0 then Y m t else 0
    | .inr n, .inl s => X n s
    | .inr n, .inr k => if k = 0 then 0 else -X n t

/-- Definitional unfolding of `deaMatrix`. -/
theorem deaMatrix_def {M N : ℕ} {C : Type*} (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ)
    (t : C) : deaMatrix X Y t = Matrix.of fun
      | .inl m, .inl s => -Y m s
      | .inl m, .inr k => if k = 0 then Y m t else 0
      | .inr n, .inl s => X n s
      | .inr n, .inr k => if k = 0 then 0 else -X n t := by rfl

/-- Output-row, object-column entry of `deaMatrix`: `-Y m s`. -/
@[simp, grind =] theorem deaMatrix_inl_inl {M N : ℕ} {C : Type*} (X : Matrix (Fin N) C ℝ)
    (Y : Matrix (Fin M) C ℝ) (t : C) (m : Fin M) (s : C) :
    deaMatrix X Y t (.inl m) (.inl s) = -Y m s := by rfl

/-- Output-row, first auxiliary column entry of `deaMatrix`: `Y m t`. -/
@[simp, grind =] theorem deaMatrix_inl_inr_zero {M N : ℕ} {C : Type*} (X : Matrix (Fin N) C ℝ)
    (Y : Matrix (Fin M) C ℝ) (t : C) (m : Fin M) :
    deaMatrix X Y t (.inl m) (.inr 0) = Y m t := by rfl

/-- Output-row, efficiency-variable column entry of `deaMatrix`: `0`. -/
@[simp, grind =] theorem deaMatrix_inl_inr_one {M N : ℕ} {C : Type*} (X : Matrix (Fin N) C ℝ)
    (Y : Matrix (Fin M) C ℝ) (t : C) (m : Fin M) :
    deaMatrix X Y t (.inl m) (.inr 1) = 0 := by rfl

/-- Input-row, object-column entry of `deaMatrix`: `X n s`. -/
@[simp, grind =] theorem deaMatrix_inr_inl {M N : ℕ} {C : Type*} (X : Matrix (Fin N) C ℝ)
    (Y : Matrix (Fin M) C ℝ) (t : C) (n : Fin N) (s : C) :
    deaMatrix X Y t (.inr n) (.inl s) = X n s := by rfl

/-- Input-row, first auxiliary column entry of `deaMatrix`: `0`. -/
@[simp, grind =] theorem deaMatrix_inr_inr_zero {M N : ℕ} {C : Type*} (X : Matrix (Fin N) C ℝ)
    (Y : Matrix (Fin M) C ℝ) (t : C) (n : Fin N) :
    deaMatrix X Y t (.inr n) (.inr 0) = 0 := by rfl

/-- Input-row, efficiency-variable column entry of `deaMatrix`: `-X n t`. -/
@[simp, grind =] theorem deaMatrix_inr_inr_one {M N : ℕ} {C : Type*} (X : Matrix (Fin N) C ℝ)
    (Y : Matrix (Fin M) C ℝ) (t : C) (n : Fin N) :
    deaMatrix X Y t (.inr n) (.inr 1) = -X n t := by rfl

/-- Dot product of an output row of `deaMatrix` with `η : C ⊕ Fin 2 → ℝ`. -/
theorem deaMatrix_inl_dotProduct {M N : ℕ} {C : Type*} [Fintype C]
    (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ) (t : C) (m : Fin M) (η : C ⊕ Fin 2 → ℝ) :
    deaMatrix X Y t (.inl m) ⬝ᵥ η = (∑ s : C, -Y m s * η (.inl s)) + Y m t * η (.inr 0) := by
  simp [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]

/-- Dot product of an input row of `deaMatrix` with `η : C ⊕ Fin 2 → ℝ`. -/
theorem deaMatrix_inr_dotProduct {M N : ℕ} {C : Type*} [Fintype C]
    (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ) (t : C) (n : Fin N) (η : C ⊕ Fin 2 → ℝ) :
    deaMatrix X Y t (.inr n) ⬝ᵥ η = (∑ s : C, X n s * η (.inl s)) - X n t * η (.inr 1) := by
  simp [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, sub_eq_add_neg]

/-- Convexity and normalization equality-constraint matrix
$B = \begin{bmatrix} e^T & 0 & 0 \\ 0 & 1 & 0 \end{bmatrix}$ for the VRS DEA linear program. -/
@[nolint defsWithUnderscore]
def deaB (C : Type*) : Matrix (Fin 2) (C ⊕ Fin 2) ℝ :=
  Matrix.of fun k j ↦
    if k = 0 then match j with | .inl _ => 1 | .inr _ => 0
    else match j with | .inl _ => 0 | .inr l => if l = 0 then 1 else 0

/-- Definitional unfolding of `deaB`. -/
theorem deaB_def (C : Type*) :
    deaB C = Matrix.of fun k j ↦
      if k = 0 then match j with | .inl _ => 1 | .inr _ => 0
      else match j with | .inl _ => 0 | .inr l => if l = 0 then 1 else 0 := by rfl

/-- First-row, object-column entry of `deaB`: `1`. -/
@[simp, grind =] theorem deaB_zero_inl (C : Type*) (s : C) : deaB C 0 (.inl s) = 1 := by rfl
/-- First-row, auxiliary-column entry of `deaB`: `0`. -/
@[simp, grind =] theorem deaB_zero_inr (C : Type*) (k : Fin 2) : deaB C 0 (.inr k) = 0 := by rfl
/-- Second-row, object-column entry of `deaB`: `0`. -/
@[simp, grind =] theorem deaB_one_inl (C : Type*) (s : C) : deaB C 1 (.inl s) = 0 := by rfl
/-- Second-row, first auxiliary-column entry of `deaB`: `1`. -/
@[simp, grind =] theorem deaB_one_inr_zero (C : Type*) : deaB C 1 (.inr 0) = 1 := by rfl
/-- Second-row, second auxiliary-column entry of `deaB`: `0`. -/
@[simp, grind =] theorem deaB_one_inr_one (C : Type*) : deaB C 1 (.inr 1) = 0 := by rfl

/-- Right-hand side vector $e = (1, 1)^T$ of the equality constraints $B \eta = e$. -/
@[nolint defsWithUnderscore]
def deaRhs : Fin 2 → ℝ := fun _ ↦ 1

/-- Definitional unfolding of `deaRhs`. -/
theorem deaRhs_def : deaRhs = fun _ : Fin 2 ↦ (1 : ℝ) := by rfl
/-- Every coordinate of `deaRhs` equals `1`. -/
@[simp, grind =] theorem deaRhs_apply (k : Fin 2) : deaRhs k = 1 := by rfl

/-- Coordinatewise characterization of the normalization constraints `deaB C *ᵥ η = deaRhs`. -/
theorem deaB_mulVec_eq_deaRhs_iff {C : Type*} [Fintype C] {η : C ⊕ Fin 2 → ℝ} :
    deaB C *ᵥ η = deaRhs ↔ (∑ s : C, η (.inl s)) = 1 ∧ η (.inr 0) = 1 := by
  refine ⟨fun h ↦ ?_, fun ⟨h0, h1⟩ ↦ ?_⟩
  · have r0 := congrFun h 0
    have r1 := congrFun h 1
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
      deaB_zero_inl, deaB_zero_inr, deaB_one_inl, deaB_one_inr_zero, deaB_one_inr_one,
      one_mul, zero_mul, Finset.sum_const_zero, add_zero, zero_add, deaRhs_apply] at r0 r1
    exact ⟨r0, r1⟩
  · ext k; fin_cases k <;>
      simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, h0, h1]

/-- Objective cost vector $c = (0, \dots, 0, 0, 1)^T$ extracting the efficiency coordinate
`η (.inr 1)`. -/
@[nolint defsWithUnderscore]
def deaCost (C : Type*) : C ⊕ Fin 2 → ℝ
  | .inl _ => 0
  | .inr k => if k = 0 then 0 else 1

/-- Definitional unfolding of `deaCost`. -/
theorem deaCost_def (C : Type*) :
    deaCost C = fun | .inl _ => (0 : ℝ) | .inr k => if k = 0 then 0 else 1 := by rfl

/-- `deaCost` vanishes on object coordinates. -/
@[simp, grind =] theorem deaCost_inl (C : Type*) (s : C) : deaCost C (.inl s) = 0 := by rfl
/-- `deaCost` vanishes on the first auxiliary coordinate `.inr 0`. -/
@[simp, grind =] theorem deaCost_inr_zero (C : Type*) : deaCost C (.inr 0) = 0 := by rfl
/-- `deaCost` equals `1` on the efficiency coordinate `.inr 1`. -/
@[simp, grind =] theorem deaCost_inr_one (C : Type*) : deaCost C (.inr 1) = 1 := by rfl

/-- The objective inner product `deaCost C ⬝ᵥ η` selects `η (.inr 1)`. -/
@[simp, grind =] theorem deaCost_dotProduct {C : Type*} [Fintype C] (η : C ⊕ Fin 2 → ℝ) :
    deaCost C ⬝ᵥ η = η (.inr 1) := by
  simp [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]

/-- Canonical feasible solution $\hat{\eta}$ placing weight `1` on object `t`, `1` on `.inr 0`,
and `1` on `.inr 1`. -/
@[nolint defsWithUnderscore]
noncomputable def etaHat {C : Type*} (t : C) : C ⊕ Fin 2 → ℝ
  | .inl s => by classical exact if s = t then 1 else 0
  | .inr _ => 1

/-- Definitional unfolding of `etaHat`. -/
theorem etaHat_def {C : Type*} (t : C) :
    etaHat t = fun | .inl s => (by classical exact if s = t then (1 : ℝ) else 0) | .inr _ => 1 :=
  by rfl

/-- `etaHat t` equals `1` at `.inl t`. -/
@[simp, grind =] theorem etaHat_inl_self {C : Type*} (t : C) : etaHat t (.inl t) = 1 := by
  classical simp [etaHat]

/-- `etaHat t` vanishes at `.inl s` whenever `s ≠ t`. -/
theorem etaHat_inl_of_ne {C : Type*} {s t : C} (h : s ≠ t) : etaHat t (.inl s) = 0 := by
  classical simp [etaHat, h]

/-- `etaHat t` equals `1` on both `.inr` coordinates. -/
@[simp, grind =] theorem etaHat_inr {C : Type*} (t : C) (k : Fin 2) : etaHat t (.inr k) = 1 :=
  by rfl

/-- `etaHat t` is componentwise nonnegative. -/
theorem etaHat_nonneg {C : Type*} (t : C) : 0 ≤ etaHat t := by
  classical
  rintro (s | k)
  · dsimp [etaHat]; split_ifs <;> norm_num
  · exact zero_le_one

private lemma sum_mul_etaHat_inl {C : Type*} [Fintype C] (f : C → ℝ) (t : C) :
    (∑ s : C, f s * etaHat t (.inl s)) = f t := by
  classical simp [etaHat]

/-- `etaHat t` lies in the kernel of `deaMatrix X Y t`. -/
@[simp, grind =] theorem deaMatrix_mulVec_etaHat {M N : ℕ} {C : Type*} [Fintype C]
    (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ) (t : C) :
    deaMatrix X Y t *ᵥ etaHat t = 0 := by
  ext (m | n) <;>
    simp [Matrix.mulVec, deaMatrix_inl_dotProduct, deaMatrix_inr_dotProduct, sum_mul_etaHat_inl]

/-- Every row of `deaMatrix X Y t` is orthogonal to `etaHat t`. -/
@[simp, grind =] theorem deaMatrix_row_dotProduct_etaHat {M N : ℕ} {C : Type*} [Fintype C]
    (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ) (t : C) (i : Fin M ⊕ Fin N) :
    deaMatrix X Y t i ⬝ᵥ etaHat t = 0 :=
  congrFun (deaMatrix_mulVec_etaHat X Y t) i

/-- `etaHat t` satisfies the VRS normalization equations `deaB C *ᵥ etaHat t = deaRhs`. -/
@[simp, grind =] theorem deaB_mulVec_etaHat {C : Type*} [Fintype C] (t : C) :
    deaB C *ᵥ etaHat t = deaRhs := by
  classical
  rw [deaB_mulVec_eq_deaRhs_iff]
  exact ⟨by simp [etaHat], rfl⟩

/-- `etaHat t` achieves objective value `1`. -/
@[grind =] theorem deaCost_dotProduct_etaHat {C : Type*} [Fintype C] (t : C) :
    deaCost C ⬝ᵥ etaHat t = 1 := by simp

/-! ### Compact sublevel-set attainment for DEA and uDEA feasible sets -/

private lemma continuous_finset_sum_real {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x : α ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous fun _ : α ↦ (0 : ℝ))
  | @insert a t ha ih =>
    have hsum : Continuous (fun x : α ↦ f a x + ∑ i ∈ t, f i x) :=
      continuous_add.comp ((hf a (Finset.mem_insert_self a t)).prodMk
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))
    simpa only [Finset.sum_insert ha] using hsum

private lemma continuous_dotProduct_const {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    Continuous (fun η : ι → ℝ ↦ v ⬝ᵥ η) := by
  change Continuous (fun η : ι → ℝ ↦ ∑ j : ι, v j * η j)
  exact continuous_finset_sum_real Finset.univ fun j _ ↦
    show Continuous (fun η : ι → ℝ ↦ v j * η j) from
      continuous_mul.comp (continuous_const.prodMk (continuous_apply j))

private lemma isClosed_deaSimplex {C : Type*} [Fintype C] :
    IsClosed {η : C ⊕ Fin 2 → ℝ | deaB C *ᵥ η = deaRhs ∧ 0 ≤ η} := by
  have hB : {η : C ⊕ Fin 2 → ℝ | deaB C *ᵥ η = deaRhs} =
      ⋂ k : Fin 2, {η : C ⊕ Fin 2 → ℝ | deaB C k ⬝ᵥ η = deaRhs k} := by
    ext η; simp [funext_iff, Matrix.mulVec]
  have h0 : {η : C ⊕ Fin 2 → ℝ | 0 ≤ η} = ⋂ j : C ⊕ Fin 2, {η : C ⊕ Fin 2 → ℝ | 0 ≤ η j} := by
    ext η; simp [Pi.le_def]
  have hB_closed : IsClosed {η : C ⊕ Fin 2 → ℝ | deaB C *ᵥ η = deaRhs} := by
    rw [hB]
    exact isClosed_iInter fun k : Fin 2 ↦ isClosed_eq (continuous_dotProduct_const (deaB C k))
      (continuous_const : Continuous fun _ : C ⊕ Fin 2 → ℝ ↦ deaRhs k)
  have h0_closed : IsClosed {η : C ⊕ Fin 2 → ℝ | 0 ≤ η} := by
    rw [h0]
    exact isClosed_iInter fun j ↦ isClosed_le
      (continuous_const : Continuous fun _ : C ⊕ Fin 2 → ℝ ↦ (0 : ℝ)) (continuous_apply j)
  exact hB_closed.inter h0_closed

private lemma isLeast_deaCost_of_isClosed {C : Type*} [Fintype C]
    {F : Set (C ⊕ Fin 2 → ℝ)} (hclosed : IsClosed F)
    (hsub : ∀ η ∈ F, deaB C *ᵥ η = deaRhs ∧ 0 ≤ η)
    {η₀ : C ⊕ Fin 2 → ℝ} (hη₀ : η₀ ∈ F) (hη₀_le : η₀ (.inr 1) ≤ 1) :
    IsLeast ((fun η ↦ deaCost C ⬝ᵥ η) '' F) (sInf ((fun η ↦ deaCost C ⬝ᵥ η) '' F)) := by
  let K : Set (C ⊕ Fin 2 → ℝ) := F ∩ {η | η (.inr 1) ≤ 1}
  let box : Set (C ⊕ Fin 2 → ℝ) := Set.pi Set.univ (fun _ ↦ Set.Icc (0 : ℝ) 1)
  have hK_closed : IsClosed K :=
    hclosed.inter (isClosed_le (continuous_apply (Sum.inr 1 : C ⊕ Fin 2)) continuous_const)
  have hK_sub : K ⊆ box := by
    intro η ⟨hηF, hη1⟩ j _
    obtain ⟨hB, hnonneg⟩ := hsub η hηF
    obtain ⟨hsum, hinr0⟩ := deaB_mulVec_eq_deaRhs_iff.mp hB
    refine ⟨hnonneg j, ?_⟩
    rcases j with s | k
    · exact (Finset.single_le_sum (fun c _ ↦ hnonneg (.inl c)) (Finset.mem_univ s)).trans hsum.le
    · fin_cases k
      · exact hinr0.le
      · exact hη1
  have hK_compact : IsCompact K :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hK_closed hK_sub
  obtain ⟨ηStar, hηStarK, hmin⟩ := hK_compact.exists_isMinOn ⟨η₀, hη₀, hη₀_le⟩
    (continuous_dotProduct_const (deaCost C)).continuousOn
  have hLeast : IsLeast ((fun η ↦ deaCost C ⬝ᵥ η) '' F) (deaCost C ⬝ᵥ ηStar) := by
    refine ⟨⟨ηStar, hηStarK.1, rfl⟩, ?_⟩
    rintro _ ⟨η, hηF, rfl⟩
    by_cases hle : η (.inr 1) ≤ 1
    · exact hmin ⟨hηF, hle⟩
    · push Not at hle
      have hStar_le_η₀ : deaCost C ⬝ᵥ ηStar ≤ deaCost C ⬝ᵥ η₀ := hmin ⟨hη₀, hη₀_le⟩
      simp only [deaCost_dotProduct] at hStar_le_η₀ ⊢
      linarith
  exact hLeast.csInf_eq.symm ▸ hLeast

/-- Feasible polyhedron $\{ \eta \mid A^t \eta \le 0,\, B \eta = e,\, \eta \ge 0 \}$ of the nominal
input-oriented VRS DEA linear program for object `t`. -/
@[nolint defsWithUnderscore]
def deaFeasibleSet {M N : ℕ} {C : Type*} [Fintype C]
    (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ) (t : C) : Set (C ⊕ Fin 2 → ℝ) :=
  {η | deaMatrix X Y t *ᵥ η ≤ 0 ∧ deaB C *ᵥ η = deaRhs ∧ 0 ≤ η}

/-- Definitional unfolding of `deaFeasibleSet`. -/
theorem deaFeasibleSet_def {M N : ℕ} {C : Type*} [Fintype C]
    (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ) (t : C) :
    deaFeasibleSet X Y t = {η | deaMatrix X Y t *ᵥ η ≤ 0 ∧ deaB C *ᵥ η = deaRhs ∧ 0 ≤ η} := by rfl

/-- Membership characterization for `deaFeasibleSet`. -/
@[simp, grind =] theorem mem_deaFeasibleSet_iff {M N : ℕ} {C : Type*} [Fintype C]
    {X : Matrix (Fin N) C ℝ} {Y : Matrix (Fin M) C ℝ} {t : C} {η : C ⊕ Fin 2 → ℝ} :
    η ∈ deaFeasibleSet X Y t ↔ deaMatrix X Y t *ᵥ η ≤ 0 ∧ deaB C *ᵥ η = deaRhs ∧ 0 ≤ η := by rfl

/-- The canonical vector `etaHat t` is always feasible for the nominal DEA linear program. -/
theorem etaHat_mem_deaFeasibleSet {M N : ℕ} {C : Type*} [Fintype C]
    (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ) (t : C) :
    etaHat t ∈ deaFeasibleSet X Y t := by
  rw [mem_deaFeasibleSet_iff]
  exact ⟨by simp, deaB_mulVec_etaHat t, etaHat_nonneg t⟩

/-- Nominal DEA efficiency score $E^t = \min \{ c^T \eta \mid \eta \in \text{deaFeasibleSet} \}$. -/
@[nolint defsWithUnderscore]
noncomputable def deaEfficiency {M N : ℕ} {C : Type*} [Fintype C]
    (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ) (t : C) : ℝ :=
  sInf ((fun η ↦ deaCost C ⬝ᵥ η) '' deaFeasibleSet X Y t)

/-- Definitional unfolding of `deaEfficiency`. -/
theorem deaEfficiency_def {M N : ℕ} {C : Type*} [Fintype C]
    (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ) (t : C) :
    deaEfficiency X Y t = sInf ((fun η ↦ deaCost C ⬝ᵥ η) '' deaFeasibleSet X Y t) := by rfl

/-- The nominal DEA linear program attains its minimum at `deaEfficiency X Y t`. -/
theorem isLeast_deaEfficiency {M N : ℕ} {C : Type*} [Fintype C]
    (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ) (t : C) :
    IsLeast ((fun η ↦ deaCost C ⬝ᵥ η) '' deaFeasibleSet X Y t) (deaEfficiency X Y t) := by
  have hclosed : IsClosed (deaFeasibleSet X Y t) := by
    have hA : {η : C ⊕ Fin 2 → ℝ | deaMatrix X Y t *ᵥ η ≤ 0} =
        ⋂ i : Fin M ⊕ Fin N, {η | deaMatrix X Y t i ⬝ᵥ η ≤ 0} := by
      ext η; simp [Pi.le_def, Matrix.mulVec]
    have hdecomp : deaFeasibleSet X Y t =
        {η | deaMatrix X Y t *ᵥ η ≤ 0} ∩ {η | deaB C *ᵥ η = deaRhs ∧ 0 ≤ η} := rfl
    rw [hdecomp, hA]
    exact (isClosed_iInter fun i ↦
      isClosed_le (continuous_dotProduct_const _) continuous_const).inter isClosed_deaSimplex
  exact isLeast_deaCost_of_isClosed hclosed (fun _ h ↦ h.2)
    (etaHat_mem_deaFeasibleSet X Y t) (etaHat_inr t 1).le

/-- Nominal DEA efficiency is nonnegative: `0 ≤ deaEfficiency X Y t`. -/
theorem deaEfficiency_nonneg {M N : ℕ} {C : Type*} [Fintype C]
    (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ) (t : C) :
    0 ≤ deaEfficiency X Y t := by
  obtain ⟨η, hη, hval⟩ := (isLeast_deaEfficiency X Y t).1
  rw [mem_deaFeasibleSet_iff] at hη
  dsimp only at hval
  rw [← hval, deaCost_dotProduct]
  exact hη.2.2 (.inr 1)

/-- Nominal DEA efficiency never exceeds `1`: `deaEfficiency X Y t ≤ 1`. -/
theorem deaEfficiency_le_one {M N : ℕ} {C : Type*} [Fintype C]
    (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ) (t : C) :
    deaEfficiency X Y t ≤ 1 :=
  (isLeast_deaEfficiency X Y t).2
    ⟨etaHat t, etaHat_mem_deaFeasibleSet X Y t, deaCost_dotProduct_etaHat t⟩

/-- Characterization of nominal efficiency `deaEfficiency X Y t = 1` by `1 ≤ η (.inr 1)` across
`deaFeasibleSet X Y t`. -/
theorem deaEfficiency_eq_one_iff {M N : ℕ} {C : Type*} [Fintype C]
    (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ) (t : C) :
    deaEfficiency X Y t = 1 ↔ ∀ η ∈ deaFeasibleSet X Y t, 1 ≤ η (.inr 1) := by
  refine ⟨fun h η hη ↦ ?_, fun h ↦ le_antisymm (deaEfficiency_le_one X Y t) ?_⟩
  · have hle := (isLeast_deaEfficiency X Y t).2 ⟨η, hη, rfl⟩
    dsimp only at hle
    rwa [h, deaCost_dotProduct] at hle
  · obtain ⟨η, hη, hval⟩ := (isLeast_deaEfficiency X Y t).1
    dsimp only at hval
    rw [← hval, deaCost_dotProduct]
    exact h η hη

/-! ### Concomitant uncertainty structure and illustrative two-object example -/

/-- Concomitant uncertainty matrix $R_i = [R'_i \mid R''_i]$ for row `i : Fin M ⊕ Fin N` and target
object `t : C`, duplicating the negated `t`-column of `R' i` into `.inr 0` for output rows
(`Sum.inl m`) and into `.inr 1` for input rows (`Sum.inr n`). -/
@[nolint defsWithUnderscore]
def uncertaintyMatrix {M N : ℕ} {C : Type*} {ρ : Fin M ⊕ Fin N → Type*}
    (R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ) (t : C) :
    ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) (C ⊕ Fin 2) ℝ
  | .inl m => Matrix.of fun r j ↦ match j with
      | .inl s => R' (.inl m) r s
      | .inr k => if k = 0 then -R' (.inl m) r t else 0
  | .inr n => Matrix.of fun r j ↦ match j with
      | .inl s => R' (.inr n) r s
      | .inr k => if k = 0 then 0 else -R' (.inr n) r t

/-- Definitional unfolding of `uncertaintyMatrix` on an output row `.inl m`. -/
theorem uncertaintyMatrix_inl_def {M N : ℕ} {C : Type*} {ρ : Fin M ⊕ Fin N → Type*}
    (R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ) (t : C) (m : Fin M) :
    uncertaintyMatrix R' t (.inl m) = Matrix.of fun r j ↦ match j with
      | .inl s => R' (.inl m) r s
      | .inr k => if k = 0 then -R' (.inl m) r t else 0 := by rfl

/-- Definitional unfolding of `uncertaintyMatrix` on an input row `.inr n`. -/
theorem uncertaintyMatrix_inr_def {M N : ℕ} {C : Type*} {ρ : Fin M ⊕ Fin N → Type*}
    (R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ) (t : C) (n : Fin N) :
    uncertaintyMatrix R' t (.inr n) = Matrix.of fun r j ↦ match j with
      | .inl s => R' (.inr n) r s
      | .inr k => if k = 0 then 0 else -R' (.inr n) r t := by rfl

/-- Output-row, object-column entry of `uncertaintyMatrix`. -/
@[simp, grind =] theorem uncertaintyMatrix_inl_inl {M N : ℕ} {C : Type*} {ρ : Fin M ⊕ Fin N → Type*}
    (R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ) (t : C) (m : Fin M) (r : ρ (.inl m)) (s : C) :
    uncertaintyMatrix R' t (.inl m) r (.inl s) = R' (.inl m) r s := by rfl

/-- Output-row, `.inr 0` entry of `uncertaintyMatrix`: `-R' (.inl m) r t`. -/
@[simp, grind =] theorem uncertaintyMatrix_inl_inr_zero {M N : ℕ} {C : Type*}
    {ρ : Fin M ⊕ Fin N → Type*} (R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ) (t : C)
    (m : Fin M) (r : ρ (.inl m)) :
    uncertaintyMatrix R' t (.inl m) r (.inr 0) = -R' (.inl m) r t := by rfl

/-- Output-row, `.inr 1` entry of `uncertaintyMatrix`: `0`. -/
@[simp, grind =] theorem uncertaintyMatrix_inl_inr_one {M N : ℕ} {C : Type*}
    {ρ : Fin M ⊕ Fin N → Type*} (R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ) (t : C)
    (m : Fin M) (r : ρ (.inl m)) :
    uncertaintyMatrix R' t (.inl m) r (.inr 1) = 0 := by rfl

/-- Input-row, object-column entry of `uncertaintyMatrix`. -/
@[simp, grind =] theorem uncertaintyMatrix_inr_inl {M N : ℕ} {C : Type*} {ρ : Fin M ⊕ Fin N → Type*}
    (R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ) (t : C) (n : Fin N) (r : ρ (.inr n)) (s : C) :
    uncertaintyMatrix R' t (.inr n) r (.inl s) = R' (.inr n) r s := by rfl

/-- Input-row, `.inr 0` entry of `uncertaintyMatrix`: `0`. -/
@[simp, grind =] theorem uncertaintyMatrix_inr_inr_zero {M N : ℕ} {C : Type*}
    {ρ : Fin M ⊕ Fin N → Type*} (R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ) (t : C)
    (n : Fin N) (r : ρ (.inr n)) :
    uncertaintyMatrix R' t (.inr n) r (.inr 0) = 0 := by rfl

/-- Input-row, `.inr 1` entry of `uncertaintyMatrix`: `-R' (.inr n) r t`. -/
@[simp, grind =] theorem uncertaintyMatrix_inr_inr_one {M N : ℕ} {C : Type*}
    {ρ : Fin M ⊕ Fin N → Type*} (R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ) (t : C)
    (n : Fin N) (r : ρ (.inr n)) :
    uncertaintyMatrix R' t (.inr n) r (.inr 1) = -R' (.inr n) r t := by rfl

/-- Concomitant structure ensures `uncertaintyMatrix R' t i *ᵥ etaHat t = 0` for every row `i`. -/
@[simp, grind =] theorem uncertaintyMatrix_mulVec_etaHat {M N : ℕ} {C : Type*} [Fintype C]
    {ρ : Fin M ⊕ Fin N → Type*} (R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ) (t : C)
    (i : Fin M ⊕ Fin N) :
    uncertaintyMatrix R' t i *ᵥ etaHat t = 0 := by
  rcases i with m | n <;> ext r <;>
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, sum_mul_etaHat_inl]

/-- Zero `R'` matrices yield a zero `uncertaintyMatrix`. -/
@[simp, grind =] theorem uncertaintyMatrix_zero {M N : ℕ} {C : Type*} {ρ : Fin M ⊕ Fin N → Type*}
    (t : C) (i : Fin M ⊕ Fin N) :
    uncertaintyMatrix (fun i ↦ (0 : Matrix (ρ i) C ℝ)) t i = 0 := by
  rcases i with m | n <;> ext r (s | k) <;> (try fin_cases k) <;> simp

/-- Structural factorization: left-multiplying `uncertaintyMatrix R' t i` by `w` equals
left-multiplying the identity-uncertainty matrix `[I | R''_i]` by `w ᵥ* R' i`. -/
theorem vecMul_uncertaintyMatrix_eq {M N : ℕ} {C : Type*} [Fintype C]
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    (R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ) (t : C) (i : Fin M ⊕ Fin N) (w : ρ i → ℝ) :
    w ᵥ* uncertaintyMatrix R' t i = (w ᵥ* R' i) ᵥ*
      uncertaintyMatrix (ρ := fun _ ↦ C) (fun _ ↦ by classical exact 1) t i := by
  classical
  rcases i with m | n <;> ext (s | k) <;> (try fin_cases k) <;>
    simp [Matrix.vecMul, dotProduct, Matrix.one_apply]

/-- Input data matrix $X^s = \begin{bmatrix} 1.2 & 0.8 \end{bmatrix}$ of the illustrative
two-object category. -/
@[nolint defsWithUnderscore]
noncomputable def exampleInputs : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![6 / 5, 4 / 5]]

/-- Output data matrix $Y^s = \begin{bmatrix} 0.9 & 0.5 \\ 0.6 & 0.7 \end{bmatrix}$ of the
illustrative two-object category. -/
@[nolint defsWithUnderscore]
noncomputable def exampleOutputs : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![9 / 10, 1 / 2], ![3 / 5, 7 / 10]]

/-- Concrete verification of the $3 \times 4$ matrix $A^2$ for the second object (`t = 1`) in the
illustrative two-object category. -/
theorem deaMatrix_example :
    deaMatrix exampleInputs exampleOutputs 1 = Matrix.of fun
      | .inl 0, .inl 0 => -9 / 10 | .inl 0, .inl 1 => -1 / 2
      | .inl 0, .inr 0 => 1 / 2 | .inl 0, .inr 1 => 0
      | .inl 1, .inl 0 => -3 / 5 | .inl 1, .inl 1 => -7 / 10
      | .inl 1, .inr 0 => 7 / 10 | .inl 1, .inr 1 => 0
      | .inr 0, .inl 0 => 6 / 5 | .inr 0, .inl 1 => 4 / 5
      | .inr 0, .inr 0 => 0 | .inr 0, .inr 1 => -4 / 5 := by
  ext (m | n) (s | k)
  · fin_cases m <;> fin_cases s <;> norm_num [deaMatrix, exampleOutputs]
  · fin_cases m <;> fin_cases k <;> norm_num [deaMatrix, exampleOutputs]
  · fin_cases n; fin_cases s <;> norm_num [deaMatrix, exampleInputs]
  · fin_cases n; fin_cases k <;> norm_num [deaMatrix, exampleInputs]

/-- Concrete verification of the concomitant identity-input uncertainty matrix
$R_3 = \begin{bmatrix} 1 & 0 & 0 & 0 \\ 0 & 1 & 0 & -1 \end{bmatrix}$ for object `t = 1`. -/
theorem uncertaintyMatrix_example_input :
    uncertaintyMatrix (fun _ : Fin 2 ⊕ Fin 1 ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 (.inr 0) =
      Matrix.of fun r j ↦ match r, j with
        | 0, .inl 0 => 1 | 0, .inl 1 => 0 | 0, .inr _ => 0
        | 1, .inl 0 => 0 | 1, .inl 1 => 1 | 1, .inr 0 => 0 | 1, .inr 1 => -1 := by
  ext r (s | k)
  · fin_cases r <;> fin_cases s <;> simp [uncertaintyMatrix]
  · fin_cases r <;> fin_cases k <;> simp [uncertaintyMatrix]

/-- Concrete verification of the perturbed input row
$A^2_3 + \sigma_3 u^T R_3 = [1.2 + \sigma_3 u_1,\, 0.8 + \sigma_3 u_2,\, 0,\, -0.8 - \sigma_3 u_2]$
for object `t = 1`. -/
theorem perturbed_input_row_example (σ₃ : ℝ) (u : Fin 2 → ℝ) :
    deaMatrix exampleInputs exampleOutputs 1 (.inr 0) +
        σ₃ • (u ᵥ*
          uncertaintyMatrix (fun _ : Fin 2 ⊕ Fin 1 ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 (.inr 0)) =
      fun
        | .inl 0 => 6 / 5 + σ₃ * u 0 | .inl 1 => 4 / 5 + σ₃ * u 1
        | .inr 0 => 0 | .inr 1 => -4 / 5 - σ₃ * u 1 := by
  ext (s | k)
  · fin_cases s <;> simp [exampleInputs, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  · fin_cases k
    · simp [exampleInputs, Matrix.vecMul, dotProduct]
    · simp [exampleInputs, Matrix.vecMul, dotProduct, Fin.sum_univ_two]; ring

/-! ### General uncertainty sets, ellipsoidal uDEA, and SOCP reformulation -/

/-- Ellipsoidal row uncertainty set
$\mathcal{U}^t_i(s) = \{ A^t_i + s \, u^T R_i \mid \|u\|_2 \le 1 \}$ for row `i` at scale `s`. -/
@[nolint defsWithUnderscore]
def rowUncertaintySet {M N : ℕ} {C : Type*}
    (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    (R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ) (t : C)
    (i : Fin M ⊕ Fin N) (s : ℝ) : Set (C ⊕ Fin 2 → ℝ) :=
  {a | ∃ u : EuclideanSpace ℝ (ρ i), ‖u‖ ≤ 1 ∧
    a = deaMatrix X Y t i + s • (u.ofLp ᵥ* uncertaintyMatrix R' t i)}

/-- Definitional unfolding of `rowUncertaintySet`. -/
theorem rowUncertaintySet_def {M N : ℕ} {C : Type*}
    (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    (R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ) (t : C) (i : Fin M ⊕ Fin N) (s : ℝ) :
    rowUncertaintySet X Y R' t i s = {a | ∃ u : EuclideanSpace ℝ (ρ i), ‖u‖ ≤ 1 ∧
      a = deaMatrix X Y t i + s • (u.ofLp ᵥ* uncertaintyMatrix R' t i)} := by rfl

/-- Membership characterization for `rowUncertaintySet`. -/
@[simp, grind =] theorem mem_rowUncertaintySet_iff {M N : ℕ} {C : Type*}
    {X : Matrix (Fin N) C ℝ} {Y : Matrix (Fin M) C ℝ}
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    {R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ} {t : C}
    {i : Fin M ⊕ Fin N} {s : ℝ} {a : C ⊕ Fin 2 → ℝ} :
    a ∈ rowUncertaintySet X Y R' t i s ↔ ∃ u : EuclideanSpace ℝ (ρ i), ‖u‖ ≤ 1 ∧
      a = deaMatrix X Y t i + s • (u.ofLp ᵥ* uncertaintyMatrix R' t i) := by rfl

/-- The nominal row `deaMatrix X Y t i` belongs to `rowUncertaintySet X Y R' t i s` for all `s`. -/
theorem deaMatrix_row_mem_rowUncertaintySet {M N : ℕ} {C : Type*}
    (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    (R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ) (t : C) (i : Fin M ⊕ Fin N) (s : ℝ) :
    deaMatrix X Y t i ∈ rowUncertaintySet X Y R' t i s := by
  rw [mem_rowUncertaintySet_iff]; exact ⟨0, by simp, by simp⟩

/-- At scale `0`, `rowUncertaintySet` collapses to the singleton `{deaMatrix X Y t i}`. -/
@[simp, grind =] theorem rowUncertaintySet_zero {M N : ℕ} {C : Type*}
    (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    (R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ) (t : C) (i : Fin M ⊕ Fin N) :
    rowUncertaintySet X Y R' t i 0 = {deaMatrix X Y t i} := by
  ext a
  exact ⟨by rintro ⟨u, _, rfl⟩; simp, by rintro rfl; exact deaMatrix_row_mem_rowUncertaintySet ..⟩

/-- Monotonicity of `rowUncertaintySet` with respect to nonnegative uncertainty scales
`0 ≤ s' ≤ s''`. -/
theorem rowUncertaintySet_mono {M N : ℕ} {C : Type*}
    (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    (R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ) (t : C) (i : Fin M ⊕ Fin N)
    {s' s'' : ℝ} (hs' : 0 ≤ s') (hle : s' ≤ s'') :
    rowUncertaintySet X Y R' t i s' ⊆ rowUncertaintySet X Y R' t i s'' := by
  intro a ha
  rw [mem_rowUncertaintySet_iff] at ha
  rcases ha with ⟨u, hu, rfl⟩
  by_cases hs'' : s'' = 0
  · have hs'0 : s' = 0 := le_antisymm (hs'' ▸ hle) hs'
    subst hs'' hs'0
    simp
  · have hs''_pos : 0 < s'' := lt_of_le_of_ne (hs'.trans hle) (Ne.symm hs'')
    rw [mem_rowUncertaintySet_iff]
    refine ⟨(s' / s'') • u, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (div_nonneg hs' hs''_pos.le)]
      have hdiv : s' / s'' ≤ 1 := (div_le_one hs''_pos).mpr hle
      nlinarith [norm_nonneg u]
    · have hofLp : ((s' / s'') • u).ofLp = (s' / s'') • u.ofLp := rfl
      rw [hofLp, Matrix.smul_vecMul, smul_smul, mul_div_cancel₀ _ hs'']

/-- Robust feasible set $\{ \eta \mid \forall i,\, \forall a \in U_i,\, a \cdot \eta \le 0,\,
B \eta = e,\, \eta \ge 0 \}$ for a general row-uncertainty family `U : ι → Set (C ⊕ Fin 2 → ℝ)`. -/
@[nolint defsWithUnderscore]
def generalRobustFeasibleSet {C ι : Type*} [Fintype C]
    (U : ι → Set (C ⊕ Fin 2 → ℝ)) : Set (C ⊕ Fin 2 → ℝ) :=
  {η | (∀ i, ∀ a ∈ U i, a ⬝ᵥ η ≤ 0) ∧ deaB C *ᵥ η = deaRhs ∧ 0 ≤ η}

/-- Definitional unfolding of `generalRobustFeasibleSet`. -/
theorem generalRobustFeasibleSet_def {C ι : Type*} [Fintype C] (U : ι → Set (C ⊕ Fin 2 → ℝ)) :
    generalRobustFeasibleSet U =
      {η | (∀ i, ∀ a ∈ U i, a ⬝ᵥ η ≤ 0) ∧ deaB C *ᵥ η = deaRhs ∧ 0 ≤ η} := by rfl

/-- Membership characterization for `generalRobustFeasibleSet`. -/
@[simp, grind =] theorem mem_generalRobustFeasibleSet_iff {C ι : Type*} [Fintype C]
    {U : ι → Set (C ⊕ Fin 2 → ℝ)} {η : C ⊕ Fin 2 → ℝ} :
    η ∈ generalRobustFeasibleSet U ↔
      (∀ i, ∀ a ∈ U i, a ⬝ᵥ η ≤ 0) ∧ deaB C *ᵥ η = deaRhs ∧ 0 ≤ η := by rfl

/-- Antitonicity of `generalRobustFeasibleSet`: enlarging row uncertainty sets shrinks the feasible
region. -/
theorem generalRobustFeasibleSet_anti {C ι : Type*} [Fintype C]
    {U' U'' : ι → Set (C ⊕ Fin 2 → ℝ)} (hsub : ∀ i, U' i ⊆ U'' i) :
    generalRobustFeasibleSet U'' ⊆ generalRobustFeasibleSet U' := by
  intro η h
  rw [mem_generalRobustFeasibleSet_iff] at h ⊢
  exact ⟨fun i a ha ↦ h.1 i a (hsub i ha), h.2.1, h.2.2⟩

/-- Robust efficiency score $\min \{ c^T \eta \mid \eta \in \text{generalRobustFeasibleSet } U \}$
associated with an arbitrary collection of row uncertainty sets `U`. -/
@[nolint defsWithUnderscore]
noncomputable def generalRobustEfficiency {C ι : Type*} [Fintype C]
    (U : ι → Set (C ⊕ Fin 2 → ℝ)) : ℝ :=
  sInf ((fun η ↦ deaCost C ⬝ᵥ η) '' generalRobustFeasibleSet U)

/-- Definitional unfolding of `generalRobustEfficiency`. -/
theorem generalRobustEfficiency_def {C ι : Type*} [Fintype C] (U : ι → Set (C ⊕ Fin 2 → ℝ)) :
    generalRobustEfficiency U = sInf ((fun η ↦ deaCost C ⬝ᵥ η) '' generalRobustFeasibleSet U) :=
  by rfl

/-- Whenever `etaHat t` is feasible for `U`, `generalRobustEfficiency U` is attained as the least
element of the objective values over `generalRobustFeasibleSet U`. -/
theorem isLeast_generalRobustEfficiency {C ι : Type*} [Fintype C]
    {U : ι → Set (C ⊕ Fin 2 → ℝ)} {t : C} (hfeas : etaHat t ∈ generalRobustFeasibleSet U) :
    IsLeast ((fun η ↦ deaCost C ⬝ᵥ η) '' generalRobustFeasibleSet U)
      (generalRobustEfficiency U) := by
  have hclosed : IsClosed (generalRobustFeasibleSet U) := by
    have hU : {η : C ⊕ Fin 2 → ℝ | ∀ i, ∀ a ∈ U i, a ⬝ᵥ η ≤ 0} =
        ⋂ i : ι, ⋂ a : C ⊕ Fin 2 → ℝ, ⋂ (_ : a ∈ U i), {η | a ⬝ᵥ η ≤ 0} := by ext η; simp
    have hdecomp : generalRobustFeasibleSet U =
        {η | ∀ i, ∀ a ∈ U i, a ⬝ᵥ η ≤ 0} ∩ {η | deaB C *ᵥ η = deaRhs ∧ 0 ≤ η} := rfl
    rw [hdecomp, hU]
    refine IsClosed.inter ?_ isClosed_deaSimplex
    exact isClosed_iInter fun _ ↦ isClosed_iInter fun a ↦ isClosed_iInter fun _ ↦
      isClosed_le (continuous_dotProduct_const a) continuous_const
  exact isLeast_deaCost_of_isClosed hclosed (fun _ h ↦ h.2) hfeas (etaHat_inr t 1).le

/-- Nonnegativity of `generalRobustEfficiency U` whenever `etaHat t` is feasible. -/
theorem generalRobustEfficiency_nonneg {C ι : Type*} [Fintype C]
    {U : ι → Set (C ⊕ Fin 2 → ℝ)} {t : C} (hfeas : etaHat t ∈ generalRobustFeasibleSet U) :
    0 ≤ generalRobustEfficiency U := by
  obtain ⟨η, hη, hval⟩ := (isLeast_generalRobustEfficiency hfeas).1
  rw [mem_generalRobustFeasibleSet_iff] at hη
  dsimp only at hval
  rw [← hval, deaCost_dotProduct]
  exact hη.2.2 (.inr 1)

/-- General monotonicity and upper-bound law: if `U' i ⊆ U'' i` for every `i` and `etaHat t` is
feasible for `U''`, then `generalRobustEfficiency U' ≤ generalRobustEfficiency U''` and
`generalRobustEfficiency U'' ≤ 1`. -/
theorem generalRobustEfficiency_mono_and_le_one {C ι : Type*} [Fintype C]
    {U' U'' : ι → Set (C ⊕ Fin 2 → ℝ)} {t : C}
    (hsub : ∀ i, U' i ⊆ U'' i) (hfeas : etaHat t ∈ generalRobustFeasibleSet U'') :
    generalRobustEfficiency U' ≤ generalRobustEfficiency U'' ∧
      generalRobustEfficiency U'' ≤ 1 := by
  have hLeast' := isLeast_generalRobustEfficiency (generalRobustFeasibleSet_anti hsub hfeas)
  have hLeast'' := isLeast_generalRobustEfficiency hfeas
  refine ⟨?_, hLeast''.2 ⟨etaHat t, hfeas, deaCost_dotProduct_etaHat t⟩⟩
  obtain ⟨η, hη, hval⟩ := hLeast''.1
  exact hval ▸ hLeast'.2 ⟨η, generalRobustFeasibleSet_anti hsub hη, rfl⟩

/-- Characterization of `generalRobustEfficiency U = 1` when `etaHat t` is feasible. -/
theorem generalRobustEfficiency_eq_one_iff {C ι : Type*} [Fintype C]
    {U : ι → Set (C ⊕ Fin 2 → ℝ)} {t : C} (hfeas : etaHat t ∈ generalRobustFeasibleSet U) :
    generalRobustEfficiency U = 1 ↔ ∀ η ∈ generalRobustFeasibleSet U, 1 ≤ η (.inr 1) := by
  have hLeast := isLeast_generalRobustEfficiency hfeas
  have hle1 : generalRobustEfficiency U ≤ 1 :=
    hLeast.2 ⟨etaHat t, hfeas, deaCost_dotProduct_etaHat t⟩
  refine ⟨fun h η hη ↦ ?_, fun h ↦ le_antisymm hle1 ?_⟩
  · have hle := hLeast.2 ⟨η, hη, rfl⟩
    dsimp only at hle
    rwa [h, deaCost_dotProduct] at hle
  · obtain ⟨η, hη, hval⟩ := hLeast.1
    dsimp only at hval
    rw [← hval, deaCost_dotProduct]
    exact h η hη

/-- Ellipsoidal robust DEA feasible set
$\{ \eta \mid \forall i,\, \forall \hat{A}^t_i \in \mathcal{U}^t_i(\sigma_i),\,
\hat{A}^t_i \eta \le 0,\, B \eta = e,\, \eta \ge 0 \}$. -/
@[nolint defsWithUnderscore]
def robustFeasibleSet {M N : ℕ} {C : Type*} [Fintype C]
    (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    (R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ) (t : C)
    (σ : EuclideanSpace ℝ (Fin M ⊕ Fin N)) : Set (C ⊕ Fin 2 → ℝ) :=
  generalRobustFeasibleSet (fun i ↦ rowUncertaintySet X Y R' t i (σ i))

/-- Definitional unfolding of `robustFeasibleSet`. -/
theorem robustFeasibleSet_def {M N : ℕ} {C : Type*} [Fintype C]
    (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    (R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ) (t : C)
    (σ : EuclideanSpace ℝ (Fin M ⊕ Fin N)) :
    robustFeasibleSet X Y R' t σ =
      generalRobustFeasibleSet (fun i ↦ rowUncertaintySet X Y R' t i (σ i)) := by rfl

/-- Membership characterization for `robustFeasibleSet`. -/
@[simp, grind =] theorem mem_robustFeasibleSet_iff {M N : ℕ} {C : Type*} [Fintype C]
    {X : Matrix (Fin N) C ℝ} {Y : Matrix (Fin M) C ℝ}
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    {R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ} {t : C}
    {σ : EuclideanSpace ℝ (Fin M ⊕ Fin N)} {η : C ⊕ Fin 2 → ℝ} :
    η ∈ robustFeasibleSet X Y R' t σ ↔
      (∀ i, ∀ a ∈ rowUncertaintySet X Y R' t i (σ i), a ⬝ᵥ η ≤ 0) ∧
        deaB C *ᵥ η = deaRhs ∧ 0 ≤ η := by rfl

/-- Second-order cone programming (SOCP) feasible set
$\{ \eta \mid \forall i,\, A^t_i \eta + \sigma_i \|R_i \eta\|_2 \le 0,\, B \eta = e,\,
\eta \ge 0 \}$. -/
@[nolint defsWithUnderscore]
def socpFeasibleSet {M N : ℕ} {C : Type*} [Fintype C]
    (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    (R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ) (t : C)
    (σ : EuclideanSpace ℝ (Fin M ⊕ Fin N)) : Set (C ⊕ Fin 2 → ℝ) :=
  {η | (∀ i, deaMatrix X Y t i ⬝ᵥ η +
        σ i * ‖WithLp.toLp 2 (uncertaintyMatrix R' t i *ᵥ η)‖ ≤ 0) ∧
      deaB C *ᵥ η = deaRhs ∧ 0 ≤ η}

/-- Definitional unfolding of `socpFeasibleSet`. -/
theorem socpFeasibleSet_def {M N : ℕ} {C : Type*} [Fintype C]
    (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    (R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ) (t : C)
    (σ : EuclideanSpace ℝ (Fin M ⊕ Fin N)) :
    socpFeasibleSet X Y R' t σ =
      {η | (∀ i, deaMatrix X Y t i ⬝ᵥ η +
            σ i * ‖WithLp.toLp 2 (uncertaintyMatrix R' t i *ᵥ η)‖ ≤ 0) ∧
          deaB C *ᵥ η = deaRhs ∧ 0 ≤ η} := by rfl

/-- Membership characterization for `socpFeasibleSet`. -/
@[simp, grind =] theorem mem_socpFeasibleSet_iff {M N : ℕ} {C : Type*} [Fintype C]
    {X : Matrix (Fin N) C ℝ} {Y : Matrix (Fin M) C ℝ}
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    {R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ} {t : C}
    {σ : EuclideanSpace ℝ (Fin M ⊕ Fin N)} {η : C ⊕ Fin 2 → ℝ} :
    η ∈ socpFeasibleSet X Y R' t σ ↔
      (∀ i, deaMatrix X Y t i ⬝ᵥ η +
          σ i * ‖WithLp.toLp 2 (uncertaintyMatrix R' t i *ᵥ η)‖ ≤ 0) ∧
        deaB C *ᵥ η = deaRhs ∧ 0 ≤ η := by rfl

private lemma perturbed_row_dotProduct {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : κ → ℝ) (s : ℝ) (u : ι → ℝ) (R : Matrix ι κ ℝ) (η : κ → ℝ) :
    (a + s • (u ᵥ* R)) ⬝ᵥ η = a ⬝ᵥ η + s * (u ⬝ᵥ (R *ᵥ η)) := by
  rw [add_dotProduct, smul_dotProduct, smul_eq_mul, ← Matrix.dotProduct_mulVec]

private lemma inner_toLp_eq_dotProduct {ι : Type*} [Fintype ι]
    (u : EuclideanSpace ℝ ι) (v : ι → ℝ) :
    inner ℝ (WithLp.toLp 2 v) u = u.ofLp ⬝ᵥ v := by
  simp [PiLp.inner_apply, dotProduct]

/-- **SOCP duality for ellipsoidal row uncertainty**: for every nonnegative uncertainty vector
`0 ≤ σ`, the robust feasible set coincides with its second-order cone reformulation. -/
theorem robustFeasibleSet_eq_socpFeasibleSet {M N : ℕ} {C : Type*} [Fintype C]
    (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    (R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ) (t : C)
    {σ : EuclideanSpace ℝ (Fin M ⊕ Fin N)} (hσ : 0 ≤ σ) :
    robustFeasibleSet X Y R' t σ = socpFeasibleSet X Y R' t σ := by
  ext η
  simp only [mem_robustFeasibleSet_iff, mem_socpFeasibleSet_iff]
  refine and_congr_left fun _ ↦ forall_congr' fun i ↦ ?_
  let w : EuclideanSpace ℝ (ρ i) := WithLp.toLp 2 (uncertaintyMatrix R' t i *ᵥ η)
  have hσi : 0 ≤ σ i := hσ i
  refine ⟨fun hrob ↦ ?_, fun hsocp a ha ↦ ?_⟩
  · by_cases hw : w = 0
    · simpa [w, hw] using
        hrob (deaMatrix X Y t i) (deaMatrix_row_mem_rowUncertaintySet X Y R' t i (σ i))
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
      let u : EuclideanSpace ℝ (ρ i) := ‖w‖⁻¹ • w
      have hu_norm : ‖u‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
      have ha : deaMatrix X Y t i + σ i • (u.ofLp ᵥ* uncertaintyMatrix R' t i) ∈
          rowUncertaintySet X Y R' t i (σ i) := by
        rw [mem_rowUncertaintySet_iff]; exact ⟨u, hu_norm, rfl⟩
      have hineq := hrob _ ha
      have hdot : u.ofLp ⬝ᵥ (uncertaintyMatrix R' t i *ᵥ η) = ‖w‖ := by
        rw [← inner_toLp_eq_dotProduct u (uncertaintyMatrix R' t i *ᵥ η)]
        change inner ℝ w (‖w‖⁻¹ • w) = ‖w‖
        rw [inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
          inv_mul_cancel₀ hw_pos.ne', one_mul]
      rw [perturbed_row_dotProduct (deaMatrix X Y t i) (σ i) u.ofLp
        (uncertaintyMatrix R' t i) η, hdot] at hineq
      exact hineq
  · rw [mem_rowUncertaintySet_iff] at ha
    rcases ha with ⟨u, hu, rfl⟩
    rw [perturbed_row_dotProduct (deaMatrix X Y t i) (σ i) u.ofLp
      (uncertaintyMatrix R' t i) η, ← inner_toLp_eq_dotProduct u (uncertaintyMatrix R' t i *ᵥ η)]
    have hcs : inner ℝ w u ≤ ‖w‖ :=
      (real_inner_le_norm w u).trans (mul_le_of_le_one_right (norm_nonneg w) hu)
    have hmul : σ i * inner ℝ w u ≤ σ i * ‖w‖ := mul_le_mul_of_nonneg_left hcs hσi
    linarith

/-- `etaHat t` belongs to `robustFeasibleSet X Y R' t σ` for every `σ`. -/
theorem etaHat_mem_robustFeasibleSet {M N : ℕ} {C : Type*} [Fintype C]
    (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    (R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ) (t : C)
    (σ : EuclideanSpace ℝ (Fin M ⊕ Fin N)) :
    etaHat t ∈ robustFeasibleSet X Y R' t σ := by
  rw [mem_robustFeasibleSet_iff]
  refine ⟨fun i a ha ↦ ?_, deaB_mulVec_etaHat t, etaHat_nonneg t⟩
  rw [mem_rowUncertaintySet_iff] at ha
  rcases ha with ⟨u, _, rfl⟩
  rw [perturbed_row_dotProduct (deaMatrix X Y t i) (σ i) u.ofLp (uncertaintyMatrix R' t i)
    (etaHat t), uncertaintyMatrix_mulVec_etaHat, dotProduct_zero, mul_zero,
    deaMatrix_row_dotProduct_etaHat, add_zero]

/-- `etaHat t` belongs to `socpFeasibleSet X Y R' t σ` for every `σ`. -/
theorem etaHat_mem_socpFeasibleSet {M N : ℕ} {C : Type*} [Fintype C]
    (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    (R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ) (t : C)
    (σ : EuclideanSpace ℝ (Fin M ⊕ Fin N)) :
    etaHat t ∈ socpFeasibleSet X Y R' t σ := by
  rw [mem_socpFeasibleSet_iff]
  refine ⟨fun i ↦ ?_, deaB_mulVec_etaHat t, etaHat_nonneg t⟩
  have h0 : WithLp.toLp 2 ((0 : ρ i → ℝ)) = (0 : EuclideanSpace ℝ (ρ i)) := rfl
  rw [deaMatrix_row_dotProduct_etaHat, uncertaintyMatrix_mulVec_etaHat, h0, norm_zero, mul_zero,
    add_zero]

/-- At `σ = 0`, `robustFeasibleSet` coincides with `deaFeasibleSet`. -/
@[simp, grind =] theorem robustFeasibleSet_zero {M N : ℕ} {C : Type*} [Fintype C]
    (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    (R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ) (t : C) :
    robustFeasibleSet X Y R' t 0 = deaFeasibleSet X Y t := by
  ext η
  simp [mem_robustFeasibleSet_iff, Pi.le_def, Matrix.mulVec]

/-- Ellipsoidal robust DEA efficiency score $\mathcal{E}^t(\sigma)$ for object `t` at uncertainty
scale vector `σ : EuclideanSpace ℝ (Fin M ⊕ Fin N)`. -/
@[nolint defsWithUnderscore]
noncomputable def robustEfficiency {M N : ℕ} {C : Type*} [Fintype C]
    (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    (R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ) (t : C)
    (σ : EuclideanSpace ℝ (Fin M ⊕ Fin N)) : ℝ :=
  generalRobustEfficiency (fun i ↦ rowUncertaintySet X Y R' t i (σ i))

/-- Definitional unfolding of `robustEfficiency`. -/
theorem robustEfficiency_def {M N : ℕ} {C : Type*} [Fintype C]
    (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    (R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ) (t : C)
    (σ : EuclideanSpace ℝ (Fin M ⊕ Fin N)) :
    robustEfficiency X Y R' t σ =
      generalRobustEfficiency (fun i ↦ rowUncertaintySet X Y R' t i (σ i)) := by rfl

/-- For `0 ≤ σ`, `robustEfficiency` equals the infimum over `socpFeasibleSet`. -/
theorem robustEfficiency_eq_sInf_socpFeasibleSet {M N : ℕ} {C : Type*} [Fintype C]
    (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    (R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ) (t : C)
    {σ : EuclideanSpace ℝ (Fin M ⊕ Fin N)} (hσ : 0 ≤ σ) :
    robustEfficiency X Y R' t σ =
      sInf ((fun η ↦ deaCost C ⬝ᵥ η) '' socpFeasibleSet X Y R' t σ) := by
  rw [robustEfficiency_def, generalRobustEfficiency_def, ← robustFeasibleSet_def,
    robustFeasibleSet_eq_socpFeasibleSet X Y R' t hσ]

/-- `robustEfficiency X Y R' t σ` is attained as the minimum over `robustFeasibleSet`. -/
theorem isLeast_robustEfficiency {M N : ℕ} {C : Type*} [Fintype C]
    (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    (R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ) (t : C)
    (σ : EuclideanSpace ℝ (Fin M ⊕ Fin N)) :
    IsLeast ((fun η ↦ deaCost C ⬝ᵥ η) '' robustFeasibleSet X Y R' t σ)
      (robustEfficiency X Y R' t σ) :=
  isLeast_generalRobustEfficiency (etaHat_mem_robustFeasibleSet X Y R' t σ)

/-- For `0 ≤ σ`, `robustEfficiency X Y R' t σ` is attained over `socpFeasibleSet`. -/
theorem isLeast_socpFeasibleSet {M N : ℕ} {C : Type*} [Fintype C]
    (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    (R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ) (t : C)
    {σ : EuclideanSpace ℝ (Fin M ⊕ Fin N)} (hσ : 0 ≤ σ) :
    IsLeast ((fun η ↦ deaCost C ⬝ᵥ η) '' socpFeasibleSet X Y R' t σ)
      (robustEfficiency X Y R' t σ) := by
  rw [← robustFeasibleSet_eq_socpFeasibleSet X Y R' t hσ]
  exact isLeast_robustEfficiency X Y R' t σ

/-- Robust efficiency is always nonnegative: `0 ≤ robustEfficiency X Y R' t σ`. -/
theorem robustEfficiency_nonneg {M N : ℕ} {C : Type*} [Fintype C]
    (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    (R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ) (t : C)
    (σ : EuclideanSpace ℝ (Fin M ⊕ Fin N)) :
    0 ≤ robustEfficiency X Y R' t σ :=
  generalRobustEfficiency_nonneg (etaHat_mem_robustFeasibleSet X Y R' t σ)

/-- Robust efficiency never exceeds `1`: `robustEfficiency X Y R' t σ ≤ 1`. -/
theorem robustEfficiency_le_one {M N : ℕ} {C : Type*} [Fintype C]
    (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    (R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ) (t : C)
    (σ : EuclideanSpace ℝ (Fin M ⊕ Fin N)) :
    robustEfficiency X Y R' t σ ≤ 1 :=
  (isLeast_robustEfficiency X Y R' t σ).2
    ⟨etaHat t, etaHat_mem_robustFeasibleSet X Y R' t σ, deaCost_dotProduct_etaHat t⟩

/-- `robustEfficiency X Y R' t σ = 1` if and only if every `η ∈ robustFeasibleSet X Y R' t σ`
satisfies `1 ≤ η (.inr 1)`. -/
theorem robustEfficiency_eq_one_iff {M N : ℕ} {C : Type*} [Fintype C]
    (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    (R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ) (t : C)
    (σ : EuclideanSpace ℝ (Fin M ⊕ Fin N)) :
    robustEfficiency X Y R' t σ = 1 ↔ ∀ η ∈ robustFeasibleSet X Y R' t σ, 1 ≤ η (.inr 1) :=
  generalRobustEfficiency_eq_one_iff (etaHat_mem_robustFeasibleSet X Y R' t σ)

/-- For `0 ≤ σ`, `robustEfficiency X Y R' t σ = 1` if and only if every
`η ∈ socpFeasibleSet X Y R' t σ` satisfies `1 ≤ η (.inr 1)`. -/
theorem robustEfficiency_eq_one_iff_socp {M N : ℕ} {C : Type*} [Fintype C]
    (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    (R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ) (t : C)
    {σ : EuclideanSpace ℝ (Fin M ⊕ Fin N)} (hσ : 0 ≤ σ) :
    robustEfficiency X Y R' t σ = 1 ↔ ∀ η ∈ socpFeasibleSet X Y R' t σ, 1 ≤ η (.inr 1) := by
  rw [robustEfficiency_eq_one_iff, robustFeasibleSet_eq_socpFeasibleSet X Y R' t hσ]

/-- At zero uncertainty `σ = 0`, `robustEfficiency` recovers the nominal `deaEfficiency`. -/
@[simp, grind =] theorem robustEfficiency_zero {M N : ℕ} {C : Type*} [Fintype C]
    (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    (R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ) (t : C) :
    robustEfficiency X Y R' t 0 = deaEfficiency X Y t := by
  rw [robustEfficiency_def, generalRobustEfficiency_def, ← robustFeasibleSet_def,
    robustFeasibleSet_zero, deaEfficiency_def]

/-- Monotonicity of `robustEfficiency` on the nonnegative orthant: if `0 ≤ σ' ≤ σ''`, then
`robustEfficiency X Y R' t σ' ≤ robustEfficiency X Y R' t σ''`. -/
theorem robustEfficiency_mono {M N : ℕ} {C : Type*} [Fintype C]
    (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    (R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ) (t : C)
    {σ' σ'' : EuclideanSpace ℝ (Fin M ⊕ Fin N)} (hσ' : 0 ≤ σ') (hle : σ' ≤ σ'') :
    robustEfficiency X Y R' t σ' ≤ robustEfficiency X Y R' t σ'' :=
  (generalRobustEfficiency_mono_and_le_one
    (fun i ↦ rowUncertaintySet_mono X Y R' t i (hσ' i) (hle i))
    (etaHat_mem_robustFeasibleSet X Y R' t σ'')).1

/-- Persistence of unit robust efficiency above a capable threshold: if `0 ≤ σ' ≤ σ''` and
`robustEfficiency X Y R' t σ' = 1`, then `robustEfficiency X Y R' t σ'' = 1`. -/
theorem robustEfficiency_eq_one_of_le {M N : ℕ} {C : Type*} [Fintype C]
    (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    (R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ) (t : C)
    {σ' σ'' : EuclideanSpace ℝ (Fin M ⊕ Fin N)}
    (hσ' : 0 ≤ σ') (hle : σ' ≤ σ'') (heq : robustEfficiency X Y R' t σ' = 1) :
    robustEfficiency X Y R' t σ'' = 1 :=
  le_antisymm (robustEfficiency_le_one X Y R' t σ'')
    (heq ▸ robustEfficiency_mono X Y R' t hσ' hle)

/-! ### Euclidean operator norm, box capability, and full-column-rank capability -/

private noncomputable def matrixEuclideanCLM {m n : Type*} [Fintype n]
    (A : Matrix m n ℝ) : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m where
  toFun x := WithLp.toLp 2 (A *ᵥ x.ofLp)
  map_add' x y := by ext i; simp [Matrix.mulVec_add]
  map_smul' c x := by ext i; simp [Matrix.mulVec_smul]
  cont := by
    refine (PiLp.continuous_toLp 2 (fun _ : m ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
    change Continuous (fun x : EuclideanSpace ℝ n ↦ ∑ j : n, A i j * x.ofLp j)
    exact continuous_finset_sum_real Finset.univ fun j _ ↦
      show Continuous (fun x : EuclideanSpace ℝ n ↦ A i j * x.ofLp j) from
        continuous_mul.comp (continuous_const.prodMk
          ((continuous_apply j).comp (PiLp.continuous_ofLp 2 (fun _ : n ↦ ℝ))))

/-- Spectral ($\ell_2 \to \ell_2$) operator norm $\|A\|_2$ of a real matrix `A : Matrix m n ℝ`
acting as `x ↦ A *ᵥ x` from `EuclideanSpace ℝ n` to `EuclideanSpace ℝ m`. -/
@[nolint defsWithUnderscore]
noncomputable def matrixOpNorm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) : ℝ :=
  ‖matrixEuclideanCLM A‖

/-- Nonnegativity of `matrixOpNorm A`. -/
theorem matrixOpNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    0 ≤ matrixOpNorm A := by
  exact norm_nonneg (matrixEuclideanCLM A)

/-- Submultiplicative action bound `‖A *ᵥ x‖₂ ≤ matrixOpNorm A * ‖x‖₂` on `EuclideanSpace`. -/
theorem norm_toLp_mulVec_le {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ)
    (x : EuclideanSpace ℝ n) :
    ‖WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ≤ matrixOpNorm A * ‖x‖ := by
  exact ContinuousLinearMap.le_opNorm (matrixEuclideanCLM A) x

/-- The Euclidean operator norm of the zero matrix is `0`. -/
@[simp, grind =] theorem matrixOpNorm_zero {m n : Type*} [Fintype m] [Fintype n] :
    matrixOpNorm (0 : Matrix m n ℝ) = 0 := by
  have h0 : matrixEuclideanCLM (0 : Matrix m n ℝ) = 0 := by ext x i; simp [matrixEuclideanCLM]
  simp [matrixOpNorm, h0]

/-- Box-uncertainty row set
$\{ A^t_i + s \, u^T [I \mid R''_i] \mid \|u\|_\infty \le 1 \}$ for row `i` at scale `s`. -/
@[nolint defsWithUnderscore]
def boxRowUncertaintySet {M N : ℕ} {C : Type*} [Fintype C]
    (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ) (t : C)
    (i : Fin M ⊕ Fin N) (s : ℝ) : Set (C ⊕ Fin 2 → ℝ) :=
  {a | ∃ u : C → ℝ, (∀ c, |u c| ≤ 1) ∧
    a = deaMatrix X Y t i +
      s • (u ᵥ* uncertaintyMatrix (ρ := fun _ ↦ C) (fun _ ↦ by classical exact 1) t i)}

/-- Definitional unfolding of `boxRowUncertaintySet`. -/
theorem boxRowUncertaintySet_def {M N : ℕ} {C : Type*} [Fintype C]
    (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ) (t : C) (i : Fin M ⊕ Fin N) (s : ℝ) :
    boxRowUncertaintySet X Y t i s = {a | ∃ u : C → ℝ, (∀ c, |u c| ≤ 1) ∧
      a = deaMatrix X Y t i +
        s • (u ᵥ* uncertaintyMatrix (ρ := fun _ ↦ C) (fun _ ↦ by classical exact 1) t i)} :=
  by rfl

/-- Membership characterization for `boxRowUncertaintySet`. -/
@[simp, grind =] theorem mem_boxRowUncertaintySet_iff {M N : ℕ} {C : Type*} [Fintype C]
    {X : Matrix (Fin N) C ℝ} {Y : Matrix (Fin M) C ℝ} {t : C}
    {i : Fin M ⊕ Fin N} {s : ℝ} {a : C ⊕ Fin 2 → ℝ} :
    a ∈ boxRowUncertaintySet X Y t i s ↔ ∃ u : C → ℝ, (∀ c, |u c| ≤ 1) ∧
      a = deaMatrix X Y t i +
        s • (u ᵥ* uncertaintyMatrix (ρ := fun _ ↦ C) (fun _ ↦ by classical exact 1) t i) :=
  by rfl

/-- `etaHat t` is feasible under box row uncertainty of any scale function `s`. -/
theorem etaHat_mem_boxRobustFeasibleSet {M N : ℕ} {C : Type*} [Fintype C]
    (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ) (t : C) (s : Fin M ⊕ Fin N → ℝ) :
    etaHat t ∈ generalRobustFeasibleSet (fun i ↦ boxRowUncertaintySet X Y t i (s i)) := by
  rw [mem_generalRobustFeasibleSet_iff]
  refine ⟨fun i a ha ↦ ?_, deaB_mulVec_etaHat t, etaHat_nonneg t⟩
  rw [mem_boxRowUncertaintySet_iff] at ha
  rcases ha with ⟨u, _, rfl⟩
  rw [perturbed_row_dotProduct (deaMatrix X Y t i) (s i) u _ (etaHat t),
    uncertaintyMatrix_mulVec_etaHat, dotProduct_zero, mul_zero,
    deaMatrix_row_dotProduct_etaHat, add_zero]

/-- **Box-uncertainty capability**: whenever there is at least one input characteristic (`0 < N`),
there exists a positive threshold `s₀ > 0` such that for every row-scale profile `s` satisfying
`∀ i, s₀ ≤ s i`, the box-uncertain robust efficiency score equals `1`. -/
theorem exists_boxRobustEfficiency_eq_one {M N : ℕ} {C : Type*} [Fintype C]
    (hN : 0 < N) (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ) (t : C) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : Fin M ⊕ Fin N → ℝ, (∀ i, s₀ ≤ s i) →
      generalRobustEfficiency (fun i ↦ boxRowUncertaintySet X Y t i (s i)) = 1 := by
  classical
  let n₀ : Fin N := ⟨0, hN⟩
  let B : ℝ := (∑ c : C, |X n₀ c|) + 1
  have hB_ge_one : 1 ≤ B :=
    le_add_of_nonneg_left (Finset.sum_nonneg fun c _ ↦ abs_nonneg (X n₀ c))
  have habs_le : ∀ c : C, |X n₀ c| ≤ B := fun c ↦
    (Finset.single_le_sum (fun d _ ↦ abs_nonneg (X n₀ d)) (Finset.mem_univ c)).trans
      (le_add_of_nonneg_right zero_le_one)
  refine ⟨4 * B, by linarith, fun s hs ↦ ?_⟩
  rw [generalRobustEfficiency_eq_one_iff (etaHat_mem_boxRobustFeasibleSet X Y t s)]
  intro η hη
  rw [mem_generalRobustFeasibleSet_iff] at hη
  rcases hη with ⟨hrob, hB_eq, hη0⟩
  obtain ⟨hsum, _⟩ := deaB_mulVec_eq_deaRhs_iff.mp hB_eq
  let u : C → ℝ := fun c ↦ if c = t then 1 / 2 else 1
  have hu : ∀ c : C, |u c| ≤ 1 := fun c ↦ by dsimp [u]; split_ifs <;> norm_num
  let Rbox := uncertaintyMatrix (ρ := fun _ ↦ C)
    (fun _ : Fin M ⊕ Fin N ↦ (1 : Matrix C C ℝ)) t (.inr n₀)
  let a : C ⊕ Fin 2 → ℝ := deaMatrix X Y t (.inr n₀) + s (.inr n₀) • (u ᵥ* Rbox)
  have ha : a ∈ boxRowUncertaintySet X Y t (.inr n₀) (s (.inr n₀)) := by
    rw [mem_boxRowUncertaintySet_iff]; exact ⟨u, hu, by simp [a, Rbox]⟩
  have hineq : a ⬝ᵥ η ≤ 0 := hrob (.inr n₀) a ha
  have hvec : (u ᵥ* Rbox) ⬝ᵥ η = (∑ c : C, u c * η (.inl c)) - u t * η (.inr 1) := by
    have hv : u ᵥ* Rbox = fun | .inl c => u c | .inr k => if k = 0 then 0 else -u t := by
      ext (c | k)
      · simp [Rbox, Matrix.vecMul, dotProduct, Matrix.one_apply]
      · fin_cases k <;> simp [Rbox, Matrix.vecMul, dotProduct, Matrix.one_apply]
    rw [hv]
    simp [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, sub_eq_add_neg]
  have hadot : a ⬝ᵥ η = (∑ c : C, (X n₀ c + s (.inr n₀) * u c) * η (.inl c)) -
      (X n₀ t + s (.inr n₀) * u t) * η (.inr 1) := by
    calc a ⬝ᵥ η
        = deaMatrix X Y t (.inr n₀) ⬝ᵥ η + s (.inr n₀) * ((u ᵥ* Rbox) ⬝ᵥ η) := by
            change (deaMatrix X Y t (.inr n₀) + s (.inr n₀) • (u ᵥ* Rbox)) ⬝ᵥ η = _
            rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
      _ = ((∑ c : C, X n₀ c * η (.inl c)) - X n₀ t * η (.inr 1)) +
            s (.inr n₀) * ((∑ c : C, u c * η (.inl c)) - u t * η (.inr 1)) := by
            rw [deaMatrix_inr_dotProduct, hvec]
      _ = ((∑ c : C, X n₀ c * η (.inl c)) + ∑ c : C, s (.inr n₀) * (u c * η (.inl c))) -
            (X n₀ t + s (.inr n₀) * u t) * η (.inr 1) := by
            rw [mul_sub, Finset.mul_sum]; ring
      _ = (∑ c : C, (X n₀ c + s (.inr n₀) * u c) * η (.inl c)) -
            (X n₀ t + s (.inr n₀) * u t) * η (.inr 1) := by
            congr 1; rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hs0 : 4 * B ≤ s (.inr n₀) := hs (.inr n₀)
  have hXt_lb : -B ≤ X n₀ t := neg_le_of_abs_le (habs_le t)
  have hXt_ub : X n₀ t ≤ B := le_of_abs_le (habs_le t)
  have hut : u t = 1 / 2 := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have hxt_pos : 0 < X n₀ t + s (.inr n₀) * u t := by rw [hut]; linarith
  have hxt_le : ∀ c : C, X n₀ t + s (.inr n₀) * u t ≤ X n₀ c + s (.inr n₀) * u c := by
    intro c
    by_cases hct : c = t
    · subst hct; exact le_rfl
    · have huc : u c = 1 := ite_eq_right_iff.mpr fun h ↦ absurd h hct
      have hXc_lb : -B ≤ X n₀ c := neg_le_of_abs_le (habs_le c)
      rw [hut, huc]; linarith
  have hsum_lb : X n₀ t + s (.inr n₀) * u t ≤
      ∑ c : C, (X n₀ c + s (.inr n₀) * u c) * η (.inl c) := by
    calc X n₀ t + s (.inr n₀) * u t
        = (X n₀ t + s (.inr n₀) * u t) * ∑ c : C, η (.inl c) := by rw [hsum, mul_one]
      _ = ∑ c : C, (X n₀ t + s (.inr n₀) * u t) * η (.inl c) := Finset.mul_sum _ _ _
      _ ≤ ∑ c : C, (X n₀ c + s (.inr n₀) * u c) * η (.inl c) :=
          Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_right (hxt_le c) (hη0 (.inl c))
  rw [hadot] at hineq
  have hprod : (X n₀ t + s (.inr n₀) * u t) * (1 - η (.inr 1)) ≤ 0 := by linarith
  linarith [nonpos_of_mul_nonpos_right hprod hxt_pos]

/-- Repaired $\ell_\infty$-to-$\ell_2$ norm bound: if `0 ≤ s` and `∀ c, |u c| ≤ 1`, then
`‖WithLp.toLp 2 (s • u)‖ ≤ √|C| * s`. -/
theorem norm_toLp_smul_le_sqrt_card {C : Type*} [Fintype C] {s : ℝ} (hs : 0 ≤ s)
    {u : C → ℝ} (hu : ∀ c, |u c| ≤ 1) :
    ‖WithLp.toLp 2 (s • u)‖ ≤ Real.sqrt (Fintype.card C : ℝ) * s := by
  let v : EuclideanSpace ℝ C := WithLp.toLp 2 (s • u)
  have hrhs : 0 ≤ Real.sqrt (Fintype.card C : ℝ) * s := mul_nonneg (Real.sqrt_nonneg _) hs
  rw [← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_sq hrhs]
  refine Real.sqrt_le_sqrt ?_
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg (Fintype.card C))]
  calc ∑ c : C, (v c) ^ 2 = ∑ c : C, (s * u c) ^ 2 := rfl
    _ ≤ ∑ _c : C, s ^ 2 := Finset.sum_le_sum fun c _ ↦ by
        have huc : (u c) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [hu c, abs_nonneg (u c)]
        rw [mul_pow]; exact mul_le_of_le_one_right (sq_nonneg s) huc
    _ = (Fintype.card C : ℝ) * s ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]

/-- Counterexample refuting the exponent bound `‖v‖₂ ≤ s ^ |C|` when `C = Fin 2` and `s = 1 / 2`:
for `u = (1, 1)`, `(1 / 2) ^ 2 = 1 / 4 < √2 / 2 = ‖s • u‖₂`. -/
theorem exists_linf_unit_norm_gt_pow_card :
    ∃ (s : ℝ) (u : Fin 2 → ℝ), 0 < s ∧ (∀ c, |u c| ≤ 1) ∧
      s ^ Fintype.card (Fin 2) < ‖WithLp.toLp 2 (s • u)‖ := by
  refine ⟨1 / 2, fun _ ↦ 1, by norm_num, fun _ ↦ by norm_num, ?_⟩
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ((1 / 2 : ℝ) • fun _ : Fin 2 ↦ (1 : ℝ))
  have hv_sq : ‖v‖ ^ 2 = 1 / 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change ((1 / 2 : ℝ) * 1) ^ 2 + ((1 / 2 : ℝ) * 1) ^ 2 = 1 / 2
    norm_num
  have hlt_sq : ((1 / 2 : ℝ) ^ Fintype.card (Fin 2)) ^ 2 < ‖v‖ ^ 2 := by
    rw [hv_sq, Fintype.card_fin]; norm_num
  nlinarith [norm_nonneg v]

private lemma pinv_mul_self_of_rank_eq_card {m C : Type*} [Fintype m] [Fintype C]
    [DecidableEq C] {A : Matrix m C ℝ} (hrank : A.rank = Fintype.card C) :
    A.pinv * A = 1 := by
  have hU : IsUnit (Aᴴ * A) := (Matrix.isUnit_conjTranspose_mul_self_iff_rank_eq_card A).mpr hrank
  have hinj : Function.Injective A.mulVec :=
    (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective A).mp hU
  have hdet : IsUnit (Aᴴ * A).det := (Matrix.isUnit_iff_isUnit_det _).mp hU
  rw [Matrix.pinv_eq_of_mulVec_injective hinj, Matrix.mul_assoc, (Aᴴ * A).nonsing_inv_mul hdet]

private lemma matrixOpNorm_transpose_pinv_pos {m C : Type*} [Fintype m] [Fintype C]
    {A : Matrix m C ℝ} (t : C) (hrank : A.rank = Fintype.card C) :
    0 < matrixOpNorm (A.pinv)ᵀ := by
  classical
  have hleft : A.pinv * A = 1 := pinv_mul_self_of_rank_eq_card hrank
  let e : EuclideanSpace ℝ C := WithLp.toLp 2 (fun c : C ↦ if c = t then (1 : ℝ) else 0)
  have hw_ne : WithLp.toLp 2 ((A.pinv)ᵀ *ᵥ e.ofLp) ≠ 0 := by
    intro hzero
    have hmul : (e.ofLp ᵥ* A.pinv) ᵥ* A = 0 := by
      have h0 : (A.pinv)ᵀ *ᵥ e.ofLp = 0 := congrArg WithLp.ofLp hzero
      rw [Matrix.mulVec_transpose] at h0
      rw [h0, Matrix.zero_vecMul]
    rw [Matrix.vecMul_vecMul, hleft, Matrix.vecMul_one] at hmul
    have ht := congrFun hmul t
    simp [e] at ht
  have hw_pos : 0 < ‖WithLp.toLp 2 ((A.pinv)ᵀ *ᵥ e.ofLp)‖ := norm_pos_iff.mpr hw_ne
  exact lt_of_not_ge fun hnonpos ↦ not_lt_of_ge
    ((norm_toLp_mulVec_le (A.pinv)ᵀ e).trans
      (mul_nonpos_of_nonpos_of_nonneg hnonpos (norm_nonneg e))) hw_pos

/-- **Pseudoinverse inclusion of box uncertainty into ellipsoidal uncertainty**: if `R' i` has full
column rank `(R' i).rank = Fintype.card C`, `0 < s₀`, and
`√|C| * s₀ * matrixOpNorm ((R' i).pinv)ᵀ ≤ s`, then
`boxRowUncertaintySet X Y t i s₀ ⊆ rowUncertaintySet X Y R' t i s`. -/
theorem boxRowUncertaintySet_subset_rowUncertaintySet {M N : ℕ} {C : Type*} [Fintype C]
    (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    (R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ) (t : C) (i : Fin M ⊕ Fin N)
    {s₀ s : ℝ} (hrank : (R' i).rank = Fintype.card C) (hs₀ : 0 < s₀)
    (hs : Real.sqrt (Fintype.card C : ℝ) * s₀ * matrixOpNorm ((R' i).pinv)ᵀ ≤ s) :
    boxRowUncertaintySet X Y t i s₀ ⊆ rowUncertaintySet X Y R' t i s := by
  classical
  have hsqrt_pos : 0 < Real.sqrt (Fintype.card C : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨t⟩))
  have hs_pos : 0 < s := lt_of_lt_of_le
    (mul_pos (mul_pos hsqrt_pos hs₀) (matrixOpNorm_transpose_pinv_pos t hrank)) hs
  have hleft : (R' i).pinv * R' i = 1 := pinv_mul_self_of_rank_eq_card hrank
  rintro a ⟨u₀, hu₀, rfl⟩
  let v : EuclideanSpace ℝ C := WithLp.toLp 2 (s₀ • u₀)
  let w : EuclideanSpace ℝ (ρ i) := WithLp.toLp 2 (((R' i).pinv)ᵀ *ᵥ v.ofLp)
  let u : EuclideanSpace ℝ (ρ i) := s⁻¹ • w
  rw [mem_rowUncertaintySet_iff]
  refine ⟨u, ?_, ?_⟩
  · have hv_le : ‖v‖ ≤ Real.sqrt (Fintype.card C : ℝ) * s₀ :=
      norm_toLp_smul_le_sqrt_card hs₀.le hu₀
    have hw_le : ‖w‖ ≤ matrixOpNorm ((R' i).pinv)ᵀ * (Real.sqrt (Fintype.card C : ℝ) * s₀) :=
      (norm_toLp_mulVec_le ((R' i).pinv)ᵀ v).trans
        (mul_le_mul_of_nonneg_left hv_le (matrixOpNorm_nonneg _))
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le)]
    calc s⁻¹ * ‖w‖
        ≤ s⁻¹ * (matrixOpNorm ((R' i).pinv)ᵀ * (Real.sqrt (Fintype.card C : ℝ) * s₀)) :=
          mul_le_mul_of_nonneg_left hw_le (inv_nonneg.mpr hs_pos.le)
      _ = (Real.sqrt (Fintype.card C : ℝ) * s₀ * matrixOpNorm ((R' i).pinv)ᵀ) / s := by ring
      _ ≤ 1 := (div_le_one hs_pos).mpr hs
  · congr 1
    have hsu : s • u.ofLp = v.ofLp ᵥ* (R' i).pinv := by
      change s • (s⁻¹ • (((R' i).pinv)ᵀ *ᵥ v.ofLp)) = v.ofLp ᵥ* (R' i).pinv
      rw [smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul, Matrix.mulVec_transpose]
    symm
    calc s • (u.ofLp ᵥ* uncertaintyMatrix R' t i)
        = (s • u.ofLp) ᵥ* uncertaintyMatrix R' t i := (Matrix.smul_vecMul _ _ _).symm
      _ = ((s • u.ofLp) ᵥ* R' i) ᵥ*
            uncertaintyMatrix (ρ := fun _ ↦ C) (fun _ ↦ by classical exact 1) t i :=
          vecMul_uncertaintyMatrix_eq R' t i (s • u.ofLp)
      _ = (v.ofLp ᵥ* ((R' i).pinv * R' i)) ᵥ*
            uncertaintyMatrix (ρ := fun _ ↦ C) (fun _ ↦ by classical exact 1) t i := by
          rw [hsu, ← Matrix.vecMul_vecMul v.ofLp (R' i).pinv (R' i)]
      _ = v.ofLp ᵥ* uncertaintyMatrix (ρ := fun _ ↦ C) (fun _ ↦ by classical exact 1) t i := by
          rw [hleft, Matrix.vecMul_one]
      _ = _ := by
          change (s₀ • u₀) ᵥ* _ = s₀ • (u₀ ᵥ* _)
          rw [Matrix.smul_vecMul]

/-- **Full-column-rank capability**: if `0 < N` and `(R' i).rank = Fintype.card C` for every row
`i : Fin M ⊕ Fin N`, then there exists a nonnegative threshold vector `σ₀ ≥ 0` such that
`robustEfficiency X Y R' t σ = 1` for all `σ ≥ σ₀`. -/
theorem exists_forall_ge_robustEfficiency_eq_one_of_rank_eq_card
    {M N : ℕ} {C : Type*} [Fintype C]
    (hN : 0 < N) (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    (R' : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) C ℝ) (t : C)
    (hrank : ∀ i, (R' i).rank = Fintype.card C) :
    ∃ σ₀ : EuclideanSpace ℝ (Fin M ⊕ Fin N), 0 ≤ σ₀ ∧
      ∀ σ : EuclideanSpace ℝ (Fin M ⊕ Fin N), σ₀ ≤ σ → robustEfficiency X Y R' t σ = 1 := by
  obtain ⟨s₀, hs₀, hbox⟩ := exists_boxRobustEfficiency_eq_one hN X Y t
  let σ₀ : EuclideanSpace ℝ (Fin M ⊕ Fin N) :=
    WithLp.toLp 2 fun i ↦ Real.sqrt (Fintype.card C : ℝ) * s₀ * matrixOpNorm ((R' i).pinv)ᵀ
  refine ⟨σ₀, fun _ ↦ mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hs₀.le) (matrixOpNorm_nonneg _),
    fun σ hσ ↦ ?_⟩
  have hsub : ∀ i, boxRowUncertaintySet X Y t i s₀ ⊆ rowUncertaintySet X Y R' t i (σ i) :=
    fun i ↦ boxRowUncertaintySet_subset_rowUncertaintySet X Y R' t i (hrank i) hs₀ (hσ i)
  obtain ⟨hle, hle1⟩ := generalRobustEfficiency_mono_and_le_one hsub
    (etaHat_mem_robustFeasibleSet X Y R' t σ)
  rw [hbox (fun _ ↦ s₀) (fun _ ↦ le_rfl)] at hle
  exact le_antisymm hle1 hle

/-- **Invertible-uncertainty capability corollary**: if `0 < N` and each square uncertainty block
`R' i : Matrix C C ℝ` is invertible (`IsUnit (R' i)`), then object `t` is capable of unit robust
efficiency for all sufficiently large `σ`. -/
theorem exists_forall_ge_robustEfficiency_eq_one_of_isUnit
    {M N : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    (hN : 0 < N) (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ)
    (R' : ∀ _ : Fin M ⊕ Fin N, Matrix C C ℝ) (t : C)
    (hunit : ∀ i, IsUnit (R' i)) :
    ∃ σ₀ : EuclideanSpace ℝ (Fin M ⊕ Fin N), 0 ≤ σ₀ ∧
      ∀ σ : EuclideanSpace ℝ (Fin M ⊕ Fin N), σ₀ ≤ σ → robustEfficiency X Y R' t σ = 1 := by
  refine exists_forall_ge_robustEfficiency_eq_one_of_rank_eq_card hN X Y R' t fun i ↦ ?_
  have hdet : IsUnit (R' i).det := (Matrix.isUnit_iff_isUnit_det _).mp (hunit i)
  have hdet2 : IsUnit ((R' i)ᴴ * R' i).det := by
    rw [Matrix.det_mul, Matrix.det_conjTranspose, star_trivial]
    exact hdet.mul hdet
  exact (Matrix.isUnit_conjTranspose_mul_self_iff_rank_eq_card (R' i)).mp
    ((Matrix.isUnit_iff_isUnit_det _).mpr hdet2)

/-- **Identity-uncertainty capability specialization**: when `0 < N` and every row uses the
identity uncertainty structure `R' i = 1`, every object `t` is capable of unit robust efficiency
for all sufficiently large `σ`. -/
theorem exists_forall_ge_robustEfficiency_eq_one_identity
    {M N : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    (hN : 0 < N) (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ) (t : C) :
    ∃ σ₀ : EuclideanSpace ℝ (Fin M ⊕ Fin N), 0 ≤ σ₀ ∧
      ∀ σ : EuclideanSpace ℝ (Fin M ⊕ Fin N), σ₀ ≤ σ →
        robustEfficiency X Y (fun _ : Fin M ⊕ Fin N ↦ (1 : Matrix C C ℝ)) t σ = 1 :=
  exists_forall_ge_robustEfficiency_eq_one_of_isUnit hN X Y _ t (fun _ ↦ isUnit_one)

/-! ### Hypothesis-sharpness witnesses -/

/-- When `R' = 0` on every row, `robustEfficiency` is identically equal to nominal `deaEfficiency`
for all `σ`. -/
@[simp, grind =] theorem robustEfficiency_zero_uncertainty {M N : ℕ} {C : Type*} [Fintype C]
    (X : Matrix (Fin N) C ℝ) (Y : Matrix (Fin M) C ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)] (t : C)
    (σ : EuclideanSpace ℝ (Fin M ⊕ Fin N)) :
    robustEfficiency X Y (fun i ↦ (0 : Matrix (ρ i) C ℝ)) t σ = deaEfficiency X Y t := by
  have hfeas : robustFeasibleSet X Y (fun i ↦ (0 : Matrix (ρ i) C ℝ)) t σ =
      deaFeasibleSet X Y t := by
    ext η
    have hrow : ∀ i, rowUncertaintySet X Y (fun i ↦ (0 : Matrix (ρ i) C ℝ)) t i (σ i) =
        {deaMatrix X Y t i} := fun i ↦ by
      ext a
      exact ⟨by rintro ⟨u, _, rfl⟩; simp,
        by rintro rfl; exact deaMatrix_row_mem_rowUncertaintySet ..⟩
    simp [mem_robustFeasibleSet_iff, hrow, Pi.le_def, Matrix.mulVec]
  rw [robustEfficiency_def, generalRobustEfficiency_def, ← robustFeasibleSet_def, hfeas,
    deaEfficiency_def]

/-- **Rank-condition sharpness witness**: on a two-object category (`C = Fin 2`, `M = 1`, `N = 1`)
containing a strictly inefficient object (`deaEfficiency X Y 1 < 1`), setting `R' = 0` (rank `0`)
yields `robustEfficiency X Y 0 1 σ < 1` for every `σ`, so capability fails without rank
assumptions on `R'`. -/
theorem exists_forall_robustEfficiency_zero_uncertainty_lt_one :
    ∃ (X : Matrix (Fin 1) (Fin 2) ℝ) (Y : Matrix (Fin 1) (Fin 2) ℝ),
      deaEfficiency X Y 1 < 1 ∧
        ∀ σ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1),
          robustEfficiency X Y (fun _ ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ)) 1 σ < 1 := by
  let X : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 2]]
  let Y : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 1]]
  let η : Fin 2 ⊕ Fin 2 → ℝ := fun
    | .inl 0 => 1 | .inl 1 => 0 | .inr 0 => 1 | .inr 1 => 1 / 2
  have hη : η ∈ deaFeasibleSet X Y 1 := by
    rw [mem_deaFeasibleSet_iff]
    refine ⟨?_, ?_, ?_⟩
    · rintro (m | n)
      · fin_cases m
        norm_num [Matrix.mulVec, deaMatrix_inl_dotProduct, Fin.sum_univ_two, X, Y, η]
      · fin_cases n
        norm_num [Matrix.mulVec, deaMatrix_inr_dotProduct, Fin.sum_univ_two, X, Y, η]
    · rw [deaB_mulVec_eq_deaRhs_iff]; norm_num [Fin.sum_univ_two, η]
    · rintro (s | k) <;> [fin_cases s; fin_cases k] <;> norm_num [η]
  have hlt : deaEfficiency X Y 1 < 1 := by
    have hle : deaEfficiency X Y 1 ≤ 1 / 2 := by
      simpa [deaCost_dotProduct, η] using (isLeast_deaEfficiency X Y 1).2 ⟨η, hη, rfl⟩
    linarith
  exact ⟨X, Y, hlt, fun σ ↦ by simpa using hlt⟩

/-- **Positive-input (`0 < N`) sharpness witness**: when `N = 0` (zero input characteristics),
`robustEfficiency X Y R' t σ = 0` for all `M`, `Y`, `R'`, `t`, and `σ` (even when every `R' i` has
full column rank, such as `M = 1` and `R' i = 1`). -/
theorem robustEfficiency_eq_zero_of_zero_inputs {M : ℕ} {C : Type*} [Fintype C]
    (X : Matrix (Fin 0) C ℝ) (Y : Matrix (Fin M) C ℝ)
    {ρ : Fin M ⊕ Fin 0 → Type*} [∀ i, Fintype (ρ i)]
    (R' : ∀ i : Fin M ⊕ Fin 0, Matrix (ρ i) C ℝ) (t : C)
    (σ : EuclideanSpace ℝ (Fin M ⊕ Fin 0)) :
    robustEfficiency X Y R' t σ = 0 := by
  let η₀ : C ⊕ Fin 2 → ℝ := fun
    | .inl s => etaHat t (.inl s) | .inr k => if k = 0 then 1 else 0
  have hη₀_feas : η₀ ∈ robustFeasibleSet X Y R' t σ := by
    rw [mem_robustFeasibleSet_iff]
    refine ⟨fun i a ha ↦ ?_, ?_, ?_⟩
    · rw [mem_rowUncertaintySet_iff] at ha
      rcases ha with ⟨u, _, rfl⟩
      rcases i with m | n
      · have hA : deaMatrix X Y t (.inl m) ⬝ᵥ η₀ = 0 := by
          simp [η₀, deaMatrix_inl_dotProduct, sum_mul_etaHat_inl]
        have hR : uncertaintyMatrix R' t (.inl m) *ᵥ η₀ = 0 := by
          ext r
          simp [η₀, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, sum_mul_etaHat_inl]
        rw [perturbed_row_dotProduct (deaMatrix X Y t (.inl m)) (σ (.inl m)) u.ofLp
          (uncertaintyMatrix R' t (.inl m)) η₀, hA, hR, dotProduct_zero, mul_zero, add_zero]
      · exact Fin.elim0 n
    · rw [deaB_mulVec_eq_deaRhs_iff]
      exact ⟨(deaB_mulVec_eq_deaRhs_iff.mp (deaB_mulVec_etaHat t)).1, rfl⟩
    · rintro (s | k)
      · exact etaHat_nonneg t (.inl s)
      · fin_cases k <;> norm_num [η₀]
  refine le_antisymm ?_ (robustEfficiency_nonneg X Y R' t σ)
  simpa [deaCost_dotProduct, η₀] using (isLeast_robustEfficiency X Y R' t σ).2 ⟨η₀, hη₀_feas, rfl⟩

end Papers.arxiv_2209_01052
