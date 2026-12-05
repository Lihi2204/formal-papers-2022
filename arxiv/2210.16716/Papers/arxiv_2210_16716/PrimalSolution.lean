module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yilong Chen, Haocheng Hua, Jie Xu,
   "Transmit Optimization for Multi-functional MIMO Systems Integrating Sensing, Communication,
   and Powering", arXiv:2210.16716, https://arxiv.org/abs/2210.16716. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.HermitianSemidefinite
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2210_16716.DualAnalysis
public import Papers.arxiv_2210_16716.DualSubspace
public import Papers.arxiv_2210_16716.EdgesAndP1
public import Papers.arxiv_2210_16716.SystemModel
public import Papers.arxiv_2210_16716.Vertices

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Instances.Matrix


/-!
# Slater Strong Duality, Optimal Primal Reconstruction, and Pareto Optimality for Problem `(P1)`

Formalizes primal attainment, Slater strong duality, Proposition 2 optimal transmit covariance
reconstruction, Remark 1 rank-deficient versus full-rank structure, and Pareto boundary
sufficiency in Sections III-B–C and IV-C of Yilong Chen, Haocheng Hua, and Jie Xu,
*"Transmit Optimization for Multi-functional MIMO Systems Integrating Sensing, Communication, and
Powering"* (`arXiv:2210.16716v1`):

1. **Schur-Reformulated Optimal Value, Compactness, and Primal Attainment**:
   - `p1SchurOptVal` and `bddAbove_achievableRate_p1SchurFeasible`: optimal value of the
     Schur-complement SDP reformulation of Problem `(P1)` and upper bound via `rmaxCov`.
   - `isCompact_posSemidef_trace_le` and `isCompact_p1SchurFeasible`: compactness of power-budgeted
     positive semidefinite matrices and the Schur-reformulated feasible set.
   - `continuousOn_achievableRate_posSemidef` and `exists_isMaxOn_p1SchurFeasible`: continuity of
     `achievableRate` on the PSD cone and Weierstrass primal attainment on `p1SchurFeasible`.
   - `p1Feasible_eq_p1SchurFeasible_of_forall_illumination`,
     `p1OptVal_eq_p1SchurOptVal_of_forall_illumination`, and
     `forall_illumination_of_invGammaS1_gt`: equivalence between `p1Feasible` and
     `p1SchurFeasible` (and their optimal values) under positive target illumination, together with
     an explicit ULA power-threshold criterion guaranteeing positive target illumination.

2. **Slater Strong Duality and Dual Attainment (Section IV)**:
   - `IsP1SlaterPoint`: strict primal feasibility for the Schur-complement SDP reformulation.
   - `strong_duality_p1_of_slater` and `p1OptVal_eq_p1DualOptVal_of_slater`: zero duality gap
     `p1DualOptVal = p1SchurOptVal` (`= p1OptVal`) and dual attainment in `p1DualDomain`, proved
     via finite-dimensional convex separation (`Convex.exists_ne_zero_forall_inner_nonneg`) on
     `Matrix.HermFrobenius (Fin 2)` and Fejér self-duality (`ProperCone.innerDual_hermPsdCone`).

3. **Proposition 2 (`\label{prop2}`, `\eqref{P1_opt}`) and Remark 1
   (Section IV-C)**:
   - `reconstructBlockCov` and block-extraction identities (`reconstructBlockCov_eq_fromCols_mul`,
     `conjTranspose_QNonnull_mul_reconstructBlockCov_mul_QNonnull`,
     `conjTranspose_QNonnull_mul_reconstructBlockCov_mul_QNull`,
     `conjTranspose_QNull_mul_reconstructBlockCov_mul_QNull`,
     `eq_reconstructBlockCov_of_isHermitian`, `dualOptCovZeroExt_eq_reconstructBlockCov`).
   - `nullspaceCompletionFeasible`, `prop2_optimal_iff_nullspaceCompletionFeasible`, and
     `exists_prop2_optimal_of_slater`: characterization and existence of global primal optima of
     Problem `(P1)` via `dualSubspaceOptCov` on the positive-eigenvalue subspace of `D*` and a
     nullspace completion feasibility problem for `(S_{10}^{\mathrm{opt}}, S_{00}^{\mathrm{opt}})`.
   - `compositeNullity_eq_zero_of_posDef`, `unique_optimal_eq_dualOptCovZeroExt_of_posDef`, and
     `achievableRate_reconstructBlockCov_eq_zeroExt` (Remark 1): when `D* ≻ 0`, the nullspace
     block vanishes (`M - r_p = 0`) and `dualOptCovZeroExt` is the unique global optimal
     covariance; in general, `(S_{10}, S_{00})` does not affect the ID communication rate.

4. **Vertex Metric Ordering and Pareto Sufficiency (Sections III-B–C)**:
   - `crb_cminCov_le_crb_rmaxCov`, `crb_cminCov_le_crb_emaxCov`,
     `harvestedEnergy_rmaxCov_le_emaxCov`, `achievableRate_emaxCov_le_rmaxCov`, and
     `achievableRate_cminCov_le_rmaxCov`: extremal metric inequalities among the three vertices
     `cminCov`, `rmaxCov`, and `emaxCov`.
   - `ceSchurFeasible_convex`: convexity of the Schur-complement C-E tradeoff edge feasible set.
   - `isParetoOptimal_of_p1_dual_pos`: dual-multiplier sufficiency for Pareto optimality on
     `creRegion` when `0 < λ*` and `0 < Re(z_1*)`.

## Main declarations

- `Papers.arxiv_2210_16716.p1SchurOptVal`, `Papers.arxiv_2210_16716.p1SchurOptVal_def`,
  `Papers.arxiv_2210_16716.bddAbove_achievableRate_p1SchurFeasible`,
  `Papers.arxiv_2210_16716.isCompact_posSemidef_trace_le`,
  `Papers.arxiv_2210_16716.isCompact_p1SchurFeasible`,
  `Papers.arxiv_2210_16716.continuousOn_achievableRate_posSemidef`,
  `Papers.arxiv_2210_16716.exists_isMaxOn_p1SchurFeasible`,
  `Papers.arxiv_2210_16716.p1Feasible_eq_p1SchurFeasible_of_forall_illumination`,
  `Papers.arxiv_2210_16716.p1OptVal_eq_p1SchurOptVal_of_forall_illumination`,
  `Papers.arxiv_2210_16716.forall_illumination_of_invGammaS1_gt`.
- `Papers.arxiv_2210_16716.IsP1SlaterPoint`, `Papers.arxiv_2210_16716.isP1SlaterPoint_def`,
  `Papers.arxiv_2210_16716.strong_duality_p1_of_slater`,
  `Papers.arxiv_2210_16716.p1OptVal_eq_p1DualOptVal_of_slater`.
- `Papers.arxiv_2210_16716.reconstructBlockCov`,
  `Papers.arxiv_2210_16716.reconstructBlockCov_def`,
  `Papers.arxiv_2210_16716.reconstructBlockCov_eq_fromCols_mul`,
  `Papers.arxiv_2210_16716.conjTranspose_QNonnull_mul_reconstructBlockCov_mul_QNonnull`,
  `Papers.arxiv_2210_16716.conjTranspose_QNonnull_mul_reconstructBlockCov_mul_QNull`,
  `Papers.arxiv_2210_16716.conjTranspose_QNull_mul_reconstructBlockCov_mul_QNull`,
  `Papers.arxiv_2210_16716.eq_reconstructBlockCov_of_isHermitian`,
  `Papers.arxiv_2210_16716.dualOptCovZeroExt_eq_reconstructBlockCov`,
  `Papers.arxiv_2210_16716.nullspaceCompletionFeasible`,
  `Papers.arxiv_2210_16716.nullspaceCompletionFeasible_def`,
  `Papers.arxiv_2210_16716.prop2_optimal_iff_nullspaceCompletionFeasible`,
  `Papers.arxiv_2210_16716.exists_prop2_optimal_of_slater`,
  `Papers.arxiv_2210_16716.compositeNullity_eq_zero_of_posDef`,
  `Papers.arxiv_2210_16716.unique_optimal_eq_dualOptCovZeroExt_of_posDef`,
  `Papers.arxiv_2210_16716.achievableRate_reconstructBlockCov_eq_zeroExt`.
- `Papers.arxiv_2210_16716.crb_cminCov_le_crb_rmaxCov`,
  `Papers.arxiv_2210_16716.crb_cminCov_le_crb_emaxCov`,
  `Papers.arxiv_2210_16716.harvestedEnergy_rmaxCov_le_emaxCov`,
  `Papers.arxiv_2210_16716.achievableRate_emaxCov_le_rmaxCov`,
  `Papers.arxiv_2210_16716.achievableRate_cminCov_le_rmaxCov`,
  `Papers.arxiv_2210_16716.ceSchurFeasible_convex`,
  `Papers.arxiv_2210_16716.isParetoOptimal_of_p1_dual_pos`.

## Source correspondence

Anchored to `ISACSWIPT.tex` (`arXiv:2210.16716v1`, Sections III-B–C,
IV, and IV-C):
- Section III-B–C (Vertex comparisons, C-E edge convexity, Pareto boundary):
  `crb_cminCov_le_crb_rmaxCov`, `crb_cminCov_le_crb_emaxCov`, `harvestedEnergy_rmaxCov_le_emaxCov`,
  `achievableRate_emaxCov_le_rmaxCov`, `achievableRate_cminCov_le_rmaxCov`,
  `ceSchurFeasible_convex`, `isParetoOptimal_of_p1_dual_pos`.
- Section IV (Slater strong duality): `IsP1SlaterPoint`, `strong_duality_p1_of_slater`,
  `p1OptVal_eq_p1DualOptVal_of_slater`.
- Section IV-C (`\label{prop2}`, `\eqref{P1_opt}`): `reconstructBlockCov`,
  `nullspaceCompletionFeasible`, `prop2_optimal_iff_nullspaceCompletionFeasible`,
  `exists_prop2_optimal_of_slater`, `compositeNullity_eq_zero_of_posDef`,
  `unique_optimal_eq_dualOptCovZeroExt_of_posDef`, `achievableRate_reconstructBlockCov_eq_zeroExt`.

## Formalization Notes

None in Section IV-C (Proposition 2 and Remark 1 hold as stated; positive target illumination
`0 < Re tr(A^H A S)` is made explicit wherever `CRB(S)` appears in `p1Feasible` so `0 / 0 = 0`
division totalization cannot occur).
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace Papers.arxiv_2210_16716

/-! ### Section 1: Schur-Reformulated Optimal Value, Compactness, and Primal Attainment -/

section PrimalCompactnessAndAttainment

/-- Optimal communication rate of the Schur-complement SDP reformulation of Problem `(P1)`. -/
noncomputable def p1SchurOptVal {NID NEH M : ℕ} (NS : ℕ)
    (H_ID : Matrix (Fin NID) (Fin M) ℂ) (H_EH : Matrix (Fin NEH) (Fin M) ℂ)
    (theta : ℝ) (alpha : ℂ) (L : ℕ) (sigmaSSq sigmaIDSq P GammaEH GammaS : ℝ) : ℝ :=
  sSup (achievableRate H_ID sigmaIDSq ''
    p1SchurFeasible NS H_EH theta alpha L sigmaSSq P GammaEH GammaS)

lemma p1SchurOptVal_def {NID NEH M : ℕ} (NS : ℕ)
    (H_ID : Matrix (Fin NID) (Fin M) ℂ) (H_EH : Matrix (Fin NEH) (Fin M) ℂ)
    (theta : ℝ) (alpha : ℂ) (L : ℕ) (sigmaSSq sigmaIDSq P GammaEH GammaS : ℝ) :
    p1SchurOptVal NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS =
      sSup (achievableRate H_ID sigmaIDSq ''
        p1SchurFeasible NS H_EH theta alpha L sigmaSSq P GammaEH GammaS) := rfl

private lemma sSup_image_eq_of_isMaxOn {α : Type*} {f : α → ℝ} {s : Set α} {x₀ : α}
    (hx₀ : x₀ ∈ s) (hmax : IsMaxOn f s x₀) : sSup (f '' s) = f x₀ := by
  refine le_antisymm ?_ (le_csSup ⟨f x₀, ?_⟩ ⟨x₀, hx₀, rfl⟩)
  · refine csSup_le ⟨f x₀, ⟨x₀, hx₀, rfl⟩⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hmax hx
  · rintro _ ⟨x, hx, rfl⟩
    exact hmax hx

/-- Upper boundedness of `achievableRate` on `p1SchurFeasible` when `0 < σ_ID²` and `0 ≤ P`,
bounded above by `achievableRate H_ID sigmaIDSq (rmaxCov H_ID sigmaIDSq P)`. -/
theorem bddAbove_achievableRate_p1SchurFeasible {NID NEH M : ℕ} (NS : ℕ)
    (H_ID : Matrix (Fin NID) (Fin M) ℂ) (H_EH : Matrix (Fin NEH) (Fin M) ℂ)
    (theta : ℝ) (alpha : ℂ) (L : ℕ) {sigmaSSq sigmaIDSq P : ℝ}
    (hsigmaID : 0 < sigmaIDSq) (hP : 0 ≤ P) (GammaEH GammaS : ℝ) :
    BddAbove (achievableRate H_ID sigmaIDSq ''
      p1SchurFeasible NS H_EH theta alpha L sigmaSSq P GammaEH GammaS) := by
  refine ⟨achievableRate H_ID sigmaIDSq (rmaxCov H_ID sigmaIDSq P), ?_⟩
  rintro r ⟨S, ⟨hS, _, _, htr⟩, rfl⟩
  exact isMaxOn_achievableRate_rmaxCov H_ID hsigmaID hP ⟨hS, htr⟩

private lemma posSemidef_normSq_entry_le {M : ℕ} {S : Matrix (Fin M) (Fin M) ℂ}
    (hS : S.PosSemidef) (i j : Fin M) :
    Complex.normSq (S i j) ≤ (S i i).re * (S j j).re := by
  let B : Matrix (Fin 2) (Fin 2) ℂ := S.submatrix ![i, j] ![i, j]
  have hB : B.PosSemidef := hS.submatrix ![i, j]
  have hSii : ((S i i).re : ℂ) = S i i :=
    Complex.conj_eq_iff_re.mp (by rw [← Complex.star_def]; exact hS.isHermitian.apply i i)
  have hSjj : ((S j j).re : ℂ) = S j j :=
    Complex.conj_eq_iff_re.mp (by rw [← Complex.star_def]; exact hS.isHermitian.apply j j)
  have hSji : S j i = star (S i j) := (hS.isHermitian.apply j i).symm
  have hmul : S i j * star (S i j) = ((Complex.normSq (S i j) : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.normSq_eq_norm_sq]
  have hdet : B.det = (((S i i).re * (S j j).re - Complex.normSq (S i j) : ℝ) : ℂ) := by
    rw [Matrix.det_fin_two]
    change S i i * S j j - S i j * S j i = _
    rw [hSji, hmul]
    conv_lhs => rw [← hSii, ← hSjj]
    push_cast; ring
  have hdet_nn : 0 ≤ B.det := hB.det_nonneg
  rw [hdet] at hdet_nn
  have hsub : 0 ≤ (S i i).re * (S j j).re - Complex.normSq (S i j) := by exact_mod_cast hdet_nn
  linarith

/-- Compactness of `{S : Matrix (Fin M) (Fin M) ℂ | S.PosSemidef ∧ (S.trace).re ≤ P}`. -/
theorem isCompact_posSemidef_trace_le (M : ℕ) (P : ℝ) :
    IsCompact {S : Matrix (Fin M) (Fin M) ℂ | S.PosSemidef ∧ (S.trace).re ≤ P} := by
  open scoped Matrix.Norms.Elementwise in
  have hcont_tr : Continuous fun S : Matrix (Fin M) (Fin M) ℂ ↦ (S.trace).re :=
    Complex.continuous_re.comp continuous_id.matrix_trace
  have hclosed : IsClosed {S : Matrix (Fin M) (Fin M) ℂ | S.PosSemidef ∧ (S.trace).re ≤ P} :=
    isClosed_setOfPred_posSemidef.inter (isClosed_le hcont_tr continuous_const)
  have hbdd : Bornology.IsBounded
      {S : Matrix (Fin M) (Fin M) ℂ | S.PosSemidef ∧ (S.trace).re ≤ P} := by
    refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨max P 0, ?_⟩
    rintro S ⟨hS, htr⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (Matrix.norm_le_iff (le_max_right P 0)).mpr fun i j ↦ ?_
    have hdiag_nn : ∀ k : Fin M, 0 ≤ (S k k).re := fun k ↦
      (RCLike.nonneg_iff.mp (hS.diag_nonneg (i := k))).1
    have htr_sum : (S.trace).re = ∑ k : Fin M, (S k k).re := by
      simp [Matrix.trace, Complex.re_sum]
    have hdiag_le : ∀ k : Fin M, (S k k).re ≤ max P 0 := fun k ↦
      ((Finset.single_le_sum (fun l _ ↦ hdiag_nn l) (Finset.mem_univ k)).trans
        (htr_sum ▸ htr)).trans (le_max_left P 0)
    have hnsq : ‖S i j‖ ^ 2 ≤ (max P 0) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, sq]
      exact (posSemidef_normSq_entry_le hS i j).trans
        (mul_le_mul (hdiag_le i) (hdiag_le j) (hdiag_nn j) (le_max_right P 0))
    nlinarith [norm_nonneg (S i j), le_max_right P 0]
  exact Metric.isCompact_iff_isClosed_bounded.mpr ⟨hclosed, hbdd⟩

/-- Compactness of the Schur-reformulated `(P1)` feasible set `p1SchurFeasible`. -/
theorem isCompact_p1SchurFeasible {NEH M : ℕ} (NS : ℕ)
    (H_EH : Matrix (Fin NEH) (Fin M) ℂ) (theta : ℝ) (alpha : ℂ) (L : ℕ)
    (sigmaSSq P GammaEH GammaS : ℝ) :
    IsCompact (p1SchurFeasible NS H_EH theta alpha L sigmaSSq P GammaEH GammaS) := by
  let invG : ℝ := sigmaSSq / (2 * Complex.normSq alpha * (L : ℝ) * GammaS)
  have hcont_E : Continuous fun S : Matrix (Fin M) (Fin M) ℂ ↦ harvestedEnergy H_EH S := by
    have heq : (fun S : Matrix (Fin M) (Fin M) ℂ ↦ harvestedEnergy H_EH S) =
        fun S ↦ (H_EH * S * H_EHᴴ).trace.re := by ext S; exact harvestedEnergy_def H_EH S
    rw [heq]; fun_prop
  have hcont_schur : Continuous fun S : Matrix (Fin M) (Fin M) ℂ ↦
      schurCrbMatrix (NS := NS) theta invG S := by
    refine continuous_matrix fun i j ↦ ?_
    simp_rw [schurCrbMatrix_apply]
    fin_cases i <;> fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, Complex.ofReal_sub]; fun_prop
    · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, Fin.mk_one, one_ne_zero]; fun_prop
    · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, Fin.zero_eta]; fun_prop
    · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte]; fun_prop
  have hcont_tr : Continuous fun S : Matrix (Fin M) (Fin M) ℂ ↦ (S.trace).re :=
    Complex.continuous_re.comp continuous_id.matrix_trace
  have hset : p1SchurFeasible NS H_EH theta alpha L sigmaSSq P GammaEH GammaS =
      {S | S.PosSemidef} ∩
        ({S | GammaEH ≤ harvestedEnergy H_EH S} ∩
          ({S | (schurCrbMatrix (NS := NS) theta invG S).PosSemidef} ∩
            {S | (S.trace).re ≤ P})) := by
    ext S; exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩
  have hclosed : IsClosed (p1SchurFeasible NS H_EH theta alpha L sigmaSSq P GammaEH GammaS) := by
    rw [hset]
    exact isClosed_setOfPred_posSemidef.inter ((isClosed_le continuous_const hcont_E).inter
      ((isClosed_setOfPred_posSemidef.preimage hcont_schur).inter
        (isClosed_le hcont_tr continuous_const)))
  exact (isCompact_posSemidef_trace_le M P).of_isClosed_subset hclosed
    fun S ⟨hS, _, _, htr⟩ ↦ ⟨hS, htr⟩

/-- Continuity of `achievableRate H_ID sigmaIDSq` on `{S : Matrix (Fin M) (Fin M) ℂ | S.PosSemidef}`
whenever `0 < σ_ID²`. -/
theorem continuousOn_achievableRate_posSemidef {NID M : ℕ}
    (H_ID : Matrix (Fin NID) (Fin M) ℂ) {sigmaIDSq : ℝ} (hsigma : 0 < sigmaIDSq) :
    ContinuousOn (achievableRate H_ID sigmaIDSq)
      {S : Matrix (Fin M) (Fin M) ℂ | S.PosSemidef} := by
  let f : Matrix (Fin M) (Fin M) ℂ → ℝ :=
    fun S ↦ (idNoisePlusSignal H_ID sigmaIDSq S).det.re
  have hf_cont : Continuous f := by
    have heq : f = fun S ↦ (1 + ((1 / sigmaIDSq : ℝ) : ℂ) • (H_ID * S * H_IDᴴ)).det.re := by
      ext S; dsimp only [f]; rw [idNoisePlusSignal_def]
    rw [heq]; fun_prop
  have hf_ne : ∀ S ∈ {S : Matrix (Fin M) (Fin M) ℂ | S.PosSemidef}, f S ≠ 0 := by
    intro S hS
    have hpd := posDef_idNoisePlusSignal H_ID hsigma hS
    have hdet_eq : ((f S : ℝ) : ℂ) = (idNoisePlusSignal H_ID sigmaIDSq S).det :=
      Complex.conj_eq_iff_re.mp
        (by rw [← Complex.star_def, ← Matrix.det_conjTranspose, hpd.isHermitian.eq])
    have hpos : 0 < f S := by
      have h := hpd.det_pos; rw [← hdet_eq] at h; exact_mod_cast h
    exact hpos.ne'
  have heq_rate : achievableRate H_ID sigmaIDSq = fun S ↦ Real.log (f S) / Real.log 2 := by
    ext S; rw [achievableRate_def, Real.logb]
  rw [heq_rate]
  exact (Real.continuousOn_log.div_const (Real.log 2)).comp hf_cont.continuousOn hf_ne

/-- Existence of a global maximizer `S_opt ∈ p1SchurFeasible` attaining `p1SchurOptVal` whenever
`0 < σ_ID²` and `p1SchurFeasible` is nonempty. -/
theorem exists_isMaxOn_p1SchurFeasible {NID NEH M : ℕ} (NS : ℕ)
    (H_ID : Matrix (Fin NID) (Fin M) ℂ) (H_EH : Matrix (Fin NEH) (Fin M) ℂ)
    (theta : ℝ) (alpha : ℂ) (L : ℕ) {sigmaSSq sigmaIDSq : ℝ} (hsigmaID : 0 < sigmaIDSq)
    (P GammaEH GammaS : ℝ)
    (hne : (p1SchurFeasible NS H_EH theta alpha L sigmaSSq P GammaEH GammaS).Nonempty) :
    ∃ S_opt ∈ p1SchurFeasible NS H_EH theta alpha L sigmaSSq P GammaEH GammaS,
      IsMaxOn (achievableRate H_ID sigmaIDSq)
        (p1SchurFeasible NS H_EH theta alpha L sigmaSSq P GammaEH GammaS) S_opt ∧
      p1SchurOptVal NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS =
        achievableRate H_ID sigmaIDSq S_opt := by
  have hcomp := isCompact_p1SchurFeasible NS H_EH theta alpha L sigmaSSq P GammaEH GammaS
  have hcont : ContinuousOn (achievableRate H_ID sigmaIDSq)
      (p1SchurFeasible NS H_EH theta alpha L sigmaSSq P GammaEH GammaS) :=
    (continuousOn_achievableRate_posSemidef H_ID hsigmaID).mono fun S hS ↦ hS.1
  obtain ⟨S_opt, hS_opt, hmax⟩ := hcomp.exists_isMaxOn hne hcont
  exact ⟨S_opt, hS_opt, hmax, sSup_image_eq_of_isMaxOn hS_opt hmax⟩

/-- Equality `p1Feasible = p1SchurFeasible` whenever every matrix in `p1SchurFeasible` has
positive target illumination `0 < Re tr(A^H A S)`. -/
theorem p1Feasible_eq_p1SchurFeasible_of_forall_illumination {NEH M L : ℕ} (NS : ℕ)
    (hNS : 1 < NS) (hL : 0 < L) (H_EH : Matrix (Fin NEH) (Fin M) ℂ)
    {theta : ℝ} (hcos : Real.cos theta ≠ 0) {alpha : ℂ} (halpha : alpha ≠ 0)
    {sigmaSSq P GammaEH GammaS : ℝ} (hsigmaS : 0 < sigmaSSq) (hGammaS : 0 < GammaS)
    (hill_all : ∀ S ∈ p1SchurFeasible NS H_EH theta alpha L sigmaSSq P GammaEH GammaS,
      0 < (((targetResponse NS M theta)ᴴ * targetResponse NS M theta * S).trace).re) :
    p1Feasible NS H_EH theta alpha L sigmaSSq P GammaEH GammaS =
      p1SchurFeasible NS H_EH theta alpha L sigmaSSq P GammaEH GammaS := by
  ext S
  exact ⟨fun hS ↦ (p1Feasible_iff_p1SchurFeasible NS hNS hL H_EH hcos halpha hsigmaS hGammaS
    hS.2.2.1).mp hS,
    fun hS ↦ (p1Feasible_iff_p1SchurFeasible NS hNS hL H_EH hcos halpha hsigmaS hGammaS
      (hill_all S hS)).mpr hS⟩

/-- Equality `p1OptVal = p1SchurOptVal` whenever every matrix in `p1SchurFeasible` has positive
target illumination `0 < Re tr(A^H A S)`. -/
theorem p1OptVal_eq_p1SchurOptVal_of_forall_illumination {NID NEH M L : ℕ} (NS : ℕ)
    (hNS : 1 < NS) (hL : 0 < L)
    (H_ID : Matrix (Fin NID) (Fin M) ℂ) (H_EH : Matrix (Fin NEH) (Fin M) ℂ)
    {theta : ℝ} (hcos : Real.cos theta ≠ 0) {alpha : ℂ} (halpha : alpha ≠ 0)
    {sigmaSSq sigmaIDSq P GammaEH GammaS : ℝ} (hsigmaS : 0 < sigmaSSq) (hGammaS : 0 < GammaS)
    (hill_all : ∀ S ∈ p1SchurFeasible NS H_EH theta alpha L sigmaSSq P GammaEH GammaS,
      0 < (((targetResponse NS M theta)ᴴ * targetResponse NS M theta * S).trace).re) :
    p1OptVal NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS =
      p1SchurOptVal NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS := by
  rw [p1SchurOptVal_def]
  change sSup (achievableRate H_ID sigmaIDSq ''
    p1Feasible NS H_EH theta alpha L sigmaSSq P GammaEH GammaS) = _
  rw [p1Feasible_eq_p1SchurFeasible_of_forall_illumination NS hNS hL H_EH hcos halpha
    hsigmaS hGammaS hill_all]

private lemma re_dotProduct_steeringVecDeriv_le_trace {M : ℕ} (hM : 1 < M)
    {theta : ℝ} (hcos : Real.cos theta ≠ 0) {S : Matrix (Fin M) (Fin M) ℂ}
    (hS : S.PosSemidef) :
    let wDot := star (steeringVecDeriv M theta)
    let n2 : ℝ := (M : ℝ) * ((M : ℝ) ^ 2 - 1) / 12 * (Real.pi * Real.cos theta) ^ 2
    (star wDot ⬝ᵥ (S *ᵥ wDot)).re ≤ n2 * (S.trace).re := by
  intro wDot n2
  have hM_gt1 : (1 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hn2_pos : 0 < n2 := by
    have hpi : 0 < (Real.pi * Real.cos theta) ^ 2 :=
      sq_pos_of_ne_zero (mul_ne_zero Real.pi_pos.ne' hcos)
    have hsub : 0 < (M : ℝ) ^ 2 - 1 := by nlinarith
    dsimp only [n2]; positivity
  let e2 : Fin M → ℂ := ((1 / Real.sqrt n2 : ℝ) : ℂ) • wDot
  have hwDot_norm : star wDot ⬝ᵥ wDot = ((n2 : ℝ) : ℂ) := by
    dsimp only [wDot, n2]
    rw [star_star, dotProduct_comm, star_steeringVecDeriv_dotProduct_self]
  have he2_norm : star e2 ⬝ᵥ e2 = 1 := by
    dsimp only [e2]
    rw [star_smul, smul_dotProduct, dotProduct_smul, hwDot_norm, smul_eq_mul, smul_eq_mul]
    simp only [RCLike.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1; field_simp [hn2_pos.ne']; exact (Real.sq_sqrt hn2_pos.le).symm
  let P2 : Matrix (Fin M) (Fin M) ℂ := Matrix.vecMulVec e2 (star e2)
  have hP2_herm : P2ᴴ = P2 := by
    ext i j; simp [P2, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
  have hP22 : P2 * P2 = P2 := by
    ext i j
    simp only [P2, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply]
    have hsum : (∑ k : Fin M, e2 i * star (e2 k) * (e2 k * star (e2 j))) =
        e2 i * (star e2 ⬝ᵥ e2) * star (e2 j) := by
      simp only [dotProduct, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum, he2_norm, mul_one]
  have hcomp_psd : (1 - P2).PosSemidef := by
    have hsq : (1 - P2)ᴴ * (1 - P2) = 1 - P2 := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP2_herm,
        Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul,
        Matrix.mul_one, hP22]
      abel
    rw [← hsq]; exact Matrix.posSemidef_conjTranspose_mul_self (1 - P2)
  have htr_nn : 0 ≤ ((1 - P2) * S).trace.re := hcomp_psd.hermTraceInner_nonneg hS
  have hP2_tr : (P2 * S).trace.re = (star wDot ⬝ᵥ (S *ᵥ wDot)).re / n2 := by
    have htr2 : (P2 * S).trace = star e2 ⬝ᵥ (S *ᵥ e2) := by
      dsimp only [P2]; rw [trace_vecMulVec_mul]
    rw [htr2]; dsimp only [e2]
    rw [star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    simp only [RCLike.star_def, Complex.conj_ofReal]
    have hmul : ((1 / Real.sqrt n2 : ℝ) : ℂ) *
        (((1 / Real.sqrt n2 : ℝ) : ℂ) * (star wDot ⬝ᵥ (S *ᵥ wDot))) =
        ((1 / n2 : ℝ) : ℂ) * (star wDot ⬝ᵥ (S *ᵥ wDot)) := by
      rw [← mul_assoc, ← Complex.ofReal_mul]
      congr 2; field_simp [hn2_pos.ne']; exact (Real.sq_sqrt hn2_pos.le).symm
    rw [hmul, Complex.re_ofReal_mul, one_div, inv_mul_eq_div]
  have hsub : ((1 - P2) * S).trace.re = (S.trace).re - (P2 * S).trace.re := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re]
  have hdiv_le : (star wDot ⬝ᵥ (S *ᵥ wDot)).re / n2 ≤ (S.trace).re := by linarith
  exact ((div_le_iff₀ hn2_pos).mp hdiv_le).trans_eq (mul_comm _ _)

/-- Explicit ULA threshold guaranteeing positive target illumination on `p1SchurFeasible`:
when `1 < M`, `cos θ ≠ 0`, and
`N_S · (M (M² - 1) / 12) (π cos θ)² · P < σ_S² / (2 |α|² L Γ_S)`, every `S ∈ p1SchurFeasible`
automatically satisfies `0 < Re tr(A^H A S)`. -/
theorem forall_illumination_of_invGammaS1_gt {NEH M L : ℕ} (NS : ℕ) (hM : 1 < M)
    (H_EH : Matrix (Fin NEH) (Fin M) ℂ) {theta : ℝ} (hcos : Real.cos theta ≠ 0)
    (alpha : ℂ) {sigmaSSq P GammaEH GammaS : ℝ}
    (hthresh : (NS : ℝ) * ((M : ℝ) * ((M : ℝ) ^ 2 - 1) / 12 * (Real.pi * Real.cos theta) ^ 2) *
      P < sigmaSSq / (2 * Complex.normSq alpha * (L : ℝ) * GammaS)) :
    ∀ S ∈ p1SchurFeasible NS H_EH theta alpha L sigmaSSq P GammaEH GammaS,
      0 < (((targetResponse NS M theta)ᴴ * targetResponse NS M theta * S).trace).re := by
  rintro S ⟨hS, _, hLMI, htr⟩
  set invG : ℝ := sigmaSSq / (2 * Complex.normSq alpha * (L : ℝ) * GammaS)
  have hdiag0 : 0 ≤ (schurCrbMatrix (NS := NS) theta invG S 0 0).re :=
    (RCLike.nonneg_iff.mp (hLMI.diag_nonneg (i := 0))).1
  rw [schurCrbMatrix_apply] at hdiag0
  simp only [↓reduceIte, Complex.ofReal_re] at hdiag0
  have hadot_ge : invG ≤
      (((targetResponseDeriv NS M theta)ᴴ * targetResponseDeriv NS M theta * S).trace).re := by
    linarith
  set w := star (transmitSteering M theta)
  set wDot := star (steeringVecDeriv M theta)
  set q11 := (star w ⬝ᵥ (S *ᵥ w)).re
  set q22 := (star wDot ⬝ᵥ (S *ᵥ wDot)).re
  set n2 : ℝ := (M : ℝ) * ((M : ℝ) ^ 2 - 1) / 12 * (Real.pi * Real.cos theta) ^ 2
  have hM_gt1 : (1 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hn2_pos : 0 < n2 := by
    have hpi : 0 < (Real.pi * Real.cos theta) ^ 2 :=
      sq_pos_of_ne_zero (mul_ne_zero Real.pi_pos.ne' hcos)
    have hsub : 0 < (M : ℝ) ^ 2 - 1 := by nlinarith
    dsimp only [n2]; positivity
  have hq22_le : q22 ≤ n2 * P :=
    (re_dotProduct_steeringVecDeriv_le_trace hM hcos hS).trans
      (mul_le_mul_of_nonneg_left htr hn2_pos.le)
  rcases Nat.eq_zero_or_pos NS with rfl | hNS_pos
  · rw [re_trace_targetResponseDeriv_gram_mul] at hadot_ge
    simp at hadot_ge
    simp only [Nat.cast_zero, zero_mul] at hthresh
    linarith
  · by_contra hill_not
    push Not at hill_not
    rw [re_trace_targetResponse_gram_mul] at hill_not
    have hNS_real : (0 : ℝ) < (NS : ℝ) := by exact_mod_cast hNS_pos
    have hq11_nn : 0 ≤ q11 := hS.re_dotProduct_nonneg w
    have hq11_zero : q11 = 0 := by nlinarith
    rw [re_trace_targetResponseDeriv_gram_mul] at hadot_ge
    change ((NS : ℝ) * ((NS : ℝ) ^ 2 - 1) / 12 * (Real.pi * Real.cos theta) ^ 2) * q11 +
      (NS : ℝ) * q22 ≥ invG at hadot_ge
    rw [hq11_zero, mul_zero, zero_add] at hadot_ge
    have hns_q22 : (NS : ℝ) * q22 ≤ (NS : ℝ) * n2 * P := by
      calc (NS : ℝ) * q22 ≤ (NS : ℝ) * (n2 * P) := mul_le_mul_of_nonneg_left hq22_le hNS_real.le
        _ = (NS : ℝ) * n2 * P := by ring
    linarith

end PrimalCompactnessAndAttainment

/-! ### Section 2: Slater Strong Duality and Dual Attainment -/

section SlaterStrongDuality

/-- Strict primal Slater point for the Schur-complement SDP reformulation of Problem `(P1)`:
`S₀ ≻ 0`, `Γ_EH < E(S₀)`, `Re tr(S₀) < P`, and `M_schur(S₀) ≻ 0`. -/
def IsP1SlaterPoint {NEH M : ℕ} (NS : ℕ) (H_EH : Matrix (Fin NEH) (Fin M) ℂ)
    (theta : ℝ) (alpha : ℂ) (L : ℕ) (sigmaSSq P GammaEH GammaS : ℝ)
    (S₀ : Matrix (Fin M) (Fin M) ℂ) : Prop :=
  S₀.PosDef ∧ GammaEH < harvestedEnergy H_EH S₀ ∧ (S₀.trace).re < P ∧
    (schurCrbMatrix (NS := NS) theta
      (sigmaSSq / (2 * Complex.normSq alpha * (L : ℝ) * GammaS)) S₀).PosDef

lemma isP1SlaterPoint_def {NEH M : ℕ} (NS : ℕ) (H_EH : Matrix (Fin NEH) (Fin M) ℂ)
    (theta : ℝ) (alpha : ℂ) (L : ℕ) (sigmaSSq P GammaEH GammaS : ℝ)
    (S₀ : Matrix (Fin M) (Fin M) ℂ) :
    IsP1SlaterPoint NS H_EH theta alpha L sigmaSSq P GammaEH GammaS S₀ =
      (S₀.PosDef ∧ GammaEH < harvestedEnergy H_EH S₀ ∧ (S₀.trace).re < P ∧
        (schurCrbMatrix (NS := NS) theta
          (sigmaSSq / (2 * Complex.normSq alpha * (L : ℝ) * GammaS)) S₀).PosDef) := rfl

private abbrev P1SepSpace :=
  WithLp 2 (WithLp 2 (ℝ × ℝ) × WithLp 2 (ℝ × Matrix.HermFrobenius (Fin 2)))

private noncomputable def mkP1Sep (a b c : ℝ) (U : Matrix.HermFrobenius (Fin 2)) : P1SepSpace :=
  WithLp.toLp 2 (WithLp.toLp 2 (a, b), WithLp.toLp 2 (c, U))

private lemma inner_mkP1Sep (a₁ b₁ c₁ : ℝ) (U₁ : Matrix.HermFrobenius (Fin 2))
    (a₂ b₂ c₂ : ℝ) (U₂ : Matrix.HermFrobenius (Fin 2)) :
    inner ℝ (mkP1Sep a₁ b₁ c₁ U₁) (mkP1Sep a₂ b₂ c₂ U₂) =
      a₁ * a₂ + b₁ * b₂ + c₁ * c₂ + inner ℝ U₁ U₂ := by
  simp only [mkP1Sep, WithLp.prod_inner_apply, RCLike.inner_apply, conj_trivial]
  ring

private lemma schurCrbMatrix_affine_combo {NS M : ℕ} (theta invGammaS1 : ℝ)
    (S₁ S₂ : Matrix (Fin M) (Fin M) ℂ) {a b : ℝ} (hab : a + b = 1) :
    schurCrbMatrix (NS := NS) theta invGammaS1 (a • S₁ + b • S₂) =
      a • schurCrbMatrix (NS := NS) theta invGammaS1 S₁ +
        b • schurCrbMatrix (NS := NS) theta invGammaS1 S₂ := by
  let A := targetResponse NS M theta
  let Adot := targetResponseDeriv NS M theta
  have h1 : (Adotᴴ * Adot * (a • S₁ + b • S₂)).trace.re =
      a * (Adotᴴ * Adot * S₁).trace.re + b * (Adotᴴ * Adot * S₂).trace.re := by
    have hm : Adotᴴ * Adot * (a • S₁ + b • S₂) =
        a • (Adotᴴ * Adot * S₁) + b • (Adotᴴ * Adot * S₂) := by simp [Matrix.mul_add]
    rw [hm]; simp [Complex.real_smul]
  have h2 : (Aᴴ * A * (a • S₁ + b • S₂)).trace.re =
      a * (Aᴴ * A * S₁).trace.re + b * (Aᴴ * A * S₂).trace.re := by
    have hm : Aᴴ * A * (a • S₁ + b • S₂) =
        a • (Aᴴ * A * S₁) + b • (Aᴴ * A * S₂) := by simp [Matrix.mul_add]
    rw [hm]; simp [Complex.real_smul]
  have h3 : (Adotᴴ * A * (a • S₁ + b • S₂)).trace =
      (a : ℂ) * (Adotᴴ * A * S₁).trace + (b : ℂ) * (Adotᴴ * A * S₂).trace := by
    have hm : Adotᴴ * A * (a • S₁ + b • S₂) =
        a • (Adotᴴ * A * S₁) + b • (Adotᴴ * A * S₂) := by simp [Matrix.mul_add]
    rw [hm]; simp [Complex.real_smul]
  have hab_c : (((a + b : ℝ) : ℂ) * (invGammaS1 : ℂ)) = (invGammaS1 : ℂ) := by
    rw [hab, Complex.ofReal_one, one_mul]
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [schurCrbMatrix_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul,
      h1, Adot]
    push_cast
    calc (a : ℂ) * ↑(Adotᴴ * Adot * S₁).trace.re +
            (b : ℂ) * ↑(Adotᴴ * Adot * S₂).trace.re - ↑invGammaS1
        = (a : ℂ) * ↑(Adotᴴ * Adot * S₁).trace.re +
            (b : ℂ) * ↑(Adotᴴ * Adot * S₂).trace.re -
            (((a + b : ℝ) : ℂ) * (invGammaS1 : ℂ)) := by rw [hab_c]
      _ = (a : ℂ) * (↑(Adotᴴ * Adot * S₁).trace.re - ↑invGammaS1) +
            (b : ℂ) * (↑(Adotᴴ * Adot * S₂).trace.re - ↑invGammaS1) := by
            rw [Complex.ofReal_add]; ring
  · simp [schurCrbMatrix_apply, h3, A, Adot, Complex.real_smul]
  · simp [schurCrbMatrix_apply, h3, A, Adot, Complex.real_smul]
  · simp only [schurCrbMatrix_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, h2, A]
    push_cast; ring

private lemma nonneg_of_forall_pos_add_mul_nonneg' {a b : ℝ}
    (h : ∀ t : ℝ, 0 < t → 0 ≤ a + t * b) : 0 ≤ a := by
  by_contra ha; push Not at ha
  have hb1 : 0 < |b| + 1 := by positivity
  let t : ℝ := (-a / 2) / (|b| + 1)
  have ht : 0 < t := div_pos (by linarith) hb1
  have hle : t * b ≤ t * |b| := mul_le_mul_of_nonneg_left (le_abs_self b) ht.le
  have hlt : t * (|b| + 1) = -a / 2 := div_mul_cancel₀ (-a / 2) hb1.ne'
  nlinarith [h t ht, abs_nonneg b]

private lemma nonneg_of_forall_pos_shift_nonneg {a : ℝ} (c : ℝ)
    (h : ∀ t : ℝ, 0 < t → 0 ≤ c + a * t) : 0 ≤ a := by
  by_contra ha; push Not at ha
  let t : ℝ := (|c| + 1) / (-a)
  have ht : 0 < t := div_pos (by positivity) (neg_pos.mpr ha)
  have h1 : a * t = -(|c| + 1) := by
    have h2 : t * (-a) = |c| + 1 := div_mul_cancel₀ _ (neg_pos.mpr ha).ne'
    linarith
  have h0 := h t ht
  rw [h1] at h0
  linarith [le_abs_self c]

/-- Slater strong duality and dual attainment for Problem `(P1)`: under `0 < σ_ID²` and a strict
Slater point `S₀`, there exists `(λ*, ν*, Z*) ∈ p1DualDomain` attaining
`p1DualFunc ... λ* ν* Z* = p1SchurOptVal ...` and `p1DualOptVal ... = p1SchurOptVal ...`. -/
theorem strong_duality_p1_of_slater {NID NEH M : ℕ} (NS : ℕ)
    (H_ID : Matrix (Fin NID) (Fin M) ℂ) (H_EH : Matrix (Fin NEH) (Fin M) ℂ)
    (theta : ℝ) (alpha : ℂ) (L : ℕ) {sigmaSSq sigmaIDSq P GammaEH GammaS : ℝ}
    (hsigmaID : 0 < sigmaIDSq)
    (hslater : ∃ S₀, IsP1SlaterPoint NS H_EH theta alpha L sigmaSSq P GammaEH GammaS S₀) :
    ∃ (lam_star nu_star : ℝ) (Z_star : Matrix (Fin 2) (Fin 2) ℂ),
      (lam_star, nu_star, Z_star) ∈ p1DualDomain NS H_ID H_EH theta ∧
      p1DualFunc NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS
        lam_star nu_star Z_star =
        p1SchurOptVal NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS ∧
      p1DualOptVal NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS =
        p1SchurOptVal NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS := by
  obtain ⟨S₀, hS₀_pd, hE₀, htr₀, hLMI₀⟩ := hslater
  have hS₀_feas : S₀ ∈ p1SchurFeasible NS H_EH theta alpha L sigmaSSq P GammaEH GammaS :=
    ⟨hS₀_pd.posSemidef, hE₀.le, hLMI₀.posSemidef, htr₀.le⟩
  obtain ⟨S_opt, hS_opt_feas, hS_opt_max, hp_star⟩ :=
    exists_isMaxOn_p1SchurFeasible NS H_ID H_EH theta alpha L hsigmaID
      P GammaEH GammaS ⟨S₀, hS₀_feas⟩
  set p_star : ℝ :=
    p1SchurOptVal NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS
  set invG : ℝ := sigmaSSq / (2 * Complex.normSq alpha * (L : ℝ) * GammaS)
  let M_herm : Matrix (Fin M) (Fin M) ℂ → Matrix.HermFrobenius (Fin 2) := fun X ↦
    Matrix.HermFrobenius.ofIsHermitian (schurCrbMatrix (NS := NS) theta invG X)
      (isHermitian_schurCrbMatrix theta invG X)
  have hM_aff : ∀ (X₁ X₂ : Matrix (Fin M) (Fin M) ℂ) {a b : ℝ}, a + b = 1 →
      M_herm (a • X₁ + b • X₂) = a • M_herm X₁ + b • M_herm X₂ := by
    intro X₁ X₂ a b hab
    apply Matrix.HermFrobenius.toMatrix_injective
    simp only [M_herm, map_add, map_smul, Matrix.HermFrobenius.toMatrix_ofIsHermitian]
    exact schurCrbMatrix_affine_combo theta invG X₁ X₂ hab
  let W : Set P1SepSpace :=
    {z | ∃ (X : Matrix (Fin M) (Fin M) ℂ) (t₁ t₂ r : ℝ) (U : Matrix.HermFrobenius (Fin 2)),
      X.PosSemidef ∧ 0 ≤ t₁ ∧ 0 ≤ t₂ ∧ 0 < r ∧ U.toMatrix.PosSemidef ∧
      z = mkP1Sep (GammaEH - harvestedEnergy H_EH X + t₁)
        ((X.trace).re - P + t₂)
        (p_star - achievableRate H_ID sigmaIDSq X + r)
        (U - M_herm X)}
  have hW_conv : Convex ℝ W := by
    rintro _ ⟨X₁, t₁, t₂, r₁, U₁, hX₁, ht₁, ht₂, hr₁, hU₁, rfl⟩
      _ ⟨X₂, s₁, s₂, r₂, U₂, hX₂, hs₁, hs₂, hr₂, hU₂, rfl⟩ a b ha hb hab
    let X := a • X₁ + b • X₂
    have hX : X.PosSemidef := (hX₁.smul ha).add (hX₂.smul hb)
    have hconc := (concaveOn_achievableRate H_ID hsigmaID).2 hX₁ hX₂ ha hb hab
    let δ : ℝ := achievableRate H_ID sigmaIDSq X -
      (a * achievableRate H_ID sigmaIDSq X₁ + b * achievableRate H_ID sigmaIDSq X₂)
    have hr_pos : 0 < a * r₁ + b * r₂ + δ := by
      have hδ_nn : 0 ≤ δ := sub_nonneg.mpr hconc
      rcases eq_or_lt_of_le ha with rfl | ha'
      · rw [zero_add] at hab; subst hab; linarith
      · exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (mul_pos ha' hr₁)
          (mul_nonneg hb hr₂.le)) hδ_nn
    have hU : (a • U₁ + b • U₂).toMatrix.PosSemidef := by
      rw [map_add, map_smul, map_smul]; exact (hU₁.smul ha).add (hU₂.smul hb)
    refine ⟨X, a * t₁ + b * s₁, a * t₂ + b * s₂, a * r₁ + b * r₂ + δ, a • U₁ + b • U₂,
      hX, by positivity, by positivity, hr_pos, hU, ?_⟩
    have hc1 : a * (GammaEH - harvestedEnergy H_EH X₁ + t₁) +
        b * (GammaEH - harvestedEnergy H_EH X₂ + s₁) =
        GammaEH - harvestedEnergy H_EH X + (a * t₁ + b * s₁) := by
      simp only [X, harvestedEnergy_add, harvestedEnergy_smul]
      linear_combination GammaEH * hab
    have hc2 : a * ((X₁.trace).re - P + t₂) + b * ((X₂.trace).re - P + s₂) =
        (X.trace).re - P + (a * t₂ + b * s₂) := by
      have htr : (X.trace).re = a * (X₁.trace).re + b * (X₂.trace).re := by
        simp [X, Complex.real_smul]
      rw [htr]; linear_combination -P * hab
    have hc3 : a * (p_star - achievableRate H_ID sigmaIDSq X₁ + r₁) +
        b * (p_star - achievableRate H_ID sigmaIDSq X₂ + r₂) =
        p_star - achievableRate H_ID sigmaIDSq X + (a * r₁ + b * r₂ + δ) := by
      dsimp only [δ]; linear_combination p_star * hab
    have hc4 : a • (U₁ - M_herm X₁) + b • (U₂ - M_herm X₂) = (a • U₁ + b • U₂) - M_herm X := by
      rw [hM_aff X₁ X₂ hab, smul_sub, smul_sub]; abel
    change mkP1Sep
      (a * (GammaEH - harvestedEnergy H_EH X₁ + t₁) +
        b * (GammaEH - harvestedEnergy H_EH X₂ + s₁))
      (a * ((X₁.trace).re - P + t₂) + b * ((X₂.trace).re - P + s₂))
      (a * (p_star - achievableRate H_ID sigmaIDSq X₁ + r₁) +
        b * (p_star - achievableRate H_ID sigmaIDSq X₂ + r₂))
      (a • (U₁ - M_herm X₁) + b • (U₂ - M_herm X₂)) = _
    rw [hc1, hc2, hc3, hc4]
  have hW_ne : W.Nonempty :=
    ⟨mkP1Sep (GammaEH - harvestedEnergy H_EH S₀ + 0) ((S₀.trace).re - P + 0)
        (p_star - achievableRate H_ID sigmaIDSq S₀ + 1) (M_herm S₀ - M_herm S₀),
      S₀, 0, 0, 1, M_herm S₀, hS₀_pd.posSemidef, le_rfl, le_rfl, zero_lt_one,
      hLMI₀.posSemidef, rfl⟩
  have h0_not_mem : (0 : P1SepSpace) ∉ W := by
    rintro ⟨X, t₁, t₂, r, U, hX, ht₁, ht₂, hr, hU, heq⟩
    have hc1 : GammaEH - harvestedEnergy H_EH X + t₁ = 0 :=
      congrArg (fun z : P1SepSpace ↦ z.ofLp.1.ofLp.1) heq.symm
    have hc2 : (X.trace).re - P + t₂ = 0 :=
      congrArg (fun z : P1SepSpace ↦ z.ofLp.1.ofLp.2) heq.symm
    have hc3 : p_star - achievableRate H_ID sigmaIDSq X + r = 0 :=
      congrArg (fun z : P1SepSpace ↦ z.ofLp.2.ofLp.1) heq.symm
    have hc4 : U - M_herm X = 0 :=
      congrArg (fun z : P1SepSpace ↦ z.ofLp.2.ofLp.2) heq.symm
    have hLMI_X : (schurCrbMatrix (NS := NS) theta invG X).PosSemidef := by
      have hU_eq : U = M_herm X := sub_eq_zero.mp hc4
      simpa [M_herm, hU_eq] using hU
    have hX_feas : X ∈ p1SchurFeasible NS H_EH theta alpha L sigmaSSq P GammaEH GammaS :=
      ⟨hX, by linarith, hLMI_X, by linarith⟩
    have hle : achievableRate H_ID sigmaIDSq X ≤ p_star := hp_star ▸ hS_opt_max hX_feas
    linarith
  obtain ⟨v, hv0, hvW⟩ := hW_conv.exists_ne_zero_forall_inner_nonneg hW_ne h0_not_mem
  let lam₀ : ℝ := v.ofLp.1.ofLp.1
  let nu₀ : ℝ := v.ofLp.1.ofLp.2
  let mu₀ : ℝ := v.ofLp.2.ofLp.1
  let Z₀ : Matrix.HermFrobenius (Fin 2) := v.ofLp.2.ofLp.2
  have hv_eq : v = mkP1Sep lam₀ nu₀ mu₀ Z₀ := rfl
  have hsep {X : Matrix (Fin M) (Fin M) ℂ} (hX : X.PosSemidef) {t₁ t₂ r : ℝ}
      (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (hr : 0 < r)
      {U : Matrix.HermFrobenius (Fin 2)} (hU : U.toMatrix.PosSemidef) :
      0 ≤ lam₀ * (GammaEH - harvestedEnergy H_EH X + t₁) +
        nu₀ * ((X.trace).re - P + t₂) +
        mu₀ * (p_star - achievableRate H_ID sigmaIDSq X + r) +
        inner ℝ Z₀ (U - M_herm X) := by
    have hle := hvW _ ⟨X, t₁, t₂, r, U, hX, ht₁, ht₂, hr, hU, rfl⟩
    rwa [hv_eq, inner_mkP1Sep] at hle
  have hlam₀_nn : 0 ≤ lam₀ := by
    refine nonneg_of_forall_pos_shift_nonneg
      (lam₀ * (GammaEH - harvestedEnergy H_EH S₀) + nu₀ * ((S₀.trace).re - P + 0) +
        mu₀ * (p_star - achievableRate H_ID sigmaIDSq S₀ + 1) +
        inner ℝ Z₀ (M_herm S₀ - M_herm S₀)) fun t₁ ht₁ ↦ ?_
    have hle := hsep hS₀_pd.posSemidef ht₁.le le_rfl zero_lt_one (U := M_herm S₀) hLMI₀.posSemidef
    linarith [show lam₀ * (GammaEH - harvestedEnergy H_EH S₀ + t₁) =
      lam₀ * (GammaEH - harvestedEnergy H_EH S₀) + lam₀ * t₁ by ring]
  have hnu₀_nn : 0 ≤ nu₀ := by
    refine nonneg_of_forall_pos_shift_nonneg
      (lam₀ * (GammaEH - harvestedEnergy H_EH S₀ + 0) + nu₀ * ((S₀.trace).re - P) +
        mu₀ * (p_star - achievableRate H_ID sigmaIDSq S₀ + 1) +
        inner ℝ Z₀ (M_herm S₀ - M_herm S₀)) fun t₂ ht₂ ↦ ?_
    have hle := hsep hS₀_pd.posSemidef le_rfl ht₂.le zero_lt_one (U := M_herm S₀) hLMI₀.posSemidef
    linarith [show nu₀ * ((S₀.trace).re - P + t₂) = nu₀ * ((S₀.trace).re - P) + nu₀ * t₂ by ring]
  have hmu₀_nn : 0 ≤ mu₀ := by
    refine nonneg_of_forall_pos_shift_nonneg
      (lam₀ * (GammaEH - harvestedEnergy H_EH S₀ + 0) + nu₀ * ((S₀.trace).re - P + 0) +
        mu₀ * (p_star - achievableRate H_ID sigmaIDSq S₀) +
        inner ℝ Z₀ (M_herm S₀ - M_herm S₀)) fun r hr ↦ ?_
    have hle := hsep hS₀_pd.posSemidef le_rfl le_rfl hr (U := M_herm S₀) hLMI₀.posSemidef
    linarith [show mu₀ * (p_star - achievableRate H_ID sigmaIDSq S₀ + r) =
      mu₀ * (p_star - achievableRate H_ID sigmaIDSq S₀) + mu₀ * r by ring]
  have hZ₀_mem : Z₀ ∈ ProperCone.hermPsdCone (Fin 2) := by
    rw [← ProperCone.innerDual_hermPsdCone (Fin 2), ProperCone.mem_innerDual]
    intro U hU
    rw [real_inner_comm]
    let C : ℝ := lam₀ * (GammaEH - harvestedEnergy H_EH S₀ + 0) +
      nu₀ * ((S₀.trace).re - P + 0) +
      mu₀ * (p_star - achievableRate H_ID sigmaIDSq S₀ + 1) - inner ℝ Z₀ (M_herm S₀)
    refine nonneg_of_forall_pos_add_mul_nonneg' (a := inner ℝ Z₀ U) (b := C) fun t ht ↦ ?_
    have hU' : (t⁻¹ • U).toMatrix.PosSemidef := by
      rw [map_smul]; exact (ProperCone.mem_hermPsdCone_iff.mp hU).smul (inv_pos.mpr ht).le
    have hle := hsep hS₀_pd.posSemidef le_rfl le_rfl zero_lt_one hU'
    rw [inner_sub_right, inner_smul_right] at hle
    have hmul := mul_nonneg ht.le hle
    have hcancel : t * (t⁻¹ * inner ℝ Z₀ U) = inner ℝ Z₀ U := by field_simp [ht.ne']
    have hrew : t * (lam₀ * (GammaEH - harvestedEnergy H_EH S₀ + 0) +
        nu₀ * ((S₀.trace).re - P + 0) +
        mu₀ * (p_star - achievableRate H_ID sigmaIDSq S₀ + 1) +
        (t⁻¹ * inner ℝ Z₀ U - inner ℝ Z₀ (M_herm S₀))) = inner ℝ Z₀ U + t * C := by
      dsimp only [C]; linear_combination hcancel
    linarith
  have hmu₀_pos : 0 < mu₀ := by
    refine lt_of_le_of_ne hmu₀_nn fun h0 ↦ ?_
    have hmu0 : mu₀ = 0 := h0.symm
    have hle := hsep hS₀_pd.posSemidef le_rfl le_rfl zero_lt_one
      (U := 0) (by rw [map_zero]; exact Matrix.PosSemidef.zero)
    have hcomm : inner ℝ Z₀ (M_herm S₀) = inner ℝ (M_herm S₀) Z₀ := real_inner_comm _ _
    rw [hmu0, zero_mul, add_zero, zero_sub, inner_neg_right, hcomm] at hle
    have ht1 : 0 ≤ lam₀ * (harvestedEnergy H_EH S₀ - GammaEH) :=
      mul_nonneg hlam₀_nn (sub_nonneg.mpr hE₀.le)
    have ht2 : 0 ≤ nu₀ * (P - (S₀.trace).re) := mul_nonneg hnu₀_nn (sub_nonneg.mpr htr₀.le)
    have ht3 : 0 ≤ inner ℝ (M_herm S₀) Z₀ := ProperCone.inner_nonneg_of_mem_hermPsdCone
      (ProperCone.mem_hermPsdCone_iff.mpr hLMI₀.posSemidef) hZ₀_mem
    have hsum_le : lam₀ * (harvestedEnergy H_EH S₀ - GammaEH) +
        nu₀ * (P - (S₀.trace).re) + inner ℝ (M_herm S₀) Z₀ ≤ 0 := by linarith
    have hlam0 : lam₀ = 0 := (mul_eq_zero.mp (by linarith)).resolve_right (sub_pos.mpr hE₀).ne'
    have hnu0 : nu₀ = 0 := (mul_eq_zero.mp (by linarith)).resolve_right (sub_pos.mpr htr₀).ne'
    have ht3_0 : inner ℝ (M_herm S₀) Z₀ = 0 := by linarith
    have hZ0 : Z₀ = 0 := by
      by_contra hZne
      have hM_int : M_herm S₀ ∈
          interior (ProperCone.hermPsdCone (Fin 2) : Set (Matrix.HermFrobenius (Fin 2))) :=
        ProperCone.mem_interior_hermPsdCone_iff.mpr hLMI₀
      have hZ_dual : Z₀ ∈ ProperCone.innerDual (ProperCone.hermPsdCone (Fin 2) :
          Set (Matrix.HermFrobenius (Fin 2))) := by
        rwa [ProperCone.innerDual_hermPsdCone (Fin 2)]
      exact (ProperCone.inner_pos_of_mem_interior_of_mem_innerDual hM_int hZ_dual hZne).ne' ht3_0
    exact hv0 (by rw [hv_eq, hlam0, hnu0, hmu0, hZ0]; rfl)
  let lam_star : ℝ := lam₀ / mu₀
  let nu_star : ℝ := nu₀ / mu₀
  let Z_herm : Matrix.HermFrobenius (Fin 2) := mu₀⁻¹ • Z₀
  let Z_star : Matrix (Fin 2) (Fin 2) ℂ := Z_herm.toMatrix
  have hlam_star_nn : 0 ≤ lam_star := div_nonneg hlam₀_nn hmu₀_pos.le
  have hnu_star_nn : 0 ≤ nu_star := div_nonneg hnu₀_nn hmu₀_pos.le
  have hZ_star_psd : Z_star.PosSemidef := by
    dsimp only [Z_star, Z_herm]; rw [map_smul]
    exact (ProperCone.mem_hermPsdCone_iff.mp hZ₀_mem).smul (inv_nonneg.mpr hmu₀_pos.le)
  have hlag_le : ∀ {X : Matrix (Fin M) (Fin M) ℂ}, X.PosSemidef →
      p1Lagrangian NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS
        X lam_star nu_star Z_star ≤ p_star := by
    intro X hX
    have hstep : ∀ r : ℝ, 0 < r →
        p1Lagrangian NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS
          X lam_star nu_star Z_star ≤ p_star + r := by
      intro r hr
      have hle := hsep hX le_rfl le_rfl hr
        (U := 0) (by rw [map_zero]; exact Matrix.PosSemidef.zero)
      rw [zero_sub, inner_neg_right] at hle
      have hmul := mul_nonneg (inv_nonneg.mpr hmu₀_pos.le) hle
      have h1 : mu₀⁻¹ * (lam₀ * (GammaEH - harvestedEnergy H_EH X + 0)) =
          lam_star * (GammaEH - harvestedEnergy H_EH X) := by
        dsimp only [lam_star]; rw [add_zero]; field_simp [hmu₀_pos.ne']
      have h2 : mu₀⁻¹ * (nu₀ * ((X.trace).re - P + 0)) = nu_star * ((X.trace).re - P) := by
        dsimp only [nu_star]; rw [add_zero]; field_simp [hmu₀_pos.ne']
      have h3 : mu₀⁻¹ * (mu₀ * (p_star - achievableRate H_ID sigmaIDSq X + r)) =
          p_star - achievableRate H_ID sigmaIDSq X + r := by field_simp [hmu₀_pos.ne']
      have h4 : mu₀⁻¹ * inner ℝ Z₀ (M_herm X) =
          Matrix.hermTraceInner Z_star (schurCrbMatrix (NS := NS) theta invG X) := by
        rw [← real_inner_smul_left]; change inner ℝ Z_herm (M_herm X) = _
        rw [Matrix.HermFrobenius.inner_eq_re_trace_mul, Matrix.hermTraceInner_def]; rfl
      have hlag : p1Lagrangian NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS
          X lam_star nu_star Z_star = achievableRate H_ID sigmaIDSq X +
            lam_star * (harvestedEnergy H_EH X - GammaEH) +
            nu_star * (P - (X.trace).re) +
            Matrix.hermTraceInner Z_star (schurCrbMatrix (NS := NS) theta invG X) :=
        p1Lagrangian_eq_rate_add_constraints NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P
          GammaEH GammaS hX.isHermitian hZ_star_psd.isHermitian
      have hdist : mu₀⁻¹ * (lam₀ * (GammaEH - harvestedEnergy H_EH X + 0) +
          nu₀ * ((X.trace).re - P + 0) +
          mu₀ * (p_star - achievableRate H_ID sigmaIDSq X + r) +
          -inner ℝ Z₀ (M_herm X)) =
          p_star + r - p1Lagrangian NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P
            GammaEH GammaS X lam_star nu_star Z_star := by
        rw [mul_add, mul_add, mul_add, h1, h2, h3, mul_neg, h4, hlag]; ring
      rw [hdist] at hmul; linarith
    by_contra hlt; push Not at hlt
    set L_val := p1Lagrangian NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS
      X lam_star nu_star Z_star
    linarith [hstep ((L_val - p_star) / 2) (by linarith)]
  have hbdd : BddAbove ((fun X ↦ p1Lagrangian NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P
      GammaEH GammaS X lam_star nu_star Z_star) '' {X | X.PosSemidef}) :=
    ⟨p_star, by rintro _ ⟨X, hX, rfl⟩; exact hlag_le hX⟩
  have hD_range := (dualFunc_bddAbove_iff NS H_ID H_EH theta alpha L hsigmaID
    hZ_star_psd.isHermitian).mp hbdd
  have hd_mem : (lam_star, nu_star, Z_star) ∈ p1DualDomain NS H_ID H_EH theta :=
    ⟨hlam_star_nn, hnu_star_nn, hZ_star_psd, hD_range.1, hD_range.2⟩
  have hg_le : p1DualFunc NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS
      lam_star nu_star Z_star ≤ p_star := by
    change sSup ((fun X ↦ p1Lagrangian NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P
      GammaEH GammaS X lam_star nu_star Z_star) '' {X | X.PosSemidef}) ≤ p_star
    refine csSup_le ⟨_, ⟨0, Matrix.PosSemidef.zero, rfl⟩⟩ ?_
    rintro _ ⟨X, hX, rfl⟩; exact hlag_le hX
  have hg_ge : p_star ≤ p1DualFunc NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P
      GammaEH GammaS lam_star nu_star Z_star := by
    rw [hp_star]
    exact (rate_le_p1Lagrangian_of_mem_p1SchurFeasible NS H_ID H_EH theta alpha L sigmaSSq
      sigmaIDSq P GammaEH GammaS hS_opt_feas hlam_star_nn hnu_star_nn hZ_star_psd).trans
      (le_csSup hbdd ⟨S_opt, hS_opt_feas.1, rfl⟩)
  have hg_eq : p1DualFunc NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS
      lam_star nu_star Z_star = p_star := le_antisymm hg_le hg_ge
  have hdual_opt : p1DualOptVal NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS =
      p_star := by
    have hlb_pt : ∀ d ∈ p1DualDomain NS H_ID H_EH theta,
        p_star ≤ p1DualFunc NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS
          d.1 d.2.1 d.2.2 := by
      rintro ⟨lam, nu, Z⟩ ⟨hlam, hnu, hZ, hD, hrange⟩
      rw [hp_star]
      exact (rate_le_p1Lagrangian_of_mem_p1SchurFeasible NS H_ID H_EH theta alpha L sigmaSSq
        sigmaIDSq P GammaEH GammaS hS_opt_feas hlam hnu hZ).trans
        (le_csSup ((dualFunc_bddAbove_iff NS H_ID H_EH theta alpha L hsigmaID
          hZ.isHermitian).mpr ⟨hD, hrange⟩) ⟨S_opt, hS_opt_feas.1, rfl⟩)
    have hlb : BddBelow ((fun d : ℝ × ℝ × Matrix (Fin 2) (Fin 2) ℂ ↦
        p1DualFunc NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS
          d.1 d.2.1 d.2.2) '' p1DualDomain NS H_ID H_EH theta) :=
      ⟨p_star, by rintro _ ⟨d, hd, rfl⟩; exact hlb_pt d hd⟩
    change sInf ((fun d : ℝ × ℝ × Matrix (Fin 2) (Fin 2) ℂ ↦
      p1DualFunc NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS
        d.1 d.2.1 d.2.2) '' p1DualDomain NS H_ID H_EH theta) = p_star
    refine le_antisymm ((csInf_le hlb ⟨(lam_star, nu_star, Z_star), hd_mem, rfl⟩).trans hg_eq.le)
      (le_csInf ⟨_, ⟨(lam_star, nu_star, Z_star), hd_mem, rfl⟩⟩ ?_)
    rintro _ ⟨d, hd, rfl⟩; exact hlb_pt d hd
  exact ⟨lam_star, nu_star, Z_star, hd_mem, hg_eq, hdual_opt⟩

/-- Strong duality `p1OptVal = p1DualOptVal` under Slater strict feasibility and positive target
illumination on `p1SchurFeasible`. -/
theorem p1OptVal_eq_p1DualOptVal_of_slater {NID NEH M L : ℕ} (NS : ℕ)
    (hNS : 1 < NS) (hL : 0 < L)
    (H_ID : Matrix (Fin NID) (Fin M) ℂ) (H_EH : Matrix (Fin NEH) (Fin M) ℂ)
    {theta : ℝ} (hcos : Real.cos theta ≠ 0) {alpha : ℂ} (halpha : alpha ≠ 0)
    {sigmaSSq sigmaIDSq P GammaEH GammaS : ℝ}
    (hsigmaS : 0 < sigmaSSq) (hsigmaID : 0 < sigmaIDSq) (hGammaS : 0 < GammaS)
    (hill_all : ∀ S ∈ p1SchurFeasible NS H_EH theta alpha L sigmaSSq P GammaEH GammaS,
      0 < (((targetResponse NS M theta)ᴴ * targetResponse NS M theta * S).trace).re)
    (hslater : ∃ S₀, IsP1SlaterPoint NS H_EH theta alpha L sigmaSSq P GammaEH GammaS S₀) :
    p1OptVal NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS =
      p1DualOptVal NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS := by
  obtain ⟨_, _, _, _, _, hdual⟩ :=
    strong_duality_p1_of_slater NS H_ID H_EH theta alpha L hsigmaID hslater
  exact (p1OptVal_eq_p1SchurOptVal_of_forall_illumination NS hNS hL H_ID H_EH hcos halpha
    hsigmaS hGammaS hill_all).trans hdual.symm

end SlaterStrongDuality

/-! ### Section 3: Block-Subspace Reconstruction and Rank-Deficient / Full-Rank Cases -/

section BlockReconstruction

/-- Reconstructs an `M × M` covariance matrix from its eigenbasis blocks `(S11, S10, S00)` in the
positive-eigenvalue and zero-eigenvalue subspaces of a Hermitian matrix `D`:
`Q^{\overline{null}} S_{11} (Q^{\overline{null}})^H + Q^{\overline{null}} S_{10} (Q^{null})^H +
Q^{null} S_{10}^H (Q^{\overline{null}})^H + Q^{null} S_{00} (Q^{null})^H`. -/
noncomputable def reconstructBlockCov {M : ℕ} {D : Matrix (Fin M) (Fin M) ℂ}
    (hDh : D.IsHermitian)
    (S11 : Matrix (Fin (compositeRank hDh)) (Fin (compositeRank hDh)) ℂ)
    (S10 : Matrix (Fin (compositeRank hDh)) (Fin (compositeNullity hDh)) ℂ)
    (S00 : Matrix (Fin (compositeNullity hDh)) (Fin (compositeNullity hDh)) ℂ) :
    Matrix (Fin M) (Fin M) ℂ :=
  let Q1 := compositeQNonnull hDh
  let Q0 := compositeQNull hDh
  Q1 * S11 * Q1ᴴ + Q1 * S10 * Q0ᴴ + Q0 * S10ᴴ * Q1ᴴ + Q0 * S00 * Q0ᴴ

lemma reconstructBlockCov_def {M : ℕ} {D : Matrix (Fin M) (Fin M) ℂ}
    (hDh : D.IsHermitian)
    (S11 : Matrix (Fin (compositeRank hDh)) (Fin (compositeRank hDh)) ℂ)
    (S10 : Matrix (Fin (compositeRank hDh)) (Fin (compositeNullity hDh)) ℂ)
    (S00 : Matrix (Fin (compositeNullity hDh)) (Fin (compositeNullity hDh)) ℂ) :
    reconstructBlockCov hDh S11 S10 S00 =
      let Q1 := compositeQNonnull hDh
      let Q0 := compositeQNull hDh
      Q1 * S11 * Q1ᴴ + Q1 * S10 * Q0ᴴ + Q0 * S10ᴴ * Q1ᴴ + Q0 * S00 * Q0ᴴ := rfl

/-- Block-matrix product form of `reconstructBlockCov`:
`[Q^{\overline{null}} Q^{null}] [[S_{11}, S_{10}], [S_{10}^H, S_{00}]]
[Q^{\overline{null}} Q^{null}]^H`. -/
theorem reconstructBlockCov_eq_fromCols_mul {M : ℕ} {D : Matrix (Fin M) (Fin M) ℂ}
    (hDh : D.IsHermitian)
    (S11 : Matrix (Fin (compositeRank hDh)) (Fin (compositeRank hDh)) ℂ)
    (S10 : Matrix (Fin (compositeRank hDh)) (Fin (compositeNullity hDh)) ℂ)
    (S00 : Matrix (Fin (compositeNullity hDh)) (Fin (compositeNullity hDh)) ℂ) :
    reconstructBlockCov hDh S11 S10 S00 =
      Matrix.fromCols (compositeQNonnull hDh) (compositeQNull hDh) *
        Matrix.fromBlocks S11 S10 S10ᴴ S00 *
        (Matrix.fromCols (compositeQNonnull hDh) (compositeQNull hDh))ᴴ := by
  rw [reconstructBlockCov_def, Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,
    Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows, Matrix.add_mul, Matrix.add_mul]
  abel_nf

private lemma block_quad_assoc {M a b c d : ℕ}
    (A : Matrix (Fin M) (Fin a) ℂ) (B : Matrix (Fin M) (Fin b) ℂ)
    (C : Matrix (Fin M) (Fin c) ℂ) (D : Matrix (Fin M) (Fin d) ℂ)
    (X : Matrix (Fin b) (Fin c) ℂ) :
    Aᴴ * (B * X * Cᴴ) * D = (Aᴴ * B) * X * (Cᴴ * D) := by
  simp only [Matrix.mul_assoc]

/-- Extracts the `S11` block via `(Q^{\overline{null}})^H (reconstructBlockCov ...)
Q^{\overline{null}} = S11`. -/
@[simp]
theorem conjTranspose_QNonnull_mul_reconstructBlockCov_mul_QNonnull {M : ℕ}
    {D : Matrix (Fin M) (Fin M) ℂ} (hDh : D.IsHermitian)
    (S11 : Matrix (Fin (compositeRank hDh)) (Fin (compositeRank hDh)) ℂ)
    (S10 : Matrix (Fin (compositeRank hDh)) (Fin (compositeNullity hDh)) ℂ)
    (S00 : Matrix (Fin (compositeNullity hDh)) (Fin (compositeNullity hDh)) ℂ) :
    (compositeQNonnull hDh)ᴴ * reconstructBlockCov hDh S11 S10 S00 * compositeQNonnull hDh =
      S11 := by
  rw [reconstructBlockCov_def]
  simp only [Matrix.mul_add, Matrix.add_mul]
  rw [block_quad_assoc, block_quad_assoc, block_quad_assoc, block_quad_assoc,
    conjTranspose_compositeQNonnull_mul_self hDh,
    conjTranspose_compositeQNonnull_mul_compositeQNull hDh,
    conjTranspose_compositeQNull_mul_compositeQNonnull hDh]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero]

/-- Extracts the `S10` block via
`(Q^{\overline{null}})^H (reconstructBlockCov ...) Q^{null} = S10`. -/
@[simp]
theorem conjTranspose_QNonnull_mul_reconstructBlockCov_mul_QNull {M : ℕ}
    {D : Matrix (Fin M) (Fin M) ℂ} (hDh : D.IsHermitian)
    (S11 : Matrix (Fin (compositeRank hDh)) (Fin (compositeRank hDh)) ℂ)
    (S10 : Matrix (Fin (compositeRank hDh)) (Fin (compositeNullity hDh)) ℂ)
    (S00 : Matrix (Fin (compositeNullity hDh)) (Fin (compositeNullity hDh)) ℂ) :
    (compositeQNonnull hDh)ᴴ * reconstructBlockCov hDh S11 S10 S00 * compositeQNull hDh =
      S10 := by
  rw [reconstructBlockCov_def]
  simp only [Matrix.mul_add, Matrix.add_mul]
  rw [block_quad_assoc, block_quad_assoc, block_quad_assoc, block_quad_assoc,
    conjTranspose_compositeQNonnull_mul_self hDh,
    conjTranspose_compositeQNonnull_mul_compositeQNull hDh,
    conjTranspose_compositeQNull_mul_self hDh]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]

/-- Extracts the `S00` block via `(Q^{null})^H (reconstructBlockCov ...) Q^{null} = S00`. -/
@[simp]
theorem conjTranspose_QNull_mul_reconstructBlockCov_mul_QNull {M : ℕ}
    {D : Matrix (Fin M) (Fin M) ℂ} (hDh : D.IsHermitian)
    (S11 : Matrix (Fin (compositeRank hDh)) (Fin (compositeRank hDh)) ℂ)
    (S10 : Matrix (Fin (compositeRank hDh)) (Fin (compositeNullity hDh)) ℂ)
    (S00 : Matrix (Fin (compositeNullity hDh)) (Fin (compositeNullity hDh)) ℂ) :
    (compositeQNull hDh)ᴴ * reconstructBlockCov hDh S11 S10 S00 * compositeQNull hDh =
      S00 := by
  rw [reconstructBlockCov_def]
  simp only [Matrix.mul_add, Matrix.add_mul]
  rw [block_quad_assoc, block_quad_assoc, block_quad_assoc, block_quad_assoc,
    conjTranspose_compositeQNonnull_mul_compositeQNull hDh,
    conjTranspose_compositeQNull_mul_compositeQNonnull hDh,
    conjTranspose_compositeQNull_mul_self hDh]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, zero_add]

/-- Exact eigenbasis block decomposition of any Hermitian matrix `S`. -/
theorem eq_reconstructBlockCov_of_isHermitian {M : ℕ} {D : Matrix (Fin M) (Fin M) ℂ}
    (hDh : D.IsHermitian) {S : Matrix (Fin M) (Fin M) ℂ} (hS : S.IsHermitian) :
    S = reconstructBlockCov hDh
      ((compositeQNonnull hDh)ᴴ * S * compositeQNonnull hDh)
      ((compositeQNonnull hDh)ᴴ * S * compositeQNull hDh)
      ((compositeQNull hDh)ᴴ * S * compositeQNull hDh) := by
  let Q1 := compositeQNonnull hDh
  let Q0 := compositeQNull hDh
  have hcomp : Q1 * Q1ᴴ + Q0 * Q0ᴴ = 1 := compositeQNonnull_outer_add_compositeQNull_outer hDh
  have hconj : (Q1ᴴ * S * Q0)ᴴ = Q0ᴴ * S * Q1 := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hS.eq, Matrix.mul_assoc]
  rw [reconstructBlockCov_def]
  change S = Q1 * (Q1ᴴ * S * Q1) * Q1ᴴ + Q1 * (Q1ᴴ * S * Q0) * Q0ᴴ +
    Q0 * (Q1ᴴ * S * Q0)ᴴ * Q1ᴴ + Q0 * (Q0ᴴ * S * Q0) * Q0ᴴ
  rw [hconj]
  calc S = 1 * S * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
    _ = (Q1 * Q1ᴴ + Q0 * Q0ᴴ) * S * (Q1 * Q1ᴴ + Q0 * Q0ᴴ) := by rw [hcomp]
    _ = Q1 * (Q1ᴴ * S * Q1) * Q1ᴴ + Q1 * (Q1ᴴ * S * Q0) * Q0ᴴ +
          Q0 * (Q0ᴴ * S * Q1) * Q1ᴴ + Q0 * (Q0ᴴ * S * Q0) * Q0ᴴ := by
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]; abel

/-- `dualOptCovZeroExt` equals `reconstructBlockCov` with `S_{10} = 0` and `S_{00} = 0`. -/
theorem dualOptCovZeroExt_eq_reconstructBlockCov {NID M : ℕ}
    (H_ID : Matrix (Fin NID) (Fin M) ℂ) (sigmaIDSq : ℝ)
    {D : Matrix (Fin M) (Fin M) ℂ} (hDh : D.IsHermitian) :
    dualOptCovZeroExt H_ID sigmaIDSq hDh =
      reconstructBlockCov hDh (dualSubspaceOptCov H_ID sigmaIDSq hDh) 0 0 := by
  rw [reconstructBlockCov_def]
  simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.conjTranspose_zero, add_zero]
  rfl

/-- Feasibility set of the nullspace completion subproblem: pairs `(S_{10}, S_{00})` whose block
reconstruction with `dualSubspaceOptCov` is Schur-feasible for Problem `(P1)`. -/
def nullspaceCompletionFeasible {NID NEH M : ℕ} (NS : ℕ)
    (H_ID : Matrix (Fin NID) (Fin M) ℂ) (H_EH : Matrix (Fin NEH) (Fin M) ℂ)
    (theta : ℝ) (alpha : ℂ) (L : ℕ) (sigmaSSq sigmaIDSq P GammaEH GammaS : ℝ)
    {D : Matrix (Fin M) (Fin M) ℂ} (hDh : D.IsHermitian) :
    Set (Matrix (Fin (compositeRank hDh)) (Fin (compositeNullity hDh)) ℂ ×
      Matrix (Fin (compositeNullity hDh)) (Fin (compositeNullity hDh)) ℂ) :=
  {p | reconstructBlockCov hDh (dualSubspaceOptCov H_ID sigmaIDSq hDh) p.1 p.2 ∈
    p1SchurFeasible NS H_EH theta alpha L sigmaSSq P GammaEH GammaS}

lemma nullspaceCompletionFeasible_def {NID NEH M : ℕ} (NS : ℕ)
    (H_ID : Matrix (Fin NID) (Fin M) ℂ) (H_EH : Matrix (Fin NEH) (Fin M) ℂ)
    (theta : ℝ) (alpha : ℂ) (L : ℕ) (sigmaSSq sigmaIDSq P GammaEH GammaS : ℝ)
    {D : Matrix (Fin M) (Fin M) ℂ} (hDh : D.IsHermitian) :
    nullspaceCompletionFeasible NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS
      hDh =
      {p | reconstructBlockCov hDh (dualSubspaceOptCov H_ID sigmaIDSq hDh) p.1 p.2 ∈
        p1SchurFeasible NS H_EH theta alpha L sigmaSSq P GammaEH GammaS} := rfl

private lemma achievableRate_eq_reduced_of_range_le {NID M : ℕ}
    (H_ID : Matrix (Fin NID) (Fin M) ℂ) (sigmaIDSq : ℝ)
    {D : Matrix (Fin M) (Fin M) ℂ} (hD : D.PosSemidef)
    (hrange : LinearMap.range H_IDᴴ.mulVecLin ≤ LinearMap.range D.mulVecLin)
    (S : Matrix (Fin M) (Fin M) ℂ) :
    achievableRate H_ID sigmaIDSq S =
      achievableRate (H_ID * compositeQNonnull hD.isHermitian) sigmaIDSq
        ((compositeQNonnull hD.isHermitian)ᴴ * S * compositeQNonnull hD.isHermitian) := by
  let hDh := hD.isHermitian
  let Q1 := compositeQNonnull hDh
  let Q0 := compositeQNull hDh
  have hcomp : Q1 * Q1ᴴ + Q0 * Q0ᴴ = 1 := compositeQNonnull_outer_add_compositeQNull_outer hDh
  have hHQ0 : H_ID * Q0 = 0 := mul_compositeQNull_eq_zero_of_range_le hD hrange
  have hQ0H : Q0ᴴ * H_IDᴴ = 0 := by rw [← Matrix.conjTranspose_mul, hHQ0, Matrix.conjTranspose_zero]
  have hS_decomp : S = Q1 * (Q1ᴴ * S * Q1) * Q1ᴴ + Q1 * (Q1ᴴ * S * Q0) * Q0ᴴ +
      Q0 * (Q0ᴴ * S * Q1) * Q1ᴴ + Q0 * (Q0ᴴ * S * Q0) * Q0ᴴ := by
    calc S = 1 * S * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
      _ = (Q1 * Q1ᴴ + Q0 * Q0ᴴ) * S * (Q1 * Q1ᴴ + Q0 * Q0ᴴ) := by rw [hcomp]
      _ = Q1 * (Q1ᴴ * S * Q1) * Q1ᴴ + Q1 * (Q1ᴴ * S * Q0) * Q0ᴴ +
            Q0 * (Q0ᴴ * S * Q1) * Q1ᴴ + Q0 * (Q0ᴴ * S * Q0) * Q0ᴴ := by
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]; abel
  have hHSH : H_ID * S * H_IDᴴ = (H_ID * Q1) * (Q1ᴴ * S * Q1) * (H_ID * Q1)ᴴ := by
    conv_lhs => rw [hS_decomp]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    have ht1 : H_ID * (Q1 * (Q1ᴴ * (S * (Q0 * (Q0ᴴ * H_IDᴴ))))) = 0 := by
      rw [hQ0H, Matrix.mul_zero, Matrix.mul_zero, Matrix.mul_zero, Matrix.mul_zero, Matrix.mul_zero]
    have ht2 : H_ID * (Q0 * (Q0ᴴ * (S * (Q1 * (Q1ᴴ * H_IDᴴ))))) = 0 := by
      rw [← Matrix.mul_assoc H_ID Q0, hHQ0, Matrix.zero_mul]
    have ht3 : H_ID * (Q0 * (Q0ᴴ * (S * (Q0 * (Q0ᴴ * H_IDᴴ))))) = 0 := by
      rw [← Matrix.mul_assoc H_ID Q0, hHQ0, Matrix.zero_mul]
    rw [ht1, ht2, ht3, add_zero, add_zero, add_zero, Matrix.conjTranspose_mul]
  rw [achievableRate_def, achievableRate_def, idNoisePlusSignal_def, idNoisePlusSignal_def, hHSH]

/-- Block-subspace characterization of all primal-optimal solutions of Problem `(P1)` given
dual-optimal multipliers `(λ*, ν*, Z*)` attaining zero duality gap `g(λ*, ν*, Z*) = p1SchurOptVal`:
(1) every global maximizer `S_opt` on `p1SchurFeasible` has `S_{11}` block equal to
`dualSubspaceOptCov`, nullspace blocks in `nullspaceCompletionFeasible`, and equals their
`reconstructBlockCov`;
(2) conversely, every pair `(S_{10}^{\mathrm{opt}}, S_{00}^{\mathrm{opt}})` in
`nullspaceCompletionFeasible` reconstructs a global maximizer on `p1SchurFeasible`. -/
theorem prop2_optimal_iff_nullspaceCompletionFeasible {NID NEH M : ℕ} (NS : ℕ)
    (H_ID : Matrix (Fin NID) (Fin M) ℂ) (H_EH : Matrix (Fin NEH) (Fin M) ℂ)
    (theta : ℝ) (alpha : ℂ) (L : ℕ) {sigmaSSq sigmaIDSq P GammaEH GammaS : ℝ}
    (hsigmaID : 0 < sigmaIDSq) {lam_star nu_star : ℝ} {Z_star : Matrix (Fin 2) (Fin 2) ℂ}
    (hd : (lam_star, nu_star, Z_star) ∈ p1DualDomain NS H_ID H_EH theta)
    (hgap : p1DualFunc NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS
      lam_star nu_star Z_star =
      p1SchurOptVal NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS) :
    let hDh := isHermitian_compositeMatrix NS H_EH theta lam_star nu_star hd.2.2.1.isHermitian
    (∀ {S_opt : Matrix (Fin M) (Fin M) ℂ},
      S_opt ∈ p1SchurFeasible NS H_EH theta alpha L sigmaSSq P GammaEH GammaS →
      IsMaxOn (achievableRate H_ID sigmaIDSq)
        (p1SchurFeasible NS H_EH theta alpha L sigmaSSq P GammaEH GammaS) S_opt →
      (compositeQNonnull hDh)ᴴ * S_opt * compositeQNonnull hDh =
        dualSubspaceOptCov H_ID sigmaIDSq hDh ∧
      ((compositeQNonnull hDh)ᴴ * S_opt * compositeQNull hDh,
        (compositeQNull hDh)ᴴ * S_opt * compositeQNull hDh) ∈
        nullspaceCompletionFeasible NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS
          hDh ∧
      S_opt = reconstructBlockCov hDh (dualSubspaceOptCov H_ID sigmaIDSq hDh)
        ((compositeQNonnull hDh)ᴴ * S_opt * compositeQNull hDh)
        ((compositeQNull hDh)ᴴ * S_opt * compositeQNull hDh)) ∧
    (∀ {S10_opt : Matrix (Fin (compositeRank hDh)) (Fin (compositeNullity hDh)) ℂ}
      {S00_opt : Matrix (Fin (compositeNullity hDh)) (Fin (compositeNullity hDh)) ℂ},
      (S10_opt, S00_opt) ∈
        nullspaceCompletionFeasible NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS
          hDh →
      reconstructBlockCov hDh (dualSubspaceOptCov H_ID sigmaIDSq hDh) S10_opt S00_opt ∈
        p1SchurFeasible NS H_EH theta alpha L sigmaSSq P GammaEH GammaS ∧
      IsMaxOn (achievableRate H_ID sigmaIDSq)
        (p1SchurFeasible NS H_EH theta alpha L sigmaSSq P GammaEH GammaS)
        (reconstructBlockCov hDh (dualSubspaceOptCov H_ID sigmaIDSq hDh) S10_opt S00_opt)) := by
  intro hDh
  rcases hd with ⟨hlam, hnu, hZ, hD, hrange⟩
  have hlag_max := isMaxOn_p1Lagrangian_dualOptCovZeroExt NS H_ID H_EH theta alpha L sigmaSSq
    hsigmaID P GammaEH GammaS hZ.isHermitian hD hrange
  have hg_val : p1DualFunc NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS
      lam_star nu_star Z_star =
      p1Lagrangian NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS
        (dualOptCovZeroExt H_ID sigmaIDSq hDh) lam_star nu_star Z_star :=
    sSup_image_eq_of_isMaxOn (posSemidef_dualOptCovZeroExt H_ID sigmaIDSq hDh) hlag_max.1
  have hpart1 : ∀ {S_opt : Matrix (Fin M) (Fin M) ℂ},
      S_opt ∈ p1SchurFeasible NS H_EH theta alpha L sigmaSSq P GammaEH GammaS →
      IsMaxOn (achievableRate H_ID sigmaIDSq)
        (p1SchurFeasible NS H_EH theta alpha L sigmaSSq P GammaEH GammaS) S_opt →
      (compositeQNonnull hDh)ᴴ * S_opt * compositeQNonnull hDh =
        dualSubspaceOptCov H_ID sigmaIDSq hDh ∧
      ((compositeQNonnull hDh)ᴴ * S_opt * compositeQNull hDh,
        (compositeQNull hDh)ᴴ * S_opt * compositeQNull hDh) ∈
        nullspaceCompletionFeasible NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS
          hDh ∧
      S_opt = reconstructBlockCov hDh (dualSubspaceOptCov H_ID sigmaIDSq hDh)
        ((compositeQNonnull hDh)ᴴ * S_opt * compositeQNull hDh)
        ((compositeQNull hDh)ᴴ * S_opt * compositeQNull hDh) := by
    intro S_opt hS_opt hmax
    have hopt_val :
        p1SchurOptVal NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS =
          achievableRate H_ID sigmaIDSq S_opt := by
      rw [p1SchurOptVal_def]; exact sSup_image_eq_of_isMaxOn hS_opt hmax
    have hweak := rate_le_p1Lagrangian_of_mem_p1SchurFeasible NS H_ID H_EH theta alpha L sigmaSSq
      sigmaIDSq P GammaEH GammaS hS_opt hlam hnu hZ
    have hle_star : p1Lagrangian NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS
        S_opt lam_star nu_star Z_star ≤
        p1Lagrangian NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS
          (dualOptCovZeroExt H_ID sigmaIDSq hDh) lam_star nu_star Z_star := hlag_max.1 hS_opt.1
    dsimp only at hweak
    have hlag_eq : p1Lagrangian NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS
        S_opt lam_star nu_star Z_star =
        p1Lagrangian NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS
          (dualOptCovZeroExt H_ID sigmaIDSq hDh) lam_star nu_star Z_star := by linarith
    have h11 : (compositeQNonnull hDh)ᴴ * S_opt * compositeQNonnull hDh =
        dualSubspaceOptCov H_ID sigmaIDSq hDh := (hlag_max.2 hS_opt.1).mp hlag_eq
    have hrec : S_opt = reconstructBlockCov hDh (dualSubspaceOptCov H_ID sigmaIDSq hDh)
        ((compositeQNonnull hDh)ᴴ * S_opt * compositeQNull hDh)
        ((compositeQNull hDh)ᴴ * S_opt * compositeQNull hDh) := by
      conv_lhs => rw [eq_reconstructBlockCov_of_isHermitian hDh hS_opt.1.isHermitian]
      rw [h11]
    have hnull_mem : ((compositeQNonnull hDh)ᴴ * S_opt * compositeQNull hDh,
        (compositeQNull hDh)ᴴ * S_opt * compositeQNull hDh) ∈
        nullspaceCompletionFeasible NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS
          hDh := by
      rw [nullspaceCompletionFeasible_def, Set.mem_ofPred_eq]
      dsimp only
      rw [← hrec]
      exact hS_opt
    exact ⟨h11, hnull_mem, hrec⟩
  refine ⟨fun hS_opt hmax ↦ hpart1 hS_opt hmax, fun {S10_opt S00_opt} hp ↦ ?_⟩
  rw [nullspaceCompletionFeasible_def] at hp
  let S_cand := reconstructBlockCov hDh (dualSubspaceOptCov H_ID sigmaIDSq hDh) S10_opt S00_opt
  have hcand_feas : S_cand ∈ p1SchurFeasible NS H_EH theta alpha L sigmaSSq P GammaEH GammaS := hp
  refine ⟨hcand_feas, fun S hS ↦ ?_⟩
  obtain ⟨S_opt, hS_opt, hmax, _⟩ := exists_isMaxOn_p1SchurFeasible NS H_ID H_EH theta alpha L
    hsigmaID P GammaEH GammaS ⟨S_cand, hcand_feas⟩
  have h11_opt := (hpart1 hS_opt hmax).1
  have h11_cand : (compositeQNonnull hDh)ᴴ * S_cand * compositeQNonnull hDh =
      dualSubspaceOptCov H_ID sigmaIDSq hDh :=
    conjTranspose_QNonnull_mul_reconstructBlockCov_mul_QNonnull hDh _ S10_opt S00_opt
  have hrate_eq : achievableRate H_ID sigmaIDSq S_cand = achievableRate H_ID sigmaIDSq S_opt := by
    rw [achievableRate_eq_reduced_of_range_le H_ID sigmaIDSq hD hrange S_cand,
      achievableRate_eq_reduced_of_range_le H_ID sigmaIDSq hD hrange S_opt]
    change achievableRate (H_ID * compositeQNonnull hDh) sigmaIDSq
      ((compositeQNonnull hDh)ᴴ * S_cand * compositeQNonnull hDh) =
      achievableRate (H_ID * compositeQNonnull hDh) sigmaIDSq
        ((compositeQNonnull hDh)ᴴ * S_opt * compositeQNonnull hDh)
    rw [h11_cand, h11_opt]
  change achievableRate H_ID sigmaIDSq S ≤ achievableRate H_ID sigmaIDSq S_cand
  rw [hrate_eq]; exact hmax hS

/-- Existence of a block-reconstructed primal-optimal solution of Problem `(P1)` under Slater's
condition. -/
theorem exists_prop2_optimal_of_slater {NID NEH M : ℕ} (NS : ℕ)
    (H_ID : Matrix (Fin NID) (Fin M) ℂ) (H_EH : Matrix (Fin NEH) (Fin M) ℂ)
    (theta : ℝ) (alpha : ℂ) (L : ℕ) {sigmaSSq sigmaIDSq P GammaEH GammaS : ℝ}
    (hsigmaID : 0 < sigmaIDSq)
    (hslater : ∃ S₀, IsP1SlaterPoint NS H_EH theta alpha L sigmaSSq P GammaEH GammaS S₀) :
    ∃ (lam_star nu_star : ℝ) (Z_star : Matrix (Fin 2) (Fin 2) ℂ)
      (hd : (lam_star, nu_star, Z_star) ∈ p1DualDomain NS H_ID H_EH theta)
      (S10_opt : Matrix
        (Fin (compositeRank
          (isHermitian_compositeMatrix NS H_EH theta lam_star nu_star hd.2.2.1.isHermitian)))
        (Fin (compositeNullity
          (isHermitian_compositeMatrix NS H_EH theta lam_star nu_star hd.2.2.1.isHermitian))) ℂ)
      (S00_opt : Matrix
        (Fin (compositeNullity
          (isHermitian_compositeMatrix NS H_EH theta lam_star nu_star hd.2.2.1.isHermitian)))
        (Fin (compositeNullity
          (isHermitian_compositeMatrix NS H_EH theta lam_star nu_star hd.2.2.1.isHermitian))) ℂ),
      let hDh :=
        isHermitian_compositeMatrix NS H_EH theta lam_star nu_star hd.2.2.1.isHermitian
      let S_opt :=
        reconstructBlockCov hDh (dualSubspaceOptCov H_ID sigmaIDSq hDh) S10_opt S00_opt
      (S10_opt, S00_opt) ∈
        nullspaceCompletionFeasible NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P
          GammaEH GammaS hDh ∧
      S_opt ∈ p1SchurFeasible NS H_EH theta alpha L sigmaSSq P GammaEH GammaS ∧
      IsMaxOn (achievableRate H_ID sigmaIDSq)
        (p1SchurFeasible NS H_EH theta alpha L sigmaSSq P GammaEH GammaS) S_opt ∧
      p1SchurOptVal NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS =
        achievableRate H_ID sigmaIDSq S_opt := by
  obtain ⟨S₀, hS₀_pd, hE₀, htr₀, hLMI₀⟩ := hslater
  have hS₀_feas : S₀ ∈ p1SchurFeasible NS H_EH theta alpha L sigmaSSq P GammaEH GammaS :=
    ⟨hS₀_pd.posSemidef, hE₀.le, hLMI₀.posSemidef, htr₀.le⟩
  obtain ⟨lam_star, nu_star, Z_star, hd, hgap, _⟩ :=
    strong_duality_p1_of_slater NS H_ID H_EH theta alpha L hsigmaID
      ⟨S₀, hS₀_pd, hE₀, htr₀, hLMI₀⟩
  obtain ⟨S_opt, hS_opt_feas, hmax, hopt_val⟩ :=
    exists_isMaxOn_p1SchurFeasible NS H_ID H_EH theta alpha L hsigmaID
      P GammaEH GammaS ⟨S₀, hS₀_feas⟩
  let hDh := isHermitian_compositeMatrix NS H_EH theta lam_star nu_star hd.2.2.1.isHermitian
  have hprop := (prop2_optimal_iff_nullspaceCompletionFeasible NS H_ID H_EH theta alpha L
    hsigmaID hd hgap).1 hS_opt_feas hmax
  let S10_opt := (compositeQNonnull hDh)ᴴ * S_opt * compositeQNull hDh
  let S00_opt := (compositeQNull hDh)ᴴ * S_opt * compositeQNull hDh
  have hrec : reconstructBlockCov hDh (dualSubspaceOptCov H_ID sigmaIDSq hDh) S10_opt S00_opt =
      S_opt := hprop.2.2.symm
  refine ⟨lam_star, nu_star, Z_star, hd, S10_opt, S00_opt, hprop.2.1, ?_, ?_, ?_⟩
  · dsimp only; rw [hrec]; exact hS_opt_feas
  · dsimp only; rw [hrec]; exact hmax
  · dsimp only; rw [hrec]; exact hopt_val

/-- When `D ≻ 0`, the zero-eigenvalue nullity `compositeNullity hD.isHermitian` equals `0`. -/
theorem compositeNullity_eq_zero_of_posDef {M : ℕ} {D : Matrix (Fin M) (Fin M) ℂ}
    (hD : D.PosDef) : compositeNullity hD.isHermitian = 0 := by
  by_contra hne
  let l₀ : Fin (compositeNullity hD.isHermitian) := ⟨0, Nat.pos_of_ne_zero hne⟩
  let Q1 := compositeQNonnull hD.isHermitian
  let Q0 := compositeQNull hD.isHermitian
  have hDQ0 : D * Q0 = 0 := by
    calc D * Q0 = (Q1 * compositeSigmaNonnull hD.isHermitian * Q1ᴴ) * Q0 := by
          rw [← eq_compositeQNonnull_mul_sigma_mul_conjTranspose hD.posSemidef]
      _ = Q1 * compositeSigmaNonnull hD.isHermitian * (Q1ᴴ * Q0) := by simp only [Matrix.mul_assoc]
      _ = 0 := by
          rw [conjTranspose_compositeQNonnull_mul_compositeQNull hD.isHermitian, Matrix.mul_zero]
  let q : Fin M → ℂ := fun r ↦ Q0 r l₀
  have hq_norm : star q ⬝ᵥ q = 1 := by
    have h := congrFun (congrFun (conjTranspose_compositeQNull_mul_self hD.isHermitian) l₀) l₀
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
    simp only [q, dotProduct, Pi.star_apply, Matrix.conjTranspose_apply] at h ⊢
    exact h
  have hq_ne : q ≠ 0 := fun h0 ↦ zero_ne_one (by rwa [h0, dotProduct_zero] at hq_norm)
  have hDq : D *ᵥ q = 0 := by
    ext r
    have h := congrFun (congrFun hDQ0 r) l₀
    simpa [q, Matrix.mulVec, dotProduct, Matrix.mul_apply] using h
  have hpos_quad := hD.re_dotProduct_pos hq_ne
  rw [hDq, dotProduct_zero, map_zero] at hpos_quad
  exact lt_irrefl 0 hpos_quad

/-- Uniqueness of the primal-optimal covariance under full-rank composite matrix `D* ≻ 0`: when
`D*` is strictly positive definite at a dual-optimal `(λ*, ν*, Z*)`, every global maximizer `S_opt`
on `p1SchurFeasible` equals `dualOptCovZeroExt H_ID sigmaIDSq hDh`. -/
theorem unique_optimal_eq_dualOptCovZeroExt_of_posDef {NID NEH M : ℕ} (NS : ℕ)
    (H_ID : Matrix (Fin NID) (Fin M) ℂ) (H_EH : Matrix (Fin NEH) (Fin M) ℂ)
    (theta : ℝ) (alpha : ℂ) (L : ℕ) {sigmaSSq sigmaIDSq P GammaEH GammaS : ℝ}
    (hsigmaID : 0 < sigmaIDSq) {lam_star nu_star : ℝ} {Z_star : Matrix (Fin 2) (Fin 2) ℂ}
    (hd : (lam_star, nu_star, Z_star) ∈ p1DualDomain NS H_ID H_EH theta)
    (hgap : p1DualFunc NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS
      lam_star nu_star Z_star =
      p1SchurOptVal NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS)
    (hD_pd : (compositeMatrix NS H_EH theta lam_star nu_star Z_star).PosDef)
    {hDh : (compositeMatrix NS H_EH theta lam_star nu_star Z_star).IsHermitian}
    {S_opt : Matrix (Fin M) (Fin M) ℂ}
    (hS_opt : S_opt ∈ p1SchurFeasible NS H_EH theta alpha L sigmaSSq P GammaEH GammaS)
    (hmax : IsMaxOn (achievableRate H_ID sigmaIDSq)
      (p1SchurFeasible NS H_EH theta alpha L sigmaSSq P GammaEH GammaS) S_opt) :
    S_opt = dualOptCovZeroExt H_ID sigmaIDSq hDh := by
  have hemp : IsEmpty (Fin (compositeNullity hDh)) := by
    rw [compositeNullity_eq_zero_of_posDef hD_pd]; exact Fin.isEmpty
  have hprop := (prop2_optimal_iff_nullspaceCompletionFeasible NS H_ID H_EH theta alpha L
    hsigmaID hd hgap).1 hS_opt hmax
  have h10 : (compositeQNonnull hDh)ᴴ * S_opt * compositeQNull hDh = 0 := by
    ext i l; exact isEmptyElim l
  have h00 : (compositeQNull hDh)ᴴ * S_opt * compositeQNull hDh = 0 := by
    ext l₁ l₂; exact isEmptyElim l₁
  rw [hprop.2.2, h10, h00, ← dualOptCovZeroExt_eq_reconstructBlockCov]

/-- Nullspace invariance of communication rate: when `D ⪰ 0` and `R(H_ID^H) ⊆ R(D)`, the
achievable communication rate of `reconstructBlockCov hDh S11 S10 S00` is independent of
`(S10, S00)` and equals that of `reconstructBlockCov hDh S11 0 0`. -/
theorem achievableRate_reconstructBlockCov_eq_zeroExt {NID M : ℕ}
    (H_ID : Matrix (Fin NID) (Fin M) ℂ) (sigmaIDSq : ℝ)
    {D : Matrix (Fin M) (Fin M) ℂ} (hD : D.PosSemidef)
    (hrange : LinearMap.range H_IDᴴ.mulVecLin ≤ LinearMap.range D.mulVecLin)
    {hDh : D.IsHermitian}
    (S11 : Matrix (Fin (compositeRank hDh)) (Fin (compositeRank hDh)) ℂ)
    (S10 : Matrix (Fin (compositeRank hDh)) (Fin (compositeNullity hDh)) ℂ)
    (S00 : Matrix (Fin (compositeNullity hDh)) (Fin (compositeNullity hDh)) ℂ) :
    achievableRate H_ID sigmaIDSq (reconstructBlockCov hDh S11 S10 S00) =
      achievableRate H_ID sigmaIDSq (reconstructBlockCov hDh S11 0 0) := by
  rw [achievableRate_eq_reduced_of_range_le H_ID sigmaIDSq hD hrange,
    achievableRate_eq_reduced_of_range_le H_ID sigmaIDSq hD hrange]
  change achievableRate (H_ID * compositeQNonnull hDh) sigmaIDSq
    ((compositeQNonnull hDh)ᴴ * reconstructBlockCov hDh S11 S10 S00 * compositeQNonnull hDh) =
    achievableRate (H_ID * compositeQNonnull hDh) sigmaIDSq
      ((compositeQNonnull hDh)ᴴ * reconstructBlockCov hDh S11 0 0 * compositeQNonnull hDh)
  rw [conjTranspose_QNonnull_mul_reconstructBlockCov_mul_QNonnull,
    conjTranspose_QNonnull_mul_reconstructBlockCov_mul_QNonnull]

end BlockReconstruction

/-! ### Section 4: Vertex Metric Ordering and Pareto Sufficiency -/

section VertexOrderingAndParetoSufficiency

/-- CRB vertex ordering between `cminCov` and `rmaxCov`: when `M < N_S`, `0 < M`, `0 < L`,
`cos θ ≠ 0`, `α ≠ 0`, `0 < σ_S²`, `0 < P`, and `rmaxCov` has positive target illumination,
`CRB(S_S) ≤ CRB(S_ID)`. -/
theorem crb_cminCov_le_crb_rmaxCov {NID NS M L : ℕ} (hNM : M < NS) (hM : 0 < M) (hL : 0 < L)
    (H_ID : Matrix (Fin NID) (Fin M) ℂ) {theta : ℝ} (hcos : Real.cos theta ≠ 0)
    {alpha : ℂ} (halpha : alpha ≠ 0) {sigmaSSq sigmaIDSq P : ℝ}
    (hsigmaS : 0 < sigmaSSq) (hP : 0 < P)
    (hill : 0 < (((targetResponse NS M theta)ᴴ * targetResponse NS M theta *
      rmaxCov H_ID sigmaIDSq P).trace).re) :
    crb NS M theta alpha L sigmaSSq (cminCov M theta P) ≤
      crb NS M theta alpha L sigmaSSq (rmaxCov H_ID sigmaIDSq P) :=
  isMinOn_crb_cminCov hNM hM hL hcos halpha hsigmaS hP
    ⟨posSemidef_rmaxCov H_ID sigmaIDSq P, trace_rmaxCov_le H_ID sigmaIDSq hP.le, hill⟩

/-- CRB vertex ordering between `cminCov` and `emaxCov`: when `M < N_S`, `0 < M`, `0 < L`,
`cos θ ≠ 0`, `α ≠ 0`, `0 < σ_S²`, `0 < P`, and `emaxCov` has positive target illumination,
`CRB(S_S) ≤ CRB(S_EH)`. -/
theorem crb_cminCov_le_crb_emaxCov {NEH NS M L : ℕ} (hNM : M < NS) (hM : 0 < M) (hL : 0 < L)
    (H_EH : Matrix (Fin NEH) (Fin M) ℂ) {theta : ℝ} (hcos : Real.cos theta ≠ 0)
    {alpha : ℂ} (halpha : alpha ≠ 0) {sigmaSSq P : ℝ}
    (hsigmaS : 0 < sigmaSSq) (hP : 0 < P)
    (hill : 0 < (((targetResponse NS M theta)ᴴ * targetResponse NS M theta *
      emaxCov H_EH P).trace).re) :
    crb NS M theta alpha L sigmaSSq (cminCov M theta P) ≤
      crb NS M theta alpha L sigmaSSq (emaxCov H_EH P) :=
  isMinOn_crb_cminCov hNM hM hL hcos halpha hsigmaS hP
    ⟨posSemidef_emaxCov H_EH hP.le, (trace_emaxCov_eq hM H_EH P).le, hill⟩

/-- Harvested-energy vertex ordering between `rmaxCov` and `emaxCov`: when `0 ≤ P`,
`E(S_ID) ≤ E(S_EH)`. -/
theorem harvestedEnergy_rmaxCov_le_emaxCov {NID NEH M : ℕ}
    (H_ID : Matrix (Fin NID) (Fin M) ℂ) (H_EH : Matrix (Fin NEH) (Fin M) ℂ)
    (sigmaIDSq : ℝ) {P : ℝ} (hP : 0 ≤ P) :
    harvestedEnergy H_EH (rmaxCov H_ID sigmaIDSq P) ≤ harvestedEnergy H_EH (emaxCov H_EH P) :=
  isMaxOn_harvestedEnergy_emaxCov H_EH P
    ⟨posSemidef_rmaxCov H_ID sigmaIDSq P, trace_rmaxCov_le H_ID sigmaIDSq hP⟩

/-- Achievable-rate vertex ordering between `emaxCov` and `rmaxCov`: when `0 < σ_ID²`, `0 < M`,
and `0 ≤ P`, `R(S_EH) ≤ R(S_ID)`. -/
theorem achievableRate_emaxCov_le_rmaxCov {NID NEH M : ℕ}
    (H_ID : Matrix (Fin NID) (Fin M) ℂ) (H_EH : Matrix (Fin NEH) (Fin M) ℂ)
    {sigmaIDSq P : ℝ} (hsigmaID : 0 < sigmaIDSq) (hM : 0 < M) (hP : 0 ≤ P) :
    achievableRate H_ID sigmaIDSq (emaxCov H_EH P) ≤
      achievableRate H_ID sigmaIDSq (rmaxCov H_ID sigmaIDSq P) :=
  isMaxOn_achievableRate_rmaxCov H_ID hsigmaID hP
    ⟨posSemidef_emaxCov H_EH hP, (trace_emaxCov_eq hM H_EH P).le⟩

/-- Achievable-rate vertex ordering between `cminCov` and `rmaxCov`: when `0 < σ_ID²`, `0 < M`,
and `0 ≤ P`, `R(S_S) ≤ R(S_ID)`. -/
theorem achievableRate_cminCov_le_rmaxCov {NID M : ℕ}
    (H_ID : Matrix (Fin NID) (Fin M) ℂ) (theta : ℝ)
    {sigmaIDSq P : ℝ} (hsigmaID : 0 < sigmaIDSq) (hM : 0 < M) (hP : 0 ≤ P) :
    achievableRate H_ID sigmaIDSq (cminCov M theta P) ≤
      achievableRate H_ID sigmaIDSq (rmaxCov H_ID sigmaIDSq P) :=
  isMaxOn_achievableRate_rmaxCov H_ID hsigmaID hP
    ⟨posSemidef_cminCov M theta hP, (trace_cminCov_eq hM theta P).le⟩

/-- Convexity of the Schur-complement SDP feasible set `ceSchurFeasible` for the C-E edge. -/
theorem ceSchurFeasible_convex {M : ℕ} (NS : ℕ) (theta : ℝ) (alpha : ℂ) (L : ℕ)
    (sigmaSSq P crbCap : ℝ) :
    Convex ℝ (ceSchurFeasible NS (M := M) theta alpha L sigmaSSq P crbCap) := by
  rintro S₁ ⟨hS₁, hLMI₁, htr₁⟩ S₂ ⟨hS₂, hLMI₂, htr₂⟩ a b ha hb hab
  let S := a • S₁ + b • S₂
  refine ⟨(hS₁.smul ha).add (hS₂.smul hb),
    schurCrbMatrix_convex_combo theta _ hLMI₁ hLMI₂ ha hb hab, ?_⟩
  have htr_eq : (S.trace).re = a * (S₁.trace).re + b * (S₂.trace).re := by
    simp [S, Complex.real_smul]
  rw [htr_eq]
  calc a * (S₁.trace).re + b * (S₂.trace).re
      ≤ a * P + b * P := add_le_add (mul_le_mul_of_nonneg_left htr₁ ha)
        (mul_le_mul_of_nonneg_left htr₂ hb)
    _ = (a + b) * P := by ring
    _ = P := by rw [hab, one_mul]

/-- Dual-multiplier sufficiency for Pareto optimality on `creRegion`: if `S_opt ∈ p1Feasible`
attains the dual function `p1DualFunc ... λ* ν* Z*` with `0 < λ*`, `0 ≤ ν*`, `Z* ⪰ 0`, and
`0 < Re(z_1*)`, then `(Γ_S, R(S_opt), Γ_EH)` is Pareto-optimal in `creRegion`. -/
theorem isParetoOptimal_of_p1_dual_pos {NID NEH M L : ℕ} (NS : ℕ)
    (hNS : 1 < NS) (hL : 0 < L)
    (H_ID : Matrix (Fin NID) (Fin M) ℂ) (H_EH : Matrix (Fin NEH) (Fin M) ℂ)
    {theta : ℝ} (hcos : Real.cos theta ≠ 0) {alpha : ℂ} (halpha : alpha ≠ 0)
    {sigmaSSq sigmaIDSq P GammaEH GammaS : ℝ} (hsigmaS : 0 < sigmaSSq) (hGammaS : 0 < GammaS)
    {S_opt : Matrix (Fin M) (Fin M) ℂ}
    (hS_opt : S_opt ∈ p1Feasible NS H_EH theta alpha L sigmaSSq P GammaEH GammaS)
    {lam_star nu_star : ℝ} {Z_star : Matrix (Fin 2) (Fin 2) ℂ}
    (hlam : 0 < lam_star) (hnu : 0 ≤ nu_star) (hZ : Z_star.PosSemidef)
    (hZ00 : 0 < (Z_star 0 0).re)
    (hbdd : BddAbove ((fun S ↦ p1Lagrangian NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P
      GammaEH GammaS S lam_star nu_star Z_star) '' {S | S.PosSemidef}))
    (heq : achievableRate H_ID sigmaIDSq S_opt =
      p1DualFunc NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS
        lam_star nu_star Z_star) :
    IsParetoOptimal (creRegion NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P)
      (GammaS, achievableRate H_ID sigmaIDSq S_opt, GammaEH) := by
  rw [isParetoOptimal_iff]
  refine ⟨(mem_creRegion_iff_exists_p1Feasible NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P
    GammaEH GammaS _).mpr ⟨S_opt, hS_opt, le_rfl⟩, ?_⟩
  rintro ⟨c', r', e'⟩ hpt' hc' hr' he'
  rw [mem_creRegion_iff] at hpt'
  obtain ⟨S', hS'_psd, htr', hill', hcrb', hrS', heS'⟩ := hpt'
  have hS'_feas : S' ∈ p1Feasible NS H_EH theta alpha L sigmaSSq P GammaEH GammaS :=
    ⟨hS'_psd, he'.trans heS', hill', hcrb'.trans hc', htr'⟩
  have hS'_schur : S' ∈ p1SchurFeasible NS H_EH theta alpha L sigmaSSq P GammaEH GammaS :=
    (p1Feasible_iff_p1SchurFeasible NS hNS hL H_EH hcos halpha hsigmaS hGammaS hill').mp hS'_feas
  have hLMI' := hS'_schur.2.2.1
  have hweak := rate_le_p1Lagrangian_of_mem_p1SchurFeasible NS H_ID H_EH theta alpha L sigmaSSq
    sigmaIDSq P GammaEH GammaS hS'_schur hlam.le hnu hZ
  have hsup : p1Lagrangian NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS
      S' lam_star nu_star Z_star ≤
      p1DualFunc NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS
        lam_star nu_star Z_star := le_csSup hbdd ⟨S', hS'_psd, rfl⟩
  have hr_eq : r' = achievableRate H_ID sigmaIDSq S_opt := by linarith
  have hlag_eq : p1Lagrangian NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS
      S' lam_star nu_star Z_star = achievableRate H_ID sigmaIDSq S' := by linarith
  set invG : ℝ := sigmaSSq / (2 * Complex.normSq alpha * (L : ℝ) * GammaS)
  let M' := schurCrbMatrix (NS := NS) theta invG S'
  have hlag_exp : p1Lagrangian NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS
      S' lam_star nu_star Z_star = achievableRate H_ID sigmaIDSq S' +
        lam_star * (harvestedEnergy H_EH S' - GammaEH) +
        nu_star * (P - (S'.trace).re) + Matrix.hermTraceInner Z_star M' :=
    p1Lagrangian_eq_rate_add_constraints NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P
      GammaEH GammaS hS'_psd.isHermitian hZ.isHermitian
  have hsum0 : lam_star * (harvestedEnergy H_EH S' - GammaEH) +
      nu_star * (P - (S'.trace).re) + Matrix.hermTraceInner Z_star M' = 0 := by linarith
  have ht1_nn : 0 ≤ lam_star * (harvestedEnergy H_EH S' - GammaEH) :=
    mul_nonneg hlam.le (sub_nonneg.mpr (he'.trans heS'))
  have ht2_nn : 0 ≤ nu_star * (P - (S'.trace).re) := mul_nonneg hnu (sub_nonneg.mpr htr')
  have ht3_nn : 0 ≤ Matrix.hermTraceInner Z_star M' := hZ.hermTraceInner_nonneg hLMI'
  have ht1_0 : lam_star * (harvestedEnergy H_EH S' - GammaEH) = 0 := by linarith
  have ht3_0 : Matrix.hermTraceInner Z_star M' = 0 := by linarith
  have hE_eq : harvestedEnergy H_EH S' = GammaEH :=
    sub_eq_zero.mp ((mul_eq_zero.mp ht1_0).resolve_left hlam.ne')
  have he_eq : e' = GammaEH := le_antisymm (heS'.trans_eq hE_eq) he'
  have hZM0 : Z_star * M' = 0 := (hZ.hermTraceInner_eq_zero_iff_mul_eq_zero hLMI').mp ht3_0
  have hZM00 : (Z_star * M') 0 0 = 0 := by rw [hZM0]; rfl
  have hZM01 : (Z_star * M') 0 1 = 0 := by rw [hZM0]; rfl
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at hZM00 hZM01
  have hZ00_ne : Z_star 0 0 ≠ 0 := fun h0 ↦ by
    have hre : (Z_star 0 0).re = 0 := by rw [h0]; rfl
    linarith
  have hdet_mul : Z_star 0 0 * M'.det = 0 := by
    rw [Matrix.det_fin_two]
    calc Z_star 0 0 * (M' 0 0 * M' 1 1 - M' 0 1 * M' 1 0)
        = (Z_star 0 0 * M' 0 0 + Z_star 0 1 * M' 1 0) * M' 1 1 -
            (Z_star 0 0 * M' 0 1 + Z_star 0 1 * M' 1 1) * M' 1 0 := by ring
      _ = 0 := by rw [hZM00, hZM01]; ring
  have hdet0 : M'.det = 0 := (mul_eq_zero.mp hdet_mul).resolve_left hZ00_ne
  let A := targetResponse NS M theta
  let Adot := targetResponseDeriv NS M theta
  set u : ℝ := (Adotᴴ * Adot * S').trace.re
  set v : ℝ := (Aᴴ * A * S').trace.re
  set w : ℂ := (Adotᴴ * A * S').trace
  have hM'_det : M'.det = (((u - invG) * v - Complex.normSq w : ℝ) : ℂ) := by
    rw [Matrix.det_fin_two]
    simp only [M', schurCrbMatrix_apply, ↓reduceIte, one_ne_zero, u, v, w, A, Adot]
    have hw_conj : star w * w = ((Complex.normSq w : ℝ) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
        Complex.normSq_eq_norm_sq]
    rw [hw_conj]; push_cast; ring
  have hdet_real : (u - invG) * v - Complex.normSq w = 0 := by
    rw [hM'_det] at hdet0; exact_mod_cast hdet0
  have halpha_pos : 0 < Complex.normSq alpha := Complex.normSq_pos.mpr halpha
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hden_eq : crbDenom NS M theta S' = invG * v := by
    rw [crbDenom_def]; change u * v - Complex.normSq w = invG * v; linarith
  have hv_pos : 0 < v := hill'
  have hcrb_eq : crb NS M theta alpha L sigmaSSq S' = GammaS := by
    rw [crb_def]
    change (sigmaSSq / (2 * Complex.normSq alpha * (L : ℝ))) * (v / crbDenom NS M theta S') = _
    rw [hden_eq]; dsimp only [invG]
    field_simp [halpha_pos.ne', hL_pos.ne', hsigmaS.ne', hGammaS.ne', hv_pos.ne']
  exact ⟨le_antisymm hc' (hcrb_eq ▸ hcrb'), hr_eq, he_eq⟩

end VertexOrderingAndParetoSufficiency

end Papers.arxiv_2210_16716
