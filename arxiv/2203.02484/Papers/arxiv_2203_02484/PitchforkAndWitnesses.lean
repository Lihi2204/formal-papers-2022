module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilias Panagiotopoulos, Jens Starke, Jan
   Sieber, Wolfram Just, "Continuation with Non-invasive Control Schemes: Revealing Unstable
   States in a Pedestrian Evacuation Scenario", arXiv:2203.02484,
   https://arxiv.org/abs/2203.02484, DOI: https://doi.org/10.1137/22m1482032. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Observability
public import PaperLib.LinearAlgebra.KalmanObservability.Decomposition
public import PaperLib.Optimization.Control.Controllability.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2203_02484.Controllability
public import Papers.arxiv_2203_02484.Defs
public import Papers.arxiv_2203_02484.SlowDimension

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Pitchfork Bifurcation Analysis, Joint Non-Vacuity Witnesses, and Source Discrepancies

This module completes the formalization of `arXiv:2203.02484` under standard Lean axioms:

1. **Reflection-symmetry pitchfork obstruction**: under `R f(x, μ, 0) = f(R x, μ, 0)` at a
   symmetric equilibrium `R x_eq = x_eq`, differentiation gives `R * fx = fx * R` and
   `R *ᵥ fμ = fμ`, so any nonzero antisymmetric left null-vector of `fx` destroys regularity of
   `(R_μ, fx * R_u)` and ZIE controllability for every `a`, instantiated on `μ x + x^3 + u`.
2. **Symmetry-enforcing control law**: the extended integral feedback law
   `(f(x, μ, a_u u + a_wo x_wo), u, pᵀ (R - I) x)` lifts every symmetric equilibrium, is strictly
   non-invasive on the symmetric branch of the 1D pitchfork normal form, linearizes to
   `(pitchfork1DA, pitchfork1DB)`, and is controllable iff `a_u ≠ 0`, `a_wo ≠ 0`, and
   `p (r - 1) f_u ≠ 0`.
3. **Intended-domain joint non-vacuity witnesses**: a 2D two-timescale fold system jointly
   satisfying `IsEquilibriumBranch`, `HasSingleSlowMode`, `HasPartialObservability`, washout
   failure, and ZIE success, plus a 2D simultaneous washout/parameter-control failure witness.
4. **Compiling errata counterexamples**: finite-dimensional witnesses refuting the three source
   discrepancies logged in `README.md#formalization-notes`.

## Main declarations

- `Papers.arxiv_2203_02484.reflection_symmetry_deriv_eq`,
  `Papers.arxiv_2203_02484.exists_antisymmetric_left_nullvec_of_comm`,
  `Papers.arxiv_2203_02484.vecMul_zie_pencil_eq_zero_of_reflection_pitchfork`,
  `Papers.arxiv_2203_02484.det_zie_pencil_eq_zero_of_reflection_pitchfork`,
  `Papers.arxiv_2203_02484.not_isRegularMatrixPair_of_reflection_pitchfork`,
  `Papers.arxiv_2203_02484.not_isControllable_zie_of_reflection_pitchfork`,
  `Papers.arxiv_2203_02484.pitchforkNormalForm`,
  `Papers.arxiv_2203_02484.pitchforkNormalFormVec`,
  `Papers.arxiv_2203_02484.not_isControllable_zie_pitchforkNormalForm`:
  reflection-symmetry pitchfork obstruction.
- `Papers.arxiv_2203_02484.pitchforkSymmetryField`,
  `Papers.arxiv_2203_02484.pitchforkSymmetryField_eq_zero_iff`,
  `Papers.arxiv_2203_02484.pitchforkSymmetryField_symmetric_eq_zero`,
  `Papers.arxiv_2203_02484.pitchforkNormalForm_symmetryField_eq_zero_iff`,
  `Papers.arxiv_2203_02484.pitchfork1DNormalFormField`,
  `Papers.arxiv_2203_02484.hasFDerivAt_pitchfork1D_normalForm`,
  `Papers.arxiv_2203_02484.det_controllabilitySquareMatrix_pitchfork1D`,
  `Papers.arxiv_2203_02484.isControllable_pitchfork1D_iff`,
  `Papers.arxiv_2203_02484.isControllable_pitchfork1D_normalForm`,
  `Papers.arxiv_2203_02484.isControllable_pitchfork1D_normalForm_witness`,
  `Papers.arxiv_2203_02484.not_isControllable_pitchfork1D_of_symm_preserving`:
  symmetry-enforcing pitchfork control law and controllability characterization.
- `Papers.arxiv_2203_02484.fold2DF`, `Papers.arxiv_2203_02484.fold2DG`,
  `Papers.arxiv_2203_02484.fold2DXEq`, `Papers.arxiv_2203_02484.fold2DμEq`,
  `Papers.arxiv_2203_02484.fold2DμEq_def`, `Papers.arxiv_2203_02484.fold2DFx`,
  `Papers.arxiv_2203_02484.isEquilibriumBranch_fold2D`,
  `Papers.arxiv_2203_02484.hasFDerivAt_fold2DF`,
  `Papers.arxiv_2203_02484.hasSingleSlowMode_fold2D_at_fold`,
  `Papers.arxiv_2203_02484.hasPartialObservability_fold2D_at_fold`,
  `Papers.arxiv_2203_02484.fold2D_washout_fails_zie_succeeds`,
  `Papers.arxiv_2203_02484.simultaneousFailureFx`,
  `Papers.arxiv_2203_02484.simultaneousFailure_zie_succeeds`:
  intended-domain 2D fold and simultaneous-failure non-vacuity witnesses.
- `Papers.arxiv_2203_02484.cor_proof_typo_counterexample`,
  `Papers.arxiv_2203_02484.erratumTangentFx`,
  `Papers.arxiv_2203_02484.stable_projection_tangent_erratum_counterexample`,
  `Papers.arxiv_2203_02484.zie_zero_gains_stable_branch_counterexample`:
  compiling counterexamples for documented source discrepancies.

## Source correspondence

Compiled source `Pedestrian_flows_revised.tex` (`arXiv:2203.02484`):
-  (L1965–1970): `reflection_symmetry_deriv_eq`,
  `not_isRegularMatrixPair_of_reflection_pitchfork`,
  `not_isControllable_zie_of_reflection_pitchfork`, `not_isControllable_zie_pitchforkNormalForm`.
-  (L1971–1984): `pitchforkSymmetryField`,
  `pitchforkNormalForm_symmetryField_eq_zero_iff`, `hasFDerivAt_pitchfork1D_normalForm`,
  `det_controllabilitySquareMatrix_pitchfork1D`, `isControllable_pitchfork1D_iff`,
  `isControllable_pitchfork1D_normalForm`, `not_isControllable_pitchfork1D_of_symm_preserving`.
-  proof (L988): `cor_proof_typo_counterexample`.
- – (L1259):
  `stable_projection_tangent_erratum_counterexample`.
-  (L1365): `zie_zero_gains_stable_branch_counterexample`.
-/

public section

open Matrix Polynomial

namespace Papers.arxiv_2203_02484

/-! ### Private Linear-Algebraic Helpers -/

section PrivateHelpers

/-- Over any commutative domain, a matrix admitting a nonzero left null-vector has zero
determinant. -/
private lemma det_eq_zero_of_vecMul_eq_zero {S : Type*} [CommRing S] [IsDomain S] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) S} {w : Fin n → S} (hw0 : w ≠ 0) (hw : w ᵥ* M = 0) :
    M.det = 0 := by
  have hmul : w ᵥ* (M * M.adjugate) = 0 := by
    rw [← Matrix.vecMul_vecMul, hw, Matrix.zero_vecMul]
  rw [Matrix.mul_adjugate] at hmul
  have hsmul : M.det • w = 0 := by
    simpa [Matrix.vecMul_smul, Matrix.vecMul_one] using hmul
  have hi : ∃ i : Fin n, w i ≠ 0 := by
    by_contra h
    push Not at h
    exact hw0 (funext h)
  obtain ⟨i, hi⟩ := hi
  have h0 : M.det * w i = 0 := by
    simpa [Pi.smul_apply, smul_eq_mul] using congr_fun hsmul i
  exact (mul_eq_zero.mp h0).resolve_right hi

/-- Over a field, a square matrix on `Fin n` has full rank iff its determinant is nonzero. -/
private lemma rank_eq_card_iff_det_ne_zero_fin {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) :
    A.rank = Fintype.card (Fin n) ↔ A.det ≠ 0 := by
  have hrange : LinearMap.range A.mulVecLin = ⊤ ↔ A.det ≠ 0 := by
    rw [LinearMap.range_eq_top, ← LinearMap.injective_iff_surjective, ← LinearMap.ker_eq_bot,
      Submodule.eq_bot_iff]
    constructor
    · intro hinj hdet
      obtain ⟨v, hv0, hv⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := A)).mpr hdet
      exact hv0 (hinj v hv)
    · intro hdet v hv
      by_contra hv0
      exact hdet ((Matrix.exists_mulVec_eq_zero_iff (M := A)).mp ⟨v, hv0, hv⟩)
  rw [← hrange]
  constructor
  · intro hrank
    exact Submodule.eq_top_of_finrank_eq (hrank.trans (Module.finrank_pi K).symm)
  · intro htop
    simp only [Matrix.rank]
    rw [htop]
    simp

/-- Over a field, single-input controllability on `Fin n` is equivalent to nonsingularity of
`controllabilitySquareMatrix`. -/
private lemma isControllable_replicateCol_fin_iff_det_ne_zero {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (b : Fin n → K) :
    A.IsControllable (Matrix.replicateCol (Fin 1) b) ↔
      (controllabilitySquareMatrix A b).det ≠ 0 := by
  let e : Fin n ≃ Fin (Fintype.card (Fin n)) := finCongr (Fintype.card_fin n).symm
  have hrange :
      LinearMap.range (controllabilitySquareMatrix A b).mulVecLin =
        LinearMap.range (Matrix.controllabilityVectorMatrix A b).mulVecLin := by
    ext v
    simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨u, rfl⟩
      refine ⟨u ∘ e.symm, ?_⟩
      ext i
      simp only [Matrix.mulVec, dotProduct, controllabilitySquareMatrix_def,
        Matrix.submatrix_apply, id_eq]
      rw [← Equiv.sum_comp e]
      simp [e]
    · rintro ⟨w, rfl⟩
      refine ⟨w ∘ e, ?_⟩
      ext i
      simp only [Matrix.mulVec, dotProduct, controllabilitySquareMatrix_def,
        Matrix.submatrix_apply, id_eq]
      rw [← Equiv.sum_comp e]
      simp [e]
  have hrank : (controllabilitySquareMatrix A b).rank =
      (Matrix.controllabilityVectorMatrix A b).rank := by
    simp only [Matrix.rank]
    rw [hrange]
  rw [← Matrix.controllabilityRank_eq_card_iff_isControllable,
    Matrix.controllabilityRank_replicateCol_eq_rank_controllabilityVectorMatrix, ← hrank,
    rank_eq_card_iff_det_ne_zero_fin]

/-- Single-slow-mode certificate for any 2×2 lower-triangular matrix `[[lamC, 0], [c, -10]]` with
right slow eigenvector `![1, v1]` (`c - 10 * v1 = lamC * v1`) and left eigenvector `![1, 0]`. -/
private lemma hasSingleSlowMode_lowerTri_fin2 {fx : Matrix (Fin 2) (Fin 2) ℝ}
    {lamC c v1 : ℝ}
    (h00 : fx 0 0 = lamC) (h01 : fx 0 1 = 0) (h10 : fx 1 0 = c) (h11 : fx 1 1 = -10)
    (hv1 : c - 10 * v1 = lamC * v1) :
    HasSingleSlowMode fx lamC ![1, v1] ![1, 0] (1 / 2) 2 (1 / 10) := by
  rw [hasSingleSlowMode_iff]
  refine ⟨?_, ?_, ?_, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · ext i
    fin_cases i
    · change (fx *ᵥ ![1, v1]) 0 = lamC * 1
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h00, h01]
    · change (fx *ᵥ ![1, v1]) 1 = lamC * v1
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, h10, h11]
      linarith
  · ext j
    fin_cases j
    · change (![1, 0] ᵥ* fx) 0 = lamC * 1
      simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, h00]
    · change (![1, 0] ᵥ* fx) 1 = lamC * 0
      simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, h01]
  · simp [dotProduct, Fin.sum_univ_two]
  · intro μ v hv0 horth heig
    have hv0_eq : v 0 = 0 := by
      simpa [dotProduct, Fin.sum_univ_two] using horth
    have hv1_ne : v 1 ≠ 0 := by
      intro hv1_z
      apply hv0
      ext i
      fin_cases i
      · exact hv0_eq
      · exact hv1_z
    have hrow1 := congr_fun heig 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply, h11, hv0_eq,
      mul_zero, zero_add, Pi.smul_apply, smul_eq_mul] at hrow1
    have hμ : μ = (-10 : ℂ) := by
      have hcast : algebraMap ℝ ℂ (-10 : ℝ) = (-10 : ℂ) := by simp
      rw [hcast] at hrow1
      have h' : ((-10 : ℂ) - μ) * v 1 = 0 := by linear_combination hrow1
      exact (sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_right hv1_ne)).symm
    rw [hμ]
    norm_num
  · intro v horth
    have hv0 : v 0 = 0 := by
      simpa [dotProduct, Fin.sum_univ_two] using horth
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    fin_cases i
    · change ‖v 0‖ ≤ _
      rw [hv0, norm_zero]
      positivity
    · change ‖v 1‖ ≤ _
      have hrow1 : (fx *ᵥ v) 1 = -10 * v 1 := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h11, hv0]
      have hle : ‖(fx *ᵥ v) 1‖ ≤ ‖fx *ᵥ v‖ := norm_le_pi_norm (fx *ᵥ v) 1
      rw [hrow1, norm_mul, Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
        at hle
      have hnn : 0 ≤ ‖v 1‖ := norm_nonneg _
      linarith

end PrivateHelpers

/-! ### 1. Pitchfork Bifurcation Obstruction under Reflection Symmetry -/

section PitchforkObstruction

/-- Differentiating a linear reflection symmetry `R *ᵥ f (x, μ, 0) = f (R *ᵥ x, μ, 0)` at a
symmetric equilibrium point `(xEq, μEq)` with `R *ᵥ xEq = xEq` shows that the state Jacobian
commutes with `R` (`R * fx = fx * R`) and the parameter sensitivity is `R`-invariant
(`R *ᵥ fμ = fμ`). -/
theorem reflection_symmetry_deriv_eq {n : Type*} [Fintype n]
    {R fx : Matrix n n ℝ} {f : (n → ℝ) × ℝ × ℝ → (n → ℝ)}
    {Df : ((n → ℝ) × ℝ × ℝ) →L[ℝ] (n → ℝ)}
    {xEq fμ fu : n → ℝ} {μEq : ℝ}
    (hxEq : R *ᵥ xEq = xEq)
    (hsymm : ∀ x μ, R *ᵥ f (x, μ, 0) = f (R *ᵥ x, μ, 0))
    (hf : HasFDerivAt f Df (xEq, μEq, 0))
    (hDf : ∀ dx dμ du, Df (dx, dμ, du) = fx *ᵥ dx + dμ • fμ + du • fu) :
    R * fx = fx * R ∧ R *ᵥ fμ = fμ := by
  classical
  let LR : (n → ℝ) →L[ℝ] (n → ℝ) := R.mulVecLin.toContinuousLinearMap
  constructor
  · let ιX : (n → ℝ) → (n → ℝ) × ℝ × ℝ := fun x ↦ (x, μEq, 0)
    let DιX : (n → ℝ) →L[ℝ] (n → ℝ) × ℝ × ℝ :=
      (ContinuousLinearMap.id ℝ (n → ℝ)).prod (0 : (n → ℝ) →L[ℝ] (ℝ × ℝ))
    have hιX : HasFDerivAt ιX DιX xEq :=
      (hasFDerivAt_id xEq).prodMk (hasFDerivAt_const (μEq, (0 : ℝ)) xEq)
    have hL : HasFDerivAt (fun x ↦ LR (f (ιX x))) (LR.comp (Df.comp DιX)) xEq :=
      LR.hasFDerivAt.comp xEq (hf.comp xEq hιX)
    have hιR : HasFDerivAt (fun x ↦ ιX (LR x)) (DιX.comp LR) xEq := by
      have h' : HasFDerivAt ιX DιX (LR xEq) := by simpa [LR, hxEq] using hιX
      exact h'.comp xEq LR.hasFDerivAt
    have hR : HasFDerivAt (fun x ↦ f (ιX (LR x))) (Df.comp (DιX.comp LR)) xEq := by
      have hf' : HasFDerivAt f Df (ιX (LR xEq)) := by simpa [ιX, LR, hxEq] using hf
      exact hf'.comp xEq hιR
    have heq_fn : (fun x ↦ LR (f (ιX x))) = fun x ↦ f (ιX (LR x)) := by
      funext x
      exact hsymm x μEq
    have hD_eq : LR.comp (Df.comp DιX) = Df.comp (DιX.comp LR) :=
      (heq_fn ▸ hL).unique hR
    ext i j
    have hvec := congr_arg (fun T : (n → ℝ) →L[ℝ] (n → ℝ) ↦ T (Pi.single j 1)) hD_eq
    have hval : R *ᵥ (fx *ᵥ Pi.single j 1) = fx *ᵥ (R *ᵥ Pi.single j 1) := by
      simpa [LR, DιX, hDf] using hvec
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at hval
    simpa [Matrix.mulVec_single_one] using congr_fun hval i
  · let ιμ : ℝ → (n → ℝ) × ℝ × ℝ := fun μ ↦ (xEq, μ, 0)
    let Dιμ : ℝ →L[ℝ] (n → ℝ) × ℝ × ℝ :=
      (0 : ℝ →L[ℝ] (n → ℝ)).prod ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ))
    have hιμ : HasFDerivAt ιμ Dιμ μEq :=
      (hasFDerivAt_const xEq μEq).prodMk
        ((hasFDerivAt_id μEq).prodMk (hasFDerivAt_const (0 : ℝ) μEq))
    have hR : HasFDerivAt (fun μ ↦ f (ιμ μ)) (Df.comp Dιμ) μEq := hf.comp μEq hιμ
    have hL : HasFDerivAt (fun μ ↦ LR (f (ιμ μ))) (LR.comp (Df.comp Dιμ)) μEq :=
      LR.hasFDerivAt.comp μEq hR
    have heq_fn : (fun μ ↦ LR (f (ιμ μ))) = fun μ ↦ f (ιμ μ) := by
      funext μ
      simpa [ιμ, LR, hxEq] using hsymm xEq μ
    have hD_eq : LR.comp (Df.comp Dιμ) = Df.comp Dιμ := (heq_fn ▸ hL).unique hR
    have h1 := congr_arg (fun T : ℝ →L[ℝ] (n → ℝ) ↦ T (1 : ℝ)) hD_eq
    simpa [LR, Dιμ, hDf] using h1

/-- If `R` is an involution (`R * R = 1`) commuting with `fx`, then any left null-vector `w` of
`fx` that is not `R`-invariant (`w ᵥ* R ≠ w`) projects onto a nonzero antisymmetric left
null-vector `w - w ᵥ* R`. -/
theorem exists_antisymmetric_left_nullvec_of_comm {K n : Type*} [Ring K] [Fintype n]
    [DecidableEq n] {R fx : Matrix n n K} {w : n → K}
    (hR2 : R * R = 1) (hcomm : R * fx = fx * R)
    (hwfx : w ᵥ* fx = 0) (hw_nsym : w ᵥ* R ≠ w) :
    ∃ v : n → K, v ≠ 0 ∧ v ᵥ* R = -v ∧ v ᵥ* fx = 0 := by
  refine ⟨w - w ᵥ* R, sub_ne_zero.mpr hw_nsym.symm, ?_, ?_⟩
  · rw [Matrix.sub_vecMul, Matrix.vecMul_vecMul, hR2, Matrix.vecMul_one, neg_sub]
  · rw [Matrix.sub_vecMul, hwfx, Matrix.vecMul_vecMul, hcomm, ← Matrix.vecMul_vecMul, hwfx,
      Matrix.zero_vecMul, sub_self]

/-- Over any field of characteristic not `2`, an antisymmetric left null-vector `w` of `fx` under
a reflection symmetry preserving `fμ` annihilates every ZIE controllability pencil matrix
`a • (fx * R_u) + R_μ` on the left. -/
theorem vecMul_zie_pencil_eq_zero_of_reflection_pitchfork {K : Type*} [Field K] [NeZero (2 : K)]
    {n : ℕ} {R fx : Matrix (Fin n) (Fin n) K} {fμ fu w : Fin n → K}
    (hRfμ : R *ᵥ fμ = fμ) (hwR : w ᵥ* R = -w) (hwfx : w ᵥ* fx = 0) (a : K) :
    w ᵥ* (a • (fx * controllabilitySquareMatrix fx fu) +
      controllabilitySquareMatrix fx fμ) = 0 := by
  have hwfμ : w ⬝ᵥ fμ = 0 := by
    have hneg : w ⬝ᵥ fμ = -(w ⬝ᵥ fμ) := by
      calc
        w ⬝ᵥ fμ = w ⬝ᵥ (R *ᵥ fμ) := by rw [hRfμ]
        _ = (w ᵥ* R) ⬝ᵥ fμ := by rw [Matrix.dotProduct_mulVec]
        _ = (-w) ⬝ᵥ fμ := by rw [hwR]
        _ = -(w ⬝ᵥ fμ) := by rw [neg_dotProduct]
    have h2 : (2 : K) * (w ⬝ᵥ fμ) = 0 := by
      rw [two_mul]
      exact add_eq_zero_iff_eq_neg.mpr hneg
    exact (mul_eq_zero.mp h2).resolve_left (NeZero.ne (2 : K))
  rw [Matrix.vecMul_add, Matrix.vecMul_smul, ← Matrix.vecMul_vecMul, hwfx, Matrix.zero_vecMul,
    smul_zero, zero_add]
  ext j
  simp only [Matrix.vecMul, dotProduct, controllabilitySquareMatrix_apply, Pi.zero_apply]
  change w ⬝ᵥ (fx ^ (j : ℕ) *ᵥ fμ) = 0
  cases hj : (j : ℕ) with
  | zero => simpa using hwfμ
  | succ k =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hwfx, zero_dotProduct]

/-- Every matrix in the ZIE controllability pencil `a • (fx * R_u) + R_μ` is singular at a
reflection-symmetric pitchfork point. -/
theorem det_zie_pencil_eq_zero_of_reflection_pitchfork {K : Type*} [Field K] [NeZero (2 : K)]
    {n : ℕ} {R fx : Matrix (Fin n) (Fin n) K} {fμ fu w : Fin n → K}
    (hRfμ : R *ᵥ fμ = fμ) (hw0 : w ≠ 0) (hwR : w ᵥ* R = -w) (hwfx : w ᵥ* fx = 0) (a : K) :
    (a • (fx * controllabilitySquareMatrix fx fu) +
      controllabilitySquareMatrix fx fμ).det = 0 :=
  det_eq_zero_of_vecMul_eq_zero hw0
    (vecMul_zie_pencil_eq_zero_of_reflection_pitchfork hRfμ hwR hwfx a)

/-- At a reflection-symmetric pitchfork point with a nonzero antisymmetric left null-vector `w`,
the ZIE matrix pair `(R_μ, fx * R_u)` is never regular. -/
theorem not_isRegularMatrixPair_of_reflection_pitchfork {K : Type*} [Field K] [NeZero (2 : K)]
    {n : ℕ} {R fx : Matrix (Fin n) (Fin n) K} {fμ fu w : Fin n → K}
    (hRfμ : R *ᵥ fμ = fμ) (hw0 : w ≠ 0) (hwR : w ᵥ* R = -w) (hwfx : w ᵥ* fx = 0) :
    ¬ IsRegularMatrixPair (controllabilitySquareMatrix fx fμ)
      (fx * controllabilitySquareMatrix fx fu) := by
  rw [isRegularMatrixPair_iff, not_not, pencilDetPoly_def]
  let wC : Fin n → K[X] := fun i ↦ Polynomial.C (w i)
  have hwC0 : wC ≠ 0 := by
    intro h
    apply hw0
    ext i
    exact Polynomial.C_eq_zero.mp (congr_fun h i)
  have hmap : ∀ M : Matrix (Fin n) (Fin n) K, w ᵥ* M = 0 → wC ᵥ* M.map Polynomial.C = 0 := by
    intro M hM
    funext j
    simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, Pi.zero_apply, wC]
    have hsum : ∑ i : Fin n, Polynomial.C (w i) * Polynomial.C (M i j) =
        Polynomial.C (∑ i : Fin n, w i * M i j) := by
      simp [map_sum]
    rw [hsum, Polynomial.C_eq_zero]
    exact congr_fun hM j
  have h0 : w ᵥ* controllabilitySquareMatrix fx fμ = 0 := by
    simpa using vecMul_zie_pencil_eq_zero_of_reflection_pitchfork (fu := fu) hRfμ hwR hwfx (0 : K)
  have h1 : w ᵥ* (fx * controllabilitySquareMatrix fx fu) = 0 := by
    rw [← Matrix.vecMul_vecMul, hwfx, Matrix.zero_vecMul]
  have hwC_mul :
      wC ᵥ* ((controllabilitySquareMatrix fx fμ).map Polynomial.C +
        (Polynomial.X : K[X]) • (fx * controllabilitySquareMatrix fx fu).map Polynomial.C) = 0 := by
    rw [Matrix.vecMul_add, Matrix.vecMul_smul, hmap _ h0, hmap _ h1, smul_zero, add_zero]
  exact det_eq_zero_of_vecMul_eq_zero hwC0 hwC_mul

/-- Zero-in-equilibrium feedback control `(zieA fx fμ, zieB fu a)` is uncontrollable for every
weight `a` at any reflection-symmetric pitchfork point admitting a nonzero antisymmetric left
null-vector. -/
theorem not_isControllable_zie_of_reflection_pitchfork {K : Type*} [Field K] [NeZero (2 : K)]
    {n : ℕ} {R fx : Matrix (Fin n) (Fin n) K} {fμ fu w : Fin n → K}
    (hRfμ : R *ᵥ fμ = fμ) (hw0 : w ≠ 0) (hwR : w ᵥ* R = -w) (hwfx : w ᵥ* fx = 0) (a : K) :
    ¬ (zieA fx fμ).IsControllable (zieB fu a) := by
  rw [isControllable_zie_iff, not_not]
  exact det_zie_pencil_eq_zero_of_reflection_pitchfork hRfμ hw0 hwR hwfx a

/-- Scalar 1D pitchfork normal form `f(x, μ, u) = μ x + x^3 + u`. -/
def pitchforkNormalForm (x μ u : ℝ) : ℝ :=
  μ * x + x ^ 3 + u

/-- Definitional unfolding of `pitchforkNormalForm`. -/
theorem pitchforkNormalForm_def :
    pitchforkNormalForm = fun x μ u ↦ μ * x + x ^ 3 + u := by
  rfl

@[simp]
theorem pitchforkNormalForm_apply (x μ u : ℝ) :
    pitchforkNormalForm x μ u = μ * x + x ^ 3 + u := by
  rfl

/-- Vectorized 1D pitchfork normal form on `(Fin 1 → ℝ) × ℝ × ℝ → (Fin 1 → ℝ)`. -/
def pitchforkNormalFormVec (p : (Fin 1 → ℝ) × ℝ × ℝ) : Fin 1 → ℝ :=
  fun _ ↦ pitchforkNormalForm (p.1 0) p.2.1 p.2.2

/-- Definitional unfolding of `pitchforkNormalFormVec`. -/
theorem pitchforkNormalFormVec_def :
    pitchforkNormalFormVec = fun p _ ↦ pitchforkNormalForm (p.1 0) p.2.1 p.2.2 := by
  rfl

@[simp]
theorem pitchforkNormalFormVec_apply (p : (Fin 1 → ℝ) × ℝ × ℝ) (i : Fin 1) :
    pitchforkNormalFormVec p i = p.2.1 * p.1 0 + (p.1 0) ^ 3 + p.2.2 := by
  rfl

/-- The uncontrolled 1D pitchfork normal form is equivariant under the reflection `x ↦ -x`. -/
theorem pitchforkNormalFormVec_reflection_symm (x : Fin 1 → ℝ) (μ : ℝ) :
    (-1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ pitchforkNormalFormVec (x, μ, 0) =
      pitchforkNormalFormVec ((-1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ x, μ, 0) := by
  ext i
  fin_cases i
  simp [Matrix.mulVec, dotProduct]
  ring

/-- Fréchet derivative of `pitchforkNormalFormVec` at the pitchfork point `(0, 0, 0)`: the linear
part has `fx = 0`, `fμ = 0`, and `fu = fun _ ↦ 1`. -/
theorem hasFDerivAt_pitchforkNormalFormVec :
    HasFDerivAt pitchforkNormalFormVec
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (ℝ × ℝ))).smulRight (fun _ : Fin 1 ↦ (1 : ℝ)))
      (0, 0, 0) := by
  let pX : ((Fin 1 → ℝ) × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp
      (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (ℝ × ℝ))
  let pμ : ((Fin 1 → ℝ) × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (ℝ × ℝ))
  let pU : ((Fin 1 → ℝ) × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (ℝ × ℝ))
  let pt : (Fin 1 → ℝ) × ℝ × ℝ := (0, 0, 0)
  have hmul : HasFDerivAt (fun p : (Fin 1 → ℝ) × ℝ × ℝ ↦ p.2.1 * p.1 0)
      (0 : ((Fin 1 → ℝ) × ℝ × ℝ) →L[ℝ] ℝ) pt := by
    have h := (pμ.hasFDerivAt (x := pt)).fun_mul (pX.hasFDerivAt (x := pt))
    simpa [pμ, pX, pt] using h
  have hpow : HasFDerivAt (fun p : (Fin 1 → ℝ) × ℝ × ℝ ↦ (p.1 0) ^ 3)
      (0 : ((Fin 1 → ℝ) × ℝ × ℝ) →L[ℝ] ℝ) pt := by
    have h := (pX.hasFDerivAt (x := pt)).pow 3
    simpa [pX, pt] using h
  have hcoord : HasFDerivAt (fun p : (Fin 1 → ℝ) × ℝ × ℝ ↦
      p.2.1 * p.1 0 + (p.1 0) ^ 3 + p.2.2) pU pt := by
    simpa [pU] using (hmul.fun_add hpow).fun_add (pU.hasFDerivAt (x := pt))
  have hpi : HasFDerivAt pitchforkNormalFormVec
      (ContinuousLinearMap.pi fun _ : Fin 1 ↦ pU) pt := by
    rw [hasFDerivAt_pi]
    intro _
    exact hcoord
  have hlin :
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (ℝ × ℝ))).smulRight (fun _ : Fin 1 ↦ (1 : ℝ))) =
      ContinuousLinearMap.pi fun _ : Fin 1 ↦ pU := by
    refine ContinuousLinearMap.ext fun p ↦ ?_
    ext i
    simp [pU]
  rw [hlin]
  exact hpi

/-- Specialization of the pitchfork obstruction to the 1D normal form: the ZIE linearization
`(zieA 0 0, zieB (fun _ ↦ 1) a)` is uncontrollable for every real weight `a`. -/
theorem not_isControllable_zie_pitchforkNormalForm (a : ℝ) :
    ¬ (zieA (0 : Matrix (Fin 1) (Fin 1) ℝ) (0 : Fin 1 → ℝ)).IsControllable
      (zieB (fun _ : Fin 1 ↦ (1 : ℝ)) a) := by
  have hderiv := reflection_symmetry_deriv_eq (R := (-1 : Matrix (Fin 1) (Fin 1) ℝ))
    (fx := (0 : Matrix (Fin 1) (Fin 1) ℝ)) (fμ := (0 : Fin 1 → ℝ))
    (fu := fun _ : Fin 1 ↦ (1 : ℝ)) (xEq := 0) (μEq := 0)
    (by simp) pitchforkNormalFormVec_reflection_symm hasFDerivAt_pitchforkNormalFormVec
    (fun dx dμ du ↦ by ext i; simp)
  have hw0 : (fun _ : Fin 1 ↦ (1 : ℝ)) ≠ 0 := fun h ↦ by
    have h0 := congr_fun h 0
    norm_num at h0
  have hwR : (fun _ : Fin 1 ↦ (1 : ℝ)) ᵥ* (-1 : Matrix (Fin 1) (Fin 1) ℝ) =
      -(fun _ : Fin 1 ↦ (1 : ℝ)) := by
    ext j
    fin_cases j
    simp [Matrix.vecMul, dotProduct]
  have hwfx : (fun _ : Fin 1 ↦ (1 : ℝ)) ᵥ* (0 : Matrix (Fin 1) (Fin 1) ℝ) = 0 := by simp
  exact not_isControllable_zie_of_reflection_pitchfork hderiv.2 hw0 hwR hwfx a

end PitchforkObstruction

/-! ### 2. Symmetry-Enforcing Control Law for Pitchfork Continuation -/

section PitchforkSymmetryControl

/-- General `n`-dimensional symmetry-enforcing open-loop vector field
`(x', μ', x_wo') = (f(x, μ, a_u u + a_wo x_wo), u, p · ((R - I) x))`. -/
def pitchforkSymmetryField {n : Type*} [Fintype n] [DecidableEq n]
    (f : (n → ℝ) × ℝ × ℝ → (n → ℝ)) (R : Matrix n n ℝ) (p : n → ℝ)
    (aU aWo : ℝ) (z : (n → ℝ) × ℝ × ℝ) (u : ℝ) : (n → ℝ) × ℝ × ℝ :=
  (f (z.1, z.2.1, aU * u + aWo * z.2.2), u, p ⬝ᵥ ((R - 1) *ᵥ z.1))

/-- Definitional unfolding of `pitchforkSymmetryField`. -/
theorem pitchforkSymmetryField_def {n : Type*} [Fintype n] [DecidableEq n]
    (f : (n → ℝ) × ℝ × ℝ → (n → ℝ)) (R : Matrix n n ℝ) (p : n → ℝ) (aU aWo : ℝ) :
    pitchforkSymmetryField f R p aU aWo =
      fun z u ↦ (f (z.1, z.2.1, aU * u + aWo * z.2.2), u, p ⬝ᵥ ((R - 1) *ᵥ z.1)) := by
  rfl

@[simp]
theorem pitchforkSymmetryField_apply {n : Type*} [Fintype n] [DecidableEq n]
    (f : (n → ℝ) × ℝ × ℝ → (n → ℝ)) (R : Matrix n n ℝ) (p : n → ℝ) (aU aWo : ℝ)
    (x : n → ℝ) (μ xWo u : ℝ) :
    pitchforkSymmetryField f R p aU aWo (x, μ, xWo) u =
      (f (x, μ, aU * u + aWo * xWo), u, p ⬝ᵥ ((R - 1) *ᵥ x)) := by
  rfl

/-- Equilibrium characterization of the symmetry-enforcing control law: an equilibrium forces
`u = 0`, `p · ((R - I) x) = 0`, and `f (x, μ, a_wo x_wo) = 0`. -/
theorem pitchforkSymmetryField_eq_zero_iff {n : Type*} [Fintype n] [DecidableEq n]
    (f : (n → ℝ) × ℝ × ℝ → (n → ℝ)) (R : Matrix n n ℝ) (p : n → ℝ) (aU aWo : ℝ)
    (x : n → ℝ) (μ xWo u : ℝ) :
    pitchforkSymmetryField f R p aU aWo (x, μ, xWo) u = 0 ↔
      f (x, μ, aWo * xWo) = 0 ∧ u = 0 ∧ p ⬝ᵥ ((R - 1) *ᵥ x) = 0 := by
  rw [pitchforkSymmetryField_apply, Prod.mk_eq_zero, Prod.mk_eq_zero]
  constructor
  · rintro ⟨hf, hu, hp⟩
    rw [hu, mul_zero, zero_add] at hf
    exact ⟨hf, hu, hp⟩
  · rintro ⟨hf, hu, hp⟩
    rw [hu, mul_zero, zero_add]
    exact ⟨hf, rfl, hp⟩

/-- Every symmetric uncontrolled equilibrium (`R *ᵥ x = x`, `f (x, μ, 0) = 0`) lifts to a
zero-observer equilibrium `(x, μ, 0)` at `u = 0` for the symmetry-enforcing control law. -/
theorem pitchforkSymmetryField_symmetric_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {f : (n → ℝ) × ℝ × ℝ → (n → ℝ)} {R : Matrix n n ℝ} {p : n → ℝ} {aU aWo : ℝ}
    {x : n → ℝ} {μ : ℝ} (hR : R *ᵥ x = x) (hf : f (x, μ, 0) = 0) :
    pitchforkSymmetryField f R p aU aWo (x, μ, 0) 0 = 0 := by
  rw [pitchforkSymmetryField_eq_zero_iff]
  refine ⟨by simpa using hf, rfl, ?_⟩
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, hR, sub_self, dotProduct_zero]

/-- Exact non-invasiveness on the symmetric branch of the 1D pitchfork normal form: for `R = -1`,
`p 0 ≠ 0`, and `aWo ≠ 0`, every equilibrium of `pitchforkSymmetryField` satisfies `x = 0`, `u = 0`,
and `xWo = 0` (so the total control input `aU * u + aWo * xWo` vanishes). -/
theorem pitchforkNormalForm_symmetryField_eq_zero_iff {p : Fin 1 → ℝ} {aU aWo : ℝ}
    (hp : p 0 ≠ 0) (haWo : aWo ≠ 0) (x : Fin 1 → ℝ) (μ xWo u : ℝ) :
    pitchforkSymmetryField pitchforkNormalFormVec (-1) p aU aWo (x, μ, xWo) u = 0 ↔
      x = 0 ∧ u = 0 ∧ xWo = 0 := by
  rw [pitchforkSymmetryField_eq_zero_iff]
  constructor
  · rintro ⟨hf, hu, hsym⟩
    have hx0 : x 0 = 0 := by
      have hcalc : p ⬝ᵥ (((-1 : Matrix (Fin 1) (Fin 1) ℝ) - 1) *ᵥ x) = -(2 * p 0 * x 0) := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.sub_apply,
          Matrix.neg_apply, Matrix.one_apply_eq]
        ring
      rw [hcalc] at hsym
      exact (mul_eq_zero.mp (by linarith : p 0 * x 0 = 0)).resolve_left hp
    have hx : x = 0 := by ext i; fin_cases i; exact hx0
    have hxWo : xWo = 0 := by
      have hf0 := congr_fun hf 0
      simp only [pitchforkNormalFormVec_apply, Pi.zero_apply, hx0, mul_zero,
        zero_pow (by norm_num : 3 ≠ 0), add_zero, zero_add] at hf0
      exact (mul_eq_zero.mp hf0).resolve_left haWo
    exact ⟨hx, hu, hxWo⟩
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨by ext i; simp, rfl, by simp⟩

/-- Augmented 3D open-loop vector field for the symmetry-enforcing control law applied to the 1D
pitchfork normal form, with state `(x, μ, x_wo) : Fin 3 → ℝ` and scalar input `u : Fin 1 → ℝ`. -/
def pitchfork1DNormalFormField (aU aWo r p : ℝ)
    (q : (Fin 3 → ℝ) × (Fin 1 → ℝ)) : Fin 3 → ℝ :=
  fun i ↦ match i with
    | 0 => pitchforkNormalForm (q.1 0) (q.1 1) (aU * q.2 0 + aWo * q.1 2)
    | 1 => q.2 0
    | 2 => p * (r - 1) * q.1 0

/-- Definitional unfolding of `pitchfork1DNormalFormField`. -/
theorem pitchfork1DNormalFormField_def (aU aWo r p : ℝ) :
    pitchfork1DNormalFormField aU aWo r p = fun q i ↦ match i with
      | 0 => pitchforkNormalForm (q.1 0) (q.1 1) (aU * q.2 0 + aWo * q.1 2)
      | 1 => q.2 0
      | 2 => p * (r - 1) * q.1 0 := by
  rfl

@[simp]
theorem pitchfork1DNormalFormField_apply (aU aWo r p : ℝ)
    (q : (Fin 3 → ℝ) × (Fin 1 → ℝ)) (i : Fin 3) :
    pitchfork1DNormalFormField aU aWo r p q i = match i with
      | 0 => q.1 1 * q.1 0 + (q.1 0) ^ 3 + (aU * q.2 0 + aWo * q.1 2)
      | 1 => q.2 0
      | 2 => p * (r - 1) * q.1 0 := by
  fin_cases i <;> rfl

/-- Linearization bridge for the 1D pitchfork normal form under the symmetry-enforcing control law:
the Fréchet derivative of `pitchfork1DNormalFormField` at `(0, 0)` equals
`(pitchfork1DA 1 aWo r p, pitchfork1DB 1 aU)`. -/
theorem hasFDerivAt_pitchfork1D_normalForm (aU aWo r p : ℝ) :
    HasFDerivAt (pitchfork1DNormalFormField aU aWo r p)
      ((pitchfork1DA 1 aWo r p).mulVecLin.toContinuousLinearMap.coprod
        (pitchfork1DB 1 aU).mulVecLin.toContinuousLinearMap)
      (0, 0) := by
  let z0 : ((Fin 3 → ℝ) × (Fin 1 → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)).comp
      (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 1 → ℝ))
  let z1 : ((Fin 3 → ℝ) × (Fin 1 → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3)).comp
      (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 1 → ℝ))
  let z2 : ((Fin 3 → ℝ) × (Fin 1 → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)).comp
      (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 1 → ℝ))
  let u0 : ((Fin 3 → ℝ) × (Fin 1 → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp
      (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 1 → ℝ))
  let L0 : ((Fin 3 → ℝ) × (Fin 1 → ℝ)) →L[ℝ] ℝ := aU • u0 + aWo • z2
  let L2 : ((Fin 3 → ℝ) × (Fin 1 → ℝ)) →L[ℝ] ℝ := (p * (r - 1)) • z0
  let pt : (Fin 3 → ℝ) × (Fin 1 → ℝ) := (0, 0)
  have hpi : HasFDerivAt (pitchfork1DNormalFormField aU aWo r p)
      (ContinuousLinearMap.pi fun i : Fin 3 ↦ match i with | 0 => L0 | 1 => u0 | 2 => L2) pt := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · change HasFDerivAt (fun q : (Fin 3 → ℝ) × (Fin 1 → ℝ) ↦
          q.1 1 * q.1 0 + (q.1 0) ^ 3 + (aU * q.2 0 + aWo * q.1 2)) L0 pt
      have hmul : HasFDerivAt (fun q : (Fin 3 → ℝ) × (Fin 1 → ℝ) ↦ q.1 1 * q.1 0)
          (0 : ((Fin 3 → ℝ) × (Fin 1 → ℝ)) →L[ℝ] ℝ) pt := by
        simpa [z1, z0, pt] using (z1.hasFDerivAt (x := pt)).fun_mul (z0.hasFDerivAt (x := pt))
      have hpow : HasFDerivAt (fun q : (Fin 3 → ℝ) × (Fin 1 → ℝ) ↦ (q.1 0) ^ 3)
          (0 : ((Fin 3 → ℝ) × (Fin 1 → ℝ)) →L[ℝ] ℝ) pt := by
        simpa [z0, pt] using (z0.hasFDerivAt (x := pt)).pow 3
      have hlin : HasFDerivAt (fun q : (Fin 3 → ℝ) × (Fin 1 → ℝ) ↦ aU * q.2 0 + aWo * q.1 2)
          L0 pt := by
        simpa [L0, u0, z2] using
          ((u0.hasFDerivAt (x := pt)).const_mul aU).fun_add
            ((z2.hasFDerivAt (x := pt)).const_mul aWo)
      simpa using (hmul.fun_add hpow).fun_add hlin
    · change HasFDerivAt (fun q : (Fin 3 → ℝ) × (Fin 1 → ℝ) ↦ q.2 0) u0 pt
      exact u0.hasFDerivAt (x := pt)
    · change HasFDerivAt (fun q : (Fin 3 → ℝ) × (Fin 1 → ℝ) ↦ p * (r - 1) * q.1 0) L2 pt
      simpa [L2, z0] using (z0.hasFDerivAt (x := pt)).const_mul (p * (r - 1))
  have hderiv :
      (pitchfork1DA 1 aWo r p).mulVecLin.toContinuousLinearMap.coprod
        (pitchfork1DB 1 aU).mulVecLin.toContinuousLinearMap =
      ContinuousLinearMap.pi fun i : Fin 3 ↦ match i with | 0 => L0 | 1 => u0 | 2 => L2 := by
    refine ContinuousLinearMap.ext fun ⟨dz, du⟩ ↦ ?_
    ext i
    fin_cases i
    · simp [L0, z2, u0, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      ring
    · simp [u0, Matrix.mulVec, dotProduct]
    · simp [L2, z0, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [hderiv]
  exact hpi

/-- Exact determinant of the `3 × 3` Kalman controllability matrix for
`(pitchfork1DA, pitchfork1DB)`. -/
theorem det_controllabilitySquareMatrix_pitchfork1D (fu aU aWo r p : ℝ) :
    (controllabilitySquareMatrix (pitchfork1DA fu aWo r p) (pitchfork1DBVec fu aU)).det =
      aU ^ 2 * aWo * (p * (r - 1) * fu) ^ 2 * fu := by
  have hcol1 : pitchfork1DA fu aWo r p *ᵥ pitchfork1DBVec fu aU =
      fun i : Fin 3 ↦ match i with | 0 => 0 | 1 => 0 | 2 => p * (r - 1) * (fu * aU) := by
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hcol2 : (pitchfork1DA fu aWo r p) ^ 2 *ᵥ pitchfork1DBVec fu aU =
      fun i : Fin 3 ↦ match i with
        | 0 => fu * aWo * (p * (r - 1) * (fu * aU)) | 1 => 0 | 2 => 0 := by
    rw [sq, ← Matrix.mulVec_mulVec, hcol1]
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [Matrix.det_fin_three]
  simp only [controllabilitySquareMatrix_apply, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero,
    pow_one, Matrix.one_mulVec, hcol1, hcol2, pitchfork1DBVec_apply]
  ring

/-- Exact controllability criterion for the 1D symmetry-enforcing pitchfork linearization:
`(pitchfork1DA fu aWo r p, pitchfork1DB fu aU)` is controllable if and only if `aU ≠ 0`, `aWo ≠ 0`,
and the symmetry-breaking condition `p * (r - 1) * fu ≠ 0` holds. -/
theorem isControllable_pitchfork1D_iff (fu aU aWo r p : ℝ) :
    (pitchfork1DA fu aWo r p).IsControllable (pitchfork1DB fu aU) ↔
      aU ≠ 0 ∧ aWo ≠ 0 ∧ p * (r - 1) * fu ≠ 0 := by
  rw [pitchfork1DB_def, isControllable_replicateCol_fin_iff_det_ne_zero,
    det_controllabilitySquareMatrix_pitchfork1D]
  constructor
  · intro h
    refine ⟨fun h0 ↦ h (by simp [h0]), fun h0 ↦ h (by simp [h0]), fun h0 ↦ h (by simp [h0])⟩
  · rintro ⟨haU, haWo, hsym⟩
    have hfu : fu ≠ 0 := fun h0 ↦ hsym (by simp [h0])
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 haU) haWo) (pow_ne_zero 2 hsym)) hfu

/-- For the 1D pitchfork normal form with `fu = 1`, `r = -1`, `p = 1`, the symmetry-enforcing
system is controllable if and only if `aU ≠ 0` and `aWo ≠ 0`. -/
theorem isControllable_pitchfork1D_normalForm (aU aWo : ℝ) :
    (pitchfork1DA 1 aWo (-1) 1).IsControllable (pitchfork1DB 1 aU) ↔ aU ≠ 0 ∧ aWo ≠ 0 := by
  rw [isControllable_pitchfork1D_iff]
  norm_num

/-- Explicit controllable witness for the 1D pitchfork normal form at `aU = 1`, `aWo = 1`. -/
theorem isControllable_pitchfork1D_normalForm_witness :
    (pitchfork1DA 1 1 (-1) 1).IsControllable (pitchfork1DB 1 1) :=
  (isControllable_pitchfork1D_normalForm 1 1).mpr ⟨one_ne_zero, one_ne_zero⟩

/-- If the control input fails to break the reflection symmetry (`p * (r - 1) * fu = 0`), then the
extended 1D pitchfork system is uncontrollable for every choice of weights `(aU, aWo)`. -/
theorem not_isControllable_pitchfork1D_of_symm_preserving {fu r p : ℝ}
    (hsym : p * (r - 1) * fu = 0) (aU aWo : ℝ) :
    ¬ (pitchfork1DA fu aWo r p).IsControllable (pitchfork1DB fu aU) := by
  rw [isControllable_pitchfork1D_iff]
  exact fun h ↦ h.2.2 hsym

end PitchforkSymmetryControl

/-! ### 3. Intended-Domain Joint Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Two-dimensional two-timescale saddle-node (fold) nonlinear vector field
`f(x, μ, u) = (μ - x₀² + u, -10 x₁ + x₀)`. -/
def fold2DF (x : Fin 2 → ℝ) (μ u : ℝ) : Fin 2 → ℝ :=
  ![μ - (x 0) ^ 2 + u, -10 * x 1 + x 0]

/-- Definitional unfolding of `fold2DF`. -/
theorem fold2DF_def :
    fold2DF = fun x μ u ↦ ![μ - (x 0) ^ 2 + u, -10 * x 1 + x 0] := by
  rfl

@[simp]
theorem fold2DF_apply_zero (x : Fin 2 → ℝ) (μ u : ℝ) :
    fold2DF x μ u 0 = μ - (x 0) ^ 2 + u := by
  rfl

@[simp]
theorem fold2DF_apply_one (x : Fin 2 → ℝ) (μ u : ℝ) :
    fold2DF x μ u 1 = -10 * x 1 + x 0 := by
  rfl

/-- Scalar output functional `g(x) = x₀` for the 2D fold witness. -/
def fold2DG (x : Fin 2 → ℝ) : ℝ := x 0

/-- Definitional unfolding of `fold2DG`. -/
theorem fold2DG_def :
    fold2DG = fun x : Fin 2 → ℝ ↦ x 0 := by
  rfl

@[simp]
theorem fold2DG_apply (x : Fin 2 → ℝ) :
    fold2DG x = x 0 := by
  rfl

/-- State equilibrium curve `x_eq(s) = (s, s / 10)` of the 2D fold witness. -/
noncomputable def fold2DXEq (s : ℝ) : Fin 2 → ℝ := ![s, s / 10]

/-- Definitional unfolding of `fold2DXEq`. -/
theorem fold2DXEq_def :
    fold2DXEq = fun s : ℝ ↦ ![s, s / 10] := by
  rfl

@[simp]
theorem fold2DXEq_apply_zero (s : ℝ) :
    fold2DXEq s 0 = s := by
  rfl

@[simp]
theorem fold2DXEq_apply_one (s : ℝ) :
    fold2DXEq s 1 = s / 10 := by
  rfl

/-- Parameter equilibrium curve `μ_eq(s) = s²` of the 2D fold witness. -/
def fold2DμEq (s : ℝ) : ℝ := s ^ 2

/-- Definitional unfolding of `fold2DμEq`. -/
theorem fold2DμEq_def :
    fold2DμEq = fun s : ℝ ↦ s ^ 2 := by
  rfl

@[simp]
theorem fold2DμEq_apply (s : ℝ) :
    fold2DμEq s = s ^ 2 := by
  rfl

/-- State Jacobian `[[0, 0], [1, -10]]` of `fold2DF` at the fold point `(0, 0, 0)`. -/
def fold2DFx : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => 0 | 0, 1 => 0 | 1, 0 => 1 | 1, 1 => -10

/-- Definitional unfolding of `fold2DFx`. -/
theorem fold2DFx_def :
    fold2DFx = Matrix.of fun i j ↦
      match i, j with | 0, 0 => 0 | 0, 1 => 0 | 1, 0 => 1 | 1, 1 => -10 := by
  rfl

@[simp]
theorem fold2DFx_apply (i j : Fin 2) :
    fold2DFx i j = match i, j with | 0, 0 => 0 | 0, 1 => 0 | 1, 0 => 1 | 1, 1 => -10 := by
  rfl

/-- The curve `(fold2DXEq, fold2DμEq)` is an equilibrium branch of `fold2DF` on `[-1, 1]`. -/
theorem isEquilibriumBranch_fold2D :
    IsEquilibriumBranch (fun x μ (u : Fin 1 → ℝ) ↦ fold2DF x μ (u 0))
      (-1) 1 fold2DXEq fold2DμEq := by
  rw [isEquilibriumBranch_iff]
  intro s _
  ext i
  fin_cases i
  · simp
  · simp; ring

/-- Fréchet derivative of `fold2DF` at the fold equilibrium `(fold2DXEq 0, fold2DμEq 0, 0)`:
the linear part is `(dx, dμ, du) ↦ fold2DFx *ᵥ dx + dμ • ![1, 0] + du • ![1, 0]`. -/
theorem hasFDerivAt_fold2DF :
    ∃ Df : ((Fin 2 → ℝ) × ℝ × ℝ) →L[ℝ] (Fin 2 → ℝ),
      HasFDerivAt (fun p : (Fin 2 → ℝ) × ℝ × ℝ ↦ fold2DF p.1 p.2.1 p.2.2)
        Df (fold2DXEq 0, fold2DμEq 0, 0) ∧
      ∀ dx dμ du, Df (dx, dμ, du) = fold2DFx *ᵥ dx + dμ • ![1, 0] + du • ![1, 0] := by
  let x0 : ((Fin 2 → ℝ) × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).comp
      (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (ℝ × ℝ))
  let x1 : ((Fin 2 → ℝ) × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).comp
      (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (ℝ × ℝ))
  let pμ : ((Fin 2 → ℝ) × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (ℝ × ℝ))
  let pU : ((Fin 2 → ℝ) × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (ℝ × ℝ))
  let L0 : ((Fin 2 → ℝ) × ℝ × ℝ) →L[ℝ] ℝ := pμ + pU
  let L1 : ((Fin 2 → ℝ) × ℝ × ℝ) →L[ℝ] ℝ := (-10 : ℝ) • x1 + x0
  let Df : ((Fin 2 → ℝ) × ℝ × ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    ContinuousLinearMap.pi fun i : Fin 2 ↦ match i with | 0 => L0 | 1 => L1
  let pt : (Fin 2 → ℝ) × ℝ × ℝ := (0, 0, 0)
  have hpt : (fold2DXEq 0, fold2DμEq 0, (0 : ℝ)) = pt := by
    ext i
    · fin_cases i <;> simp [pt]
    · simp [pt]
    · rfl
  refine ⟨Df, ?_, ?_⟩
  · rw [hpt, hasFDerivAt_pi]
    intro i
    fin_cases i
    · change HasFDerivAt (fun p : (Fin 2 → ℝ) × ℝ × ℝ ↦ p.2.1 - (p.1 0) ^ 2 + p.2.2) L0 pt
      have hsq : HasFDerivAt (fun p : (Fin 2 → ℝ) × ℝ × ℝ ↦ (p.1 0) ^ 2)
          (0 : ((Fin 2 → ℝ) × ℝ × ℝ) →L[ℝ] ℝ) pt := by
        simpa [x0, pt] using (x0.hasFDerivAt (x := pt)).pow 2
      simpa [L0, pμ, pU] using
        ((pμ.hasFDerivAt (x := pt)).fun_sub hsq).fun_add (pU.hasFDerivAt (x := pt))
    · change HasFDerivAt (fun p : (Fin 2 → ℝ) × ℝ × ℝ ↦ -10 * p.1 1 + p.1 0) L1 pt
      have h1 : HasFDerivAt (fun p : (Fin 2 → ℝ) × ℝ × ℝ ↦ L1 p) L1 pt := L1.hasFDerivAt (x := pt)
      convert h1 using 1
      ext p
      simp [L1, x1, x0]
  · intro dx dμ du
    ext i
    fin_cases i
    · change dμ + du = (fold2DFx *ᵥ dx) 0 + dμ * 1 + du * 1
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · change -10 * dx 1 + dx 0 = (fold2DFx *ᵥ dx) 1 + dμ * 0 + du * 0
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring

/-- The 2D fold witness satisfies `HasSingleSlowMode` at the fold point with `lamC = 0`,
`vC = ![1, 1 / 10]`, `wC = ![1, 0]`, `cSpec = 1 / 2`, `cSt = 2`, and `eps = 1 / 10`. -/
theorem hasSingleSlowMode_fold2D_at_fold :
    HasSingleSlowMode fold2DFx 0 ![1, 1 / 10] ![1, 0] (1 / 2) 2 (1 / 10) :=
  hasSingleSlowMode_lowerTri_fin2 rfl rfl rfl rfl (by norm_num)

/-- The 2D fold witness satisfies partial linear observability with exact unit output normalization
`![1, 0] · ![1, 1 / 10] = 1`. -/
theorem hasPartialObservability_fold2D_at_fold :
    HasPartialObservability (![1, 0] : Fin 2 → ℝ) ![1, 1 / 10] ∧
      (![1, 0] : Fin 2 → ℝ) ⬝ᵥ ![1, 1 / 10] = 1 := by
  have hdot : (![1, 0] : Fin 2 → ℝ) ⬝ᵥ ![1, 1 / 10] = 1 := by
    simp [dotProduct, Fin.sum_univ_two]
  exact ⟨by rw [hasPartialObservability_iff, hdot]; exact one_ne_zero, hdot⟩

/-- Joint comparison at the fold point of the 2D witness: washout control fails both full-state
controllability and reduced slow-manifold stabilization, whereas ZIE control has a regular matrix
pair, is full-state controllable at `a = 1`, and stabilizes the reduced slow-manifold Jacobian. -/
theorem fold2D_washout_fails_zie_succeeds :
    fold2DFx.det = 0 ∧
    ¬ (washoutA fold2DFx (Fin 1)).IsControllable
        (washoutB (Matrix.replicateCol (Fin 1) (![1, 0] : Fin 2 → ℝ))) ∧
    (∀ kSt kWo : ℝ, ¬ (washoutSlowJac 0 1 kSt kWo).IsHurwitzStable) ∧
    IsRegularMatrixPair
      (controllabilitySquareMatrix fold2DFx ![1, 0])
      (fold2DFx * controllabilitySquareMatrix fold2DFx ![1, 0]) ∧
    (zieA fold2DFx ![1, 0]).IsControllable (zieB ![1, 0] 1) ∧
    (zieSlowJac 0 1 1 1 (-1) (-1)).IsHurwitzStable := by
  have hdet0 : fold2DFx.det = 0 := by rw [Matrix.det_fin_two]; simp
  have hR_col1 : fold2DFx *ᵥ (![1, 0] : Fin 2 → ℝ) = ![0, 1] := by
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hR_eq : controllabilitySquareMatrix fold2DFx ![1, 0] = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hR_col1]
  have hzie_det :
      ((1 : ℝ) • (fold2DFx * controllabilitySquareMatrix fold2DFx ![1, 0]) +
        controllabilitySquareMatrix fold2DFx ![1, 0]).det ≠ 0 := by
    rw [hR_eq, Matrix.mul_one, one_smul, Matrix.det_fin_two]
    simp
    norm_num
  have hzie_ctrl : (zieA fold2DFx ![1, 0]).IsControllable (zieB ![1, 0] 1) :=
    isControllable_zie_of_det_ne_zero hzie_det
  refine ⟨hdet0, ?_, fun kSt kWo ↦ not_isHurwitzStable_washoutSlowJac_zero 1 kSt kWo, ?_,
    hzie_ctrl, ?_⟩
  · rw [isControllable_washout_iff]
    exact fun h ↦ h.2 hdet0
  · exact (exists_isControllable_zie_iff_isRegularMatrixPair fold2DFx ![1, 0] ![1, 0]).mp
      ⟨1, hzie_ctrl⟩
  · rw [isHurwitzStable_zieSlowJac_iff]
    norm_num

/-- Diagonal 2D matrix `diag(0, -1)` witnessing simultaneous failure of washout control and
parameter control while ZIE control succeeds. -/
def simultaneousFailureFx : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => 0 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => -1

/-- Definitional unfolding of `simultaneousFailureFx`. -/
theorem simultaneousFailureFx_def :
    simultaneousFailureFx = Matrix.of fun i j ↦
      match i, j with | 0, 0 => 0 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => -1 := by
  rfl

@[simp]
theorem simultaneousFailureFx_apply (i j : Fin 2) :
    simultaneousFailureFx i j =
      match i, j with | 0, 0 => 0 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => -1 := by
  rfl

/-- Concrete 2D witness where both washout-filter control and pure parameter control fail
controllability (`det fx = 0` and `det R_μ = 0`), yet the ZIE matrix pair `(R_μ, fx * R_u)` is
regular and `(zieA fx fμ, zieB fu 1)` is controllable. -/
theorem simultaneousFailure_zie_succeeds :
    simultaneousFailureFx.det = 0 ∧
    ¬ (washoutA simultaneousFailureFx (Fin 1)).IsControllable
        (washoutB (Matrix.replicateCol (Fin 1) (![0, 1] : Fin 2 → ℝ))) ∧
    (controllabilitySquareMatrix simultaneousFailureFx ![1, 0]).det = 0 ∧
    ¬ (paramControlA simultaneousFailureFx ![1, 0]).IsControllable (paramControlB (Fin 2)) ∧
    IsRegularMatrixPair
      (controllabilitySquareMatrix simultaneousFailureFx ![1, 0])
      (simultaneousFailureFx * controllabilitySquareMatrix simultaneousFailureFx ![0, 1]) ∧
    (zieA simultaneousFailureFx ![1, 0]).IsControllable (zieB ![0, 1] 1) := by
  have hdet_fx : simultaneousFailureFx.det = 0 := by rw [Matrix.det_fin_two]; simp
  have hfx_fμ : simultaneousFailureFx *ᵥ (![1, 0] : Fin 2 → ℝ) = 0 := by
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hfx_fu : simultaneousFailureFx *ᵥ (![0, 1] : Fin 2 → ℝ) = ![0, -1] := by
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hdet_Rμ : (controllabilitySquareMatrix simultaneousFailureFx ![1, 0]).det = 0 := by
    rw [Matrix.det_fin_two]
    simp [hfx_fμ]
  have hdet_zie :
      ((1 : ℝ) • (simultaneousFailureFx *
          controllabilitySquareMatrix simultaneousFailureFx ![0, 1]) +
        controllabilitySquareMatrix simultaneousFailureFx ![1, 0]).det ≠ 0 := by
    rw [Matrix.det_fin_two]
    simp [Matrix.mul_apply, Fin.sum_univ_two, hfx_fμ, hfx_fu]
  have hzie_ctrl : (zieA simultaneousFailureFx ![1, 0]).IsControllable (zieB ![0, 1] 1) :=
    isControllable_zie_of_det_ne_zero hdet_zie
  refine ⟨hdet_fx, ?_, hdet_Rμ, ?_, ?_, hzie_ctrl⟩
  · rw [isControllable_washout_iff]
    exact fun h ↦ h.2 hdet_fx
  · rw [isControllable_paramControl_iff, isControllable_replicateCol_fin_iff_det_ne_zero]
    exact not_not.mpr hdet_Rμ
  · exact (exists_isControllable_zie_iff_isRegularMatrixPair simultaneousFailureFx
      ![1, 0] ![0, 1]).mp ⟨1, hzie_ctrl⟩

end NonVacuityWitnesses

/-! ### 4. Compiling Counterexamples for Source Discrepancies -/

section SourceErrataCounterexamples

/-- Counterexample to the proof typo replacing `a f_x R_u + R_μ` by `a f_x R_u + R_u`: with
nonsingular `fx` and nonzero `fμ`, `fu`, `R_u`, and `fx * R_u`, the matrix pair `(R_μ, fx * R_u)`
is regular and `(zieA fx fμ, zieB fu 0)` is controllable, yet `(a • (fx * R_u) + R_u).det = 0` for
every real weight `a`. -/
theorem cor_proof_typo_counterexample :
    let fx : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ match i, j with | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 0
    let fμ : Fin 2 → ℝ := ![1, 0]
    let fu : Fin 2 → ℝ := ![1, 1]
    fx.det ≠ 0 ∧
    IsRegularMatrixPair (controllabilitySquareMatrix fx fμ)
      (fx * controllabilitySquareMatrix fx fu) ∧
    (zieA fx fμ).IsControllable (zieB fu 0) ∧
    ∀ a : ℝ, (a • (fx * controllabilitySquareMatrix fx fu) +
      controllabilitySquareMatrix fx fu).det = 0 := by
  intro fx fμ fu
  have hdet_fx : fx.det ≠ 0 := by rw [Matrix.det_fin_two]; simp [fx]
  have hfx_fμ : fx *ᵥ fμ = ![0, 1] := by
    ext i
    fin_cases i <;> simp [fx, fμ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hfx_fu : fx *ᵥ fu = ![1, 1] := by
    ext i
    fin_cases i <;> simp [fx, fu, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hdet0 : ((0 : ℝ) • (fx * controllabilitySquareMatrix fx fu) +
      controllabilitySquareMatrix fx fμ).det ≠ 0 := by
    rw [Matrix.det_fin_two]
    simp [hfx_fμ, fμ]
  have hzie0 : (zieA fx fμ).IsControllable (zieB fu 0) :=
    isControllable_zie_of_det_ne_zero hdet0
  refine ⟨hdet_fx,
    (exists_isControllable_zie_iff_isRegularMatrixPair fx fμ fu).mp ⟨0, hzie0⟩,
    hzie0, fun a ↦ ?_⟩
  rw [Matrix.det_fin_two]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    controllabilitySquareMatrix_apply, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero,
    pow_one, Matrix.one_mulVec, hfx_fu]
  simp [fx, fu]

/-- Diagonal 2D matrix `diag(-1, -10)` used to refute the literal stable-projection tangent
equation lacking a minus sign and `∂_s μ_eq` factor. -/
def erratumTangentFx : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => -1 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => -10

/-- Definitional unfolding of `erratumTangentFx`. -/
theorem erratumTangentFx_def :
    erratumTangentFx = Matrix.of fun i j ↦
      match i, j with | 0, 0 => -1 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => -10 := by
  rfl

@[simp]
theorem erratumTangentFx_apply (i j : Fin 2) :
    erratumTangentFx i j =
      match i, j with | 0, 0 => -1 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => -10 := by
  rfl

/-- Concrete 2D equilibrium-branch witness under all standing single-slow-mode and partial
observability hypotheses showing that the literal equation `fx *ᵥ (P *ᵥ xEq') = P *ᵥ fμ` fails
(both at `μEq' = 2` and at unit speed `μEq' = 1`, and even with a minus sign at `μEq' = 2`), while
the repaired identity `fx *ᵥ (P *ᵥ xEq') = -(μEq' • (P *ᵥ fμ))` holds. -/
theorem stable_projection_tangent_erratum_counterexample :
    let f : (Fin 2 → ℝ) → ℝ → (Fin 1 → ℝ) → (Fin 2 → ℝ) :=
      fun x μ _ ↦ ![-x 0 + μ, -10 * x 1 + μ]
    let xEq : ℝ → Fin 2 → ℝ := fun s ↦ ![2 * s, (1 / 5 : ℝ) * s]
    let μEq : ℝ → ℝ := fun s ↦ 2 * s
    let xEq' : Fin 2 → ℝ := ![2, 1 / 5]
    let μEq' : ℝ := 2
    let fμ : Fin 2 → ℝ := ![1, 1]
    let vC : Fin 2 → ℝ := ![1, 0]
    let wC : Fin 2 → ℝ := ![1, 0]
    let gx : Fin 2 → ℝ := ![1, 0]
    let xEq1' : Fin 2 → ℝ := ![1, 1 / 10]
    IsEquilibriumBranch f (-1) 1 xEq μEq ∧
    HasDerivAt xEq xEq' 0 ∧
    HasDerivAt μEq μEq' 0 ∧
    HasSingleSlowMode erratumTangentFx (-1) vC wC (1 / 2) 2 (1 / 10) ∧
    HasPartialObservability gx vC ∧
    erratumTangentFx *ᵥ xEq' + μEq' • fμ = 0 ∧
    erratumTangentFx *ᵥ (stableProj vC wC *ᵥ xEq') ≠ stableProj vC wC *ᵥ fμ ∧
    erratumTangentFx *ᵥ (stableProj vC wC *ᵥ xEq') ≠ -(stableProj vC wC *ᵥ fμ) ∧
    erratumTangentFx *ᵥ (stableProj vC wC *ᵥ xEq') = -(μEq' • (stableProj vC wC *ᵥ fμ)) ∧
    erratumTangentFx *ᵥ xEq1' + (1 : ℝ) • fμ = 0 ∧
    erratumTangentFx *ᵥ (stableProj vC wC *ᵥ xEq1') ≠ stableProj vC wC *ᵥ fμ := by
  intro f xEq μEq xEq' μEq' fμ vC wC gx xEq1'
  have hslow : HasSingleSlowMode erratumTangentFx (-1) vC wC (1 / 2) 2 (1 / 10) :=
    hasSingleSlowMode_lowerTri_fin2 rfl rfl rfl rfl (by norm_num)
  obtain ⟨hv, hw, _⟩ := hasSingleSlowMode_iff.mp hslow
  have htan : erratumTangentFx *ᵥ xEq' + μEq' • fμ = 0 := by
    ext i
    fin_cases i
    · simp [xEq', μEq', fμ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp [xEq', μEq', fμ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      norm_num
  have hPfμ : stableProj vC wC *ᵥ fμ = ![0, 1] := by
    ext i
    fin_cases i <;> simp [stableProj_mulVec, vC, wC, fμ, dotProduct, Fin.sum_univ_two]
  have hPxEq' : stableProj vC wC *ᵥ xEq' = ![0, 1 / 5] := by
    ext i
    fin_cases i <;> simp [stableProj_mulVec, vC, wC, xEq', dotProduct, Fin.sum_univ_two]
  have hPxEq1' : stableProj vC wC *ᵥ xEq1' = ![0, 1 / 10] := by
    ext i
    fin_cases i <;> simp [stableProj_mulVec, vC, wC, xEq1', dotProduct, Fin.sum_univ_two]
  refine ⟨?_, ?_, ?_, hslow, ?_, htan, ?_, ?_, branch_tangency_stable_eq hv hw htan, ?_, ?_⟩
  · rw [isEquilibriumBranch_iff]
    intro s _
    ext i
    fin_cases i
    · simp [f, xEq, μEq]
    · simp [f, xEq, μEq]
      ring
  · rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa [xEq, xEq'] using (hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)
    · simpa [xEq, xEq'] using (hasDerivAt_id (0 : ℝ)).const_mul (1 / 5 : ℝ)
  · simpa [μEq, μEq'] using (hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)
  · rw [hasPartialObservability_iff]
    simp [gx, vC, dotProduct, Fin.sum_univ_two]
  · intro h
    have h1 := congr_fun h 1
    rw [hPxEq', hPfμ] at h1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1
    norm_num at h1
  · intro h
    have h1 := congr_fun h 1
    rw [hPxEq', hPfμ] at h1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1
    norm_num at h1
  · ext i
    fin_cases i <;> simp [xEq1', fμ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · intro h
    have h1 := congr_fun h 1
    rw [hPxEq1', hPfμ] at h1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1
    norm_num at h1

/-- Concrete counterexample showing that on a stable branch (`lamC = -1 < 0`), vanishing ZIE gains
`(kStY, kStμ) = (0, 0)` do not yield Hurwitz stability, whereas `(kStY, kStμ) = (0, -1)` does. -/
theorem zie_zero_gains_stable_branch_counterexample :
    (-1 : ℝ) < 0 ∧
    ¬ (zieSlowJac (-1) 0 0 0 0 0).IsHurwitzStable ∧
    (zieSlowJac (-1) 0 0 0 0 (-1)).IsHurwitzStable :=
  ⟨by norm_num,
    not_isHurwitzStable_zieSlowJac_zero_gains (-1) 0 0 0,
    isHurwitzStable_zieSlowJac_of_neg_zero_output_gain (by norm_num) (by norm_num) 0 0 0⟩

end SourceErrataCounterexamples

end Papers.arxiv_2203_02484
