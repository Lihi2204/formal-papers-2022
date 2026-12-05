module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zdeněk Průša, Nicki Holighaus, Peter
   Balazs, "Fast Matching Pursuit with Multi-Gabor Dictionaries", arXiv:2202.12380 (v1),
   https://arxiv.org/abs/2202.12380, DOI: https://doi.org/10.1145/3447958. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.InnerProductSpace.Frame

import PaperLib.Analysis.InnerProductSpace.FiniteFrame
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Core Definitions for Coefficient-Domain Matching Pursuit

This module defines the foundational objects for exact and approximate coefficient-domain matching
pursuit (CDMP) on a finite normalized dictionary in a complex inner product space, building
directly on `TauCeti.analysisMap`, `TauCeti.synthesisMap`, `TauCeti.gramOperator`, and
`Matrix.gram`.

## Main declarations

- `IsNormalizedDict`: unit-norm atom condition (`‖d p‖ = 1` for all `p`).
- `trueResidual`: signal-domain residual `r = x - D c`.
- `hardThresholdGram`: hard-thresholded Gram matrix `G_ε` (`eq:truncgram`).
- `matMulEuclidean`: action of a matrix on `EuclideanSpace ℂ ι`.
- `IsMaxCoeffIndex`, `chooseMaxIndex`: greedy maximizer of coefficient magnitudes.
- `CdmpState`, `cdmpInit`, `cdmpStep`, `cdmpSeq`: exact coefficient-domain matching pursuit
  (`alg:CDmp`) together with the exact residual invariant (`eq:residualequivalence`).
- `approxCdmpStep`, `approxCdmpSeq`, `approxCdmpSelected`, `approxCdmpStepCoeff`,
  `approxCdmpSumNorm`: approximate coefficient-domain matching pursuit without reset
  (`eq:approxResDef`) and the preparation bounds from `app:proof1`.
- `dictMaxInnerSq`, `dictLambdaMin`: the spanning constant `λ_min` from `thm:Resdecrease2`,
  proved positive whenever `d` spans a finite-dimensional space.

## Source correspondence

Formalizes Section 2.2 (`alg:CDmp`, `eq:update`), Section 3 (`eq:truncgram`,
`eq:residualequivalence`, `eq:approxResDef`, `λ_min` in `thm:Resdecrease2`), and the preparation
estimates in Appendix A.1 of `arXiv:2202.12380v1`.

## Formalization Notes

None in this module.
-/

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2202_12380

public section

section BasicDict

variable {ι E : Type*}

/-- A finite dictionary `d : ι → E` is normalized if every atom has unit `2`-norm. -/
def IsNormalizedDict [NormedAddCommGroup E] (d : ι → E) : Prop :=
  ∀ p, ‖d p‖ = 1

theorem isNormalizedDict_def [NormedAddCommGroup E] (d : ι → E) :
    IsNormalizedDict d = (∀ p, ‖d p‖ = 1) := by rfl

@[simp]
theorem isNormalizedDict_iff [NormedAddCommGroup E] {d : ι → E} :
    IsNormalizedDict d ↔ ∀ p, ‖d p‖ = 1 := by exact Iff.rfl

theorem IsNormalizedDict.norm_eq_one [NormedAddCommGroup E] {d : ι → E}
    (hd : IsNormalizedDict d) (p : ι) : ‖d p‖ = 1 := hd p

theorem IsNormalizedDict.inner_self_eq_one [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {d : ι → E} (hd : IsNormalizedDict d) (p : ι) : ⟪d p, d p⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, hd p]
  simp

theorem IsNormalizedDict.norm_inner_le_one [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {d : ι → E} (hd : IsNormalizedDict d) (p q : ι) : ‖⟪d p, d q⟫_ℂ‖ ≤ 1 := by
  calc ‖⟪d p, d q⟫_ℂ‖ ≤ ‖d p‖ * ‖d q‖ := norm_inner_le_norm (d p) (d q)
    _ = 1 := by rw [hd p, hd q, mul_one]

/-- Exact energy reduction identity for orthogonal projection onto a unit-norm atom:
`‖r - ⟪u, r⟫_ℂ • u‖ ^ 2 = ‖r‖ ^ 2 - ‖⟪u, r⟫_ℂ‖ ^ 2`. -/
theorem norm_sub_inner_smul_sq [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {r u : E} (hu : ‖u‖ = 1) :
    ‖r - ⟪u, r⟫_ℂ • u‖ ^ 2 = ‖r‖ ^ 2 - ‖⟪u, r⟫_ℂ‖ ^ 2 := by
  have h1 : ‖r - ⟪u, r⟫_ℂ • u‖ ^ 2 =
      ‖r‖ ^ 2 - 2 * RCLike.re ⟪r, ⟪u, r⟫_ℂ • u⟫_ℂ + ‖⟪u, r⟫_ℂ • u‖ ^ 2 :=
    norm_sub_sq r (⟪u, r⟫_ℂ • u)
  rw [h1, norm_smul, hu, mul_one, inner_smul_right]
  have h2 : ⟪r, u⟫_ℂ * ⟪u, r⟫_ℂ = ((‖⟪u, r⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [← inner_conj_symm r u, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_pow]
  rw [mul_comm ⟪u, r⟫_ℂ ⟪r, u⟫_ℂ, h2]
  simp only [RCLike.re_to_complex, Complex.ofReal_re]
  ring

/-- The true signal-domain residual `r = x - D c = x - ∑ p, c p • d p`. -/
noncomputable def trueResidual [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (d : ι → E) (x : E) (c : EuclideanSpace ℂ ι) : E :=
  x - TauCeti.synthesisMap ℂ d c

theorem trueResidual_def [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (d : ι → E) (x : E) (c : EuclideanSpace ℂ ι) :
    trueResidual d x c = x - TauCeti.synthesisMap ℂ d c := by rfl

@[simp]
theorem trueResidual_zero [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (d : ι → E) (x : E) :
    trueResidual d x 0 = x := by
  simp [trueResidual]

theorem trueResidual_add [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (d : ι → E) (x : E) (c₁ c₂ : EuclideanSpace ℂ ι) :
    trueResidual d x (c₁ + c₂) = trueResidual d x c₁ - TauCeti.synthesisMap ℂ d c₂ := by
  simp [trueResidual, map_add, sub_sub]

theorem trueResidual_add_single [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (d : ι → E) (x : E) (c : EuclideanSpace ℂ ι) (p : ι) (a : ℂ) :
    trueResidual d x (c + EuclideanSpace.single p a) = trueResidual d x c - a • d p := by
  rw [trueResidual_add, TauCeti.synthesisMap_single]

theorem analysisMap_trueResidual [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (d : ι → E) (x : E) (c : EuclideanSpace ℂ ι) :
    TauCeti.analysisMap ℂ d (trueResidual d x c) =
      TauCeti.analysisMap ℂ d x - TauCeti.gramOperator ℂ d c := by
  simp [trueResidual, map_sub, TauCeti.gramOperator_def]

end BasicDict

section ThresholdGram

variable {ι E : Type*}

/-- Matrix-vector multiplication on `EuclideanSpace ℂ ι`, avoiding unnecessary `[DecidableEq]`
requirements. -/
def matMulEuclidean [Fintype ι] (A : Matrix ι ι ℂ) (c : EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ ι :=
  WithLp.toLp 2 (A *ᵥ c.ofLp)

theorem matMulEuclidean_def [Fintype ι] (A : Matrix ι ι ℂ) (c : EuclideanSpace ℂ ι) :
    matMulEuclidean A c = WithLp.toLp 2 (A *ᵥ c.ofLp) := by rfl

@[simp]
theorem matMulEuclidean_apply [Fintype ι] (A : Matrix ι ι ℂ) (c : EuclideanSpace ℂ ι) (i : ι) :
    matMulEuclidean A c i = ∑ j, A i j * c j := by
  simp [matMulEuclidean, Matrix.mulVec, dotProduct]

@[simp]
theorem matMulEuclidean_zero [Fintype ι] (A : Matrix ι ι ℂ) :
    matMulEuclidean A 0 = 0 := by
  ext i
  simp

theorem matMulEuclidean_add [Fintype ι] (A : Matrix ι ι ℂ) (c₁ c₂ : EuclideanSpace ℂ ι) :
    matMulEuclidean A (c₁ + c₂) = matMulEuclidean A c₁ + matMulEuclidean A c₂ := by
  ext i
  simp [mul_add, Finset.sum_add_distrib]

theorem matMulEuclidean_sub [Fintype ι] (A : Matrix ι ι ℂ) (c₁ c₂ : EuclideanSpace ℂ ι) :
    matMulEuclidean A (c₁ - c₂) = matMulEuclidean A c₁ - matMulEuclidean A c₂ := by
  ext i
  simp [mul_sub, Finset.sum_sub_distrib]

theorem matMulEuclidean_sub_left [Fintype ι] (A B : Matrix ι ι ℂ) (c : EuclideanSpace ℂ ι) :
    matMulEuclidean (A - B) c = matMulEuclidean A c - matMulEuclidean B c := by
  ext i
  simp [sub_mul, Finset.sum_sub_distrib]

theorem matMulEuclidean_single [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (p : ι) (a : ℂ) :
    matMulEuclidean A (EuclideanSpace.single p a) = WithLp.toLp 2 (fun i ↦ a * A i p) := by
  ext i
  simp [EuclideanSpace.single, mul_comm]

theorem matMulEuclidean_gram [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (d : ι → E) (c : EuclideanSpace ℂ ι) :
    matMulEuclidean (Matrix.gram ℂ d) c = TauCeti.gramOperator ℂ d c := by
  ext i
  simp [TauCeti.gramOperator_apply, Matrix.gram_apply]

/-- Hard-thresholded Gram matrix `G_ε`: retains entries of `Matrix.gram ℂ d` with magnitude
strictly exceeding `ε`, and sets all other entries to `0`. -/
noncomputable def hardThresholdGram [Inner ℂ E] (ε : ℝ) (d : ι → E) : Matrix ι ι ℂ := by
  classical
  exact Matrix.of fun i j ↦ if ε < ‖Matrix.gram ℂ d i j‖ then Matrix.gram ℂ d i j else 0

theorem hardThresholdGram_def [Inner ℂ E] (ε : ℝ) (d : ι → E) :
    hardThresholdGram ε d =
      Matrix.of (fun i j ↦
        if ε < ‖Matrix.gram ℂ d i j‖ then Matrix.gram ℂ d i j else 0) := by
  classical
  ext i j
  simp [hardThresholdGram]

@[simp]
theorem hardThresholdGram_apply [Inner ℂ E] (ε : ℝ) (d : ι → E) (i j : ι) :
    hardThresholdGram ε d i j =
      if ε < ‖Matrix.gram ℂ d i j‖ then Matrix.gram ℂ d i j else 0 := by
  classical
  simp [hardThresholdGram]

theorem norm_gram_sub_hardThresholdGram_le [Inner ℂ E] {ε : ℝ} (hε : 0 ≤ ε)
    (d : ι → E) (i j : ι) :
    ‖Matrix.gram ℂ d i j - hardThresholdGram ε d i j‖ ≤ ε := by
  rw [hardThresholdGram_apply]
  split_ifs with h
  · simpa using hε
  · simpa using le_of_not_gt h

theorem norm_hardThresholdGram_sub_gram_le [Inner ℂ E] {ε : ℝ} (hε : 0 ≤ ε)
    (d : ι → E) (i j : ι) :
    ‖hardThresholdGram ε d i j - Matrix.gram ℂ d i j‖ ≤ ε := by
  rw [norm_sub_rev]
  exact norm_gram_sub_hardThresholdGram_le hε d i j

theorem hardThresholdGram_isHermitian [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (ε : ℝ) (d : ι → E) :
    (hardThresholdGram ε d).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, hardThresholdGram_apply, Matrix.gram_apply]
  have hnorm : ‖⟪d j, d i⟫_ℂ‖ = ‖⟪d i, d j⟫_ℂ‖ := by
    rw [← inner_conj_symm (d i) (d j)]
    exact (Complex.norm_conj _).symm
  simp only [hnorm]
  by_cases h : ε < ‖⟪d i, d j⟫_ℂ‖
  · simp [h, inner_conj_symm (𝕜 := ℂ)]
  · simp [h]

theorem norm_matMulEuclidean_gram_sub_hardThreshold_le [Fintype ι] [Inner ℂ E]
    {ε : ℝ} (hε : 0 ≤ ε) (d : ι → E) (c : EuclideanSpace ℂ ι) (p : ι) :
    ‖matMulEuclidean (Matrix.gram ℂ d - hardThresholdGram ε d) c p‖ ≤ ε * ∑ q, ‖c q‖ := by
  rw [matMulEuclidean_apply, Finset.mul_sum]
  calc ‖∑ q, (Matrix.gram ℂ d - hardThresholdGram ε d) p q * c q‖
      ≤ ∑ q, ‖(Matrix.gram ℂ d - hardThresholdGram ε d) p q * c q‖ := norm_sum_le _ _
    _ = ∑ q, ‖Matrix.gram ℂ d p q - hardThresholdGram ε d p q‖ * ‖c q‖ := by
        simp [Matrix.sub_apply]
    _ ≤ ∑ q, ε * ‖c q‖ := Finset.sum_le_sum fun q _ ↦
        mul_le_mul_of_nonneg_right (norm_gram_sub_hardThresholdGram_le hε d p q) (norm_nonneg _)

end ThresholdGram

section GreedySelection

variable {ι : Type*}

/-- Predicate asserting that index `p` maximizes the magnitude `‖ϱ q‖` over all `q : ι`. -/
def IsMaxCoeffIndex (ϱ : EuclideanSpace ℂ ι) (p : ι) : Prop :=
  ∀ q, ‖ϱ q‖ ≤ ‖ϱ p‖

theorem isMaxCoeffIndex_def (ϱ : EuclideanSpace ℂ ι) (p : ι) :
    IsMaxCoeffIndex ϱ p = (∀ q, ‖ϱ q‖ ≤ ‖ϱ p‖) := by rfl

@[simp]
theorem isMaxCoeffIndex_iff {ϱ : EuclideanSpace ℂ ι} {p : ι} :
    IsMaxCoeffIndex ϱ p ↔ ∀ q, ‖ϱ q‖ ≤ ‖ϱ p‖ := by exact Iff.rfl

/-- Canonical deterministic choice of an index maximizing `‖ϱ q‖` on a finite nonempty index
set `ι`. -/
noncomputable def chooseMaxIndex [Fintype ι] [Nonempty ι] (ϱ : EuclideanSpace ℂ ι) : ι :=
  Classical.choose
    (Finset.exists_max_image Finset.univ (fun p : ι ↦ ‖ϱ p‖) Finset.univ_nonempty)

theorem chooseMaxIndex_spec [Fintype ι] [Nonempty ι] (ϱ : EuclideanSpace ℂ ι) :
    IsMaxCoeffIndex ϱ (chooseMaxIndex ϱ) := by
  intro q
  have h := Classical.choose_spec
    (Finset.exists_max_image Finset.univ (fun p : ι ↦ ‖ϱ p‖) Finset.univ_nonempty)
  exact h.2 q (Finset.mem_univ q)

theorem norm_le_norm_chooseMaxIndex [Fintype ι] [Nonempty ι] (ϱ : EuclideanSpace ℂ ι) (q : ι) :
    ‖ϱ q‖ ≤ ‖ϱ (chooseMaxIndex ϱ)‖ :=
  chooseMaxIndex_spec ϱ q

end GreedySelection

section CdmpInit

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- State of coefficient-domain matching pursuit (both exact and approximate without reset):
accumulated solution coefficients `coeff`, coefficient-domain residual `coeffRes`, and tracked
squared error estimate `errEst`. -/
structure CdmpState (ι : Type*) where
  /-- Accumulated coefficient vector `c_k`. -/
  coeff : EuclideanSpace ℂ ι
  /-- Coefficient-domain residual `ϱ_k`. -/
  coeffRes : EuclideanSpace ℂ ι
  /-- Tracked squared approximation error estimate `E_k`. -/
  errEst : ℝ

/-- Initialization of coefficient-domain matching pursuit: `c_0 = 0`, `ϱ_0 = D^* x`,
`E_0 = ‖x‖ ^ 2`. -/
noncomputable def cdmpInit (d : ι → E) (x : E) : CdmpState ι where
  coeff := 0
  coeffRes := TauCeti.analysisMap ℂ d x
  errEst := ‖x‖ ^ 2

@[simp]
theorem cdmpInit_coeff (d : ι → E) (x : E) : (cdmpInit d x).coeff = 0 := by rfl

@[simp]
theorem cdmpInit_coeffRes (d : ι → E) (x : E) :
    (cdmpInit d x).coeffRes = TauCeti.analysisMap ℂ d x := by rfl

@[simp]
theorem cdmpInit_errEst (d : ι → E) (x : E) : (cdmpInit d x).errEst = ‖x‖ ^ 2 := by rfl

end CdmpInit

section ExactAndApproxCdmp

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- One iteration of coefficient-domain matching pursuit using an arbitrary Gram-type matrix `A`
and selection rule `sel`. Setting `A = Matrix.gram ℂ d` recovers exact CDMP; setting
`A = hardThresholdGram ε d` recovers approximate CDMP without reset. -/
noncomputable def cdmpMatrixStep (A : Matrix ι ι ℂ) (sel : EuclideanSpace ℂ ι → ι)
    (s : CdmpState ι) : CdmpState ι := by
  classical
  let p := sel s.coeffRes
  let a := s.coeffRes p
  exact
    { coeff := s.coeff + EuclideanSpace.single p a
      coeffRes := s.coeffRes - matMulEuclidean A (EuclideanSpace.single p a)
      errEst := s.errEst - ‖a‖ ^ 2 }

theorem cdmpMatrixStep_coeff [DecidableEq ι] (A : Matrix ι ι ℂ)
    (sel : EuclideanSpace ℂ ι → ι) (s : CdmpState ι) :
    (cdmpMatrixStep A sel s).coeff =
      s.coeff + EuclideanSpace.single (sel s.coeffRes) (s.coeffRes (sel s.coeffRes)) := by
  classical
  ext i
  simp [cdmpMatrixStep, EuclideanSpace.single]

theorem cdmpMatrixStep_coeffRes [DecidableEq ι] (A : Matrix ι ι ℂ)
    (sel : EuclideanSpace ℂ ι → ι) (s : CdmpState ι) :
    (cdmpMatrixStep A sel s).coeffRes =
      s.coeffRes - matMulEuclidean A
        (EuclideanSpace.single (sel s.coeffRes) (s.coeffRes (sel s.coeffRes))) := by
  classical
  ext i
  simp [cdmpMatrixStep, EuclideanSpace.single]

theorem cdmpMatrixStep_coeffRes_apply (A : Matrix ι ι ℂ)
    (sel : EuclideanSpace ℂ ι → ι) (s : CdmpState ι) (i : ι) :
    (cdmpMatrixStep A sel s).coeffRes i =
      s.coeffRes i - s.coeffRes (sel s.coeffRes) * A i (sel s.coeffRes) := by
  classical
  simp [cdmpMatrixStep, matMulEuclidean_single]

theorem cdmpMatrixStep_errEst (A : Matrix ι ι ℂ)
    (sel : EuclideanSpace ℂ ι → ι) (s : CdmpState ι) :
    (cdmpMatrixStep A sel s).errEst = s.errEst - ‖s.coeffRes (sel s.coeffRes)‖ ^ 2 := by
  classical
  simp [cdmpMatrixStep]

/-- One iteration of exact coefficient-domain matching pursuit (Algorithm 1). -/
noncomputable def cdmpStep (d : ι → E) (sel : EuclideanSpace ℂ ι → ι) (s : CdmpState ι) :
    CdmpState ι :=
  cdmpMatrixStep (Matrix.gram ℂ d) sel s

/-- State after `k` steps of exact coefficient-domain matching pursuit (Algorithm 1). -/
noncomputable def cdmpSeq (d : ι → E) (sel : EuclideanSpace ℂ ι → ι) (x : E) : ℕ → CdmpState ι
  | 0 => cdmpInit d x
  | k + 1 => cdmpStep d sel (cdmpSeq d sel x k)

@[simp]
theorem cdmpSeq_zero (d : ι → E) (sel : EuclideanSpace ℂ ι → ι) (x : E) :
    cdmpSeq d sel x 0 = cdmpInit d x := by rfl

@[simp]
theorem cdmpSeq_succ (d : ι → E) (sel : EuclideanSpace ℂ ι → ι) (x : E) (k : ℕ) :
    cdmpSeq d sel x (k + 1) = cdmpStep d sel (cdmpSeq d sel x k) := by rfl

/-- Exact coefficient-domain matching pursuit maintains `ϱ_k = D^* r_k` at every iteration. -/
theorem cdmpSeq_coeffRes_eq (d : ι → E) (sel : EuclideanSpace ℂ ι → ι) (x : E) (k : ℕ) :
    (cdmpSeq d sel x k).coeffRes =
      TauCeti.analysisMap ℂ d (trueResidual d x (cdmpSeq d sel x k).coeff) := by
  classical
  induction k with
  | zero => simp
  | succ k ih =>
    rw [cdmpSeq_succ, cdmpStep, cdmpMatrixStep_coeffRes, cdmpMatrixStep_coeff,
      trueResidual_add_single, map_sub, map_smul, ← ih]
    ext i
    simp [matMulEuclidean_single, TauCeti.analysisMap_apply, Matrix.gram_apply]

/-- For a normalized dictionary, exact coefficient-domain matching pursuit maintains the exact
residual energy `E_k = ‖r_k‖ ^ 2` at every iteration. -/
theorem cdmpSeq_errEst_eq {d : ι → E} (hd : IsNormalizedDict d)
    (sel : EuclideanSpace ℂ ι → ι) (x : E) (k : ℕ) :
    (cdmpSeq d sel x k).errEst = ‖trueResidual d x (cdmpSeq d sel x k).coeff‖ ^ 2 := by
  classical
  induction k with
  | zero => simp
  | succ k ih =>
    rw [cdmpSeq_succ, cdmpStep, cdmpMatrixStep_errEst, cdmpMatrixStep_coeff,
      trueResidual_add_single, ih]
    have hres := congr_arg (fun f ↦ f (sel (cdmpSeq d sel x k).coeffRes))
      (cdmpSeq_coeffRes_eq d sel x k)
    simp only [TauCeti.analysisMap_apply] at hres
    rw [hres, norm_sub_inner_smul_sq (hd _)]

/-- One iteration of approximate coefficient-domain matching pursuit using `G_ε`. -/
noncomputable def approxCdmpStep (ε : ℝ) (d : ι → E) (sel : EuclideanSpace ℂ ι → ι)
    (s : CdmpState ι) : CdmpState ι :=
  cdmpMatrixStep (hardThresholdGram ε d) sel s

/-- State after `k` steps of approximate coefficient-domain matching pursuit without reset. -/
noncomputable def approxCdmpSeq (ε : ℝ) (d : ι → E) (sel : EuclideanSpace ℂ ι → ι) (x : E) :
    ℕ → CdmpState ι
  | 0 => cdmpInit d x
  | k + 1 => approxCdmpStep ε d sel (approxCdmpSeq ε d sel x k)

@[simp]
theorem approxCdmpSeq_zero (ε : ℝ) (d : ι → E) (sel : EuclideanSpace ℂ ι → ι) (x : E) :
    approxCdmpSeq ε d sel x 0 = cdmpInit d x := by rfl

@[simp]
theorem approxCdmpSeq_succ (ε : ℝ) (d : ι → E) (sel : EuclideanSpace ℂ ι → ι) (x : E) (k : ℕ) :
    approxCdmpSeq ε d sel x (k + 1) = approxCdmpStep ε d sel (approxCdmpSeq ε d sel x k) := by rfl

/-- Selected index `p_{k+1}` at the `(k+1)`-th step of approximate CDMP without reset. -/
noncomputable def approxCdmpSelected (ε : ℝ) (d : ι → E) (sel : EuclideanSpace ℂ ι → ι)
    (x : E) (k : ℕ) : ι :=
  sel (approxCdmpSeq ε d sel x k).coeffRes

/-- Selected coefficient `ϱ_k(p_{k+1})` at the `(k+1)`-th step of approximate CDMP. -/
noncomputable def approxCdmpStepCoeff (ε : ℝ) (d : ι → E) (sel : EuclideanSpace ℂ ι → ι)
    (x : E) (k : ℕ) : ℂ :=
  (approxCdmpSeq ε d sel x k).coeffRes (approxCdmpSelected ε d sel x k)

/-- Accumulated selected coefficient magnitude sum `ρ_k = ∑_{l=0}^{k-1} ‖ϱ_l(p_{l+1})‖`. -/
noncomputable def approxCdmpSumNorm (ε : ℝ) (d : ι → E) (sel : EuclideanSpace ℂ ι → ι)
    (x : E) (k : ℕ) : ℝ :=
  ∑ l ∈ Finset.range k, ‖approxCdmpStepCoeff ε d sel x l‖

theorem approxCdmpSelected_def (ε : ℝ) (d : ι → E) (sel : EuclideanSpace ℂ ι → ι)
    (x : E) (k : ℕ) :
    approxCdmpSelected ε d sel x k = sel (approxCdmpSeq ε d sel x k).coeffRes := by rfl

theorem approxCdmpStepCoeff_def (ε : ℝ) (d : ι → E) (sel : EuclideanSpace ℂ ι → ι)
    (x : E) (k : ℕ) :
    approxCdmpStepCoeff ε d sel x k =
      (approxCdmpSeq ε d sel x k).coeffRes (approxCdmpSelected ε d sel x k) := by rfl

theorem approxCdmpSumNorm_def (ε : ℝ) (d : ι → E) (sel : EuclideanSpace ℂ ι → ι)
    (x : E) (k : ℕ) :
    approxCdmpSumNorm ε d sel x k =
      ∑ l ∈ Finset.range k, ‖approxCdmpStepCoeff ε d sel x l‖ := by rfl

@[simp]
theorem approxCdmpSumNorm_zero (ε : ℝ) (d : ι → E) (sel : EuclideanSpace ℂ ι → ι) (x : E) :
    approxCdmpSumNorm ε d sel x 0 = 0 := by
  simp [approxCdmpSumNorm]

theorem approxCdmpSumNorm_succ (ε : ℝ) (d : ι → E) (sel : EuclideanSpace ℂ ι → ι)
    (x : E) (k : ℕ) :
    approxCdmpSumNorm ε d sel x (k + 1) =
      approxCdmpSumNorm ε d sel x k + ‖approxCdmpStepCoeff ε d sel x k‖ := by
  simp [approxCdmpSumNorm, Finset.sum_range_succ]

theorem approxCdmpSumNorm_nonneg (ε : ℝ) (d : ι → E) (sel : EuclideanSpace ℂ ι → ι)
    (x : E) (k : ℕ) :
    0 ≤ approxCdmpSumNorm ε d sel x k :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

theorem approxCdmpSeq_trueResidual_succ (ε : ℝ) (d : ι → E) (sel : EuclideanSpace ℂ ι → ι)
    (x : E) (k : ℕ) :
    trueResidual d x (approxCdmpSeq ε d sel x (k + 1)).coeff =
      trueResidual d x (approxCdmpSeq ε d sel x k).coeff -
        approxCdmpStepCoeff ε d sel x k • d (approxCdmpSelected ε d sel x k) := by
  classical
  rw [approxCdmpSeq_succ, approxCdmpStep, cdmpMatrixStep_coeff, trueResidual_add_single]
  rfl

/-- Exact algebraic form of the approximate coefficient-domain residual:
`ϱ_k = D^* x - G_ε c_k`. -/
theorem approxCdmpSeq_coeffRes_eq (ε : ℝ) (d : ι → E) (sel : EuclideanSpace ℂ ι → ι)
    (x : E) (k : ℕ) :
    (approxCdmpSeq ε d sel x k).coeffRes =
      TauCeti.analysisMap ℂ d x -
        matMulEuclidean (hardThresholdGram ε d) (approxCdmpSeq ε d sel x k).coeff := by
  classical
  induction k with
  | zero => simp
  | succ k ih =>
    rw [approxCdmpSeq_succ, approxCdmpStep, cdmpMatrixStep_coeffRes, cdmpMatrixStep_coeff, ih,
      matMulEuclidean_add, sub_sub]

/-- The `ℓ¹` norm of the accumulated solution vector is bounded by `ρ_k`. -/
theorem approxCdmpSeq_l1_coeff_le (ε : ℝ) (d : ι → E) (sel : EuclideanSpace ℂ ι → ι)
    (x : E) (k : ℕ) :
    ∑ q, ‖(approxCdmpSeq ε d sel x k).coeff q‖ ≤ approxCdmpSumNorm ε d sel x k := by
  classical
  induction k with
  | zero => simp
  | succ k ih =>
    rw [approxCdmpSeq_succ, approxCdmpStep, cdmpMatrixStep_coeff, approxCdmpSumNorm_succ]
    set p := approxCdmpSelected ε d sel x k
    set a := approxCdmpStepCoeff ε d sel x k
    have hstep :
        (approxCdmpSeq ε d sel x k).coeff +
          EuclideanSpace.single (sel (approxCdmpSeq ε d sel x k).coeffRes)
            ((approxCdmpSeq ε d sel x k).coeffRes (sel (approxCdmpSeq ε d sel x k).coeffRes)) =
        (approxCdmpSeq ε d sel x k).coeff + EuclideanSpace.single p a := rfl
    rw [hstep]
    have hsum :
        ∑ q, ‖((approxCdmpSeq ε d sel x k).coeff + EuclideanSpace.single p a) q‖ ≤
          ∑ q, ‖(approxCdmpSeq ε d sel x k).coeff q‖ +
          ∑ q, ‖(EuclideanSpace.single p a) q‖ := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun q _ ↦ norm_add_le _ _
    have hsingle : ∑ q, ‖(EuclideanSpace.single p a) q‖ = ‖a‖ := by
      simp [EuclideanSpace.single, apply_ite norm]
    linarith [hsum, hsingle]

/-- Key approximation error estimate: `‖⟪d_p, r_k⟫_ℂ - ϱ_k(p)‖ ≤ ε * ρ_k` for all `p`. -/
theorem approxCdmpSeq_norm_inner_sub_coeffRes_le {ε : ℝ} (hε : 0 ≤ ε)
    (d : ι → E) (sel : EuclideanSpace ℂ ι → ι) (x : E) (k : ℕ) (p : ι) :
    ‖⟪d p, trueResidual d x (approxCdmpSeq ε d sel x k).coeff⟫_ℂ -
        (approxCdmpSeq ε d sel x k).coeffRes p‖ ≤
      ε * approxCdmpSumNorm ε d sel x k := by
  have hdiff :
      ⟪d p, trueResidual d x (approxCdmpSeq ε d sel x k).coeff⟫_ℂ -
        (approxCdmpSeq ε d sel x k).coeffRes p =
      -(matMulEuclidean (Matrix.gram ℂ d - hardThresholdGram ε d)
        (approxCdmpSeq ε d sel x k).coeff p) := by
    have h1 : ⟪d p, trueResidual d x (approxCdmpSeq ε d sel x k).coeff⟫_ℂ =
        TauCeti.analysisMap ℂ d (trueResidual d x (approxCdmpSeq ε d sel x k).coeff) p := by
      simp [TauCeti.analysisMap_apply]
    rw [h1, analysisMap_trueResidual, approxCdmpSeq_coeffRes_eq, ← matMulEuclidean_gram,
      matMulEuclidean_sub_left]
    simp only [PiLp.sub_apply]
    ring
  rw [hdiff, norm_neg]
  calc ‖matMulEuclidean (Matrix.gram ℂ d - hardThresholdGram ε d)
          (approxCdmpSeq ε d sel x k).coeff p‖
      ≤ ε * ∑ q, ‖(approxCdmpSeq ε d sel x k).coeff q‖ :=
        norm_matMulEuclidean_gram_sub_hardThreshold_le hε d _ p
    _ ≤ ε * approxCdmpSumNorm ε d sel x k :=
        mul_le_mul_of_nonneg_left (approxCdmpSeq_l1_coeff_le ε d sel x k) hε

end ExactAndApproxCdmp

section LambdaMinDefs

variable {ι E : Type*} [Fintype ι] [Nonempty ι]

/-- Maximum squared inner product magnitude `max_p ‖⟪d p, x⟫_ℂ‖ ^ 2`. -/
noncomputable def dictMaxInnerSq [Inner ℂ E] (d : ι → E) (x : E) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun p ↦ ‖⟪d p, x⟫_ℂ‖ ^ 2)

theorem dictMaxInnerSq_def [Inner ℂ E] (d : ι → E) (x : E) :
    dictMaxInnerSq d x = Finset.univ.sup' Finset.univ_nonempty (fun p ↦ ‖⟪d p, x⟫_ℂ‖ ^ 2) := by
  rfl

theorem norm_inner_sq_le_dictMaxInnerSq [Inner ℂ E] (d : ι → E) (x : E) (p : ι) :
    ‖⟪d p, x⟫_ℂ‖ ^ 2 ≤ dictMaxInnerSq d x :=
  Finset.le_sup' (f := fun q ↦ ‖⟪d q, x⟫_ℂ‖ ^ 2) (Finset.mem_univ p)

theorem dictMaxInnerSq_nonneg [Inner ℂ E] (d : ι → E) (x : E) : 0 ≤ dictMaxInnerSq d x :=
  le_trans (sq_nonneg _) (norm_inner_sq_le_dictMaxInnerSq d x (Classical.arbitrary ι))

theorem exists_eq_dictMaxInnerSq [Inner ℂ E] (d : ι → E) (x : E) :
    ∃ p : ι, ‖⟪d p, x⟫_ℂ‖ ^ 2 = dictMaxInnerSq d x := by
  obtain ⟨p, -, hp⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun q : ι ↦ ‖⟪d q, x⟫_ℂ‖ ^ 2)
  exact ⟨p, hp.symm⟩

/-- The dictionary spanning constant
`λ_min := inf_{‖x‖ = 1} max_p ‖⟪d p, x⟫_ℂ‖ ^ 2`. -/
noncomputable def dictLambdaMin [NormedAddCommGroup E] [Inner ℂ E] (d : ι → E) : ℝ :=
  sInf ((fun x : E ↦ dictMaxInnerSq d x) '' Metric.sphere (0 : E) 1)

theorem dictLambdaMin_def [NormedAddCommGroup E] [Inner ℂ E] (d : ι → E) :
    dictLambdaMin d = sInf ((fun x : E ↦ dictMaxInnerSq d x) '' Metric.sphere (0 : E) 1) := by
  rfl

theorem dictLambdaMin_nonneg [NormedAddCommGroup E] [Inner ℂ E] (d : ι → E) :
    0 ≤ dictLambdaMin d := by
  apply Real.sInf_nonneg
  rintro _ ⟨x, -, rfl⟩
  exact dictMaxInnerSq_nonneg d x

end LambdaMinDefs

section LambdaMinProps

variable {ι E : Type*} [Fintype ι] [Nonempty ι]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem dictMaxInnerSq_smul (d : ι → E) (c : ℂ) (x : E) :
    dictMaxInnerSq d (c • x) = ‖c‖ ^ 2 * dictMaxInnerSq d x := by
  apply le_antisymm
  · rw [dictMaxInnerSq]
    refine Finset.sup'_le _ _ fun p _ ↦ ?_
    rw [inner_smul_right, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_left (norm_inner_sq_le_dictMaxInnerSq d x p) (sq_nonneg _)
  · obtain ⟨p, hp⟩ := exists_eq_dictMaxInnerSq d x
    rw [← hp, ← mul_pow, ← norm_mul, ← inner_smul_right]
    exact norm_inner_sq_le_dictMaxInnerSq d (c • x) p

theorem dictMaxInnerSq_le_norm_sq {d : ι → E} (hd : IsNormalizedDict d) (x : E) :
    dictMaxInnerSq d x ≤ ‖x‖ ^ 2 := by
  rw [dictMaxInnerSq]
  refine Finset.sup'_le _ _ fun p _ ↦ ?_
  calc ‖⟪d p, x⟫_ℂ‖ ^ 2 ≤ (‖d p‖ * ‖x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (d p) x) 2
    _ = ‖x‖ ^ 2 := by rw [hd p, one_mul]

theorem dictLambdaMin_le_one [Nontrivial E] {d : ι → E} (hd : IsNormalizedDict d) :
    dictLambdaMin d ≤ 1 := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  set u : E := ((‖x‖⁻¹ : ℝ) : ℂ) • x
  have hu : u ∈ Metric.sphere (0 : E) 1 := by
    simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have hu_norm : ‖u‖ = 1 := by simpa using hu
  have hbdd : BddBelow ((fun y : E ↦ dictMaxInnerSq d y) '' Metric.sphere (0 : E) 1) :=
    ⟨0, by rintro _ ⟨y, -, rfl⟩; exact dictMaxInnerSq_nonneg d y⟩
  calc dictLambdaMin d ≤ dictMaxInnerSq d u := csInf_le hbdd ⟨u, hu, rfl⟩
    _ ≤ ‖u‖ ^ 2 := dictMaxInnerSq_le_norm_sq hd u
    _ = 1 := by rw [hu_norm, one_pow]

/-- Fundamental lower bound from `λ_min`: `λ_min * ‖x‖ ^ 2 ≤ max_p ‖⟪d p, x⟫_ℂ‖ ^ 2` for every
`x : E`. -/
theorem dictLambdaMin_mul_norm_sq_le (d : ι → E) (x : E) :
    dictLambdaMin d * ‖x‖ ^ 2 ≤ dictMaxInnerSq d x := by
  by_cases hx : x = 0
  · subst hx
    simp [dictMaxInnerSq_nonneg]
  · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    set u : E := ((‖x‖⁻¹ : ℝ) : ℂ) • x
    have hu : u ∈ Metric.sphere (0 : E) 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ (ne_of_gt hpos)]
    have hbdd : BddBelow ((fun y : E ↦ dictMaxInnerSq d y) '' Metric.sphere (0 : E) 1) :=
      ⟨0, by rintro _ ⟨y, -, rfl⟩; exact dictMaxInnerSq_nonneg d y⟩
    have hle : dictLambdaMin d ≤ dictMaxInnerSq d u := csInf_le hbdd ⟨u, hu, rfl⟩
    have hscale : dictMaxInnerSq d u = ‖x‖⁻¹ ^ 2 * dictMaxInnerSq d x := by
      rw [dictMaxInnerSq_smul]
      simp
    rw [hscale] at hle
    have hsq : 0 < ‖x‖ ^ 2 := pow_pos hpos 2
    have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hsq)
    have hcancel : ‖x‖⁻¹ ^ 2 * dictMaxInnerSq d x * ‖x‖ ^ 2 = dictMaxInnerSq d x := by
      field_simp [ne_of_gt hpos]
    linarith [hmul, hcancel]

/-- If a finite dictionary `d : ι → E` spans a finite-dimensional complex inner product space
`E` with `Nontrivial E`, then `0 < dictLambdaMin d`. -/
theorem dictLambdaMin_pos_of_span_eq_top [FiniteDimensional ℂ E] [Nontrivial E]
    {d : ι → E} (hspan : Submodule.span ℂ (Set.range d) = ⊤) :
    0 < dictLambdaMin d := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  have hframe : FiniteFrame.IsFrame ℂ d :=
    (FiniteFrame.isFrame_iff_span_range_eq_top (𝕜 := ℂ)).mpr hspan
  obtain ⟨A, B, hAB⟩ := FiniteFrame.isFrame_iff.mp hframe
  have hA : 0 < A := hAB.pos_lower
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hne : ((fun y : E ↦ dictMaxInnerSq d y) '' Metric.sphere (0 : E) 1).Nonempty := by
    obtain ⟨x, hx⟩ := exists_ne (0 : E)
    refine ⟨dictMaxInnerSq d (((‖x‖⁻¹ : ℝ) : ℂ) • x), ((‖x‖⁻¹ : ℝ) : ℂ) • x, ?_, rfl⟩
    simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have hlb : A / (Fintype.card ι : ℝ) ≤ dictLambdaMin d := by
    apply le_csInf hne
    rintro _ ⟨u, hu, rfl⟩
    have hnorm : ‖u‖ = 1 := by simpa using hu
    have hsum_ge : A ≤ ∑ p : ι, ‖⟪d p, u⟫_ℂ‖ ^ 2 := by
      simpa [hnorm] using hAB.lower_bound u
    have hsum_le : ∑ p : ι, ‖⟪d p, u⟫_ℂ‖ ^ 2 ≤ (Fintype.card ι : ℝ) * dictMaxInnerSq d u := by
      calc ∑ p : ι, ‖⟪d p, u⟫_ℂ‖ ^ 2
          ≤ ∑ _p : ι, dictMaxInnerSq d u :=
            Finset.sum_le_sum fun p _ ↦ norm_inner_sq_le_dictMaxInnerSq d u p
        _ = (Fintype.card ι : ℝ) * dictMaxInnerSq d u := by simp
    exact (div_le_iff₀ hcard_pos).mpr (by linarith)
  exact lt_of_lt_of_le (div_pos hA hcard_pos) hlb

end LambdaMinProps

/-- Existence of valid parameters `δ, ε` for Theorem 2 whenever `0 < lam`. -/
theorem exists_delta_varepsilon_of_pos {lam : ℝ} (hlam : 0 < lam) :
    ∃ δ ε : ℝ, 0 < δ ∧ δ < 1 / 2 ∧ 0 < ε ∧ ε < 1 - 2 * δ ∧
      2 * δ / (1 - (2 * δ + ε)) < Real.sqrt lam := by
  set s := Real.sqrt lam
  have hs : 0 < s := Real.sqrt_pos.mpr hlam
  set δ := min (1 / 8) (s / 8)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ_le_eighth : δ ≤ 1 / 8 := min_le_left _ _
  have hδ_le_s : δ ≤ s / 8 := min_le_right _ _
  refine ⟨δ, 1 / 4, hδ_pos, by linarith, by norm_num, by linarith, ?_⟩
  have hden : (1 / 2 : ℝ) ≤ 1 - (2 * δ + 1 / 4) := by linarith
  have hden_pos : 0 < 1 - (2 * δ + 1 / 4) := by linarith
  rw [div_lt_iff₀ hden_pos]
  nlinarith

end

end Papers.arxiv_2202_12380
