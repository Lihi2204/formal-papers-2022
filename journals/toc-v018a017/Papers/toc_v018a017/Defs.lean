module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinyu Wu, "A Stochastic Calculus Approach
   to the Oracle Separation of BQP and PH", toc-v018a017, DOI:
   https://doi.org/10.4086/toc.2022.v018a017. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Process.HittingTime
public import PaperLib.LinearAlgebra.Matrix.WalshHadamard
public import PaperLib.Probability.BrownianMotion.Multivariate
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core definitions for the stochastic calculus oracle separation of BQP and PH

This module defines the normalized Sylvester–Hadamard matrix `H_N`, the `2N × 2N` Forrelation
covariance matrix `Φ`, the real-valued Forrelation functional `φ(x, y)`, the multilinear extension
of a real-valued Boolean function on `EuclideanSpace ℝ ι` together with its first and second
Fréchet derivatives, and the cube exit stopping time `τ = min(T, inf {t : ‖B_t‖_∞ ≥ r})`.

## Main definitions

* `Papers.«toc-v018a017».normalizedHadamard`: orthogonal `2^n × 2^n` Sylvester–Hadamard matrix.
* `Papers.«toc-v018a017».forrelationCovMatrix`: positive semidefinite `2N × 2N` block covariance
  matrix `[[I, H_N], [H_N, I]]`.
* `Papers.«toc-v018a017».forrelation`: real-valued Forrelation functional
  `φ(x, y) = (1 / 2^n) ⟨x, H_N y⟩`.
* `Papers.«toc-v018a017».multilinearEval`: multilinear extension of `f : (ι → Bool) → ℝ` on
  `EuclideanSpace ℝ ι` (with `multilinearEval_eq_sum` and second-partial representation
  `multilinearPartial₂_eq_sum`).
* `Papers.«toc-v018a017».cubeExitTime`: capped exit time from the `L∞`-cube `[-r, r]^ι`.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory PaperLib PaperLib.Probability Cslib Cslib.BitString
open scoped BigOperators NNReal ENNReal Matrix Topology

namespace Papers.toc_v018a017

/-! ### Normalized Sylvester–Hadamard matrix and Forrelation covariance -/

/-- The orthogonal `2^n × 2^n` normalized Sylvester–Hadamard matrix
`H_N = (2^n)^{-1/2} · sylvesterHadamard n`. -/
def normalizedHadamard (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ :=
  (Real.sqrt (2 ^ n : ℝ))⁻¹ • Matrix.sylvesterHadamard n

theorem normalizedHadamard_apply (n : ℕ) (i j : Fin (2 ^ n)) :
    normalizedHadamard n i j = (Real.sqrt (2 ^ n : ℝ))⁻¹ * Matrix.sylvesterHadamard n i j := by
  rfl

theorem normalizedHadamard_transpose (n : ℕ) :
    (normalizedHadamard n)ᵀ = normalizedHadamard n := by
  unfold normalizedHadamard
  rw [Matrix.transpose_smul, Matrix.sylvesterHadamard_transpose]

theorem normalizedHadamard_mul_self (n : ℕ) :
    normalizedHadamard n * normalizedHadamard n = 1 := by
  unfold normalizedHadamard
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.sylvesterHadamard_mul_self, smul_smul, smul_smul]
  have hpos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  have hsq : (Real.sqrt (2 ^ n : ℝ))⁻¹ * (Real.sqrt (2 ^ n : ℝ))⁻¹ * (2 ^ n : ℝ) = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  rw [hsq, one_smul]

theorem abs_normalizedHadamard_apply (n : ℕ) (i j : Fin (2 ^ n)) :
    |normalizedHadamard n i j| = (Real.sqrt (2 ^ n : ℝ))⁻¹ := by
  unfold normalizedHadamard
  rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (by positivity)]
  have hent : |Matrix.sylvesterHadamard n i j| = 1 := by
    let ρ := (Matrix.bitsEquiv n).symm i
    let σ := (Matrix.bitsEquiv n).symm j
    have hi : i = Matrix.bitsEquiv n ρ := ((Matrix.bitsEquiv n).apply_symm_apply i).symm
    have hj : j = Matrix.bitsEquiv n σ := ((Matrix.bitsEquiv n).apply_symm_apply j).symm
    rw [hi, hj, Matrix.sylvesterHadamard_bitsEquiv_apply, abs_pow, abs_neg, abs_one, one_pow]
  rw [hent, mul_one]

theorem norm_toEuclideanLin_normalizedHadamard (n : ℕ)
    (x : EuclideanSpace ℝ (Fin (2 ^ n))) :
    ‖Matrix.toEuclideanLin (normalizedHadamard n) x‖ = ‖x‖ := by
  have hsq : ‖Matrix.toEuclideanLin (normalizedHadamard n) x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    have hmul : (Matrix.toEuclideanLin (normalizedHadamard n) x).ofLp =
        normalizedHadamard n *ᵥ x.ofLp := rfl
    rw [hmul, Matrix.dotProduct_mulVec]
    rw [show (normalizedHadamard n *ᵥ x.ofLp) ᵥ* normalizedHadamard n =
        (normalizedHadamard n)ᵀ *ᵥ (normalizedHadamard n *ᵥ x.ofLp) from
      (Matrix.mulVec_transpose _ _).symm]
    rw [normalizedHadamard_transpose, Matrix.mulVec_mulVec, normalizedHadamard_mul_self,
      Matrix.one_mulVec]
  nlinarith [norm_nonneg (Matrix.toEuclideanLin (normalizedHadamard n) x), norm_nonneg x]

/-- The `2N × N` embedding matrix `[I_N; H_N]` lifting `N`-dimensional standard Brownian motion
`W_t` to the `2N`-dimensional Forrelation Brownian motion `(W_t, H_N W_t)`. -/
def forrelationEmbedMatrix (n : ℕ) :
    Matrix (Fin (2 ^ n) ⊕ Fin (2 ^ n)) (Fin (2 ^ n)) ℝ :=
  Matrix.of fun i j ↦ Sum.elim (fun a ↦ (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ) a j)
    (fun b ↦ normalizedHadamard n b j) i

/-- The `2N × 2N` Forrelation covariance matrix `Φ = [[I_N, H_N], [H_N, I_N]]`. -/
def forrelationCovMatrix (n : ℕ) :
    Matrix (Fin (2 ^ n) ⊕ Fin (2 ^ n)) (Fin (2 ^ n) ⊕ Fin (2 ^ n)) ℝ :=
  Matrix.fromBlocks 1 (normalizedHadamard n) (normalizedHadamard n) 1

theorem forrelationEmbedMatrix_mul_transpose (n : ℕ) :
    forrelationEmbedMatrix n * (forrelationEmbedMatrix n)ᵀ = forrelationCovMatrix n := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, forrelationEmbedMatrix, Matrix.of_apply,
    forrelationCovMatrix]
  cases i with
  | inl a =>
    cases j with
    | inl b =>
      simp only [Sum.elim_inl, Matrix.fromBlocks_apply₁₁]
      change ((1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ) *
        (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ)ᵀ) a b = _
      simp
    | inr b =>
      simp only [Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₂]
      change ((1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ) * (normalizedHadamard n)ᵀ) a b = _
      rw [Matrix.one_mul, normalizedHadamard_transpose]
  | inr a =>
    cases j with
    | inl b =>
      simp only [Sum.elim_inr, Sum.elim_inl, Matrix.fromBlocks_apply₂₁]
      change (normalizedHadamard n * (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ)ᵀ) a b = _
      simp
    | inr b =>
      simp only [Sum.elim_inr, Matrix.fromBlocks_apply₂₂]
      change (normalizedHadamard n * (normalizedHadamard n)ᵀ) a b = _
      rw [normalizedHadamard_transpose, normalizedHadamard_mul_self]

theorem forrelationCovMatrix_posSemidef (n : ℕ) :
    (forrelationCovMatrix n).PosSemidef := by
  rw [← forrelationEmbedMatrix_mul_transpose, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by simp [Matrix.IsHermitian], fun x ↦ ?_⟩
  rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  rw [show x ᵥ* forrelationEmbedMatrix n = (forrelationEmbedMatrix n)ᵀ *ᵥ x from
    (Matrix.mulVec_transpose _ _).symm]
  simpa [dotProduct] using sum_nonneg fun i _ ↦ mul_self_nonneg _

theorem forrelationCovMatrix_diag (n : ℕ) (i : Fin (2 ^ n) ⊕ Fin (2 ^ n)) :
    forrelationCovMatrix n i i = 1 := by
  cases i <;> simp [forrelationCovMatrix]

theorem abs_forrelationCovMatrix_of_ne (n : ℕ) {i j : Fin (2 ^ n) ⊕ Fin (2 ^ n)} (hij : i ≠ j) :
    |forrelationCovMatrix n i j| ≤ (Real.sqrt (2 ^ n : ℝ))⁻¹ := by
  cases i with
  | inl a =>
    cases j with
    | inl b =>
      have hab : a ≠ b := fun h ↦ hij (congrArg Sum.inl h)
      simp only [forrelationCovMatrix, Matrix.fromBlocks_apply₁₁, Matrix.one_apply_ne hab, abs_zero]
      positivity
    | inr b =>
      simp only [forrelationCovMatrix, Matrix.fromBlocks_apply₁₂]
      exact (abs_normalizedHadamard_apply n a b).le
  | inr a =>
    cases j with
    | inl b =>
      simp only [forrelationCovMatrix, Matrix.fromBlocks_apply₂₁]
      exact (abs_normalizedHadamard_apply n a b).le
    | inr b =>
      have hab : a ≠ b := fun h ↦ hij (congrArg Sum.inr h)
      simp only [forrelationCovMatrix, Matrix.fromBlocks_apply₂₂, Matrix.one_apply_ne hab, abs_zero]
      positivity

/-! ### Real-valued Forrelation functional -/

/-- The real-valued Forrelation functional `φ(x, y) = (1 / 2^n) ⟨x, H_N y⟩`. -/
def forrelation {n : ℕ} (x y : EuclideanSpace ℝ (Fin (2 ^ n))) : ℝ :=
  (1 / (2 ^ n : ℝ)) * inner ℝ x (Matrix.toEuclideanLin (normalizedHadamard n) y)

theorem forrelation_eq_inner {n : ℕ} (x y : EuclideanSpace ℝ (Fin (2 ^ n))) :
    forrelation x y =
      (1 / (2 ^ n : ℝ)) * inner ℝ x (Matrix.toEuclideanLin (normalizedHadamard n) y) := by
  rfl

theorem forrelation_eq_sum {n : ℕ} (x y : EuclideanSpace ℝ (Fin (2 ^ n))) :
    forrelation x y =
      (1 / (2 ^ n : ℝ)) *
        ∑ i : Fin (2 ^ n), ∑ j : Fin (2 ^ n),
          x.ofLp i * normalizedHadamard n i j * y.ofLp j := by
  unfold forrelation
  congr 1
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  have hmul (i : Fin (2 ^ n)) :
      (Matrix.toEuclideanLin (normalizedHadamard n) y).ofLp i =
        ∑ j : Fin (2 ^ n), normalizedHadamard n i j * y.ofLp j := rfl
  simp_rw [hmul, sum_mul]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring

theorem forrelation_self_hadamard {n : ℕ} (x : EuclideanSpace ℝ (Fin (2 ^ n))) :
    forrelation x (Matrix.toEuclideanLin (normalizedHadamard n) x) =
      (1 / (2 ^ n : ℝ)) * ‖x‖ ^ 2 := by
  unfold forrelation
  congr 1
  rw [← real_inner_self_eq_norm_sq]
  have hcomp : Matrix.toEuclideanLin (normalizedHadamard n)
      (Matrix.toEuclideanLin (normalizedHadamard n) x) = x := by
    ext i
    change (normalizedHadamard n *ᵥ (normalizedHadamard n *ᵥ x.ofLp)) i = x.ofLp i
    rw [Matrix.mulVec_mulVec, normalizedHadamard_mul_self, Matrix.one_mulVec]
  rw [hcomp]

/-- The Forrelation functional evaluated on a stacked vector `z = (x, y) ∈ ℝ^{N + N}`. -/
def forrelationVec {n : ℕ} (z : EuclideanSpace ℝ (Fin (2 ^ n) ⊕ Fin (2 ^ n))) : ℝ :=
  forrelation (WithLp.toLp 2 (fun i ↦ z.ofLp (Sum.inl i)))
    (WithLp.toLp 2 (fun j ↦ z.ofLp (Sum.inr j)))

theorem forrelationVec_eq {n : ℕ} (z : EuclideanSpace ℝ (Fin (2 ^ n) ⊕ Fin (2 ^ n))) :
    forrelationVec z =
      forrelation (WithLp.toLp 2 (fun i ↦ z.ofLp (Sum.inl i)))
        (WithLp.toLp 2 (fun j ↦ z.ofLp (Sum.inr j))) := by
  rfl

theorem forrelationVec_embed {n : ℕ} (x : EuclideanSpace ℝ (Fin (2 ^ n))) :
    forrelationVec (Matrix.toEuclideanLin (forrelationEmbedMatrix n) x) =
      (1 / (2 ^ n : ℝ)) * ‖x‖ ^ 2 := by
  unfold forrelationVec
  have hx : WithLp.toLp 2 (fun i ↦ (Matrix.toEuclideanLin (forrelationEmbedMatrix n) x).ofLp
      (Sum.inl i)) = x := by
    ext i
    change ∑ j, forrelationEmbedMatrix n (Sum.inl i) j * x.ofLp j = x.ofLp i
    have hent (j : Fin (2 ^ n)) :
        forrelationEmbedMatrix n (Sum.inl i) j = if i = j then 1 else 0 := by
      simp [forrelationEmbedMatrix, Matrix.one_apply]
    simp_rw [hent]
    simp
  have hy : WithLp.toLp 2 (fun j ↦ (Matrix.toEuclideanLin (forrelationEmbedMatrix n) x).ofLp
      (Sum.inr j)) = Matrix.toEuclideanLin (normalizedHadamard n) x := by
    ext j
    rfl
  rw [hx, hy, forrelation_self_hadamard]

/-! ### Multilinear extension and its first and second derivatives -/

section Multilinear

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Multilinear extension of a function `f : (ι → Bool) → ℝ` on `EuclideanSpace ℝ ι`:
`multilinearEval f x = ∑ S, fourierCoeff f S * ∏ i ∈ S, x_i`. -/
def multilinearEval (f : (ι → Bool) → ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  ∑ S : Finset ι, fourierCoeff f S * ∏ i ∈ S, x.ofLp i

theorem multilinearEval_eq_sum (f : (ι → Bool) → ℝ) (x : EuclideanSpace ℝ ι) :
    multilinearEval f x = ∑ S : Finset ι, fourierCoeff f S * ∏ i ∈ S, x.ofLp i := by
  rfl

theorem multilinearEval_zero (f : (ι → Bool) → ℝ) :
    multilinearEval f 0 = 𝔼 b : ι → Bool, f b := by
  unfold multilinearEval
  rw [sum_eq_single ∅]
  · simp [fourierCoeff, chi]
  · intro S _ hS
    obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.2 hS
    have hprod : ∏ j ∈ S, (0 : EuclideanSpace ℝ ι).ofLp j = 0 :=
      prod_eq_zero hi rfl
    rw [hprod, mul_zero]
  · intro h; exact absurd (mem_univ _) h

theorem multilinearEval_signVec (f : (ι → Bool) → ℝ) (b : ι → Bool) :
    multilinearEval f (WithLp.toLp 2 (fun i ↦ signVal (b i))) = f b := by
  unfold multilinearEval
  have hchi (S : Finset ι) : (∏ i ∈ S, signVal (b i)) = chi ℝ S b :=
    (chi_eq_prod_signVal S b).symm
  simp_rw [hchi]
  exact sum_fourierCoeff_mul_chi f b

theorem contDiff_multilinearEval (f : (ι → Bool) → ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (multilinearEval f) := by
  unfold multilinearEval
  have hprod (S : Finset ι) : ContDiff ℝ n (fun x : EuclideanSpace ℝ ι ↦ ∏ i ∈ S, x.ofLp i) := by
    induction S using Finset.induction_on with
    | empty => simpa using contDiff_const
    | @insert a s ha ih =>
      have heq : (fun x : EuclideanSpace ℝ ι ↦ ∏ i ∈ insert a s, x.ofLp i) =
          fun x ↦ (EuclideanSpace.proj (𝕜 := ℝ) a : EuclideanSpace ℝ ι →L[ℝ] ℝ) x *
            ∏ i ∈ s, x.ofLp i := by
        funext x; exact prod_insert ha
      rw [heq]
      exact (EuclideanSpace.proj (𝕜 := ℝ) a : EuclideanSpace ℝ ι →L[ℝ] ℝ).contDiff.mul ih
  exact ContDiff.sum fun S _ ↦ ContDiff.mul contDiff_const (hprod S)

/-- First partial derivative expression of `multilinearEval f` with respect to coordinate `i`. -/
def multilinearPartial₁ (f : (ι → Bool) → ℝ) (i : ι) (x : EuclideanSpace ℝ ι) : ℝ :=
  ∑ S : Finset ι with i ∈ S, fourierCoeff f S * ∏ k ∈ S.erase i, x.ofLp k

/-- Second mixed partial derivative expression of `multilinearEval f` with respect to distinct
coordinates `i ≠ j`. -/
def multilinearPartial₂ (f : (ι → Bool) → ℝ) (i j : ι) (x : EuclideanSpace ℝ ι) : ℝ :=
  ∑ S : Finset ι with i ∈ S ∧ j ∈ S, fourierCoeff f S * ∏ k ∈ (S.erase i).erase j, x.ofLp k

theorem multilinearPartial₂_eq_sum (f : (ι → Bool) → ℝ) (i j : ι) (x : EuclideanSpace ℝ ι) :
    multilinearPartial₂ f i j x =
      ∑ S : Finset ι with i ∈ S ∧
        j ∈ S, fourierCoeff f S * ∏ k ∈ (S.erase i).erase j, x.ofLp k := by
  rfl

private lemma multilinearEval_add_smul_basisFun (f : (ι → Bool) → ℝ) (x : EuclideanSpace ℝ ι)
    (i : ι) (t : ℝ) :
    multilinearEval f (x + t • EuclideanSpace.basisFun ι ℝ i) =
      multilinearEval f x + t * multilinearPartial₁ f i x := by
  unfold multilinearEval multilinearPartial₁
  have hcoord (k : ι) :
      (x + t • EuclideanSpace.basisFun ι ℝ i).ofLp k =
        x.ofLp k + if k = i then t else 0 := by
    simp [EuclideanSpace.basisFun_apply, eq_comm]
  have hterm (S : Finset ι) :
      fourierCoeff f S * ∏ k ∈ S, (x + t • EuclideanSpace.basisFun ι ℝ i).ofLp k =
        fourierCoeff f S * (∏ k ∈ S, x.ofLp k) +
          if i ∈ S then t * (fourierCoeff f S * ∏ k ∈ S.erase i, x.ofLp k) else 0 := by
    by_cases hi : i ∈ S
    · rw [ite_eq_left hi, ← mul_prod_erase S _ hi, ← mul_prod_erase S (fun k ↦ x.ofLp k) hi]
      have herase : ∏ k ∈ S.erase i, (x + t • EuclideanSpace.basisFun ι ℝ i).ofLp k =
          ∏ k ∈ S.erase i, x.ofLp k := by
        refine prod_congr rfl fun k hk ↦ ?_
        rw [hcoord k, ite_eq_right (ne_of_mem_erase hk), add_zero]
      rw [hcoord i, ite_eq_left rfl, herase]
      ring
    · rw [ite_eq_right hi, add_zero]
      congr 1
      refine prod_congr rfl fun k hk ↦ ?_
      have hki : k ≠ i := fun h ↦ hi (h ▸ hk)
      rw [hcoord k, ite_eq_right hki, add_zero]
  simp_rw [hterm, sum_add_distrib, ← sum_filter, mul_sum]

private lemma multilinearPartial₁_add_smul_basisFun_self (f : (ι → Bool) → ℝ)
    (x : EuclideanSpace ℝ ι) (i : ι) (t : ℝ) :
    multilinearPartial₁ f i (x + t • EuclideanSpace.basisFun ι ℝ i) =
      multilinearPartial₁ f i x := by
  unfold multilinearPartial₁
  refine sum_congr rfl fun S _ ↦ ?_
  congr 1
  refine prod_congr rfl fun k hk ↦ ?_
  have hki : k ≠ i := ne_of_mem_erase hk
  simp [EuclideanSpace.basisFun_apply, hki]

private lemma multilinearPartial₁_add_smul_basisFun_ne (f : (ι → Bool) → ℝ)
    (x : EuclideanSpace ℝ ι) {i j : ι} (hij : i ≠ j) (t : ℝ) :
    multilinearPartial₁ f j (x + t • EuclideanSpace.basisFun ι ℝ i) =
      multilinearPartial₁ f j x + t * multilinearPartial₂ f i j x := by
  unfold multilinearPartial₁ multilinearPartial₂
  have hcoord (k : ι) :
      (x + t • EuclideanSpace.basisFun ι ℝ i).ofLp k =
        x.ofLp k + if k = i then t else 0 := by
    simp [EuclideanSpace.basisFun_apply, eq_comm]
  have hterm (S : Finset ι) (hS : S ∈ univ.filter fun S : Finset ι ↦ j ∈ S) :
      fourierCoeff f S * ∏ k ∈ S.erase j, (x + t • EuclideanSpace.basisFun ι ℝ i).ofLp k =
        fourierCoeff f S * (∏ k ∈ S.erase j, x.ofLp k) +
          if i ∈ S then t * (fourierCoeff f S * ∏ k ∈ (S.erase i).erase j, x.ofLp k) else 0 := by
    by_cases hi : i ∈ S
    · have hi_er : i ∈ S.erase j := mem_erase.2 ⟨hij, hi⟩
      rw [ite_eq_left hi, ← mul_prod_erase (S.erase j) _ hi_er,
        ← mul_prod_erase (S.erase j) (fun k ↦ x.ofLp k) hi_er, erase_right_comm]
      have herase : ∏ k ∈ (S.erase i).erase j, (x + t • EuclideanSpace.basisFun ι ℝ i).ofLp k =
          ∏ k ∈ (S.erase i).erase j, x.ofLp k := by
        refine prod_congr rfl fun k hk ↦ ?_
        have hki : k ≠ i := ne_of_mem_erase (mem_of_mem_erase hk)
        rw [hcoord k, ite_eq_right hki, add_zero]
      rw [hcoord i, ite_eq_left rfl, herase]
      ring
    · rw [ite_eq_right hi, add_zero]
      congr 1
      refine prod_congr rfl fun k hk ↦ ?_
      have hki : k ≠ i := fun h ↦ hi (h ▸ mem_of_mem_erase hk)
      rw [hcoord k, ite_eq_right hki, add_zero]
  rw [sum_congr rfl hterm, sum_add_distrib, ← sum_filter, mul_sum]
  congr 1
  have hfilt : ((univ.filter fun S : Finset ι ↦ j ∈ S).filter fun S : Finset ι ↦ i ∈ S) =
      univ.filter fun S : Finset ι ↦ i ∈ S ∧ j ∈ S := by
    ext S; simp [and_comm]
  rw [hfilt]

theorem fderiv_multilinearEval_basisFun (f : (ι → Bool) → ℝ) (x : EuclideanSpace ℝ ι) (i : ι) :
    fderiv ℝ (multilinearEval f) x (EuclideanSpace.basisFun ι ℝ i) =
      multilinearPartial₁ f i x := by
  have hdiff : DifferentiableAt ℝ (multilinearEval f) x :=
    ((contDiff_multilinearEval f 2).differentiable (by norm_num)).differentiableAt
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • EuclideanSpace.basisFun ι ℝ i)
      (EuclideanSpace.basisFun ι ℝ i) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.basisFun ι ℝ i) |>.const_add x
  have hcomp : HasDerivAt (fun t : ℝ ↦ multilinearEval f (x + t • EuclideanSpace.basisFun ι ℝ i))
      (fderiv ℝ (multilinearEval f) x (EuclideanSpace.basisFun ι ℝ i)) 0 := by
    have hdiff' : HasFDerivAt (multilinearEval f) (fderiv ℝ (multilinearEval f) x)
        (x + (0 : ℝ) • EuclideanSpace.basisFun ι ℝ i) := by
      rw [zero_smul, add_zero]; exact hdiff.hasFDerivAt
    exact hdiff'.comp_hasDerivAt 0 hline
  have haff : HasDerivAt (fun t : ℝ ↦ multilinearEval f (x + t • EuclideanSpace.basisFun ι ℝ i))
      (multilinearPartial₁ f i x) 0 := by
    simp_rw [multilinearEval_add_smul_basisFun]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (multilinearPartial₁ f i x)).const_add
      (multilinearEval f x)
  exact hcomp.unique haff

theorem fderiv_fderiv_multilinearEval_basisFun_self (f : (ι → Bool) → ℝ)
    (x : EuclideanSpace ℝ ι) (i : ι) :
    fderiv ℝ (fderiv ℝ (multilinearEval f)) x
        (EuclideanSpace.basisFun ι ℝ i) (EuclideanSpace.basisFun ι ℝ i) = 0 := by
  have hdiff2 : DifferentiableAt ℝ (fderiv ℝ (multilinearEval f)) x :=
    (((contDiff_succ_iff_fderiv (n := 1)).1 (contDiff_multilinearEval f 2)).2.2.differentiable
      (by norm_num)).differentiableAt
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • EuclideanSpace.basisFun ι ℝ i)
      (EuclideanSpace.basisFun ι ℝ i) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.basisFun ι ℝ i) |>.const_add x
  let ev : (EuclideanSpace ℝ ι →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun ι ℝ i)
  have hcomp : HasDerivAt
      (fun t : ℝ ↦ fderiv ℝ (multilinearEval f) (x + t • EuclideanSpace.basisFun ι ℝ i)
        (EuclideanSpace.basisFun ι ℝ i))
      (fderiv ℝ (fderiv ℝ (multilinearEval f)) x
        (EuclideanSpace.basisFun ι ℝ i) (EuclideanSpace.basisFun ι ℝ i)) 0 := by
    have hf1 : HasFDerivAt (fun y ↦ ev (fderiv ℝ (multilinearEval f) y))
        (ev.comp (fderiv ℝ (fderiv ℝ (multilinearEval f)) x))
        (x + (0 : ℝ) • EuclideanSpace.basisFun ι ℝ i) := by
      rw [zero_smul, add_zero]
      exact ev.hasFDerivAt.comp x hdiff2.hasFDerivAt
    exact hf1.comp_hasDerivAt 0 hline
  have hconst : HasDerivAt
      (fun t : ℝ ↦ fderiv ℝ (multilinearEval f) (x + t • EuclideanSpace.basisFun ι ℝ i)
        (EuclideanSpace.basisFun ι ℝ i)) 0 0 := by
    simp_rw [fderiv_multilinearEval_basisFun, multilinearPartial₁_add_smul_basisFun_self]
    exact hasDerivAt_const 0 _
  exact hcomp.unique hconst

theorem fderiv_fderiv_multilinearEval_basisFun_ne (f : (ι → Bool) → ℝ)
    (x : EuclideanSpace ℝ ι) {i j : ι} (hij : i ≠ j) :
    fderiv ℝ (fderiv ℝ (multilinearEval f)) x
        (EuclideanSpace.basisFun ι ℝ i) (EuclideanSpace.basisFun ι ℝ j) =
      multilinearPartial₂ f i j x := by
  have hdiff2 : DifferentiableAt ℝ (fderiv ℝ (multilinearEval f)) x :=
    (((contDiff_succ_iff_fderiv (n := 1)).1 (contDiff_multilinearEval f 2)).2.2.differentiable
      (by norm_num)).differentiableAt
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • EuclideanSpace.basisFun ι ℝ i)
      (EuclideanSpace.basisFun ι ℝ i) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.basisFun ι ℝ i) |>.const_add x
  let ev : (EuclideanSpace ℝ ι →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun ι ℝ j)
  have hcomp : HasDerivAt
      (fun t : ℝ ↦ fderiv ℝ (multilinearEval f) (x + t • EuclideanSpace.basisFun ι ℝ i)
        (EuclideanSpace.basisFun ι ℝ j))
      (fderiv ℝ (fderiv ℝ (multilinearEval f)) x
        (EuclideanSpace.basisFun ι ℝ i) (EuclideanSpace.basisFun ι ℝ j)) 0 := by
    have hf1 : HasFDerivAt (fun y ↦ ev (fderiv ℝ (multilinearEval f) y))
        (ev.comp (fderiv ℝ (fderiv ℝ (multilinearEval f)) x))
        (x + (0 : ℝ) • EuclideanSpace.basisFun ι ℝ i) := by
      rw [zero_smul, add_zero]
      exact ev.hasFDerivAt.comp x hdiff2.hasFDerivAt
    exact hf1.comp_hasDerivAt 0 hline
  have haff : HasDerivAt
      (fun t : ℝ ↦ fderiv ℝ (multilinearEval f) (x + t • EuclideanSpace.basisFun ι ℝ i)
        (EuclideanSpace.basisFun ι ℝ j))
      (multilinearPartial₂ f i j x) 0 := by
    simp_rw [fderiv_multilinearEval_basisFun, multilinearPartial₁_add_smul_basisFun_ne f x hij]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (multilinearPartial₂ f i j x)).const_add
      (multilinearPartial₁ f j x)
  exact hcomp.unique haff

end Multilinear

/-! ### Cube exit stopping time for continuous adapted processes -/

section CubeExit

variable {Ω ι : Type*}

/-- The closed `L∞`-cube `[-r, r]^ι ⊆ EuclideanSpace ℝ ι`. -/
def closedCube (ι : Type*) (r : ℝ) : Set (EuclideanSpace ℝ ι) :=
  {x | ∀ i : ι, |x.ofLp i| ≤ r}

theorem mem_closedCube_iff {ι : Type*} {r : ℝ} {x : EuclideanSpace ℝ ι} :
    x ∈ closedCube ι r ↔ ∀ i : ι, |x.ofLp i| ≤ r := by
  rfl

/-- Exit region `{x | ∃ i, r ≤ |x_i|}` (complement of the open `L∞`-cube `(-r, r)^ι`). -/
def cubeExitSet (ι : Type*) (r : ℝ) : Set (EuclideanSpace ℝ ι) :=
  {x | ∃ i : ι, r ≤ |x.ofLp i|}

/-- Capped cube exit time `τ = min(T, inf {t ≥ 0 : ∃ i, |B_t^i| ≥ r})`. -/
def cubeExitTime (B : ℝ≥0 → Ω → EuclideanSpace ℝ ι) (T : ℝ≥0) (r : ℝ) (ω : Ω) : WithTop ℝ≥0 :=
  min (T : WithTop ℝ≥0) (hittingAfter B (cubeExitSet ι r) 0 ω)

theorem cubeExitTime_le (B : ℝ≥0 → Ω → EuclideanSpace ℝ ι) (T : ℝ≥0) (r : ℝ) (ω : Ω) :
    cubeExitTime B T r ω ≤ T := by
  exact min_le_left _ _

theorem isClosed_cubeExitSet (ι : Type*) [Finite ι] (r : ℝ) :
    IsClosed (cubeExitSet ι r) := by
  have : Fintype ι := Fintype.ofFinite ι
  have heq : cubeExitSet ι r = ⋃ i : ι, {x : EuclideanSpace ℝ ι | r ≤ |x.ofLp i|} := by
    ext x; simp [cubeExitSet]
  rw [heq]
  exact isClosed_iUnion_of_finite fun i ↦
    isClosed_le continuous_const (continuous_abs.comp (EuclideanSpace.proj i).continuous)

variable [MeasurableSpace Ω] [Finite ι]

omit [MeasurableSpace Ω] in
theorem hittingAfter_cubeExitSet_le_iff {B : ℝ≥0 → Ω → EuclideanSpace ℝ ι}
    (hcont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ B t ω)) (r : ℝ) (t : ℝ≥0) (ω : Ω) :
    hittingAfter B (cubeExitSet ι r) 0 ω ≤ (t : WithTop ℝ≥0) ↔
      ∃ s : ℝ≥0, s ≤ t ∧ B s ω ∈ cubeExitSet ι r := by
  constructor
  · intro hle
    have hne : ∃ s, (0 : ℝ≥0) ≤ s ∧ B s ω ∈ cubeExitSet ι r := by
      by_contra hno
      have htop : hittingAfter B (cubeExitSet ι r) 0 ω = ⊤ := by
        rw [hittingAfter, ite_eq_right hno]
      rw [htop] at hle
      exact (WithTop.coe_lt_top t).not_ge hle
    have hmem_closed : IsClosed {s : ℝ≥0 | B s ω ∈ cubeExitSet ι r} :=
      (isClosed_cubeExitSet ι r).preimage (hcont ω)
    set S : Set ℝ≥0 := {s : ℝ≥0 | 0 ≤ s ∧ B s ω ∈ cubeExitSet ι r}
    have hS_ne : S.Nonempty := hne
    have hS_closed : IsClosed S := by
      have : S = {s : ℝ≥0 | B s ω ∈ cubeExitSet ι r} := by ext s; simp [S]
      rw [this]; exact hmem_closed
    have hinf_mem : sInf S ∈ S := hS_closed.csInf_mem hS_ne ⟨0, fun _ _ ↦ zero_le⟩
    have hval : hittingAfter B (cubeExitSet ι r) 0 ω = ((sInf S : ℝ≥0) : WithTop ℝ≥0) := by
      rw [hittingAfter, ite_eq_left hne]
    rw [hval, WithTop.coe_le_coe] at hle
    exact ⟨sInf S, hle, hinf_mem.2⟩
  · rintro ⟨s, hst, hs⟩
    have hne : ∃ u, (0 : ℝ≥0) ≤ u ∧ B u ω ∈ cubeExitSet ι r := ⟨s, zero_le, hs⟩
    have hval : hittingAfter B (cubeExitSet ι r) 0 ω =
        ((sInf {u : ℝ≥0 | 0 ≤ u ∧ B u ω ∈ cubeExitSet ι r} : ℝ≥0) : WithTop ℝ≥0) := by
      rw [hittingAfter, ite_eq_left hne]
    rw [hval, WithTop.coe_le_coe]
    have hbdd : BddBelow {u : ℝ≥0 | 0 ≤ u ∧ B u ω ∈ cubeExitSet ι r} :=
      ⟨0, fun _ _ ↦ zero_le⟩
    exact (csInf_le hbdd ⟨zero_le, hs⟩).trans hst

theorem isStoppingTime_cubeExitTime {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ ι} (hadapt : Adapted ℱ B)
    (hcont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ B t ω)) (T : ℝ≥0) (r : ℝ) :
    IsStoppingTime ℱ (cubeExitTime B T r) := by
  have : Fintype ι := Fintype.ofFinite ι
  intro t
  by_cases hTt : T ≤ t
  · have huniv : {ω | cubeExitTime B T r ω ≤ (t : WithTop ℝ≥0)} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact (cubeExitTime_le B T r ω).trans (WithTop.coe_le_coe.2 hTt)
    rw [huniv]
    exact MeasurableSet.univ
  · have hset : {ω | cubeExitTime B T r ω ≤ (t : WithTop ℝ≥0)} =
        {ω | ∃ s : ℝ≥0, s ≤ t ∧ B s ω ∈ cubeExitSet ι r} := by
      ext ω
      simp only [Set.mem_ofPred_eq, cubeExitTime, min_le_iff, WithTop.coe_le_coe, hTt, false_or]
      exact hittingAfter_cubeExitSet_le_iff hcont r t ω
    rw [hset]
    let Q : Type := {q : ℚ // 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ (t : ℝ)} ⊕ Unit
    let qval : Q → ℝ≥0 := Sum.elim (fun q ↦ ⟨(q.1 : ℝ), q.2.1⟩) (fun _ ↦ t)
    have hqval_le (q : Q) : qval q ≤ t := by
      cases q with
      | inl q => exact_mod_cast q.2.2
      | inr _ => exact le_rfl
    have heq : {ω | ∃ s : ℝ≥0, s ≤ t ∧ B s ω ∈ cubeExitSet ι r} =
        ⋃ i : ι, ⋂ k : ℕ, ⋃ q : Q,
          {ω | r - (1 : ℝ) / ((k : ℝ) + 1) < |(B (qval q) ω).ofLp i|} := by
      ext ω
      simp only [Set.mem_ofPred_eq, cubeExitSet, Set.mem_iUnion, Set.mem_iInter]
      constructor
      · rintro ⟨s, hst, i, hri⟩
        refine ⟨i, fun k ↦ ?_⟩
        have hε : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        have hcf : ContinuousAt (fun u : ℝ≥0 ↦ |(B u ω).ofLp i|) s :=
          (continuous_abs.comp ((EuclideanSpace.proj i).continuous.comp (hcont ω))).continuousAt
        rw [Metric.continuousAt_iff] at hcf
        obtain ⟨δ, hδ, hball⟩ := hcf (1 / ((k : ℝ) + 1)) hε
        by_cases ht0 : t = 0
        · have hs0 : s = 0 := le_antisymm (hst.trans ht0.le) zero_le
          refine ⟨Sum.inr (), ?_⟩
          have hq : qval (Sum.inr ()) = s := by
            change t = s; rw [ht0, hs0]
          rw [hq]
          linarith
        · have htpos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht0)
          have ha_lt : max (0 : ℝ) ((s : ℝ) - δ / 2) < min (t : ℝ) ((s : ℝ) + δ / 2) := by
            have hsle : (s : ℝ) ≤ (t : ℝ) := hst
            have hsnn : (0 : ℝ) ≤ (s : ℝ) := s.2
            simp only [lt_min_iff, max_lt_iff]
            exact ⟨⟨htpos, by linarith⟩, ⟨by linarith, by linarith⟩⟩
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn ha_lt
          have hqnn : 0 ≤ (q : ℝ) := (le_max_left _ _).trans hq1.le
          have hqle : (q : ℝ) ≤ (t : ℝ) := hq2.le.trans (min_le_left _ _)
          refine ⟨Sum.inl ⟨q, hqnn, hqle⟩, ?_⟩
          have hdist : dist (qval (Sum.inl ⟨q, hqnn, hqle⟩)) s < δ := by
            change |(q : ℝ) - (s : ℝ)| < δ
            have h1 : (s : ℝ) - δ / 2 < (q : ℝ) := (le_max_right _ _).trans_lt hq1
            have h2 : (q : ℝ) < (s : ℝ) + δ / 2 := hq2.trans_le (min_le_right _ _)
            rw [abs_lt]
            constructor <;> linarith
          have hclose := hball hdist
          rw [Real.dist_eq, abs_lt] at hclose
          linarith
      · rintro ⟨i, hall⟩
        have hcomp : IsCompact (Set.Icc (0 : ℝ≥0) t) := isCompact_Icc
        have hne_Icc : (Set.Icc (0 : ℝ≥0) t).Nonempty := ⟨0, Set.left_mem_Icc.2 zero_le⟩
        have hcf : ContinuousOn (fun u : ℝ≥0 ↦ |(B u ω).ofLp i|) (Set.Icc 0 t) :=
          (continuous_abs.comp ((EuclideanSpace.proj i).continuous.comp (hcont ω))).continuousOn
        obtain ⟨s, hsIcc, hsmax⟩ := hcomp.exists_isMaxOn hne_Icc hcf
        refine ⟨s, hsIcc.2, i, ?_⟩
        by_contra hlt
        push Not at hlt
        have hgap : 0 < r - |(B s ω).ofLp i| := sub_pos.2 hlt
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hgap
        obtain ⟨q, hq⟩ := hall k
        have hqIcc : qval q ∈ Set.Icc (0 : ℝ≥0) t := ⟨zero_le, hqval_le q⟩
        have hle_max : |(B (qval q) ω).ofLp i| ≤ |(B s ω).ofLp i| := hsmax hqIcc
        linarith
    rw [heq]
    refine MeasurableSet.iUnion fun i ↦ MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun q ↦ ?_
    have hm : Measurable[ℱ t] (B (qval q)) :=
      (hadapt (qval q)).mono (ℱ.mono (hqval_le q)) le_rfl
    have hm_coord : Measurable[ℱ t] (fun ω ↦ |(B (qval q) ω).ofLp i|) :=
      (continuous_abs.comp (EuclideanSpace.proj i).continuous).measurable.comp hm
    exact measurableSet_lt measurable_const hm_coord

omit [MeasurableSpace Ω] in
theorem abs_coord_le_of_le_cubeExitTime {B : ℝ≥0 → Ω → EuclideanSpace ℝ ι}
    (hcont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ B t ω)) (h0 : ∀ ω, B 0 ω = 0)
    {T : ℝ≥0} {r : ℝ} (hr : 0 ≤ r) {ω : Ω} {t : ℝ≥0}
    (ht : (t : WithTop ℝ≥0) ≤ cubeExitTime B T r ω) (i : ι) :
    |(B t ω).ofLp i| ≤ r := by
  have : Fintype ι := Fintype.ofFinite ι
  by_cases ht0 : t = 0
  · subst ht0; simp [h0 ω, hr]
  · by_contra hgt
    push Not at hgt
    have hcf : ContinuousAt (fun u : ℝ≥0 ↦ |(B u ω).ofLp i|) t :=
      (continuous_abs.comp ((EuclideanSpace.proj i).continuous.comp (hcont ω))).continuousAt
    rw [Metric.continuousAt_iff] at hcf
    obtain ⟨δ, hδ, hball⟩ := hcf (|(B t ω).ofLp i| - r) (sub_pos.2 hgt)
    have htpos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht0)
    let sR : ℝ := max 0 ((t : ℝ) - min ((t : ℝ) / 2) (δ / 2))
    have hs_nn : 0 ≤ sR := le_max_left _ _
    let s : ℝ≥0 := ⟨sR, hs_nn⟩
    have hs_lt : s < t := by
      change sR < (t : ℝ)
      have hmin_pos : 0 < min ((t : ℝ) / 2) (δ / 2) := lt_min (half_pos htpos) (half_pos hδ)
      exact max_lt htpos (by linarith)
    have hdist : dist s t < δ := by
      change |sR - (t : ℝ)| < δ
      have hge : (t : ℝ) - min ((t : ℝ) / 2) (δ / 2) ≤ sR := le_max_right _ _
      have hle : sR ≤ (t : ℝ) := hs_lt.le
      have hmin_le : min ((t : ℝ) / 2) (δ / 2) ≤ δ / 2 := min_le_right _ _
      rw [abs_lt]
      constructor <;> linarith
    have hclose := hball hdist
    rw [Real.dist_eq, abs_lt] at hclose
    have hs_ge : r ≤ |(B s ω).ofLp i| := by linarith
    have hhit : hittingAfter B (cubeExitSet ι r) 0 ω ≤ (s : WithTop ℝ≥0) :=
      (hittingAfter_cubeExitSet_le_iff hcont r s ω).2 ⟨s, le_rfl, ⟨i, hs_ge⟩⟩
    have hle_s : (t : WithTop ℝ≥0) ≤ (s : WithTop ℝ≥0) :=
      ht.trans ((min_le_right _ _).trans hhit)
    exact not_lt_of_ge (WithTop.coe_le_coe.1 hle_s) hs_lt

omit [MeasurableSpace Ω] in
theorem cubeExitTime_le_iff_of_lt {B : ℝ≥0 → Ω → EuclideanSpace ℝ ι}
    (hcont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ B t ω)) {T t : ℝ≥0} (htT : t < T) (r : ℝ) (ω : Ω) :
    cubeExitTime B T r ω ≤ (t : WithTop ℝ≥0) ↔
      ∃ s : ℝ≥0, s ≤ t ∧ ∃ i : ι, r ≤ |(B s ω).ofLp i| := by
  have hnt : ¬ T ≤ t := not_le.2 htT
  simp only [cubeExitTime, min_le_iff, WithTop.coe_le_coe, hnt, false_or]
  exact hittingAfter_cubeExitSet_le_iff hcont r t ω

omit [MeasurableSpace Ω] in
theorem stoppedValue_cubeExitTime_mem_closedCube {B : ℝ≥0 → Ω → EuclideanSpace ℝ ι}
    (hcont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ B t ω)) (h0 : ∀ ω, B 0 ω = 0)
    {T : ℝ≥0} {r : ℝ} (hr : 0 ≤ r) (ω : Ω) :
    stoppedValue B (cubeExitTime B T r) ω ∈ closedCube ι r := by
  rw [mem_closedCube_iff]
  intro i
  have hne : cubeExitTime B T r ω ≠ ⊤ :=
    ne_top_of_le_ne_top (WithTop.coe_ne_top (a := T)) (cubeExitTime_le B T r ω)
  cases hτ : cubeExitTime B T r ω with
  | top => exact absurd hτ hne
  | coe t =>
    have ht : (t : WithTop ℝ≥0) ≤ cubeExitTime B T r ω := hτ ▸ le_rfl
    have huntop : (cubeExitTime B T r ω).untopA = t := by
      rw [hτ]; rfl
    change |(B (cubeExitTime B T r ω).untopA ω).ofLp i| ≤ r
    rw [huntop]
    exact abs_coord_le_of_le_cubeExitTime hcont h0 hr ht i

omit [MeasurableSpace Ω] in
theorem cubeExitTime_eq_cap_of_not_exists {B : ℝ≥0 → Ω → EuclideanSpace ℝ ι}
    (hcont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ B t ω)) {T : ℝ≥0} {r : ℝ} {ω : Ω}
    (hno : ¬ ∃ s : ℝ≥0, s ≤ T ∧ ∃ i : ι, r ≤ |(B s ω).ofLp i|) :
    cubeExitTime B T r ω = (T : WithTop ℝ≥0) := by
  have hnot : ¬ hittingAfter B (cubeExitSet ι r) 0 ω ≤ (T : WithTop ℝ≥0) := by
    rwa [hittingAfter_cubeExitSet_le_iff hcont r T ω]
  exact min_eq_left (le_of_not_ge hnot)

end CubeExit

theorem norm_le_of_le_cubeExitTime {Ω ι : Type*} [Fintype ι]
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ ι}
    (hcont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ B t ω)) (h0 : ∀ ω, B 0 ω = 0)
    {T : ℝ≥0} {r : ℝ} (hr : 0 ≤ r) {ω : Ω} {t : ℝ≥0}
    (ht : (t : WithTop ℝ≥0) ≤ cubeExitTime B T r ω) :
    ‖B t ω‖ ≤ Real.sqrt (Fintype.card ι : ℝ) * r := by
  have hsq : ‖B t ω‖ ^ 2 ≤ (Real.sqrt (Fintype.card ι : ℝ) * r) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc ∑ i : ι, ‖(B t ω).ofLp i‖ ^ 2
        ≤ ∑ _i : ι, r ^ 2 := by
          refine sum_le_sum fun i _ ↦ ?_
          rw [Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _)
            (abs_coord_le_of_le_cubeExitTime hcont h0 hr ht i) 2
      _ = (Fintype.card ι : ℝ) * r ^ 2 := by simp [nsmul_eq_mul]
  nlinarith [norm_nonneg (B t ω),
    mul_nonneg (Real.sqrt_nonneg (Fintype.card ι : ℝ)) hr]

end Papers.toc_v018a017
