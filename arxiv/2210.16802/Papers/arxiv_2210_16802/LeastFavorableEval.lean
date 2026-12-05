module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shenglun Yi, Mattia Zorzi, "Robust
   fixed-lag smoothing under model perturbations", arXiv:2210.16802v1,
   https://arxiv.org/abs/2210.16802. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2210_16802.LeastFavorable
public import Papers.arxiv_2210_16802.Model
public import TauCeti.Probability.Moments.Covariance

import Mathlib.Probability.Independence.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Sum

/-!
# Arbitrary Fixed-Lag Smoother Evaluation, Lyapunov Covariance, and REM Noise Covariance

This module formalizes the second half of Section 5 (`Final-FI-D-21-01970.tex:847-877`) and
the Section 7 least-favorable noise covariance and robust EM Q-function
structure (`Final-FI-D-21-01970.tex:992, 1005-1022`) of Shenglun Yi and Mattia Zorzi, *Robust
fixed-lag smoothing under model perturbations* (`arXiv:2210.16802v1`), proved under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2210_16802.stackGains`, `arbitrarySmootherTraj`,
  `arbitrarySmoother_block_telescoping`, `arbitrarySmoother_telescoping`: exact augmented
  state representation of an arbitrary fixed-lag smoother.
* `Papers.arxiv_2210_16802.lfClosedLoopA`, `lfClosedLoopB`,
  `arbitrarySmoother_closedLoop_error`: closed-loop joint error recursion
  $\zeta_{t+1} = (\bar A_t - [\tilde G'_t; 0]\bar C_t)\zeta_t +
  (\bar B_t - [\tilde G'_t; 0]\bar D_t)\epsilon_t$.
* `Papers.arxiv_2210_16802.lfLyapunovInit`, `lfLyapunovCov`, `lfErrorBlockCov`,
  `lfSmoothingErrorCov`, `hasLaw_jointError_init`, `hasLaw_jointError_step`,
  `hasLaw_jointError`, `hasLaw_jointError_le`, `hasLaw_smoothingError`,
  `mean_smoothingError_eq_zero`, `covMatrix_smoothingError`: probabilistic Lyapunov theorem
  proving that the smoothing error $e'_{t-L+1}$ is zero-mean Gaussian with covariance
  $\bar\Pi_{t+1} = \tilde H \tilde\Pi_{t+1} \tilde H^\top$.
* `Papers.arxiv_2210_16802.lfDrivingNoiseCov`, `lfDrivingNoiseCov_eq_selector`,
  `posDef_lfDrivingNoiseCov`, `posDef_mul_lfDrivingNoiseCov_mul_transpose`,
  `hasLaw_lfDrivingNoise`, `mean_lfDrivingNoise_eq_zero`, `covMatrix_lfDrivingNoise`,
  `remQFunction`, `quadratic_residual_eq_trace_moments`, `integral_quadratic_residual`,
  `remQFunction_eq_integral_residuals`, `remQFunction_eq_integral_logPDF`: Section 7
  least-favorable noise covariance
  $\tilde R_t = \tilde S_t \Pi_t^{(2,2)} \tilde S_t^\top + L_t L_t^\top$, positive definiteness,
  and REM Q-function moment, residual, and expected log-density identities.
* `Papers.arxiv_2210_16802.LfHorizonSpace`, `lfHorizonMeasure`, `lfHorizonMeasure_def`,
  `instIsProbabilityMeasureLfHorizonMeasure`,
  `hasLaw_lfHorizon_smoothingError_and_drivingNoise`, `hasLaw_lfHorizon_rfls`: canonical
  finite-horizon product probability measure
  $\mathcal{N}(\hat\xi_0, \tilde V_0) \otimes \prod_{t=0}^N \mathcal{N}(0, I)$
  and unconditional end-to-end Gaussian trajectory law (general and specialized to Algorithm 1/3).

## Source correspondence

* Arbitrary fixed-lag smoother and Lyapunov recursion (`Final-FI-D-21-01970.tex:847-876`):
  `stackGains`, `arbitrarySmootherTraj`, `arbitrarySmoother_telescoping`,
  `arbitrarySmoother_closedLoop_error`, `lfLyapunovInit`, `lfLyapunovCov`,
  `lfSmoothingErrorCov`, `hasLaw_jointError`, `hasLaw_jointError_le`,
  `hasLaw_smoothingError`, `mean_smoothingError_eq_zero`, `covMatrix_smoothingError`,
  `LfHorizonSpace`, `lfHorizonMeasure`, `hasLaw_lfHorizon_smoothingError_and_drivingNoise`,
  `hasLaw_lfHorizon_rfls`.
* Least-favorable noise covariance and REM Q-function (`\label{T_R}`,
  `Final-FI-D-21-01970.tex:992, 1005-1022`): `lfDrivingNoiseCov`, `posDef_lfDrivingNoiseCov`,
  `posDef_mul_lfDrivingNoiseCov_mul_transpose`, `hasLaw_lfDrivingNoise`, `covMatrix_lfDrivingNoise`,
  `remQFunction`, `quadratic_residual_eq_trace_moments`, `integral_quadratic_residual`,
  `remQFunction_eq_integral_residuals`, `remQFunction_eq_integral_logPDF`.

## Formalization notes

In Section 7 (`Final-FI-D-21-01970.tex:1006`), the selector multiplying $\Pi_t$
is printed as $[0\ I_n]$, whereas $\Pi_t$ is $2(L+1)n \times 2(L+1)n$ and $\tilde S_t$ has
$(L+1)n$ columns; the dimensionally matching selector is $[0\ I_{(L+1)n}]$, extracting the
$(2, 2)$ block `PiMat.submatrix Sum.inr Sum.inr`. This is a subscript typography slip rather
than a mathematical failure, and `lfDrivingNoiseCov` uses the exact $(2, 2)$ block selector.
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2210_16802

/-! ### Private Matrix and Gaussian Helpers -/

private lemma posSemidef_mul_transpose_self {ι κ : Type*} [Fintype κ]
    (A : Matrix ι κ ℝ) : (A * Aᵀ).PosSemidef := by
  classical
  simpa [Matrix.mul_one] using (Matrix.PosSemidef.one (n := κ)).mul_mul_conjTranspose_same A

private lemma posDef_mul_mul_transpose_of_posDef_BBt {ι κ : Type*} [Finite ι] [Fintype κ]
    {A : Matrix κ κ ℝ} {B : Matrix ι κ ℝ} (hA : A.PosDef) (hBB : (B * Bᵀ).PosDef) :
    (B * A * Bᵀ).PosDef := by
  let _ := Fintype.ofFinite ι
  have hinj : Function.Injective fun v : ι → ℝ ↦ v ᵥ* B := fun u v huv ↦ by
    by_contra hne
    have h0 : (u - v) ᵥ* B = 0 := by rw [Matrix.sub_vecMul]; exact sub_eq_zero.mpr huv
    have hdot : star (u - v) ⬝ᵥ (B * Bᵀ) *ᵥ (u - v) = ((u - v) ᵥ* B) ⬝ᵥ ((u - v) ᵥ* B) := by
      rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
    have hpos := hBB.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
    rw [hdot, h0, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.mul_mul_conjTranspose_same hinj

private lemma fromRows_one_mul_mul_transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℝ) :
    Matrix.fromRows (1 : Matrix ι ι ℝ) 1 * V * (Matrix.fromRows (1 : Matrix ι ι ℝ) 1)ᵀ =
      Matrix.fromBlocks V V V V := by
  have htr : (Matrix.fromRows (1 : Matrix ι ι ℝ) (1 : Matrix ι ι ℝ))ᵀ = Matrix.fromCols 1 1 := by
    ext i j; cases j <;> simp [Matrix.one_apply, eq_comm]
  rw [htr, Matrix.fromRows_mul, Matrix.one_mul, Matrix.fromRows_mul_fromCols, Matrix.mul_one]

private lemma hasLaw_toEuclideanLin_multivariateGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ι ν : Type*} [Fintype ι] [Fintype ν] [DecidableEq ι] [DecidableEq ν]
    (A : Matrix ν ι ℝ) (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (X : Ω → EuclideanSpace ℝ ι) (hX : HasLaw X (multivariateGaussian m S) P) :
    HasLaw (fun ω ↦ A.toEuclideanLin (X ω))
      (multivariateGaussian (A.toEuclideanLin m) (A * S * Aᵀ)) P := by
  have hL : HasLaw (fun x : EuclideanSpace ℝ ι ↦ A.toEuclideanLin x + 0)
      (multivariateGaussian (A.toEuclideanLin m + 0) (A * S * Aᵀ))
      (multivariateGaussian m S) := by
    rw [← TauCeti.Probability.map_affine_multivariateGaussian m hS A 0]
    exact ProbabilityTheory.hasLaw_map
      ((A.toEuclideanLin.continuous_of_finiteDimensional.measurable).add_const 0).aemeasurable
  simpa only [add_zero] using hL.fun_comp hX

private lemma hasLaw_linear_sum_indep_multivariateGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq ν]
    (A : Matrix ν ι ℝ) (B : Matrix ν κ ℝ)
    (m₁ : EuclideanSpace ℝ ι) (m₂ : EuclideanSpace ℝ κ)
    {S₁ : Matrix ι ι ℝ} {S₂ : Matrix κ κ ℝ} (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef)
    (X : Ω → EuclideanSpace ℝ ι) (Y : Ω → EuclideanSpace ℝ κ)
    (hX : HasLaw X (multivariateGaussian m₁ S₁) P)
    (hY : HasLaw Y (multivariateGaussian m₂ S₂) P) (hInd : IndepFun X Y P) :
    HasLaw (fun ω ↦ A.toEuclideanLin (X ω) + B.toEuclideanLin (Y ω))
      (multivariateGaussian (A.toEuclideanLin m₁ + B.toEuclideanLin m₂)
        (A * S₁ * Aᵀ + B * S₂ * Bᵀ)) P := by
  have hAX := hasLaw_toEuclideanLin_multivariateGaussian A m₁ hS₁ X hX
  have hBY := hasLaw_toEuclideanLin_multivariateGaussian B m₂ hS₂ Y hY
  have hIndLin := hInd.comp A.toEuclideanLin.continuous_of_finiteDimensional.measurable
    B.toEuclideanLin.continuous_of_finiteDimensional.measurable
  have hconv := TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian
    (A.toEuclideanLin m₁) (B.toEuclideanLin m₂)
    (hS₁.mul_mul_conjTranspose_same A) (hS₂.mul_mul_conjTranspose_same B)
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial] at hconv
  have hsum := hIndLin.hasLaw_add hAX hBY
  rwa [hconv] at hsum

/-! ### 1. Arbitrary Fixed-Lag Smoother Representation and Closed-Loop Error Recursion -/

/-- Stack `L + 1` block gains `G'_t^0, ..., G'_t^L ∈ ℝ^{n × m}` into the augmented gain matrix
`G̃'_t ∈ ℝ^{(L+1)n × m}` (Section 5, `Final-FI-D-21-01970.tex:853`). -/
def stackGains {L n m : ℕ} (Gblock : Fin (L + 1) → Matrix (Fin n) (Fin m) ℝ) :
    Matrix (AugIdx L n) (Fin m) ℝ :=
  fun p i ↦ Gblock p.1 p.2 i

/-- Defining equation for `stackGains`. -/
theorem stackGains_def {L n m : ℕ} (Gblock : Fin (L + 1) → Matrix (Fin n) (Fin m) ℝ) :
    stackGains Gblock = fun p i ↦ Gblock p.1 p.2 i := by rfl

/-- Entrywise evaluation of `stackGains`. -/
@[simp]
theorem stackGains_apply {L n m : ℕ} (Gblock : Fin (L + 1) → Matrix (Fin n) (Fin m) ℝ)
    (j : Fin (L + 1)) (a : Fin n) (i : Fin m) :
    stackGains Gblock (j, a) i = Gblock j a i := by rfl

/-- Blockwise action of `stackGains Gblock` on a vector `u ∈ ℝ^m`. -/
theorem blockVec_stackGains_mulVec {L n m : ℕ}
    (Gblock : Fin (L + 1) → Matrix (Fin n) (Fin m) ℝ) (u : Fin m → ℝ) (j : Fin (L + 1)) :
    blockVec (stackGains Gblock *ᵥ u) j = Gblock j *ᵥ u := by
  ext a
  simp [blockVec_apply, Matrix.mulVec, dotProduct]

/-- Augmented state recursion `ξ̂'_{t+1} = Ã ξ̂'_t + G̃'_t (y_t - C̃ ξ̂'_t)` for an arbitrary
fixed-lag smoother (`Final-FI-D-21-01970.tex:852`). -/
noncomputable def arbitrarySmootherTraj {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (G' : ℕ → Matrix (AugIdx L n) (Fin m) ℝ)
    (ξHat₀ : EuclideanSpace ℝ (AugIdx L n))
    (y : ℕ → EuclideanSpace ℝ (Fin m)) :
    ℕ → EuclideanSpace ℝ (AugIdx L n)
  | 0 => ξHat₀
  | t + 1 =>
    let ξPrev := arbitrarySmootherTraj M L G' ξHat₀ y t
    (augA L M.A).toEuclideanLin ξPrev +
      (G' t).toEuclideanLin (y t - (augC L M.C).toEuclideanLin ξPrev)

/-- Initial value of `arbitrarySmootherTraj`. -/
@[simp]
theorem arbitrarySmootherTraj_zero {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (G' : ℕ → Matrix (AugIdx L n) (Fin m) ℝ)
    (ξHat₀ : EuclideanSpace ℝ (AugIdx L n))
    (y : ℕ → EuclideanSpace ℝ (Fin m)) :
    arbitrarySmootherTraj M L G' ξHat₀ y 0 = ξHat₀ := by rfl

/-- Step equation of `arbitrarySmootherTraj`. -/
@[simp]
theorem arbitrarySmootherTraj_succ {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (G' : ℕ → Matrix (AugIdx L n) (Fin m) ℝ)
    (ξHat₀ : EuclideanSpace ℝ (AugIdx L n))
    (y : ℕ → EuclideanSpace ℝ (Fin m)) (t : ℕ) :
    arbitrarySmootherTraj M L G' ξHat₀ y (t + 1) =
      (augA L M.A).toEuclideanLin (arbitrarySmootherTraj M L G' ξHat₀ y t) +
        (G' t).toEuclideanLin
          (y t - (augC L M.C).toEuclideanLin (arbitrarySmootherTraj M L G' ξHat₀ y t)) := by rfl

/-- Exact telescoping representation of an arbitrary fixed-lag smoother
(`Final-FI-D-21-01970.tex:849-853`):
for every `s ≥ 0` and `r ≤ L`, block `r` of `ξ̂'_{s + r}` equals
`x̂'_s + ∑_{i=0}^{r-1} G'_{s+i}^{i+1} (y_{s+i} - C x̂'_{s+i})`. -/
theorem arbitrarySmoother_block_telescoping {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (Gblock : ℕ → Fin (L + 1) → Matrix (Fin n) (Fin m) ℝ)
    (ξHat₀ : EuclideanSpace ℝ (AugIdx L n))
    (y : ℕ → EuclideanSpace ℝ (Fin m)) (s : ℕ) :
    ∀ (r : ℕ) (hr : r ≤ L),
      let ξHat := arbitrarySmootherTraj M L (fun t ↦ stackGains (Gblock t)) ξHat₀ y
      let xHat := fun t ↦ blockVec (ξHat t).ofLp 0
      blockVec (ξHat (s + r)).ofLp ⟨r, Nat.lt_succ_of_le hr⟩ =
        xHat s +
          ∑ i ∈ Finset.range r,
            if hi : i < r then
              Gblock (s + i) ⟨i + 1, by omega⟩ *ᵥ ((y (s + i)).ofLp - M.C *ᵥ xHat (s + i))
            else 0 := by
  intro r
  induction r with
  | zero => intro _; simp
  | succ r ih =>
    intro hr
    have hr_le : r ≤ L := Nat.le_of_succ_le hr
    have hprev := ih hr_le
    dsimp only at hprev ⊢
    set ξHat := arbitrarySmootherTraj M L (fun t ↦ stackGains (Gblock t)) ξHat₀ y
    have hstep_vec : (ξHat (s + r + 1)).ofLp =
        augA L M.A *ᵥ (ξHat (s + r)).ofLp +
          stackGains (Gblock (s + r)) *ᵥ
            ((y (s + r)).ofLp - augC L M.C *ᵥ (ξHat (s + r)).ofLp) := by
      change (arbitrarySmootherTraj M L (fun t ↦ stackGains (Gblock t)) ξHat₀ y (s + r + 1)).ofLp =
        _
      rw [arbitrarySmootherTraj_succ]; rfl
    have hC_eq : augC L M.C *ᵥ (ξHat (s + r)).ofLp =
        M.C *ᵥ blockVec (ξHat (s + r)).ofLp 0 := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, augC_apply, blockVec_apply]
      rw [Finset.sum_eq_single (0 : Fin (L + 1))]
      · simp
      · intro k _ hk; have hk0 : k.val ≠ 0 := fun h ↦ hk (Fin.ext h); simp [hk0]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hblock : blockVec (ξHat (s + (r + 1))).ofLp ⟨r + 1, Nat.lt_succ_of_le hr⟩ =
        blockVec (ξHat (s + r)).ofLp ⟨r, Nat.lt_succ_of_le hr_le⟩ +
          Gblock (s + r) ⟨r + 1, Nat.lt_succ_of_le hr⟩ *ᵥ
            ((y (s + r)).ofLp - M.C *ᵥ blockVec (ξHat (s + r)).ofLp 0) := by
      rw [← Nat.add_assoc, show (⟨r + 1, Nat.lt_succ_of_le hr⟩ : Fin (L + 1)) =
        (⟨r, hr⟩ : Fin L).succ from rfl]
      ext a
      rw [blockVec_apply, hstep_vec, hC_eq, Pi.add_apply, Pi.add_apply]
      have hA := congrFun (blockVec_augA_mulVec_succ L M.A (ξHat (s + r)).ofLp ⟨r, hr⟩) a
      have hG := congrFun (blockVec_stackGains_mulVec (Gblock (s + r))
        ((y (s + r)).ofLp - M.C *ᵥ blockVec (ξHat (s + r)).ofLp 0) (⟨r, hr⟩ : Fin L).succ) a
      rw [← blockVec_apply (augA L M.A *ᵥ (ξHat (s + r)).ofLp) _ a, hA,
        show (⟨r, hr⟩ : Fin L).castSucc = (⟨r, Nat.lt_succ_of_le hr_le⟩ : Fin (L + 1)) from rfl,
        ← blockVec_apply (stackGains (Gblock (s + r)) *ᵥ _) _ a, hG]
    rw [hblock, hprev, Finset.sum_range_succ, add_assoc]
    congr 1
    have hsum : (∑ i ∈ Finset.range r, if hi : i < r then Gblock (s + i) ⟨i + 1, by omega⟩ *ᵥ
          ((y (s + i)).ofLp - M.C *ᵥ blockVec (ξHat (s + i)).ofLp 0) else 0) =
        ∑ x ∈ Finset.range r, if hi : x < r + 1 then Gblock (s + x) ⟨x + 1, by omega⟩ *ᵥ
          ((y (s + x)).ofLp - M.C *ᵥ blockVec (ξHat (s + x)).ofLp 0) else 0 :=
      Finset.sum_congr rfl fun i hi ↦ by
        have h1 : i < r := Finset.mem_range.mp hi
        simp only [h1, Nat.lt_succ_of_lt h1, ↓reduceDIte]
    rw [hsum]
    simp [Nat.lt_succ_self r]

/-- Exact fixed-lag smoother identity (`Final-FI-D-21-01970.tex:849-851`):
for `t + 1 ≥ L`, the lag-`L` smoothed estimate `x̂'_{t - L + 1 | t} = H̃ ξ̂'_{t + 1}` equals
`x̂'_{t - L + 1} + ∑_{j = t + 1 - L}^t G'_j^{L - t + j} (y_j - C x̂'_j)`. -/
theorem arbitrarySmoother_telescoping {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (Gblock : ℕ → Fin (L + 1) → Matrix (Fin n) (Fin m) ℝ)
    (ξHat₀ : EuclideanSpace ℝ (AugIdx L n))
    (y : ℕ → EuclideanSpace ℝ (Fin m)) {t : ℕ} (ht : L ≤ t + 1) :
    let ξHat := arbitrarySmootherTraj M L (fun k ↦ stackGains (Gblock k)) ξHat₀ y
    let xHat := fun k ↦ blockVec (ξHat k).ofLp 0
    ((augH L n).toEuclideanLin (ξHat (t + 1))).ofLp =
      xHat (t + 1 - L) +
        ∑ j ∈ Finset.Ico (t + 1 - L) (t + 1),
          if hj : j + L - t ≤ L then
            Gblock j ⟨j + L - t, Nat.lt_succ_of_le hj⟩ *ᵥ ((y j).ofLp - M.C *ᵥ xHat j)
          else 0 := by
  intro ξHat xHat
  have htele := arbitrarySmoother_block_telescoping M L Gblock ξHat₀ y (t + 1 - L) L le_rfl
  dsimp only at htele
  have hsL : t + 1 - L + L = t + 1 := Nat.sub_add_cancel ht
  have hH : ((augH L n).toEuclideanLin (ξHat (t + 1))).ofLp =
      blockVec (ξHat (t + 1)).ofLp ⟨L, Nat.lt_succ_self L⟩ :=
    augH_mulVec L n (ξHat (t + 1)).ofLp
  rw [hH, show ξHat (t + 1) = ξHat (t + 1 - L + L) from congrArg ξHat hsL.symm, htele]
  congr 1
  refine Finset.sum_nbij (fun i ↦ t + 1 - L + i)
    (fun i hi ↦ by simp only [Finset.mem_range] at hi; simp only [Finset.mem_Ico]; omega)
    (fun _ _ _ _ h ↦ Nat.add_left_cancel h)
    (fun j hj ↦ by
      simp only [Finset.mem_coe, Finset.mem_Ico] at hj
      exact ⟨j - (t + 1 - L), by simp only [Finset.mem_coe, Finset.mem_range]; omega, by
        dsimp only; omega⟩)
    (fun i hi ↦ ?_)
  simp only [Finset.mem_range] at hi
  have hidx : t + 1 - L + i + L - t = i + 1 := by omega
  have hle : t + 1 - L + i + L - t ≤ L := by omega
  simp only [hi, hle, ↓reduceDIte]
  congr 2; exact Fin.ext hidx.symm

/-- Closed-loop error transition matrix `Ā_t - [G̃'_t; 0] C̄_t`
(`Final-FI-D-21-01970.tex:860-866`). -/
def lfClosedLoopA {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (G G' : Matrix (AugIdx L n) (Fin m) ℝ)
    (S : Matrix (Fin (m + n)) (AugIdx L n) ℝ) :
    Matrix (LFIdx L n) (LFIdx L n) ℝ :=
  lfA M L G S - Matrix.fromRows G' 0 * lfC M L S

/-- Defining equation for `lfClosedLoopA`. -/
theorem lfClosedLoopA_def {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (G G' : Matrix (AugIdx L n) (Fin m) ℝ)
    (S : Matrix (Fin (m + n)) (AugIdx L n) ℝ) :
    lfClosedLoopA M L G G' S = lfA M L G S - Matrix.fromRows G' 0 * lfC M L S := by rfl

/-- Closed-loop noise matrix `B̄_t - [G̃'_t; 0] D̄_t` (`Final-FI-D-21-01970.tex:867-873`). -/
def lfClosedLoopB {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (G G' : Matrix (AugIdx L n) (Fin m) ℝ)
    (Lfac : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) :
    Matrix (LFIdx L n) (Fin (m + n)) ℝ :=
  lfB M L G Lfac - Matrix.fromRows G' 0 * lfD M Lfac

/-- Defining equation for `lfClosedLoopB`. -/
theorem lfClosedLoopB_def {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (G G' : Matrix (AugIdx L n) (Fin m) ℝ)
    (Lfac : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) :
    lfClosedLoopB M L G G' Lfac = lfB M L G Lfac - Matrix.fromRows G' 0 * lfD M Lfac := by rfl

/-- Block form of `lfClosedLoopA`. -/
theorem lfClosedLoopA_eq_fromBlocks {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (G G' : Matrix (AugIdx L n) (Fin m) ℝ)
    (S : Matrix (Fin (m + n)) (AugIdx L n) ℝ) :
    lfClosedLoopA M L G G' S =
      Matrix.fromBlocks
        (augA L M.A - G' * augC L M.C)
        ((augB L M.B - G' * augD M.D) * S)
        0
        (augA L M.A - G * augC L M.C + (augB L M.B - G * augD M.D) * S) := by
  rw [lfClosedLoopA_def, lfA_def, lfC_def, Matrix.fromRows_mul_fromCols, sub_eq_add_neg,
    Matrix.fromBlocks_neg, Matrix.fromBlocks_add]
  simp only [Matrix.zero_mul, neg_zero, add_zero, ← sub_eq_add_neg, Matrix.sub_mul,
    Matrix.mul_assoc]

/-- Row-block form of `lfClosedLoopB`. -/
theorem lfClosedLoopB_eq_fromRows {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (G G' : Matrix (AugIdx L n) (Fin m) ℝ)
    (Lfac : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) :
    lfClosedLoopB M L G G' Lfac =
      Matrix.fromRows (augB L M.B - G' * augD M.D) (augB L M.B - G * augD M.D) * Lfac := by
  rw [lfClosedLoopB_def, lfB_def, lfD_def, Matrix.fromRows_mul, Matrix.fromRows_mul,
    Matrix.fromRows_mul, Matrix.zero_mul]
  ext i j; cases i <;> simp [Matrix.sub_mul, Matrix.mul_assoc]

/-- Exact deterministic closed-loop error recursion (`Final-FI-D-21-01970.tex:860-874`):
if `ζ_t := [ξ_t - ξ̂'_t; ẽ_t]` combines the arbitrary smoother's error and the RFLS error, then
`ζ_{t+1} = (Ā_t - [G̃'_t; 0] C̄_t) ζ_t + (B̄_t - [G̃'_t; 0] D̄_t) ε_t`. -/
theorem arbitrarySmoother_closedLoop_error {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (G G' : ℕ → Matrix (AugIdx L n) (Fin m) ℝ)
    (S : ℕ → Matrix (Fin (m + n)) (AugIdx L n) ℝ)
    (Lfac : ℕ → Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    (η₀ : EuclideanSpace ℝ (LFIdx L n))
    (ξHat'₀ : EuclideanSpace ℝ (AugIdx L n))
    (ε : ℕ → EuclideanSpace ℝ (Fin (m + n))) (t : ℕ) :
    let η := lfStateTraj M L G S Lfac η₀ ε
    let y := lfOutputTraj M L G S Lfac η₀ ε
    let ξHat' := arbitrarySmootherTraj M L G' ξHat'₀ y
    let ζ : ℕ → EuclideanSpace ℝ (LFIdx L n) :=
      fun s ↦ EuclideanSpace.sumEquivProd.symm (lfXi (η s) - ξHat' s, lfErr (η s))
    ζ (t + 1) =
      (lfClosedLoopA M L (G t) (G' t) (S t)).toEuclideanLin (ζ t) +
        (lfClosedLoopB M L (G t) (G' t) (Lfac t)).toEuclideanLin (ε t) := by
  intro η y ξHat' ζ
  obtain ⟨hξ, hy, _, _, _⟩ := lfTraj_stateSpace_reduction M L G S Lfac η₀ ε t
  set v : EuclideanSpace ℝ (Fin (m + n)) :=
    (S t).toEuclideanLin (lfErr (η t)) + (Lfac t).toEuclideanLin (ε t)
  ext i
  cases i with
  | inl p =>
    change (lfXi (η (t + 1))).ofLp p - (ξHat' (t + 1)).ofLp p =
      ((lfClosedLoopA M L (G t) (G' t) (S t) *ᵥ (ζ t).ofLp) (Sum.inl p)) +
        ((lfClosedLoopB M L (G t) (G' t) (Lfac t) *ᵥ (ε t).ofLp) (Sum.inl p))
    rw [lfClosedLoopA_eq_fromBlocks, lfClosedLoopB_eq_fromRows, Matrix.fromRows_mul,
      Matrix.fromBlocks_mulVec, Matrix.fromRows_mulVec]
    have hξ'_p : (ξHat' (t + 1)).ofLp p = (augA L M.A *ᵥ (ξHat' t).ofLp) p +
        (G' t *ᵥ ((y t).ofLp - augC L M.C *ᵥ (ξHat' t).ofLp)) p := by
      change (arbitrarySmootherTraj M L G' ξHat'₀ y (t + 1)).ofLp p = _
      rw [arbitrarySmootherTraj_succ]; rfl
    have hy_v : (y t).ofLp = augC L M.C *ᵥ (lfXi (η t)).ofLp + augD M.D *ᵥ v.ofLp :=
      congrArg WithLp.ofLp hy
    rw [congrArg (fun x : EuclideanSpace ℝ (AugIdx L n) ↦ x.ofLp p) hξ, hξ'_p]
    change ((augA L M.A *ᵥ (lfXi (η t)).ofLp) p + (augB L M.B *ᵥ v.ofLp) p) -
        ((augA L M.A *ᵥ (ξHat' t).ofLp) p +
          (G' t *ᵥ ((y t).ofLp - augC L M.C *ᵥ (ξHat' t).ofLp)) p) =
      (((augA L M.A - G' t * augC L M.C) *ᵥ ((ζ t).ofLp ∘ Sum.inl)) p +
        (((augB L M.B - G' t * augD M.D) * S t) *ᵥ ((ζ t).ofLp ∘ Sum.inr)) p) +
        (((augB L M.B - G' t * augD M.D) * Lfac t) *ᵥ (ε t).ofLp) p
    rw [hy_v,
      show (ζ t).ofLp ∘ Sum.inl = (lfXi (η t)).ofLp - (ξHat' t).ofLp from rfl,
      show (ζ t).ofLp ∘ Sum.inr = (lfErr (η t)).ofLp from rfl,
      show v.ofLp = S t *ᵥ (lfErr (η t)).ofLp + Lfac t *ᵥ (ε t).ofLp from rfl]
    simp only [Matrix.sub_mul, Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.mulVec_add,
      Matrix.mulVec_mulVec, Matrix.mul_assoc, Pi.sub_apply, Pi.add_apply]
    ring
  | inr p =>
    change (lfErr (η (t + 1))).ofLp p =
      ((lfClosedLoopA M L (G t) (G' t) (S t) *ᵥ (ζ t).ofLp) (Sum.inr p)) +
        ((lfClosedLoopB M L (G t) (G' t) (Lfac t) *ᵥ (ε t).ofLp) (Sum.inr p))
    rw [lfClosedLoopA_eq_fromBlocks, lfClosedLoopB_eq_fromRows, Matrix.fromRows_mul,
      Matrix.fromBlocks_mulVec, Matrix.fromRows_mulVec]
    have hη_inr : (lfErr (η (t + 1))).ofLp p = ((lfA M L (G t) (S t) *ᵥ (η t).ofLp) (Sum.inr p)) +
        ((lfB M L (G t) (Lfac t) *ᵥ (ε t).ofLp) (Sum.inr p)) := by
      change (lfErr (lfStateTraj M L G S Lfac η₀ ε (t + 1))) p = _
      rw [lfStateTraj_succ, lfErr_apply]; rfl
    have hη_sub : (η t).ofLp ∘ Sum.inr = (lfErr (η t)).ofLp := funext fun q ↦ (lfErr_apply _ q).symm
    rw [hη_inr, lfA_def, lfB_def, Matrix.fromRows_mul, Matrix.fromBlocks_mulVec,
      Matrix.fromRows_mulVec]
    simp only [Sum.elim_inr, Matrix.zero_mulVec, zero_add,
      show (ζ t).ofLp ∘ Sum.inr = (lfErr (η t)).ofLp from rfl, hη_sub]

/-! ### 2. Probabilistic Lyapunov Recursion and Smoothing-Error Covariance Theorem -/

/-- Initial Lyapunov covariance `Π_0 = 𝟙_2 ⊗ Ṽ_0` (`Final-FI-D-21-01970.tex:875-876`). -/
def lfLyapunovInit {L n : ℕ} (V₀ : Matrix (AugIdx L n) (AugIdx L n) ℝ) :
    Matrix (LFIdx L n) (LFIdx L n) ℝ :=
  Matrix.fromBlocks V₀ V₀ V₀ V₀

/-- Defining equation for `lfLyapunovInit`. -/
theorem lfLyapunovInit_def {L n : ℕ} (V₀ : Matrix (AugIdx L n) (AugIdx L n) ℝ) :
    lfLyapunovInit V₀ = Matrix.fromBlocks V₀ V₀ V₀ V₀ := by rfl

/-- `Π_0 = 𝟙_2 ⊗ Ṽ_0` equals `[I; I] Ṽ_0 [I, I]`, hence is positive semidefinite whenever
`Ṽ_0 ≥ 0`. -/
theorem posSemidef_lfLyapunovInit {L n : ℕ} {V₀ : Matrix (AugIdx L n) (AugIdx L n) ℝ}
    (hV₀ : V₀.PosSemidef) : (lfLyapunovInit V₀).PosSemidef := by
  rw [lfLyapunovInit_def, ← fromRows_one_mul_mul_transpose V₀]
  exact hV₀.mul_mul_conjTranspose_same (Matrix.fromRows (1 : Matrix (AugIdx L n) (AugIdx L n) ℝ) 1)

/-- Discrete-time Lyapunov covariance recursion `Π_t` (`Final-FI-D-21-01970.tex:860-876`). -/
def lfLyapunovCov {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (G G' : ℕ → Matrix (AugIdx L n) (Fin m) ℝ)
    (S : ℕ → Matrix (Fin (m + n)) (AugIdx L n) ℝ)
    (Lfac : ℕ → Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    (V₀ : Matrix (AugIdx L n) (AugIdx L n) ℝ) :
    ℕ → Matrix (LFIdx L n) (LFIdx L n) ℝ
  | 0 => lfLyapunovInit V₀
  | t + 1 =>
    let Fcl := lfClosedLoopA M L (G t) (G' t) (S t)
    let Bcl := lfClosedLoopB M L (G t) (G' t) (Lfac t)
    Fcl * lfLyapunovCov M L G G' S Lfac V₀ t * Fclᵀ + Bcl * Bclᵀ

/-- Initial value of `lfLyapunovCov`. -/
@[simp]
theorem lfLyapunovCov_zero {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (G G' : ℕ → Matrix (AugIdx L n) (Fin m) ℝ)
    (S : ℕ → Matrix (Fin (m + n)) (AugIdx L n) ℝ)
    (Lfac : ℕ → Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    (V₀ : Matrix (AugIdx L n) (AugIdx L n) ℝ) :
    lfLyapunovCov M L G G' S Lfac V₀ 0 = lfLyapunovInit V₀ := by rfl

/-- Step equation of `lfLyapunovCov`. -/
@[simp]
theorem lfLyapunovCov_succ {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (G G' : ℕ → Matrix (AugIdx L n) (Fin m) ℝ)
    (S : ℕ → Matrix (Fin (m + n)) (AugIdx L n) ℝ)
    (Lfac : ℕ → Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    (V₀ : Matrix (AugIdx L n) (AugIdx L n) ℝ) (t : ℕ) :
    lfLyapunovCov M L G G' S Lfac V₀ (t + 1) =
      lfClosedLoopA M L (G t) (G' t) (S t) *
          lfLyapunovCov M L G G' S Lfac V₀ t *
          (lfClosedLoopA M L (G t) (G' t) (S t))ᵀ +
        lfClosedLoopB M L (G t) (G' t) (Lfac t) *
          (lfClosedLoopB M L (G t) (G' t) (Lfac t))ᵀ := by rfl

/-- Every iterate `Π_t` of the Lyapunov recursion is positive semidefinite whenever `Ṽ_0 ≥ 0`. -/
theorem posSemidef_lfLyapunovCov {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (G G' : ℕ → Matrix (AugIdx L n) (Fin m) ℝ)
    (S : ℕ → Matrix (Fin (m + n)) (AugIdx L n) ℝ)
    (Lfac : ℕ → Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    {V₀ : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hV₀ : V₀.PosSemidef) (t : ℕ) :
    (lfLyapunovCov M L G G' S Lfac V₀ t).PosSemidef := by
  induction t with
  | zero => exact posSemidef_lfLyapunovInit hV₀
  | succ t ih =>
    rw [lfLyapunovCov_succ]
    exact (ih.mul_mul_conjTranspose_same _).add (posSemidef_mul_transpose_self _)

/-- Upper-left `(1, 1)` block `Π̃_t` of `Π_t` (`Final-FI-D-21-01970.tex:859`). -/
def lfErrorBlockCov {L n : ℕ} (PiMat : Matrix (LFIdx L n) (LFIdx L n) ℝ) :
    Matrix (AugIdx L n) (AugIdx L n) ℝ :=
  PiMat.submatrix Sum.inl Sum.inl

/-- Defining equation for `lfErrorBlockCov`. -/
theorem lfErrorBlockCov_def {L n : ℕ} (PiMat : Matrix (LFIdx L n) (LFIdx L n) ℝ) :
    lfErrorBlockCov PiMat = PiMat.submatrix Sum.inl Sum.inl := by rfl

/-- Smoothing-error covariance `Π̄_t = H̃ Π̃_t H̃ᵀ` (`Final-FI-D-21-01970.tex:857`). -/
def lfSmoothingErrorCov {L n : ℕ} (PiMat : Matrix (LFIdx L n) (LFIdx L n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  augH L n * lfErrorBlockCov PiMat * (augH L n)ᵀ

/-- Defining equation for `lfSmoothingErrorCov`. -/
theorem lfSmoothingErrorCov_def {L n : ℕ} (PiMat : Matrix (LFIdx L n) (LFIdx L n) ℝ) :
    lfSmoothingErrorCov PiMat = augH L n * lfErrorBlockCov PiMat * (augH L n)ᵀ := by rfl

/-- Initial joint error law: if `ξ_0 ~ N(ξ̂_0, Ṽ_0)` and both smoothers start at `ξ̂_0`, then
`ζ_0 = [ξ_0 - ξ̂_0; ξ_0 - ξ̂_0] ~ N(0, 𝟙_2 ⊗ Ṽ_0)`. -/
theorem hasLaw_jointError_init {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L n : ℕ} {ξ₀ : Ω → EuclideanSpace ℝ (AugIdx L n)}
    {ξHat₀ : EuclideanSpace ℝ (AugIdx L n)}
    {V₀ : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hV₀ : V₀.PosSemidef)
    (hξ₀ : HasLaw ξ₀ (multivariateGaussian ξHat₀ V₀) P) :
    HasLaw (fun ω ↦ EuclideanSpace.sumEquivProd.symm (ξ₀ ω - ξHat₀, ξ₀ ω - ξHat₀))
      (multivariateGaussian 0 (lfLyapunovInit V₀)) P := by
  let J : Matrix (LFIdx L n) (AugIdx L n) ℝ := Matrix.fromRows 1 1
  have hmap := TauCeti.Probability.map_affine_multivariateGaussian
    ξHat₀ hV₀ J (-(J.toEuclideanLin ξHat₀))
  rw [add_neg_cancel, show J * V₀ * Jᵀ = lfLyapunovInit V₀ from
    lfLyapunovInit_def V₀ ▸ fromRows_one_mul_mul_transpose V₀] at hmap
  have haff_meas : Measurable (fun x : EuclideanSpace ℝ (AugIdx L n) ↦
      J.toEuclideanLin x + -(J.toEuclideanLin ξHat₀)) :=
    (J.toEuclideanLin.continuous_of_finiteDimensional.measurable).add_const _
  have hcomp := (show HasLaw (fun x ↦ J.toEuclideanLin x + -(J.toEuclideanLin ξHat₀))
      (multivariateGaussian 0 (lfLyapunovInit V₀)) (multivariateGaussian ξHat₀ V₀) from
    hmap ▸ ProbabilityTheory.hasLaw_map haff_meas.aemeasurable).fun_comp hξ₀
  have hfun : (fun ω ↦ J.toEuclideanLin (ξ₀ ω) + -(J.toEuclideanLin ξHat₀)) =
      fun ω ↦ EuclideanSpace.sumEquivProd.symm (ξ₀ ω - ξHat₀, ξ₀ ω - ξHat₀) := by
    ext ω i; cases i <;>
      · change (J *ᵥ (ξ₀ ω).ofLp) _ + -(J *ᵥ ξHat₀.ofLp) _ = (ξ₀ ω) _ - ξHat₀ _
        simp [J, Matrix.fromRows_mulVec, sub_eq_add_neg]
  rwa [hfun] at hcomp

/-- One-step Gaussian propagation for the joint error `ζ_t`:
if `ζ_t ~ N(0, Π_t)` and `ε_t ~ N(0, I)` is independent of `ζ_t`, then
`ζ_{t+1} = Fcl_t ζ_t + Bcl_t ε_t ~ N(0, Fcl_t Π_t Fcl_tᵀ + Bcl_t Bcl_tᵀ)`. -/
theorem hasLaw_jointError_step {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (G G' : Matrix (AugIdx L n) (Fin m) ℝ)
    (S : Matrix (Fin (m + n)) (AugIdx L n) ℝ)
    (Lfac : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    {ζ : Ω → EuclideanSpace ℝ (LFIdx L n)}
    {ε : Ω → EuclideanSpace ℝ (Fin (m + n))}
    {PiMat : Matrix (LFIdx L n) (LFIdx L n) ℝ} (hPi : PiMat.PosSemidef)
    (hζ : HasLaw ζ (multivariateGaussian 0 PiMat) P)
    (hε : HasLaw ε (multivariateGaussian 0 1) P)
    (hInd : IndepFun ζ ε P) :
    HasLaw (fun ω ↦ (lfClosedLoopA M L G G' S).toEuclideanLin (ζ ω) +
        (lfClosedLoopB M L G G' Lfac).toEuclideanLin (ε ω))
      (multivariateGaussian 0
        (lfClosedLoopA M L G G' S * PiMat * (lfClosedLoopA M L G G' S)ᵀ +
          lfClosedLoopB M L G G' Lfac * (lfClosedLoopB M L G G' Lfac)ᵀ)) P := by
  simpa only [map_zero, add_zero, Matrix.mul_one] using
    hasLaw_linear_sum_indep_multivariateGaussian
      (lfClosedLoopA M L G G' S) (lfClosedLoopB M L G G' Lfac) 0 0 hPi
      Matrix.PosSemidef.one ζ ε hζ hε hInd

/-- Inductive Gaussian law of the closed-loop joint error `ζ_t` at every step `t`:
`ζ_t ~ N(0, Π_t)` where `Π_t = lfLyapunovCov M L G G' S Lfac V₀ t`. -/
theorem hasLaw_jointError {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (G G' : ℕ → Matrix (AugIdx L n) (Fin m) ℝ)
    (S : ℕ → Matrix (Fin (m + n)) (AugIdx L n) ℝ)
    (Lfac : ℕ → Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    {V₀ : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hV₀ : V₀.PosSemidef)
    {ζ : ℕ → Ω → EuclideanSpace ℝ (LFIdx L n)}
    {ε : ℕ → Ω → EuclideanSpace ℝ (Fin (m + n))}
    (hζ₀ : HasLaw (ζ 0) (multivariateGaussian 0 (lfLyapunovInit V₀)) P)
    (hε : ∀ t, HasLaw (ε t) (multivariateGaussian 0 1) P)
    (hInd : ∀ t, IndepFun (ζ t) (ε t) P)
    (hrec : ∀ t ω, ζ (t + 1) ω =
      (lfClosedLoopA M L (G t) (G' t) (S t)).toEuclideanLin (ζ t ω) +
        (lfClosedLoopB M L (G t) (G' t) (Lfac t)).toEuclideanLin (ε t ω))
    (t : ℕ) :
    HasLaw (ζ t) (multivariateGaussian 0 (lfLyapunovCov M L G G' S Lfac V₀ t)) P := by
  induction t with
  | zero => simpa using hζ₀
  | succ t ih =>
    rw [show ζ (t + 1) = fun ω ↦ (lfClosedLoopA M L (G t) (G' t) (S t)).toEuclideanLin (ζ t ω) +
      (lfClosedLoopB M L (G t) (G' t) (Lfac t)).toEuclideanLin (ε t ω) from funext (hrec t),
      lfLyapunovCov_succ]
    exact hasLaw_jointError_step M L (G t) (G' t) (S t) (Lfac t)
      (posSemidef_lfLyapunovCov M L G G' S Lfac hV₀ t) ih (hε t) (hInd t)

/-- Bounded-horizon inductive Gaussian law of the closed-loop joint error `ζ_t` for `t ≤ N + 1`:
if `ζ_0 ~ N(0, Π_0)`, `ε_t ~ N(0, I)` is independent of `ζ_t` for `t ≤ N`, and the closed-loop
recursion holds for `t ≤ N`, then `ζ_t ~ N(0, Π_t)` for every `t ≤ N + 1`. -/
theorem hasLaw_jointError_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n m : ℕ} (M : StateSpaceModel n m) (L N : ℕ)
    (G G' : ℕ → Matrix (AugIdx L n) (Fin m) ℝ)
    (S : ℕ → Matrix (Fin (m + n)) (AugIdx L n) ℝ)
    (Lfac : ℕ → Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    {V₀ : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hV₀ : V₀.PosSemidef)
    {ζ : ℕ → Ω → EuclideanSpace ℝ (LFIdx L n)}
    {ε : ℕ → Ω → EuclideanSpace ℝ (Fin (m + n))}
    (hζ₀ : HasLaw (ζ 0) (multivariateGaussian 0 (lfLyapunovInit V₀)) P)
    (hε : ∀ t ≤ N, HasLaw (ε t) (multivariateGaussian 0 1) P)
    (hInd : ∀ t ≤ N, IndepFun (ζ t) (ε t) P)
    (hrec : ∀ t ≤ N, ∀ ω, ζ (t + 1) ω =
      (lfClosedLoopA M L (G t) (G' t) (S t)).toEuclideanLin (ζ t ω) +
        (lfClosedLoopB M L (G t) (G' t) (Lfac t)).toEuclideanLin (ε t ω))
    {t : ℕ} (ht : t ≤ N + 1) :
    HasLaw (ζ t) (multivariateGaussian 0 (lfLyapunovCov M L G G' S Lfac V₀ t)) P := by
  induction t with
  | zero => simpa using hζ₀
  | succ t ih =>
    have htN : t ≤ N := Nat.le_of_succ_le_succ ht
    rw [show ζ (t + 1) = fun ω ↦ (lfClosedLoopA M L (G t) (G' t) (S t)).toEuclideanLin (ζ t ω) +
      (lfClosedLoopB M L (G t) (G' t) (Lfac t)).toEuclideanLin (ε t ω) from funext (hrec t htN),
      lfLyapunovCov_succ]
    exact hasLaw_jointError_step M L (G t) (G' t) (S t) (Lfac t)
      (posSemidef_lfLyapunovCov M L G G' S Lfac hV₀ t)
      (ih (Nat.le_succ_of_le htN)) (hε t htN) (hInd t htN)

/-- Gaussian law of the lag-`L` smoothing error `e'_{t-L+1} = H̃ (ξ_{t+1} - ξ̂'_{t+1})`
(`Final-FI-D-21-01970.tex:855-859`):
if `ζ_{t+1} ~ N(0, Π_{t+1})`, then `e'_{t-L+1} ~ N(0, H̃ Π̃_{t+1} H̃ᵀ)`. -/
theorem hasLaw_smoothingError {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L n : ℕ} {ζ : Ω → EuclideanSpace ℝ (LFIdx L n)}
    {PiMat : Matrix (LFIdx L n) (LFIdx L n) ℝ} (hPi : PiMat.PosSemidef)
    (hζ : HasLaw ζ (multivariateGaussian 0 PiMat) P) :
    HasLaw (fun ω ↦ (augH L n).toEuclideanLin (lfXi (ζ ω)))
      (multivariateGaussian 0 (lfSmoothingErrorCov PiMat)) P := by
  let Hproj : Matrix (Fin n) (LFIdx L n) ℝ := Matrix.fromCols (augH L n) 0
  have hcov : Hproj * PiMat * Hprojᵀ = lfSmoothingErrorCov PiMat := by
    rw [lfSmoothingErrorCov_def, lfErrorBlockCov_def]
    ext a b
    simp only [Hproj, Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type,
      Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.zero_apply, zero_mul,
      mul_zero, Finset.sum_const_zero, add_zero, Matrix.submatrix_apply]
  have hfun : (fun ω ↦ Hproj.toEuclideanLin (ζ ω)) =
      fun ω ↦ (augH L n).toEuclideanLin (lfXi (ζ ω)) := by
    ext ω a
    change (Hproj *ᵥ (ζ ω).ofLp) a = (augH L n *ᵥ (lfXi (ζ ω)).ofLp) a
    have hsub : (ζ ω).ofLp ∘ Sum.inl = (lfXi (ζ ω)).ofLp := funext fun q ↦ (lfXi_apply _ q).symm
    simp only [Hproj, Matrix.fromCols_mulVec, Matrix.zero_mulVec, Pi.add_apply, Pi.zero_apply,
      add_zero, hsub]
  simpa only [map_zero, hcov,
    hfun] using hasLaw_toEuclideanLin_multivariateGaussian Hproj 0 hPi ζ hζ

/-- Zero mean of the lag-`L` smoothing error under the least-favorable model
(`Final-FI-D-21-01970.tex:855`). -/
theorem mean_smoothingError_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L n : ℕ} {ζ : Ω → EuclideanSpace ℝ (LFIdx L n)}
    {PiMat : Matrix (LFIdx L n) (LFIdx L n) ℝ} (hPi : PiMat.PosSemidef)
    (hζ : HasLaw ζ (multivariateGaussian 0 PiMat) P) :
    ∫ ω, (augH L n).toEuclideanLin (lfXi (ζ ω)) ∂P = 0 :=
  TauCeti.Probability.integral_of_hasLaw_multivariateGaussian (hasLaw_smoothingError hPi hζ)

/-- Exact covariance matrix `Π̄ = H̃ Π̃ H̃ᵀ` of the lag-`L` smoothing error under the
least-favorable model (`Final-FI-D-21-01970.tex:856-858`). -/
theorem covMatrix_smoothingError {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L n : ℕ} {ζ : Ω → EuclideanSpace ℝ (LFIdx L n)}
    {PiMat : Matrix (LFIdx L n) (LFIdx L n) ℝ} (hPi : PiMat.PosSemidef)
    (hζ : HasLaw ζ (multivariateGaussian 0 PiMat) P) :
    TauCeti.covMatrix (P.map (fun ω ↦ (augH L n).toEuclideanLin (lfXi (ζ ω)))) =
      lfSmoothingErrorCov PiMat := by
  have hlaw := hasLaw_smoothingError hPi hζ
  have hsm_psd : (lfSmoothingErrorCov PiMat).PosSemidef := by
    rw [lfSmoothingErrorCov_def, lfErrorBlockCov_def]
    exact (hPi.submatrix (Sum.inl : AugIdx L n → LFIdx L n)).mul_mul_conjTranspose_same (augH L n)
  rw [hlaw.map_eq, TauCeti.Probability.covMatrix_multivariateGaussian 0 hsm_psd]

/-! ### 3. Section 7 Least-Favorable Driving Noise Covariance and Robust EM Q-Function -/

/-- Least-favorable driving noise covariance `R̃_t = S̃_t Π_t^{(2,2)} S̃_tᵀ + L_t L_tᵀ`
(Section 7, Eq. `\label{T_R}`, `Final-FI-D-21-01970.tex:1006`). -/
def lfDrivingNoiseCov {L n m : ℕ}
    (S : Matrix (Fin (m + n)) (AugIdx L n) ℝ)
    (Lfac : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    (PiMat : Matrix (LFIdx L n) (LFIdx L n) ℝ) :
    Matrix (Fin (m + n)) (Fin (m + n)) ℝ :=
  S * (PiMat.submatrix Sum.inr Sum.inr) * Sᵀ + Lfac * Lfacᵀ

/-- Defining equation for `lfDrivingNoiseCov`. -/
theorem lfDrivingNoiseCov_def {L n m : ℕ}
    (S : Matrix (Fin (m + n)) (AugIdx L n) ℝ)
    (Lfac : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    (PiMat : Matrix (LFIdx L n) (LFIdx L n) ℝ) :
    lfDrivingNoiseCov S Lfac PiMat =
      S * (PiMat.submatrix Sum.inr Sum.inr) * Sᵀ + Lfac * Lfacᵀ := by rfl

/-- Explicit block-selector form matching Eq.:
`R̃_t = S̃_t [0, I_{(L+1)n}] Π_t [0; I_{(L+1)n}] S̃_tᵀ + L_t L_tᵀ`. -/
theorem lfDrivingNoiseCov_eq_selector {L n m : ℕ}
    (S : Matrix (Fin (m + n)) (AugIdx L n) ℝ)
    (Lfac : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    (PiMat : Matrix (LFIdx L n) (LFIdx L n) ℝ) :
    let sel : Matrix (AugIdx L n) (LFIdx L n) ℝ := Matrix.fromCols 0 1
    lfDrivingNoiseCov S Lfac PiMat = S * sel * PiMat * selᵀ * Sᵀ + Lfac * Lfacᵀ := by
  intro sel
  rw [lfDrivingNoiseCov_def]
  congr 1
  have hsel : sel * PiMat * selᵀ = PiMat.submatrix Sum.inr Sum.inr := by
    ext p q
    simp only [sel, Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type,
      Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.zero_apply, zero_mul,
      mul_zero, Finset.sum_const_zero, zero_add, Matrix.one_apply, ite_mul, one_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_ite, mul_one,
      Matrix.submatrix_apply]
  rw [← hsel]
  simp only [Matrix.mul_assoc]

/-- When `L_t L_tᵀ = K̃_{v_t}`, `R̃_t = S̃_t Π_t^{(2,2)} S̃_tᵀ + K̃_{v_t}`. -/
theorem lfDrivingNoiseCov_eq_add_noiseCov {L n m : ℕ}
    (S : Matrix (Fin (m + n)) (AugIdx L n) ℝ)
    {Lfac Kv : Matrix (Fin (m + n)) (Fin (m + n)) ℝ} (hfac : Lfac * Lfacᵀ = Kv)
    (PiMat : Matrix (LFIdx L n) (LFIdx L n) ℝ) :
    lfDrivingNoiseCov S Lfac PiMat = S * (PiMat.submatrix Sum.inr Sum.inr) * Sᵀ + Kv := by
  rw [lfDrivingNoiseCov_def, hfac]

/-- `lfDrivingNoiseCov` is positive semidefinite whenever `Π` is positive semidefinite. -/
theorem posSemidef_lfDrivingNoiseCov {L n m : ℕ}
    (S : Matrix (Fin (m + n)) (AugIdx L n) ℝ)
    (Lfac : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    {PiMat : Matrix (LFIdx L n) (LFIdx L n) ℝ} (hPi : PiMat.PosSemidef) :
    (lfDrivingNoiseCov S Lfac PiMat).PosSemidef := by
  rw [lfDrivingNoiseCov_def]
  exact ((hPi.submatrix (Sum.inr : AugIdx L n → LFIdx L n)).mul_mul_conjTranspose_same S).add
    (posSemidef_mul_transpose_self Lfac)

/-- `lfDrivingNoiseCov` is positive definite whenever `Π` is positive semidefinite and
`L_t L_tᵀ > 0` (as supplied by Algorithm 3 where `L_t L_tᵀ = K̃_{v_t} > 0`). -/
theorem posDef_lfDrivingNoiseCov {L n m : ℕ}
    (S : Matrix (Fin (m + n)) (AugIdx L n) ℝ)
    (Lfac : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    {PiMat : Matrix (LFIdx L n) (LFIdx L n) ℝ} (hPi : PiMat.PosSemidef)
    (hL : (Lfac * Lfacᵀ).PosDef) :
    (lfDrivingNoiseCov S Lfac PiMat).PosDef := by
  rw [lfDrivingNoiseCov_def, add_comm (S * PiMat.submatrix Sum.inr Sum.inr * Sᵀ) (Lfac * Lfacᵀ)]
  exact hL.add_posSemidef
    ((hPi.submatrix (Sum.inr : AugIdx L n → LFIdx L n)).mul_mul_conjTranspose_same S)

/-- For any nominal state-space model `M' : StateSpaceModel n m` (whose noise channels satisfy
`M'.B * M'.Bᵀ > 0` and `M'.D * M'.Dᵀ > 0`), transforming the least-favorable driving noise
covariance `R̃` yields positive definite covariances `M'.B * R̃ * M'.Bᵀ > 0` and
`M'.D * R̃ * M'.Dᵀ > 0`. -/
theorem posDef_mul_lfDrivingNoiseCov_mul_transpose {L n m : ℕ}
    (M' : StateSpaceModel n m)
    (S : Matrix (Fin (m + n)) (AugIdx L n) ℝ)
    (Lfac : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    {PiMat : Matrix (LFIdx L n) (LFIdx L n) ℝ} (hPi : PiMat.PosSemidef)
    (hL : (Lfac * Lfacᵀ).PosDef) :
    (M'.B * lfDrivingNoiseCov S Lfac PiMat * M'.Bᵀ).PosDef ∧
      (M'.D * lfDrivingNoiseCov S Lfac PiMat * M'.Dᵀ).PosDef := by
  have hR := posDef_lfDrivingNoiseCov S Lfac hPi hL
  exact ⟨posDef_mul_mul_transpose_of_posDef_BBt hR M'.posDef_BBt,
    posDef_mul_mul_transpose_of_posDef_BBt hR M'.posDef_DDt⟩

/-- Exact Gaussian law of the least-favorable driving noise `ṽ_t = S̃_t ẽ_t + L_t ε_t`
(Section 7, `Final-FI-D-21-01970.tex:1005-1006`):
if `ζ_t ~ N(0, Π_t)` and `ε_t ~ N(0, I)` is independent of `ζ_t`, then
`ṽ_t ~ N(0, R̃_t)` where `R̃_t = S̃_t Π_t^{(2,2)} S̃_tᵀ + L_t L_tᵀ`. -/
theorem hasLaw_lfDrivingNoise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L n m : ℕ}
    (S : Matrix (Fin (m + n)) (AugIdx L n) ℝ)
    (Lfac : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    {ζ : Ω → EuclideanSpace ℝ (LFIdx L n)}
    {ε : Ω → EuclideanSpace ℝ (Fin (m + n))}
    {PiMat : Matrix (LFIdx L n) (LFIdx L n) ℝ} (hPi : PiMat.PosSemidef)
    (hζ : HasLaw ζ (multivariateGaussian 0 PiMat) P)
    (hε : HasLaw ε (multivariateGaussian 0 1) P)
    (hInd : IndepFun ζ ε P) :
    HasLaw (fun ω ↦ S.toEuclideanLin (lfErr (ζ ω)) + Lfac.toEuclideanLin (ε ω))
      (multivariateGaussian 0 (lfDrivingNoiseCov S Lfac PiMat)) P := by
  let Sproj : Matrix (Fin (m + n)) (LFIdx L n) ℝ := Matrix.fromCols 0 S
  have hcov : Sproj * PiMat * Sprojᵀ + Lfac * 1 * Lfacᵀ = lfDrivingNoiseCov S Lfac PiMat := by
    rw [Matrix.mul_one, lfDrivingNoiseCov_def]
    congr 1; ext i j
    simp only [Sproj, Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type,
      Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.zero_apply, zero_mul,
      mul_zero, Finset.sum_const_zero, zero_add, Matrix.submatrix_apply]
  have hfun : (fun ω ↦ Sproj.toEuclideanLin (ζ ω) + Lfac.toEuclideanLin (ε ω)) =
      fun ω ↦ S.toEuclideanLin (lfErr (ζ ω)) + Lfac.toEuclideanLin (ε ω) := by
    ext ω i; simp only [PiLp.add_apply]; congr 1
    change (Sproj *ᵥ (ζ ω).ofLp) i = (S *ᵥ (lfErr (ζ ω)).ofLp) i
    have hsub : (ζ ω).ofLp ∘ Sum.inr = (lfErr (ζ ω)).ofLp := funext fun q ↦ (lfErr_apply _ q).symm
    simp only [Sproj, Matrix.fromCols_mulVec, Matrix.zero_mulVec, Pi.add_apply, Pi.zero_apply,
      zero_add, hsub]
  simpa only [map_zero, add_zero, hcov, hfun] using hasLaw_linear_sum_indep_multivariateGaussian
    Sproj Lfac 0 0 hPi Matrix.PosSemidef.one ζ ε hζ hε hInd

/-- Mean of the least-favorable driving noise `ṽ_t` is `0`. -/
theorem mean_lfDrivingNoise_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L n m : ℕ}
    (S : Matrix (Fin (m + n)) (AugIdx L n) ℝ)
    (Lfac : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    {ζ : Ω → EuclideanSpace ℝ (LFIdx L n)}
    {ε : Ω → EuclideanSpace ℝ (Fin (m + n))}
    {PiMat : Matrix (LFIdx L n) (LFIdx L n) ℝ} (hPi : PiMat.PosSemidef)
    (hζ : HasLaw ζ (multivariateGaussian 0 PiMat) P)
    (hε : HasLaw ε (multivariateGaussian 0 1) P)
    (hInd : IndepFun ζ ε P) :
    ∫ ω, (S.toEuclideanLin (lfErr (ζ ω)) + Lfac.toEuclideanLin (ε ω)) ∂P = 0 :=
  TauCeti.Probability.integral_of_hasLaw_multivariateGaussian
    (hasLaw_lfDrivingNoise S Lfac hPi hζ hε hInd)

/-- Exact covariance matrix `R̃_t` of the least-favorable driving noise `ṽ_t`
(Eq. `\label{T_R}`). -/
theorem covMatrix_lfDrivingNoise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L n m : ℕ}
    (S : Matrix (Fin (m + n)) (AugIdx L n) ℝ)
    (Lfac : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    {ζ : Ω → EuclideanSpace ℝ (LFIdx L n)}
    {ε : Ω → EuclideanSpace ℝ (Fin (m + n))}
    {PiMat : Matrix (LFIdx L n) (LFIdx L n) ℝ} (hPi : PiMat.PosSemidef)
    (hζ : HasLaw ζ (multivariateGaussian 0 PiMat) P)
    (hε : HasLaw ε (multivariateGaussian 0 1) P)
    (hInd : IndepFun ζ ε P) :
    TauCeti.covMatrix (P.map (fun ω ↦ S.toEuclideanLin (lfErr (ζ ω)) + Lfac.toEuclideanLin (ε ω))) =
      lfDrivingNoiseCov S Lfac PiMat := by
  have hlaw := hasLaw_lfDrivingNoise S Lfac hPi hζ hε hInd
  rw [hlaw.map_eq, TauCeti.Probability.covMatrix_multivariateGaussian 0
    (posSemidef_lfDrivingNoiseCov S Lfac hPi)]

/-- Section 7 approximate EM Q-function `Q(α, α^n)` (`Final-FI-D-21-01970.tex:1009-1022`)
expressed in terms of the second-moment matrices `Φ_{1,t}, …, Φ_{5,t}` and noise covariances
`R̃_t`. -/
noncomputable def remQFunction {n m : ℕ} (N : ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin (m + n)) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ)
    (D : Matrix (Fin m) (Fin (m + n)) ℝ)
    (Rtilde : ℕ → Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    (Φ₁ Φ₂ Φ₃ : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (Φ₄ : ℕ → Matrix (Fin m) (Fin m) ℝ)
    (Φ₅ : ℕ → Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  -(1 / 2 : ℝ) * ∑ t ∈ Finset.range N,
      Real.log ((2 * Real.pi) • (B * Rtilde t * Bᵀ)).det -
    (1 / 2 : ℝ) *
      (∑ t ∈ Finset.range N,
        (B * Rtilde t * Bᵀ)⁻¹ * (Φ₁ t - Φ₂ t * Aᵀ - A * (Φ₂ t)ᵀ + A * Φ₃ t * Aᵀ)).trace -
    (1 / 2 : ℝ) * ∑ t ∈ Finset.range N,
      Real.log ((2 * Real.pi) • (D * Rtilde (t + 1) * Dᵀ)).det -
    (1 / 2 : ℝ) *
      (∑ t ∈ Finset.range N,
        (D * Rtilde (t + 1) * Dᵀ)⁻¹ * (Φ₄ t - C * (Φ₅ t)ᵀ - Φ₅ t * Cᵀ + C * Φ₁ t * Cᵀ)).trace

/-- Defining equation for `remQFunction`. -/
theorem remQFunction_def {n m : ℕ} (N : ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin (m + n)) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ)
    (D : Matrix (Fin m) (Fin (m + n)) ℝ)
    (Rtilde : ℕ → Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    (Φ₁ Φ₂ Φ₃ : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (Φ₄ : ℕ → Matrix (Fin m) (Fin m) ℝ)
    (Φ₅ : ℕ → Matrix (Fin m) (Fin n) ℝ) :
    remQFunction N A B C D Rtilde Φ₁ Φ₂ Φ₃ Φ₄ Φ₅ =
      -(1 / 2 : ℝ) * ∑ t ∈ Finset.range N,
          Real.log ((2 * Real.pi) • (B * Rtilde t * Bᵀ)).det -
        (1 / 2 : ℝ) *
          (∑ t ∈ Finset.range N,
            (B * Rtilde t * Bᵀ)⁻¹ * (Φ₁ t - Φ₂ t * Aᵀ - A * (Φ₂ t)ᵀ + A * Φ₃ t * Aᵀ)).trace -
        (1 / 2 : ℝ) * ∑ t ∈ Finset.range N,
          Real.log ((2 * Real.pi) • (D * Rtilde (t + 1) * Dᵀ)).det -
        (1 / 2 : ℝ) *
          (∑ t ∈ Finset.range N,
            (D * Rtilde (t + 1) * Dᵀ)⁻¹ *
              (Φ₄ t - C * (Φ₅ t)ᵀ - Φ₅ t * Cᵀ + C * Φ₁ t * Cᵀ)).trace := by rfl

/-- Exact trace-moment expansion of a Gaussian residual quadratic form:
`(w - M z)ᵀ Q (w - M z) = tr(Q (w wᵀ - w zᵀ Mᵀ - M z wᵀ + M z zᵀ Mᵀ))`,
underlying the REM Q-function trace terms in Section 7 (`Final-FI-D-21-01970.tex:1011-1015`). -/
theorem quadratic_residual_eq_trace_moments {p q : ℕ}
    (Q : Matrix (Fin p) (Fin p) ℝ) (M : Matrix (Fin p) (Fin q) ℝ)
    (w : Fin p → ℝ) (z : Fin q → ℝ) :
    (w - M *ᵥ z) ⬝ᵥ Q *ᵥ (w - M *ᵥ z) =
      (Q * (Matrix.vecMulVec w w - Matrix.vecMulVec w z * Mᵀ -
        M * (Matrix.vecMulVec w z)ᵀ + M * Matrix.vecMulVec z z * Mᵀ)).trace := by
  have h1 : Matrix.vecMulVec (w - M *ᵥ z) (w - M *ᵥ z) = Matrix.vecMulVec w w -
      Matrix.vecMulVec w z * Mᵀ - M * (Matrix.vecMulVec w z)ᵀ + M * Matrix.vecMulVec z z * Mᵀ := by
    ext i j
    simp only [Matrix.vecMulVec_apply, Pi.sub_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct]
    have hsum1 : ∑ x : Fin q, w i * z x * M j x = w i * ∑ x : Fin q, M j x * z x := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
    have hsum2 : ∑ x : Fin q, M i x * (w j * z x) = (∑ x : Fin q, M i x * z x) * w j := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ ↦ by ring
    have hsum3 : ∑ x : Fin q, (∑ y : Fin q, M i y * (z y * z x)) * M j x =
        (∑ y : Fin q, M i y * z y) * (∑ x : Fin q, M j x * z x) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hsum1, hsum2, hsum3]; ring
  rw [← h1]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct,
    Matrix.mulVec]
  simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma integral_trace_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : ℕ} (Q : Matrix (Fin p) (Fin p) ℝ)
    (X : Ω → Matrix (Fin p) (Fin p) ℝ) (Φ : Matrix (Fin p) (Fin p) ℝ)
    (hInt : ∀ i j, Integrable (fun ω ↦ X ω i j) P) (hΦ : ∀ i j, ∫ ω, X ω i j ∂P = Φ i j) :
    ∫ ω, (Q * X ω).trace ∂P = (Q * Φ).trace := by
  have htr : ∀ A : Matrix (Fin p) (Fin p) ℝ,
      (Q * A).trace = ∑ i : Fin p, ∑ j : Fin p, Q i j * A j i := fun A ↦ by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  simp_rw [htr]
  rw [integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ (hInt j i).const_mul (Q i j)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ (hInt j i).const_mul (Q i j)]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul, hΦ j i]

private lemma integral_residualMomentMat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) (w : Ω → Fin p → ℝ) (z : Ω → Fin q → ℝ)
    (Φww : Matrix (Fin p) (Fin p) ℝ) (Φwz : Matrix (Fin p) (Fin q) ℝ)
    (Φzz : Matrix (Fin q) (Fin q) ℝ)
    (hInt_ww : ∀ i j, Integrable (fun ω ↦ w ω i * w ω j) P)
    (hInt_wz : ∀ i j, Integrable (fun ω ↦ w ω i * z ω j) P)
    (hInt_zz : ∀ i j, Integrable (fun ω ↦ z ω i * z ω j) P)
    (hΦ_ww : ∀ i j, ∫ ω, w ω i * w ω j ∂P = Φww i j)
    (hΦ_wz : ∀ i j, ∫ ω, w ω i * z ω j ∂P = Φwz i j)
    (hΦ_zz : ∀ i j, ∫ ω, z ω i * z ω j ∂P = Φzz i j) (j i : Fin p) :
    Integrable (fun ω ↦ (Matrix.vecMulVec (w ω) (w ω) - Matrix.vecMulVec (w ω) (z ω) * Mᵀ -
      M * (Matrix.vecMulVec (w ω) (z ω))ᵀ + M * Matrix.vecMulVec (z ω) (z ω) * Mᵀ) j i) P ∧
    ∫ ω, (Matrix.vecMulVec (w ω) (w ω) - Matrix.vecMulVec (w ω) (z ω) * Mᵀ -
      M * (Matrix.vecMulVec (w ω) (z ω))ᵀ + M * Matrix.vecMulVec (z ω) (z ω) * Mᵀ) j i ∂P =
      (Φww - Φwz * Mᵀ - M * Φwzᵀ + M * Φzz * Mᵀ) j i := by
  have h2 : Integrable (fun ω ↦ ∑ k : Fin q, w ω j * z ω k * M i k) P :=
    integrable_finsetSum Finset.univ fun k _ ↦ (hInt_wz j k).mul_const (M i k)
  have h3 : Integrable (fun ω ↦ ∑ k : Fin q, M j k * (w ω i * z ω k)) P :=
    integrable_finsetSum Finset.univ fun k _ ↦ (hInt_wz i k).const_mul (M j k)
  have h4 : Integrable (fun ω ↦ ∑ l : Fin q, (∑ k : Fin q, M j k * (z ω k * z ω l)) * M i l) P :=
    integrable_finsetSum Finset.univ fun l _ ↦
      (integrable_finsetSum Finset.univ fun k _ ↦ (hInt_zz k l).const_mul (M j k)).mul_const (M i l)
  let f1 : Ω → ℝ := fun ω ↦ w ω j * w ω i
  let f2 : Ω → ℝ := fun ω ↦ ∑ k : Fin q, w ω j * z ω k * M i k
  let f3 : Ω → ℝ := fun ω ↦ ∑ k : Fin q, M j k * (w ω i * z ω k)
  let f4 : Ω → ℝ := fun ω ↦ ∑ l : Fin q, (∑ k : Fin q, M j k * (z ω k * z ω l)) * M i l
  have hfun : (fun ω ↦ (Matrix.vecMulVec (w ω) (w ω) - Matrix.vecMulVec (w ω) (z ω) * Mᵀ -
      M * (Matrix.vecMulVec (w ω) (z ω))ᵀ + M * Matrix.vecMulVec (z ω) (z ω) * Mᵀ) j i) =
      ((f1 - f2) - f3) + f4 := by
    ext ω; simp only [f1, f2, f3, f4, Pi.add_apply, Pi.sub_apply, Matrix.add_apply,
      Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply]
  refine ⟨hfun ▸ (((hInt_ww j i).sub h2).sub h3).add h4, ?_⟩
  have heq2 : ∫ ω, f2 ω ∂P = ∑ k : Fin q, Φwz j k * M i k := by
    rw [integral_finsetSum Finset.univ fun k _ ↦ (hInt_wz j k).mul_const (M i k)]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [integral_mul_const, hΦ_wz j k]
  have heq3 : ∫ ω, f3 ω ∂P = ∑ k : Fin q, M j k * Φwz i k := by
    rw [integral_finsetSum Finset.univ fun k _ ↦ (hInt_wz i k).const_mul (M j k)]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [integral_const_mul, hΦ_wz i k]
  have heq4 : ∫ ω, f4 ω ∂P = ∑ l : Fin q, (∑ k : Fin q, M j k * Φzz k l) * M i l := by
    rw [integral_finsetSum Finset.univ fun l _ ↦
      (integrable_finsetSum Finset.univ fun k _ ↦ (hInt_zz k l).const_mul (M j k)).mul_const _]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [integral_mul_const,
      integral_finsetSum Finset.univ fun k _ ↦ (hInt_zz k l).const_mul (M j k)]
    exact congrArg (· * M i l) <| Finset.sum_congr rfl fun k _ ↦ by rw [integral_const_mul,
      hΦ_zz k l]
  rw [hfun]
  change ∫ ω, (((f1 - f2) - f3) ω + f4 ω) ∂P = _
  rw [integral_add (((hInt_ww j i).sub h2).sub h3) h4]
  change (∫ ω, ((f1 - f2) ω - f3 ω) ∂P) + ∫ ω, f4 ω ∂P = _
  rw [integral_sub ((hInt_ww j i).sub h2) h3]
  change (∫ ω, (f1 ω - f2 ω) ∂P) - ∫ ω, f3 ω ∂P + ∫ ω, f4 ω ∂P = _
  rw [integral_sub (hInt_ww j i) h2, hΦ_ww j i, heq2, heq3, heq4]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply]

private lemma integrable_quadratic_residual {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p q : ℕ} (Q : Matrix (Fin p) (Fin p) ℝ) (M : Matrix (Fin p) (Fin q) ℝ)
    (w : Ω → Fin p → ℝ) (z : Ω → Fin q → ℝ)
    (hInt_ww : ∀ i j, Integrable (fun ω ↦ w ω i * w ω j) P)
    (hInt_wz : ∀ i j, Integrable (fun ω ↦ w ω i * z ω j) P)
    (hInt_zz : ∀ i j, Integrable (fun ω ↦ z ω i * z ω j) P) :
    Integrable (fun ω ↦ (w ω - M *ᵥ z ω) ⬝ᵥ Q *ᵥ (w ω - M *ᵥ z ω)) P := by
  simp_rw [quadratic_residual_eq_trace_moments Q M, Matrix.trace, Matrix.diag, Matrix.mul_apply]
  exact integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
    ((integral_residualMomentMat M w z (Matrix.of fun a b ↦ ∫ ω, w ω a * w ω b ∂P)
      (Matrix.of fun a b ↦ ∫ ω, w ω a * z ω b ∂P) (Matrix.of fun a b ↦ ∫ ω, z ω a * z ω b ∂P)
      hInt_ww hInt_wz hInt_zz (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) j i).1).const_mul
      (Q i j)

/-- Expectation of a quadratic residual form expressed via second-moment matrices:
`𝔼[(w - M z)ᵀ Q (w - M z)] = tr(Q (Φ_ww - Φ_wz Mᵀ - M Φ_wzᵀ + M Φ_zz Mᵀ))`. -/
theorem integral_quadratic_residual {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p q : ℕ} (Q : Matrix (Fin p) (Fin p) ℝ) (M : Matrix (Fin p) (Fin q) ℝ)
    (w : Ω → Fin p → ℝ) (z : Ω → Fin q → ℝ)
    (Φww : Matrix (Fin p) (Fin p) ℝ)
    (Φwz : Matrix (Fin p) (Fin q) ℝ)
    (Φzz : Matrix (Fin q) (Fin q) ℝ)
    (hInt_ww : ∀ i j, Integrable (fun ω ↦ w ω i * w ω j) P)
    (hInt_wz : ∀ i j, Integrable (fun ω ↦ w ω i * z ω j) P)
    (hInt_zz : ∀ i j, Integrable (fun ω ↦ z ω i * z ω j) P)
    (hΦ_ww : ∀ i j, ∫ ω, w ω i * w ω j ∂P = Φww i j)
    (hΦ_wz : ∀ i j, ∫ ω, w ω i * z ω j ∂P = Φwz i j)
    (hΦ_zz : ∀ i j, ∫ ω, z ω i * z ω j ∂P = Φzz i j) :
    ∫ ω, (w ω - M *ᵥ z ω) ⬝ᵥ Q *ᵥ (w ω - M *ᵥ z ω) ∂P =
      (Q * (Φww - Φwz * Mᵀ - M * Φwzᵀ + M * Φzz * Mᵀ)).trace := by
  have hpoint : (fun ω ↦ (w ω - M *ᵥ z ω) ⬝ᵥ Q *ᵥ (w ω - M *ᵥ z ω)) = fun ω ↦
      (Q * (Matrix.vecMulVec (w ω) (w ω) - Matrix.vecMulVec (w ω) (z ω) * Mᵀ -
        M * (Matrix.vecMulVec (w ω) (z ω))ᵀ + M * Matrix.vecMulVec (z ω) (z ω) * Mᵀ)).trace :=
    funext fun ω ↦ quadratic_residual_eq_trace_moments Q M (w ω) (z ω)
  rw [hpoint]
  exact integral_trace_mul Q _ (Φww - Φwz * Mᵀ - M * Φwzᵀ + M * Φzz * Mᵀ)
    (fun j i ↦ (integral_residualMomentMat M w z Φww Φwz Φzz hInt_ww hInt_wz hInt_zz
      hΦ_ww hΦ_wz hΦ_zz j i).1)
    (fun j i ↦ (integral_residualMomentMat M w z Φww Φwz Φzz hInt_ww hInt_wz hInt_zz
      hΦ_ww hΦ_wz hΦ_zz j i).2)

/-- Connection between `remQFunction` and expected Gaussian log-likelihood residual quadratic
forms (`Final-FI-D-21-01970.tex:992, 1010-1016`): when `Φ_{1,t}, …, Φ_{5,t}` are the
entrywise second-moment matrices of `(x_{t+1}, x_t, y_{t+1})` under `P`, `remQFunction` equals
the expected state-transition and observation log-likelihood terms. -/
theorem remQFunction_eq_integral_residuals {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n m : ℕ} (N : ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin (m + n)) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ)
    (D : Matrix (Fin m) (Fin (m + n)) ℝ)
    (Rtilde : ℕ → Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    (Φ₁ Φ₂ Φ₃ : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (Φ₄ : ℕ → Matrix (Fin m) (Fin m) ℝ)
    (Φ₅ : ℕ → Matrix (Fin m) (Fin n) ℝ)
    (x : ℕ → Ω → Fin n → ℝ)
    (y : ℕ → Ω → Fin m → ℝ)
    (hInt₁ : ∀ t < N, ∀ i j, Integrable (fun ω ↦ x (t + 1) ω i * x (t + 1) ω j) P)
    (hInt₂ : ∀ t < N, ∀ i j, Integrable (fun ω ↦ x (t + 1) ω i * x t ω j) P)
    (hInt₃ : ∀ t < N, ∀ i j, Integrable (fun ω ↦ x t ω i * x t ω j) P)
    (hInt₄ : ∀ t < N, ∀ i j, Integrable (fun ω ↦ y (t + 1) ω i * y (t + 1) ω j) P)
    (hInt₅ : ∀ t < N, ∀ i j, Integrable (fun ω ↦ y (t + 1) ω i * x (t + 1) ω j) P)
    (hΦ₁ : ∀ t < N, ∀ i j, ∫ ω, x (t + 1) ω i * x (t + 1) ω j ∂P = Φ₁ t i j)
    (hΦ₂ : ∀ t < N, ∀ i j, ∫ ω, x (t + 1) ω i * x t ω j ∂P = Φ₂ t i j)
    (hΦ₃ : ∀ t < N, ∀ i j, ∫ ω, x t ω i * x t ω j ∂P = Φ₃ t i j)
    (hΦ₄ : ∀ t < N, ∀ i j, ∫ ω, y (t + 1) ω i * y (t + 1) ω j ∂P = Φ₄ t i j)
    (hΦ₅ : ∀ t < N, ∀ i j, ∫ ω, y (t + 1) ω i * x (t + 1) ω j ∂P = Φ₅ t i j) :
    remQFunction N A B C D Rtilde Φ₁ Φ₂ Φ₃ Φ₄ Φ₅ =
      -(1 / 2 : ℝ) * ∑ t ∈ Finset.range N,
        (Real.log ((2 * Real.pi) • (B * Rtilde t * Bᵀ)).det +
          ∫ ω, (x (t + 1) ω - A *ᵥ x t ω) ⬝ᵥ
            (B * Rtilde t * Bᵀ)⁻¹ *ᵥ (x (t + 1) ω - A *ᵥ x t ω) ∂P) -
      (1 / 2 : ℝ) * ∑ t ∈ Finset.range N,
        (Real.log ((2 * Real.pi) • (D * Rtilde (t + 1) * Dᵀ)).det +
          ∫ ω, (y (t + 1) ω - C *ᵥ x (t + 1) ω) ⬝ᵥ
            (D * Rtilde (t + 1) * Dᵀ)⁻¹ *ᵥ (y (t + 1) ω - C *ᵥ x (t + 1) ω) ∂P) := by
  rw [remQFunction_def, Matrix.trace_sum, Matrix.trace_sum]
  have hsum₁ : (∑ t ∈ Finset.range N,
      ((B * Rtilde t * Bᵀ)⁻¹ * (Φ₁ t - Φ₂ t * Aᵀ - A * (Φ₂ t)ᵀ + A * Φ₃ t * Aᵀ)).trace) =
      ∑ t ∈ Finset.range N, ∫ ω, (x (t + 1) ω - A *ᵥ x t ω) ⬝ᵥ
        (B * Rtilde t * Bᵀ)⁻¹ *ᵥ (x (t + 1) ω - A *ᵥ x t ω) ∂P :=
    Finset.sum_congr rfl fun t ht ↦
      (integral_quadratic_residual ((B * Rtilde t * Bᵀ)⁻¹) A (x (t + 1)) (x t)
        (Φ₁ t) (Φ₂ t) (Φ₃ t) (hInt₁ t (Finset.mem_range.mp ht))
        (hInt₂ t (Finset.mem_range.mp ht)) (hInt₃ t (Finset.mem_range.mp ht))
        (hΦ₁ t (Finset.mem_range.mp ht)) (hΦ₂ t (Finset.mem_range.mp ht))
        (hΦ₃ t (Finset.mem_range.mp ht))).symm
  have hsum₂ : (∑ t ∈ Finset.range N,
      ((D * Rtilde (t + 1) * Dᵀ)⁻¹ *
        (Φ₄ t - C * (Φ₅ t)ᵀ - Φ₅ t * Cᵀ + C * Φ₁ t * Cᵀ)).trace) =
      ∑ t ∈ Finset.range N, ∫ ω, (y (t + 1) ω - C *ᵥ x (t + 1) ω) ⬝ᵥ
        (D * Rtilde (t + 1) * Dᵀ)⁻¹ *ᵥ (y (t + 1) ω - C *ᵥ x (t + 1) ω) ∂P :=
    Finset.sum_congr rfl fun t ht ↦ by
      have htN : t < N := Finset.mem_range.mp ht
      rw [sub_right_comm (Φ₄ t) (C * (Φ₅ t)ᵀ) (Φ₅ t * Cᵀ)]
      exact (integral_quadratic_residual ((D * Rtilde (t + 1) * Dᵀ)⁻¹) C (y (t + 1)) (x (t + 1))
        (Φ₄ t) (Φ₅ t) (Φ₁ t) (hInt₄ t htN) (hInt₅ t htN) (hInt₁ t htN)
        (hΦ₄ t htN) (hΦ₅ t htN) (hΦ₁ t htN)).symm
  rw [hsum₁, hsum₂, Finset.sum_add_distrib, Finset.sum_add_distrib]
  ring

private lemma log_multivariateGaussianPDFReal_zero {p : ℕ}
    {Q : Matrix (Fin p) (Fin p) ℝ} (hQ : Q.PosDef) (v : Fin p → ℝ) :
    Real.log (TauCeti.Probability.multivariateGaussianPDFReal 0 Q (WithLp.toLp 2 v)) =
      -(1 / 2 : ℝ) * Real.log ((2 * Real.pi) • Q).det - (1 / 2 : ℝ) * (v ⬝ᵥ Q⁻¹ *ᵥ v) := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hdet : 0 < Q.det := hQ.det_pos
  have hsmul_det : ((2 * Real.pi) • Q).det = (2 * Real.pi) ^ p * Q.det := by
    rw [Matrix.det_smul, Fintype.card_fin]
  have hinner : ⟪WithLp.toLp 2 v - 0, Q⁻¹.toEuclideanLin (WithLp.toLp 2 v - 0)⟫ =
      v ⬝ᵥ Q⁻¹ *ᵥ v := by
    rw [sub_zero]; simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm]; rfl
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def, Fintype.card_fin]; dsimp only
  rw [Real.log_mul (by positivity) (Real.exp_ne_zero _),
    Real.log_mul (by positivity) (Real.rpow_pos_of_pos hdet _).ne',
    Real.log_rpow hpi, Real.log_rpow hdet, Real.log_exp, hinner, hsmul_det,
    Real.log_mul (by positivity) hdet.ne', Real.log_pow]
  ring

private lemma integral_log_multivariateGaussianPDFReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p q : ℕ}
    {Q : Matrix (Fin p) (Fin p) ℝ} (hQ : Q.PosDef) (M : Matrix (Fin p) (Fin q) ℝ)
    (w : Ω → Fin p → ℝ) (z : Ω → Fin q → ℝ)
    (hInt_ww : ∀ i j, Integrable (fun ω ↦ w ω i * w ω j) P)
    (hInt_wz : ∀ i j, Integrable (fun ω ↦ w ω i * z ω j) P)
    (hInt_zz : ∀ i j, Integrable (fun ω ↦ z ω i * z ω j) P) :
    ∫ ω, Real.log (TauCeti.Probability.multivariateGaussianPDFReal 0 Q
        (WithLp.toLp 2 (w ω - M *ᵥ z ω))) ∂P =
      -(1 / 2 : ℝ) * (Real.log ((2 * Real.pi) • Q).det +
        ∫ ω, (w ω - M *ᵥ z ω) ⬝ᵥ Q⁻¹ *ᵥ (w ω - M *ᵥ z ω) ∂P) := by
  have hquad := integrable_quadratic_residual Q⁻¹ M w z hInt_ww hInt_wz hInt_zz
  have hpt : (fun ω ↦ Real.log (TauCeti.Probability.multivariateGaussianPDFReal 0 Q
      (WithLp.toLp 2 (w ω - M *ᵥ z ω)))) =
      fun ω ↦ -(1 / 2 : ℝ) * Real.log ((2 * Real.pi) • Q).det -
        (1 / 2 : ℝ) * ((w ω - M *ᵥ z ω) ⬝ᵥ Q⁻¹ *ᵥ (w ω - M *ᵥ z ω)) :=
    funext fun ω ↦ log_multivariateGaussianPDFReal_zero hQ (w ω - M *ᵥ z ω)
  rw [hpt, integral_sub (integrable_const _) (hquad.const_mul _),
    integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul,
    integral_const_mul]
  ring

/-- Exact expected Gaussian log-likelihood characterization of `remQFunction`
(Section 7, `Final-FI-D-21-01970.tex:992, 1009-1016`): under any probability measure `P` whose
second-moment matrices of `(x_{t+1}, x_t, y_{t+1})` equal `Φ_{1,t}, …, Φ_{5,t}`, and any model
`M' : StateSpaceModel n m` with positive-definite driving noise covariances `R̃_t > 0` (`t ≤ N`),
`remQFunction` equals the sum of expected Gaussian log-densities over `t ∈ [0, N - 1]`. -/
theorem remQFunction_eq_integral_logPDF {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n m : ℕ} (N : ℕ)
    (M' : StateSpaceModel n m)
    (Rtilde : ℕ → Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    (hR : ∀ t ≤ N, (Rtilde t).PosDef)
    (Φ₁ Φ₂ Φ₃ : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (Φ₄ : ℕ → Matrix (Fin m) (Fin m) ℝ)
    (Φ₅ : ℕ → Matrix (Fin m) (Fin n) ℝ)
    (x : ℕ → Ω → Fin n → ℝ)
    (y : ℕ → Ω → Fin m → ℝ)
    (hInt₁ : ∀ t < N, ∀ i j, Integrable (fun ω ↦ x (t + 1) ω i * x (t + 1) ω j) P)
    (hInt₂ : ∀ t < N, ∀ i j, Integrable (fun ω ↦ x (t + 1) ω i * x t ω j) P)
    (hInt₃ : ∀ t < N, ∀ i j, Integrable (fun ω ↦ x t ω i * x t ω j) P)
    (hInt₄ : ∀ t < N, ∀ i j, Integrable (fun ω ↦ y (t + 1) ω i * y (t + 1) ω j) P)
    (hInt₅ : ∀ t < N, ∀ i j, Integrable (fun ω ↦ y (t + 1) ω i * x (t + 1) ω j) P)
    (hΦ₁ : ∀ t < N, ∀ i j, ∫ ω, x (t + 1) ω i * x (t + 1) ω j ∂P = Φ₁ t i j)
    (hΦ₂ : ∀ t < N, ∀ i j, ∫ ω, x (t + 1) ω i * x t ω j ∂P = Φ₂ t i j)
    (hΦ₃ : ∀ t < N, ∀ i j, ∫ ω, x t ω i * x t ω j ∂P = Φ₃ t i j)
    (hΦ₄ : ∀ t < N, ∀ i j, ∫ ω, y (t + 1) ω i * y (t + 1) ω j ∂P = Φ₄ t i j)
    (hΦ₅ : ∀ t < N, ∀ i j, ∫ ω, y (t + 1) ω i * x (t + 1) ω j ∂P = Φ₅ t i j) :
    remQFunction N M'.A M'.B M'.C M'.D Rtilde Φ₁ Φ₂ Φ₃ Φ₄ Φ₅ =
      ∑ t ∈ Finset.range N,
        ((∫ ω, Real.log (TauCeti.Probability.multivariateGaussianPDFReal 0
            (M'.B * Rtilde t * M'.Bᵀ) (WithLp.toLp 2 (x (t + 1) ω - M'.A *ᵥ x t ω))) ∂P) +
         (∫ ω, Real.log (TauCeti.Probability.multivariateGaussianPDFReal 0
            (M'.D * Rtilde (t + 1) * M'.Dᵀ)
            (WithLp.toLp 2 (y (t + 1) ω - M'.C *ᵥ x (t + 1) ω))) ∂P)) := by
  rw [remQFunction_eq_integral_residuals N M'.A M'.B M'.C M'.D Rtilde Φ₁ Φ₂ Φ₃ Φ₄ Φ₅ x y
    hInt₁ hInt₂ hInt₃ hInt₄ hInt₅ hΦ₁ hΦ₂ hΦ₃ hΦ₄ hΦ₅, Finset.mul_sum, Finset.mul_sum]
  have h1 : (∑ t ∈ Finset.range N, -(1 / 2 : ℝ) *
      (Real.log ((2 * Real.pi) • (M'.B * Rtilde t * M'.Bᵀ)).det +
        ∫ ω, (x (t + 1) ω - M'.A *ᵥ x t ω) ⬝ᵥ
          (M'.B * Rtilde t * M'.Bᵀ)⁻¹ *ᵥ (x (t + 1) ω - M'.A *ᵥ x t ω) ∂P)) =
      ∑ t ∈ Finset.range N, ∫ ω, Real.log (TauCeti.Probability.multivariateGaussianPDFReal 0
        (M'.B * Rtilde t * M'.Bᵀ) (WithLp.toLp 2 (x (t + 1) ω - M'.A *ᵥ x t ω))) ∂P :=
    Finset.sum_congr rfl fun t ht ↦ by
      have htN : t < N := Finset.mem_range.mp ht
      have hBR := posDef_mul_mul_transpose_of_posDef_BBt (hR t htN.le) M'.posDef_BBt
      exact (integral_log_multivariateGaussianPDFReal hBR M'.A (x (t + 1)) (x t)
        (hInt₁ t htN) (hInt₂ t htN) (hInt₃ t htN)).symm
  have h2 : (∑ t ∈ Finset.range N, (1 / 2 : ℝ) *
      (Real.log ((2 * Real.pi) • (M'.D * Rtilde (t + 1) * M'.Dᵀ)).det +
        ∫ ω, (y (t + 1) ω - M'.C *ᵥ x (t + 1) ω) ⬝ᵥ
          (M'.D * Rtilde (t + 1) * M'.Dᵀ)⁻¹ *ᵥ (y (t + 1) ω - M'.C *ᵥ x (t + 1) ω) ∂P)) =
      ∑ t ∈ Finset.range N, -(∫ ω, Real.log (TauCeti.Probability.multivariateGaussianPDFReal 0
        (M'.D * Rtilde (t + 1) * M'.Dᵀ)
        (WithLp.toLp 2 (y (t + 1) ω - M'.C *ᵥ x (t + 1) ω))) ∂P) :=
    Finset.sum_congr rfl fun t ht ↦ by
      have htN : t < N := Finset.mem_range.mp ht
      have hDR := posDef_mul_mul_transpose_of_posDef_BBt (hR (t + 1) htN) M'.posDef_DDt
      rw [integral_log_multivariateGaussianPDFReal hDR M'.C (y (t + 1)) (x (t + 1))
        (hInt₄ t htN) (hInt₅ t htN) (hInt₁ t htN)]
      ring
  rw [h1, h2]
  simp_rw [Finset.sum_neg_distrib, sub_neg_eq_add]
  exact (Finset.sum_add_distrib).symm

/-! ### 4. End-to-End Finite-Horizon Gaussian Trajectory Characterization -/

/-- Canonical finite-horizon sample space `ℝ^{(L+1)n} × (Fin (N + 1) → ℝ^{m+n})` carrying the
initial augmented state `ξ_0` and the normalized white Gaussian driving noise sequence
`ε_0, …, ε_N`. -/
abbrev LfHorizonSpace (L n m N : ℕ) : Type :=
  EuclideanSpace ℝ (AugIdx L n) × (Fin (N + 1) → EuclideanSpace ℝ (Fin (m + n)))

/-- Canonical finite-horizon product probability measure
`N(ξ̂_0, Ṽ_0) ⊗ ∏_{t=0}^N N(0, I_{m+n})` on `LfHorizonSpace L n m N`. -/
noncomputable def lfHorizonMeasure {L n m : ℕ} (N : ℕ)
    (ξHat₀ : EuclideanSpace ℝ (AugIdx L n))
    (V₀ : Matrix (AugIdx L n) (AugIdx L n) ℝ) :
    Measure (LfHorizonSpace L n m N) :=
  (multivariateGaussian ξHat₀ V₀).prod
    (Measure.pi fun _ : Fin (N + 1) ↦ multivariateGaussian 0 1)

/-- Defining equation for `lfHorizonMeasure`. -/
theorem lfHorizonMeasure_def {L n m : ℕ} (N : ℕ)
    (ξHat₀ : EuclideanSpace ℝ (AugIdx L n))
    (V₀ : Matrix (AugIdx L n) (AugIdx L n) ℝ) :
    lfHorizonMeasure (m := m) N ξHat₀ V₀ =
      (multivariateGaussian ξHat₀ V₀).prod
        (Measure.pi fun _ : Fin (N + 1) ↦ multivariateGaussian 0 1) := by rfl

/-- `lfHorizonMeasure` is a probability measure. -/
instance instIsProbabilityMeasureLfHorizonMeasure {L n m : ℕ} (N : ℕ)
    (ξHat₀ : EuclideanSpace ℝ (AugIdx L n))
    (V₀ : Matrix (AugIdx L n) (AugIdx L n) ℝ) :
    IsProbabilityMeasure (lfHorizonMeasure (m := m) N ξHat₀ V₀) := by
  rw [lfHorizonMeasure_def]
  infer_instance

private lemma indepFun_prod_left {Ω₁ Ω₂ α β γ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {μ : Measure Ω₁} {ν : Measure Ω₂} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : Ω₁ → α} {Y₁ : Ω₂ → β} {Y₂ : Ω₂ → γ}
    (hX : Measurable X) (hY₁ : Measurable Y₁) (hY₂ : Measurable Y₂) (hInd : IndepFun Y₁ Y₂ ν) :
    IndepFun (fun ω : Ω₁ × Ω₂ ↦ (X ω.1, Y₁ ω.2)) (fun ω : Ω₁ × Ω₂ ↦ Y₂ ω.2) (μ.prod ν) := by
  rw [indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)]
  have hL : (μ.prod ν).map (fun ω : Ω₁ × Ω₂ ↦ ((X ω.1, Y₁ ω.2), Y₂ ω.2)) =
      ((μ.map X).prod (ν.map Y₁)).prod (ν.map Y₂) := by
    rw [show (fun ω : Ω₁ × Ω₂ ↦ ((X ω.1, Y₁ ω.2), Y₂ ω.2)) =
        MeasurableEquiv.prodAssoc.symm ∘ Prod.map X (fun ω₂ ↦ (Y₁ ω₂, Y₂ ω₂)) from rfl,
      ← Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable (by fun_prop),
      ← Measure.map_prod_map μ ν hX (hY₁.prodMk hY₂),
      hInd.map_prod_eq_prod_map_map hY₁.aemeasurable hY₂.aemeasurable, ← Measure.prodAssoc_prod,
      Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
        MeasurableEquiv.prodAssoc.measurable]
    simp only [MeasurableEquiv.symm_comp_self, Measure.map_id]
  have hR1 : (μ.prod ν).map (fun ω : Ω₁ × Ω₂ ↦ (X ω.1, Y₁ ω.2)) =
      (μ.map X).prod (ν.map Y₁) := by
    rw [show (fun ω : Ω₁ × Ω₂ ↦ (X ω.1, Y₁ ω.2)) = Prod.map X Y₁ from rfl,
      ← Measure.map_prod_map μ ν hX hY₁]
  have hR2 : (μ.prod ν).map (fun ω : Ω₁ × Ω₂ ↦ Y₂ ω.2) = ν.map Y₂ := by
    rw [show (fun ω : Ω₁ × Ω₂ ↦ Y₂ ω.2) = Y₂ ∘ Prod.snd from rfl,
      ← Measure.map_map hY₂ measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]
  rw [hL, hR1, hR2]

private noncomputable def lfJointErrorPrefix {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (G G' : ℕ → Matrix (AugIdx L n) (Fin m) ℝ) (S : ℕ → Matrix (Fin (m + n)) (AugIdx L n) ℝ)
    (Lfac : ℕ → Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    (ξHat₀ : EuclideanSpace ℝ (AugIdx L n)) :
    (k : ℕ) → EuclideanSpace ℝ (AugIdx L n) × (Fin k → EuclideanSpace ℝ (Fin (m + n))) →
      EuclideanSpace ℝ (LFIdx L n)
  | 0, p => EuclideanSpace.sumEquivProd.symm (p.1 - ξHat₀, p.1 - ξHat₀)
  | k + 1, p =>
    (lfClosedLoopA M L (G k) (G' k) (S k)).toEuclideanLin
        (lfJointErrorPrefix M L G G' S Lfac ξHat₀ k
          (p.1, fun i : Fin k ↦ p.2 ⟨i.1, Nat.lt_succ_of_lt i.2⟩)) +
      (lfClosedLoopB M L (G k) (G' k) (Lfac k)).toEuclideanLin (p.2 ⟨k, Nat.lt_succ_self k⟩)

private lemma continuous_lfJointErrorPrefix {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (G G' : ℕ → Matrix (AugIdx L n) (Fin m) ℝ) (S : ℕ → Matrix (Fin (m + n)) (AugIdx L n) ℝ)
    (Lfac : ℕ → Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    (ξHat₀ : EuclideanSpace ℝ (AugIdx L n)) (k : ℕ) :
    Continuous (lfJointErrorPrefix M L G G' S Lfac ξHat₀ k) := by
  induction k with
  | zero =>
    exact EuclideanSpace.sumEquivProd.symm.continuous.comp
      ((continuous_fst.sub continuous_const).prodMk (continuous_fst.sub continuous_const))
  | succ k ih =>
    have hpPrev : Continuous (fun p : EuclideanSpace ℝ (AugIdx L n) ×
        (Fin (k + 1) → EuclideanSpace ℝ (Fin (m + n))) ↦
        (p.1, fun i : Fin k ↦ p.2 ⟨i.1, Nat.lt_succ_of_lt i.2⟩)) :=
      continuous_fst.prodMk (continuous_pi fun _ ↦ (continuous_apply _).comp continuous_snd)
    exact
      ((lfClosedLoopA M L (G k) (G' k) (S k)).toEuclideanLin.continuous_of_finiteDimensional.comp
        (ih.comp hpPrev)).add
      ((lfClosedLoopB M L (G k) (G' k) (Lfac k)).toEuclideanLin.continuous_of_finiteDimensional.comp
        ((continuous_apply _).comp continuous_snd))

private lemma lfJointError_eq_prefix {n m : ℕ} (M : StateSpaceModel n m) (L N : ℕ)
    (G G' : ℕ → Matrix (AugIdx L n) (Fin m) ℝ) (S : ℕ → Matrix (Fin (m + n)) (AugIdx L n) ℝ)
    (Lfac : ℕ → Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    (ξHat₀ : EuclideanSpace ℝ (AugIdx L n)) (ω : LfHorizonSpace L n m N) :
    ∀ (k : ℕ) (hk : k ≤ N + 1),
      let ε : ℕ → EuclideanSpace ℝ (Fin (m + n)) :=
        fun t ↦ if ht : t < N + 1 then ω.2 ⟨t, ht⟩ else 0
      let η₀ := EuclideanSpace.sumEquivProd.symm (ω.1, ω.1 - ξHat₀)
      let η := lfStateTraj M L G S Lfac η₀ ε
      let ξHat' := arbitrarySmootherTraj M L G' ξHat₀ (lfOutputTraj M L G S Lfac η₀ ε)
      EuclideanSpace.sumEquivProd.symm (lfXi (η k) - ξHat' k, lfErr (η k)) =
        lfJointErrorPrefix M L G G' S Lfac ξHat₀ k
          (ω.1, fun i : Fin k ↦ ω.2 ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩) := by
  intro k
  induction k with
  | zero => intro _; dsimp only; ext i; cases i <;> simp [lfJointErrorPrefix]
  | succ k ih =>
    intro hk
    have hrec := arbitrarySmoother_closedLoop_error M L G G' S Lfac
      (EuclideanSpace.sumEquivProd.symm (ω.1, ω.1 - ξHat₀)) ξHat₀
      (fun t ↦ if ht : t < N + 1 then ω.2 ⟨t, ht⟩ else 0) k
    dsimp only at hrec ⊢
    rw [hrec, ih (Nat.le_of_succ_le hk)]
    simp only [lfJointErrorPrefix, Nat.lt_of_succ_le hk, ↓reduceDIte]

/-- Unconditional end-to-end Gaussian trajectory characterization on the canonical finite-horizon
product probability space (`Final-FI-D-21-01970.tex:855-876, 1005-1006`):
under `P = N(ξ̂_0, Ṽ_0) ⊗ ∏_{t=0}^N N(0, I)`, for every `t ≤ N + 1` the joint error `ζ_t` has law
`N(0, Π_t)` and the lag-`L` smoothing error `e'_{t-L+1} = H̃(ξ_t - ξ̂'_t)` is zero-mean Gaussian
with covariance `H̃ Π̃_t H̃ᵀ`, and for every `t ≤ N` the least-favorable driving noise
`ṽ_t = S̃_t ẽ_t + L_t ε_t` is zero-mean Gaussian with covariance `R̃_t`. -/
theorem hasLaw_lfHorizon_smoothingError_and_drivingNoise {n m : ℕ}
    (M : StateSpaceModel n m) (L N : ℕ)
    (G G' : ℕ → Matrix (AugIdx L n) (Fin m) ℝ)
    (S : ℕ → Matrix (Fin (m + n)) (AugIdx L n) ℝ)
    (Lfac : ℕ → Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    (ξHat₀ : EuclideanSpace ℝ (AugIdx L n))
    {V₀ : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hV₀ : V₀.PosSemidef) :
    let P : Measure (LfHorizonSpace L n m N) := lfHorizonMeasure N ξHat₀ V₀
    let ξ₀ : LfHorizonSpace L n m N → EuclideanSpace ℝ (AugIdx L n) := fun ω ↦ ω.1
    let ε : ℕ → LfHorizonSpace L n m N → EuclideanSpace ℝ (Fin (m + n)) :=
      fun t ω ↦ if ht : t < N + 1 then ω.2 ⟨t, ht⟩ else 0
    let η₀ : LfHorizonSpace L n m N → EuclideanSpace ℝ (LFIdx L n) :=
      fun ω ↦ EuclideanSpace.sumEquivProd.symm (ξ₀ ω, ξ₀ ω - ξHat₀)
    let η : LfHorizonSpace L n m N → ℕ → EuclideanSpace ℝ (LFIdx L n) :=
      fun ω ↦ lfStateTraj M L G S Lfac (η₀ ω) (fun t ↦ ε t ω)
    let y : LfHorizonSpace L n m N → ℕ → EuclideanSpace ℝ (Fin m) :=
      fun ω ↦ lfOutputTraj M L G S Lfac (η₀ ω) (fun t ↦ ε t ω)
    let ξHat' : LfHorizonSpace L n m N → ℕ → EuclideanSpace ℝ (AugIdx L n) :=
      fun ω ↦ arbitrarySmootherTraj M L G' ξHat₀ (y ω)
    let ζ : ℕ → LfHorizonSpace L n m N → EuclideanSpace ℝ (LFIdx L n) :=
      fun t ω ↦ EuclideanSpace.sumEquivProd.symm (lfXi (η ω t) - ξHat' ω t, lfErr (η ω t))
    (∀ t ≤ N + 1,
      HasLaw (ζ t) (multivariateGaussian 0 (lfLyapunovCov M L G G' S Lfac V₀ t)) P ∧
      HasLaw (fun ω ↦ (augH L n).toEuclideanLin (lfXi (ζ t ω)))
        (multivariateGaussian 0 (lfSmoothingErrorCov (lfLyapunovCov M L G G' S Lfac V₀ t))) P ∧
      (∫ ω, (augH L n).toEuclideanLin (lfXi (ζ t ω)) ∂P = 0) ∧
      TauCeti.covMatrix (P.map (fun ω ↦ (augH L n).toEuclideanLin (lfXi (ζ t ω)))) =
        lfSmoothingErrorCov (lfLyapunovCov M L G G' S Lfac V₀ t)) ∧
    (∀ t ≤ N,
      HasLaw (fun ω ↦ (S t).toEuclideanLin (lfErr (ζ t ω)) + (Lfac t).toEuclideanLin (ε t ω))
        (multivariateGaussian 0
          (lfDrivingNoiseCov (S t) (Lfac t) (lfLyapunovCov M L G G' S Lfac V₀ t))) P ∧
      (∫ ω, ((S t).toEuclideanLin (lfErr (ζ t ω)) + (Lfac t).toEuclideanLin (ε t ω)) ∂P = 0) ∧
      TauCeti.covMatrix
          (P.map (fun ω ↦
            (S t).toEuclideanLin (lfErr (ζ t ω)) + (Lfac t).toEuclideanLin (ε t ω))) =
        lfDrivingNoiseCov (S t) (Lfac t) (lfLyapunovCov M L G G' S Lfac V₀ t)) := by
  intro P ξ₀ ε η₀ η y ξHat' ζ
  let μ₀ := multivariateGaussian ξHat₀ V₀
  let ν : Measure (Fin (N + 1) → EuclideanSpace ℝ (Fin (m + n))) :=
    Measure.pi fun _ ↦ multivariateGaussian 0 1
  have hP_eq : P = μ₀.prod ν := lfHorizonMeasure_def N ξHat₀ V₀
  have hξ₀_law : HasLaw ξ₀ μ₀ P := ⟨measurable_fst.aemeasurable, by
    rw [hP_eq, show ξ₀ = Prod.fst from rfl, Measure.map_fst_prod, measure_univ, one_smul]⟩
  have hζ₀_law : HasLaw (ζ 0) (multivariateGaussian 0 (lfLyapunovInit V₀)) P := by
    have hfun : (fun ω ↦ EuclideanSpace.sumEquivProd.symm (ξ₀ ω - ξHat₀, ξ₀ ω - ξHat₀)) = ζ 0 := by
      ext ω i; cases i <;> simp [ζ, η, η₀, ξHat']
    exact hfun ▸ hasLaw_jointError_init hV₀ hξ₀_law
  have hε_law : ∀ t ≤ N, HasLaw (ε t) (multivariateGaussian 0 1) P := fun t htN ↦ by
    have ht : t < N + 1 := Nat.lt_succ_of_le htN
    have hmp := hP_eq ▸
      (measurePreserving_eval (fun _ : Fin (N + 1) ↦ multivariateGaussian 0 1) ⟨t, ht⟩).comp
        measurePreserving_snd
    have hfun : (fun ω : LfHorizonSpace L n m N ↦ ω.2 ⟨t, ht⟩) = ε t := by
      ext ω i; dsimp only [ε]; split_ifs; rfl
    exact hfun ▸ ⟨hmp.measurable.aemeasurable, hmp.map_eq⟩
  have hInd_law : ∀ t ≤ N, IndepFun (ζ t) (ε t) P := fun t htN ↦ by
    have ht : t < N + 1 := Nat.lt_succ_of_le htN
    have h_iindep := ProbabilityTheory.iIndepFun_pi
      (fun (_ : Fin (N + 1)) ↦ (measurable_id : Measurable fun x :
        EuclideanSpace ℝ (Fin (m + n)) ↦ x).aemeasurable) (μ := fun _ ↦ multivariateGaussian 0 1)
    let Sset := Finset.univ.filter (fun i : Fin (N + 1) ↦ i.val < t)
    let Tset : Finset (Fin (N + 1)) := {⟨t, ht⟩}
    have hST : Disjoint Sset Tset := by simp [Sset, Tset, Finset.disjoint_singleton_right]
    have h_finset := h_iindep.indepFun_finset Sset Tset hST (fun i ↦ measurable_pi_apply i)
    let φ : (Sset → EuclideanSpace ℝ (Fin (m + n))) → Fin t → EuclideanSpace ℝ (Fin (m + n)) :=
      fun f i ↦ f ⟨⟨i.1, Nat.lt_trans i.2 ht⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩⟩
    let ψ : (Tset → EuclideanSpace ℝ (Fin (m + n))) → EuclideanSpace ℝ (Fin (m + n)) :=
      fun f ↦ f ⟨⟨t, ht⟩, Finset.mem_singleton_self _⟩
    let prefixPi : (Fin (N + 1) → EuclideanSpace ℝ (Fin (m + n))) →
        Fin t → EuclideanSpace ℝ (Fin (m + n)) :=
      fun ω₂ i ↦ ω₂ ⟨i.1, Nat.lt_trans i.2 ht⟩
    have h_comp := (hP_eq ▸ indepFun_prod_left measurable_id
      (by fun_prop : Measurable prefixPi)
      (by fun_prop : Measurable fun ω₂ : Fin (N + 1) → EuclideanSpace ℝ (Fin (m + n)) ↦
        ω₂ ⟨t, ht⟩)
      (h_finset.comp (by fun_prop : Measurable φ) (by fun_prop : Measurable ψ))).comp
      (continuous_lfJointErrorPrefix M L G G' S Lfac ξHat₀ t).measurable measurable_id
    have hζ_eq : (lfJointErrorPrefix M L G G' S Lfac ξHat₀ t ∘
        fun ω : LfHorizonSpace L n m N ↦ (id ω.1, prefixPi ω.2)) = ζ t := by
      ext ω i; exact congrArg (fun v : EuclideanSpace ℝ (LFIdx L n) ↦ v i)
        (lfJointError_eq_prefix M L N G G' S Lfac ξHat₀ ω t (Nat.le_succ_of_le htN)).symm
    have hε_eq : (id ∘ fun ω : LfHorizonSpace L n m N ↦ ω.2 ⟨t, ht⟩) = ε t := by
      ext ω i; dsimp only [Function.comp_apply, id_eq, ε]; split_ifs; rfl
    rwa [hζ_eq, hε_eq] at h_comp
  have hζ_law : ∀ t ≤ N + 1,
      HasLaw (ζ t) (multivariateGaussian 0 (lfLyapunovCov M L G G' S Lfac V₀ t)) P :=
    fun t ht ↦ hasLaw_jointError_le M L N G G' S Lfac hV₀ hζ₀_law hε_law hInd_law
      (fun t _ ω ↦ arbitrarySmoother_closedLoop_error M L G G' S Lfac (η₀ ω) ξHat₀
        (fun s ↦ ε s ω) t) ht
  have hPi := posSemidef_lfLyapunovCov M L G G' S Lfac hV₀
  exact ⟨fun t ht ↦ ⟨hζ_law t ht, hasLaw_smoothingError (hPi t) (hζ_law t ht),
      mean_smoothingError_eq_zero (hPi t) (hζ_law t ht),
      covMatrix_smoothingError (hPi t) (hζ_law t ht)⟩,
    fun t ht ↦ ⟨hasLaw_lfDrivingNoise (S t) (Lfac t) (hPi t) (hζ_law t (Nat.le_succ_of_le ht))
        (hε_law t ht) (hInd_law t ht),
      mean_lfDrivingNoise_eq_zero (S t) (Lfac t) (hPi t) (hζ_law t (Nat.le_succ_of_le ht))
        (hε_law t ht) (hInd_law t ht),
      covMatrix_lfDrivingNoise (S t) (Lfac t) (hPi t) (hζ_law t (Nat.le_succ_of_le ht))
        (hε_law t ht) (hInd_law t ht)⟩⟩

/-- Specialization of `hasLaw_lfHorizon_smoothingError_and_drivingNoise` to Algorithm 1 and
Algorithm 3 (`G := rflsGainSeq M L V₀ c`, `S := lfNoiseGain M L G θ N`,
`Lfac := lfNoiseFactor M L G θ N`): under `V₀ > 0` and `∀ t, 0 ≤ c t`, every smoothing error is
zero-mean Gaussian with covariance `H̃ Π̃_t H̃ᵀ` and every least-favorable driving noise is
zero-mean Gaussian with positive-definite covariance `R̃_t > 0` (`t ≤ N`). -/
theorem hasLaw_lfHorizon_rfls {n m : ℕ} [NeZero n]
    (M : StateSpaceModel n m) (L N : ℕ)
    (G' : ℕ → Matrix (AugIdx L n) (Fin m) ℝ)
    (ξHat₀ : EuclideanSpace ℝ (AugIdx L n))
    {V₀ : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hV₀ : V₀.PosDef)
    {c : ℕ → ℝ} (hc : ∀ t, 0 ≤ c t) :
    let G := rflsGainSeq M L V₀ c
    let θ := rflsThetaSeq M L V₀ c
    let S := lfNoiseGain M L G θ N
    let Lfac := lfNoiseFactor M L G θ N
    let P : Measure (LfHorizonSpace L n m N) := lfHorizonMeasure N ξHat₀ V₀
    let ξ₀ : LfHorizonSpace L n m N → EuclideanSpace ℝ (AugIdx L n) := fun ω ↦ ω.1
    let ε : ℕ → LfHorizonSpace L n m N → EuclideanSpace ℝ (Fin (m + n)) :=
      fun t ω ↦ if ht : t < N + 1 then ω.2 ⟨t, ht⟩ else 0
    let η₀ : LfHorizonSpace L n m N → EuclideanSpace ℝ (LFIdx L n) :=
      fun ω ↦ EuclideanSpace.sumEquivProd.symm (ξ₀ ω, ξ₀ ω - ξHat₀)
    let η : LfHorizonSpace L n m N → ℕ → EuclideanSpace ℝ (LFIdx L n) :=
      fun ω ↦ lfStateTraj M L G S Lfac (η₀ ω) (fun t ↦ ε t ω)
    let y : LfHorizonSpace L n m N → ℕ → EuclideanSpace ℝ (Fin m) :=
      fun ω ↦ lfOutputTraj M L G S Lfac (η₀ ω) (fun t ↦ ε t ω)
    let ξHat' : LfHorizonSpace L n m N → ℕ → EuclideanSpace ℝ (AugIdx L n) :=
      fun ω ↦ arbitrarySmootherTraj M L G' ξHat₀ (y ω)
    let ζ : ℕ → LfHorizonSpace L n m N → EuclideanSpace ℝ (LFIdx L n) :=
      fun t ω ↦ EuclideanSpace.sumEquivProd.symm (lfXi (η ω t) - ξHat' ω t, lfErr (η ω t))
    (∀ t ≤ N + 1,
      HasLaw (ζ t) (multivariateGaussian 0 (lfLyapunovCov M L G G' S Lfac V₀ t)) P ∧
      HasLaw (fun ω ↦ (augH L n).toEuclideanLin (lfXi (ζ t ω)))
        (multivariateGaussian 0 (lfSmoothingErrorCov (lfLyapunovCov M L G G' S Lfac V₀ t))) P ∧
      (∫ ω, (augH L n).toEuclideanLin (lfXi (ζ t ω)) ∂P = 0) ∧
      TauCeti.covMatrix (P.map (fun ω ↦ (augH L n).toEuclideanLin (lfXi (ζ t ω)))) =
        lfSmoothingErrorCov (lfLyapunovCov M L G G' S Lfac V₀ t)) ∧
    (∀ t ≤ N,
      HasLaw (fun ω ↦ (S t).toEuclideanLin (lfErr (ζ t ω)) + (Lfac t).toEuclideanLin (ε t ω))
        (multivariateGaussian 0
          (lfDrivingNoiseCov (S t) (Lfac t) (lfLyapunovCov M L G G' S Lfac V₀ t))) P ∧
      (∫ ω, ((S t).toEuclideanLin (lfErr (ζ t ω)) + (Lfac t).toEuclideanLin (ε t ω)) ∂P = 0) ∧
      TauCeti.covMatrix
          (P.map (fun ω ↦
            (S t).toEuclideanLin (lfErr (ζ t ω)) + (Lfac t).toEuclideanLin (ε t ω))) =
        lfDrivingNoiseCov (S t) (Lfac t) (lfLyapunovCov M L G G' S Lfac V₀ t) ∧
      (lfDrivingNoiseCov (S t) (Lfac t) (lfLyapunovCov M L G G' S Lfac V₀ t)).PosDef) := by
  intro G θ S Lfac P ξ₀ ε η₀ η y ξHat' ζ
  obtain ⟨h1, h2⟩ := hasLaw_lfHorizon_smoothingError_and_drivingNoise
    M L N G G' S Lfac ξHat₀ hV₀.posSemidef
  refine ⟨h1, fun t ht ↦ ?_⟩
  obtain ⟨hLaw, hMean, hCov⟩ := h2 t ht
  have hwp := rfls_backward_wellPosed M L hV₀ hc N ht
  have hL : (Lfac t * (Lfac t)ᵀ).PosDef := by
    change (lfNoiseFactor M L G θ N t * (lfNoiseFactor M L G θ N t)ᵀ).PosDef
    rw [hwp.2.2.2.1]; exact hwp.2.2.1
  exact ⟨hLaw, hMean, hCov, posDef_lfDrivingNoiseCov (S t) (Lfac t)
    (posSemidef_lfLyapunovCov M L G G' S Lfac hV₀.posSemidef t) hL⟩

end Papers.arxiv_2210_16802
