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
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Core State-Space and Smoother Carriers

Shared index types, nominal state-space model carrier, noise-covariance positivity lemmas, and
algorithm state carriers for the formalization of Shenglun Yi and Mattia Zorzi,
*Robust fixed-lag smoothing under model perturbations* (`arXiv:2210.16802v1`).

## Main declarations

* `Papers.arxiv_2210_16802.StateSpaceModel`: nominal linear Gaussian state-space model
  $(A, B, C, D)$ with orthogonal full-row-rank noise matrices ($B D^\top = 0$,
  $\mathrm{rank}(B) = n$, $\mathrm{rank}(D) = m$).
* `Papers.arxiv_2210_16802.posDef_mul_transpose_of_rank_eq`,
  `Papers.arxiv_2210_16802.StateSpaceModel.posDef_BBt`,
  `Papers.arxiv_2210_16802.StateSpaceModel.posDef_DDt`,
  `Papers.arxiv_2210_16802.StateSpaceModel.D_mul_B_transpose_eq_zero`: positive definiteness of
  $B B^\top$ and $D D^\top$ and transposed orthogonality $D B^\top = 0$.
* `Papers.arxiv_2210_16802.AugIdx`, `Papers.arxiv_2210_16802.JointIdx`,
  `Papers.arxiv_2210_16802.LFIdx`: block-indexed coordinate types for the lag-$L$ augmented
  state $\xi_t$, joint vector $z_t = [\xi_{t+1}^\top, y_t^\top]^\top$, and least-favorable
  state $\eta_t = [\xi_t^\top, \tilde e_t^\top]^\top$.
* `Papers.arxiv_2210_16802.RflsState`: state carrier $(\hat\xi_t, \tilde V_t)$ for Algorithm 1.
* `Papers.arxiv_2210_16802.EfficientRflsState`: block-structured state carrier
  $(\hat x_t, \{V_t^{j,k}\}_{0 \le j,k \le L})$ for Algorithm 2.

## Source correspondence

* `\label{ss_space}` (`Final-FI-D-21-01970.tex:179-182`): `StateSpaceModel`.
* `\label{model}` (`Final-FI-D-21-01970.tex:183-189`): `AugIdx`, `JointIdx`.
* Algorithm 1 (`\label{code:recentEnd}`, `Final-FI-D-21-01970.tex:581-586`): `RflsState`.
* Algorithm 2 (`\label{efficent}`, `Final-FI-D-21-01970.tex:666-683`): `EfficientRflsState`.
* `\label{least_favorable_model}` (`Final-FI-D-21-01970.tex:799-817`): `LFIdx`.
-/

public section

namespace Papers.arxiv_2210_16802

open Matrix

/-! ### 1. Nominal State-Space Model -/

/-- Nominal discrete-time linear Gaussian state-space model
`x_{t+1} = A x_t + B v_t`, `y_t = C x_t + D v_t` with normalized white Gaussian noise
`v_t ∈ ℝ^{m+n}`, uncorrelated process and measurement noises (`B Dᵀ = 0`), and full row rank
noise matrices (`rank B = n`, `rank D = m`). -/
structure StateSpaceModel (n m : ℕ) where
  /-- State transition matrix `A ∈ ℝ^{n × n}`. -/
  A : Matrix (Fin n) (Fin n) ℝ
  /-- Process noise input matrix `B ∈ ℝ^{n × (m + n)}`. -/
  B : Matrix (Fin n) (Fin (m + n)) ℝ
  /-- Observation matrix `C ∈ ℝ^{m × n}`. -/
  C : Matrix (Fin m) (Fin n) ℝ
  /-- Measurement noise input matrix `D ∈ ℝ^{m × (m + n)}`. -/
  D : Matrix (Fin m) (Fin (m + n)) ℝ
  /-- Orthogonality of process and measurement noise channels (`B Dᵀ = 0`). -/
  mul_transpose_eq_zero : B * Dᵀ = 0
  /-- Full row rank condition `rank B = n`. -/
  rank_B : B.rank = n
  /-- Full row rank condition `rank D = m`. -/
  rank_D : D.rank = m

/-- A real matrix `M` with full row rank satisfies `(M * Mᵀ).PosDef`. -/
theorem posDef_mul_transpose_of_rank_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    {M : Matrix ι κ ℝ} (hM : M.rank = Fintype.card ι) : (M * Mᵀ).PosDef := by
  have hinj : Function.Injective M.vecMul :=
    (Matrix.rank_eq_card_iff_vecMul_injective M).mp hM
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_mul_conjTranspose_self M) ?_
  intro x hx
  have hMv : x ᵥ* M ≠ 0 := by
    intro h0
    apply hx
    exact hinj (by simpa [Matrix.zero_vecMul] using h0)
  have hnorm : 0 < (x ᵥ* M) ⬝ᵥ (x ᵥ* M) := by
    rw [dotProduct]
    have hex : ∃ j, (x ᵥ* M) j ≠ 0 := Function.ne_iff.mp hMv
    rcases hex with ⟨j₀, hj₀⟩
    exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg _)
      ⟨j₀, Finset.mem_univ j₀, mul_self_pos.mpr hj₀⟩
  have hEq : star x ⬝ᵥ (M * Mᵀ) *ᵥ x = (x ᵥ* M) ⬝ᵥ (x ᵥ* M) := by
    calc star x ⬝ᵥ (M * Mᵀ) *ᵥ x
        = x ⬝ᵥ M *ᵥ (Mᵀ *ᵥ x) := by rw [star_trivial, Matrix.mulVec_mulVec]
      _ = (x ᵥ* M) ⬝ᵥ (Mᵀ *ᵥ x) := by rw [Matrix.dotProduct_mulVec]
      _ = (x ᵥ* M) ⬝ᵥ (x ᵥ* M) := by rw [Matrix.mulVec_transpose]
  rw [hEq]
  exact hnorm

/-- The process noise covariance `B Bᵀ` of a nominal state-space model is positive definite. -/
theorem StateSpaceModel.posDef_BBt {n m : ℕ} (M : StateSpaceModel n m) :
    (M.B * M.Bᵀ).PosDef :=
  posDef_mul_transpose_of_rank_eq (by simpa using M.rank_B)

/-- The measurement noise covariance `D Dᵀ` of a nominal state-space model is positive definite. -/
theorem StateSpaceModel.posDef_DDt {n m : ℕ} (M : StateSpaceModel n m) :
    (M.D * M.Dᵀ).PosDef :=
  posDef_mul_transpose_of_rank_eq (by simpa using M.rank_D)

/-- Transpose of the noise orthogonality condition: `D Bᵀ = 0`. -/
theorem StateSpaceModel.D_mul_B_transpose_eq_zero {n m : ℕ} (M : StateSpaceModel n m) :
    M.D * M.Bᵀ = 0 := by
  have h := congrArg Matrix.transpose M.mul_transpose_eq_zero
  simpa [Matrix.transpose_mul] using h

/-! ### 2. Block-Indexed Coordinates -/

/-- Index type `Fin (L + 1) × Fin n` for the lag-`L` augmented state vector
`ξ_t = [x_tᵀ, x_{t-1}ᵀ, ..., x_{t-L}ᵀ]ᵀ ∈ ℝ^{(L+1)n}`. -/
abbrev AugIdx (L n : ℕ) : Type := Fin (L + 1) × Fin n

/-- Index type `(Fin (L + 1) × Fin n) ⊕ Fin m` for the joint vector
`z_t = [ξ_{t+1}ᵀ, y_tᵀ]ᵀ ∈ ℝ^{(L+1)n + m}`. -/
abbrev JointIdx (L n m : ℕ) : Type := AugIdx L n ⊕ Fin m

/-- Index type `AugIdx L n ⊕ AugIdx L n` for the least-favorable state vector
`η_t = [ξ_tᵀ, ẽ_tᵀ]ᵀ` and joint smoothing-error vector `ζ_t = [ξ_t - ξ̂'_t; ẽ_t]`. -/
abbrev LFIdx (L n : ℕ) : Type := AugIdx L n ⊕ AugIdx L n

/-! ### 3. Algorithm State Carriers -/

/-- State carried across time steps by Algorithm 1: the one-step-ahead
augmented state predictor `ξ̂_t` and the perturbed prior error covariance `Ṽ_t`. -/
structure RflsState (L n : ℕ) where
  /-- Current augmented predictor mean `ξ̂_t ∈ ℝ^{(L+1)n}`. -/
  mean : EuclideanSpace ℝ (AugIdx L n)
  /-- Current perturbed error covariance `Ṽ_t ∈ ℝ^{(L+1)n × (L+1)n}`. -/
  cov : Matrix (AugIdx L n) (AugIdx L n) ℝ

/-- State maintained by the efficient block implementation (Algorithm 2): the current `n`-vector
state prediction `xHat = x̂_t` and the `(L + 1) × (L + 1)` grid of `n × n` covariance blocks
`V j k = V_t^{j,k}`. -/
structure EfficientRflsState (L n : ℕ) where
  /-- Current state prediction `x̂_t ∈ ℝ^n`. -/
  xHat : Fin n → ℝ
  /-- Current `n × n` covariance blocks `V_t^{j,k}` (`0 ≤ j, k ≤ L`). -/
  V : Fin (L + 1) → Fin (L + 1) → Matrix (Fin n) (Fin n) ℝ

end Papers.arxiv_2210_16802
