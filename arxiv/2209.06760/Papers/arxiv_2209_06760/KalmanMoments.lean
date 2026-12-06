module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mohammad Pirani, Mehdi Hosseinzadeh,
Joshua A. Taylor, and Bruno Sinopoli, "Optimal Active Fault Detection in Inverter-Based Grids",
arXiv:2209.06760 (v1), https://arxiv.org/abs/2209.06760. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_06760.Defs
public import PaperLib.Probability.Filtering.InnovationLikelihood
public import TauCeti.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.HasLawExists

/-!
# Discrete-Time State-Space Trajectories and Stacked Horizon Output Moments (`arXiv:2209.06760v1`)

Sample state and output trajectories, deterministic mean state recursions and convolution sums,
state and output cross-covariance matrices, second-order moment identities, stacked horizon output
means and positive-definite covariances, and exact multivariate Gaussian trajectory law bridge for
Section III and Section III-A of `arXiv:2209.06760v1`.

## Main declarations

- `Papers.arxiv_2209_06760.modeStateTrajectory`, `Papers.arxiv_2209_06760.modeOutputTrajectory`,
  `Papers.arxiv_2209_06760.modeMeanState`,
  `Papers.arxiv_2209_06760.modeMeanState_eq_pow_add_sum`,
  `Papers.arxiv_2209_06760.vecMean_modeStateTrajectory`,
  `Papers.arxiv_2209_06760.vecMean_modeOutputTrajectory`: sample state/output trajectories,
  mean state recursion, closed-form convolution sum, and second-order expectation identities.
- `Papers.arxiv_2209_06760.stateCrossCov`, `Papers.arxiv_2209_06760.stateCrossCov_of_ge`,
  `Papers.arxiv_2209_06760.transpose_stateCrossCov`,
  `Papers.arxiv_2209_06760.cov_modeStateTrajectory_eq_stateCrossCov`,
  `Papers.arxiv_2209_06760.vecCov_modeStateTrajectory`: state cross-covariance matrix
  $\Sigma_{x,(k,l)|i}$ and state covariance identities.
- `Papers.arxiv_2209_06760.outputCrossCov`, `Papers.arxiv_2209_06760.outputCrossCov_of_eq`,
  `Papers.arxiv_2209_06760.outputCrossCov_of_ne`,
  `Papers.arxiv_2209_06760.cov_modeOutputTrajectory_eq_outputCrossCov`,
  `Papers.arxiv_2209_06760.vecCov_modeOutputTrajectory`: output cross-covariance matrix
  $\Sigma_{y,(k,l)|i}$ and output covariance identities.
- `Papers.arxiv_2209_06760.stackedOutputMean`, `Papers.arxiv_2209_06760.stackedOutputCov`,
  `Papers.arxiv_2209_06760.posDef_stackedOutputCov`,
  `Papers.arxiv_2209_06760.stackedModeOutputTrajectory`,
  `Papers.arxiv_2209_06760.hasLaw_stackedModeOutputTrajectory`: stacked horizon output mean
  vector, stacked output covariance matrix, strict positive definiteness for well-posed modes, and
  exact multivariate Gaussian law of the stacked horizon output trajectory under
  `IsGaussianRealization`.

## Source correspondence

- Eq. (11): `modeStateTrajectory`, `modeOutputTrajectory`, `modeMeanState`,
  `modeMeanState_eq_pow_add_sum`, `vecMean_modeStateTrajectory`, `vecMean_modeOutputTrajectory`,
  `stateCrossCov`, `stateCrossCov_of_ge`, `transpose_stateCrossCov`,
  `cov_modeStateTrajectory_eq_stateCrossCov`, `vecCov_modeStateTrajectory`.
- Eqs. (18)–(21): `stackedOutputMean`, `outputCrossCov`,
  `outputCrossCov_of_eq`, `outputCrossCov_of_ne`, `cov_modeOutputTrajectory_eq_outputCrossCov`,
  `vecCov_modeOutputTrajectory`, `stackedOutputCov`, `posDef_stackedOutputCov`,
  `stackedModeOutputTrajectory`, `hasLaw_stackedModeOutputTrajectory`.
-/

public section

open Matrix MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability WithLp
open scoped RealInnerProductSpace

namespace Papers.arxiv_2209_06760

/-! ### Trajectories, Means, Cross-Covariances, and Stacked Horizon Covariance -/

section TrajectoriesAndMoments

/-- Sample state trajectory $x_{k|i}(\omega)$ evolving via $x_{k+1|i} = A_i x_{k|i} + B_i u_k + w_k$
from initial state $x_0(\omega)$. -/
def modeStateTrajectory {nx nu nz Ω : Type*} [Fintype nx] [DecidableEq nx] [Fintype nu]
    (M : DiscreteStateSpace nx nu nz) (u : ℕ → nu → ℝ) (x₀ : Ω → nx → ℝ) (w : ℕ → Ω → nx → ℝ) :
    ℕ → Ω → nx → ℝ :=
  stateTrajectory (fun _ ↦ M.A) (fun _ ↦ M.B) u (fun _ ↦ 1) x₀ w

/-- Definitional unfolding of `modeStateTrajectory`. -/
lemma modeStateTrajectory_def {nx nu nz Ω : Type*} [Fintype nx] [DecidableEq nx] [Fintype nu]
    (M : DiscreteStateSpace nx nu nz) (u : ℕ → nu → ℝ) (x₀ : Ω → nx → ℝ) (w : ℕ → Ω → nx → ℝ) :
    modeStateTrajectory M u x₀ w =
      stateTrajectory (fun _ ↦ M.A) (fun _ ↦ M.B) u (fun _ ↦ 1) x₀ w := by rfl

@[simp, grind =]
lemma modeStateTrajectory_zero {nx nu nz Ω : Type*} [Fintype nx] [DecidableEq nx] [Fintype nu]
    (M : DiscreteStateSpace nx nu nz) (u : ℕ → nu → ℝ) (x₀ : Ω → nx → ℝ) (w : ℕ → Ω → nx → ℝ) :
    modeStateTrajectory M u x₀ w 0 = x₀ := by rfl

@[simp, grind =]
lemma modeStateTrajectory_succ {nx nu nz Ω : Type*} [Fintype nx] [DecidableEq nx] [Fintype nu]
    (M : DiscreteStateSpace nx nu nz) (u : ℕ → nu → ℝ) (x₀ : Ω → nx → ℝ) (w : ℕ → Ω → nx → ℝ)
    (k : ℕ) (ω : Ω) :
    modeStateTrajectory M u x₀ w (k + 1) ω =
      M.A *ᵥ modeStateTrajectory M u x₀ w k ω + M.B *ᵥ u k + w k ω := by
  rw [modeStateTrajectory_def M, stateTrajectory_succ, one_mulVec]

/-- Sample output trajectory $y_{k|i}(\omega) = C_i x_{k|i}(\omega) + v_k(\omega)$. -/
def modeOutputTrajectory {nx nu nz Ω : Type*} [Fintype nx] [DecidableEq nx] [Fintype nu]
    (M : DiscreteStateSpace nx nu nz) (u : ℕ → nu → ℝ) (x₀ : Ω → nx → ℝ) (w : ℕ → Ω → nx → ℝ)
    (v : ℕ → Ω → nz → ℝ) (k : ℕ) (ω : Ω) : nz → ℝ :=
  M.C *ᵥ modeStateTrajectory M u x₀ w k ω + v k ω

/-- Definitional unfolding of `modeOutputTrajectory`. -/
lemma modeOutputTrajectory_def {nx nu nz Ω : Type*} [Fintype nx] [DecidableEq nx] [Fintype nu]
    (M : DiscreteStateSpace nx nu nz) (u : ℕ → nu → ℝ) (x₀ : Ω → nx → ℝ) (w : ℕ → Ω → nx → ℝ)
    (v : ℕ → Ω → nz → ℝ) :
    modeOutputTrajectory M u x₀ w v =
      fun k ω ↦ M.C *ᵥ modeStateTrajectory M u x₀ w k ω + v k ω := by rfl

@[simp, grind =]
lemma modeOutputTrajectory_apply {nx nu nz Ω : Type*} [Fintype nx] [DecidableEq nx] [Fintype nu]
    (M : DiscreteStateSpace nx nu nz) (u : ℕ → nu → ℝ) (x₀ : Ω → nx → ℝ) (w : ℕ → Ω → nx → ℝ)
    (v : ℕ → Ω → nz → ℝ) (k : ℕ) (ω : Ω) (j : nz) :
    modeOutputTrajectory M u x₀ w v k ω j =
      (M.C *ᵥ modeStateTrajectory M u x₀ w k ω) j + v k ω j := by rfl

/-- Deterministic mean state trajectory $\bar{x}_{k|i}$ evolving via
$\bar{x}_{0|i} = \mathrm{mean0}$ and $\bar{x}_{k+1|i} = A_i \bar{x}_{k|i} + B_i u_k$. -/
def modeMeanState {nx nu nz : Type*} [Fintype nx] [Fintype nu]
    (M : DiscreteStateSpace nx nu nz) (u : ℕ → nu → ℝ) : ℕ → nx → ℝ
  | 0 => M.mean0
  | k + 1 => M.A *ᵥ modeMeanState M u k + M.B *ᵥ u k

/-- Structural recursion characterization of `modeMeanState`. -/
lemma modeMeanState_def {nx nu nz : Type*} [Fintype nx] [Fintype nu]
    (M : DiscreteStateSpace nx nu nz) (u : ℕ → nu → ℝ) :
    modeMeanState M u = Nat.rec M.mean0 (fun k xk ↦ M.A *ᵥ xk + M.B *ᵥ u k) := by
  have _ := M
  funext k; induction k with | zero => rfl | succ k ih => simp [modeMeanState, ih]

@[simp, grind =]
lemma modeMeanState_zero {nx nu nz : Type*} [Fintype nx] [Fintype nu]
    (M : DiscreteStateSpace nx nu nz) (u : ℕ → nu → ℝ) :
    modeMeanState M u 0 = M.mean0 := by rfl

@[simp, grind =]
lemma modeMeanState_succ {nx nu nz : Type*} [Fintype nx] [Fintype nu]
    (M : DiscreteStateSpace nx nu nz) (u : ℕ → nu → ℝ) (k : ℕ) :
    modeMeanState M u (k + 1) = M.A *ᵥ modeMeanState M u k + M.B *ᵥ u k := by rfl

/-- Closed-form convolution sum for the mean state $\bar{x}_{k|i}$:
$\bar{x}_{k|i} = A_i^k \bar{x}_{0|i} + \sum_{j=0}^{k-1} A_i^{k - 1 - j} B_i u_j$. -/
theorem modeMeanState_eq_pow_add_sum {nx nu nz : Type*} [Fintype nx] [DecidableEq nx] [Fintype nu]
    (M : DiscreteStateSpace nx nu nz) (u : ℕ → nu → ℝ) (k : ℕ) :
    modeMeanState M u k =
      (M.A ^ k) *ᵥ M.mean0 + ∑ j ∈ Finset.range k, ((M.A ^ (k - 1 - j)) * M.B) *ᵥ u j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [modeMeanState_succ, ih, mulVec_add, mulVec_mulVec, ← pow_succ', Finset.sum_range_succ,
      Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.one_mul, add_assoc]
    congr 1
    rw [show M.A *ᵥ ∑ j ∈ Finset.range k, ((M.A ^ (k - 1 - j)) * M.B) *ᵥ u j =
      ∑ j ∈ Finset.range k, M.A *ᵥ (((M.A ^ (k - 1 - j)) * M.B) *ᵥ u j) from
        map_sum M.A.mulVecLin _ _]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j < k := Finset.mem_range.mp hj
    rw [mulVec_mulVec, ← Matrix.mul_assoc, ← pow_succ', show k - j = k - 1 - j + 1 by omega]

/-- Under a second-order white-noise realization, the expectation of `modeStateTrajectory` at time
`k` equals `modeMeanState M u k`. -/
theorem vecMean_modeStateTrajectory {nx nu nz Ω : Type*} [Fintype nx] [DecidableEq nx] [Fintype nu]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (M : DiscreteStateSpace nx nu nz) (u : ℕ → nu → ℝ)
    {x₀ : Ω → nx → ℝ} {w : ℕ → Ω → nx → ℝ} {v : ℕ → Ω → nz → ℝ}
    (hR : IsSecondOrderRealization M.mean0 M.cov0 (fun _ ↦ M.covW) (fun _ ↦ M.covV) P x₀ w v)
    (k : ℕ) :
    vecMean P (modeStateTrajectory M u x₀ w k) = modeMeanState M u k := by
  have hSO := (isSecondOrderRealization_iff M.mean0 M.cov0 (fun _ ↦ M.covW) (fun _ ↦ M.covV) P
    x₀ w v).mp hR
  rcases hSO with ⟨hx₀, hw, _, hmean0, hw_mean, _, _⟩
  induction k with
  | zero => simpa using hmean0
  | succ k ih =>
    have hxk : ∀ i, MemLp (fun ω ↦ modeStateTrajectory M u x₀ w k ω i) 2 P := by
      rw [modeStateTrajectory_def]
      exact memLp_stateTrajectory (fun _ ↦ M.A) (fun _ ↦ M.B) u (fun _ ↦ 1) hx₀ hw k
    let fA : Ω → nx → ℝ := fun ω ↦ M.A *ᵥ modeStateTrajectory M u x₀ w k ω
    let fB : Ω → nx → ℝ := fun _ ↦ M.B *ᵥ u k
    let fAB : Ω → nx → ℝ := fun ω ↦ fA ω + fB ω
    have hfA : ∀ i, Integrable (fun ω ↦ fA ω i) P :=
      fun i ↦ (memLp_mulVec M.A hxk i).integrable one_le_two
    have hfB : ∀ i, Integrable (fun ω ↦ fB ω i) P := fun _ ↦ integrable_const _
    have hfAB : ∀ i, Integrable (fun ω ↦ fAB ω i) P := fun i ↦ (hfA i).add (hfB i)
    have hwk : ∀ i, Integrable (fun ω ↦ w k ω i) P := fun i ↦ (hw k i).integrable one_le_two
    rw [show modeStateTrajectory M u x₀ w (k + 1) = fun ω ↦ fAB ω + w k ω from
      funext fun ω ↦ modeStateTrajectory_succ M u x₀ w k ω,
      vecMean_add hfAB hwk, vecMean_add hfA hfB,
      vecMean_mulVec M.A (fun i ↦ (hxk i).integrable one_le_two),
      ih, vecMean_const, hw_mean k, add_zero, modeMeanState_succ]

/-- Under a second-order white-noise realization, the expectation of `modeOutputTrajectory` at time
`k` equals $C_i \bar{x}_{k|i}$. -/
theorem vecMean_modeOutputTrajectory {nx nu nz Ω : Type*} [Fintype nx] [DecidableEq nx] [Fintype nu]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (M : DiscreteStateSpace nx nu nz) (u : ℕ → nu → ℝ)
    {x₀ : Ω → nx → ℝ} {w : ℕ → Ω → nx → ℝ} {v : ℕ → Ω → nz → ℝ}
    (hR : IsSecondOrderRealization M.mean0 M.cov0 (fun _ ↦ M.covW) (fun _ ↦ M.covV) P x₀ w v)
    (k : ℕ) :
    vecMean P (modeOutputTrajectory M u x₀ w v k) = M.C *ᵥ modeMeanState M u k := by
  have hSO := (isSecondOrderRealization_iff M.mean0 M.cov0 (fun _ ↦ M.covW) (fun _ ↦ M.covV) P
    x₀ w v).mp hR
  rcases hSO with ⟨hx₀, hw, hv, _, _, hv_mean, _⟩
  have hxk : ∀ i, MemLp (fun ω ↦ modeStateTrajectory M u x₀ w k ω i) 2 P := by
    rw [modeStateTrajectory_def]
    exact memLp_stateTrajectory (fun _ ↦ M.A) (fun _ ↦ M.B) u (fun _ ↦ 1) hx₀ hw k
  have hCxk : ∀ j, Integrable (fun ω ↦ (M.C *ᵥ modeStateTrajectory M u x₀ w k ω) j) P :=
    fun j ↦ (memLp_mulVec M.C hxk j).integrable one_le_two
  have hvk : ∀ j, Integrable (fun ω ↦ v k ω j) P := fun j ↦ (hv k j).integrable one_le_two
  rw [modeOutputTrajectory_def, vecMean_add hCxk hvk,
    vecMean_mulVec M.C (fun i ↦ (hxk i).integrable one_le_two),
    vecMean_modeStateTrajectory M u hR k, hv_mean k, add_zero]

/-- Cross-covariance matrix $\Sigma_{x,(k,l)|i}$ of the state at times $k$ and $l$:
$\Sigma_{x,(k,l)|i} = A_i^k \Sigma_0 (A_i^l)^\top +
\sum_{m=0}^{\min(k,l)-1} A_i^{k - 1 - m} \Sigma_w (A_i^{l - 1 - m})^\top$. -/
def stateCrossCov {nx nu nz : Type*} [Fintype nx] [DecidableEq nx]
    (M : DiscreteStateSpace nx nu nz) (k l : ℕ) : Matrix nx nx ℝ :=
  (M.A ^ k) * M.cov0 * (M.A ^ l)ᵀ +
    ∑ m ∈ Finset.range (min k l), (M.A ^ (k - 1 - m)) * M.covW * (M.A ^ (l - 1 - m))ᵀ

/-- Definitional unfolding of `stateCrossCov`. -/
lemma stateCrossCov_def {nx nu nz : Type*} [Fintype nx] [DecidableEq nx]
    (M : DiscreteStateSpace nx nu nz) (k l : ℕ) :
    stateCrossCov M k l = (M.A ^ k) * M.cov0 * (M.A ^ l)ᵀ +
      ∑ m ∈ Finset.range (min k l), (M.A ^ (k - 1 - m)) * M.covW * (M.A ^ (l - 1 - m))ᵀ := by rfl

/-- When $l \le k$, $\min(k, l)$ in `stateCrossCov` reduces to $l$, so the sum ranges over
$0 \le m < l$. -/
theorem stateCrossCov_of_ge {nx nu nz : Type*} [Fintype nx] [DecidableEq nx]
    (M : DiscreteStateSpace nx nu nz) {k l : ℕ} (hkl : l ≤ k) :
    stateCrossCov M k l = (M.A ^ k) * M.cov0 * (M.A ^ l)ᵀ +
      ∑ m ∈ Finset.range l, (M.A ^ (k - 1 - m)) * M.covW * (M.A ^ (l - 1 - m))ᵀ := by
  rw [stateCrossCov_def, Nat.min_eq_right hkl]

/-- Transpose symmetry $\Sigma_{x,(k,l)|i}^\top = \Sigma_{x,(l,k)|i}$ when $\Sigma_0$ and $\Sigma_w$
are symmetric. -/
theorem transpose_stateCrossCov {nx nu nz : Type*} [Fintype nx] [DecidableEq nx]
    {M : DiscreteStateSpace nx nu nz} (h0 : M.cov0.IsSymm) (hW : M.covW.IsSymm) (k l : ℕ) :
    (stateCrossCov M k l)ᵀ = stateCrossCov M l k := by
  rw [stateCrossCov_def, stateCrossCov_def, Nat.min_comm, transpose_add, transpose_sum]
  congr 1
  · rw [transpose_mul, transpose_mul, transpose_transpose, h0.eq, Matrix.mul_assoc]
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [transpose_mul, transpose_mul, transpose_transpose, hW.eq, Matrix.mul_assoc]

private lemma modeStateTrajectory_sub_modeMeanState {nx nu nz Ω : Type*} [Fintype nx]
    [DecidableEq nx] [Fintype nu] (M : DiscreteStateSpace nx nu nz) (u : ℕ → nu → ℝ)
    (x₀ : Ω → nx → ℝ) (w : ℕ → Ω → nx → ℝ) (k : ℕ) (ω : Ω) :
    modeStateTrajectory M u x₀ w k ω - modeMeanState M u k =
      (M.A ^ k) *ᵥ (x₀ ω - M.mean0) + ∑ m ∈ Finset.range k, (M.A ^ (k - 1 - m)) *ᵥ w m ω := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hdiff : modeStateTrajectory M u x₀ w (k + 1) ω - modeMeanState M u (k + 1) =
        M.A *ᵥ (modeStateTrajectory M u x₀ w k ω - modeMeanState M u k) + w k ω := by
      rw [modeStateTrajectory_succ, modeMeanState_succ, mulVec_sub]
      abel
    rw [hdiff, ih, mulVec_add, mulVec_mulVec, ← pow_succ', Finset.sum_range_succ,
      Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mulVec, add_assoc]
    congr 1
    rw [show M.A *ᵥ ∑ m ∈ Finset.range k, (M.A ^ (k - 1 - m)) *ᵥ w m ω =
      ∑ m ∈ Finset.range k, M.A *ᵥ ((M.A ^ (k - 1 - m)) *ᵥ w m ω) from map_sum M.A.mulVecLin _ _]
    congr 1
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmk : m < k := Finset.mem_range.mp hm
    rw [mulVec_mulVec, ← pow_succ', show k - m = k - 1 - m + 1 by omega]

private lemma cov_mulVec_mulVec_of_vecCov {ι κ κ' Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (F : Matrix κ ι ℝ) (G : Matrix κ' ι ℝ)
    {X : Ω → ι → ℝ} (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P) (a : κ) (b : κ') :
    cov[fun ω ↦ (F *ᵥ X ω) a, fun ω ↦ (G *ᵥ X ω) b; P] = (F * vecCov P X * Gᵀ) a b := by
  change cov[fun ω ↦ ∑ i : ι, F a i * X ω i, fun ω ↦ ∑ j : ι, G b j * X ω j; P] = _
  rw [covariance_fun_sum_fun_sum (fun i ↦ (hX i).const_mul (F a i))
    (fun j ↦ (hX j).const_mul (G b j)), Finset.sum_comm]
  simp only [covariance_const_mul_left, covariance_const_mul_right, Matrix.mul_apply,
    transpose_apply, vecCov_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma cov_mulVec_mulVec_of_isVecUncorrelated {ι ι' κ κ' Ω : Type*} [Fintype ι] [Fintype ι']
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] (F : Matrix κ ι ℝ) (G : Matrix κ' ι' ℝ)
    {X : Ω → ι → ℝ} {Y : Ω → ι' → ℝ} (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P)
    (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 P) (hXY : IsVecUncorrelated P X Y) (a : κ) (b : κ') :
    cov[fun ω ↦ (F *ᵥ X ω) a, fun ω ↦ (G *ᵥ Y ω) b; P] = 0 :=
  (isVecUncorrelated_iff P _ _).mp
    (isVecUncorrelated_mulVec_right (memLp_mulVec F hX) hY
      (isVecUncorrelated_mulVec_left hX hY hXY F) G) a b

/-- Cross-covariance expectation identity for `modeStateTrajectory`: under a second-order
white-noise realization, $\mathrm{cov}_P(x_{k|i,a}, x_{l|i,b}) = (\Sigma_{x,(k,l)|i})_{a,b}$. -/
theorem cov_modeStateTrajectory_eq_stateCrossCov {nx nu nz Ω : Type*} [Fintype nx] [DecidableEq nx]
    [Fintype nu] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (M : DiscreteStateSpace nx nu nz) (u : ℕ → nu → ℝ)
    {x₀ : Ω → nx → ℝ} {w : ℕ → Ω → nx → ℝ} {v : ℕ → Ω → nz → ℝ}
    (hR : IsSecondOrderRealization M.mean0 M.cov0 (fun _ ↦ M.covW) (fun _ ↦ M.covV) P x₀ w v)
    (k l : ℕ) (a b : nx) :
    cov[fun ω ↦ modeStateTrajectory M u x₀ w k ω a,
        fun ω ↦ modeStateTrajectory M u x₀ w l ω b; P] =
      stateCrossCov M k l a b := by
  have hSO := (isSecondOrderRealization_iff M.mean0 M.cov0 (fun _ ↦ M.covW) (fun _ ↦ M.covV) P
    x₀ w v).mp hR
  rcases hSO with ⟨hx₀, hw, _, _, _, _, hcov0, hcovW, _, hx₀w, _, _, hww, _⟩
  have hmem : ∀ t i, MemLp (fun ω ↦ modeStateTrajectory M u x₀ w t ω i) 2 P := fun t i ↦ by
    rw [modeStateTrajectory_def]
    exact memLp_stateTrajectory (fun _ ↦ M.A) (fun _ ↦ M.B) u (fun _ ↦ 1) hx₀ hw t i
  have hx₀c_mem : ∀ i, MemLp (fun ω ↦ (x₀ ω - M.mean0) i) 2 P :=
    fun i ↦ (hx₀ i).sub (memLp_const _)
  have hx₀c_cov : vecCov P (fun ω ↦ x₀ ω - M.mean0) = M.cov0 := by
    rw [vecCov_sub_const (fun i ↦ (hx₀ i).integrable one_le_two), hcov0]
  have hx₀c_uncorr : ∀ m, IsVecUncorrelated P (fun ω ↦ x₀ ω - M.mean0) (w m) := fun m ↦
    isVecUncorrelated_sub_left hx₀ (fun _ ↦ memLp_const _) (hw m) (hx₀w m)
      (isVecUncorrelated_const_left _ _)
  let gA0k : Ω → ℝ := fun ω ↦ ((M.A ^ k) *ᵥ (x₀ ω - M.mean0)) a
  let gA0l : Ω → ℝ := fun ω ↦ ((M.A ^ l) *ᵥ (x₀ ω - M.mean0)) b
  let gsumk : Ω → ℝ := fun ω ↦ ∑ m ∈ Finset.range k, ((M.A ^ (k - 1 - m)) *ᵥ w m ω) a
  let gsuml : Ω → ℝ := fun ω ↦ ∑ n ∈ Finset.range l, ((M.A ^ (l - 1 - n)) *ᵥ w n ω) b
  have hshift_k : cov[fun ω ↦ modeStateTrajectory M u x₀ w k ω a,
      fun ω ↦ modeStateTrajectory M u x₀ w l ω b; P] =
      cov[gA0k + gsumk, gA0l + gsuml; P] := by
    have h1 : cov[fun ω ↦ modeStateTrajectory M u x₀ w k ω a,
        fun ω ↦ modeStateTrajectory M u x₀ w l ω b; P] =
        cov[fun ω ↦ modeStateTrajectory M u x₀ w k ω a - modeMeanState M u k a,
          fun ω ↦ modeStateTrajectory M u x₀ w l ω b - modeMeanState M u l b; P] := by
      rw [covariance_sub_const_left ((hmem k a).integrable one_le_two),
        covariance_sub_const_right ((hmem l b).integrable one_le_two)]
    rw [h1]
    congr 1 <;> ext ω <;>
      simpa [gA0k, gA0l, gsumk, gsuml, Pi.sub_apply, Pi.add_apply, Finset.sum_apply] using
        congrFun (modeStateTrajectory_sub_modeMeanState M u x₀ w _ ω) _
  have hA0k : MemLp gA0k 2 P := memLp_mulVec (M.A ^ k) hx₀c_mem a
  have hA0l : MemLp gA0l 2 P := memLp_mulVec (M.A ^ l) hx₀c_mem b
  have hsumk : MemLp gsumk 2 P :=
    memLp_finsetSum (Finset.range k) fun m _ ↦ memLp_mulVec (M.A ^ (k - 1 - m)) (hw m) a
  have hsuml : MemLp gsuml 2 P :=
    memLp_finsetSum (Finset.range l) fun n _ ↦ memLp_mulVec (M.A ^ (l - 1 - n)) (hw n) b
  rw [hshift_k, covariance_add_left hA0k hsumk (hA0l.add hsuml),
    covariance_add_right hA0k hA0l hsuml,
    covariance_add_right hsumk hA0l hsuml]
  have h00 : cov[gA0k, gA0l; P] = ((M.A ^ k) * M.cov0 * (M.A ^ l)ᵀ) a b := by
    rw [cov_mulVec_mulVec_of_vecCov (M.A ^ k) (M.A ^ l) hx₀c_mem, hx₀c_cov]
  have h0w : cov[gA0k, gsuml; P] = 0 := by
    dsimp only [gsuml]
    rw [covariance_fun_sum_right' (fun n _ ↦ memLp_mulVec (M.A ^ (l - 1 - n)) (hw n) b) hA0k]
    exact Finset.sum_eq_zero fun n _ ↦
      cov_mulVec_mulVec_of_isVecUncorrelated (M.A ^ k) (M.A ^ (l - 1 - n))
        hx₀c_mem (hw n) (hx₀c_uncorr n) a b
  have hw0 : cov[gsumk, gA0l; P] = 0 := by
    dsimp only [gsumk]
    rw [covariance_fun_sum_left' (fun m _ ↦ memLp_mulVec (M.A ^ (k - 1 - m)) (hw m) a) hA0l]
    exact Finset.sum_eq_zero fun m _ ↦
      cov_mulVec_mulVec_of_isVecUncorrelated (M.A ^ (k - 1 - m)) (M.A ^ l)
        (hw m) hx₀c_mem (hx₀c_uncorr m).symm a b
  have hww_sum : cov[gsumk, gsuml; P] =
      (∑ m ∈ Finset.range (min k l), (M.A ^ (k - 1 - m)) * M.covW * (M.A ^ (l - 1 - m))ᵀ) a b := by
    dsimp only [gsumk]
    rw [covariance_fun_sum_left' (fun m _ ↦ memLp_mulVec (M.A ^ (k - 1 - m)) (hw m) a) hsuml,
      Matrix.sum_apply]
    have hinner : ∀ m ∈ Finset.range k,
        cov[fun ω ↦ ((M.A ^ (k - 1 - m)) *ᵥ w m ω) a, gsuml; P] =
        if m < l then ((M.A ^ (k - 1 - m)) * M.covW * (M.A ^ (l - 1 - m))ᵀ) a b else 0 := by
      intro m _; dsimp only [gsuml]
      rw [covariance_fun_sum_right' (fun n _ ↦ memLp_mulVec (M.A ^ (l - 1 - n)) (hw n) b)
        (memLp_mulVec (M.A ^ (k - 1 - m)) (hw m) a)]
      split_ifs with hml
      · rw [Finset.sum_eq_single m]
        · rw [cov_mulVec_mulVec_of_vecCov (M.A ^ (k - 1 - m)) (M.A ^ (l - 1 - m)) (hw m), hcovW m]
        · exact fun n _ hnm ↦ cov_mulVec_mulVec_of_isVecUncorrelated (M.A ^ (k - 1 - m))
            (M.A ^ (l - 1 - n)) (hw m) (hw n) (hww m n hnm.symm) a b
        · exact fun hm_not ↦ (hm_not (Finset.mem_range.mpr hml)).elim
      · refine Finset.sum_eq_zero fun n hn ↦ ?_
        have hnm : m ≠ n := by have := Finset.mem_range.mp hn; omega
        exact cov_mulVec_mulVec_of_isVecUncorrelated (M.A ^ (k - 1 - m)) (M.A ^ (l - 1 - n))
          (hw m) (hw n) (hww m n hnm) a b
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter,
      show (Finset.range k).filter (fun m ↦ m < l) = Finset.range (min k l) by ext; simp]
  rw [h00, h0w, hw0, hww_sum, add_zero, zero_add, stateCrossCov_def, Matrix.add_apply]

/-- Equal-time state covariance identity: under a second-order white-noise realization,
$\mathrm{Cov}_P(x_{k|i}) = \Sigma_{x,(k,k)|i}$. -/
theorem vecCov_modeStateTrajectory {nx nu nz Ω : Type*} [Fintype nx] [DecidableEq nx]
    [Fintype nu] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (M : DiscreteStateSpace nx nu nz) (u : ℕ → nu → ℝ)
    {x₀ : Ω → nx → ℝ} {w : ℕ → Ω → nx → ℝ} {v : ℕ → Ω → nz → ℝ}
    (hR : IsSecondOrderRealization M.mean0 M.cov0 (fun _ ↦ M.covW) (fun _ ↦ M.covV) P x₀ w v)
    (k : ℕ) :
    vecCov P (modeStateTrajectory M u x₀ w k) = stateCrossCov M k k :=
  Matrix.ext fun a b ↦ cov_modeStateTrajectory_eq_stateCrossCov M u hR k k a b

/-- Output cross-covariance matrix $\Sigma_{y,(k,l)|i}$ at times $k$ and $l$, equal to
$C_i \Sigma_{x,(k,l)|i} C_i^\top + \Sigma_v$ when $k = l$ and $C_i \Sigma_{x,(k,l)|i} C_i^\top$
when $k \ne l$. -/
def outputCrossCov {nx nu nz : Type*} [Fintype nx] [DecidableEq nx]
    (M : DiscreteStateSpace nx nu nz) (k l : ℕ) : Matrix nz nz ℝ :=
  if k = l then M.C * stateCrossCov M k l * M.Cᵀ + M.covV
  else M.C * stateCrossCov M k l * M.Cᵀ

/-- Definitional unfolding of `outputCrossCov`. -/
lemma outputCrossCov_def {nx nu nz : Type*} [Fintype nx] [DecidableEq nx]
    (M : DiscreteStateSpace nx nu nz) (k l : ℕ) :
    outputCrossCov M k l =
      if k = l then M.C * stateCrossCov M k l * M.Cᵀ + M.covV
      else M.C * stateCrossCov M k l * M.Cᵀ := by rfl

@[simp, grind =]
lemma outputCrossCov_of_eq {nx nu nz : Type*} [Fintype nx] [DecidableEq nx]
    (M : DiscreteStateSpace nx nu nz) (k : ℕ) :
    outputCrossCov M k k = M.C * stateCrossCov M k k * M.Cᵀ + M.covV := by
  simp [outputCrossCov_def]

@[simp]
lemma outputCrossCov_of_ne {nx nu nz : Type*} [Fintype nx] [DecidableEq nx]
    (M : DiscreteStateSpace nx nu nz) {k l : ℕ} (hkl : k ≠ l) :
    outputCrossCov M k l = M.C * stateCrossCov M k l * M.Cᵀ := by
  simp [outputCrossCov_def, hkl]

/-- Output cross-covariance expectation identity for `modeOutputTrajectory`: under a second-order
white-noise realization, $\mathrm{cov}_P(y_{k|i,a}, y_{l|i,b}) = (\Sigma_{y,(k,l)|i})_{a,b}$. -/
theorem cov_modeOutputTrajectory_eq_outputCrossCov {nx nu nz Ω : Type*} [Fintype nx]
    [DecidableEq nx] [Fintype nu] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (M : DiscreteStateSpace nx nu nz) (u : ℕ → nu → ℝ)
    {x₀ : Ω → nx → ℝ} {w : ℕ → Ω → nx → ℝ} {v : ℕ → Ω → nz → ℝ}
    (hR : IsSecondOrderRealization M.mean0 M.cov0 (fun _ ↦ M.covW) (fun _ ↦ M.covV) P x₀ w v)
    (k l : ℕ) (a b : nz) :
    cov[fun ω ↦ modeOutputTrajectory M u x₀ w v k ω a,
        fun ω ↦ modeOutputTrajectory M u x₀ w v l ω b; P] =
      outputCrossCov M k l a b := by
  have hSO := (isSecondOrderRealization_iff M.mean0 M.cov0 (fun _ ↦ M.covW) (fun _ ↦ M.covV) P
    x₀ w v).mp hR
  rcases hSO with ⟨hx₀, hw, hv, _, _, _, _, _, hcovV, _, _, _, _, hvv⟩
  have hmem : ∀ t i, MemLp (fun ω ↦ modeStateTrajectory M u x₀ w t ω i) 2 P := fun t i ↦ by
    rw [modeStateTrajectory_def]
    exact memLp_stateTrajectory (fun _ ↦ M.A) (fun _ ↦ M.B) u (fun _ ↦ 1) hx₀ hw t i
  have huncorr_v : ∀ t m, IsVecUncorrelated P (modeStateTrajectory M u x₀ w t) (v m) :=
    fun t m ↦ by
      rw [modeStateTrajectory_def]
      exact isVecUncorrelated_stateTrajectory_measNoise (fun _ ↦ M.A) (fun _ ↦ M.B) u
        (fun _ ↦ 1) hR t m
  have hCk : MemLp (fun ω ↦ (M.C *ᵥ modeStateTrajectory M u x₀ w k ω) a) 2 P :=
    memLp_mulVec M.C (hmem k) a
  have hCl : MemLp (fun ω ↦ (M.C *ᵥ modeStateTrajectory M u x₀ w l ω) b) 2 P :=
    memLp_mulVec M.C (hmem l) b
  change cov[(fun ω ↦ (M.C *ᵥ modeStateTrajectory M u x₀ w k ω) a) + (fun ω ↦ v k ω a),
    (fun ω ↦ (M.C *ᵥ modeStateTrajectory M u x₀ w l ω) b) + (fun ω ↦ v l ω b); P] = _
  rw [covariance_add_left hCk (hv k a) (hCl.add (hv l b)),
    covariance_add_right hCk hCl (hv l b),
    covariance_add_right (hv k a) hCl (hv l b)]
  have hCC : cov[fun ω ↦ (M.C *ᵥ modeStateTrajectory M u x₀ w k ω) a,
      fun ω ↦ (M.C *ᵥ modeStateTrajectory M u x₀ w l ω) b; P] =
      (M.C * stateCrossCov M k l * M.Cᵀ) a b := by
    change cov[fun ω ↦ ∑ i : nx, M.C a i * modeStateTrajectory M u x₀ w k ω i,
      fun ω ↦ ∑ j : nx, M.C b j * modeStateTrajectory M u x₀ w l ω j; P] = _
    rw [covariance_fun_sum_fun_sum (fun i ↦ (hmem k i).const_mul (M.C a i))
      (fun j ↦ (hmem l j).const_mul (M.C b j)), Finset.sum_comm]
    simp only [covariance_const_mul_left, covariance_const_mul_right,
      cov_modeStateTrajectory_eq_stateCrossCov M u hR k l,
      Matrix.mul_apply, transpose_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hCv : cov[fun ω ↦ (M.C *ᵥ modeStateTrajectory M u x₀ w k ω) a,
      fun ω ↦ v l ω b; P] = 0 :=
    (isVecUncorrelated_iff P _ _).mp
      (isVecUncorrelated_mulVec_left (hmem k) (hv l) (huncorr_v k l) M.C) a b
  have hvC : cov[fun ω ↦ v k ω a,
      fun ω ↦ (M.C *ᵥ modeStateTrajectory M u x₀ w l ω) b; P] = 0 :=
    (isVecUncorrelated_iff P _ _).mp
      (isVecUncorrelated_mulVec_right (hv k) (hmem l) (huncorr_v l k).symm M.C) a b
  rw [hCC, hCv, hvC, add_zero, zero_add]
  by_cases hkl : k = l
  · subst hkl
    rw [outputCrossCov_of_eq, Matrix.add_apply, ← hcovV k, vecCov_apply]
  · rw [outputCrossCov_of_ne M hkl, (isVecUncorrelated_iff P _ _).mp (hvv k l hkl) a b, add_zero]

/-- Equal-time output covariance identity: under a second-order white-noise realization,
$\mathrm{Cov}_P(y_{k|i}) = \Sigma_{y,(k,k)|i}$. -/
theorem vecCov_modeOutputTrajectory {nx nu nz Ω : Type*} [Fintype nx] [DecidableEq nx]
    [Fintype nu] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (M : DiscreteStateSpace nx nu nz) (u : ℕ → nu → ℝ)
    {x₀ : Ω → nx → ℝ} {w : ℕ → Ω → nx → ℝ} {v : ℕ → Ω → nz → ℝ}
    (hR : IsSecondOrderRealization M.mean0 M.cov0 (fun _ ↦ M.covW) (fun _ ↦ M.covV) P x₀ w v)
    (k : ℕ) :
    vecCov P (modeOutputTrajectory M u x₀ w v k) = outputCrossCov M k k :=
  Matrix.ext fun a b ↦ cov_modeOutputTrajectory_eq_outputCrossCov M u hR k k a b

/-- Stacked horizon output mean vector $\bar{y}_{0:N|i} \in \mathbb{R}^{(N+1) \times n_z}$,
evaluated at `(t, j) : Fin (N + 1) × nz` as $(C_i \bar{x}_{t|i})_j$. -/
def stackedOutputMean {nx nu nz : Type*} [Fintype nx] [Fintype nu]
    (M : DiscreteStateSpace nx nu nz) (N : ℕ) (u : ℕ → nu → ℝ) : Fin (N + 1) × nz → ℝ :=
  fun p ↦ (M.C *ᵥ modeMeanState M u p.1.val) p.2

/-- Definitional unfolding of `stackedOutputMean`. -/
lemma stackedOutputMean_def {nx nu nz : Type*} [Fintype nx] [Fintype nu]
    (M : DiscreteStateSpace nx nu nz) (N : ℕ) (u : ℕ → nu → ℝ) :
    stackedOutputMean M N u = fun p ↦ (M.C *ᵥ modeMeanState M u p.1.val) p.2 := by rfl

@[simp, grind =]
lemma stackedOutputMean_apply {nx nu nz : Type*} [Fintype nx] [Fintype nu]
    (M : DiscreteStateSpace nx nu nz) (N : ℕ) (u : ℕ → nu → ℝ) (p : Fin (N + 1) × nz) :
    stackedOutputMean M N u p = (M.C *ᵥ modeMeanState M u p.1.val) p.2 := by rfl

/-- Stacked horizon output covariance matrix $\Sigma_{y|i}$ of dimension
`((N + 1) × nz) × ((N + 1) × nz)` assembling all blocks $\Sigma_{y,(k,l)|i}$ for
$0 \le k, l \le N$. -/
def stackedOutputCov {nx nu nz : Type*} [Fintype nx] [DecidableEq nx]
    (M : DiscreteStateSpace nx nu nz) (N : ℕ) :
    Matrix (Fin (N + 1) × nz) (Fin (N + 1) × nz) ℝ :=
  Matrix.of fun p q ↦ outputCrossCov M p.1.val q.1.val p.2 q.2

/-- Definitional unfolding of `stackedOutputCov`. -/
lemma stackedOutputCov_def {nx nu nz : Type*} [Fintype nx] [DecidableEq nx]
    (M : DiscreteStateSpace nx nu nz) (N : ℕ) :
    stackedOutputCov M N = Matrix.of fun p q ↦ outputCrossCov M p.1.val q.1.val p.2 q.2 := by rfl

@[simp, grind =]
lemma stackedOutputCov_apply {nx nu nz : Type*} [Fintype nx] [DecidableEq nx]
    (M : DiscreteStateSpace nx nu nz) (N : ℕ) (p q : Fin (N + 1) × nz) :
    stackedOutputCov M N p q = outputCrossCov M p.1.val q.1.val p.2 q.2 := by rfl

private lemma stackedOutputCov_eq_decomp {nx nu nz : Type*} [Fintype nx] [DecidableEq nx]
    (M : DiscreteStateSpace nx nu nz) (N : ℕ) :
    let G₀ : Matrix (Fin (N + 1) × nz) nx ℝ :=
      Matrix.of fun p i ↦ (M.C * (M.A ^ p.1.val)) p.2 i
    let Gw : ℕ → Matrix (Fin (N + 1) × nz) nx ℝ := fun m ↦
      Matrix.of fun p i ↦ if m < p.1.val then (M.C * (M.A ^ (p.1.val - 1 - m))) p.2 i else 0
    let BV : Matrix (Fin (N + 1) × nz) (Fin (N + 1) × nz) ℝ :=
      Matrix.of fun p q ↦ if p.1 = q.1 then M.covV p.2 q.2 else 0
    stackedOutputCov M N =
      G₀ * M.cov0 * G₀ᵀ +
        (∑ m ∈ Finset.range N, Gw m * M.covW * (Gw m)ᵀ) + BV := by
  intro G₀ Gw BV
  ext p q
  have hG0 : (G₀ * M.cov0 * G₀ᵀ) p q =
      (M.C * ((M.A ^ p.1.val) * M.cov0 * (M.A ^ q.1.val)ᵀ) * M.Cᵀ) p.2 q.2 := by
    have hassoc : M.C * ((M.A ^ p.1.val) * M.cov0 * (M.A ^ q.1.val)ᵀ) * M.Cᵀ =
        (M.C * (M.A ^ p.1.val)) * M.cov0 * (M.C * (M.A ^ q.1.val))ᵀ := by
      rw [transpose_mul]; simp only [Matrix.mul_assoc]
    rw [hassoc]
    simp only [G₀, Matrix.mul_apply, transpose_apply, of_apply]
  have hGw_term : ∀ m ∈ Finset.range N,
      (Gw m * M.covW * (Gw m)ᵀ) p q =
        if m < min p.1.val q.1.val then
          (M.C * ((M.A ^ (p.1.val - 1 - m)) * M.covW * (M.A ^ (q.1.val - 1 - m))ᵀ) * M.Cᵀ) p.2 q.2
        else 0 := by
    intro m _
    by_cases hp : m < p.1.val <;> by_cases hq : m < q.1.val
    · have hmin : m < min p.1.val q.1.val := lt_min hp hq
      have hassoc :
          M.C * ((M.A ^ (p.1.val - 1 - m)) * M.covW * (M.A ^ (q.1.val - 1 - m))ᵀ) * M.Cᵀ =
            (M.C * (M.A ^ (p.1.val - 1 - m))) * M.covW * (M.C * (M.A ^ (q.1.val - 1 - m)))ᵀ := by
        rw [transpose_mul]; simp only [Matrix.mul_assoc]
      simp only [hmin, ↓reduceIte]
      rw [hassoc]
      simp only [Gw, hp, hq, ↓reduceIte, Matrix.mul_apply, transpose_apply, of_apply]
    · have hmin : ¬ m < min p.1.val q.1.val := fun h ↦ hq (lt_of_lt_of_le h (min_le_right _ _))
      simp [Gw, hp, hq, hmin, Matrix.mul_apply]
    all_goals
      have hmin : ¬ m < min p.1.val q.1.val := fun h ↦ hp (lt_of_lt_of_le h (min_le_left _ _))
      simp [Gw, hp, hq, hmin, Matrix.mul_apply]
  have hmin_le_N : min p.1.val q.1.val ≤ N :=
    le_trans (min_le_left _ _) (Nat.lt_succ_iff.mp p.1.isLt)
  have hGw : (∑ m ∈ Finset.range N, Gw m * M.covW * (Gw m)ᵀ) p q =
      (M.C * (∑ m ∈ Finset.range (min p.1.val q.1.val),
        (M.A ^ (p.1.val - 1 - m)) * M.covW * (M.A ^ (q.1.val - 1 - m))ᵀ) * M.Cᵀ) p.2 q.2 := by
    rw [Matrix.sum_apply, Finset.sum_congr rfl hGw_term, ← Finset.sum_filter]
    have hfilt : (Finset.range N).filter (fun m ↦ m < min p.1.val q.1.val) =
        Finset.range (min p.1.val q.1.val) := by
      ext m; simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨lt_of_lt_of_le h hmin_le_N, h⟩⟩
    rw [hfilt]
    have hmat : M.C * (∑ m ∈ Finset.range (min p.1.val q.1.val),
          (M.A ^ (p.1.val - 1 - m)) * M.covW * (M.A ^ (q.1.val - 1 - m))ᵀ) * M.Cᵀ =
        ∑ m ∈ Finset.range (min p.1.val q.1.val),
          M.C * ((M.A ^ (p.1.val - 1 - m)) * M.covW * (M.A ^ (q.1.val - 1 - m))ᵀ) * M.Cᵀ := by
      rw [Matrix.mul_sum, Matrix.sum_mul]
    rw [hmat, Matrix.sum_apply]
  rw [stackedOutputCov_apply, Matrix.add_apply, Matrix.add_apply, hG0, hGw]
  by_cases hpq : p.1 = q.1
  · simp [BV, hpq, outputCrossCov_of_eq, stateCrossCov_def, Matrix.mul_add, Matrix.add_mul]
  · have hval : p.1.val ≠ q.1.val := fun h ↦ hpq (Fin.ext h)
    simp [BV, hpq, outputCrossCov_of_ne M hval, stateCrossCov_def, Matrix.mul_add, Matrix.add_mul]

/-- **Strict positive definiteness of the stacked horizon output covariance**: whenever `M` is
well-posed ($\Sigma_0 \succeq 0$, $\Sigma_w \succeq 0$, $\Sigma_v \succ 0$), the stacked output
covariance matrix `stackedOutputCov M N` is symmetric positive definite for every horizon $N$. -/
theorem posDef_stackedOutputCov {nx nu nz : Type*} [Fintype nx] [DecidableEq nx] [Finite nz]
    {M : DiscreteStateSpace nx nu nz} (hM : M.IsWellPosed) (N : ℕ) :
    (stackedOutputCov M N).PosDef := by
  cases nonempty_fintype nz
  rw [stackedOutputCov_eq_decomp M N]
  set G₀ : Matrix (Fin (N + 1) × nz) nx ℝ :=
    Matrix.of fun p i ↦ (M.C * (M.A ^ p.1.val)) p.2 i
  set Gw : ℕ → Matrix (Fin (N + 1) × nz) nx ℝ := fun m ↦
    Matrix.of fun p i ↦ if m < p.1.val then (M.C * (M.A ^ (p.1.val - 1 - m))) p.2 i else 0
  set BV : Matrix (Fin (N + 1) × nz) (Fin (N + 1) × nz) ℝ :=
    Matrix.of fun p q ↦ if p.1 = q.1 then M.covV p.2 q.2 else 0
  have h0_psd : (G₀ * M.cov0 * G₀ᵀ).PosSemidef := hM.1.mul_mul_conjTranspose_same G₀
  have hw_psd : (∑ m ∈ Finset.range N, Gw m * M.covW * (Gw m)ᵀ).PosSemidef :=
    posSemidef_sum (Finset.range N) fun m _ ↦ hM.2.1.mul_mul_conjTranspose_same (Gw m)
  have hBV_pos : BV.PosDef := by
    have hBV_symm : BV.IsHermitian := by
      rw [isHermitian_iff_isSymm]
      ext p q
      simp only [BV, transpose_apply, of_apply]
      by_cases h : p.1 = q.1
      · rw [ite_eq_left h.symm, ite_eq_left h]
        exact hM.2.2.isHermitian.isSymm.apply p.2 q.2
      · rw [ite_eq_right (Ne.symm h), ite_eq_right h]
    refine PosDef.of_dotProduct_mulVec_pos hBV_symm fun x hx ↦ ?_
    have hex : ∃ t : Fin (N + 1), (fun j : nz ↦ x (t, j)) ≠ 0 := by
      by_contra! hall
      exact hx (funext fun ⟨t, j⟩ ↦ congrFun (hall t) j)
    obtain ⟨t₀, ht₀⟩ := hex
    have hquad : star x ⬝ᵥ (BV *ᵥ x) =
        ∑ t : Fin (N + 1), star (fun j ↦ x (t, j)) ⬝ᵥ (M.covV *ᵥ fun j ↦ x (t, j)) := by
      simp only [dotProduct, mulVec, star_trivial, BV, of_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      rw [Finset.sum_eq_single t]
      · simp
      · intro s _ hst; simp [hst.symm]
      · exact fun ht ↦ (ht (Finset.mem_univ t)).elim
    rw [hquad]
    exact Finset.sum_pos' (fun t _ ↦ hM.2.2.posSemidef.dotProduct_mulVec_nonneg _)
      ⟨t₀, Finset.mem_univ t₀, hM.2.2.dotProduct_mulVec_pos ht₀⟩
  exact hBV_pos.posSemidef_add (h0_psd.add hw_psd)

/-- Stacked horizon output trajectory vector $y_{0:N|i}(\omega) \in
$\mathbb{R}^{(N+1) \times n_z}$ evaluated at `(t, j) : Fin (N + 1) × nz` as
`modeOutputTrajectory M u x₀ w v t.val ω j`. -/
def stackedModeOutputTrajectory {nx nu nz Ω : Type*} [Fintype nx] [DecidableEq nx] [Fintype nu]
    (M : DiscreteStateSpace nx nu nz) (N : ℕ) (u : ℕ → nu → ℝ) (x₀ : Ω → nx → ℝ)
    (w : ℕ → Ω → nx → ℝ) (v : ℕ → Ω → nz → ℝ) (ω : Ω) : Fin (N + 1) × nz → ℝ :=
  fun p ↦ modeOutputTrajectory M u x₀ w v p.1.val ω p.2

lemma stackedModeOutputTrajectory_def {nx nu nz Ω : Type*} [Fintype nx] [DecidableEq nx]
    [Fintype nu] (M : DiscreteStateSpace nx nu nz) (N : ℕ) (u : ℕ → nu → ℝ)
    (x₀ : Ω → nx → ℝ) (w : ℕ → Ω → nx → ℝ) (v : ℕ → Ω → nz → ℝ) :
    stackedModeOutputTrajectory M N u x₀ w v =
      fun ω p ↦ modeOutputTrajectory M u x₀ w v p.1.val ω p.2 := by rfl

@[simp, grind =]
lemma stackedModeOutputTrajectory_apply {nx nu nz Ω : Type*} [Fintype nx] [DecidableEq nx]
    [Fintype nu] (M : DiscreteStateSpace nx nu nz) (N : ℕ) (u : ℕ → nu → ℝ)
    (x₀ : Ω → nx → ℝ) (w : ℕ → Ω → nx → ℝ) (v : ℕ → Ω → nz → ℝ)
    (ω : Ω) (p : Fin (N + 1) × nz) :
    stackedModeOutputTrajectory M N u x₀ w v ω p =
      modeOutputTrajectory M u x₀ w v p.1.val ω p.2 := by rfl

private noncomputable def modeStateStepCLM {nx : Type*} [Fintype nx] [DecidableEq nx]
    (A : Matrix nx nx ℝ) (M : ℕ) (t : ℕ) :
    (EuclideanSpace ℝ nx × (Fin M → EuclideanSpace ℝ nx)) →L[ℝ] EuclideanSpace ℝ nx :=
  Nat.rec
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ nx) (Fin M → EuclideanSpace ℝ nx))
    (fun k ih ↦
      (Matrix.toEuclideanLin A).toContinuousLinearMap.comp ih +
        if hk : k < M then
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M ↦ EuclideanSpace ℝ nx)
              ⟨k, hk⟩).comp
            (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ nx) (Fin M → EuclideanSpace ℝ nx))
        else 0)
    t

private lemma modeStateStepCLM_apply {nx nu nz Ω : Type*} [Fintype nx] [DecidableEq nx]
    [Fintype nu] (M : DiscreteStateSpace nx nu nz) (u : ℕ → nu → ℝ) (x₀ : Ω → nx → ℝ)
    (w : ℕ → Ω → nx → ℝ) (K : ℕ) (t : ℕ) (ht : t ≤ K) (ω : Ω) :
    (modeStateStepCLM M.A K t
        (WithLp.toLp 2 (x₀ ω), fun r : Fin K ↦ WithLp.toLp 2 (w r.val ω))).ofLp =
      modeStateTrajectory M u x₀ w t ω -
        (∑ j ∈ Finset.range t, ((M.A ^ (t - 1 - j)) * M.B) *ᵥ u j) := by
  induction t with
  | zero =>
    simp [modeStateStepCLM, modeStateTrajectory_zero]
  | succ t ih =>
    have ht' : t < K := ht
    have htle : t ≤ K := Nat.le_of_lt ht'
    rw [modeStateTrajectory_succ, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self,
      pow_zero, Matrix.one_mul]
    have hlin : (modeStateStepCLM M.A K (t + 1)
        (WithLp.toLp 2 (x₀ ω), fun r : Fin K ↦ WithLp.toLp 2 (w r.val ω))).ofLp =
        M.A *ᵥ (modeStateStepCLM M.A K t
          (WithLp.toLp 2 (x₀ ω), fun r : Fin K ↦ WithLp.toLp 2 (w r.val ω))).ofLp +
        w t ω := by
      simp [modeStateStepCLM, ht', Matrix.toLpLin_apply]
    rw [hlin, ih htle, Matrix.mulVec_sub]
    have hsum : M.A *ᵥ ∑ j ∈ Finset.range t, ((M.A ^ (t - 1 - j)) * M.B) *ᵥ u j =
        ∑ j ∈ Finset.range t, ((M.A ^ (t - j)) * M.B) *ᵥ u j := by
      simp only [Matrix.mulVec_sum, Matrix.mulVec_mulVec]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjt : j < t := Finset.mem_range.mp hj
      rw [← Matrix.mul_assoc, ← pow_succ', show t - j = t - 1 - j + 1 by omega]
    rw [hsum]
    abel

private abbrev EucShockSpace.{u} (nx nz : Type u) (N : ℕ) :
    Unit ⊕ Fin N ⊕ Fin (N + 1) → Type u
  | Sum.inl _ => EuclideanSpace ℝ nx
  | Sum.inr (Sum.inl _) => EuclideanSpace ℝ nx
  | Sum.inr (Sum.inr _) => EuclideanSpace ℝ nz

private instance instMeasurableSpaceEucShockSpace.{u} (nx nz : Type u)
    (N : ℕ) : ∀ idx : Unit ⊕ Fin N ⊕ Fin (N + 1), MeasurableSpace (EucShockSpace nx nz N idx)
  | Sum.inl _ => inferInstanceAs (MeasurableSpace (EuclideanSpace ℝ nx))
  | Sum.inr (Sum.inl _) => inferInstanceAs (MeasurableSpace (EuclideanSpace ℝ nx))
  | Sum.inr (Sum.inr _) => inferInstanceAs (MeasurableSpace (EuclideanSpace ℝ nz))

private lemma hasGaussianLaw_of_hasLaw {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E]
    [AddCommMonoid E] [Module ℝ E] [MeasurableSpace E] {X : Ω → E} {μ : Measure E}
    {P : Measure Ω} [IsGaussian μ] (hX : HasLaw X μ P) : HasGaussianLaw X P where
  isGaussian_map := by rwa [hX.map_eq]

private lemma hasGaussianLaw_add_const {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] {X : Ω → E} {P : Measure Ω}
    (hX : HasGaussianLaw X P) (c : E) :
    HasGaussianLaw (fun ω ↦ X ω + c) P := by
  have : IsGaussian (P.map X) := hX.isGaussian_map
  have hmap : P.map (fun ω ↦ X ω + c) = (P.map X).map (fun x ↦ x + c) := by
    rw [AEMeasurable.map_map_of_aemeasurable (measurable_add_const c).aemeasurable hX.aemeasurable]
    rfl
  refine ⟨(measurable_add_const c).comp_aemeasurable hX.aemeasurable, ?_⟩
  rw [hmap]
  infer_instance

/-- **Exact multivariate Gaussian law of the stacked horizon output trajectory**: under a Gaussian
state-space realization `IsGaussianRealization M.mean0 M.cov0 (fun _ ↦ M.covW) (fun _ ↦ M.covV) P
x₀ w v` for a well-posed mode `M`, the stacked output trajectory `toLp 2 ∘
stackedModeOutputTrajectory M N u x₀ w v` has exact law `multivariateGaussian (toLp 2
(stackedOutputMean M N u)) (stackedOutputCov M N)`. -/
theorem hasLaw_stackedModeOutputTrajectory.{u} {nx nu nz : Type u} {Ω : Type*} [Fintype nx]
    [DecidableEq nx] [Fintype nu] [Fintype nz] [DecidableEq nz] [MeasurableSpace Ω] {P : Measure Ω}
    (M : DiscreteStateSpace nx nu nz) (hM : M.IsWellPosed) (N : ℕ) (u : ℕ → nu → ℝ)
    {x₀ : Ω → nx → ℝ} {w : ℕ → Ω → nx → ℝ} {v : ℕ → Ω → nz → ℝ}
    (hG : IsGaussianRealization M.mean0 M.cov0 (fun _ ↦ M.covW) (fun _ ↦ M.covV) P x₀ w v) :
    HasLaw (fun ω ↦ WithLp.toLp 2 (stackedModeOutputTrajectory M N u x₀ w v ω))
      (multivariateGaussian (WithLp.toLp 2 (stackedOutputMean M N u)) (stackedOutputCov M N))
      P := by
  have hSO : IsSecondOrderRealization M.mean0 M.cov0 (fun _ ↦ M.covW) (fun _ ↦ M.covV)
      P x₀ w v := hG.isSecondOrderRealization hM.isWellPosedStateSpaceCov
  rcases (isGaussianRealization_iff M.mean0 M.cov0 (fun _ ↦ M.covW) (fun _ ↦ M.covV) P
    x₀ w v).mp hG with ⟨hx₀_law, hw_law, hv_law, hind⟩
  have hx₀_g : HasGaussianLaw (fun ω ↦ WithLp.toLp 2 (x₀ ω)) P :=
    hasGaussianLaw_of_hasLaw hx₀_law
  have hProb : IsProbabilityMeasure P := hx₀_g.isProbabilityMeasure
  let X₀ : Ω → EuclideanSpace ℝ nx := fun ω ↦ WithLp.toLp 2 (x₀ ω)
  let W : Fin N → Ω → EuclideanSpace ℝ nx := fun r ω ↦ WithLp.toLp 2 (w r.val ω)
  let V : Fin (N + 1) → Ω → EuclideanSpace ℝ nz := fun t ω ↦ WithLp.toLp 2 (v t.val ω)
  let enc : Unit ⊕ Fin N ⊕ Fin (N + 1) → Unit ⊕ ℕ ⊕ ℕ
    | Sum.inl () => Sum.inl ()
    | Sum.inr (Sum.inl r) => Sum.inr (Sum.inl r.val)
    | Sum.inr (Sum.inr t) => Sum.inr (Sum.inr t.val)
  have henc_inj : Function.Injective enc := by
    rintro (⟨⟨⟩⟩ | r₁ | t₁) (⟨⟨⟩⟩ | r₂ | t₂) h <;> dsimp only [enc] at h
    · rfl
    · cases h
    · cases h
    · cases h
    · exact congrArg (Sum.inr ∘ Sum.inl) (Fin.ext (Sum.inl.inj (Sum.inr.inj h)))
    · cases Sum.inr.inj h
    · cases h
    · cases Sum.inr.inj h
    · exact congrArg (Sum.inr ∘ Sum.inr) (Fin.ext (Sum.inr.inj (Sum.inr.inj h)))
  let toEuc : (idx : Unit ⊕ Fin N ⊕ Fin (N + 1)) →
      ShockSpace nx nx nz (enc idx) → EucShockSpace nx nz N idx
    | Sum.inl () => WithLp.toLp 2
    | Sum.inr (Sum.inl _) => WithLp.toLp 2
    | Sum.inr (Sum.inr _) => WithLp.toLp 2
  have htoEuc_meas : ∀ idx, Measurable (toEuc idx) := by
    rintro (⟨⟨⟩⟩ | _ | _) <;> exact (PiLp.continuous_toLp 2 _).measurable
  have hind_sub := (hind.precomp henc_inj).comp toEuc htoEuc_meas
  have hW_ind : iIndepFun W P :=
    hind_sub.precomp (g := fun r : Fin N ↦ Sum.inr (Sum.inl r))
      (fun r₁ r₂ h ↦ by simpa using h)
  have hV_ind : iIndepFun V P :=
    hind_sub.precomp (g := fun t : Fin (N + 1) ↦ Sum.inr (Sum.inr t))
      (fun t₁ t₂ h ↦ by simpa using h)
  have hW_g : HasGaussianLaw (fun ω ↦ (W · ω)) P :=
    iIndepFun.hasGaussianLaw (fun r ↦ hasGaussianLaw_of_hasLaw (hw_law r.val)) hW_ind
  have hV_g : HasGaussianLaw (fun ω ↦ (V · ω)) P :=
    iIndepFun.hasGaussianLaw (fun t ↦ hasGaussianLaw_of_hasLaw (hv_law t.val)) hV_ind
  have hind_aem : ∀ idx : Unit ⊕ Fin N ⊕ Fin (N + 1),
      AEMeasurable (toEuc idx ∘ shockFamily x₀ w v (enc idx)) P := by
    rintro (⟨⟨⟩⟩ | r | t)
    · exact hx₀_g.aemeasurable
    · exact (hasGaussianLaw_of_hasLaw (hw_law r.val)).aemeasurable
    · exact (hasGaussianLaw_of_hasLaw (hv_law t.val)).aemeasurable
  let S₀ : Finset (Unit ⊕ Fin N ⊕ Fin (N + 1)) := {Sum.inl ()}
  let S₁ : Finset (Unit ⊕ Fin N ⊕ Fin (N + 1)) :=
    Finset.univ.image (fun r : Fin N ↦ Sum.inr (Sum.inl r))
  let S₂ : Finset (Unit ⊕ Fin N ⊕ Fin (N + 1)) :=
    Finset.univ.image (fun t : Fin (N + 1) ↦ Sum.inr (Sum.inr t))
  have hS₀₁ : Disjoint S₀ S₁ := by
    rw [Finset.disjoint_left]
    intro x hx₀ hx₁
    simp only [S₀, Finset.mem_singleton] at hx₀
    subst hx₀
    simp [S₁] at hx₁
  have hS₀₁₂ : Disjoint (S₀ ∪ S₁) S₂ := by
    rw [Finset.disjoint_left]
    intro x hx₀₁ hx₂
    simp only [S₀, S₁, Finset.mem_union, Finset.mem_singleton, Finset.mem_image] at hx₀₁
    simp only [S₂, Finset.mem_image] at hx₂
    rcases hx₂ with ⟨t, _, rfl⟩
    rcases hx₀₁ with h | ⟨r, _, h⟩ <;> simp at h
  have h01_ind := hind_sub.indepFun_finset₀ S₀ S₁ hS₀₁ hind_aem
  have h012_ind := hind_sub.indepFun_finset₀ (S₀ ∪ S₁) S₂ hS₀₁₂ hind_aem
  have hX₀W_ind : X₀ ⟂ᵢ[P] (fun ω ↦ (W · ω)) := by
    let i₀ : S₀ := ⟨Sum.inl (), Finset.mem_singleton_self _⟩
    let i₁ : Fin N → S₁ :=
      fun r ↦ ⟨Sum.inr (Sum.inl r), Finset.mem_image_of_mem _ (Finset.mem_univ r)⟩
    let f₀ : ((i : S₀) → EucShockSpace nx nz N i.1) → EuclideanSpace ℝ nx :=
      fun g ↦ g i₀
    let f₁ : ((i : S₁) → EucShockSpace nx nz N i.1) → (Fin N → EuclideanSpace ℝ nx) :=
      fun g r ↦ g (i₁ r)
    exact h01_ind.comp (φ := f₀) (ψ := f₁)
      (measurable_pi_apply i₀)
      (Measurable.of_eval fun r ↦ measurable_pi_apply (i₁ r))
  have hX₀W_g : HasGaussianLaw (fun ω ↦ (X₀ ω, (W · ω))) P :=
    hX₀W_ind.hasGaussianLaw hx₀_g hW_g
  have hX₀W_V_ind : (fun ω ↦ (X₀ ω, (W · ω))) ⟂ᵢ[P] (fun ω ↦ (V · ω)) := by
    let j₀ : (S₀ ∪ S₁ : Finset _) :=
      ⟨Sum.inl (), Finset.mem_union_left _ (Finset.mem_singleton_self _)⟩
    let j₁ : Fin N → (S₀ ∪ S₁ : Finset _) := fun r ↦
      ⟨Sum.inr (Sum.inl r),
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ r))⟩
    let j₂ : Fin (N + 1) → S₂ :=
      fun t ↦ ⟨Sum.inr (Sum.inr t), Finset.mem_image_of_mem _ (Finset.mem_univ t)⟩
    let f₀₁ : ((i : (S₀ ∪ S₁ : Finset _)) → EucShockSpace nx nz N i.1) →
        EuclideanSpace ℝ nx × (Fin N → EuclideanSpace ℝ nx) :=
      fun g ↦ (g j₀, fun r ↦ g (j₁ r))
    let f₂ : ((i : S₂) → EucShockSpace nx nz N i.1) → (Fin (N + 1) → EuclideanSpace ℝ nz) :=
      fun g t ↦ g (j₂ t)
    exact h012_ind.comp (φ := f₀₁) (ψ := f₂)
      ((measurable_pi_apply j₀).prodMk
        (Measurable.of_eval fun r ↦ measurable_pi_apply (j₁ r)))
      (Measurable.of_eval fun t ↦ measurable_pi_apply (j₂ t))
  have hall_g : HasGaussianLaw (fun ω ↦ ((X₀ ω, (W · ω)), (V · ω))) P :=
    hX₀W_V_ind.hasGaussianLaw hX₀W_g hV_g
  let L : ((EuclideanSpace ℝ nx × (Fin N → EuclideanSpace ℝ nx)) ×
        (Fin (N + 1) → EuclideanSpace ℝ nz)) →L[ℝ]
      EuclideanSpace ℝ (Fin (N + 1) × nz) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (N + 1) × nz ↦ ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun p : Fin (N + 1) × nz ↦
        (EuclideanSpace.proj (𝕜 := ℝ) p.2).comp
          (((Matrix.toEuclideanLin M.C).toContinuousLinearMap.comp
              (modeStateStepCLM M.A N p.1.val)).comp
            (ContinuousLinearMap.fst ℝ _ _) +
          (ContinuousLinearMap.proj (R := ℝ)
              (φ := fun _ : Fin (N + 1) ↦ EuclideanSpace ℝ nz) p.1).comp
            (ContinuousLinearMap.snd ℝ _ _)))
  let detShift : EuclideanSpace ℝ (Fin (N + 1) × nz) :=
    WithLp.toLp 2 fun p : Fin (N + 1) × nz ↦
      (M.C *ᵥ ∑ j ∈ Finset.range p.1.val, ((M.A ^ (p.1.val - 1 - j)) * M.B) *ᵥ u j) p.2
  have hY_eq : (fun ω ↦ WithLp.toLp 2 (stackedModeOutputTrajectory M N u x₀ w v ω)) =
      fun ω ↦ L ((X₀ ω, (W · ω)), (V · ω)) + detShift := by
    ext ω ⟨t, j⟩
    simp only [stackedModeOutputTrajectory_apply, modeOutputTrajectory_apply, PiLp.add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      PiLp.continuousLinearEquiv_symm_apply, ContinuousLinearMap.pi_apply,
      EuclideanSpace.coe_proj, add_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply,
      L, detShift, X₀, W, V]
    rw [modeStateStepCLM_apply M u x₀ w N t.val (Nat.lt_succ_iff.mp t.isLt) ω,
      Matrix.mulVec_sub]
    simp only [Pi.sub_apply]
    ring
  have hY_g : HasGaussianLaw
      (fun ω ↦ WithLp.toLp 2 (stackedModeOutputTrajectory M N u x₀ w v ω)) P := by
    rw [hY_eq]
    exact hasGaussianLaw_add_const (hall_g.map_fun L) detShift
  have hmem : ∀ p : Fin (N + 1) × nz,
      MemLp (fun ω ↦ stackedModeOutputTrajectory M N u x₀ w v ω p) 2 P := fun p ↦ by
    have hSO' := (isSecondOrderRealization_iff M.mean0 M.cov0 (fun _ ↦ M.covW)
      (fun _ ↦ M.covV) P x₀ w v).mp hSO
    rcases hSO' with ⟨hx₀, hw, hv, _⟩
    have hxk : ∀ i, MemLp (fun ω ↦ modeStateTrajectory M u x₀ w p.1.val ω i) 2 P := by
      rw [modeStateTrajectory_def]
      exact memLp_stateTrajectory (fun _ ↦ M.A) (fun _ ↦ M.B) u (fun _ ↦ 1) hx₀ hw p.1.val
    exact (memLp_mulVec M.C hxk p.2).add (hv p.1.val p.2)
  have hS_psd : (stackedOutputCov M N).PosSemidef := (posDef_stackedOutputCov hM N).posSemidef
  refine ⟨hY_g.aemeasurable, ?_⟩
  have : IsGaussian (P.map (fun ω ↦ WithLp.toLp 2 (stackedModeOutputTrajectory M N u x₀ w v ω))) :=
    hY_g.isGaussian_map
  apply IsGaussian.ext
  · simp only [id_eq, integral_id_multivariateGaussian]
    have hint_coord : ∀ p : Fin (N + 1) × nz,
        Integrable (fun ω ↦ (WithLp.toLp 2 (stackedModeOutputTrajectory M N u x₀ w v ω)) p) P :=
      fun p ↦ (hmem p).integrable one_le_two
    rw [integral_map (f := fun x ↦ x) hY_g.aemeasurable aestronglyMeasurable_id]
    ext p
    rw [eval_integral_piLp (q := 2) hint_coord p]
    have hmean_p := congrFun (vecMean_modeOutputTrajectory M u hSO p.1.val) p.2
    simpa [vecMean_apply] using hmean_p
  · ext x y
    have hmap_lp : MemLp id 2
        (P.map (fun ω ↦ WithLp.toLp 2 (stackedModeOutputTrajectory M N u x₀ w v ω))) :=
      (memLp_map_measure_iff aestronglyMeasurable_id hY_g.aemeasurable).mpr hY_g.memLp_two
    rw [covarianceBilin_eq_covMatrix _ hmap_lp, covarianceBilin_multivariateGaussian hS_psd]
    have hcov_eq : covMatrix
        (P.map (fun ω ↦ WithLp.toLp 2 (stackedModeOutputTrajectory M N u x₀ w v ω))) =
        stackedOutputCov M N := by
      ext p q
      rw [covMatrix_apply, covariance_map (by fun_prop) (by fun_prop) hY_g.aemeasurable]
      exact cov_modeOutputTrajectory_eq_outputCrossCov M u hSO p.1.val q.1.val p.2 q.2
    rw [hcov_eq, Matrix.toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct,
      WithLp.ofLp_toLp, star_trivial, dotProduct_comm]

end TrajectoriesAndMoments

attribute [nolint defsWithUnderscore]
  modeStateTrajectory modeOutputTrajectory modeMeanState stateCrossCov outputCrossCov
  stackedOutputMean stackedOutputCov stackedModeOutputTrajectory

end Papers.arxiv_2209_06760
