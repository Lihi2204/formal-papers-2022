module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhong Tian, Zhengchuan Chen, Min Wang,
   Yunjian Jia, Wanli Wen, "Reconfigurable Intelligent Surface-Aided Spectrum Sharing Coexisting
   with Multiple Primary Networks", arXiv:2203.00508 (v2), https://arxiv.org/abs/2203.00508.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# RIS-Aided Spectrum Sharing System Model and Augmented Channel Liftings

Formalizes the Section II system model of Tian et al. (`arXiv:2203.00508v2`):

1. **Baseband signals, SINR/SIR, and interference**: diagonal RIS reflecting matrix
   `risDiagMatrix`, primary and secondary received signals (`puReceivedSignal`,
   `suReceivedSignal`), secondary SINR/SIR (`suSinr`, `suSir`), primary interference
   (`puInterference`), and achievable rate (`suAchievableRate`).
2. **Augmented channel and covariance liftings**: augmented reflecting vector
   `augReflectingVec` (`[conj θ; 1]`), lifted channel matrices `augChannelMatrix`,
   lifted interference vectors `augInterfChannel`, rank-one covariances `augInterfCov`,
   and exact algebraic identities equating the lifted quadratic forms in P0 with the
   physical cascaded-plus-direct links (`augChannelMatrix_dot_eq`,
   `hermitianQuadForm_augInterfCov_eq`, `liftedSir_eq_suSir`).
3. **Semidefiniteness, convexity, compactness, and rate-SIR equivalence**: positive
   semidefiniteness of rank-one outer products and weighted interference covariances,
   convexity of Hermitian PSD quadratic forms, convexity and compactness of the P0
   RIS feasible set (`convex_p0ThetaFeasibleSet`, `isCompact_p0ThetaFeasibleSet`), and
   monotonicity equivalence between achievable rate and SIR.

## Main declarations

* `Papers.arxiv_2203_00508.risDiagMatrix`, `Papers.arxiv_2203_00508.puReceivedSignal`,
  `Papers.arxiv_2203_00508.suReceivedSignal`, `Papers.arxiv_2203_00508.suSinr`,
  `Papers.arxiv_2203_00508.suSir`, `Papers.arxiv_2203_00508.puInterference`,
  `Papers.arxiv_2203_00508.suAchievableRate`
* `Papers.arxiv_2203_00508.augReflectingVec`, `Papers.arxiv_2203_00508.augChannelMatrix`,
  `Papers.arxiv_2203_00508.augInterfChannel`, `Papers.arxiv_2203_00508.augInterfCov`,
  `Papers.arxiv_2203_00508.hermitianQuadForm`, `Papers.arxiv_2203_00508.totalInterfCov`,
  `Papers.arxiv_2203_00508.liftedSir`
* `Papers.arxiv_2203_00508.augChannelMatrix_dot_eq`,
  `Papers.arxiv_2203_00508.hermitianQuadForm_augInterfCov_eq`,
  `Papers.arxiv_2203_00508.liftedSir_eq_suSir`
* `Papers.arxiv_2203_00508.vecMulVec_self_star_posSemidef`,
  `Papers.arxiv_2203_00508.totalInterfCov_posSemidef`,
  `Papers.arxiv_2203_00508.convexOn_hermitianQuadForm`,
  `Papers.arxiv_2203_00508.convex_p0ThetaFeasibleSet`,
  `Papers.arxiv_2203_00508.isCompact_p0ThetaFeasibleSet`,
  `Papers.arxiv_2203_00508.suAchievableRate_le_iff_le`

## Source correspondence

* `RISSS_arx_tz.tex` lines 97–173: equations  (1),  (2),
   (3),  (4), problem P0 (–),
  augmented channels `\hat{\mathbf{H}}_s`, `\hat{\mathbf{H}}_{s,j}`, `\tilde{\mathbf{h}}_{j,r,b}`,
  `\tilde{\mathbf{\Phi}}_{j,b}`, PSD and convexity discussion, and rate-SIR equivalence.

## Formalization Notes

* In `RISSS_arx_tz.tex` line 153, the paper writes `\hat{\bm{\theta}}^H = [\bm{\theta}^H \ 1]`
  (which conjugates `\bm{\theta}` inside `\hat{\bm{\theta}}^H \hat{\mathbf{H}}_s`) and uses
  `h_{j,b}` in `\tilde{\mathbf{h}}_{j,r,b}` where equation (3) had `h_{p_j,b}`. Defining
  `augReflectingVec` with entries `star (θ n)` (so `\hat{\bm{\theta}}^H = [\bm{\theta}^T \ 1]`)
  and `h_{p_j,b}` restores exact equality with equations (3)–(4); see
  `augReflectingVec_conjugation_erratum_witness`.
-/

namespace Papers.arxiv_2203_00508

open scoped BigOperators Matrix ComplexOrder

@[expose] public section

/-! ### Diagonal RIS Matrix, Signals, SINR/SIR, and Achievable Rate -/

/-- Diagonal reflecting coefficient matrix `\mathbf{\Theta} = \mathrm{diag}(\bm{\theta})`
of an `N`-element reconfigurable intelligent surface. -/
noncomputable def risDiagMatrix {N : ℕ} (θ : EuclideanSpace ℂ (Fin N)) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal θ

theorem risDiagMatrix_def {N : ℕ} (θ : EuclideanSpace ℂ (Fin N)) :
    risDiagMatrix θ = Matrix.diagonal θ := rfl

@[simp]
theorem risDiagMatrix_apply {N : ℕ} (θ : EuclideanSpace ℂ (Fin N)) (i j : Fin N) :
    risDiagMatrix θ i j = if i = j then θ i else 0 := by
  simp [risDiagMatrix, Matrix.diagonal_apply]

/-- Received baseband signal `y_j` at the `j`-th primary user. -/
noncomputable def puReceivedSignal {N M : ℕ}
    (h_rj h_pjr : EuclideanSpace ℂ (Fin N)) (H_sr : Matrix (Fin N) (Fin M) ℂ)
    (h_sj : EuclideanSpace ℂ (Fin M)) (h_j : ℂ) (P_j : ℝ) (x_j x_s z_j : ℂ)
    (θ : EuclideanSpace ℂ (Fin N)) (v_s : EuclideanSpace ℂ (Fin M)) : ℂ :=
  (star h_rj ⬝ᵥ (risDiagMatrix θ *ᵥ h_pjr) + h_j) * (Real.sqrt P_j : ℂ) * x_j +
    (star h_rj ⬝ᵥ (risDiagMatrix θ *ᵥ (H_sr *ᵥ v_s)) + star h_sj ⬝ᵥ v_s) * x_s + z_j

theorem puReceivedSignal_def {N M : ℕ}
    (h_rj h_pjr : EuclideanSpace ℂ (Fin N)) (H_sr : Matrix (Fin N) (Fin M) ℂ)
    (h_sj : EuclideanSpace ℂ (Fin M)) (h_j : ℂ) (P_j : ℝ) (x_j x_s z_j : ℂ)
    (θ : EuclideanSpace ℂ (Fin N)) (v_s : EuclideanSpace ℂ (Fin M)) :
    puReceivedSignal h_rj h_pjr H_sr h_sj h_j P_j x_j x_s z_j θ v_s =
      (star h_rj ⬝ᵥ (risDiagMatrix θ *ᵥ h_pjr) + h_j) * (Real.sqrt P_j : ℂ) * x_j +
        (star h_rj ⬝ᵥ (risDiagMatrix θ *ᵥ (H_sr *ᵥ v_s)) + star h_sj ⬝ᵥ v_s) * x_s + z_j :=
  rfl

/-- Received baseband signal `y_b` at the secondary user. -/
noncomputable def suReceivedSignal {J N M : ℕ}
    (h_rb : EuclideanSpace ℂ (Fin N)) (H_sr : Matrix (Fin N) (Fin M) ℂ)
    (h_s : EuclideanSpace ℂ (Fin M)) (h_pjr : Fin J → EuclideanSpace ℂ (Fin N))
    (h_pjb : Fin J → ℂ) (P : Fin J → ℝ) (x : Fin J → ℂ) (x_s z_b : ℂ)
    (θ : EuclideanSpace ℂ (Fin N)) (v_s : EuclideanSpace ℂ (Fin M)) : ℂ :=
  (star h_rb ⬝ᵥ (risDiagMatrix θ *ᵥ (H_sr *ᵥ v_s)) + star h_s ⬝ᵥ v_s) * x_s +
    ∑ j : Fin J, (star h_rb ⬝ᵥ (risDiagMatrix θ *ᵥ h_pjr j) + h_pjb j) *
      (Real.sqrt (P j) : ℂ) * x j + z_b

theorem suReceivedSignal_def {J N M : ℕ}
    (h_rb : EuclideanSpace ℂ (Fin N)) (H_sr : Matrix (Fin N) (Fin M) ℂ)
    (h_s : EuclideanSpace ℂ (Fin M)) (h_pjr : Fin J → EuclideanSpace ℂ (Fin N))
    (h_pjb : Fin J → ℂ) (P : Fin J → ℝ) (x : Fin J → ℂ) (x_s z_b : ℂ)
    (θ : EuclideanSpace ℂ (Fin N)) (v_s : EuclideanSpace ℂ (Fin M)) :
    suReceivedSignal h_rb H_sr h_s h_pjr h_pjb P x x_s z_b θ v_s =
      (star h_rb ⬝ᵥ (risDiagMatrix θ *ᵥ (H_sr *ᵥ v_s)) + star h_s ⬝ᵥ v_s) * x_s +
        ∑ j : Fin J, (star h_rb ⬝ᵥ (risDiagMatrix θ *ᵥ h_pjr j) + h_pjb j) *
          (Real.sqrt (P j) : ℂ) * x j + z_b :=
  rfl

/-- Signal-to-interference-plus-noise ratio `\gamma_b` at the secondary user. -/
noncomputable def suSinr {J N M : ℕ}
    (h_rb : EuclideanSpace ℂ (Fin N)) (H_sr : Matrix (Fin N) (Fin M) ℂ)
    (h_s : EuclideanSpace ℂ (Fin M)) (h_pjr : Fin J → EuclideanSpace ℂ (Fin N))
    (h_pjb : Fin J → ℂ) (P : Fin J → ℝ) (σ_b_sq : ℝ)
    (θ : EuclideanSpace ℂ (Fin N)) (v_s : EuclideanSpace ℂ (Fin M)) : ℝ :=
  ‖star h_rb ⬝ᵥ (risDiagMatrix θ *ᵥ (H_sr *ᵥ v_s)) + star h_s ⬝ᵥ v_s‖ ^ 2 /
    (∑ j : Fin J, P j * ‖star h_rb ⬝ᵥ (risDiagMatrix θ *ᵥ h_pjr j) + h_pjb j‖ ^ 2 + σ_b_sq)

theorem suSinr_def {J N M : ℕ}
    (h_rb : EuclideanSpace ℂ (Fin N)) (H_sr : Matrix (Fin N) (Fin M) ℂ)
    (h_s : EuclideanSpace ℂ (Fin M)) (h_pjr : Fin J → EuclideanSpace ℂ (Fin N))
    (h_pjb : Fin J → ℂ) (P : Fin J → ℝ) (σ_b_sq : ℝ)
    (θ : EuclideanSpace ℂ (Fin N)) (v_s : EuclideanSpace ℂ (Fin M)) :
    suSinr h_rb H_sr h_s h_pjr h_pjb P σ_b_sq θ v_s =
      ‖star h_rb ⬝ᵥ (risDiagMatrix θ *ᵥ (H_sr *ᵥ v_s)) + star h_s ⬝ᵥ v_s‖ ^ 2 /
        (∑ j : Fin J, P j * ‖star h_rb ⬝ᵥ (risDiagMatrix θ *ᵥ h_pjr j) + h_pjb j‖ ^ 2 + σ_b_sq) :=
  rfl

/-- Interference-limited signal-to-interference ratio (`\sigma_b^2 = 0` in ). -/
noncomputable def suSir {J N M : ℕ}
    (h_rb : EuclideanSpace ℂ (Fin N)) (H_sr : Matrix (Fin N) (Fin M) ℂ)
    (h_s : EuclideanSpace ℂ (Fin M)) (h_pjr : Fin J → EuclideanSpace ℂ (Fin N))
    (h_pjb : Fin J → ℂ) (P : Fin J → ℝ)
    (θ : EuclideanSpace ℂ (Fin N)) (v_s : EuclideanSpace ℂ (Fin M)) : ℝ :=
  suSinr h_rb H_sr h_s h_pjr h_pjb P 0 θ v_s

theorem suSir_def {J N M : ℕ}
    (h_rb : EuclideanSpace ℂ (Fin N)) (H_sr : Matrix (Fin N) (Fin M) ℂ)
    (h_s : EuclideanSpace ℂ (Fin M)) (h_pjr : Fin J → EuclideanSpace ℂ (Fin N))
    (h_pjb : Fin J → ℂ) (P : Fin J → ℝ)
    (θ : EuclideanSpace ℂ (Fin N)) (v_s : EuclideanSpace ℂ (Fin M)) :
    suSir h_rb H_sr h_s h_pjr h_pjb P θ v_s =
      ‖star h_rb ⬝ᵥ (risDiagMatrix θ *ᵥ (H_sr *ᵥ v_s)) + star h_s ⬝ᵥ v_s‖ ^ 2 /
        (∑ j : Fin J, P j * ‖star h_rb ⬝ᵥ (risDiagMatrix θ *ᵥ h_pjr j) + h_pjb j‖ ^ 2) := by
  simp [suSir, suSinr]

/-- Interference power `\Gamma_j` caused by the secondary access point at the `j`-th primary
user. -/
noncomputable def puInterference {N M : ℕ}
    (h_rj : EuclideanSpace ℂ (Fin N)) (H_sr : Matrix (Fin N) (Fin M) ℂ)
    (h_sj : EuclideanSpace ℂ (Fin M))
    (θ : EuclideanSpace ℂ (Fin N)) (v_s : EuclideanSpace ℂ (Fin M)) : ℝ :=
  ‖star h_rj ⬝ᵥ (risDiagMatrix θ *ᵥ (H_sr *ᵥ v_s)) + star h_sj ⬝ᵥ v_s‖ ^ 2

theorem puInterference_def {N M : ℕ}
    (h_rj : EuclideanSpace ℂ (Fin N)) (H_sr : Matrix (Fin N) (Fin M) ℂ)
    (h_sj : EuclideanSpace ℂ (Fin M))
    (θ : EuclideanSpace ℂ (Fin N)) (v_s : EuclideanSpace ℂ (Fin M)) :
    puInterference h_rj H_sr h_sj θ v_s =
      ‖star h_rj ⬝ᵥ (risDiagMatrix θ *ᵥ (H_sr *ᵥ v_s)) + star h_sj ⬝ᵥ v_s‖ ^ 2 :=
  rfl

/-- Achievable spectral efficiency `\log_2(1 + \mathrm{SIR})` in bits/s/Hz. -/
noncomputable def suAchievableRate (sir : ℝ) : ℝ :=
  Real.logb 2 (1 + sir)

theorem suAchievableRate_def (sir : ℝ) : suAchievableRate sir = Real.logb 2 (1 + sir) := rfl

/-! ### Augmented Channel Matrices, Covariance Matrices, and Lifting Identities -/

/-- Augmented reflecting vector `\hat{\bm{\theta}} \in \mathbb{C}^{N+1}` with entries
`star (θ n)` on `n < N` and `1` at `Fin.last N`, satisfying
`\hat{\bm{\theta}}^H = [\bm{\theta}^T \ 1]`. -/
noncomputable def augReflectingVec {N : ℕ} (θ : EuclideanSpace ℂ (Fin N)) :
    EuclideanSpace ℂ (Fin (N + 1)) :=
  WithLp.toLp 2 (Fin.lastCases 1 (fun n ↦ star (θ n)))

theorem augReflectingVec_def {N : ℕ} (θ : EuclideanSpace ℂ (Fin N)) :
    augReflectingVec θ = WithLp.toLp 2 (Fin.lastCases 1 (fun n ↦ star (θ n))) :=
  rfl

@[simp]
theorem augReflectingVec_castSucc {N : ℕ} (θ : EuclideanSpace ℂ (Fin N)) (n : Fin N) :
    augReflectingVec θ n.castSucc = star (θ n) := by
  simp [augReflectingVec]

@[simp]
theorem augReflectingVec_last {N : ℕ} (θ : EuclideanSpace ℂ (Fin N)) :
    augReflectingVec θ (Fin.last N) = 1 := by
  simp [augReflectingVec]

/-- Lifted `(N + 1) × M` channel matrix stacking `\mathrm{diag}(\mathbf{h}_r^H)\mathbf{H}_{s,r}`
over `\mathbf{h}_d^H` (`\hat{\mathbf{H}}_s` and `\hat{\mathbf{H}}_{s,j}` in Section II). -/
noncomputable def augChannelMatrix {N M : ℕ}
    (h_r : EuclideanSpace ℂ (Fin N)) (H_sr : Matrix (Fin N) (Fin M) ℂ)
    (h_d : EuclideanSpace ℂ (Fin M)) : Matrix (Fin (N + 1)) (Fin M) ℂ :=
  Matrix.of (Fin.lastCases (fun m ↦ star (h_d m)) (fun n m ↦ star (h_r n) * H_sr n m))

theorem augChannelMatrix_def {N M : ℕ}
    (h_r : EuclideanSpace ℂ (Fin N)) (H_sr : Matrix (Fin N) (Fin M) ℂ)
    (h_d : EuclideanSpace ℂ (Fin M)) :
    augChannelMatrix h_r H_sr h_d =
      Matrix.of (Fin.lastCases (fun m ↦ star (h_d m)) (fun n m ↦ star (h_r n) * H_sr n m)) :=
  rfl

@[simp]
theorem augChannelMatrix_castSucc {N M : ℕ}
    (h_r : EuclideanSpace ℂ (Fin N)) (H_sr : Matrix (Fin N) (Fin M) ℂ)
    (h_d : EuclideanSpace ℂ (Fin M)) (n : Fin N) (m : Fin M) :
    augChannelMatrix h_r H_sr h_d n.castSucc m = star (h_r n) * H_sr n m := by
  simp [augChannelMatrix]

@[simp]
theorem augChannelMatrix_last {N M : ℕ}
    (h_r : EuclideanSpace ℂ (Fin N)) (H_sr : Matrix (Fin N) (Fin M) ℂ)
    (h_d : EuclideanSpace ℂ (Fin M)) (m : Fin M) :
    augChannelMatrix h_r H_sr h_d (Fin.last N) m = star (h_d m) := by
  simp [augChannelMatrix]

/-- Lifted interference channel vector `\tilde{\mathbf{h}}_{j,r,b} \in \mathbb{C}^{N+1}`
stacking `\mathrm{diag}(\mathbf{h}_{r,b}^H)\mathbf{h}_{p_j,r}` over `h_{p_j,b}`. -/
noncomputable def augInterfChannel {N : ℕ}
    (h_rb h_pjr : EuclideanSpace ℂ (Fin N)) (h_pjb : ℂ) :
    EuclideanSpace ℂ (Fin (N + 1)) :=
  WithLp.toLp 2 (Fin.lastCases h_pjb (fun n ↦ star (h_rb n) * h_pjr n))

theorem augInterfChannel_def {N : ℕ}
    (h_rb h_pjr : EuclideanSpace ℂ (Fin N)) (h_pjb : ℂ) :
    augInterfChannel h_rb h_pjr h_pjb =
      WithLp.toLp 2 (Fin.lastCases h_pjb (fun n ↦ star (h_rb n) * h_pjr n)) :=
  rfl

@[simp]
theorem augInterfChannel_castSucc {N : ℕ}
    (h_rb h_pjr : EuclideanSpace ℂ (Fin N)) (h_pjb : ℂ) (n : Fin N) :
    augInterfChannel h_rb h_pjr h_pjb n.castSucc = star (h_rb n) * h_pjr n := by
  simp [augInterfChannel]

@[simp]
theorem augInterfChannel_last {N : ℕ}
    (h_rb h_pjr : EuclideanSpace ℂ (Fin N)) (h_pjb : ℂ) :
    augInterfChannel h_rb h_pjr h_pjb (Fin.last N) = h_pjb := by
  simp [augInterfChannel]

/-- Rank-one Hermitian covariance matrix
`\tilde{\mathbf{\Phi}}_{j,b} = \tilde{\mathbf{h}} \tilde{\mathbf{h}}^H`. -/
noncomputable def augInterfCov {N : ℕ} (h_tilde : EuclideanSpace ℂ (Fin (N + 1))) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  Matrix.vecMulVec h_tilde (star h_tilde)

theorem augInterfCov_def {N : ℕ} (h_tilde : EuclideanSpace ℂ (Fin (N + 1))) :
    augInterfCov h_tilde = Matrix.vecMulVec h_tilde (star h_tilde) :=
  rfl

@[simp]
theorem augInterfCov_apply {N : ℕ} (h_tilde : EuclideanSpace ℂ (Fin (N + 1)))
    (i j : Fin (N + 1)) :
    augInterfCov h_tilde i j = h_tilde i * star (h_tilde j) :=
  rfl

/-- Real part of the Hermitian quadratic form `\mathrm{Re}(\mathbf{x}^H \mathbf{A} \mathbf{x})`. -/
noncomputable def hermitianQuadForm {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (x : EuclideanSpace ℂ (Fin n)) : ℝ :=
  (star x ⬝ᵥ (A *ᵥ x)).re

theorem hermitianQuadForm_def {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (x : EuclideanSpace ℂ (Fin n)) :
    hermitianQuadForm A x = (star x ⬝ᵥ (A *ᵥ x)).re :=
  rfl

/-- Weighted interference covariance matrix `\sum_{j=1}^J P_j \tilde{\mathbf{\Phi}}_{j,b}`. -/
noncomputable def totalInterfCov {J N : ℕ}
    (P : Fin J → ℝ) (Φ : Fin J → Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  ∑ j : Fin J, (P j : ℂ) • Φ j

theorem totalInterfCov_def {J N : ℕ}
    (P : Fin J → ℝ) (Φ : Fin J → Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) :
    totalInterfCov P Φ = ∑ j : Fin J, (P j : ℂ) • Φ j :=
  rfl

/-- Lifted SIR objective
`|\hat{\bm{\theta}}^H \hat{\mathbf{H}}_s \mathbf{v}_s|^2 /
\mathrm{Re}(\hat{\bm{\theta}}^H (\sum_j P_j \tilde{\mathbf{\Phi}}_{j,b}) \hat{\bm{\theta}})`
in P0. -/
noncomputable def liftedSir {N M : ℕ}
    (H_hat_s : Matrix (Fin (N + 1)) (Fin M) ℂ)
    (Φ_tot : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (θ_hat : EuclideanSpace ℂ (Fin (N + 1)))
    (v_s : EuclideanSpace ℂ (Fin M)) : ℝ :=
  ‖star θ_hat ⬝ᵥ (H_hat_s *ᵥ v_s)‖ ^ 2 / hermitianQuadForm Φ_tot θ_hat

theorem liftedSir_def {N M : ℕ}
    (H_hat_s : Matrix (Fin (N + 1)) (Fin M) ℂ)
    (Φ_tot : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (θ_hat : EuclideanSpace ℂ (Fin (N + 1)))
    (v_s : EuclideanSpace ℂ (Fin M)) :
    liftedSir H_hat_s Φ_tot θ_hat v_s =
      ‖star θ_hat ⬝ᵥ (H_hat_s *ᵥ v_s)‖ ^ 2 / hermitianQuadForm Φ_tot θ_hat :=
  rfl

/-- Exact algebraic equivalence between the augmented channel inner product
`\hat{\bm{\theta}}^H \hat{\mathbf{H}} \mathbf{v}_s` and the cascaded-plus-direct channel
`\mathbf{h}_r^H \mathrm{diag}(\bm{\theta})\mathbf{H}_{s,r}\mathbf{v}_s +
\mathbf{h}_d^H\mathbf{v}_s`. -/
theorem augChannelMatrix_dot_eq {N M : ℕ}
    (h_r : EuclideanSpace ℂ (Fin N)) (H_sr : Matrix (Fin N) (Fin M) ℂ)
    (h_d : EuclideanSpace ℂ (Fin M)) (θ : EuclideanSpace ℂ (Fin N))
    (v_s : EuclideanSpace ℂ (Fin M)) :
    star (augReflectingVec θ) ⬝ᵥ (augChannelMatrix h_r H_sr h_d *ᵥ v_s) =
      star h_r ⬝ᵥ (risDiagMatrix θ *ᵥ (H_sr *ᵥ v_s)) + star h_d ⬝ᵥ v_s := by
  simp only [dotProduct, Pi.star_apply, Matrix.mulVec, Fin.sum_univ_castSucc,
    augReflectingVec_castSucc, augReflectingVec_last, star_star, star_one, one_mul,
    augChannelMatrix_castSucc, augChannelMatrix_last, risDiagMatrix_apply]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hdiag :
      (∑ x : Fin N, (if n = x then θ.ofLp n else 0) * ∑ y : Fin M, H_sr x y * v_s.ofLp y) =
        θ.ofLp n * ∑ y : Fin M, H_sr n y * v_s.ofLp y := by
    simp
  rw [hdiag, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  congr 1
  funext m
  ring

/-- Exact algebraic equivalence between the rank-one lifted quadratic form
`\hat{\bm{\theta}}^H \tilde{\mathbf{\Phi}}_{j,b} \hat{\bm{\theta}}` and the squared interference
channel gain `|\mathbf{h}_{r,b}^H \mathrm{diag}(\bm{\theta})\mathbf{h}_{p_j,r} + h_{p_j,b}|^2`. -/
theorem hermitianQuadForm_augInterfCov_eq {N : ℕ}
    (h_rb h_pjr : EuclideanSpace ℂ (Fin N)) (h_pjb : ℂ) (θ : EuclideanSpace ℂ (Fin N)) :
    hermitianQuadForm (augInterfCov (augInterfChannel h_rb h_pjr h_pjb)) (augReflectingVec θ) =
      ‖star h_rb ⬝ᵥ (risDiagMatrix θ *ᵥ h_pjr) + h_pjb‖ ^ 2 := by
  have hinner :
      star (augReflectingVec θ) ⬝ᵥ (augInterfChannel h_rb h_pjr h_pjb) =
        star h_rb ⬝ᵥ (risDiagMatrix θ *ᵥ h_pjr) + h_pjb := by
    simp only [dotProduct, Pi.star_apply, Matrix.mulVec, Fin.sum_univ_castSucc,
      augReflectingVec_castSucc, augReflectingVec_last, star_star, star_one, one_mul,
      augInterfChannel_castSucc, augInterfChannel_last, risDiagMatrix_apply]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hdiag : (∑ x : Fin N, (if n = x then θ.ofLp n else 0) * h_pjr.ofLp x) =
        θ.ofLp n * h_pjr.ofLp n := by
      simp
    rw [hdiag]
    ring
  have hquad :
      star (augReflectingVec θ) ⬝ᵥ
          (augInterfCov (augInterfChannel h_rb h_pjr h_pjb) *ᵥ augReflectingVec θ) =
        (star (augReflectingVec θ) ⬝ᵥ augInterfChannel h_rb h_pjr h_pjb) *
          star (star (augReflectingVec θ) ⬝ᵥ augInterfChannel h_rb h_pjr h_pjb) := by
    simp only [augInterfCov_def, dotProduct, Pi.star_apply, Matrix.mulVec,
      Matrix.vecMulVec_apply, Finset.mul_sum, Finset.sum_mul, star_sum, star_mul, star_star]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hermitianQuadForm_def, hquad, hinner, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.ofReal_re]

/-- Exact equivalence between the lifted SIR objective in P0 and the
physical interference-limited SIR `suSir` from . -/
theorem liftedSir_eq_suSir {J N M : ℕ}
    (h_rb : EuclideanSpace ℂ (Fin N)) (H_sr : Matrix (Fin N) (Fin M) ℂ)
    (h_s : EuclideanSpace ℂ (Fin M)) (h_pjr : Fin J → EuclideanSpace ℂ (Fin N))
    (h_pjb : Fin J → ℂ) (P : Fin J → ℝ)
    (θ : EuclideanSpace ℂ (Fin N)) (v_s : EuclideanSpace ℂ (Fin M)) :
    liftedSir (augChannelMatrix h_rb H_sr h_s)
        (totalInterfCov P (fun j ↦ augInterfCov (augInterfChannel h_rb (h_pjr j) (h_pjb j))))
        (augReflectingVec θ) v_s =
      suSir h_rb H_sr h_s h_pjr h_pjb P θ v_s := by
  rw [liftedSir_def, suSir_def, augChannelMatrix_dot_eq]
  congr 1
  simp only [hermitianQuadForm_def, totalInterfCov_def, Matrix.sum_mulVec, dotProduct_sum,
    Complex.re_sum, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← hermitianQuadForm_def, hermitianQuadForm_augInterfCov_eq]

/-- Counterexample witness for Sec. II augmented vector convention: taking un-conjugated
`\hat{\bm{\theta}} = [\bm{\theta}; 1]` (so `\hat{\bm{\theta}}^H = [\bm{\theta}^H \ 1]`) with
`N = 1, M = 1`, `\theta_0 = i`, `h_{r,b,0} = 1`, `H_{s,r,0,0} = 1`, `h_{s,0} = -i`, `v_{s,0} = 1`
gives inner product `0` and squared modulus `0` under the unconjugated vector, whereas the
physical cascaded-plus-direct channel equals `2i` with squared modulus `4`. -/
theorem augReflectingVec_conjugation_erratum_witness :
    let θ : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 (fun _ ↦ Complex.I)
    let θ_unconj : EuclideanSpace ℂ (Fin 2) :=
      WithLp.toLp 2 (Fin.lastCases 1 (fun _ ↦ Complex.I))
    let h_rb : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
    let H_sr : Matrix (Fin 1) (Fin 1) ℂ := 1
    let h_s : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 (fun _ ↦ -Complex.I)
    let v_s : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
    star θ_unconj ⬝ᵥ (augChannelMatrix h_rb H_sr h_s *ᵥ v_s) = 0 ∧
      star h_rb ⬝ᵥ (risDiagMatrix θ *ᵥ (H_sr *ᵥ v_s)) + star h_s ⬝ᵥ v_s = 2 * Complex.I ∧
      ‖star θ_unconj ⬝ᵥ (augChannelMatrix h_rb H_sr h_s *ᵥ v_s)‖ ^ 2 = 0 ∧
      ‖star h_rb ⬝ᵥ (risDiagMatrix θ *ᵥ (H_sr *ᵥ v_s)) + star h_s ⬝ᵥ v_s‖ ^ 2 = 4 := by
  intro θ θ_unconj h_rb H_sr h_s v_s
  have h1 : star θ_unconj ⬝ᵥ (augChannelMatrix h_rb H_sr h_s *ᵥ v_s) = 0 := by
    simp only [dotProduct, Nat.reduceAdd, Pi.star_apply, RCLike.star_def, Matrix.mulVec,
      Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, augChannelMatrix,
      star_one, one_mul, Matrix.of_apply, mul_one, Finset.sum_singleton,
      Fin.sum_univ_castSucc, Fin.lastCases_castSucc, Complex.conj_I, neg_mul,
      Finset.sum_neg_distrib, Matrix.one_apply_eq, Fin.reduceLast, θ_unconj, h_rb, H_sr,
      h_s, v_s]
    have hlast : (1 : Fin 2) = Fin.last 1 := rfl
    rw [hlast]
    simp only [Fin.lastCases_last, map_one, one_mul, map_neg, Complex.conj_I, neg_neg,
      neg_add_cancel]
  have h2 : star h_rb ⬝ᵥ (risDiagMatrix θ *ᵥ (H_sr *ᵥ v_s)) + star h_s ⬝ᵥ v_s =
      2 * Complex.I := by
    simp only [θ, risDiagMatrix, h_rb, H_sr, h_s, v_s, dotProduct, Matrix.mulVec,
      Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      Matrix.diagonal_apply_eq, Matrix.one_apply_eq, mul_one, Pi.star_apply, star_one, one_mul,
      RCLike.star_def, map_neg, Complex.conj_I, neg_neg]
    ring
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [h1, norm_zero, zero_pow two_ne_zero]
  · rw [h2, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
    norm_num

/-! ### Positive Semidefiniteness, Feasible Sets, and Rate-SIR Equivalence -/

/-- Joint feasible set of `(\hat{\bm{\theta}}, \mathbf{v}_s)` in problem P0
(–). -/
def p0FeasibleSet {J N M : ℕ}
    (H_hat_sj : Fin J → Matrix (Fin (N + 1)) (Fin M) ℂ) (Γ_bar : Fin J → ℝ)
    (P_max : ℝ) : Set (EuclideanSpace ℂ (Fin (N + 1)) × EuclideanSpace ℂ (Fin M)) :=
  {p | (∀ j : Fin J, ‖star p.1 ⬝ᵥ (H_hat_sj j *ᵥ p.2)‖ ^ 2 ≤ Γ_bar j) ∧
    (∀ n : Fin N, ‖p.1 n.castSucc‖ ≤ 1) ∧
    p.1 (Fin.last N) = 1 ∧
    ‖p.2‖ ^ 2 ≤ P_max}

theorem p0FeasibleSet_def {J N M : ℕ}
    (H_hat_sj : Fin J → Matrix (Fin (N + 1)) (Fin M) ℂ) (Γ_bar : Fin J → ℝ)
    (P_max : ℝ) :
    p0FeasibleSet H_hat_sj Γ_bar P_max =
      {p : EuclideanSpace ℂ (Fin (N + 1)) × EuclideanSpace ℂ (Fin M) |
        (∀ j : Fin J, ‖star p.1 ⬝ᵥ (H_hat_sj j *ᵥ p.2)‖ ^ 2 ≤ Γ_bar j) ∧
        (∀ n : Fin N, ‖p.1 n.castSucc‖ ≤ 1) ∧
        p.1 (Fin.last N) = 1 ∧
        ‖p.2‖ ^ 2 ≤ P_max} :=
  rfl

@[simp]
theorem mem_p0FeasibleSet_iff {J N M : ℕ}
    (H_hat_sj : Fin J → Matrix (Fin (N + 1)) (Fin M) ℂ) (Γ_bar : Fin J → ℝ)
    (P_max : ℝ) (p : EuclideanSpace ℂ (Fin (N + 1)) × EuclideanSpace ℂ (Fin M)) :
    p ∈ p0FeasibleSet H_hat_sj Γ_bar P_max ↔
      (∀ j : Fin J, ‖star p.1 ⬝ᵥ (H_hat_sj j *ᵥ p.2)‖ ^ 2 ≤ Γ_bar j) ∧
      (∀ n : Fin N, ‖p.1 n.castSucc‖ ≤ 1) ∧
      p.1 (Fin.last N) = 1 ∧
      ‖p.2‖ ^ 2 ≤ P_max :=
  Iff.rfl

/-- Achievable rate objective `\log_2(1 + \mathrm{SIR})` of the joint problem P0. -/
noncomputable def p0Objective {N M : ℕ}
    (H_hat_s : Matrix (Fin (N + 1)) (Fin M) ℂ)
    (Φ_tot : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (p : EuclideanSpace ℂ (Fin (N + 1)) × EuclideanSpace ℂ (Fin M)) : ℝ :=
  suAchievableRate (liftedSir H_hat_s Φ_tot p.1 p.2)

theorem p0Objective_def {N M : ℕ}
    (H_hat_s : Matrix (Fin (N + 1)) (Fin M) ℂ)
    (Φ_tot : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (p : EuclideanSpace ℂ (Fin (N + 1)) × EuclideanSpace ℂ (Fin M)) :
    p0Objective H_hat_s Φ_tot p = suAchievableRate (liftedSir H_hat_s Φ_tot p.1 p.2) :=
  rfl

/-- Feasible set of `\hat{\bm{\theta}}` in problem P0 with `\mathbf{v}_s` fixed. -/
def p0ThetaFeasibleSet {J N M : ℕ}
    (H_hat_sj : Fin J → Matrix (Fin (N + 1)) (Fin M) ℂ) (Γ_bar : Fin J → ℝ)
    (v_s : EuclideanSpace ℂ (Fin M)) : Set (EuclideanSpace ℂ (Fin (N + 1))) :=
  {θ_hat | (∀ j : Fin J, ‖star θ_hat ⬝ᵥ (H_hat_sj j *ᵥ v_s)‖ ^ 2 ≤ Γ_bar j) ∧
    (∀ n : Fin N, ‖θ_hat n.castSucc‖ ≤ 1) ∧
    θ_hat (Fin.last N) = 1}

theorem p0ThetaFeasibleSet_def {J N M : ℕ}
    (H_hat_sj : Fin J → Matrix (Fin (N + 1)) (Fin M) ℂ) (Γ_bar : Fin J → ℝ)
    (v_s : EuclideanSpace ℂ (Fin M)) :
    p0ThetaFeasibleSet H_hat_sj Γ_bar v_s =
      {θ_hat : EuclideanSpace ℂ (Fin (N + 1)) |
        (∀ j : Fin J, ‖star θ_hat ⬝ᵥ (H_hat_sj j *ᵥ v_s)‖ ^ 2 ≤ Γ_bar j) ∧
        (∀ n : Fin N, ‖θ_hat n.castSucc‖ ≤ 1) ∧
        θ_hat (Fin.last N) = 1} :=
  rfl

@[simp]
theorem mem_p0ThetaFeasibleSet_iff {J N M : ℕ}
    (H_hat_sj : Fin J → Matrix (Fin (N + 1)) (Fin M) ℂ) (Γ_bar : Fin J → ℝ)
    (v_s : EuclideanSpace ℂ (Fin M)) (θ_hat : EuclideanSpace ℂ (Fin (N + 1))) :
    θ_hat ∈ p0ThetaFeasibleSet H_hat_sj Γ_bar v_s ↔
      (∀ j : Fin J, ‖star θ_hat ⬝ᵥ (H_hat_sj j *ᵥ v_s)‖ ^ 2 ≤ Γ_bar j) ∧
      (∀ n : Fin N, ‖θ_hat n.castSucc‖ ≤ 1) ∧
      θ_hat (Fin.last N) = 1 :=
  Iff.rfl

/-- Feasible set of `\mathbf{v}_s` in problem P0 with `\hat{\bm{\theta}}` fixed. -/
def p0BeamFeasibleSet {J N M : ℕ}
    (H_hat_sj : Fin J → Matrix (Fin (N + 1)) (Fin M) ℂ) (Γ_bar : Fin J → ℝ)
    (P_max : ℝ) (θ_hat : EuclideanSpace ℂ (Fin (N + 1))) : Set (EuclideanSpace ℂ (Fin M)) :=
  {v_s | (∀ j : Fin J, ‖star θ_hat ⬝ᵥ (H_hat_sj j *ᵥ v_s)‖ ^ 2 ≤ Γ_bar j) ∧
    ‖v_s‖ ^ 2 ≤ P_max}

theorem p0BeamFeasibleSet_def {J N M : ℕ}
    (H_hat_sj : Fin J → Matrix (Fin (N + 1)) (Fin M) ℂ) (Γ_bar : Fin J → ℝ)
    (P_max : ℝ) (θ_hat : EuclideanSpace ℂ (Fin (N + 1))) :
    p0BeamFeasibleSet H_hat_sj Γ_bar P_max θ_hat =
      {v_s : EuclideanSpace ℂ (Fin M) |
        (∀ j : Fin J, ‖star θ_hat ⬝ᵥ (H_hat_sj j *ᵥ v_s)‖ ^ 2 ≤ Γ_bar j) ∧
        ‖v_s‖ ^ 2 ≤ P_max} :=
  rfl

@[simp]
theorem mem_p0BeamFeasibleSet_iff {J N M : ℕ}
    (H_hat_sj : Fin J → Matrix (Fin (N + 1)) (Fin M) ℂ) (Γ_bar : Fin J → ℝ)
    (P_max : ℝ) (θ_hat : EuclideanSpace ℂ (Fin (N + 1)))
    (v_s : EuclideanSpace ℂ (Fin M)) :
    v_s ∈ p0BeamFeasibleSet H_hat_sj Γ_bar P_max θ_hat ↔
      (∀ j : Fin J, ‖star θ_hat ⬝ᵥ (H_hat_sj j *ᵥ v_s)‖ ^ 2 ≤ Γ_bar j) ∧
      ‖v_s‖ ^ 2 ≤ P_max :=
  Iff.rfl

/-- Joint feasibility in P0 restricts to fixed-beamformer feasibility in `p0ThetaFeasibleSet` and
fixed-RIS feasibility in `p0BeamFeasibleSet`. -/
theorem mem_p0FeasibleSet_iff_slices {J N M : ℕ}
    (H_hat_sj : Fin J → Matrix (Fin (N + 1)) (Fin M) ℂ) (Γ_bar : Fin J → ℝ)
    (P_max : ℝ) (θ_hat : EuclideanSpace ℂ (Fin (N + 1))) (v_s : EuclideanSpace ℂ (Fin M)) :
    (θ_hat, v_s) ∈ p0FeasibleSet H_hat_sj Γ_bar P_max ↔
      θ_hat ∈ p0ThetaFeasibleSet H_hat_sj Γ_bar v_s ∧
      v_s ∈ p0BeamFeasibleSet H_hat_sj Γ_bar P_max θ_hat := by
  simp only [mem_p0FeasibleSet_iff, mem_p0ThetaFeasibleSet_iff, mem_p0BeamFeasibleSet_iff]
  tauto

/-- Every rank-one outer product `\mathbf{u} \mathbf{u}^H` is Hermitian positive semidefinite. -/
theorem vecMulVec_self_star_posSemidef {n : ℕ} (u : Fin n → ℂ) :
    (Matrix.vecMulVec u (star u)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
  · have hquad : star x ⬝ᵥ (Matrix.vecMulVec u (star u) *ᵥ x) =
        (star x ⬝ᵥ u) * star (star x ⬝ᵥ u) := by
      simp only [dotProduct, Pi.star_apply, Matrix.mulVec, Matrix.vecMulVec_apply,
        Finset.mul_sum, Finset.sum_mul, star_sum, star_mul, star_star]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hquad, Complex.star_def, Complex.mul_conj]
    exact Complex.zero_le_real.mpr (Complex.normSq_nonneg _)

/-- Nonnegative linear combinations of Hermitian positive semidefinite matrices are PSD. -/
theorem totalInterfCov_posSemidef {J N : ℕ}
    {P : Fin J → ℝ} (hP : ∀ j, 0 ≤ P j)
    {Φ : Fin J → Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ} (hΦ : ∀ j, (Φ j).PosSemidef) :
    (totalInterfCov P Φ).PosSemidef := by
  rw [totalInterfCov_def]
  refine Finset.sum_induction _ (fun M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ ↦ M.PosSemidef)
    (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero fun j _ ↦ ?_
  have hsmul : ((P j : ℂ) • Φ j) = P j • Φ j := by
    ext a b
    simp [Complex.real_smul]
  rw [hsmul]
  exact (hΦ j).smul (hP j)

/-- A Hermitian positive semidefinite matrix induces a nonnegative real quadratic form. -/
theorem hermitianQuadForm_nonneg {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) (x : EuclideanSpace ℂ (Fin n)) :
    0 ≤ hermitianQuadForm A x := by
  rw [hermitianQuadForm_def]
  exact (Complex.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg x.ofLp)).1

/-- For any Hermitian positive semidefinite matrix `\mathbf{A}`, the quadratic form
`\mathbf{x} \mapsto \mathrm{Re}(\mathbf{x}^H \mathbf{A} \mathbf{x})` is convex on `\mathbb{C}^n`. -/
theorem convexOn_hermitianQuadForm {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) :
    ConvexOn ℝ Set.univ (hermitianQuadForm A) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hrem : 0 ≤ (a * b) * hermitianQuadForm A (x - y) :=
    mul_nonneg (mul_nonneg ha hb) (hermitianQuadForm_nonneg hA (x - y))
  have hid :
      hermitianQuadForm A (a • x + b • y) + (a * b) * hermitianQuadForm A (x - y) =
        a * hermitianQuadForm A x + b * hermitianQuadForm A y := by
    have hherm := hA.isHermitian
    have hdiff : star y.ofLp ⬝ᵥ (A *ᵥ x.ofLp) = star (star x.ofLp ⬝ᵥ (A *ᵥ y.ofLp)) := by
      simp only [dotProduct, Pi.star_apply, Matrix.mulVec, Finset.mul_sum,
        star_sum, star_mul, star_star]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← hherm.apply i j]
      ring
    have hexp1 :
        star (a • x + b • y).ofLp ⬝ᵥ (A *ᵥ (a • x + b • y).ofLp) =
          (a : ℂ) * (a : ℂ) * (star x.ofLp ⬝ᵥ (A *ᵥ x.ofLp)) +
            (a : ℂ) * (b : ℂ) * (star x.ofLp ⬝ᵥ (A *ᵥ y.ofLp)) +
            (b : ℂ) * (a : ℂ) * (star y.ofLp ⬝ᵥ (A *ᵥ x.ofLp)) +
            (b : ℂ) * (b : ℂ) * (star y.ofLp ⬝ᵥ (A *ᵥ y.ofLp)) := by
      simp only [dotProduct, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
        Pi.star_apply, star_add, star_mul, Complex.real_smul, Complex.star_def,
        Complex.conj_ofReal, Matrix.mulVec, Finset.mul_sum]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hexp2 :
        star (x - y).ofLp ⬝ᵥ (A *ᵥ (x - y).ofLp) =
          (star x.ofLp ⬝ᵥ (A *ᵥ x.ofLp)) - (star x.ofLp ⬝ᵥ (A *ᵥ y.ofLp)) -
            (star y.ofLp ⬝ᵥ (A *ᵥ x.ofLp)) + (star y.ofLp ⬝ᵥ (A *ᵥ y.ofLp)) := by
      simp only [dotProduct, WithLp.ofLp_sub, Pi.sub_apply, Pi.star_apply, star_sub,
        Matrix.mulVec, Finset.mul_sum]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hermitianQuadForm_def, hermitianQuadForm_def, hermitianQuadForm_def,
      hermitianQuadForm_def, hexp1, hexp2, hdiff]
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im, zero_mul, sub_zero,
      mul_zero]
    linear_combination ((star x.ofLp ⬝ᵥ (A *ᵥ x.ofLp)).re * a +
      (star y.ofLp ⬝ᵥ (A *ᵥ y.ofLp)).re * b) * hab
  simp only [smul_eq_mul]
  linarith

/-- With `\mathbf{v}_s` fixed, the RIS feasible set in P0 is convex. -/
theorem convex_p0ThetaFeasibleSet {J N M : ℕ}
    (H_hat_sj : Fin J → Matrix (Fin (N + 1)) (Fin M) ℂ) (Γ_bar : Fin J → ℝ)
    (v_s : EuclideanSpace ℂ (Fin M)) :
    Convex ℝ (p0ThetaFeasibleSet H_hat_sj Γ_bar v_s) := by
  intro θ₁ hθ₁ θ₂ hθ₂ a b ha hb hab
  rcases hθ₁ with ⟨h1_int, h1_box, h1_last⟩
  rcases hθ₂ with ⟨h2_int, h2_box, h2_last⟩
  refine ⟨fun j ↦ ?_, fun n ↦ ?_, ?_⟩
  · set w₁ : ℂ := star θ₁ ⬝ᵥ (H_hat_sj j *ᵥ v_s)
    set w₂ : ℂ := star θ₂ ⬝ᵥ (H_hat_sj j *ᵥ v_s)
    have hlin : star (a • θ₁ + b • θ₂) ⬝ᵥ (H_hat_sj j *ᵥ v_s) = (a : ℂ) * w₁ + (b : ℂ) * w₂ := by
      simp only [w₁, w₂, dotProduct, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
        Pi.smul_apply, Pi.star_apply, star_add, star_mul, Complex.real_smul, Complex.star_def,
        Complex.conj_ofReal, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hlin]
    have hnorm : ‖(a : ℂ) * w₁ + (b : ℂ) * w₂‖ ≤ a * ‖w₁‖ + b * ‖w₂‖ := by
      calc
        ‖(a : ℂ) * w₁ + (b : ℂ) * w₂‖ ≤ ‖(a : ℂ) * w₁‖ + ‖(b : ℂ) * w₂‖ := norm_add_le _ _
        _ = a * ‖w₁‖ + b * ‖w₂‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have hconv_sq : (a * ‖w₁‖ + b * ‖w₂‖) ^ 2 ≤ a * ‖w₁‖ ^ 2 + b * ‖w₂‖ ^ 2 := by
      have hsq : 0 ≤ a * b * (‖w₁‖ - ‖w₂‖) ^ 2 :=
        mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
      have hid : a * ‖w₁‖ ^ 2 + b * ‖w₂‖ ^ 2 - (a * ‖w₁‖ + b * ‖w₂‖) ^ 2 =
          a * b * (‖w₁‖ - ‖w₂‖) ^ 2 + (1 - (a + b)) * (a * ‖w₁‖ ^ 2 + b * ‖w₂‖ ^ 2) := by
        ring
      rw [hab, sub_self, zero_mul, add_zero] at hid
      linarith
    calc
      ‖(a : ℂ) * w₁ + (b : ℂ) * w₂‖ ^ 2 ≤ (a * ‖w₁‖ + b * ‖w₂‖) ^ 2 := by
        gcongr
      _ ≤ a * ‖w₁‖ ^ 2 + b * ‖w₂‖ ^ 2 := hconv_sq
      _ ≤ a * Γ_bar j + b * Γ_bar j := by
        gcongr
        · exact h1_int j
        · exact h2_int j
      _ = (a + b) * Γ_bar j := by ring
      _ = Γ_bar j := by rw [hab, one_mul]
  · simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, Complex.real_smul]
    calc
      ‖(a : ℂ) * θ₁ n.castSucc + (b : ℂ) * θ₂ n.castSucc‖
        ≤ ‖(a : ℂ) * θ₁ n.castSucc‖ + ‖(b : ℂ) * θ₂ n.castSucc‖ := norm_add_le _ _
      _ = a * ‖θ₁ n.castSucc‖ + b * ‖θ₂ n.castSucc‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := by
        gcongr
        · exact h1_box n
        · exact h2_box n
      _ = 1 := by linarith
  · simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, Complex.real_smul,
      h1_last, h2_last, mul_one]
    exact_mod_cast hab

/-- With `\mathbf{v}_s` fixed, the RIS feasible set in P0 is compact. -/
theorem isCompact_p0ThetaFeasibleSet {J N M : ℕ}
    (H_hat_sj : Fin J → Matrix (Fin (N + 1)) (Fin M) ℂ) (Γ_bar : Fin J → ℝ)
    (v_s : EuclideanSpace ℂ (Fin M)) :
    IsCompact (p0ThetaFeasibleSet H_hat_sj Γ_bar v_s) := by
  have hbounded : Bornology.IsBounded (p0ThetaFeasibleSet H_hat_sj Γ_bar v_s) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℂ (Fin (N + 1)))]
    refine ⟨Real.sqrt (N + 1), fun θ hθ ↦ ?_⟩
    rcases hθ with ⟨_, hbox, hlast⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnorm_sq : ‖θ‖ ^ 2 ≤ (N + 1 : ℝ) := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
      have hsum : ∑ i : Fin N, ‖θ i.castSucc‖ ^ 2 ≤ (N : ℝ) := by
        calc
          ∑ i : Fin N, ‖θ i.castSucc‖ ^ 2 ≤ ∑ _ : Fin N, (1 : ℝ) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hi := hbox i
            nlinarith [norm_nonneg (θ i.castSucc)]
          _ = (N : ℝ) := by simp
      have hlast_norm : ‖θ (Fin.last N)‖ ^ 2 = 1 := by simp [hlast]
      linarith
    exact Real.le_sqrt_of_sq_le hnorm_sq
  have hclosed : IsClosed (p0ThetaFeasibleSet H_hat_sj Γ_bar v_s) := by
    have heq : p0ThetaFeasibleSet H_hat_sj Γ_bar v_s =
        (⋂ j : Fin J, {θ : EuclideanSpace ℂ (Fin (N + 1)) |
          ‖star θ ⬝ᵥ (H_hat_sj j *ᵥ v_s)‖ ^ 2 ≤ Γ_bar j}) ∩
        (⋂ n : Fin N, {θ : EuclideanSpace ℂ (Fin (N + 1)) | ‖θ n.castSucc‖ ≤ 1}) ∩
        {θ : EuclideanSpace ℂ (Fin (N + 1)) | θ (Fin.last N) = 1} := by
      ext θ
      simp only [p0ThetaFeasibleSet, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      tauto
    rw [heq]
    refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
    · refine isClosed_iInter fun j ↦ isClosed_le ?_ continuous_const
      unfold dotProduct
      fun_prop
    · refine isClosed_iInter fun n ↦ isClosed_le ?_ continuous_const
      fun_prop
    · exact isClosed_eq (by fun_prop) continuous_const
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbounded

/-- Maximizing the achievable rate `\log_2(1 + \mathrm{SIR})` over nonnegative SIR values is
equivalent to maximizing `\mathrm{SIR}` directly. -/
theorem suAchievableRate_le_iff_le {sir₁ sir₂ : ℝ} (h₁ : 0 ≤ sir₁) (h₂ : 0 ≤ sir₂) :
    suAchievableRate sir₁ ≤ suAchievableRate sir₂ ↔ sir₁ ≤ sir₂ := by
  simp only [suAchievableRate_def]
  constructor
  · intro hle
    by_contra hlt
    push Not at hlt
    have hlog : Real.logb 2 (1 + sir₂) < Real.logb 2 (1 + sir₁) :=
      Real.logb_lt_logb (by norm_num) (by linarith) (by linarith)
    linarith
  · intro hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (Real.logb_lt_logb (by norm_num) (by linarith) (by linarith))

/-- Strict monotonicity of `\log_2(1 + \mathrm{SIR})` for nonnegative SIR values. -/
theorem suAchievableRate_lt_iff_lt {sir₁ sir₂ : ℝ} (h₁ : 0 ≤ sir₁) (h₂ : 0 ≤ sir₂) :
    suAchievableRate sir₁ < suAchievableRate sir₂ ↔ sir₁ < sir₂ := by
  rw [← not_le, ← not_le, suAchievableRate_le_iff_le h₂ h₁]

end

end Papers.arxiv_2203_00508
