module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeny Bobrov, Boris Chinyaev, Viktor
   Kuznetsov, Dmitrii Minenkov, Daniil Yudakov, "Power Allocation Algorithms for Massive MIMO
   Systems with Multi-Antenna Users", arXiv:2201.08068 (v4), https://arxiv.org/abs/2201.08068.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_08068.AsymptoticPrecoding
public import Papers.arxiv_2201_08068.ExponentialSINRKKT
public import Papers.arxiv_2201_08068.LowCorrelatedSINR
public import Papers.arxiv_2201_08068.PerAntennaKKT
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Errata Counterexamples and Joint End-to-End Non-Vacuity (`arXiv:2201.08068v4`)

This module compiles genuine-carrier counterexamples for every documented mathematical erratum in
Evgeny Bobrov, Boris Chinyaev, Viktor Kuznetsov, Dmitrii Minenkov, and Daniil Yudakov, *"Power
Allocation Algorithms for Massive MIMO Systems with Multi-Antenna Users"* (`arXiv:2201.08068v4`),
together with a joint non-vacuity instantiation of the main theorems on the non-degenerate 2-user,
4-transmit-antenna, 2-receive-antenna-per-user channel `benchmarkChannelDecomposition`.

## Main declarations

- `Papers.arxiv_2201_08068.orthogonalChannelDecomposition_C_eq_zero`: Lemma 1 (`Main
  Decomposition`, `interacttfssample.tex:187`) gives $\bm C = \bm O$ for orthogonal user channels.
- `Papers.arxiv_2201_08068.irc_hermitianOrder_ne_total_covariance`: Equation (8)
  (`\label{def:IRC}`, `interacttfssample.tex:248`) fails for a non-normal $2 \times 2$ channel.
- `Papers.arxiv_2201_08068.model_conj_without_powerInv_false`: Equation (24)
  (`\label{model_conj}`, `interacttfssample.tex:403`) requires $\bm P^{-1}$ when $\bm P \ne \bm I$.
- `Papers.arxiv_2201_08068.theorem5_fails_when_layers_lt_antennas`: Theorem 5
  (`interacttfssample.tex:425`) fails when $L_k < R_k$ (singular receive covariance).
- `Papers.arxiv_2201_08068.remark2_irc_singular_cov_counterexample`,
  `Papers.arxiv_2201_08068.remark2_mmse_fails_when_layers_lt_antennas`: Remark 2
  (`interacttfssample.tex:450-452`) fails for singular IRC covariance and for $L_k < R_k$ full-rank
  ZF MMSE.
- `Papers.arxiv_2201_08068.lemma6_fails_for_zf_precoding`: Lemma 6
  (`\label{lemma:singular_channel}`, `interacttfssample.tex:470`) fails at order
  $\mathcal{O}(\lambda^2)$ for ZF precoding.
- `Papers.arxiv_2201_08068.theorem8_prose_unnormalized_infeasible`: Theorem 8 prose
  (`interacttfssample.tex:585`) $p_l = P/L$ violates TPC when $\|\bm w'_l\|^2 \ne 1$.
- `Papers.arxiv_2201_08068.eesmSumSE_spurious_minus_sign`: Equation (38)
  (`\label{SE_calc_beta_fixed}`, `interacttfssample.tex:611-614`) has a spurious minus sign.
- `Papers.arxiv_2201_08068.papc_overdetermined_active_kkt_exists`,
  `Papers.arxiv_2201_08068.eesmPAPC_overdetermined_active_kkt_exists`,
  `Papers.arxiv_2201_08068.papc_singular_equal_active_nonunique_example`: Sections 4.3 and 4.4
  Cases 1–2 (`interacttfssample.tex:720-721, 775-776`) admit $m > L$ solutions and non-unique
  $m = L$ solutions on linearly dependent rows.
- `Papers.arxiv_2201_08068.papcRawStart_infeasible_counterexample`,
  `Papers.arxiv_2201_08068.alg2_infinityNorm_guard_vacuous`,
  `Papers.arxiv_2201_08068.eesmClosedFormPower_negative_possible`: Algorithms 1–2
  (`interacttfssample.tex:850, 884, 890, 919`).
- `Papers.arxiv_2201_08068.benchmarkChannelDecomposition_joint_nonvacuity`: simultaneous
  satisfaction of all headline theorems on `benchmarkChannelDecomposition`.

## Source correspondence

Every declaration directly corresponds to an item in `README.md#formalization-notes` or
verifies joint satisfiability of all headline theorems on `benchmarkChannelDecomposition`.
-/

public section

open Filter Asymptotics Topology
open scoped Matrix BigOperators Matrix.Norms.Frobenius

namespace Papers.arxiv_2201_08068

/-! ### 1. Lemma 1: $\bm C = \bm V \bm V^{\mathrm{H}} - \bm I$ Vanishes for Orthogonal Users -/

/-- Right singular vector matrix $\bm V_1 \in \mathbb{C}^{2 \times 4}$ spanning antennas $2, 3$,
orthogonal to `benchmarkV0`. -/
def orthogonalV1 : Matrix (Fin 2) (Fin 4) ℂ :=
  Matrix.of fun r t ↦ if (r : ℕ) + 2 = (t : ℕ) then 1 else 0

@[simp]
theorem orthogonalV1_mul_conjTranspose : orthogonalV1 * orthogonalV1ᴴ = 1 := by
  ext r₁ r₂
  fin_cases r₁ <;> fin_cases r₂ <;>
    simp [orthogonalV1, Matrix.mul_apply, Fin.sum_univ_four]

/-- Orthogonal second user SVD on $R_1 = 2$ receive and $T = 4$ transmit antennas with
distinct positive singular values $(2, 1)$. -/
def orthogonalUser1 : MimoUserSVD 2 4 where
  U := 1
  s := benchmarkSingularValues
  V := orthogonalV1
  u_mul_conjTranspose := by simp
  conjTranspose_mul_u := by simp
  v_mul_conjTranspose := orthogonalV1_mul_conjTranspose
  s_pos := benchmarkSingularValues_pos
  s_antitone := benchmarkSingularValues_antitone

/-- Valid 2-user, 4-transmit-antenna channel decomposition whose user subspaces are mutually
orthogonal. -/
def orthogonalChannelDecomposition : MimoChannelDecomposition 2 4 (fun _ ↦ 2) where
  user k := if k = 0 then benchmarkUser0 else orthogonalUser1

/-- Counterexample to Lemma 1 (`\label{Main Decomposition}`, `interacttfssample.tex:187`)
asserting $\bm C \ne \bm O$ unconditionally: `orthogonalChannelDecomposition.C = 0`. -/
theorem orthogonalChannelDecomposition_C_eq_zero :
    orthogonalChannelDecomposition.C = 0 := by
  rw [← not_ne_iff, orthogonalChannelDecomposition.interferenceCorrelation_ne_zero_iff]
  rintro ⟨k₁, k₂, hne, hProd⟩
  apply hProd
  ext r₁ r₂
  fin_cases k₁ <;> fin_cases k₂
  · exact absurd rfl hne
  · fin_cases r₁ <;> fin_cases r₂ <;>
      simp [orthogonalChannelDecomposition, orthogonalUser1, orthogonalV1,
        Matrix.mul_apply, Fin.sum_univ_four]
  · fin_cases r₁ <;> fin_cases r₂ <;>
      simp [orthogonalChannelDecomposition, orthogonalUser1, orthogonalV1,
        Matrix.mul_apply, Fin.sum_univ_four]
  · exact absurd rfl hne

/-! ### 2. Equation (8): Product Order $\bm A_k^{\mathrm{H}} \bm A_k$ vs
$\bm A_k \bm A_k^{\mathrm{H}}$ -/

/-- Invertible upper-triangular $2 \times 2$ non-normal channel matrix for the Eq. (8)
counterexample. -/
def ircCounterH0 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun r c ↦ if r = 0 then 1 else if c = 1 then 1 else 0

/-- Identity precoding matrix for the Eq. (8) counterexample. -/
def ircCounterW : Matrix (Fin 2) (Fin 2) ℂ := 1

/-- Counterexample to Equation (8) (`\label{def:IRC}`, `interacttfssample.tex:248`) printing
$\bm A_k^{\mathrm{H}} \bm A_k$ instead of $\bm A_k \bm A_k^{\mathrm{H}}$: for the invertible
non-normal channel $\bm H_0 = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ and $\bm W = \bm I$,
both the covariance sum and the resulting detection matrix differ from `mimoDetectionIRC`. -/
theorem irc_hermitianOrder_ne_total_covariance :
    let A₀ := mimoEffectiveChannel ircCounterH0 ircCounterW
    A₀ᴴ * A₀ + mimoInterferenceCovariance ircCounterH0 ircCounterW ircCounterW ≠
        (ircCounterH0 * ircCounterW) * (ircCounterH0 * ircCounterW)ᴴ ∧
      A₀ᴴ * (A₀ᴴ * A₀ + mimoInterferenceCovariance ircCounterH0 ircCounterW ircCounterW +
          (1 : ℂ) • 1)⁻¹ ≠
        mimoDetectionIRC ircCounterH0 ircCounterW ircCounterW 1 := by
  let A₀ := mimoEffectiveChannel ircCounterH0 ircCounterW
  have hRuu : mimoInterferenceCovariance ircCounterH0 ircCounterW ircCounterW = 0 := by
    simp [mimoInterferenceCovariance_def]
  have hAHA : A₀ᴴ * A₀ = Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 0 then (1 : ℂ) else if i = 1 ∧ j = 1 then 2 else 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A₀, mimoEffectiveChannel_def, ircCounterH0, ircCounterW, Matrix.mul_apply]
  have hAAH : A₀ * A₀ᴴ = Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 0 then (2 : ℂ) else 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A₀, mimoEffectiveChannel_def, ircCounterH0, ircCounterW, Matrix.mul_apply]
  have hCovNe : A₀ᴴ * A₀ + mimoInterferenceCovariance ircCounterH0 ircCounterW ircCounterW ≠
      (ircCounterH0 * ircCounterW) * (ircCounterH0 * ircCounterW)ᴴ := by
    intro hEq
    have h00 := congrFun (congrFun hEq 0) 0
    rw [hRuu, add_zero, show ircCounterH0 * ircCounterW = A₀ from
      (mimoEffectiveChannel_def ircCounterH0 ircCounterW).symm, hAHA, hAAH] at h00
    simp at h00
  let invL : Matrix (Fin 2) (Fin 2) ℂ :=
    (1 / 5 : ℂ) • Matrix.of ![![3, -1], ![-1, 2]]
  let invR : Matrix (Fin 2) (Fin 2) ℂ :=
    (1 / 5 : ℂ) • Matrix.of ![![2, -1], ![-1, 3]]
  have hInvL : (A₀ᴴ * A₀ + mimoInterferenceCovariance ircCounterH0 ircCounterW ircCounterW +
      (1 : ℂ) • 1)⁻¹ = invL := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hRuu, add_zero, hAHA]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [invL, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two] <;> norm_num
  have hInvR : (A₀ * A₀ᴴ + mimoInterferenceCovariance ircCounterH0 ircCounterW ircCounterW +
      (1 : ℂ) • 1)⁻¹ = invR := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hRuu, add_zero, hAAH]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [invR, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two] <;> norm_num
  refine ⟨hCovNe, fun hEq ↦ ?_⟩
  rw [mimoDetectionIRC_def, show mimoEffectiveChannel ircCounterH0 ircCounterW = A₀ from rfl,
    hInvL, hInvR] at hEq
  have h00 := congrFun (congrFun hEq 0) 0
  simp [A₀, mimoEffectiveChannel_def, ircCounterH0, ircCounterW, invL, invR,
    Matrix.mul_apply] at h00

/-! ### 3. Lemma 4 (Eq. 24): Omitted $\bm P^{-1}$ Factor under Conjugate Detection -/

/-- Counterexample to Equation (24) (`\label{model_conj}`, `interacttfssample.tex:403`) omitting
$\bm P^{-1}$ on $\widetilde{\bm V} \bm W \bm x$: on `benchmarkChannelDecomposition` with
$p \equiv 4$ ($\bm P = 2 \bm I$) and zero-forcing precoding $\bm W_{\mathrm{ZF}}$, the true
received vector is $\bm x$ rather than $\widetilde{\bm V} \bm W \bm x = 2 \bm x$. -/
theorem model_conj_without_powerInv_false :
    let d := benchmarkChannelDecomposition
    let hL : ∀ _k : Fin 2, (2 : ℕ) ≤ 2 := fun _ ↦ le_rfl
    let P : ∀ _k : Fin 2, Matrix (Fin 2) (Fin 2) ℂ :=
      fun _ ↦ mimoPowerMatrix (fun _ : Fin 2 ↦ (4 : ℝ))
    let W := mimoPrecodingZF (d.tildeV hL) (Matrix.blockDiagonal' P)
    let x : (Σ _k : Fin 2, Fin 2) → ℂ := fun _ ↦ 1
    mimoReceivedVector (d.detectionConjugate hL P) d.H W x 0 ≠
      (d.tildeV hL * W).mulVec x +
        (Matrix.blockDiagonal' (fun k ↦ (P k)⁻¹) * d.tildeSInv hL * d.tildeU hL).mulVec 0 := by
  intro d hL P W x hEq
  have hV : IsUnit (d.tildeV hL * (d.tildeV hL)ᴴ).det := by
    rw [show d.tildeV hL = d.V by ext ⟨_, _⟩ _; simp [MimoChannelDecomposition.tildeV_def,
      MimoChannelDecomposition.V_def]]
    exact benchmarkChannelDecomposition_isUnit_det_V_mul_conjTranspose
  have hP : ∀ k : Fin 2, IsUnit (P k).det :=
    fun _ ↦ isUnit_det_mimoPowerMatrix (fun _ ↦ by norm_num)
  rw [d.mimoReceivedVector_detectionConjugate_zf hL P hV hP x 0,
    mul_mimoPrecodingZF hV (Matrix.blockDiagonal' P)] at hEq
  have h0 := congrFun hEq ⟨0, 0⟩
  have hSqrt4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp only [Pi.add_apply, Matrix.mulVec_zero, Matrix.mulVec, dotProduct,
    Fintype.sum_sigma, Fin.sum_univ_two, P, x, mimoPowerMatrix_def, hSqrt4] at h0
  simp only [Matrix.blockDiagonal'_apply_eq,
    Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
    mul_one, add_zero] at h0
  rw [Matrix.blockDiagonal'_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1),
    Matrix.blockDiagonal'_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1)] at h0
  norm_num at h0

/-! ### 4. Theorem 5 & Remark 2: Failure When $L_k < R_k$ or Covariance Is Singular -/

/-- Full-rank $2 \times 2$ diagonal user SVD with singular values $(2, 1)$ for Theorem 5
counterexample with $L_0 = 1 < 2 = R_0$. -/
def singularCovUser : MimoUserSVD 2 2 where
  U := 1
  s := benchmarkSingularValues
  V := 1
  u_mul_conjTranspose := by simp
  conjTranspose_mul_u := by simp
  v_mul_conjTranspose := by simp
  s_pos := benchmarkSingularValues_pos
  s_antitone := benchmarkSingularValues_antitone

/-- Constant asymptotically diagonalizing precoding matrix $[1; 1] \in \mathbb{C}^{2 \times 1}$. -/
def singularCovConstW : Matrix (Fin 2) (Σ _ : Fin 1, Fin 1) ℂ :=
  Matrix.of fun _ _ ↦ 1

/-- Counterexample to Theorem 5 (`interacttfssample.tex:425`) when $L_k < R_k$: taking $K = 1$,
$R_0 = T = 2$, $L_0 = 1$, full-rank channel $\bm H_0 = \mathrm{diag}(2, 1)$, and constant
asymptotically diagonalizing precoder $\bm W(\lambda) = [1; 1]$, the limiting covariance
$(\bm H_0 \bm W_0)(\bm H_0 \bm W_0)^{\mathrm{H}}$ is singular and
$\bm G_0^{\mathrm{IRC}}(\lambda) \to [2/5, 1/5] \ne [1/2, 0] = \bm G_0^C$. -/
theorem theorem5_fails_when_layers_lt_antennas :
    let d : MimoChannelDecomposition 1 2 (fun _ ↦ 2) := ⟨fun _ ↦ singularCovUser⟩
    let L : Fin 1 → ℕ := fun _ ↦ 1
    let hL : ∀ k : Fin 1, L k ≤ 2 := fun _ ↦ by dsimp only [L]; norm_num
    let W : ℝ → Matrix (Fin 2) (Σ k : Fin 1, Fin (L k)) ℂ := fun _ ↦ singularCovConstW
    let P : ∀ k : Fin 1, Matrix (Fin (L k)) (Fin (L k)) ℂ := fun _ ↦ 1
    IsAsymptoticDiag (d.tildeV hL) W (Matrix.blockDiagonal' P) ∧
      (fun lam : ℝ ↦ W lam - singularCovConstW) =O[𝓝[>] (0 : ℝ)] (fun lam : ℝ ↦ lam) ∧
      (((d.user 0).H * singularCovConstW) * ((d.user 0).H * singularCovConstW)ᴴ).det = 0 ∧
      ¬ Tendsto (fun lam : ℝ ↦
          mimoDetectionIRC (d.user 0).H (W lam) (mimoUserCols (W lam) 0) (lam : ℂ))
        (𝓝[>] (0 : ℝ)) (𝓝 ((d.user 0).detectionConjugate (hL 0) (P 0))) := by
  intro d L hL W P
  have hVW : d.tildeV hL * singularCovConstW = Matrix.blockDiagonal' P := by
    ext ⟨k₁, l₁⟩ ⟨k₂, l₂⟩
    fin_cases k₁; fin_cases l₁; fin_cases k₂; fin_cases l₂
    simp [MimoChannelDecomposition.tildeV_def, MimoUserSVD.tildeV_def, d, singularCovUser,
      singularCovConstW, Matrix.mul_apply, P, Matrix.one_apply]
  have hDiag : IsAsymptoticDiag (d.tildeV hL) W (Matrix.blockDiagonal' P) := by
    rw [isAsymptoticDiag_iff]
    exact (isBigO_zero _ _).congr_left fun _ ↦ by dsimp only [W]; exact (sub_eq_zero.mpr hVW).symm
  have hW : (fun lam : ℝ ↦ W lam - singularCovConstW) =O[𝓝[>] (0 : ℝ)] (fun lam : ℝ ↦ lam) :=
    (isBigO_zero _ _).congr_left fun _ ↦ by dsimp only [W]; exact (sub_self _).symm
  have hHW :
      (d.user 0).H * singularCovConstW = Matrix.of fun r _ ↦ if r = 0 then (2 : ℂ) else 1 := by
    ext r ⟨k, l⟩; fin_cases r <;>
      simp [d, singularCovUser, MimoUserSVD.H_def, MimoUserSVD.S_def, benchmarkSingularValues_def,
        singularCovConstW, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hCovMat : ((d.user 0).H * singularCovConstW) * ((d.user 0).H * singularCovConstW)ᴴ =
      Matrix.of ![![4, 2], ![2, 1]] := by
    rw [hHW]; ext r₁ r₂; fin_cases r₁ <;> fin_cases r₂ <;>
      simp [Matrix.mul_apply]; norm_num
  have hDet0 :
      (((d.user 0).H * singularCovConstW) * ((d.user 0).H * singularCovConstW)ᴴ).det = 0 := by
    rw [hCovMat, Matrix.det_fin_two]; norm_num
  refine ⟨hDiag, hW, hDet0, fun hTend ↦ ?_⟩
  have hCont : Continuous (fun M : Matrix (Fin 1) (Fin 2) ℂ ↦ M 0 1) :=
    (continuous_apply 1).comp (continuous_apply 0)
  have hEntry : Tendsto (fun lam : ℝ ↦ mimoDetectionIRC (d.user 0).H (W lam)
      (mimoUserCols (W lam) 0) (lam : ℂ) 0 1) (𝓝[>] (0 : ℝ))
      (𝓝 (((d.user 0).detectionConjugate (hL 0) (P 0)) 0 1)) :=
    (hCont.tendsto _).comp hTend
  have hEv : (fun lam : ℝ ↦ mimoDetectionIRC (d.user 0).H (W lam)
      (mimoUserCols (W lam) 0) (lam : ℂ) 0 1) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun lam : ℝ ↦ ((lam : ℂ) + 5)⁻¹) := by
    filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
    have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
    have hlam5 : (lam : ℂ) + 5 ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
      norm_num at hre
      linarith
    have hMcol : mimoUserCols (W lam) 0 = Matrix.of fun _ _ ↦ (1 : ℂ) := by
      ext r l; simp [W, singularCovConstW]
    have hCovEq : ((d.user 0).H * W lam) * ((d.user 0).H * W lam)ᴴ + (lam : ℂ) • 1 =
        Matrix.of ![![4 + (lam : ℂ), 2], ![2, 1 + (lam : ℂ)]] := by
      change ((d.user 0).H * singularCovConstW) * ((d.user 0).H * singularCovConstW)ᴴ +
        (lam : ℂ) • 1 = _
      rw [hCovMat]; ext r₁ r₂; fin_cases r₁ <;> fin_cases r₂ <;> simp
    have hInv : (((d.user 0).H * W lam) * ((d.user 0).H * W lam)ᴴ + (lam : ℂ) • 1)⁻¹ =
        ((lam : ℂ) * ((lam : ℂ) + 5))⁻¹ •
          Matrix.of ![![1 + (lam : ℂ), -2], ![-2, 4 + (lam : ℂ)]] := by
      rw [hCovEq]
      refine Matrix.inv_eq_right_inv ?_
      ext r₁ r₂; fin_cases r₁ <;> fin_cases r₂ <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
        field_simp [hlamC, hlam5] <;> ring
    rw [mimoDetectionIRC_eq_total_covariance, hInv, Matrix.mul_smul]
    have hWk : (d.user 0).H * mimoUserCols (W lam) 0 = Matrix.of ![![2], ![1]] := by
      rw [hMcol]; ext r l; fin_cases r <;> fin_cases l <;>
        simp [d, singularCovUser, MimoUserSVD.H_def, MimoUserSVD.S_def, benchmarkSingularValues_def,
          Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    rw [hWk]; simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.conj_ofNat]
    field_simp [hlamC, hlam5]; ring
  have hLim : Tendsto (fun lam : ℝ ↦ ((lam : ℂ) + 5)⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 ((5 : ℂ)⁻¹)) := by
    have hAdd : Tendsto (fun lam : ℝ ↦ (lam : ℂ) + 5) (𝓝[>] (0 : ℝ)) (𝓝 (5 : ℂ)) := by
      simpa using ((Complex.continuous_ofReal.tendsto 0 |>.mono_left nhdsWithin_le_nhds).add
        tendsto_const_nhds)
    simpa using hAdd.inv₀ (by norm_num)
  have hGc01 : ((d.user 0).detectionConjugate (hL 0) (P 0)) 0 1 = 0 := by
    simp [MimoUserSVD.detectionConjugate_def, MimoUserSVD.conjugateBase_def, d, singularCovUser,
      MimoUserSVD.tildeSInv_def, MimoUserSVD.tildeU_def, P, Matrix.mul_apply]
  have hEqLim := tendsto_nhds_unique (hEntry.congr' hEv) hLim
  rw [hGc01] at hEqLim
  norm_num at hEqLim

/-- First counterexample to Remark 2 (`interacttfssample.tex:450-452`): for $K = 1, T = 2$,
$R_0 = 2, L_0 = 1$, $\bm H_0 = \mathrm{diag}(2, 1)$, $\widetilde{\bm V}_0 = [1, 0]$, $\bm P_0 = 1$,
zero-forcing precoding $\bm W_{\mathrm{ZF}}$ yields singular covariance
$(\bm H_0 \bm W_{\mathrm{ZF}})(\bm H_0 \bm W_{\mathrm{ZF}})^{\mathrm{H}}$ and
$\bm G_0^{\mathrm{IRC}}(0) = [0, 0] \ne [1/2, 0] = \bm G_0^C$. -/
theorem remark2_irc_singular_cov_counterexample :
    let d : MimoChannelDecomposition 1 2 (fun _ ↦ 2) := ⟨fun _ ↦ singularCovUser⟩
    let L : Fin 1 → ℕ := fun _ ↦ 1
    let hL : ∀ k : Fin 1, L k ≤ 2 := fun _ ↦ by dsimp only [L]; norm_num
    let P : ∀ k : Fin 1, Matrix (Fin (L k)) (Fin (L k)) ℂ := fun _ ↦ 1
    let W := mimoPrecodingZF (d.tildeV hL) (Matrix.blockDiagonal' P)
    (((d.user 0).H * W) * ((d.user 0).H * W)ᴴ).det = 0 ∧
      mimoDetectionIRC (d.user 0).H W (mimoUserCols W 0) 0 ≠
        (d.user 0).detectionConjugate (hL 0) (P 0) := by
  intro d L hL P W
  have hVW : d.tildeV hL * (d.tildeV hL)ᴴ = 1 := by
    ext ⟨k₁, l₁⟩ ⟨k₂, l₂⟩
    fin_cases k₁; fin_cases l₁; fin_cases k₂; fin_cases l₂
    simp [MimoChannelDecomposition.tildeV_def, MimoUserSVD.tildeV_def, d, singularCovUser,
      Matrix.mul_apply, Matrix.one_apply]
  have hPone : Matrix.blockDiagonal' P = 1 := Matrix.blockDiagonal'_one
  have hW : W = Matrix.of fun t _ ↦ if t = 0 then (1 : ℂ) else 0 := by
    dsimp only [W]
    rw [mimoPrecodingZF_def, mimoRightPseudoinv_def, hVW, inv_one, Matrix.mul_one, hPone,
      Matrix.mul_one]
    ext t ⟨k, l⟩; fin_cases k; fin_cases l; fin_cases t <;>
      simp [MimoChannelDecomposition.tildeV_def, MimoUserSVD.tildeV_def, d, singularCovUser,
        Matrix.one_apply]
  have hHW : (d.user 0).H * W = Matrix.of fun r _ ↦ if r = 0 then (2 : ℂ) else 0 := by
    rw [hW]; ext r ⟨k, l⟩; fin_cases r <;>
      simp [d, singularCovUser, MimoUserSVD.H_def, MimoUserSVD.S_def, benchmarkSingularValues_def,
        Matrix.mul_apply]
  have hCov : ((d.user 0).H * W) * ((d.user 0).H * W)ᴴ = Matrix.of ![![4, 0], ![0, 0]] := by
    rw [hHW]; ext r₁ r₂; fin_cases r₁ <;> fin_cases r₂ <;> simp [Matrix.mul_apply]; norm_num
  refine ⟨by rw [hCov, Matrix.det_fin_two]; norm_num, fun hEq ↦ ?_⟩
  have hWW : W * Wᴴ - mimoUserCols W 0 * (mimoUserCols W 0)ᴴ = 0 := by
    ext t₁ t₂; simp [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_sigma]
  have hRuu : mimoInterferenceCovariance (d.user 0).H W (mimoUserCols W 0) = 0 := by
    rw [mimoInterferenceCovariance_def, hWW, Matrix.mul_zero, Matrix.zero_mul]
  have hA : mimoEffectiveChannel (d.user 0).H (mimoUserCols W 0) =
      Matrix.of fun r _ ↦ if r = 0 then (2 : ℂ) else 0 := by
    rw [hW]; ext r l; fin_cases r <;>
      simp [mimoEffectiveChannel_def, d, singularCovUser, MimoUserSVD.H_def, MimoUserSVD.S_def,
        benchmarkSingularValues_def, Matrix.mul_apply]
  have hAAH : mimoEffectiveChannel (d.user 0).H (mimoUserCols W 0) *
      (mimoEffectiveChannel (d.user 0).H (mimoUserCols W 0))ᴴ =
      Matrix.of ![![4, 0], ![0, 0]] := by
    rw [hA]; ext r₁ r₂; fin_cases r₁ <;> fin_cases r₂ <;> simp [Matrix.mul_apply]; norm_num
  have hDet0 : (mimoEffectiveChannel (d.user 0).H (mimoUserCols W 0) *
      (mimoEffectiveChannel (d.user 0).H (mimoUserCols W 0))ᴴ +
      mimoInterferenceCovariance (d.user 0).H W (mimoUserCols W 0) + (0 : ℂ) • 1).det = 0 := by
    rw [hAAH, hRuu, add_zero, zero_smul, add_zero, Matrix.det_fin_two]; norm_num
  have hInv0 : (mimoEffectiveChannel (d.user 0).H (mimoUserCols W 0) *
      (mimoEffectiveChannel (d.user 0).H (mimoUserCols W 0))ᴴ +
      mimoInterferenceCovariance (d.user 0).H W (mimoUserCols W 0) + (0 : ℂ) • 1)⁻¹ = 0 := by
    rw [Matrix.inv_def, hDet0, Ring.inverse_zero, zero_smul]
  have h00 := congrFun (congrFun hEq 0) 0
  rw [mimoDetectionIRC_def, hInv0, Matrix.mul_zero] at h00
  simp [MimoUserSVD.detectionConjugate_def, MimoUserSVD.conjugateBase_def, d, singularCovUser,
    MimoUserSVD.tildeSInv_def, MimoUserSVD.tildeU_def, P, Matrix.mul_apply,
    benchmarkSingularValues_def, Matrix.one_apply] at h00

/-- Non-orthogonal rank-1 user SVD on $R_1 = 1, T = 2$ with $\widetilde{\bm V}_1 = [3/5, 4/5]$
for the $L_k < R_k$ Remark 2 MMSE counterexample. -/
noncomputable def remark2User1 : MimoUserSVD 1 2 where
  U := 1
  s := fun _ ↦ 1
  V := Matrix.of fun _ t ↦ if t = 0 then (3 / 5 : ℂ) else 4 / 5
  u_mul_conjTranspose := by simp
  conjTranspose_mul_u := by simp
  v_mul_conjTranspose := by
    ext r₁ r₂; fin_cases r₁; fin_cases r₂
    simp [Matrix.mul_apply, Fin.sum_univ_two, map_div₀, map_ofNat]; norm_num
  s_pos := fun _ ↦ by norm_num
  s_antitone := fun _ _ _ ↦ le_rfl

/-- Second counterexample to Remark 2 (`interacttfssample.tex:450-452`): taking $K = 2, T = 2$,
$R = (2, 1)$, $L = (1, 1)$, $\bm H_0 = \mathrm{diag}(2, 1)$, $\widetilde{\bm V}_0 = [1, 0]$,
$\widetilde{\bm V}_1 = [3/5, 4/5]$, and $\bm P = \bm I_2$, the ZF precoding matrix
$\bm W_{\mathrm{ZF}} = \begin{pmatrix} 1 & 0 \\ -3/4 & 5/4 \end{pmatrix}$ has full rank
($\det \ne 0$), yet $\bm G_0^{\mathrm{MMSE}}(0) = [32/73, -12/73] \ne [1/2, 0] = \bm G_0^C$. -/
theorem remark2_mmse_fails_when_layers_lt_antennas :
    let d : MimoChannelDecomposition 2 2 (fun k ↦ if k = 0 then 2 else 1) :=
      ⟨fun k ↦ match k with
        | ⟨0, _⟩ => singularCovUser
        | ⟨1, _⟩ => remark2User1⟩
    let L : Fin 2 → ℕ := fun _ ↦ 1
    let hL : ∀ k : Fin 2, L k ≤ (if k = 0 then 2 else 1) := fun k ↦ by
      fin_cases k <;> norm_num [L]
    let P : ∀ k : Fin 2, Matrix (Fin (L k)) (Fin (L k)) ℂ := fun _ ↦ 1
    let W := mimoPrecodingZF (d.tildeV hL) (Matrix.blockDiagonal' P)
    let e : (Σ k : Fin 2, Fin (L k)) ≃ Fin 2 :=
      ⟨fun ⟨k, _⟩ ↦ k, fun k ↦ ⟨k, 0⟩, fun ⟨_, l⟩ ↦ by fin_cases l; rfl, fun _ ↦ rfl⟩
    IsUnit (W.submatrix id e.symm).det ∧
      mimoDetectionMMSE (mimoEffectiveChannel (d.user 0).H (mimoUserCols W 0)) 0 ≠
        (d.user 0).detectionConjugate (hL 0) (P 0) := by
  intro d L hL P W e
  let W_mat : Matrix (Fin 2) (Σ k : Fin 2, Fin (L k)) ℂ := Matrix.of fun t ⟨k, _⟩ ↦
    if t = 0 then (if k = 0 then 1 else 0) else (if k = 0 then -(3 / 4 : ℂ) else 5 / 4)
  have hRight : d.tildeV hL * W_mat = 1 := by
    ext ⟨k₁, l₁⟩ ⟨k₂, l₂⟩
    fin_cases k₁ <;> fin_cases l₁ <;> fin_cases k₂ <;> fin_cases l₂ <;>
      simp [MimoChannelDecomposition.tildeV_def, MimoUserSVD.tildeV_def, d, singularCovUser,
        remark2User1, W_mat, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
  have hLeft : W_mat * d.tildeV hL = 1 := by
    ext t₁ t₂
    fin_cases t₁ <;> fin_cases t₂ <;>
      simp [MimoChannelDecomposition.tildeV_def, MimoUserSVD.tildeV_def, d, singularCovUser,
        remark2User1, W_mat, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sigma]
  have hV_unit : IsUnit (d.tildeV hL * (d.tildeV hL)ᴴ).det := by
    refine IsUnit.of_mul_eq_one ((W_matᴴ * W_mat : Matrix _ _ ℂ).det) ?_
    rw [← Matrix.det_mul, show (d.tildeV hL * (d.tildeV hL)ᴴ) * (W_matᴴ * W_mat) =
        d.tildeV hL * (W_mat * d.tildeV hL)ᴴ * W_mat by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc],
      hLeft, Matrix.conjTranspose_one, Matrix.mul_one, hRight, Matrix.det_one]
  have hPone : Matrix.blockDiagonal' P = 1 := Matrix.blockDiagonal'_one
  have hWeq : W = W_mat := by
    have hMul : d.tildeV hL * W = d.tildeV hL * W_mat := by
      rw [show W = mimoPrecodingZF (d.tildeV hL) (Matrix.blockDiagonal' P) from rfl,
        mul_mimoPrecodingZF hV_unit _, hPone, hRight]
    have hCancel := congrArg (W_mat * ·) hMul
    simpa only [← Matrix.mul_assoc, hLeft, Matrix.one_mul] using hCancel
  have hWdet : IsUnit (W.submatrix id e.symm).det := by
    rw [hWeq]
    have hSqDet : (W_mat.submatrix id e.symm).det = 5 / 4 := by
      rw [Matrix.det_fin_two]; simp [W_mat, e]
    rw [hSqDet, isUnit_iff_ne_zero]; norm_num
  refine ⟨hWdet, fun hEq ↦ ?_⟩
  let A₀ := mimoEffectiveChannel (d.user 0).H (mimoUserCols W 0)
  have hA₀ : A₀ = Matrix.of fun r _ ↦ if r = 0 then (2 : ℂ) else -(3 / 4 : ℂ) := by
    dsimp only [A₀]; rw [hWeq]; ext r ⟨l⟩
    fin_cases r <;> [simp [mimoEffectiveChannel_def, d, singularCovUser, MimoUserSVD.H_def,
        MimoUserSVD.S_def, benchmarkSingularValues_def, W_mat, Matrix.mul_apply, Fin.sum_univ_two];
      (simp [mimoEffectiveChannel_def, d, singularCovUser, MimoUserSVD.H_def,
        MimoUserSVD.S_def, benchmarkSingularValues_def, W_mat, Matrix.mul_apply,
        Fin.sum_univ_two]; norm_num)]
  have hGram : A₀ᴴ * A₀ = Matrix.of fun _ _ ↦ (73 / 16 : ℂ) := by
    rw [hA₀]; ext _ _
    simp [Matrix.mul_apply, Fin.sum_univ_two, map_div₀, map_ofNat]
    norm_num
  have hInv : (A₀ᴴ * A₀)⁻¹ = Matrix.of fun _ _ ↦ (16 / 73 : ℂ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hGram]; ext i j; fin_cases i; fin_cases j
    simp [Matrix.mul_apply]
  change mimoDetectionMMSE A₀ 0 = _ at hEq
  have h00 := congrFun (congrFun hEq 0) 0
  rw [mimoDetectionMMSE_def, zero_smul, add_zero, hInv, hA₀] at h00
  simp [MimoUserSVD.detectionConjugate_def, MimoUserSVD.conjugateBase_def, d, singularCovUser,
    MimoUserSVD.tildeSInv_def, MimoUserSVD.tildeU_def, P, Matrix.mul_apply,
    benchmarkSingularValues_def, Matrix.one_apply] at h00
  norm_num at h00

/-! ### 5. Lemma 6: Failure at Order $\mathcal{O}(\lambda^2)$ for Zero-Forcing Precoding -/

/-- Counterexample to Lemma 6 (`\label{lemma:singular_channel}`, `interacttfssample.tex:470`)
claiming $\bm G^C \bm H \bm W = (1 - \lambda)\bm I + \mathcal{O}(\lambda^2)$ for every precoder
satisfying Definition 2: under orthogonal user channels ($\bm C = \bm O$) and ZF precoding
$\bm W_{\mathrm{ZF}}$, $\bm G^C \bm H \bm W_{\mathrm{ZF}} - (1 - \lambda)\bm I = \lambda \bm I$,
which is not $\mathcal{O}(\lambda^2)$ as $\lambda \to 0^+$. -/
theorem lemma6_fails_for_zf_precoding :
    let d := orthogonalChannelDecomposition
    let hL : ∀ _k : Fin 2, (2 : ℕ) ≤ 2 := fun _ ↦ le_rfl
    let P : ∀ _k : Fin 2, Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
    let W : ℝ → Matrix (Fin 4) (Σ _k : Fin 2, Fin 2) ℂ :=
      fun _ ↦ mimoPrecodingZF (d.tildeV hL) 1
    IsAsymptoticDiag (d.tildeV hL) W (Matrix.blockDiagonal' P) ∧
      (fun _lam : ℝ ↦ d.tildeC hL) =O[𝓝[>] (0 : ℝ)] (fun lam : ℝ ↦ lam) ∧
      ¬ ((fun lam : ℝ ↦ d.detectionConjugate hL P * d.H * W lam - ((1 - (lam : ℂ)) • 1))
          =O[𝓝[>] (0 : ℝ)] (fun lam : ℝ ↦ lam ^ 2)) := by
  intro d hL P W
  have hC0 : d.tildeC hL = 0 := by
    have hTV : d.tildeV hL = d.V := by
      ext ⟨_, _⟩ _; simp [MimoChannelDecomposition.tildeV_def, MimoChannelDecomposition.V_def]
    have hMat : d.C = 0 := orthogonalChannelDecomposition_C_eq_zero
    rw [MimoChannelDecomposition.C_def] at hMat
    rw [MimoChannelDecomposition.tildeC_def, hTV, hMat]
  have hV : IsUnit (d.tildeV hL * (d.tildeV hL)ᴴ).det := by
    have hCC : d.tildeV hL * (d.tildeV hL)ᴴ - 1 = 0 := by
      rwa [← MimoChannelDecomposition.tildeC_def]
    have hVV : d.tildeV hL * (d.tildeV hL)ᴴ = 1 := sub_eq_zero.mp hCC
    rw [hVV, Matrix.det_one]; exact isUnit_one
  have hDiag : IsAsymptoticDiag (d.tildeV hL) W (Matrix.blockDiagonal' P) := by
    rw [show Matrix.blockDiagonal' P = 1 from Matrix.blockDiagonal'_one]
    exact isAsymptoticDiag_mimoPrecodingZF hV 1
  have hCO : (fun _lam : ℝ ↦ d.tildeC hL) =O[𝓝[>] (0 : ℝ)] (fun lam : ℝ ↦ lam) := by
    rw [hC0]; exact isBigO_zero _ _
  refine ⟨hDiag, hCO, fun hSq ↦ ?_⟩
  have hDiff : ∀ lam : ℝ,
      d.detectionConjugate hL P * d.H * W lam - ((1 - (lam : ℂ)) • 1) = (lam : ℂ) • 1 := by
    intro lam
    have hPinv : (fun k : Fin 2 ↦ (P k)⁻¹) = fun _ ↦ 1 := funext fun _ ↦ inv_one
    have hBD : Matrix.blockDiagonal' (fun k : Fin 2 ↦ (P k)⁻¹) = 1 := by
      simp_rw [hPinv]; exact Matrix.blockDiagonal'_one
    rw [d.detectionConjugate_mul_H hL, hBD, Matrix.one_mul, mul_mimoPrecodingZF hV 1]
    ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> ring
  rw [show (fun lam : ℝ ↦ d.detectionConjugate hL P * d.H * W lam - ((1 - (lam : ℂ)) • 1)) =
      fun lam : ℝ ↦ (lam : ℂ) • (1 : Matrix (Σ _k : Fin 2, Fin 2) (Σ _k : Fin 2, Fin 2) ℂ) from
    funext hDiff] at hSq
  have hEntry : (fun lam : ℝ ↦
      ((lam : ℂ) • (1 : Matrix (Σ _k : Fin 2, Fin 2) (Σ _k : Fin 2, Fin 2) ℂ)) ⟨0, 0⟩ ⟨0, 0⟩)
      =O[𝓝[>] (0 : ℝ)] (fun lam : ℝ ↦ lam ^ 2) :=
    (isBigO_of_le _ fun lam ↦
      Matrix.norm_apply_le_frobenius_norm _
        (⟨0, 0⟩ : Σ _ : Fin 2, Fin 2) (⟨0, 0⟩ : Σ _ : Fin 2, Fin 2)).trans hSq
  rcases hEntry.bound with ⟨C, hC⟩
  have h0lt : ∀ᶠ lam : ℝ in 𝓝[>] (0 : ℝ), 0 < lam := self_mem_nhdsWithin
  have hTendC : Tendsto (fun lam : ℝ ↦ C * lam) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have hId : Tendsto (fun lam : ℝ ↦ lam) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul hId
  have hPos : ∀ᶠ lam : ℝ in 𝓝[>] (0 : ℝ), 0 < lam ∧ C * lam < 1 :=
    Filter.Eventually.and h0lt (hTendC.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  obtain ⟨lam, hBound, hlam_pos, hClam⟩ := (hC.and hPos).exists
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hlam_pos, norm_pow] at hBound
  nlinarith [sq_nonneg lam]

/-! ### 6. Theorem 8 Prose, Equation (38), Cases 1–2 Active KKT, and Algorithms 1–2 -/

/-- Counterexample to Theorem 8 prose (`interacttfssample.tex:585`) $p_l = P/L$: when
$\|\bm w'_0\|^2 = 4 \ne 1$, `mimoEqualPowerAllocation` equals $(P/L)/4 \ne P/L$, while
$p \equiv P/L$ violates TPC. -/
theorem theorem8_prose_unnormalized_infeasible :
    let W' : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ 2
    let P_tot : ℝ := 1
    mimoEqualPowerAllocation W' P_tot 0 ≠ P_tot / 1 ∧
      ¬ IsTotalPowerFeasible W' (fun _ ↦ P_tot / 1) P_tot := by
  intro W' P_tot
  have hCol : mimoColNormSq W' 0 = 4 := by
    simp [mimoColNormSq_def, W']; norm_num
  refine ⟨?_, fun hFeas ↦ ?_⟩
  · rw [mimoEqualPowerAllocation_def, Fintype.card_fin, hCol]
    norm_num [P_tot]
  · have hTot := ((isTotalPowerFeasible_iff W' _ P_tot).mp hFeas).2
    rw [mimoTotalPower_def, Fin.sum_univ_one, hCol] at hTot
    norm_num [P_tot] at hTot

/-- Counterexample to Equation (38) (`\label{SE_calc_beta_fixed}`, `interacttfssample.tex:611-614`)
printing a spurious leading minus sign: for positive SINR, `eesmSumSE > 0` matches
$\ln 2 \cdot \mathrm{SE}$, whereas its negation is negative. -/
theorem eesmSumSE_spurious_minus_sign :
    let L : Fin 1 → ℕ := fun _ ↦ 1
    let beta : Fin 1 → ℝ := fun _ ↦ 1
    let sigmaSq : ℝ := 1
    let gNormSq : (Σ k : Fin 1, Fin (L k)) → ℝ := fun _ ↦ 1
    let p : (Σ k : Fin 1, Fin (L k)) → ℝ := fun _ ↦ 1
    0 < eesmSumSE beta sigmaSq gNormSq p ∧
      -eesmSumSE beta sigmaSq gNormSq p < 0 ∧
      -eesmSumSE beta sigmaSq gNormSq p ≠
        Real.log 2 * mimoSpectralEfficiency L (fun k ↦ mimoEffectiveSINRExp (beta k) Finset.univ
          (fun l ↦ eesmLayerSINR sigmaSq gNormSq p ⟨k, l⟩)) := by
  intro L beta sigmaSq gNormSq p
  have hVal : eesmSumSE beta sigmaSq gNormSq p = Real.log 2 := by
    simp [eesmSumSE_def, eesmUserAvg_def, eesmExpTerm_def, L, beta, sigmaSq, gNormSq, p]
    norm_num
  have hLog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [← eesmSumSE_eq_log_two_mul_mimoSpectralEfficiency]
  refine ⟨hVal ▸ hLog2, by linarith, by linarith⟩

/-- Counterexample to Section 4.3 Case 1 (`interacttfssample.tex:720`): with linearly dependent
active antenna rows ($T = 2, L = 1$, $W' = [1; 1]$), $m = 2 > 1 = L$ active positive multipliers
$\lambda_0 = \lambda_1 = 1/2$ yield a valid PAPC KKT solution. -/
theorem papc_overdetermined_active_kkt_exists :
    let W' : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun _ _ ↦ 1
    let P_tot : ℝ := 2
    let p : Fin 1 → ℝ := fun _ ↦ 1
    let lam : Fin 2 → ℝ := fun _ ↦ 1 / 2
    IsPerAntennaPowerFeasible W' p P_tot ∧
      IsPAPCKKTSolution W' P_tot p lam ∧
      Fintype.card (Fin 1) < (Finset.univ.filter fun t : Fin 2 ↦ lam t ≠ 0).card := by
  intro W' P_tot p lam
  refine ⟨(isPerAntennaPowerFeasible_iff W' p P_tot).mpr ⟨fun _ ↦ by norm_num, fun t ↦ ?_⟩,
    (isPAPCKKTSolution_iff W' P_tot p lam).mpr ⟨fun l ↦ ?_, fun t ↦ ?_, fun _ ↦ by norm_num⟩, ?_⟩
  · simp [mimoAntennaPower_def, W', p, P_tot]
  · simp [W', p, lam]
  · simp [mimoAntennaPower_def, W', p, P_tot]
  · rw [Finset.filter_true_of_mem (fun t _ ↦ by norm_num [lam])]
    simp

/-- Counterexample to Section 4.4 Case 1 (`interacttfssample.tex:775`): with linearly dependent
active antenna rows ($T = 2, K = 1, L_0 = 1$, $W' = [1; 1]$), $m = 2 > 1 = L$ active positive
multipliers $\lambda_0 = \lambda_1 = 1/4$ yield a valid EESM PAPC KKT solution. -/
theorem eesmPAPC_overdetermined_active_kkt_exists :
    let L : Fin 1 → ℕ := fun _ ↦ 1
    let W' : Matrix (Fin 2) (Σ k : Fin 1, Fin (L k)) ℂ := Matrix.of fun _ _ ↦ 1
    let P_tot : ℝ := 2
    let beta : Fin 1 → ℝ := fun _ ↦ 1
    let sigmaSq : ℝ := 1
    let gNormSq : (Σ k : Fin 1, Fin (L k)) → ℝ := fun _ ↦ 1
    let p : (Σ k : Fin 1, Fin (L k)) → ℝ := fun _ ↦ 1
    let lam : Fin 2 → ℝ := fun _ ↦ 1 / 4
    IsPerAntennaPowerFeasible W' p P_tot ∧
      IsEESMPAPCKKT W' P_tot beta sigmaSq gNormSq p lam ∧
      Fintype.card (Σ k : Fin 1, Fin (L k)) <
        (Finset.univ.filter fun t : Fin 2 ↦ lam t ≠ 0).card := by
  intro L W' P_tot beta sigmaSq gNormSq p lam
  have hDeriv : ∀ i, eesmDerivTerm beta sigmaSq gNormSq p i = 1 / 2 := fun ⟨k, l⟩ ↦ by
    fin_cases k; fin_cases l
    rw [eesmDerivTerm_def, eesmUserAvg_def]
    simp_rw [eesmExpTerm_def]
    simp only [L, beta, sigmaSq, gNormSq, p, Nat.cast_one, one_div, inv_one, one_mul,
      Fin.sum_univ_one, Real.log_exp]
    have hexp : Real.exp (-1 : ℝ) ≠ 0 := Real.exp_ne_zero _
    field_simp [hexp]; norm_num
  refine ⟨(isPerAntennaPowerFeasible_iff W' p P_tot).mpr ⟨fun _ ↦ by norm_num, fun t ↦ ?_⟩,
    (isEESMPAPCKKT_iff W' P_tot beta sigmaSq gNormSq p lam).mpr ⟨fun i ↦ ?_, fun t ↦ ?_,
      fun t ↦ ?_, fun _ ↦ by norm_num⟩, ?_⟩
  · simp [mimoAntennaPower_def, W', p, P_tot]
  · rw [hDeriv i]; simp [W', lam]; norm_num
  · simp [mimoAntennaPower_def, W', p, P_tot]
  · simp [mimoAntennaPower_def, W', p, P_tot]
  · rw [Finset.filter_true_of_mem (fun t _ ↦ by norm_num [lam])]
    simp [L]

/-- Counterexample to Section 4.3/4.4 Case 2 (`interacttfssample.tex:721, 776`): when $m = L = 2$
active rows are linearly dependent ($W'_{t,l} = 1$, $\det \bm A_S = 0$), infinitely many distinct
dual multipliers $(\theta, 2 - \theta)$ solve the PAPC KKT system at $p \equiv 1/2$. -/
theorem papc_singular_equal_active_nonunique_example :
    let W' : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun _ _ ↦ 1
    let P_tot : ℝ := 2
    let p : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let lam₁ : Fin 2 → ℝ := fun t ↦ if t = 0 then 1 / 2 else 3 / 2
    let lam₂ : Fin 2 → ℝ := fun t ↦ if t = 0 then 3 / 4 else 5 / 4
    let e : (Finset.univ : Finset (Fin 2)) ≃ Fin 2 := ⟨fun t ↦ t.1, fun t ↦ ⟨t, Finset.mem_univ t⟩,
      fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
    ((mimoActiveGainSubmatrix W' Finset.univ).submatrix e.symm id).det = 0 ∧
      lam₁ ≠ lam₂ ∧
      IsPerAntennaPowerFeasible W' p P_tot ∧
      IsPAPCKKTSolution W' P_tot p lam₁ ∧
      IsPAPCKKTSolution W' P_tot p lam₂ ∧
      (Finset.univ.filter fun t : Fin 2 ↦ lam₁ t ≠ 0).card = Fintype.card (Fin 2) := by
  intro W' P_tot p lam₁ lam₂ e
  refine ⟨?_, ?_, (isPerAntennaPowerFeasible_iff W' p P_tot).mpr ⟨fun _ ↦ by norm_num, fun t ↦ ?_⟩,
    (isPAPCKKTSolution_iff W' P_tot p lam₁).mpr ⟨fun l ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩,
    (isPAPCKKTSolution_iff W' P_tot p lam₂).mpr ⟨fun l ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩, ?_⟩
  · rw [Matrix.det_fin_two]; simp [mimoActiveGainSubmatrix_def, W', e]
  · intro hEq; have h0 := congrFun hEq 0; norm_num [lam₁, lam₂] at h0
  · simp [mimoAntennaPower_def, W', p, P_tot]
  · simp [W', p, lam₁, Fin.sum_univ_two]; norm_num
  · simp [mimoAntennaPower_def, W', p, P_tot]
  · fin_cases t <;> norm_num [lam₁]
  · simp [W', p, lam₂, Fin.sum_univ_two]; norm_num
  · simp [mimoAntennaPower_def, W', p, P_tot]
  · fin_cases t <;> norm_num [lam₂]
  · rw [Finset.filter_true_of_mem fun t _ ↦ by fin_cases t <;> norm_num [lam₁]]
    simp

/-- Verification that the Algorithm 1/2 starting vector `papcRawStart`
(`interacttfssample.tex:850, 884`) is PAPC-feasible on
$W' = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ ($P_{\mathrm{tot}} = 4$), but is not
boundary-normalized onto any antenna hyperplane (all antenna powers are strictly $< P/T$),
whereas `papcEqualStart` is both PAPC-feasible and saturates an antenna hyperplane. -/
theorem papcRawStart_infeasible_counterexample :
    let W' : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun t l ↦ if t = 0 ∨ l = 1 then 1 else 0
    let P_tot : ℝ := 4
    IsPerAntennaPowerFeasible W' (papcRawStart W' P_tot) P_tot ∧
      (∀ t : Fin 2, mimoAntennaPower W' (papcRawStart W' P_tot) t < P_tot / (2 : ℝ)) ∧
      IsPerAntennaPowerFeasible W' (papcEqualStart W' P_tot (by omega)) P_tot ∧
      ∃ i : Fin 2,
        mimoAntennaPower W' (papcEqualStart W' P_tot (by omega)) i = P_tot / (2 : ℝ) := by
  intro W' P_tot
  have hCol : ∀ l : Fin 2, 0 < mimoColNormSq W' l := fun l ↦ by
    fin_cases l <;> simp [mimoColNormSq_def, W']
  have hCol0 : mimoColNormSq W' 0 = 1 := by simp [mimoColNormSq_def, W']
  have hCol1 : mimoColNormSq W' 1 = 2 := by simp [mimoColNormSq_def, W']
  obtain ⟨hEqFeas, i, hi⟩ :=
    papcEqualStart_isPerAntennaPowerFeasible W' P_tot (by omega) (by norm_num) hCol
  refine ⟨(isPerAntennaPowerFeasible_iff W' _ P_tot).mpr ⟨fun l ↦ ?_, fun t ↦ ?_⟩,
    fun t ↦ ?_, hEqFeas, i, by simpa using hi⟩
  · rw [papcRawStart_def]
    have := hCol l
    positivity
  · rw [mimoAntennaPower_def, Fin.sum_univ_two, papcRawStart_def, papcRawStart_def, hCol0, hCol1]
    fin_cases t <;> simp [W', P_tot] <;> norm_num
  · rw [mimoAntennaPower_def, Fin.sum_univ_two, papcRawStart_def, papcRawStart_def, hCol0, hCol1]
    fin_cases t <;> simp [W', P_tot] <;> norm_num

/-- The pseudocode branch guard $\min_i (\bm p_1)_i < 0$ in Algorithm 2
(`interacttfssample.tex:890`) is vacuous since `papcRawStart` is strictly positive. -/
theorem alg2_infinityNorm_guard_vacuous {T : ℕ} {ιL : Type*} [Fintype ιL] [Nonempty ιL]
    (W' : Matrix (Fin T) ιL ℂ) (P_tot : ℝ) (hT : 0 < T) (hP : 0 < P_tot)
    (hCol : ∀ l : ιL, 0 < mimoColNormSq W' l) :
    ¬ Finset.univ.inf' Finset.univ_nonempty (papcRawStart W' P_tot) < 0 := by
  rw [not_lt, Finset.le_inf'_iff]
  intro l _
  rw [papcRawStart_def]
  have hTp : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hLp : (0 : ℝ) < Fintype.card ιL := Nat.cast_pos.mpr Fintype.card_pos
  exact (div_pos hP (mul_pos (mul_pos hTp hLp) (hCol l))).le

/-- Verification of the prose remark (`interacttfssample.tex:919`) explaining why Algorithm 2
guards `p₂`: for disparate layer gains $(1, 4)$ and $P = 1$, `eesmClosedFormPower` has a
strictly negative coordinate. -/
theorem eesmClosedFormPower_negative_possible :
    let L : Fin 1 → ℕ := fun _ ↦ 2
    let beta : Fin 1 → ℝ := fun _ ↦ 1
    let gNormSq : (Σ k : Fin 1, Fin (L k)) → ℝ := fun i ↦ if i.2 = 0 then 1 else 4
    let w : (Σ k : Fin 1, Fin (L k)) → ℝ := fun _ ↦ 1
    eesmClosedFormPower (1 : ℝ) beta 1 gNormSq w ⟨0, 1⟩ < 0 := by
  intro L beta gNormSq w
  have hF0 : eesmWeightShift beta gNormSq w ⟨0, 0⟩ = Real.log (2 / 5 : ℝ) + 1 := by
    rw [eesmWeightShift_def]
    simp only [L, beta, gNormSq, w, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, mul_one,
      show ((1 : Fin 2) = (0 : Fin 2)) = False by decide, one_div]
    norm_num
  have hF1 : eesmWeightShift beta gNormSq w ⟨0, 1⟩ = Real.log (8 / 5 : ℝ) + 1 := by
    rw [eesmWeightShift_def]
    simp only [L, beta, gNormSq, w, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, mul_one,
      show ((1 : Fin 2) = (0 : Fin 2)) = False by decide, one_div]
    norm_num
  have hDiff : eesmWeightShift beta gNormSq w ⟨0, 0⟩ - eesmWeightShift beta gNormSq w ⟨0, 1⟩ =
      -Real.log 4 := by
    rw [hF0, hF1, show Real.log (2 / 5 : ℝ) + 1 - (Real.log (8 / 5 : ℝ) + 1) =
        -(Real.log (8 / 5 : ℝ) - Real.log (2 / 5 : ℝ)) by ring,
      ← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  have h1lt : 1 < Real.log 4 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  rw [eesmClosedFormPower_def, Fintype.sum_sigma, Fin.sum_univ_one, Fin.sum_univ_two]
  set s0 := eesmWeightShift beta gNormSq w ⟨0, 0⟩
  set s1 := eesmWeightShift beta gNormSq w ⟨0, 1⟩
  simp only [L, gNormSq, w, Fintype.card_sigma, Fintype.card_fin, Fin.sum_univ_one,
    Fin.sum_univ_two, Nat.cast_ofNat, one_mul, mul_one, Fin.isValue, ↓reduceIte,
    show ((1 : Fin 2) = (0 : Fin 2)) = False by decide]
  have hAlg : 4 * ((1 / (2 : ℝ) + 1 / (2 : ℝ) * (s0 + 4 * s1)) / (1 / (2 : ℝ) * (1 + 4)) - s1) =
      4 * (1 + (s0 - s1)) / 5 := by ring
  rw [hAlg, hDiff]
  linarith

/-! ### 7. Joint End-to-End Non-Vacuity on `benchmarkChannelDecomposition` -/

private noncomputable def benchmarkZFInv :
    Matrix (Fin 4) (Σ _k : Fin 2, Fin 2) ℂ :=
  Matrix.of fun t ⟨k, r⟩ ↦
    if k = 0 then
      if r = 0 then (if t = 0 then 1 else 0)
      else (if t = 1 then 1 else if t = 3 then -(3 / 4 : ℂ) else 0)
    else
      if r = 0 then (if t = 3 then (5 / 4 : ℂ) else 0)
      else (if t = 2 then 1 else 0)

private lemma benchmark_rightPseudoinv_eq :
    let d := benchmarkChannelDecomposition
    let hL : ∀ _k : Fin 2, (2 : ℕ) ≤ 2 := fun _ ↦ le_rfl
    mimoRightPseudoinv (d.tildeV hL) = benchmarkZFInv := by
  intro d hL
  have hTV : d.tildeV hL = d.V := by
    ext ⟨_, _⟩ _; simp [MimoChannelDecomposition.tildeV_def, MimoChannelDecomposition.V_def]
  have hRight : d.V * benchmarkZFInv = 1 := by
    ext ⟨k₁, r₁⟩ ⟨k₂, r₂⟩
    fin_cases k₁ <;> fin_cases r₁ <;> fin_cases k₂ <;> fin_cases r₂ <;>
      simp [benchmarkZFInv, MimoChannelDecomposition.V_def, d, Matrix.mul_apply, Fin.sum_univ_four]
  have hLeft : benchmarkZFInv * d.V = 1 := by
    ext t₁ t₂
    fin_cases t₁ <;> fin_cases t₂ <;>
      simp [benchmarkZFInv, MimoChannelDecomposition.V_def, d, Matrix.mul_apply,
        Fintype.sum_sigma, Fin.sum_univ_two]
  have hDet : IsUnit (d.tildeV hL * (d.tildeV hL)ᴴ).det := by
    rw [hTV]; exact benchmarkChannelDecomposition_isUnit_det_V_mul_conjTranspose
  have hMul : d.V * mimoRightPseudoinv (d.tildeV hL) = d.V * benchmarkZFInv := by
    rw [← hTV, mul_mimoRightPseudoinv hDet, hTV, hRight]
  have hCancel := congrArg (benchmarkZFInv * ·) hMul
  simpa only [← Matrix.mul_assoc, hLeft, Matrix.one_mul] using hCancel

/-- Joint non-vacuity theorem instantiating our headline results simultaneously on the
non-degenerate 2-user, 4-transmit-antenna, 2-receive-antenna-per-user channel
`benchmarkChannelDecomposition` (with $\bm C \ne \bm O$, distinct singular values $(2, 1)$,
invertible $\widetilde{\bm V} \widetilde{\bm V}^{\mathrm{H}}$, RZF/ARZF asymptotic
diagonalization, MMSE-IRC asymptotic convergence to Conjugate Detection, zero-noise ZF IRC and
MMSE identities, strict asymptotic TPC optimality of `mimoEqualPowerAllocation`, PAPC KKT
Carathéodory support reduction and Theorem 9 asymptotic SE optimality, strict Algorithm 1
improvement, EESM TPC KKT closed-form characterization, Algorithm 2 PAPC feasibility, and
MCS-$\beta$ iteration sandwich bounds). -/
theorem benchmarkChannelDecomposition_joint_nonvacuity :
    let d := benchmarkChannelDecomposition
    let L : Fin 2 → ℕ := fun _ ↦ 2
    let hL : ∀ k : Fin 2, L k ≤ 2 := fun _ ↦ le_rfl
    let W' := mimoRightPseudoinv (d.tildeV hL)
    let p_eq := mimoEqualPowerAllocation W' 100
    let p_alt : (Σ k : Fin 2, Fin (L k)) → ℝ := fun i ↦
      if i.2 = 0 then (1 / 2 : ℝ) * p_eq i else (3 / 2 : ℝ) * p_eq i
    let P_eq := mimoPowerMatrix p_eq
    let W_rzf : ℝ → Matrix (Fin 4) (Σ k : Fin 2, Fin (L k)) ℂ :=
      fun lam ↦ mimoPrecodingRZF (d.tildeV hL) (lam : ℂ) P_eq
    let W_alt : ℝ → Matrix (Fin 4) (Σ k : Fin 2, Fin (L k)) ℂ :=
      fun lam ↦ mimoPrecodingRZF (d.tildeV hL) (lam : ℂ) (mimoPowerMatrix p_alt)
    let P_blk : ∀ k : Fin 2, Matrix (Fin (L k)) (Fin (L k)) ℂ :=
      fun k ↦ mimoPowerMatrix (fun l ↦ p_eq ⟨k, l⟩)
    let W_zf := mimoPrecodingZF (d.tildeV hL) (Matrix.blockDiagonal' P_blk)
    let beta : Fin 2 → ℝ := fun _ ↦ 1
    let gNormSq : (Σ k : Fin 2, Fin (L k)) → ℝ :=
      fun i ↦ mimoVecNormSq ((d.user i.1).conjugateBase (hL i.1) i.2)
    let p_eesm := eesmClosedFormPower 100 beta 1 gNormSq (mimoColNormSq W')
    let lam_eesm := (eesmInvLagrangeMult 100 beta 1 gNormSq (mimoColNormSq W'))⁻¹
    (d.C ≠ 0 ∧ d.H = d.Uᴴ * d.S * d.V) ∧
      (IsAsymptoticDiag (d.tildeV hL) W_rzf P_eq ∧
        IsAsymptoticDiag (d.tildeV hL)
          (fun lam ↦ mimoPrecodingARZF (d.tildeV hL) (d.tildeS hL) (lam : ℂ) P_eq) P_eq) ∧
      (∀ k : Fin 2, Tendsto (fun lam : ℝ ↦
          mimoDetectionIRC (d.user k).H (W_rzf lam) (mimoUserCols (W_rzf lam) k) (lam : ℂ))
        (𝓝[>] (0 : ℝ)) (𝓝 ((d.user k).detectionConjugate (hL k) (P_blk k)))) ∧
      (∀ k : Fin 2,
        mimoDetectionIRC (d.user k).H W_zf (mimoUserCols W_zf k) 0 =
          (d.user k).detectionConjugate (hL k) (P_blk k) ∧
        mimoDetectionMMSE (mimoEffectiveChannel (d.user k).H (mimoUserCols W_zf k)) 0 =
          (d.user k).detectionConjugate (hL k) (P_blk k)) ∧
      (∀ᶠ lam : ℝ in 𝓝[>] (0 : ℝ),
        mimoSpectralEfficiency L (fun k ↦ mimoEffectiveSINRGeom Finset.univ (fun l ↦ mimoSymbolSINR
          (W_alt lam) (d.user k).H ((d.user k).detectionConjugate (hL k)
            (mimoPowerMatrix (fun j ↦ p_alt ⟨k, j⟩)) l) (lam * 100) ⟨k, l⟩)) <
        mimoSpectralEfficiency L (fun k ↦ mimoEffectiveSINRGeom Finset.univ (fun l ↦ mimoSymbolSINR
          (W_rzf lam) (d.user k).H ((d.user k).detectionConjugate (hL k)
            (mimoPowerMatrix (fun j ↦ p_eq ⟨k, j⟩)) l) (lam * 100) ⟨k, l⟩))) ∧
      (∃ p_kkt lam_kkt, IsPerAntennaPowerFeasible W' p_kkt 4 ∧
        IsPAPCKKTSolution W' 4 p_kkt lam_kkt ∧
        LinearIndependent ℝ
          (fun t : {t : Fin 4 // lam_kkt t ≠ 0} ↦ fun l ↦ Complex.normSq (W' t.1 l)) ∧
        (Finset.univ.filter fun t : Fin 4 ↦ lam_kkt t ≠ 0).card ≤ 4 ∧
        ∀ q, IsPerAntennaPowerFeasible W' q 4 → q ≠ p_kkt →
          ∀ᶠ lam : ℝ in 𝓝[>] (0 : ℝ),
            mimoSpectralEfficiency L (fun k ↦ mimoEffectiveSINRGeom Finset.univ (fun l ↦
              mimoSymbolSINR (mimoPrecodingRZF (d.tildeV hL) (lam : ℂ) (mimoPowerMatrix q))
                (d.user k).H ((d.user k).detectionConjugate (hL k)
                  (mimoPowerMatrix (fun j ↦ q ⟨k, j⟩)) l) (lam * 4) ⟨k, l⟩)) <
            mimoSpectralEfficiency L (fun k ↦ mimoEffectiveSINRGeom Finset.univ (fun l ↦
              mimoSymbolSINR (mimoPrecodingRZF (d.tildeV hL) (lam : ℂ) (mimoPowerMatrix p_kkt))
                (d.user k).H ((d.user k).detectionConjugate (hL k)
                  (mimoPowerMatrix (fun j ↦ p_kkt ⟨k, j⟩)) l) (lam * 4) ⟨k, l⟩))) ∧
      (∃ (W_alg : Matrix (Fin 4) (Σ k : Fin 2, Fin (L k)) ℂ) (p₁ : _ → ℝ) (i₀ : Fin 4),
        (∀ t l, W_alg t l ≠ 0) ∧
        IsPerAntennaPowerFeasible W_alg p₁ 4 ∧
        mimoAntennaPower W_alg p₁ i₀ = 4 / 4 ∧
        IsPerAntennaPowerFeasible W_alg (papcIntersectionAlg1 W_alg 4 p₁ i₀) 4 ∧
        ∑ l, Real.log (p₁ l) < ∑ l, Real.log (papcIntersectionAlg1 W_alg 4 p₁ i₀ l)) ∧
      ((∀ i, 0 < p_eesm i) ∧ IsEESMTPCKKT W' 100 beta 1 gNormSq p_eesm lam_eesm) ∧
      (∃ (W_alg : Matrix (Fin 4) (Σ k : Fin 2, Fin (L k)) ℂ) (p₁ : _ → ℝ) (i₀ : Fin 4),
        (∀ t l, W_alg t l ≠ 0) ∧
        IsPerAntennaPowerFeasible W_alg p₁ 4 ∧
        mimoAntennaPower W_alg p₁ i₀ = 4 / 4 ∧
        IsPerAntennaPowerFeasible W_alg (eesmIntersectionAlg2 W_alg 4 beta 1 gNormSq p₁ i₀) 4) ∧
      (∀ n : ℕ,
        let sinr : Fin 2 → ℝ := fun l ↦ p_eq ⟨0, l⟩ * ((d.user 0).s l) ^ 2
        Finset.univ.inf' Finset.univ_nonempty sinr ≤
          mcsBetaIterate mcsBetaTable1 Finset.univ sinr n ∧
        mcsBetaIterate mcsBetaTable1 Finset.univ sinr n ≤
          Finset.univ.sup' Finset.univ_nonempty sinr) := by
  intro d L hL W' p_eq p_alt P_eq W_rzf W_alt P_blk W_zf beta gNormSq p_eesm lam_eesm
  have hLk : ∀ k : Fin 2, 0 < L k := fun _ ↦ by dsimp only [L]; norm_num
  have hDet : IsUnit (d.tildeV hL * (d.tildeV hL)ᴴ).det := by
    rw [show d.tildeV hL = d.V by ext ⟨_, _⟩ _; simp [MimoChannelDecomposition.tildeV_def,
      MimoChannelDecomposition.V_def]]
    exact benchmarkChannelDecomposition_isUnit_det_V_mul_conjTranspose
  have hW'_eq : W' = benchmarkZFInv := benchmark_rightPseudoinv_eq
  have hCol00 : mimoColNormSq W' ⟨0, 0⟩ = 1 := by
    rw [hW'_eq]; simp [mimoColNormSq_def, benchmarkZFInv]
  have hCol01 : mimoColNormSq W' ⟨0, 1⟩ = 25 / 16 := by
    rw [hW'_eq]; simp [mimoColNormSq_def, benchmarkZFInv, Fin.sum_univ_four]; norm_num
  have hCol10 : mimoColNormSq W' ⟨1, 0⟩ = 25 / 16 := by
    rw [hW'_eq]; simp [mimoColNormSq_def, benchmarkZFInv, Fin.sum_univ_four]; norm_num
  have hCol11 : mimoColNormSq W' ⟨1, 1⟩ = 1 := by
    rw [hW'_eq]; simp [mimoColNormSq_def, benchmarkZFInv]
  have hColPos : ∀ i, 0 < mimoColNormSq W' i := by
    rintro ⟨k, l⟩
    fin_cases k <;> fin_cases l
    · change 0 < mimoColNormSq W' ⟨0, 0⟩; rw [hCol00]; norm_num
    · change 0 < mimoColNormSq W' ⟨0, 1⟩; rw [hCol01]; norm_num
    · change 0 < mimoColNormSq W' ⟨1, 0⟩; rw [hCol10]; norm_num
    · change 0 < mimoColNormSq W' ⟨1, 1⟩; rw [hCol11]; norm_num
  have hPeqPos : ∀ i, 0 < p_eq i := mimoEqualPowerAllocation_pos (by norm_num) hColPos
  have hPeqDiag : Matrix.blockDiagonal' P_blk = P_eq := by
    ext ⟨k₁, l₁⟩ ⟨k₂, l₂⟩; by_cases hk : k₁ = k₂
    · subst hk; by_cases hl : l₁ = l₂ <;> simp [hl, P_blk, P_eq, mimoPowerMatrix_def]
    · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hk]
      have hne : (⟨k₁, l₁⟩ : Σ k : Fin 2, Fin (L k)) ≠ ⟨k₂, l₂⟩ :=
        fun h ↦ hk (congrArg Sigma.fst h)
      exact (mimoPowerMatrix_apply_ne p_eq hne).symm
  have hDiagRZF : IsAsymptoticDiag (d.tildeV hL) W_rzf P_eq :=
    isAsymptoticDiag_mimoPrecodingRZF hDet P_eq
  have hDiagARZF : IsAsymptoticDiag (d.tildeV hL)
      (fun lam ↦ mimoPrecodingARZF (d.tildeV hL) (d.tildeS hL) (lam : ℂ) P_eq) P_eq :=
    isAsymptoticDiag_mimoPrecodingARZF hDet (d.tildeS hL) P_eq
  have hIRC : ∀ k : Fin 2, Tendsto (fun lam : ℝ ↦
      mimoDetectionIRC (d.user k).H (W_rzf lam) (mimoUserCols (W_rzf lam) k) (lam : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 ((d.user k).detectionConjugate (hL k) (P_blk k))) := fun k ↦ by
    refine d.tendsto_mimoDetectionIRC_detectionConjugate hL
      (hPeqDiag.symm ▸ hDiagRZF)
      (mimoPrecodingRZF_sub_mimoPrecodingZF_isBigO hDet P_eq) k
      (isUnit_det_mimoPowerMatrix (fun l ↦ hPeqPos ⟨k, l⟩))
      (mimoPowerMatrix_conjTranspose _) ?_
    refine d.isUnit_det_H_mul_cov_of_fullLayers hL (P := P_blk) ?_ k rfl
      (isUnit_det_mimoPowerMatrix (fun l ↦ hPeqPos ⟨k, l⟩))
    rw [mul_mimoPrecodingZF hDet P_eq]; exact hPeqDiag.symm
  have hRem2 : ∀ k : Fin 2,
      mimoDetectionIRC (d.user k).H W_zf (mimoUserCols W_zf k) 0 =
        (d.user k).detectionConjugate (hL k) (P_blk k) ∧
      mimoDetectionMMSE (mimoEffectiveChannel (d.user k).H (mimoUserCols W_zf k)) 0 =
        (d.user k).detectionConjugate (hL k) (P_blk k) := fun k ↦
    ⟨d.mimoDetectionIRC_zf_zero_eq_detectionConjugate_of_fullLayers hL P_blk hDet k rfl
      (isUnit_det_mimoPowerMatrix (fun l ↦ hPeqPos ⟨k, l⟩)),
     d.mimoDetectionMMSE_zf_zero_eq_detectionConjugate hL P_blk hDet k rfl
      (isUnit_det_mimoPowerMatrix (fun l ↦ hPeqPos ⟨k, l⟩))⟩
  have hPaltFeas : IsTotalPowerFeasible W' p_alt 100 := by
    rw [isTotalPowerFeasible_iff]
    refine ⟨fun ⟨k, l⟩ ↦ ?_, ?_⟩
    · fin_cases l <;> [exact mul_pos (by norm_num) (hPeqPos _);
        exact mul_pos (by norm_num) (hPeqPos _)]
    · rw [mimoTotalPower_def, Fintype.sum_sigma, Fin.sum_univ_two]
      have hU (k : Fin 2) : ∑ l : Fin 2, mimoColNormSq W' ⟨k, l⟩ * p_alt ⟨k, l⟩ = 50 := by
        rw [Fin.sum_univ_two]
        have h0 := hColPos ⟨k, 0⟩; have h1 := hColPos ⟨k, 1⟩
        simp only [p_alt, p_eq, mimoEqualPowerAllocation_def, Fintype.card_sigma,
          Fin.sum_univ_two]
        norm_num; field_simp [h0.ne', h1.ne']; ring
      rw [hU 0, hU 1]; norm_num
  have hPaltNe : p_alt ≠ p_eq := by
    intro hEq
    have h00 := congrFun hEq ⟨0, 0⟩
    simp only [p_alt, Fin.isValue, ↓reduceIte] at h00
    linarith [hPeqPos ⟨0, 0⟩]
  have hSE_opt := eventually_mimoSpectralEfficiency_lt_mimoEqualPowerAllocation d hL hLk hColPos
    (by norm_num) hPaltFeas hPaltNe (isAsymptoticDiag_iff _ _ _ |>.mp hDiagRZF)
    (isAsymptoticDiag_iff _ _ _ |>.mp
      (isAsymptoticDiag_mimoPrecodingRZF hDet (mimoPowerMatrix p_alt)))
  obtain ⟨p_kkt, lam_kkt, hKFeas, hKSol, hKInd, hKCard⟩ :=
    exists_isPAPCKKTSolution_linearIndependent_support W' 4 (by omega) (by norm_num) hColPos
  have hPAPC_SE : ∀ q, IsPerAntennaPowerFeasible W' q 4 → q ≠ p_kkt →
      ∀ᶠ lam : ℝ in 𝓝[>] (0 : ℝ),
        mimoSpectralEfficiency L (fun k ↦ mimoEffectiveSINRGeom Finset.univ (fun l ↦
          mimoSymbolSINR (mimoPrecodingRZF (d.tildeV hL) (lam : ℂ) (mimoPowerMatrix q))
            (d.user k).H ((d.user k).detectionConjugate (hL k)
              (mimoPowerMatrix (fun j ↦ q ⟨k, j⟩)) l) (lam * 4) ⟨k, l⟩)) <
        mimoSpectralEfficiency L (fun k ↦ mimoEffectiveSINRGeom Finset.univ (fun l ↦
          mimoSymbolSINR (mimoPrecodingRZF (d.tildeV hL) (lam : ℂ) (mimoPowerMatrix p_kkt))
            (d.user k).H ((d.user k).detectionConjugate (hL k)
              (mimoPowerMatrix (fun j ↦ p_kkt ⟨k, j⟩)) l) (lam * 4) ⟨k, l⟩)) :=
    fun q hq_feas hne ↦ eventually_mimoSpectralEfficiency_lt_of_isPAPCKKTSolution d hL hLk
      (by norm_num : (0 : ℝ) < 4) hKFeas hKSol hq_feas hne
      (isAsymptoticDiag_mimoPrecodingRZF hDet (mimoPowerMatrix p_kkt))
      (isAsymptoticDiag_mimoPrecodingRZF hDet (mimoPowerMatrix q))
  let W'_alg : Matrix (Fin 4) (Σ _k : Fin 2, Fin 2) ℂ :=
    Matrix.of fun t ⟨k, r⟩ ↦
      if t = 0 then (if (k, r) = (0, 0) then 2 else 1)
      else if t = 1 then (if (k, r) = (0, 1) then 3 else 1)
      else 1
  have hWi_alg : ∀ t l, W'_alg t l ≠ 0 := fun t ⟨k, r⟩ ↦ by
    dsimp only [W'_alg, Matrix.of_apply]; split_ifs <;> norm_num
  have hCol_alg : ∀ l, 0 < mimoColNormSq W'_alg l := fun l ↦ by
    rw [mimoColNormSq_def]
    exact Finset.sum_pos' (fun _ _ ↦ Complex.normSq_nonneg _)
      ⟨0, Finset.mem_univ 0, Complex.normSq_pos.mpr (hWi_alg 0 l)⟩
  let p₁ := papcEqualStart W'_alg 4 (by omega)
  obtain ⟨hP₁Feas, i₀, hP₁On⟩ :=
    papcEqualStart_isPerAntennaPowerFeasible W'_alg 4 (by omega) (by norm_num) hCol_alg
  have hCol_alg00 : mimoColNormSq W'_alg ⟨0, 0⟩ = 7 := by
    rw [mimoColNormSq_def, Fin.sum_univ_four]; simp [W'_alg]; norm_num
  have hCol_alg01 : mimoColNormSq W'_alg ⟨0, 1⟩ = 12 := by
    rw [mimoColNormSq_def, Fin.sum_univ_four]; simp [W'_alg]; norm_num
  have hCol_alg10 : mimoColNormSq W'_alg ⟨1, 0⟩ = 4 := by
    rw [mimoColNormSq_def, Fin.sum_univ_four]; simp [W'_alg]; norm_num
  have hCol_alg11 : mimoColNormSq W'_alg ⟨1, 1⟩ = 4 := by
    rw [mimoColNormSq_def, Fin.sum_univ_four]; simp [W'_alg]; norm_num
  have hRawAnt : ∀ t : Fin 4,
      mimoAntennaPower W'_alg (papcRawStart W'_alg 4) t =
        if t = 0 then 97 / 336 else if t = 1 then 39 / 112 else 61 / 336 := by
    intro t
    rw [mimoAntennaPower_def, Fintype.sum_sigma]
    simp_rw [Fin.sum_univ_two, papcRawStart_def, Fintype.card_sigma, Fin.sum_univ_two,
      Fintype.card_fin, Nat.cast_ofNat]
    rw [hCol_alg00, hCol_alg01, hCol_alg10, hCol_alg11]
    fin_cases t <;> simp [W'_alg] <;> norm_num
  have hSup_eq : Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      (fun t ↦ mimoAntennaPower W'_alg (papcRawStart W'_alg 4) t) = 39 / 112 := by
    refine le_antisymm (Finset.sup'_le _ _ fun t _ ↦ ?_) ?_
    · rw [hRawAnt t]; fin_cases t <;> norm_num
    · have := Finset.le_sup' (f := fun t ↦
        mimoAntennaPower W'_alg (papcRawStart W'_alg 4) t) (Finset.mem_univ (1 : Fin 4))
      rwa [hRawAnt 1] at this
  have hAnt_eq : ∀ t : Fin 4, mimoAntennaPower W'_alg p₁ t =
      (112 / 39 : ℝ) * mimoAntennaPower W'_alg (papcRawStart W'_alg 4) t := by
    intro t
    rw [mimoAntennaPower_def]
    simp_rw [p₁, papcEqualStart_def, hSup_eq]
    rw [mimoAntennaPower_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    norm_num; ring
  have hi₀_eq : i₀ = 1 := by
    have hP₁On' := hP₁On
    rw [hAnt_eq i₀, hRawAnt i₀] at hP₁On'
    fin_cases i₀ <;> first | rfl | norm_num at hP₁On'
  have hStrictOther : ∀ t : Fin 4, t ≠ i₀ → mimoAntennaPower W'_alg p₁ t < 4 / (4 : ℝ) := by
    intro t hne
    rw [hAnt_eq t, hRawAnt t]
    fin_cases t <;> [norm_num; exact absurd hi₀_eq.symm hne; norm_num; norm_num]
  have hNeHyp : papcHyperplaneOpt W'_alg 4 i₀ ≠ p₁ := by
    intro hEq
    have h0 := congrFun hEq ⟨0, 0⟩
    rw [hi₀_eq, papcHyperplaneOpt_def] at h0
    dsimp only [p₁] at h0
    rw [papcEqualStart_def, hSup_eq, papcRawStart_def, hCol_alg00] at h0
    simp only [W'_alg, Matrix.of_apply, Fintype.card_sigma, Fin.sum_univ_two,
      Fintype.card_fin] at h0
    norm_num at h0
  obtain ⟨hAlg1_feas, _⟩ :=
    papcIntersectionAlg1_feasible_and_improves W'_alg 4 (by omega) (by norm_num) i₀
      (hWi_alg i₀) hP₁Feas hP₁On
  have hAlg1_strict :=
    papcIntersectionAlg1_strict_improves W'_alg 4 (by omega) (by norm_num) i₀
      (hWi_alg i₀) hP₁Feas hP₁On hStrictOther hNeHyp
  have hgNorm : ∀ i, 0 < gNormSq i := fun ⟨k, l⟩ ↦ by
    dsimp only [gNormSq]
    rw [(d.user k).mimoVecNormSq_conjugateBase_row (hL k) l]
    exact one_div_pos.mpr (sq_pos_of_pos ((d.user k).s_pos _))
  have hAlg2_feas := (eesmIntersectionAlg2_isPerAntennaPowerFeasible W'_alg 4 beta 1 gNormSq p₁ i₀
    hLk (by norm_num) hgNorm (hWi_alg i₀) hP₁Feas hP₁On).1
  have hg0 : ∀ k : Fin 2, gNormSq ⟨k, 0⟩ = 1 / 4 := fun k ↦ by
    dsimp only [gNormSq]
    rw [(d.user k).mimoVecNormSq_conjugateBase_row (hL k) 0]
    fin_cases k <;> simp [d, benchmarkSingularValues_def] <;> norm_num
  have hg1 : ∀ k : Fin 2, gNormSq ⟨k, 1⟩ = 1 := fun k ↦ by
    dsimp only [gNormSq]
    rw [(d.user k).mimoVecNormSq_conjugateBase_row (hL k) 1]
    fin_cases k <;> simp [d, benchmarkSingularValues_def] <;> norm_num
  have hgwBounds : ∀ i, (1 / 4 : ℝ) ≤ gNormSq i * mimoColNormSq W' i ∧
      gNormSq i * mimoColNormSq W' i ≤ 2 := by
    rintro ⟨k, l⟩
    fin_cases k <;> fin_cases l
    · change 1 / 4 ≤ gNormSq ⟨0, 0⟩ * mimoColNormSq W' ⟨0, 0⟩ ∧
        gNormSq ⟨0, 0⟩ * mimoColNormSq W' ⟨0, 0⟩ ≤ 2
      rw [hg0 0, hCol00]; constructor <;> norm_num
    · change 1 / 4 ≤ gNormSq ⟨0, 1⟩ * mimoColNormSq W' ⟨0, 1⟩ ∧
        gNormSq ⟨0, 1⟩ * mimoColNormSq W' ⟨0, 1⟩ ≤ 2
      rw [hg1 0, hCol01]; constructor <;> norm_num
    · change 1 / 4 ≤ gNormSq ⟨1, 0⟩ * mimoColNormSq W' ⟨1, 0⟩ ∧
        gNormSq ⟨1, 0⟩ * mimoColNormSq W' ⟨1, 0⟩ ≤ 2
      rw [hg0 1, hCol10]; constructor <;> norm_num
    · change 1 / 4 ≤ gNormSq ⟨1, 1⟩ * mimoColNormSq W' ⟨1, 1⟩ ∧
        gNormSq ⟨1, 1⟩ * mimoColNormSq W' ⟨1, 1⟩ ≤ 2
      rw [hg1 1, hCol11]; constructor <;> norm_num
  have hAvgBounds : ∀ k : Fin 2, (1 / 2 : ℝ) ≤
      (1 / (L k : ℝ)) * ∑ v : Fin (L k), gNormSq ⟨k, v⟩ * mimoColNormSq W' ⟨k, v⟩ ∧
      (1 / (L k : ℝ)) * ∑ v : Fin (L k), gNormSq ⟨k, v⟩ * mimoColNormSq W' ⟨k, v⟩ ≤ 1 := by
    intro k; fin_cases k
    · change (1 / 2 : ℝ) ≤
        (1 / (L 0 : ℝ)) * ∑ v : Fin (L 0), gNormSq ⟨0, v⟩ * mimoColNormSq W' ⟨0, v⟩ ∧
        (1 / (L 0 : ℝ)) * ∑ v : Fin (L 0), gNormSq ⟨0, v⟩ * mimoColNormSq W' ⟨0, v⟩ ≤ 1
      rw [Fin.sum_univ_two, hg0 0, hg1 0, hCol00, hCol01]
      simp only [L, Nat.cast_ofNat]; constructor <;> norm_num
    · change (1 / 2 : ℝ) ≤
        (1 / (L 1 : ℝ)) * ∑ v : Fin (L 1), gNormSq ⟨1, v⟩ * mimoColNormSq W' ⟨1, v⟩ ∧
        (1 / (L 1 : ℝ)) * ∑ v : Fin (L 1), gNormSq ⟨1, v⟩ * mimoColNormSq W' ⟨1, v⟩ ≤ 1
      rw [Fin.sum_univ_two, hg0 1, hg1 1, hCol10, hCol11]
      simp only [L, Nat.cast_ofNat]; constructor <;> norm_num
  have hLog2lt1 : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    linarith [Real.exp_one_gt_d9]
  have hShiftBounds : ∀ i, (-1 : ℝ) < eesmWeightShift beta gNormSq (mimoColNormSq W') i ∧
      eesmWeightShift beta gNormSq (mimoColNormSq W') i < 3 := by
    intro i
    obtain ⟨hgw_lo, hgw_hi⟩ := hgwBounds i
    obtain ⟨havg_lo, havg_hi⟩ := hAvgBounds i.1
    let avg := (1 / (L i.1 : ℝ)) * ∑ v : Fin (L i.1), gNormSq ⟨i.1, v⟩ * mimoColNormSq W' ⟨i.1, v⟩
    have havg_lo' : (1 / 2 : ℝ) ≤ avg := havg_lo
    have havg_hi' : avg ≤ 1 := havg_hi
    have hr_lo : (1 / 4 : ℝ) ≤ (gNormSq i * mimoColNormSq W' i) / avg := by
      rw [le_div_iff₀ (by linarith [havg_lo'])]; nlinarith [havg_hi', hgw_lo]
    have hr_hi : (gNormSq i * mimoColNormSq W' i) / avg ≤ 4 := by
      rw [div_le_iff₀ (by linarith [havg_lo'])]; nlinarith [havg_lo', hgw_hi]
    have hLog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have hLogLo : -2 < Real.log ((gNormSq i * mimoColNormSq W' i) / avg) := by
      have h1 : Real.log (1 / 4 : ℝ) ≤ Real.log ((gNormSq i * mimoColNormSq W' i) / avg) :=
        Real.log_le_log (by norm_num) hr_lo
      rw [one_div, Real.log_inv, hLog4] at h1; linarith
    have hLogHi : Real.log ((gNormSq i * mimoColNormSq W' i) / avg) < 2 := by
      have h1 : Real.log ((gNormSq i * mimoColNormSq W' i) / avg) ≤ Real.log 4 :=
        Real.log_le_log (div_pos (by linarith) (by linarith [havg_lo'])) hr_hi
      rw [hLog4] at h1; linarith
    rw [eesmWeightShift_def]; simp only [beta, one_mul]
    change -1 < Real.log (gNormSq i * mimoColNormSq W' i / avg) + 1 ∧
      Real.log (gNormSq i * mimoColNormSq W' i / avg) + 1 < 3
    exact ⟨by linarith [hLogLo], by linarith [hLogHi]⟩
  have hSumLow : -8 ≤ ∑ v : Σ k : Fin 2, Fin (L k),
      gNormSq v * mimoColNormSq W' v * eesmWeightShift beta gNormSq (mimoColNormSq W') v := by
    have hEach : ∀ v, -2 ≤ gNormSq v * mimoColNormSq W' v *
        eesmWeightShift beta gNormSq (mimoColNormSq W') v := fun v ↦ by
      have ⟨_, hgw_hi⟩ := hgwBounds v
      have ⟨hs_lo, _⟩ := hShiftBounds v
      nlinarith [mul_pos (hgNorm v) (hColPos v)]
    have hCard : (-8 : ℝ) = ∑ _v : Σ k : Fin 2, Fin (L k), (-2 : ℝ) := by
      simp [L]; norm_num
    rw [hCard]
    exact Finset.sum_le_sum fun v _ ↦ hEach v
  have hP_eesm_pos : ∀ i, 0 < p_eesm i := fun i ↦ by
    dsimp only [p_eesm]
    rw [eesmClosedFormPower_def, Fintype.card_sigma,
      show ∑ k : Fin 2, Fintype.card (Fin (L k)) = 4 by simp [L]]
    simp only [L, one_mul, one_div]
    obtain ⟨havg_lo, havg_hi⟩ := hAvgBounds i.1
    simp only [L, Nat.cast_ofNat, one_div] at havg_lo havg_hi
    have hs_hi := (hShiftBounds i).2
    have hNum : (23 : ℝ) ≤ 100 / (4 : ℝ) + (4 : ℝ)⁻¹ *
        ∑ v, gNormSq v * mimoColNormSq W' v *
          eesmWeightShift beta gNormSq (mimoColNormSq W') v := by
      linarith
    have hFrac : (23 : ℝ) ≤ (100 / (4 : ℝ) + (4 : ℝ)⁻¹ *
        ∑ v, gNormSq v * mimoColNormSq W' v * eesmWeightShift beta gNormSq (mimoColNormSq W') v) /
        ((2 : ℝ)⁻¹ * ∑ v : Fin 2, gNormSq ⟨i.1, v⟩ * mimoColNormSq W' ⟨i.1, v⟩) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    have hPosFactor : 0 < (100 / (4 : ℝ) + (4 : ℝ)⁻¹ *
        ∑ v, gNormSq v * mimoColNormSq W' v * eesmWeightShift beta gNormSq (mimoColNormSq W') v) /
        ((2 : ℝ)⁻¹ * ∑ v : Fin 2, gNormSq ⟨i.1, v⟩ * mimoColNormSq W' ⟨i.1, v⟩) -
        eesmWeightShift beta gNormSq (mimoColNormSq W') i := by
      linarith
    exact mul_pos (hgNorm i) (by convert hPosFactor using 1)
  have hLam_pos : 0 < lam_eesm := by
    dsimp only [lam_eesm]
    rw [inv_pos, eesmInvLagrangeMult_def, Fintype.card_sigma, Fin.sum_univ_two]
    simp only [L, Fintype.card_fin, one_mul, one_div]
    norm_num
    linarith
  have hEESM_kkt : IsEESMTPCKKT W' 100 beta 1 gNormSq p_eesm lam_eesm :=
    (isEESMTPCKKT_iff_closedForm W' 100 beta 1 gNormSq p_eesm lam_eesm hLk
      (fun _ ↦ by norm_num) (by norm_num) hgNorm hColPos hP_eesm_pos).mpr
      ⟨rfl, rfl, hLam_pos⟩
  have hSinrPos : ∀ l ∈ (Finset.univ : Finset (Fin 2)),
      0 < p_eq ⟨0, l⟩ * ((d.user 0).s l) ^ 2 := fun l _ ↦
    mul_pos (hPeqPos ⟨0, l⟩) (sq_pos_of_pos ((d.user 0).s_pos l))
  exact ⟨⟨benchmarkChannelDecomposition_C_ne_zero, d.channel_eq_mainDecomposition⟩,
    ⟨hDiagRZF, hDiagARZF⟩, hIRC, hRem2, hSE_opt,
    ⟨p_kkt, lam_kkt, hKFeas, hKSol, hKInd, by simpa [L] using hKCard, hPAPC_SE⟩,
    ⟨W'_alg, p₁, i₀, hWi_alg, hP₁Feas, hP₁On, hAlg1_feas, hAlg1_strict⟩,
    ⟨hP_eesm_pos, hEESM_kkt⟩,
    ⟨W'_alg, p₁, i₀, hWi_alg, hP₁Feas, hP₁On, hAlg2_feas⟩,
    fun n ↦ mcsBetaIterate_mem_Icc mcsBetaTable1 Finset.univ_nonempty hSinrPos n⟩

end Papers.arxiv_2201_08068
