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
public import Papers.arxiv_2210_16802.EfficientAlgo
public import Papers.arxiv_2210_16802.GaussianTilting
public import Papers.arxiv_2210_16802.LeastFavorable
public import Papers.arxiv_2210_16802.LeastFavorableEval
public import Papers.arxiv_2210_16802.MinimaxSmoother
public import Papers.arxiv_2210_16802.Model
public import Papers.arxiv_2210_16802.RiskSensitivity
public import Papers.arxiv_2210_16802.VariationalBridge

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Source Discrepancy Counterexamples and Benchmark State-Space Models

This module provides:
1. Formal counterexamples certifying the two compiled display discrepancies in Shenglun Yi and
   Mattia Zorzi, *Robust fixed-lag smoothing under model perturbations* (`arXiv:2210.16802v1`):
   - **Proposition 1 (`Final-FI-D-21-01970.tex:623-628`)**: on the verified Section 7 model
     `sysIdModel (1/10) (9/10)` with lag `L = 2 > 1` and Riccati covariance
     `P = nominalRiccatiCov M 2 (sysIdInitCov 2)` (whose `(2, 2)` block is `I_2`), the literal
     formula using `(P_{t+1}^{L,L} - θ_t I)⁻¹` gives `-2 < 0` at `θ = 1/2`, whereas the true
     divergence `γ(P, θ) = γ̄_repaired(I_2, 1/2) = 1 - log 2 > 0`.
   - **Remark 1 (`Final-FI-D-21-01970.tex:592-593`)**: the literal stacked-input vector
     `w_t = [u_tᵀ, u_{t-1}ᵀ, …, u_{t-L+1}ᵀ]ᵀ` double-counts past inputs already absorbed in the
     shifted blocks of `ξ_t`, whereas the repaired vector `augInput u_t = [u_tᵀ, 0, …, 0]ᵀ`
     matches the exact augmented state evolution.
2. Concrete verified `StateSpaceModel` instantiations for the paper's two numerical benchmarks:
   - **Section 6 (`Final-FI-D-21-01970.tex:879-903`)**: the 4-state, 2-output
     second-order Singer maneuvering target-tracking model (`singerModel`, `singerInitCov`).
   - **Section 7 (`Final-FI-D-21-01970.tex:1031-1047`)**: the 2-state, 1-output
     parameter-estimation state-space model (`sysIdModel`, `sysIdInitCov`).
3. Joint non-vacuity theorems instantiating Theorem 3, Corollary 1, Lemma 1, Algorithm 2
   (open-loop and closed-loop `*WithTol`) equivalence, Algorithm 3 backward well-posedness,
   finite-horizon Gaussian error/noise laws, and Section 7 REM noise covariance positive
   definiteness on both benchmark models.

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2210_16802.sysIdModel`, `Papers.arxiv_2210_16802.sysIdInitCov`,
  `Papers.arxiv_2210_16802.posDef_sysIdInitCov`: verified Section 7 system-identification
  `StateSpaceModel 2 1` (`α₁, α₂ ∈ ℝ`) and positive definite initial covariance.
* `Papers.arxiv_2210_16802.proposition1_literal_counterexample`: concrete counterexample
  (`n = 2, L = 2 > 1`, `P = nominalRiccatiCov (sysIdModel (1/10) (9/10)) 2 (sysIdInitCov 2)`,
  `θ = 1/2`) showing `gammaBarLiteral ≠ gammaDiv` while
  `gammaBarRepaired = gammaDiv = 1 - log 2 > 0`.
* `Papers.arxiv_2210_16802.remark1_literal_counterexample`: concrete counterexample on
  `sysIdModel (1/10) (9/10)` (`L = 2`) showing literal Remark 1 double-counts `u_{t-1}` while
  repaired `augInput` is exact.
* `Papers.arxiv_2210_16802.singerModel`, `Papers.arxiv_2210_16802.singerQ`,
  `Papers.arxiv_2210_16802.singerB_mul_transpose`, `Papers.arxiv_2210_16802.singerInitCov`,
  `Papers.arxiv_2210_16802.posDef_singerInitCov`: verified Section 6 Singer target-tracking
  `StateSpaceModel 4 2` with exact process covariance `B Bᵀ = Q` and `D Dᵀ = I_2`.
* `Papers.arxiv_2210_16802.singer_nonvacuity`,
  `Papers.arxiv_2210_16802.singer_closedLoop_and_rem_nonvacuity`,
  `Papers.arxiv_2210_16802.sysId_nonvacuity`,
  `Papers.arxiv_2210_16802.sysId_closedLoop_and_rem_nonvacuity`:
  joint non-vacuity instantiations of Theorem 3, Corollary 1, Algorithm 2 (open-loop and
  closed-loop `*WithTol`) equivalence, Algorithm 3 well-posedness, finite-horizon Gaussian
  trajectory laws, and Section 7 REM noise covariance positive definiteness on the paper's
  benchmark models.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Matrix
open scoped MatrixOrder ENNReal RealInnerProductSpace

namespace Papers.arxiv_2210_16802

private lemma rank_eq_of_mul_eq_one {n k : ℕ} {A : Matrix (Fin n) (Fin k) ℝ}
    (R : Matrix (Fin k) (Fin n) ℝ) (hAR : A * R = 1) : A.rank = n := by
  have hsurj : Function.Surjective (Matrix.mulVecLin A) := by
    intro y
    refine ⟨R *ᵥ y, ?_⟩
    change A *ᵥ (R *ᵥ y) = y
    rw [Matrix.mulVec_mulVec, hAR, Matrix.one_mulVec]
  rw [Matrix.rank, LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi_fintype]
  simp

private lemma inv_smul_one_real {ι : Type*} [Fintype ι] [DecidableEq ι] {a : ℝ} (ha : a ≠ 0) :
    (a • (1 : Matrix ι ι ℝ))⁻¹ = a⁻¹ • (1 : Matrix ι ι ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ ha, one_smul]

private lemma sum_fin_three {α : Type*} [AddCommMonoid α] (f : Fin (1 + 2) → α) :
    ∑ k : Fin (1 + 2), f k = f 0 + f 1 + f 2 := by
  simpa [add_assoc] using Fin.sum_univ_three (f := (f : Fin 3 → α))

private lemma sum_fin_six {α : Type*} [AddCommMonoid α] (f : Fin (2 + 4) → α) :
    ∑ k : Fin (2 + 4), f k = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  simpa [add_assoc] using Fin.sum_univ_six (f := (f : Fin 6 → α))

/-! ### 1. Section 7 System-Identification Model (`n = 2, m = 1`) -/

/-- State matrix `A(α)` of the Section 7 system-identification example
(`Final-FI-D-21-01970.tex:1032-1035`): `[[α₁, 1], [0, α₂]]`. -/
def sysIdA (α₁ α₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![α₁, 1], ![0, α₂]]

/-- Process-noise matrix `B` of the Section 7 system-identification example
(`Final-FI-D-21-01970.tex:1035-1038`): `[[0.01, 0, 0], [0, 0.45, 0]]`. -/
noncomputable def sysIdB : Matrix (Fin 2) (Fin (1 + 2)) ℝ :=
  ![![1 / 100, 0, 0], ![0, 9 / 20, 0]]

/-- Observation matrix `C` of the Section 7 system-identification example
(`Final-FI-D-21-01970.tex:1039-1041`): `[1, -1]`. -/
def sysIdC : Matrix (Fin 1) (Fin 2) ℝ :=
  ![![1, -1]]

/-- Measurement-noise matrix `D` of the Section 7 system-identification example
(`Final-FI-D-21-01970.tex:1041-1043`): `[0, 0, 0.01]`. -/
noncomputable def sysIdD : Matrix (Fin 1) (Fin (1 + 2)) ℝ :=
  ![![0, 0, 1 / 100]]

/-- Verified `StateSpaceModel 2 1` for Section 7 at arbitrary parameters
`(α₁, α₂)` (with the paper's true parameter `α★ = (0.1, 0.9)`). -/
noncomputable def sysIdModel (α₁ α₂ : ℝ) : StateSpaceModel 2 1 where
  A := sysIdA α₁ α₂
  B := sysIdB
  C := sysIdC
  D := sysIdD
  mul_transpose_eq_zero := by
    ext i j
    rw [Matrix.mul_apply, sum_fin_three]
    simp only [Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;>
      simp [sysIdB, sysIdD]
  rank_B := by
    let R : Matrix (Fin (1 + 2)) (Fin 2) ℝ :=
      Matrix.of ![![100, 0], ![0, 20 / 9], ![0, 0]]
    refine rank_eq_of_mul_eq_one R ?_
    ext i j
    rw [Matrix.mul_apply, sum_fin_three]
    fin_cases i <;> fin_cases j <;>
      simp [sysIdB, R]
  rank_D := by
    let R : Matrix (Fin (1 + 2)) (Fin 1) ℝ := Matrix.of ![![0], ![0], ![100]]
    refine rank_eq_of_mul_eq_one R ?_
    ext i j
    rw [Matrix.mul_apply, sum_fin_three]
    fin_cases i; fin_cases j;
      simp [sysIdD, R]

/-- Block-diagonal initial covariance for Section 7 (`Final-FI-D-21-01970.tex:1047`):
`V_0 = 0.0001 I_2` in the `(0, 0)` block and `I_2` in the arbitrary lower blocks
(`Final-FI-D-21-01970.tex:211-212`). -/
noncomputable def sysIdInitCov (L : ℕ) : Matrix (AugIdx L 2) (AugIdx L 2) ℝ :=
  initBlockDiagCov fun j ↦
    if j = 0 then (1 / 10000 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) else 1

/-- Positive definiteness of `sysIdInitCov L` for every lag `L`. -/
theorem posDef_sysIdInitCov (L : ℕ) : (sysIdInitCov L).PosDef := by
  refine posDef_initBlockDiagCov fun j ↦ ?_
  by_cases hj : j = 0
  · subst hj; simpa using Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 1 / 10000)
  · simp [hj, Matrix.PosDef.one]

/-! ### 2. Discrepancy 1 Counterexample: Literal Prop 1 (`Final-FI-D-21-01970.tex:623-628`) -/

/-- **Counterexample to the literal display of Proposition 1 (`Final-FI-D-21-01970.tex:623-628`)**:
on the verified Section 7 model `M = sysIdModel (1/10) (9/10)` (`n = 2, m = 1`) at lag `L = 2 > 1`
with block-diagonal initial covariance `V₀ = sysIdInitCov 2` and nominal Riccati covariance
`P = nominalRiccatiCov M 2 V₀ > 0` (whose `(2, 2)` block satisfies `Q = P^{2,2} = I_2`), at
`θ = 1 / 2`:
- `0 < θ` and `θ < (maxEigBlock P hP)⁻¹` (strictly inside the admissible spectral domain);
- the exact divergence equals `γ(P, 1/2) = γ̄_repaired(I_2, 1/2) = 1 - log 2 > 0`;
- the literal formula using `(P^{L,L} - θ I)⁻¹` evaluates to `γ̄_literal(I_2, 1/2) = -2 < 0`
  (with `det(I_2 - I_2 (I_2 - (1/2) I_2)⁻¹) = det(-I_2) = 1 > 0`, avoiding any totalized `log`
  branch), so `γ̄_literal(P^{L,L}, θ) ≠ γ(P, θ)`. -/
theorem proposition1_literal_counterexample :
    let M := sysIdModel (1 / 10) (9 / 10)
    let V₀ := sysIdInitCov 2
    let P : Matrix (AugIdx 2 2) (AugIdx 2 2) ℝ := nominalRiccatiCov M 2 V₀
    let Q : Matrix (Fin 2) (Fin 2) ℝ := blockOf P (Fin.last 2) (Fin.last 2)
    let θ : ℝ := 2⁻¹
    ∃ hP : P.PosDef,
      0 < θ ∧
      θ < (maxEigBlock P hP)⁻¹ ∧
      Q = 1 ∧
      gammaDiv P θ = 1 - Real.log 2 ∧
      gammaBarRepaired Q θ = 1 - Real.log 2 ∧
      0 < gammaDiv P θ ∧
      gammaBarLiteral Q θ = -2 ∧
      gammaBarLiteral Q θ ≠ gammaDiv P θ := by
  intro M V₀ P Q θ
  have hV₀ : V₀.PosDef := posDef_sysIdInitCov 2
  have hP : P.PosDef := posDef_nominalRiccatiCov M 2 hV₀
  have hQ : Q = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    have hlast : (Fin.last 2 : Fin 3) = (1 : Fin 2).succ := by decide
    have hV11 : blockOf V₀ (1 : Fin 2).castSucc (1 : Fin 2).castSucc = 1 := by
      simp [V₀, sysIdInitCov]
    have hV10 : blockOf V₀ (1 : Fin 2).castSucc 0 = 0 := by
      simp [V₀, sysIdInitCov]
    change blockOf (nominalRiccatiCov M 2 V₀) (Fin.last 2) (Fin.last 2) = 1
    rw [hlast, blockOf_nominalRiccatiCov_succ_succ, blockOf_posteriorCov M 2 hV₀.posSemidef,
      hV11, hV10, Matrix.zero_mul, Matrix.zero_mul, sub_zero]
  have hθ_pos : (0 : ℝ) < θ := by norm_num [θ]
  have hmax : maxEigBlock P hP = 1 := by
    have hHerm := (posDef_augH_mul_mul_transpose hP).isHermitian
    obtain ⟨i, hi⟩ := hHerm.isGreatest_range_eigenvalues_maxEigenvalue.1
    set v : Fin 2 → ℝ := (hHerm.eigenvectorBasis i).ofLp
    have hv_ne : v ≠ 0 := by
      intro h0
      have h1 : ‖hHerm.eigenvectorBasis i‖ = 1 := hHerm.eigenvectorBasis.orthonormal.1 i
      have h2 : hHerm.eigenvectorBasis i = 0 := by ext k; exact congr_fun h0 k
      rw [h2, norm_zero] at h1
      norm_num at h1
    have hmul : (augH 2 2 * P * (augH 2 2)ᵀ) *ᵥ v = maxEigBlock P hP • v := by
      rw [maxEigBlock_def, ← hi]
      exact hHerm.mulVec_eigenvectorBasis i
    rw [augH_mul_mul_transpose P] at hmul
    change Q *ᵥ v = maxEigBlock P hP • v at hmul
    rw [hQ, Matrix.one_mulVec] at hmul
    have hsub : (1 - maxEigBlock P hP) • v = 0 := by
      rw [sub_smul, one_smul, sub_eq_zero]
      exact hmul
    rcases smul_eq_zero.mp hsub with hzero | hzero
    · linarith
    · exact absurd hzero hv_ne
  have hθ_lt : θ < (maxEigBlock P hP)⁻¹ := by
    rw [hmax]
    norm_num [θ]
  have hrep : gammaBarRepaired Q θ = 1 - Real.log 2 := by
    rw [hQ, gammaBarRepaired_def]
    have hsub : (1 : Matrix (Fin 2) (Fin 2) ℝ) - θ⁻¹ • 1 = (-1 : ℝ) • 1 := by
      dsimp only [θ]
      ext i j
      by_cases h : i = j
      · subst h; simp; norm_num
      · simp [h]
    have hinv : ((1 : Matrix (Fin 2) (Fin 2) ℝ) - θ⁻¹ • 1)⁻¹ = (-1 : ℝ) • 1 := by
      rw [hsub, inv_smul_one_real (by norm_num)]
      norm_num
    have h1sub : (1 : Matrix (Fin 2) (Fin 2) ℝ) - 1 * ((-1 : ℝ) • 1) = (2 : ℝ) • 1 := by
      ext i j
      by_cases h : i = j
      · subst h; simp; norm_num
      · simp [h]
    rw [hinv, h1sub, Matrix.one_mul, Matrix.trace_smul, Matrix.trace_one, Matrix.det_smul,
      Matrix.det_one, Fintype.card_fin]
    have hlog : Real.log ((2 : ℝ) ^ 2 * 1) = 2 * Real.log 2 := by
      rw [mul_one, Real.log_pow]
      norm_num
    rw [hlog]
    simp only [smul_eq_mul]
    norm_num
    ring
  have hgam : gammaDiv P θ = 1 - Real.log 2 := by
    rw [(proposition1_iff hP hθ_pos hθ_lt (1 - Real.log 2)).mpr hrep]
  have hgam_pos : 0 < gammaDiv P θ := by
    rw [hgam]
    have hlt : Real.log 2 < 1 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      linarith [Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)]
    linarith
  have hlit : gammaBarLiteral Q θ = -2 := by
    rw [hQ, gammaBarLiteral_def]
    have hsub : (1 : Matrix (Fin 2) (Fin 2) ℝ) - θ • 1 = (2⁻¹ : ℝ) • 1 := by
      dsimp only [θ]
      ext i j
      by_cases h : i = j
      · subst h; simp; norm_num
      · simp [h]
    have hinv : ((1 : Matrix (Fin 2) (Fin 2) ℝ) - θ • 1)⁻¹ = (2 : ℝ) • 1 := by
      rw [hsub, inv_smul_one_real (by norm_num)]
      norm_num
    have h1sub : (1 : Matrix (Fin 2) (Fin 2) ℝ) - 1 * ((2 : ℝ) • 1) = (-1 : ℝ) • 1 := by
      ext i j
      by_cases h : i = j
      · subst h; simp; norm_num
      · simp [h]
    rw [hinv, h1sub, Matrix.one_mul, Matrix.trace_smul, Matrix.trace_one, Matrix.det_smul,
      Matrix.det_one, Fintype.card_fin]
    have hdet : ((-1 : ℝ) ^ 2 * 1 : ℝ) = 1 := by norm_num
    rw [hdet, Real.log_one]
    simp only [smul_eq_mul]
    norm_num
  have hne : gammaBarLiteral Q θ ≠ gammaDiv P θ := by linarith
  exact ⟨hP, hθ_pos, hθ_lt, hQ, hgam, hrep, hgam_pos, hlit, hne⟩

/-! ### 3. Discrepancy 2 Counterexample: Literal Remark 1 (`Final-FI-D-21-01970.tex:592-593`) -/

/-- **Counterexample to the literal display of Remark 1 (`Final-FI-D-21-01970.tex:592-593`)**:
on the verified Section 7 model `sysIdModel (1/10) (9/10)` with lag `L = 2`, starting from
`x_0 = 0`, zero noise `v_0 = v_1 = 0`, and deterministic inputs `u_0 = [1, 0]ᵀ`, `u_1 = [0, 0]ᵀ`:
- The true augmented states are `ξ_1 = [x_1, x_0, 0]ᵀ` with `x_1 = [1, 0]ᵀ`, and
  `ξ_2 = [A x_1, x_1, x_0]ᵀ`.
- The repaired update `Ã ξ_1 + B̃ v_1 + augInput u_1` equals `ξ_2` identically.
- Adding the literal Remark 1 stacked input `w_1 = literalRemark1Input ![u_1, u_0]` gives block `1`
  equal to `x_1 + u_0 = [2, 0]ᵀ ≠ [1, 0]ᵀ = blockVec ξ_2 1`, double-counting `u_0`. -/
theorem remark1_literal_counterexample :
    let M := sysIdModel (1 / 10) (9 / 10)
    let u₀ : Fin 2 → ℝ := ![1, 0]
    let u₁ : Fin 2 → ℝ := ![0, 0]
    let x₁ : Fin 2 → ℝ := u₀
    let x₂ : Fin 2 → ℝ := M.A *ᵥ x₁ + u₁
    let ξ₁ : AugIdx 2 2 → ℝ := fun p ↦ if p.1 = 0 then x₁ p.2 else 0
    let ξ₂ : AugIdx 2 2 → ℝ :=
      fun p ↦ if p.1 = 0 then x₂ p.2 else if p.1 = 1 then x₁ p.2 else 0
    ξ₂ = augA 2 M.A *ᵥ ξ₁ + augB 2 M.B *ᵥ 0 + augInput u₁ ∧
      augA 2 M.A *ᵥ ξ₁ + augB 2 M.B *ᵥ 0 + literalRemark1Input ![u₁, u₀] ≠ ξ₂ := by
  intro M u₀ u₁ x₁ x₂ ξ₁ ξ₂
  have hξ₁0 : blockVec ξ₁ 0 = x₁ := by
    funext i; rw [blockVec_apply]; simp [ξ₁]
  have hrep : ξ₂ = augA 2 M.A *ᵥ ξ₁ + augB 2 M.B *ᵥ 0 + augInput u₁ := by
    refine augState_with_input_step M 2 ξ₁ ξ₂ 0 u₁ ?_ ?_
    · funext i
      rw [blockVec_apply, hξ₁0]
      simp [ξ₂, x₂]
    · intro j
      fin_cases j <;>
        · funext i
          rw [blockVec_apply, blockVec_apply]
          simp [ξ₂, ξ₁]
  refine ⟨hrep, fun hlit ↦ ?_⟩
  have h1 := congr_fun hlit (1, 0)
  have hrep1 := congr_fun hrep (1, 0)
  have hu1 : augInput (L := 2) u₁ (1, 0) = 0 := by
    have := congr_fun (blockVec_augInput_succ (L := 2) u₁ 0) 0
    simpa [blockVec_apply] using this
  have hw1 : literalRemark1Input (L := 2) ![u₁, u₀] (1, 0) = 1 := by
    have := congr_fun (blockVec_literalRemark1Input_castSucc (L := 2) ![u₁, u₀] 1) 0
    simpa [blockVec_apply, u₀] using this
  simp only [Pi.add_apply] at h1 hrep1
  rw [hu1, add_zero] at hrep1
  rw [hw1] at h1
  linarith

/-! ### 4. Section 6 Second-Order Singer Target-Tracking Model (`n = 4, m = 2`) -/

/-- State transition matrix `A` of the Section 6 Singer maneuvering target-tracking model
(`Final-FI-D-21-01970.tex:881-889`) with sampling period `T = 0.01`. -/
noncomputable def singerA : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![1, 1 / 100, 0, 0],
    ![0, 1, 0, 0],
    ![0, 0, 1, 1 / 100],
    ![0, 0, 0, 1]]

/-- Process-noise covariance `Q = 2 α σ_m² diag(Q_2, Q_2)` of the Section 6 Singer model
(`Final-FI-D-21-01970.tex:890-899`) with `T = 0.01`, `α = 2`, `σ_m² = 5` (`2 α σ_m² = 20`). -/
noncomputable def singerQ : Matrix (Fin 4) (Fin 4) ℝ :=
  (20 : ℝ) •
    Matrix.of
      ![![(1 / 100 : ℝ) ^ 3 / 3, (1 / 100 : ℝ) ^ 2 / 2, 0, 0],
        ![(1 / 100 : ℝ) ^ 2 / 2, 1 / 100, 0, 0],
        ![0, 0, (1 / 100 : ℝ) ^ 3 / 3, (1 / 100 : ℝ) ^ 2 / 2],
        ![0, 0, (1 / 100 : ℝ) ^ 2 / 2, 1 / 100]]

private noncomputable def singerS1 : ℝ := Real.sqrt (20 * ((1 / 100 : ℝ) ^ 3 / 12))
private noncomputable def singerS2 : ℝ := Real.sqrt (20 * ((1 / 100 : ℝ) ^ 3 / 4))
private noncomputable def singerS3 : ℝ := Real.sqrt (20 * (1 / 100 : ℝ))

/-- Explicit upper-triangular Cholesky square root factor `B ∈ ℝ^{4 × 6}` satisfying
`singerB * singerBᵀ = singerQ` and `singerB * singerDᵀ = 0`. -/
noncomputable def singerB : Matrix (Fin 4) (Fin (2 + 4)) ℝ :=
  ![![singerS1, singerS2, 0, 0, 0, 0],
    ![0, singerS3, 0, 0, 0, 0],
    ![0, 0, singerS1, singerS2, 0, 0],
    ![0, 0, 0, singerS3, 0, 0]]

/-- Observation matrix `C` of the Section 6 Singer model (`Final-FI-D-21-01970.tex:899`). -/
def singerC : Matrix (Fin 2) (Fin 4) ℝ :=
  ![![1, 0, 0, 0],
    ![0, 0, 1, 0]]

/-- Measurement-noise matrix `D = [0_{2 × 4} | I_2]` of the Section 6 Singer model
(`Final-FI-D-21-01970.tex:899`), satisfying `D Dᵀ = I_2` and `B Dᵀ = 0`. -/
def singerD : Matrix (Fin 2) (Fin (2 + 4)) ℝ :=
  ![![0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 1]]

/-- Exact process-noise covariance factorization `singerB * singerBᵀ = singerQ` matching
`Final-FI-D-21-01970.tex:890-898`. -/
theorem singerB_mul_transpose : singerB * singerBᵀ = singerQ := by
  have hs1 : singerS1 * singerS1 = 20 * ((1 / 100 : ℝ) ^ 3 / 12) :=
    Real.mul_self_sqrt (by norm_num)
  have hs2 : singerS2 * singerS2 = 20 * ((1 / 100 : ℝ) ^ 3 / 4) :=
    Real.mul_self_sqrt (by norm_num)
  have hs3 : singerS3 * singerS3 = 20 * (1 / 100 : ℝ) :=
    Real.mul_self_sqrt (by norm_num)
  have hs23 : singerS2 * singerS3 = 20 * ((1 / 100 : ℝ) ^ 2 / 2) := by
    rw [singerS2, singerS3, ← Real.sqrt_mul (by norm_num)]
    have hprod : 20 * ((1 / 100 : ℝ) ^ 3 / 4) * (20 * (1 / 100 : ℝ)) =
        (20 * ((1 / 100 : ℝ) ^ 2 / 2)) ^ 2 := by norm_num
    rw [hprod, Real.sqrt_sq (by norm_num)]
  have hs32 : singerS3 * singerS2 = 20 * ((1 / 100 : ℝ) ^ 2 / 2) := by
    rw [mul_comm]; exact hs23
  ext i j
  rw [Matrix.mul_apply, sum_fin_six, singerQ, Matrix.smul_apply, smul_eq_mul]
  simp only [Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;>
    simp [singerB] <;>
    linarith [hs1, hs2, hs3, hs23, hs32]

/-- Exact measurement-noise covariance identity `singerD * singerDᵀ = I_2` matching
`Final-FI-D-21-01970.tex:899`. -/
theorem singerD_mul_transpose : singerD * singerDᵀ = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  rw [Matrix.mul_apply, sum_fin_six]
  simp only [Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;>
    simp [singerD]

/-- Verified `StateSpaceModel 4 2` for the Section 6 Singer maneuvering target-tracking model
(`Final-FI-D-21-01970.tex:879-900`). -/
noncomputable def singerModel : StateSpaceModel 4 2 where
  A := singerA
  B := singerB
  C := singerC
  D := singerD
  mul_transpose_eq_zero := by
    ext i j
    rw [Matrix.mul_apply, sum_fin_six]
    simp only [Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;>
      simp [singerB, singerD]
  rank_B := by
    have hs1 : singerS1 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hs3 : singerS3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    let R : Matrix (Fin (2 + 4)) (Fin 4) ℝ :=
      Matrix.of
        ![![singerS1⁻¹, -(singerS2 / (singerS1 * singerS3)), 0, 0],
          ![0, singerS3⁻¹, 0, 0],
          ![0, 0, singerS1⁻¹, -(singerS2 / (singerS1 * singerS3))],
          ![0, 0, 0, singerS3⁻¹],
          ![0, 0, 0, 0],
          ![0, 0, 0, 0]]
    refine rank_eq_of_mul_eq_one R ?_
    ext i j
    rw [Matrix.mul_apply, sum_fin_six]
    fin_cases i <;> fin_cases j <;>
      simp [singerB, R] <;>
      field_simp [hs1, hs3] <;>
      ring
  rank_D := by
    let R : Matrix (Fin (2 + 4)) (Fin 2) ℝ :=
      Matrix.of ![![0, 0], ![0, 0], ![0, 0], ![0, 0], ![1, 0], ![0, 1]]
    refine rank_eq_of_mul_eq_one R ?_
    ext i j
    rw [Matrix.mul_apply, sum_fin_six]
    fin_cases i <;> fin_cases j <;>
      simp [singerD, R]

/-- Initial block-diagonal covariance for Section 6 (`Final-FI-D-21-01970.tex:899-903`):
`V_0 = diag(50, 5, 50, 5)` in block `(0, 0)` and `I_4` in lower blocks
(`Final-FI-D-21-01970.tex:211-212`). -/
def singerInitCov (L : ℕ) : Matrix (AugIdx L 4) (AugIdx L 4) ℝ :=
  initBlockDiagCov fun j ↦
    if j = 0 then Matrix.diagonal ![50, 5, 50, 5] else 1

/-- Positive definiteness of `singerInitCov L` for every lag `L`. -/
theorem posDef_singerInitCov (L : ℕ) : (singerInitCov L).PosDef := by
  refine posDef_initBlockDiagCov fun j ↦ ?_
  by_cases hj : j = 0
  · subst hj
    simp only [↓reduceIte]
    refine Matrix.PosDef.diagonal fun i ↦ ?_
    fin_cases i <;> norm_num
  · simp [hj, Matrix.PosDef.one]

/-! ### 5. Joint Non-Vacuity Instantiations on Both Paper Benchmark Models -/

/-- Joint non-vacuity check on the Section 6 Singer model (`L = 20`, `V_0 = diag(50, 5, 50, 5)`,
`c > 0`, covering both paper scenarios `c = 10⁻³` and `c = 5 · 10⁻³`): all hypotheses of
Theorem 3, Corollary 1, Algorithm 2 equivalence, and Algorithm 3 backward well-posedness are
simultaneously satisfied on `singerModel`. -/
theorem singer_nonvacuity {c : ℝ} (hc : 0 < c)
    (y : ℕ → EuclideanSpace ℝ (Fin 2)) (N : ℕ) :
    let M := singerModel
    let V₀ := singerInitCov 20
    let cseq : ℕ → ℝ := fun _ ↦ c
    let P := nominalRiccatiCov M 20 V₀
    let lam := riskSensitivityLambda P c
    let g₀ := optimalEstimator M 20 0 V₀
    let μPrior := multivariateGaussian (0 : EuclideanSpace ℝ (AugIdx 20 4)) V₀
    let μ_star := (μPrior ⊗ₘ nominalTransitionKernel M 20).tilted
      (fun p ↦ smoothingLoss g₀ p.2 / lam)
    (leastFavorableJointCov M 20 V₀ lam⁻¹).PosDef ∧
      (∀ μ ∈ jointAmbiguitySet M 20 μPrior c, jointObjective μ g₀ ≤ jointObjective μ_star g₀) ∧
      (∀ g ∈ admissibleEstimators M 20 μPrior c,
        jointObjective μ_star g₀ ≤ jointObjective μ_star g) ∧
      (∀ t, (rflsRun M 20 0 V₀ y cseq t).cov.PosDef) ∧
      (∀ t, 20 ≤ t + 1 →
        (rflsEstimate M 20 0 V₀ y cseq t).ofLp =
          efficientRflsEstimate (L := 20) M (rflsThetaSeq M 20 V₀ cseq)
            (fun k ↦ (y k).ofLp)
            { xHat := blockVec (0 : AugIdx 20 4 → ℝ) 0, V := blockOf V₀ } t) ∧
      (∀ t ≤ N,
        (lfNoiseCov M 20 (rflsGainSeq M 20 V₀ cseq) (rflsThetaSeq M 20 V₀ cseq) N t).PosDef) := by
  intro M V₀ cseq P lam g₀ μPrior μ_star
  have hV₀ : V₀.PosDef := posDef_singerInitCov 20
  have hcseq : ∀ t, 0 ≤ cseq t := fun _ ↦ hc.le
  have hT2 := theorem2_teo_Gauss M 20 0 hV₀ hc
  refine ⟨hT2.2.2.2.2.2.2.2.1, hT2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hT2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    fun t ↦ (corollary1_nondegenerate M 20 0 hV₀ y hcseq t).1,
    fun t ht ↦ rflsEstimate_eq_efficientRflsEstimate M 20 0 hV₀ y hcseq ht,
    fun t ht ↦ (rfls_backward_wellPosed M 20 hV₀ hcseq N ht).2.2.1⟩

/-- Companion non-vacuity check on the Section 6 Singer model (`L = 20`,
`V_0 = diag(50, 5, 50, 5)`, `c > 0`): witnesses closed-loop Algorithm 2 equivalence
(`rflsEstimate_eq_efficientRflsEstimateWithTol`), finite-horizon Gaussian smoothing-error and
driving-noise laws (`hasLaw_lfHorizon_rfls`), positive definiteness of the Algorithm 3 noise factor
`L_t L_tᵀ = K̃_{v_t} > 0`, and positive definiteness of the least-favorable driving-noise
covariance `R̃_t > 0` and transformed covariances `B R̃_t Bᵀ > 0` and `D R̃_t Dᵀ > 0`
(`posDef_lfDrivingNoiseCov`, `posDef_mul_lfDrivingNoiseCov_mul_transpose`). -/
theorem singer_closedLoop_and_rem_nonvacuity {c : ℝ} (hc : 0 < c)
    (ξHat₀ : EuclideanSpace ℝ (AugIdx 20 4))
    (y : ℕ → EuclideanSpace ℝ (Fin 2))
    (G' : ℕ → Matrix (AugIdx 20 4) (Fin 2) ℝ) (N : ℕ) :
    let M := singerModel
    let V₀ := singerInitCov 20
    let cseq : ℕ → ℝ := fun _ ↦ c
    let G := rflsGainSeq M 20 V₀ cseq
    let θ := rflsThetaSeq M 20 V₀ cseq
    let S := lfNoiseGain M 20 G θ N
    let Lfac := lfNoiseFactor M 20 G θ N
    let PiMat := lfLyapunovCov M 20 G G' S Lfac V₀
    let Rtilde := fun t ↦ lfDrivingNoiseCov (S t) (Lfac t) (PiMat t)
    let P := lfHorizonMeasure N ξHat₀ V₀
    let ξ₀ : LfHorizonSpace 20 4 2 N → EuclideanSpace ℝ (AugIdx 20 4) := fun ω ↦ ω.1
    let ε : ℕ → LfHorizonSpace 20 4 2 N → EuclideanSpace ℝ (Fin (2 + 4)) :=
      fun t ω ↦ if ht : t < N + 1 then ω.2 ⟨t, ht⟩ else 0
    let η₀ : LfHorizonSpace 20 4 2 N → EuclideanSpace ℝ (LFIdx 20 4) :=
      fun ω ↦ EuclideanSpace.sumEquivProd.symm (ξ₀ ω, ξ₀ ω - ξHat₀)
    let η : LfHorizonSpace 20 4 2 N → ℕ → EuclideanSpace ℝ (LFIdx 20 4) :=
      fun ω ↦ lfStateTraj M 20 G S Lfac (η₀ ω) (fun t ↦ ε t ω)
    let yLF : LfHorizonSpace 20 4 2 N → ℕ → EuclideanSpace ℝ (Fin 2) :=
      fun ω ↦ lfOutputTraj M 20 G S Lfac (η₀ ω) (fun t ↦ ε t ω)
    let ξHat' : LfHorizonSpace 20 4 2 N → ℕ → EuclideanSpace ℝ (AugIdx 20 4) :=
      fun ω ↦ arbitrarySmootherTraj M 20 G' ξHat₀ (yLF ω)
    let ζ : ℕ → LfHorizonSpace 20 4 2 N → EuclideanSpace ℝ (LFIdx 20 4) :=
      fun t ω ↦ EuclideanSpace.sumEquivProd.symm (lfXi (η ω t) - ξHat' ω t, lfErr (η ω t))
    (∀ t, 20 ≤ t + 1 →
      (rflsEstimate M 20 ξHat₀ V₀ y cseq t).ofLp =
        efficientRflsEstimateWithTol (L := 20) M cseq (fun k ↦ (y k).ofLp)
          { xHat := blockVec ξHat₀.ofLp 0, V := blockOf V₀ } t) ∧
    (∀ t ≤ N + 1,
      HasLaw (ζ t) (multivariateGaussian 0 (PiMat t)) P ∧
      HasLaw (fun ω ↦ (augH 20 4).toEuclideanLin (lfXi (ζ t ω)))
        (multivariateGaussian 0 (lfSmoothingErrorCov (PiMat t))) P ∧
      (∫ ω, (augH 20 4).toEuclideanLin (lfXi (ζ t ω)) ∂P = 0) ∧
      TauCeti.covMatrix (P.map (fun ω ↦ (augH 20 4).toEuclideanLin (lfXi (ζ t ω)))) =
        lfSmoothingErrorCov (PiMat t)) ∧
    (∀ t ≤ N,
      (Lfac t * (Lfac t)ᵀ).PosDef ∧
      HasLaw (fun ω ↦ (S t).toEuclideanLin (lfErr (ζ t ω)) + (Lfac t).toEuclideanLin (ε t ω))
        (multivariateGaussian 0 (Rtilde t)) P ∧
      (∫ ω, ((S t).toEuclideanLin (lfErr (ζ t ω)) + (Lfac t).toEuclideanLin (ε t ω)) ∂P = 0) ∧
      TauCeti.covMatrix
          (P.map (fun ω ↦
            (S t).toEuclideanLin (lfErr (ζ t ω)) + (Lfac t).toEuclideanLin (ε t ω))) =
        Rtilde t ∧
      (Rtilde t).PosDef ∧
      (M.B * Rtilde t * M.Bᵀ).PosDef ∧
      (M.D * Rtilde t * M.Dᵀ).PosDef) := by
  intro M V₀ cseq G θ S Lfac PiMat Rtilde P ξ₀ ε η₀ η yLF ξHat' ζ
  have hV₀ : V₀.PosDef := posDef_singerInitCov 20
  have hcseq : ∀ t, 0 ≤ cseq t := fun _ ↦ hc.le
  obtain ⟨hErr, hNoise⟩ := hasLaw_lfHorizon_rfls M 20 N G' ξHat₀ hV₀ hcseq
  refine ⟨fun t ht ↦ rflsEstimate_eq_efficientRflsEstimateWithTol M 20 ξHat₀ hV₀ y hcseq ht,
    hErr, fun t ht ↦ ?_⟩
  obtain ⟨hLaw, hMean, hCov, _⟩ := hNoise t ht
  have hwp := rfls_backward_wellPosed M 20 hV₀ hcseq N ht
  have hL : (Lfac t * (Lfac t)ᵀ).PosDef := by
    change (lfNoiseFactor M 20 G θ N t * (lfNoiseFactor M 20 G θ N t)ᵀ).PosDef
    rw [hwp.2.2.2.1]
    exact hwp.2.2.1
  have hPi : (PiMat t).PosSemidef := posSemidef_lfLyapunovCov M 20 G G' S Lfac hV₀.posSemidef t
  have hR : (Rtilde t).PosDef := posDef_lfDrivingNoiseCov (S t) (Lfac t) hPi hL
  obtain ⟨hBRB, hDRD⟩ := posDef_mul_lfDrivingNoiseCov_mul_transpose M (S t) (Lfac t) hPi hL
  exact ⟨hL, hLaw, hMean, hCov, hR, hBRB, hDRD⟩

/-- Joint non-vacuity check on the Section 7 system-identification model (`α★ = (0.1, 0.9)`,
`L = 50`, `V_0 = 0.0001 I_2`, `c = 2 · 10⁻²`): all hypotheses of Theorem 3, Corollary 1,
Lemma 1 (`lemma1_gaussian_prior`), Algorithm 2 equivalence, and Algorithm 3 backward
well-posedness are simultaneously satisfied on `sysIdModel (1 / 10) (9 / 10)`. -/
theorem sysId_nonvacuity (y : ℕ → EuclideanSpace ℝ (Fin 1)) (N : ℕ) :
    let M := sysIdModel (1 / 10) (9 / 10)
    let V₀ := sysIdInitCov 50
    let c : ℝ := 2 / 100
    let cseq : ℕ → ℝ := fun _ ↦ c
    let P := nominalRiccatiCov M 50 V₀
    let lam := riskSensitivityLambda P c
    let g₀ := optimalEstimator M 50 0 V₀
    let μPrior := multivariateGaussian (0 : EuclideanSpace ℝ (AugIdx 50 2)) V₀
    let μ_star := (μPrior ⊗ₘ nominalTransitionKernel M 50).tilted
      (fun p ↦ smoothingLoss g₀ p.2 / lam)
    (leastFavorableJointCov M 50 V₀ lam⁻¹).PosDef ∧
      (∀ μ ∈ jointAmbiguitySet M 50 μPrior c, jointObjective μ g₀ ≤ jointObjective μ_star g₀) ∧
      (∀ g ∈ admissibleEstimators M 50 μPrior c,
        jointObjective μ_star g₀ ≤ jointObjective μ_star g) ∧
      (∀ t, (rflsRun M 50 0 V₀ y cseq t).cov.PosDef) ∧
      (∀ t, 50 ≤ t + 1 →
        (rflsEstimate M 50 0 V₀ y cseq t).ofLp =
          efficientRflsEstimate (L := 50) M (rflsThetaSeq M 50 V₀ cseq)
            (fun k ↦ (y k).ofLp)
            { xHat := blockVec (0 : AugIdx 50 2 → ℝ) 0, V := blockOf V₀ } t) ∧
      (∀ t ≤ N,
        (lfNoiseCov M 50 (rflsGainSeq M 50 V₀ cseq) (rflsThetaSeq M 50 V₀ cseq) N t).PosDef) := by
  intro M V₀ c cseq P lam g₀ μPrior μ_star
  have hV₀ : V₀.PosDef := posDef_sysIdInitCov 50
  have hc : (0 : ℝ) < c := by norm_num [c]
  have hcseq : ∀ t, 0 ≤ cseq t := fun _ ↦ hc.le
  have hT2 := theorem2_teo_Gauss M 50 0 hV₀ hc
  refine ⟨hT2.2.2.2.2.2.2.2.1, hT2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hT2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    fun t ↦ (corollary1_nondegenerate M 50 0 hV₀ y hcseq t).1,
    fun t ht ↦ rflsEstimate_eq_efficientRflsEstimate M 50 0 hV₀ y hcseq ht,
    fun t ht ↦ (rfls_backward_wellPosed M 50 hV₀ hcseq N ht).2.2.1⟩

/-- Companion non-vacuity check on the Section 7 system-identification model (`α★ = (0.1, 0.9)`,
`L = 50`, `V_0 = 0.0001 I_2`, `c = 2 · 10⁻²`): witnesses closed-loop Algorithm 2 equivalence
(`rflsEstimate_eq_efficientRflsEstimateWithTol`), finite-horizon Gaussian smoothing-error and
driving-noise laws (`hasLaw_lfHorizon_rfls`), positive definiteness of the Algorithm 3 noise factor
`L_t L_tᵀ = K̃_{v_t} > 0`, and positive definiteness of the Section 7 REM driving-noise covariance
`R̃_t > 0` and candidate-model covariances `B R̃_t Bᵀ > 0` and `D R̃_t Dᵀ > 0` for arbitrary
candidate parameters `(α₁, α₂)` (`posDef_lfDrivingNoiseCov`,
`posDef_mul_lfDrivingNoiseCov_mul_transpose`). -/
theorem sysId_closedLoop_and_rem_nonvacuity
    (ξHat₀ : EuclideanSpace ℝ (AugIdx 50 2))
    (y : ℕ → EuclideanSpace ℝ (Fin 1))
    (G' : ℕ → Matrix (AugIdx 50 2) (Fin 1) ℝ)
    (α₁ α₂ : ℝ) (N : ℕ) :
    let M := sysIdModel (1 / 10) (9 / 10)
    let M' := sysIdModel α₁ α₂
    let V₀ := sysIdInitCov 50
    let c : ℝ := 2 / 100
    let cseq : ℕ → ℝ := fun _ ↦ c
    let G := rflsGainSeq M 50 V₀ cseq
    let θ := rflsThetaSeq M 50 V₀ cseq
    let S := lfNoiseGain M 50 G θ N
    let Lfac := lfNoiseFactor M 50 G θ N
    let PiMat := lfLyapunovCov M 50 G G' S Lfac V₀
    let Rtilde := fun t ↦ lfDrivingNoiseCov (S t) (Lfac t) (PiMat t)
    let P := lfHorizonMeasure N ξHat₀ V₀
    let ξ₀ : LfHorizonSpace 50 2 1 N → EuclideanSpace ℝ (AugIdx 50 2) := fun ω ↦ ω.1
    let ε : ℕ → LfHorizonSpace 50 2 1 N → EuclideanSpace ℝ (Fin (1 + 2)) :=
      fun t ω ↦ if ht : t < N + 1 then ω.2 ⟨t, ht⟩ else 0
    let η₀ : LfHorizonSpace 50 2 1 N → EuclideanSpace ℝ (LFIdx 50 2) :=
      fun ω ↦ EuclideanSpace.sumEquivProd.symm (ξ₀ ω, ξ₀ ω - ξHat₀)
    let η : LfHorizonSpace 50 2 1 N → ℕ → EuclideanSpace ℝ (LFIdx 50 2) :=
      fun ω ↦ lfStateTraj M 50 G S Lfac (η₀ ω) (fun t ↦ ε t ω)
    let yLF : LfHorizonSpace 50 2 1 N → ℕ → EuclideanSpace ℝ (Fin 1) :=
      fun ω ↦ lfOutputTraj M 50 G S Lfac (η₀ ω) (fun t ↦ ε t ω)
    let ξHat' : LfHorizonSpace 50 2 1 N → ℕ → EuclideanSpace ℝ (AugIdx 50 2) :=
      fun ω ↦ arbitrarySmootherTraj M 50 G' ξHat₀ (yLF ω)
    let ζ : ℕ → LfHorizonSpace 50 2 1 N → EuclideanSpace ℝ (LFIdx 50 2) :=
      fun t ω ↦ EuclideanSpace.sumEquivProd.symm (lfXi (η ω t) - ξHat' ω t, lfErr (η ω t))
    (∀ t, 50 ≤ t + 1 →
      (rflsEstimate M 50 ξHat₀ V₀ y cseq t).ofLp =
        efficientRflsEstimateWithTol (L := 50) M cseq (fun k ↦ (y k).ofLp)
          { xHat := blockVec ξHat₀.ofLp 0, V := blockOf V₀ } t) ∧
    (∀ t ≤ N + 1,
      HasLaw (ζ t) (multivariateGaussian 0 (PiMat t)) P ∧
      HasLaw (fun ω ↦ (augH 50 2).toEuclideanLin (lfXi (ζ t ω)))
        (multivariateGaussian 0 (lfSmoothingErrorCov (PiMat t))) P ∧
      (∫ ω, (augH 50 2).toEuclideanLin (lfXi (ζ t ω)) ∂P = 0) ∧
      TauCeti.covMatrix (P.map (fun ω ↦ (augH 50 2).toEuclideanLin (lfXi (ζ t ω)))) =
        lfSmoothingErrorCov (PiMat t)) ∧
    (∀ t ≤ N,
      (Lfac t * (Lfac t)ᵀ).PosDef ∧
      HasLaw (fun ω ↦ (S t).toEuclideanLin (lfErr (ζ t ω)) + (Lfac t).toEuclideanLin (ε t ω))
        (multivariateGaussian 0 (Rtilde t)) P ∧
      (∫ ω, ((S t).toEuclideanLin (lfErr (ζ t ω)) + (Lfac t).toEuclideanLin (ε t ω)) ∂P = 0) ∧
      TauCeti.covMatrix
          (P.map (fun ω ↦
            (S t).toEuclideanLin (lfErr (ζ t ω)) + (Lfac t).toEuclideanLin (ε t ω))) =
        Rtilde t ∧
      (Rtilde t).PosDef ∧
      (M.B * Rtilde t * M.Bᵀ).PosDef ∧
      (M.D * Rtilde t * M.Dᵀ).PosDef ∧
      (M'.B * Rtilde t * M'.Bᵀ).PosDef ∧
      (M'.D * Rtilde t * M'.Dᵀ).PosDef) := by
  intro M M' V₀ c cseq G θ S Lfac PiMat Rtilde P ξ₀ ε η₀ η yLF ξHat' ζ
  have hV₀ : V₀.PosDef := posDef_sysIdInitCov 50
  have hc : (0 : ℝ) < c := by norm_num [c]
  have hcseq : ∀ t, 0 ≤ cseq t := fun _ ↦ hc.le
  obtain ⟨hErr, hNoise⟩ := hasLaw_lfHorizon_rfls M 50 N G' ξHat₀ hV₀ hcseq
  refine ⟨fun t ht ↦ rflsEstimate_eq_efficientRflsEstimateWithTol M 50 ξHat₀ hV₀ y hcseq ht,
    hErr, fun t ht ↦ ?_⟩
  obtain ⟨hLaw, hMean, hCov, _⟩ := hNoise t ht
  have hwp := rfls_backward_wellPosed M 50 hV₀ hcseq N ht
  have hL : (Lfac t * (Lfac t)ᵀ).PosDef := by
    change (lfNoiseFactor M 50 G θ N t * (lfNoiseFactor M 50 G θ N t)ᵀ).PosDef
    rw [hwp.2.2.2.1]
    exact hwp.2.2.1
  have hPi : (PiMat t).PosSemidef := posSemidef_lfLyapunovCov M 50 G G' S Lfac hV₀.posSemidef t
  have hR : (Rtilde t).PosDef := posDef_lfDrivingNoiseCov (S t) (Lfac t) hPi hL
  obtain ⟨hBRB, hDRD⟩ := posDef_mul_lfDrivingNoiseCov_mul_transpose M (S t) (Lfac t) hPi hL
  obtain ⟨hBRB', hDRD'⟩ := posDef_mul_lfDrivingNoiseCov_mul_transpose M' (S t) (Lfac t) hPi hL
  exact ⟨hL, hLaw, hMean, hCov, hR, hBRB, hDRD, hBRB', hDRD'⟩

end Papers.arxiv_2210_16802
