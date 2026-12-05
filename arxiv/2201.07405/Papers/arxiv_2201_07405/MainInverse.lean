module

public import Papers.arxiv_2201_07405.IterationTheorem
public import Papers.arxiv_2201_07405.MainConvergence
public import Papers.arxiv_2201_07405.UnitaryUpgrade

/-!
# Inverse-Spectral Reducibility (`Theorem \label{mthm1}`), Sharp Threshold, and Erratum

Convergence of the inverse-spectral Nash–Moser iteration scheme (`Theorem \label{mthm1}`), the
quantitative regularity threshold remark (Remark 2.1, `\eqref{sharpt}`), and the statement-level
counterexample for the literal `‖D_+‖_0` exponent `1 / (α - α₀)` when `0 < α - α₀ < 1`.

## Main declarations

- **Inverse-spectral reducibility (`Theorem \label{mthm1}`)**:
  `Papers.«arxiv-2201.07405».main_theorem_inverse`.
- **Quantitative regularity threshold (Remark 2.1, `\eqref{sharpt}`)**:
  `Papers.«arxiv-2201.07405».exists_params_of_gt_half_dim_add_tau`.
- **Source-erratum counterexample (`‖D_+‖_0` exponent)**:
  `Papers.«arxiv-2201.07405».not_mthm1_literal_Dplus_exponent_fin1`.

## Source correspondence

- `main.tex`:
  - Section 2.4, Theorem 2.1 (`\label{mthm1}`) and Section 6, Proof of Theorem 2.1
    (lines 265–293, 1811–2026): `main_theorem_inverse`.
  - Section 2.4, Remark 2.1 (`\eqref{sharpt}`, lines 294–300):
    `exists_params_of_gt_half_dim_add_tau`.

## Formalization notes

- In Theorem 2.1 (`\label{mthm1}`, line 282) and its proof (line 1877), the diagonal shift bound is
  written as `‖D_+‖_0 ≤ C ‖T‖_{α + 4δ}^{1 / (α - α₀)}`, whereas the calibration
  `‖T‖_{α + 4δ} = θ₀^{α₀ - α}` (line 1820) yields `θ₀^{α₀ - α} = ‖T‖_{α + 4δ}` (exponent `1`).
  When `0 < α - α₀ < 1`, the exponent `1 / (α - α₀)` exceeds `1` and fails for `T = ε I` as
  `ε → 0` (`not_mthm1_literal_Dplus_exponent_fin1`). The repaired bound
  `‖D_+‖_0 ≤ C ‖T‖_{α + 4δ}` holds unconditionally and implies the literal exponent whenever
  `1 ≤ α - α₀`.
-/

@[expose] public section

open scoped BoundedContinuousFunction Topology
open Filter

namespace Papers.arxiv_2201_07405

/-! ### 1. Main Theorem 1 (`Theorem \label{mthm1}`) -/

section MainTheorem1

variable {d : ℕ} {B : Type*} [NormedCommRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
  [NormOneClass B] [TransInvSeqBanachAlgebra d B]

/-- Inverse-spectral reducibility for Sobolev Toeplitz operators:
for `δ > 0, α₀ > d / 2, τ > 0, α > α₀ + τ + 7δ`, there exists `C = C(d, δ, τ, α₀, α) > 0` such
that for every `γ > 0`, there exists `ε₀ = ε₀(d, δ, τ, γ, α₀, α) > 0` with the following property:
if `p ∈ DC_B(τ, γ)` and `T ∈ ℳ^{α + 4δ}` satisfies `‖T‖_{α + 4δ} ≤ ε₀`, then there exist invertible
`Q_+, Q_+^{-1} ∈ ℳ^{α - τ - 7δ}` and diagonal `D_+ ∈ ℳ_0^∞` satisfying
`Q_+^{-1} (T + D + D_+) Q_+ = D`, `‖Q_+ - I‖_{α - τ - 7δ} ≤ C ‖T‖_{α + 4δ}^{δ / (α - α₀)}`,
`‖Q_+^{-1} - I‖_{α - τ - 7δ} ≤ C ‖T‖_{α + 4δ}^{δ / (α - α₀)}`, and `‖D_+‖_0 ≤ C ‖T‖_{α + 4δ}`
(which also yields `≤ C ‖T‖_{α + 4δ}^{1 / (α - α₀)}` whenever `1 ≤ α - α₀`). Moreover, if both `p`
and `T` are real symmetric, then `U = unitaryMatrixOf B Q_+ = Q_+ (Q_+^t Q_+)^{-1/2}` is real
orthogonal (`U^t U = U U^t = I`), satisfies `U^t (T + D + D_+) U = D`, and obeys
`‖U - I‖_{α - τ - 7δ} ≤ C ‖T‖_{α + 4δ}^{δ / (α - α₀)}`. -/
theorem main_theorem_inverse {δ α₀ τ α : ℝ} (hδ : 0 < δ) (hα₀ : (d : ℝ) / 2 < α₀) (hτ : 0 < τ)
    (hα : α₀ + τ + 7 * δ < α) :
    ∃ C > 0, ∀ {γ : ℝ}, 0 < γ → ∃ ε₀ > 0,
      ∀ {p : (Fin d → ℤ) → ℂ} {T : (Fin d → ℤ) → (Fin d → ℤ) → ℂ},
        IsDistalSeq B τ γ p → MemSobolev B (α + 4 * δ) T →
        sobolevNorm B (α + 4 * δ) T ≤ ε₀ →
        ∃ Qp Qpinv Dp : (Fin d → ℤ) → (Fin d → ℤ) → ℂ,
          MemSobolev B (α - τ - 7 * δ) Qp ∧
          MemSobolev B (α - τ - 7 * δ) Qpinv ∧
          MemDiagInf B Dp ∧
          mulMatrix Qpinv Qp = idMatrix d ∧
          mulMatrix Qp Qpinv = idMatrix d ∧
          MemSobolev B (α - τ - 7 * δ) (commMatrix (diagMatrix p) Qp) ∧
          mulMatrix (T + Dp) Qp = -commMatrix (diagMatrix p) Qp ∧
          mulMatrix Qpinv (mulMatrix (T + Dp + diagMatrix p) Qp) = diagMatrix p ∧
          mulMatrix (mulMatrix Qpinv (T + Dp + diagMatrix p)) Qp = diagMatrix p ∧
          sobolevNorm B (α - τ - 7 * δ) (Qp - idMatrix d) ≤
            C * sobolevNorm B (α + 4 * δ) T ^ (δ / (α - α₀)) ∧
          sobolevNorm B (α - τ - 7 * δ) (Qpinv - idMatrix d) ≤
            C * sobolevNorm B (α + 4 * δ) T ^ (δ / (α - α₀)) ∧
          sobolevNorm B 0 Dp ≤ C * sobolevNorm B (α + 4 * δ) T ∧
          (1 ≤ α - α₀ →
            sobolevNorm B 0 Dp ≤ C * sobolevNorm B (α + 4 * δ) T ^ (1 / (α - α₀))) ∧
          ((∀ i, (p i).im = 0) → IsRealMatrix T →
            IsRealMatrix Dp ∧ IsRealMatrix Qp ∧ IsRealMatrix Qpinv) ∧
          ((∀ i, (p i).im = 0) → IsRealMatrix T → IsSymmMatrix T →
            let U := unitaryMatrixOf B Qp
            MemSobolev B (α - τ - 7 * δ) U ∧ IsRealMatrix U ∧
            mulMatrix (transposeMatrix U) U = idMatrix d ∧
            mulMatrix U (transposeMatrix U) = idMatrix d ∧
            mulMatrix (T + Dp) U = -commMatrix (diagMatrix p) U ∧
            mulMatrix (transposeMatrix U) (mulMatrix (T + Dp + diagMatrix p) U) = diagMatrix p ∧
            mulMatrix (mulMatrix (transposeMatrix U) (T + Dp + diagMatrix p)) U = diagMatrix p ∧
            sobolevNorm B (α - τ - 7 * δ) (U - idMatrix d) ≤
              C * sobolevNorm B (α + 4 * δ) T ^ (δ / (α - α₀))) := by
  have hα₀_pos : 0 < α₀ := lt_of_le_of_lt (by positivity) hα₀
  set s₀ : ℝ := α - τ - 7 * δ
  have hs₀_gt : α₀ < s₀ := by dsimp only [s₀]; linarith
  have hs₀_pos : 0 < s₀ := hα₀_pos.trans hs₀_gt
  have hs₀_gt_half : (d : ℝ) / 2 < s₀ := hα₀.trans hs₀_gt
  have hα_sub : 0 < α - α₀ := by linarith
  set Θ : ℝ := nashMoserTheta d α₀ δ
  have hΘ1 : 1 < Θ := one_lt_nashMoserTheta α₀ hδ
  have h1sub_δ : 0 < 1 - Θ ^ (-δ) := sub_pos.mpr (by
    simpa only [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt hΘ1 (neg_lt_zero.mpr hδ))
  have h1sub_α : 0 < 1 - Θ ^ (α₀ - α) := sub_pos.mpr (by
    simpa only [Real.rpow_zero] using
      Real.rpow_lt_rpow_of_exponent_lt hΘ1 (by linarith : α₀ - α < 0))
  set C₁ : ℝ := (1 - Θ ^ (-δ))⁻¹
  set C₂ : ℝ := 3 * (1 - Θ ^ (α₀ - α))⁻¹
  set C : ℝ := max ((8 + tameK1 d α₀ s₀) * C₁) C₂
  have hK1_pos : 0 < tameK1 d α₀ s₀ := tameK1_pos hα₀ hs₀_pos
  have hC₁_pos : 0 < C₁ := inv_pos.mpr h1sub_δ
  have hC₂_pos : 0 < C₂ := by positivity
  have hC₁_le_C : C₁ ≤ C := by
    have h1 : C₁ ≤ (8 + tameK1 d α₀ s₀) * C₁ :=
      le_mul_of_one_le_left hC₁_pos.le (by linarith)
    exact h1.trans (le_max_left _ _)
  have hC₂_le_C : C₂ ≤ C := le_max_right _ _
  have hC_pos : 0 < C := hC₂_pos.trans_le hC₂_le_C
  refine ⟨C, hC_pos, fun {γ} hγ ↦ ?_⟩
  set α₁ : ℝ := 2 * α + δ
  obtain ⟨C_iter, _, hiter⟩ := nashMoser_iteration_inverse (d := d) (B := B)
    hα₀ hτ hδ hα (le_rfl : 2 * α + δ ≤ α₁)
  set C_unit : ℝ := (8 * tameC0 d α₀ * C₁) ^ (1 / δ)
  set C_req : ℝ := max 1 (max C_iter C_unit)
  have hC_req_ge1 : 1 ≤ C_req := le_max_left _ _
  have hC_req_pos : 0 < C_req := zero_lt_one.trans_le hC_req_ge1
  set ε₀ : ℝ := min 1 (C_req ^ (α₀ - α))
  have hε₀_pos : 0 < ε₀ := lt_min zero_lt_one (Real.rpow_pos_of_pos hC_req_pos _)
  refine ⟨ε₀, hε₀_pos, fun {p T} hp hT hT_le ↦ ?_⟩
  rcases eq_or_lt_of_le (sobolevNorm_nonneg (B := B) (α + 4 * δ) T) with hT0 | hT_pos
  · have hTz : T = 0 := eq_zero_of_sobolevNorm_eq_zero hT hT0.symm
    subst hTz
    have hI_s₀ : MemSobolev B s₀ (idMatrix d) := memSobolev_idMatrix hs₀_pos.le
    have hcomm0 : commMatrix (diagMatrix p) (idMatrix d) = 0 := by
      ext i j; by_cases hij : i = j <;> simp [commMatrix_diagMatrix_left, hij]
    have hU_id : unitaryMatrixOf B (idMatrix d) = idMatrix d := by
      rw [unitaryMatrixOf_def, isSymmMatrix_idMatrix, mulMatrix_idMatrix_left,
        mulMatrix_idMatrix_left, sub_self, diagElem_zero]
      have hinv0 : invSqrtElem (0 : B) = 1 := by
        rw [invSqrtElem_def, tsum_eq_single 0]
        · simp
        · intro n hn; simp [zero_pow hn]
      rw [hinv0, diagOfElem_one]
    have hI_diag_I : mulMatrix (idMatrix d) (mulMatrix (0 + 0 + diagMatrix p) (idMatrix d)) =
        diagMatrix p := by
      rw [zero_add, zero_add, mulMatrix_idMatrix_left, mulMatrix_idMatrix_right]
    have hI_diag_I2 : mulMatrix (mulMatrix (idMatrix d) (0 + 0 + diagMatrix p)) (idMatrix d) =
        diagMatrix p := by
      rw [zero_add, zero_add, mulMatrix_idMatrix_left, mulMatrix_idMatrix_right]
    refine ⟨idMatrix d, idMatrix d, 0, hI_s₀, hI_s₀, memDiagInf_zero,
      mulMatrix_idMatrix_left _, mulMatrix_idMatrix_left _,
      by rw [hcomm0]; exact MemSobolev.zero hs₀_pos.le,
      by simp [hcomm0], hI_diag_I, hI_diag_I2,
      by simp [Real.zero_rpow (div_pos hδ hα_sub).ne'],
      by simp [Real.zero_rpow (div_pos hδ hα_sub).ne'],
      by simp, fun _ ↦ by simp [Real.zero_rpow (inv_ne_zero hα_sub.ne')],
      fun _ _ ↦ ⟨isRealMatrix_zero, isRealMatrix_idMatrix, isRealMatrix_idMatrix⟩,
      fun _ _ _ ↦ by
        dsimp only; rw [hU_id]
        exact ⟨hI_s₀, isRealMatrix_idMatrix,
          by rw [isSymmMatrix_idMatrix]; exact mulMatrix_idMatrix_left _,
          by rw [isSymmMatrix_idMatrix]; exact mulMatrix_idMatrix_left _,
          by simp [hcomm0],
          by rw [isSymmMatrix_idMatrix]; exact hI_diag_I,
          by rw [isSymmMatrix_idMatrix]; exact hI_diag_I2,
          by simp [Real.zero_rpow (div_pos hδ hα_sub).ne']⟩⟩
  · set t : ℝ := sobolevNorm B (α + 4 * δ) T
    have ht_le1 : t ≤ 1 := hT_le.trans (min_le_left _ _)
    have ht_le_C : t ≤ C_req ^ (α₀ - α) := hT_le.trans (min_le_right _ _)
    set θ₀ : ℝ := t ^ (-(1 / (α - α₀)))
    have hθ₀_ge : C_req ≤ θ₀ := by
      have hneg : -(1 / (α - α₀)) ≤ 0 := neg_nonpos.mpr (one_div_nonneg.mpr hα_sub.le)
      have h1 := Real.rpow_le_rpow_of_nonpos hT_pos ht_le_C hneg
      rw [← Real.rpow_mul hC_req_pos.le,
        show (α₀ - α) * -(1 / (α - α₀)) = 1 by field_simp [hα_sub.ne']; ring,
        Real.rpow_one] at h1
      exact h1
    have hθ₀_ge1 : 1 ≤ θ₀ := hC_req_ge1.trans hθ₀_ge
    have hθ₀_pos : 0 < θ₀ := zero_lt_one.trans_le hθ₀_ge1
    have hθ₀_iter : C_iter ≤ θ₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans hθ₀_ge
    have hθ₀_unit : C_unit ≤ θ₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans hθ₀_ge
    have hθ₀_t : θ₀ ^ (α₀ - α) = t := by
      dsimp only [θ₀]
      rw [← Real.rpow_mul hT_pos.le,
        show -(1 / (α - α₀)) * (α₀ - α) = 1 by field_simp [hα_sub.ne']; ring,
        Real.rpow_one]
    have hθ₀_δ : θ₀ ^ (-δ) = t ^ (δ / (α - α₀)) := by
      dsimp only [θ₀]
      rw [← Real.rpow_mul hT_pos.le,
        show -(1 / (α - α₀)) * -δ = δ / (α - α₀) by field_simp [hα_sub.ne']]
    obtain ⟨W, R, Q, Qinv, Vinv, Dstep, hQ0, hQi0, _, _, hl⟩ :=
      hiter hθ₀_iter hp hT (le_of_eq hθ₀_t.symm)
    have hs₀_mem : s₀ ∈ Set.Icc α₀ α₁ := ⟨hs₀_gt.le, by dsimp only [s₀, α₁]; linarith⟩
    have hconvQ := converge_telescoping_matrix (B := B) hs₀_pos.le hδ hθ₀_ge1 hΘ1 hQ0
      (fun l hl1 ↦ (hl l hl1).2.2.2.2.2.2.2.2.2.2.2.2.2 s₀ hs₀_mem |>.2.2.2.2.2.2.1)
      (fun l hl1 ↦ by
        have h := (hl l hl1).2.2.2.2.2.2.2.2.2.2.2.2.2 s₀ hs₀_mem |>.2.2.2.2.2.2.2.2.2.2.2
        rwa [show s₀ - α + τ + 6 * δ = -δ by dsimp only [s₀]; ring] at h)
    have hconvQi := converge_telescoping_matrix (B := B) hs₀_pos.le hδ hθ₀_ge1 hΘ1 hQi0
      (fun l hl1 ↦ (hl l hl1).2.2.2.2.2.2.2.2.2.2.2.2.2 s₀ hs₀_mem |>.2.2.2.2.2.2.2.1)
      (fun l hl1 ↦ by
        have h := (hl l hl1).2.2.2.2.2.2.2.2.2.2.2.2.2 s₀ hs₀_mem |>.2.2.2.2.2.2.2.2.2.2.1
        rwa [show s₀ - α + τ + 6 * δ = -δ by dsimp only [s₀]; ring] at h)
    have hconvD := converge_diag_series (B := B) (by linarith : α₀ < α) hθ₀_ge1 hΘ1
      (fun l ↦ (hl (l + 1) (Nat.succ_pos l)).2.2.2.2.2.1)
      (fun l ↦ (hl (l + 1) (Nat.succ_pos l)).2.2.2.2.2.2.1)
    set Qp := idMatrix d + matrixSeries fun n : ℕ ↦ Q (n + 1) - Q n
    set Qpinv := idMatrix d + matrixSeries fun n : ℕ ↦ Qinv (n + 1) - Qinv n
    set Dp := matrixSeries Dstep
    have hQp_mem : MemSobolev B s₀ Qp := hconvQ.1
    have hQpi_mem : MemSobolev B s₀ Qpinv := hconvQi.1
    have hDp_diag : MemDiagInf B Dp := hconvD.1
    have hQ_mem_all : ∀ k, MemSobolev B s₀ (Q k) := fun k ↦ by
      rcases k with _ | k
      · rw [hQ0]; exact memSobolev_idMatrix hs₀_pos.le
      · exact (hl (k + 1) (Nat.succ_pos k)).2.2.2.2.2.2.2.2.2.2.2.2.2 s₀ hs₀_mem |>.2.2.2.2.2.2.1
    have hQi_mem_all : ∀ k, MemSobolev B s₀ (Qinv k) := fun k ↦ by
      rcases k with _ | k
      · rw [hQi0]; exact memSobolev_idMatrix hs₀_pos.le
      · exact (hl (k + 1) (Nat.succ_pos k)).2.2.2.2.2.2.2.2.2.2.2.2.2 s₀ hs₀_mem |>.2.2.2.2.2.2.2.1
    have hQpiQp : mulMatrix Qpinv Qp = idMatrix d := by
      have hmul_tend := tendsto_sobolevNorm_mulMatrix hs₀_gt_half
        (fun k ↦ hQi_mem_all (k + 1)) (fun k ↦ hQ_mem_all (k + 1)) hQpi_mem hQp_mem
        (hconvQi.2.2.1.comp (tendsto_add_atTop_nat 1))
        (hconvQ.2.2.1.comp (tendsto_add_atTop_nat 1))
      have hconst : ∀ k, mulMatrix (Qinv (k + 1)) (Q (k + 1)) = idMatrix d :=
        fun k ↦ (hl (k + 1) (Nat.succ_pos k)).2.2.2.1
      have hzero : sobolevNorm B s₀ (idMatrix d - mulMatrix Qpinv Qp) = 0 := by
        have ht : Tendsto (fun _ : ℕ ↦ sobolevNorm B s₀ (idMatrix d - mulMatrix Qpinv Qp))
            atTop (𝓝 0) := by simpa only [hconst] using hmul_tend
        exact tendsto_nhds_unique tendsto_const_nhds ht
      exact (sub_eq_zero.mp (eq_zero_of_sobolevNorm_eq_zero
        ((memSobolev_idMatrix hs₀_pos.le).sub (memSobolev_mulMatrix hs₀_gt_half le_rfl
          hQpi_mem hQp_mem)) hzero)).symm
    have hQpQpi : mulMatrix Qp Qpinv = idMatrix d := by
      have hmul_tend := tendsto_sobolevNorm_mulMatrix hs₀_gt_half
        (fun k ↦ hQ_mem_all (k + 1)) (fun k ↦ hQi_mem_all (k + 1)) hQp_mem hQpi_mem
        (hconvQ.2.2.1.comp (tendsto_add_atTop_nat 1))
        (hconvQi.2.2.1.comp (tendsto_add_atTop_nat 1))
      have hconst : ∀ k, mulMatrix (Q (k + 1)) (Qinv (k + 1)) = idMatrix d :=
        fun k ↦ (hl (k + 1) (Nat.succ_pos k)).2.2.2.2.1
      have hzero : sobolevNorm B s₀ (idMatrix d - mulMatrix Qp Qpinv) = 0 := by
        have ht : Tendsto (fun _ : ℕ ↦ sobolevNorm B s₀ (idMatrix d - mulMatrix Qp Qpinv))
            atTop (𝓝 0) := by simpa only [hconst] using hmul_tend
        exact tendsto_nhds_unique tendsto_const_nhds ht
      exact (sub_eq_zero.mp (eq_zero_of_sobolevNorm_eq_zero
        ((memSobolev_idMatrix hs₀_pos.le).sub (memSobolev_mulMatrix hs₀_gt_half le_rfl
          hQp_mem hQpi_mem)) hzero)).symm
    have hT_s₀ : MemSobolev B s₀ T := hT.mono hs₀_pos.le (by dsimp only [s₀]; linarith)
    have hDp_s₀ : MemSobolev B s₀ Dp := hDp_diag.1 s₀ hs₀_pos.le
    have hTDp_s₀ : MemSobolev B s₀ (T + Dp) := hT_s₀.add hDp_s₀
    have hinter : mulMatrix (T + Dp) Qp = -commMatrix (diagMatrix p) Qp := by
      let Pk : ℕ → (Fin d → ℤ) → (Fin d → ℤ) → ℂ := fun k ↦
        ∑ i ∈ Finset.range (k + 1), (smoothPiece T θ₀ Θ i + Dstep i)
      have hPk_split : ∀ k, Pk k = (∑ i ∈ Finset.range (k + 1), smoothPiece T θ₀ Θ i) +
          (∑ i ∈ Finset.range (k + 1), Dstep i) := fun k ↦ Finset.sum_add_distrib
      have hPk_mem : ∀ k, MemSobolev B s₀ (Pk k) := fun k ↦ by
        rw [hPk_split k]
        exact ((memSobolev_finset_sum (Finset.range (k + 1)) hs₀_pos.le _
          fun i _ ↦ memSobolev_smoothPiece θ₀ Θ hT.memToeplitz hs₀_pos.le i).1).add
          ((memSobolev_finset_sum (Finset.range (k + 1)) hs₀_pos.le _
            fun i _ ↦ (hl (i + 1) (Nat.succ_pos i)).2.2.2.2.2.1.1 s₀ hs₀_pos.le).1)
      have hPk_tend : Tendsto (fun k ↦ sobolevNorm B s₀ (Pk k - (T + Dp))) atTop (𝓝 0) := by
        have ht1 := tendsto_smoothPiece_sum_sub (B := B) hα₀ hτ hδ hα hθ₀_ge1 hΘ1 hT
        have ht2 := (hconvD.2.2.1 s₀ hs₀_pos.le).comp (tendsto_add_atTop_nat 1)
        refine squeeze_zero (fun _ ↦ sobolevNorm_nonneg _ _) (fun k ↦ ?_)
          (by simpa only [add_zero] using ht1.add ht2)
        have heq : Pk k - (T + Dp) =
            ((∑ i ∈ Finset.range (k + 1), smoothPiece T θ₀ Θ i) - T) +
            ((∑ i ∈ Finset.range (k + 1), Dstep i) - Dp) := by rw [hPk_split k]; abel
        rw [heq]
        exact sobolevNorm_add_le
          (((memSobolev_finset_sum (Finset.range (k + 1)) hs₀_pos.le _
            fun i _ ↦ memSobolev_smoothPiece θ₀ Θ hT.memToeplitz hs₀_pos.le i).1).sub hT_s₀)
          (((memSobolev_finset_sum (Finset.range (k + 1)) hs₀_pos.le _
            fun i _ ↦ (hl (i + 1) (Nat.succ_pos i)).2.2.2.2.2.1.1 s₀ hs₀_pos.le).1).sub hDp_s₀)
      have hRk_mem : ∀ k, MemSobolev B s₀ (R (k + 1)) := fun k ↦
        (hl (k + 1) (Nat.succ_pos k)).2.2.2.2.2.2.2.2.2.2.2.2.2 s₀ hs₀_mem |>.2.2.2.2.1
      have hRk_tend : Tendsto (fun k ↦ sobolevNorm B s₀ (R (k + 1) - 0)) atTop (𝓝 0) := by
        refine squeeze_zero (fun _ ↦ sobolevNorm_nonneg _ _) (fun k ↦ ?_)
          ((tendsto_scaleTheta_rpow_neg hθ₀_ge1 hΘ1
            (by dsimp only [s₀]; linarith : s₀ - α < 0)).comp
            (tendsto_add_atTop_nat 1))
        rw [sub_zero]
        exact (hl (k + 1) (Nat.succ_pos k)).2.2.2.2.2.2.2.2.2.2.2.2.2 s₀ hs₀_mem |>.2.2.2.2.2.1
      have hstep_id : ∀ k, mulMatrix (Pk k) (Q (k + 1)) + commMatrix (diagMatrix p) (Q (k + 1)) =
          mulMatrix (Q (k + 1)) (R (k + 1)) := fun k ↦ by
        have hlk := hl (k + 1) (Nat.succ_pos k)
        exact extract_intertwine_of_conj hα₀ ((hPk_mem k).mono hα₀_pos.le hs₀_gt.le)
          ((hQ_mem_all (k + 1)).mono hα₀_pos.le hs₀_gt.le)
          ((hQi_mem_all (k + 1)).mono hα₀_pos.le hs₀_gt.le)
          hlk.2.2.2.2.2.2.2.2.2.1
          hlk.2.2.2.1 hlk.2.2.2.2.1 hlk.2.2.2.2.2.2.2.2.2.2.1
      have htPQ := tendsto_sobolevNorm_mulMatrix hs₀_gt_half hPk_mem (fun k ↦ hQ_mem_all (k + 1))
        hTDp_s₀ hQp_mem hPk_tend (hconvQ.2.2.1.comp (tendsto_add_atTop_nat 1))
      have htQR := tendsto_sobolevNorm_mulMatrix hs₀_gt_half (fun k ↦ hQ_mem_all (k + 1)) hRk_mem
        hQp_mem (MemSobolev.zero hs₀_pos.le) (hconvQ.2.2.1.comp (tendsto_add_atTop_nat 1)) hRk_tend
      ext i j
      have ht1 := tendsto_entry_of_tendsto_sobolevNorm
        (fun k ↦ (memSobolev_mulMatrix hs₀_gt_half le_rfl (hPk_mem k) (hQ_mem_all (k + 1))).sub
          (memSobolev_mulMatrix hs₀_gt_half le_rfl hTDp_s₀ hQp_mem)) htPQ i j
      have ht2 := tendsto_entry_of_tendsto_sobolevNorm
        (fun k ↦ (memSobolev_mulMatrix hs₀_gt_half le_rfl (hQ_mem_all (k + 1)) (hRk_mem k)).sub
          (memSobolev_mulMatrix hs₀_gt_half le_rfl hQp_mem (MemSobolev.zero hs₀_pos.le))) htQR i j
      rw [mulMatrix_zero_right] at ht2
      have htQ := tendsto_entry_of_tendsto_sobolevNorm
        (fun k ↦ (hQ_mem_all (k + 1)).sub hQp_mem) (hconvQ.2.2.1.comp (tendsto_add_atTop_nat 1)) i j
      have htLHS : Tendsto (fun k ↦ (mulMatrix (Pk k) (Q (k + 1)) +
            commMatrix (diagMatrix p) (Q (k + 1))) i j) atTop
          (𝓝 (mulMatrix (T + Dp) Qp i j + (p i - p j) * Qp i j)) := by
        simpa only [Pi.add_apply, commMatrix_diagMatrix_left] using
          ht1.add (htQ.const_mul (p i - p j))
      have htLHS' : Tendsto (fun k ↦ (mulMatrix (Pk k) (Q (k + 1)) +
            commMatrix (diagMatrix p) (Q (k + 1))) i j) atTop (𝓝 0) := by
        simpa only [← hstep_id, Pi.zero_apply] using ht2
      have heq0 : mulMatrix (T + Dp) Qp i j + (p i - p j) * Qp i j = 0 :=
        tendsto_nhds_unique htLHS htLHS'
      simp only [Pi.neg_apply, commMatrix_diagMatrix_left]
      linear_combination heq0
    have hDQp_mem : MemSobolev B s₀ (commMatrix (diagMatrix p) Qp) := by
      have heq : commMatrix (diagMatrix p) Qp = -mulMatrix (T + Dp) Qp := by rw [hinter, neg_neg]
      rw [heq]; exact (memSobolev_mulMatrix hs₀_gt_half le_rfl hTDp_s₀ hQp_mem).neg
    have hconj := mulMatrix_conj_diag_of_intertwine hα₀ (hTDp_s₀.mono hα₀_pos.le hs₀_gt.le)
      (hQp_mem.mono hα₀_pos.le hs₀_gt.le) (hQpi_mem.mono hα₀_pos.le hs₀_gt.le) hQpiQp hinter
    have hQp_bd : sobolevNorm B s₀ (Qp - idMatrix d) ≤ C * t ^ (δ / (α - α₀)) := by
      have h1 := hconvQ.2.1
      rw [hθ₀_δ] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right hC₁_le_C (Real.rpow_nonneg hT_pos.le _))
    have hQpi_bd : sobolevNorm B s₀ (Qpinv - idMatrix d) ≤ C * t ^ (δ / (α - α₀)) := by
      have h1 := hconvQi.2.1
      rw [hθ₀_δ] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right hC₁_le_C (Real.rpow_nonneg hT_pos.le _))
    have hDp_bd : sobolevNorm B 0 Dp ≤ C * t := by
      have h1 := hconvD.2.1
      rw [hθ₀_t] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right hC₂_le_C hT_pos.le)
    have hDp_lit : 1 ≤ α - α₀ → sobolevNorm B 0 Dp ≤ C * t ^ (1 / (α - α₀)) := fun hge1 ↦ by
      have hexp : 1 / (α - α₀) ≤ 1 := by rw [div_le_one hα_sub]; exact hge1
      have hpow : t ≤ t ^ (1 / (α - α₀)) := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hT_pos ht_le1 hexp
      exact hDp_bd.trans (mul_le_mul_of_nonneg_left hpow hC_pos.le)
    have hreal : (∀ i, (p i).im = 0) → IsRealMatrix T →
        IsRealMatrix Dp ∧ IsRealMatrix Qp ∧ IsRealMatrix Qpinv := fun hpr hTr ↦
      ⟨hconvD.2.2.2 fun l ↦ ((hl (l + 1) (Nat.succ_pos l)).2.2.2.2.2.2.2.2.2.2.2.2.1 hpr hTr).1,
       hconvQ.2.2.2 fun l hl1 ↦ ((hl l hl1).2.2.2.2.2.2.2.2.2.2.2.2.1 hpr hTr).2.2.2.1,
       hconvQi.2.2.2 fun l hl1 ↦ ((hl l hl1).2.2.2.2.2.2.2.2.2.2.2.2.1 hpr hTr).2.2.2.2.1⟩
    have hQp_small : sobolevNorm B α₀ (Qp - idMatrix d) ≤ 1 / (8 * tameC0 d α₀) := by
      have h1 : sobolevNorm B α₀ (Qp - idMatrix d) ≤ C₁ * θ₀ ^ (-δ) :=
        (sobolevNorm_mono hs₀_gt.le (hQp_mem.sub (memSobolev_idMatrix hs₀_pos.le))).trans hconvQ.2.1
      have hC0_pos : 0 < tameC0 d α₀ := tameC0_pos hα₀
      have hpow : 8 * tameC0 d α₀ * C₁ ≤ θ₀ ^ δ := by
        have h := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hθ₀_unit hδ.le
        rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hδ.ne', Real.rpow_one] at h
      have hinv : θ₀ ^ (-δ) ≤ (8 * tameC0 d α₀ * C₁)⁻¹ := by
        rw [Real.rpow_neg hθ₀_pos.le]
        exact inv_anti₀ (by positivity) hpow
      calc sobolevNorm B α₀ (Qp - idMatrix d) ≤ C₁ * θ₀ ^ (-δ) := h1
        _ ≤ C₁ * (8 * tameC0 d α₀ * C₁)⁻¹ := mul_le_mul_of_nonneg_left hinv hC₁_pos.le
        _ = 1 / (8 * tameC0 d α₀) := by field_simp [hC0_pos.ne', hC₁_pos.ne']
    have hunitary : (∀ i, (p i).im = 0) → IsRealMatrix T → IsSymmMatrix T →
        let U := unitaryMatrixOf B Qp
        MemSobolev B s₀ U ∧ IsRealMatrix U ∧
        mulMatrix (transposeMatrix U) U = idMatrix d ∧
        mulMatrix U (transposeMatrix U) = idMatrix d ∧
        mulMatrix (T + Dp) U = -commMatrix (diagMatrix p) U ∧
        mulMatrix (transposeMatrix U) (mulMatrix (T + Dp + diagMatrix p) U) = diagMatrix p ∧
        mulMatrix (mulMatrix (transposeMatrix U) (T + Dp + diagMatrix p)) U = diagMatrix p ∧
        sobolevNorm B s₀ (U - idMatrix d) ≤ C * t ^ (δ / (α - α₀)) := by
      intro hpr hTr hTsym
      have hDp_sym : IsSymmMatrix Dp := by
        obtain ⟨b, hb⟩ := memDiagInf_iff_exists_diagOfElem.mp hDp_diag
        rw [hb]; exact isSymmMatrix_diagOfElem b
      have hTDp_sym : IsSymmMatrix (T + Dp) := by
        ext i j; simp only [transposeMatrix_apply, Pi.add_apply]
        rw [← transposeMatrix_apply T, ← transposeMatrix_apply Dp, hTsym, hDp_sym]
      have hup := unitary_upgrade_of_intertwine hα₀ hs₀_gt.le (hTDp_s₀.mono hα₀_pos.le hs₀_gt.le)
        hTDp_sym hQp_mem (hQpi_mem.mono hα₀_pos.le hs₀_gt.le) (hreal hpr hTr).2.1 hQpiQp hQpQpi
        hp.injective hinter hQp_small
      have hU_bd : sobolevNorm B s₀ (unitaryMatrixOf B Qp - idMatrix d) ≤
          C * t ^ (δ / (α - α₀)) := by
        have h1 := hup.2.2.2.2.2.2.2.1
        have h2 : (8 + tameK1 d α₀ s₀) * sobolevNorm B s₀ (Qp - idMatrix d) ≤
            (8 + tameK1 d α₀ s₀) * (C₁ * t ^ (δ / (α - α₀))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by linarith)
          simpa only [hθ₀_δ] using hconvQ.2.1
        have h3 : (8 + tameK1 d α₀ s₀) * C₁ ≤ C := le_max_left _ _
        calc sobolevNorm B s₀ (unitaryMatrixOf B Qp - idMatrix d)
            ≤ (8 + tameK1 d α₀ s₀) * sobolevNorm B s₀ (Qp - idMatrix d) := h1
          _ ≤ (8 + tameK1 d α₀ s₀) * (C₁ * t ^ (δ / (α - α₀))) := h2
          _ = ((8 + tameK1 d α₀ s₀) * C₁) * t ^ (δ / (α - α₀)) := by ring
          _ ≤ C * t ^ (δ / (α - α₀)) :=
              mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hT_pos.le _)
      exact ⟨hup.1, hup.2.1, hup.2.2.1, hup.2.2.2.1, hup.2.2.2.2.1, hup.2.2.2.2.2.1,
        hup.2.2.2.2.2.2.1, hU_bd⟩
    exact ⟨Qp, Qpinv, Dp, hQp_mem, hQpi_mem, hDp_diag, hQpiQp, hQpQpi, hDQp_mem, hinter,
      hconj.1, hconj.2, hQp_bd, hQpi_bd, hDp_bd, hDp_lit, hreal, hunitary⟩

end MainTheorem1

/-! ### 2. Sharp regularity remark (Remark 2.1, `\eqref{sharpt}`) and erratum counterexample -/

section RemarkAndErratum

/-- Quantitative regularity threshold: for any `s > d / 2 + τ`, there exist parameters
`δ > 0`, `α₀ > d / 2`, and `α > α₀ + τ + 7δ` such that `α + 4δ ≤ s`. -/
theorem exists_params_of_gt_half_dim_add_tau {d : ℕ} {τ s : ℝ}
    (hs : (d : ℝ) / 2 + τ < s) :
    ∃ δ α₀ α : ℝ, 0 < δ ∧ (d : ℝ) / 2 < α₀ ∧ α₀ + τ + 7 * δ < α ∧ α + 4 * δ ≤ s := by
  set ζ : ℝ := s - (d : ℝ) / 2 - τ
  have hζ : 0 < ζ := by dsimp only [ζ]; linarith
  refine ⟨ζ / 1000, (d : ℝ) / 2 + ζ / 100, (d : ℝ) / 2 + τ + ζ / 10, by linarith, by linarith,
    by linarith, ?_⟩
  dsimp only [ζ]; linarith

private lemma isDistalSeq_linear_fin1_general {τ γ : ℝ} (hτ : 0 < τ) (hγ_pos : 0 < γ)
    (hγ_le : γ ≤ 1) :
    IsDistalSeq ((Fin 1 → ℤ) →ᵇ ℂ) τ γ (fun i : Fin 1 → ℤ ↦ (i 0 : ℂ)) := by
  refine ⟨hτ, hγ_pos, fun k hk ↦ ?_⟩
  have hk0 : k 0 ≠ 0 := fun h0 ↦ hk (funext fun v ↦ by fin_cases v; exact h0)
  have hnorm_k : ‖k‖ = |(k 0 : ℝ)| := by
    rw [Pi.norm_def, Finset.univ_unique]; simp [Int.norm_eq_abs]
  have hk1 : (1 : ℝ) ≤ ‖k‖ := one_le_norm_of_ne_zero hk
  refine ⟨fun i ↦ ?_, BoundedContinuousFunction.const _ ((k 0 : ℂ)⁻¹), fun i ↦ ?_, ?_⟩
  · simp only [Pi.sub_apply, Int.cast_sub]; ring_nf
    exact Int.cast_ne_zero.mpr hk0
  · change (BoundedContinuousFunction.const (Fin 1 → ℤ) ((k 0 : ℂ)⁻¹)) i = _
    simp only [BoundedContinuousFunction.const_apply, Pi.sub_apply, Int.cast_sub]
    congr 1; ring
  · rw [BoundedContinuousFunction.norm_const_eq, norm_inv, Complex.norm_intCast]
    have hinv_le1 : (|(k 0 : ℝ)|)⁻¹ ≤ 1 := by
      rw [← hnorm_k]; exact inv_le_one_of_one_le₀ hk1
    have h1_le_γ : 1 ≤ γ⁻¹ := (one_le_inv₀ hγ_pos).mpr hγ_le
    have h1_le_kτ : 1 ≤ ‖k‖ ^ τ := Real.one_le_rpow hk1 hτ.le
    calc (|(k 0 : ℝ)|)⁻¹ ≤ 1 := hinv_le1
      _ = 1 * 1 := (one_mul 1).symm
      _ ≤ γ⁻¹ * ‖k‖ ^ τ := mul_le_mul h1_le_γ h1_le_kτ zero_le_one (inv_nonneg.mpr hγ_pos.le)

/-- Counterexample to the superlinear `‖D_+‖_0` exponent `1 / (α - α₀)` when `0 < α - α₀ < 1` in
inverse-spectral reducibility: at `d = 1`, `B = (Fin 1 → ℤ) →ᵇ ℂ`, `p(i) = i 0`,
`α₀ = 3 / 4`, `τ = 1 / 10`, `γ = 1`, `δ = 1 / 100`, `α = 1` (so `α - α₀ = 1 / 4`,
`1 / (α - α₀) = 4`), taking real symmetric `T = ε I` refutes any uniform bound
`‖D_+‖_0 ≤ C ‖T‖_{α + 4δ}^{1 / (α - α₀)}`. -/
theorem not_mthm1_literal_Dplus_exponent_fin1 :
    let B := (Fin 1 → ℤ) →ᵇ ℂ
    let p : (Fin 1 → ℤ) → ℂ := fun i ↦ (i 0 : ℂ)
    let δ : ℝ := 1 / 100
    let α₀ : ℝ := 3 / 4
    let τ : ℝ := 1 / 10
    let γ : ℝ := 1
    let α : ℝ := 1
    (0 < δ ∧ (1 : ℝ) / 2 < α₀ ∧ 0 < τ ∧ 0 < γ ∧ α₀ + τ + 7 * δ < α ∧ IsDistalSeq B τ γ p) ∧
    ¬ ∃ ε₀ > 0, ∃ C > 0, ∀ T : (Fin 1 → ℤ) → (Fin 1 → ℤ) → ℂ,
      MemSobolev B (α + 4 * δ) T → IsRealMatrix T → IsSymmMatrix T →
      sobolevNorm B (α + 4 * δ) T ≤ ε₀ →
      ∃ Qp Dp : (Fin 1 → ℤ) → (Fin 1 → ℤ) → ℂ,
        MemSobolev B (α - τ - 7 * δ) Qp ∧ MemDiagInf B Dp ∧
        mulMatrix (T + Dp) Qp = -commMatrix (diagMatrix p) Qp ∧
        sobolevNorm B (α - τ - 7 * δ) (Qp - idMatrix 1) ≤
          C * sobolevNorm B (α + 4 * δ) T ^ (δ / (α - α₀)) ∧
        sobolevNorm B 0 Dp ≤ C * sobolevNorm B (α + 4 * δ) T ^ (1 / (α - α₀)) := by
  intro B p δ α₀ τ γ α
  refine ⟨⟨by norm_num [δ], by norm_num [α₀], by norm_num [τ], by norm_num [γ],
    by norm_num [α₀, τ, δ, α], isDistalSeq_linear_fin1_general (by norm_num) zero_lt_one le_rfl⟩,
    ?_⟩
  rintro ⟨ε₀, hε₀, C, hC, hmain⟩
  set ε : ℝ := min ε₀ (min (1 / 2) (min ((2 * C) ^ (-(25 : ℝ))) ((2 * C) ^ (-(1 / 3 : ℝ)))))
  have hε_pos : 0 < ε := lt_min hε₀ (lt_min (by norm_num)
    (lt_min (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos (by positivity) _)))
  have hε_le_ε₀ : ε ≤ ε₀ := min_le_left _ _
  have hε_le_q : ε ≤ (2 * C) ^ (-(25 : ℝ)) :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hε_le_d : ε ≤ (2 * C) ^ (-(1 / 3 : ℝ)) :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  let T : (Fin 1 → ℤ) → (Fin 1 → ℤ) → ℂ := (ε : ℂ) • idMatrix 1
  have hT_mem : MemSobolev B (α + 4 * δ) T :=
    (memSobolev_idMatrix (by norm_num [α, δ])).smul (ε : ℂ)
  have hT_real : IsRealMatrix T := fun i j ↦ by
    by_cases hij : i = j <;> simp [T, hij]
  have hT_sym : IsSymmMatrix T := by
    ext i j; simp [T, eq_comm]
  have hT_norm : sobolevNorm B (α + 4 * δ) T = ε := by
    rw [show T = (ε : ℂ) • idMatrix 1 from rfl, sobolevNorm_smul, sobolevNorm_idMatrix,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε_pos, mul_one]
  obtain ⟨Qp, Dp, hQp, hDp, hinter, hQ_bd, hD_bd⟩ :=
    hmain T hT_mem hT_real hT_sym (hT_norm.le.trans hε_le_ε₀)
  rw [hT_norm] at hQ_bd hD_bd
  have hexp1 : δ / (α - α₀) = 1 / 25 := by norm_num [δ, α, α₀]
  have hexp2 : 1 / (α - α₀) = 4 := by norm_num [α, α₀]
  rw [hexp1] at hQ_bd
  rw [hexp2] at hD_bd
  have hQ_lt1 : sobolevNorm B (α - τ - 7 * δ) (Qp - idMatrix 1) ≤ 1 / 2 := by
    have hpow := Real.rpow_le_rpow hε_pos.le hε_le_q (by norm_num : (0 : ℝ) ≤ 1 / 25)
    rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * C),
      show (-(25 : ℝ)) * (1 / 25) = -1 by norm_num, Real.rpow_neg_one] at hpow
    calc sobolevNorm B (α - τ - 7 * δ) (Qp - idMatrix 1) ≤ C * ε ^ (1 / 25 : ℝ) := hQ_bd
      _ ≤ C * (2 * C)⁻¹ := mul_le_mul_of_nonneg_left hpow hC.le
      _ = 1 / 2 := by field_simp [hC.ne']
  have hQp00_ne : Qp 0 0 ≠ 0 := by
    intro h0
    have h1 := norm_entry_le_sobolevNorm (hQp.sub (memSobolev_idMatrix (by norm_num [α, τ, δ]))) 0 0
    simp only [Pi.sub_apply, h0, idMatrix_apply, ↓reduceIte, zero_sub, norm_neg, norm_one,
      sub_self, japaneseBracket_zero, Real.one_rpow, mul_one] at h1
    exact absurd (h1.trans hQ_lt1) (by norm_num)
  have h00 := congrFun (congrFun hinter 0) 0
  have hTDp_diag : T + Dp = diagMatrix fun i ↦ (ε : ℂ) + Dp i i := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [T]
    · have h0 := congrFun (congrFun hDp.2 i) j
      have hDp0 : Dp i j = 0 := by simpa [mainDiag_apply, hij] using h0.symm
      simp [T, hij, hDp0]
  rw [hTDp_diag, mulMatrix_diagMatrix_left] at h00
  simp only [Pi.neg_apply, commMatrix_diagMatrix_left, sub_self, zero_mul, neg_zero] at h00
  have hDp00 : (ε : ℂ) + Dp 0 0 = 0 := (mul_eq_zero.mp h00).resolve_right hQp00_ne
  have hDp00_eq : Dp 0 0 = -(ε : ℂ) := eq_neg_of_add_eq_zero_right hDp00
  have hε_le_Dp : ε ≤ sobolevNorm B 0 Dp := by
    have h1 := norm_entry_le_sobolevNorm (hDp.1 0 le_rfl) 0 0
    simp only [hDp00_eq, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε_pos,
      sub_self, japaneseBracket_zero, Real.one_rpow, mul_one] at h1
    exact h1
  have hε_cube : ε ^ (3 : ℝ) ≤ (2 * C)⁻¹ := by
    have hpow := Real.rpow_le_rpow hε_pos.le hε_le_d (by norm_num : (0 : ℝ) ≤ 3)
    rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * C),
      show -(1 / 3 : ℝ) * 3 = -1 by norm_num, Real.rpow_neg_one] at hpow
    exact hpow
  have hcontra : C * ε ^ (4 : ℝ) ≤ (1 / 2 : ℝ) * ε := by
    have h4 : ε ^ (4 : ℝ) = ε ^ (3 : ℝ) * ε := by
      rw [show (4 : ℝ) = 3 + 1 by norm_num, Real.rpow_add hε_pos, Real.rpow_one]
    rw [h4]
    calc C * (ε ^ (3 : ℝ) * ε) = (C * ε ^ (3 : ℝ)) * ε := by ring
      _ ≤ (C * (2 * C)⁻¹) * ε :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hε_cube hC.le) hε_pos.le
      _ = (1 / 2 : ℝ) * ε := by field_simp [hC.ne']
  linarith

end RemarkAndErratum

end Papers.arxiv_2201_07405
end
