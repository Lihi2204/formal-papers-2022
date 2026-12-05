module

public import Papers.arxiv_2201_07405.DirectIteration
public import Papers.arxiv_2201_07405.MainInverse

/-!
# Direct Reducibility (Theorem 2.2, `\label{mthm2}`), Graded Direct Scheme, and Erratum

Convergence of the graded-algebra and fixed-algebra direct Nash–Moser iteration schemes
(Theorem 2.2, `\label{mthm2}`), together with the unitary upgrade for real symmetric perturbations
and the statement-level counterexample for the literal `‖D_+‖_0` exponent `1 / (α - α₀)` when
`0 < α - α₀ < 1`.

## Main declarations

- **Graded direct reducibility**: `Papers.«arxiv-2201.07405».main_theorem_direct_graded`.
- **Direct reducibility (Theorem 2.2, `\label{mthm2}`)**:
  `Papers.«arxiv-2201.07405».main_theorem_direct`.
- **Source-erratum counterexample (`‖D_+‖_0` exponent)**:
  `Papers.«arxiv-2201.07405».not_mthm2_literal_Dplus_exponent_fin1`.

## Source correspondence

- `main.tex`:
  - Section 2.4, Theorem 2.2 (`\label{mthm2}`) and Section 6, Proof of Theorem 2.2
    (lines 303–331, 2028–2063): `main_theorem_direct_graded`, `main_theorem_direct`.

## Formalization notes

- In Theorem 2.2 (`\label{mthm2}`, line 321), the diagonal shift bound is written as
  `‖D_+‖_0 ≤ C ‖T‖_{α + 4δ}^{1 / (α - α₀)}`, whereas the calibration
  `‖T‖_{α + 4δ} = θ₀^{α₀ - α}` yields exponent `1`. When `0 < α - α₀ < 1`, the exponent
  `1 / (α - α₀)` exceeds `1` and fails for `T = ε I` as `ε → 0`
  (`not_mthm2_literal_Dplus_exponent_fin1`). The repaired bound `‖D_+‖_0 ≤ C ‖T‖_{α + 4δ}` holds
  unconditionally and implies the literal exponent whenever `1 ≤ α - α₀`.
-/

@[expose] public section

open scoped BoundedContinuousFunction Topology
open Filter

namespace Papers.arxiv_2201_07405

/-! ### 1. Graded Direct Reducibility and Main Theorem 2 (Theorem 2.2, `\label{mthm2}`) -/

section MainTheorem2

/-- Graded-algebra direct Nash–Moser reducibility across a contractive chain `B_0 → B_1 → ⋯`
mapping contractively into a limit sequence Banach algebra `B_lim` (specializing to both
fixed-algebra direct reducibility and contracting-strip meromorphic potentials). -/
theorem main_theorem_direct_graded {d : ℕ} {B : ℕ → Type*} {B_lim : Type*}
    [∀ k, NormedCommRing (B k)] [∀ k, NormedAlgebra ℂ (B k)]
    [∀ k, CompleteSpace (B k)] [∀ k, NormOneClass (B k)]
    [∀ k, TransInvSeqBanachAlgebra d (B k)]
    [NormedCommRing B_lim] [NormedAlgebra ℂ B_lim] [CompleteSpace B_lim]
    [NormOneClass B_lim] [TransInvSeqBanachAlgebra d B_lim]
    (ι : ∀ k, B k →ₐ[ℂ] B (k + 1))
    (hι_seq : ∀ k (a : B k) (i : Fin d → ℤ),
      TransInvSeqBanachAlgebra.toSeq (ι k a) i = TransInvSeqBanachAlgebra.toSeq a i)
    (hι_norm : ∀ k (a : B k), ‖ι k a‖ ≤ ‖a‖)
    (ρ : ∀ k, B k →ₐ[ℂ] B_lim)
    (hρ_seq : ∀ k (a : B k) (i : Fin d → ℤ),
      TransInvSeqBanachAlgebra.toSeq (ρ k a) i = TransInvSeqBanachAlgebra.toSeq a i)
    (hρ_norm : ∀ k (a : B k), ‖ρ k a‖ ≤ ‖a‖)
    {δ α₀ τ α : ℝ} (hδ : 0 < δ) (hα₀ : (d : ℝ) / 2 < α₀) (hτ : 0 < τ)
    (hα : α₀ + τ + 7 * δ < α) :
    ∃ C > 0, ∀ {γ η C_dist : ℝ}, 0 < γ → 0 < η → 1 ≤ C_dist → ∃ ε₀ > 0,
      ∀ {p : (Fin d → ℤ) → ℂ} {T : (Fin d → ℤ) → (Fin d → ℤ) → ℂ},
        (∀ k : ℕ, ∀ D' : (Fin d → ℤ) → (Fin d → ℤ) → ℂ,
          MemDiagInf (B k) D' → sobolevNorm (B k) 0 D' ≤ η →
          IsDistalSeq (B (k + 1)) τ (γ / (C_dist * (2 : ℝ) ^ k)) (fun i ↦ p i + D' i i)) →
        MemSobolev (B 0) (α + 4 * δ) T → sobolevNorm (B 0) (α + 4 * δ) T ≤ ε₀ →
        ∃ Qp Qpinv Dp : (Fin d → ℤ) → (Fin d → ℤ) → ℂ,
          MemSobolev B_lim (α - τ - 7 * δ) Qp ∧
          MemSobolev B_lim (α - τ - 7 * δ) Qpinv ∧
          MemDiagInf B_lim Dp ∧
          mulMatrix Qpinv Qp = idMatrix d ∧
          mulMatrix Qp Qpinv = idMatrix d ∧
          MemSobolev B_lim (α - τ - 7 * δ) (commMatrix (diagMatrix p) Qp) ∧
          mulMatrix (T - Dp) Qp = -commMatrix (diagMatrix fun i ↦ p i + Dp i i) Qp ∧
          mulMatrix Qpinv (mulMatrix (T + diagMatrix p) Qp) = diagMatrix p + Dp ∧
          mulMatrix (mulMatrix Qpinv (T + diagMatrix p)) Qp = diagMatrix p + Dp ∧
          sobolevNorm B_lim (α - τ - 7 * δ) (Qp - idMatrix d) ≤
            C * sobolevNorm (B 0) (α + 4 * δ) T ^ (δ / (α - α₀)) ∧
          sobolevNorm B_lim (α - τ - 7 * δ) (Qpinv - idMatrix d) ≤
            C * sobolevNorm (B 0) (α + 4 * δ) T ^ (δ / (α - α₀)) ∧
          sobolevNorm B_lim 0 Dp ≤ C * sobolevNorm (B 0) (α + 4 * δ) T ∧
          sobolevNorm B_lim 0 Dp ≤ η ∧
          sobolevNorm B_lim α₀ (Qp - idMatrix d) ≤ 1 / (8 * tameC0 d α₀) ∧
          (1 ≤ α - α₀ →
            sobolevNorm B_lim 0 Dp ≤ C * sobolevNorm (B 0) (α + 4 * δ) T ^ (1 / (α - α₀))) ∧
          ((∀ i, (p i).im = 0) → IsRealMatrix T →
            IsRealMatrix Dp ∧ IsRealMatrix Qp ∧ IsRealMatrix Qpinv) := by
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
  have hC₁_le_C : C₁ ≤ C :=
    (le_mul_of_one_le_left hC₁_pos.le (by linarith)).trans (le_max_left _ _)
  have hC₂_le_C : C₂ ≤ C := le_max_right _ _
  have hC_pos : 0 < C := hC₂_pos.trans_le hC₂_le_C
  refine ⟨C, hC_pos, fun {γ η C_dist} hγ hη hC_dist ↦ ?_⟩
  set α₁ : ℝ := 2 * α + δ
  obtain ⟨C_iter, _, hiter⟩ := nashMoser_iteration_direct_graded (d := d) ι hι_seq hι_norm
    hα₀ hτ hγ hδ hα (le_rfl : 2 * α + δ ≤ α₁) hη hC_dist
  set C_unit : ℝ := (8 * tameC0 d α₀ * C₁) ^ (1 / δ)
  set C_req : ℝ := max 1 (max C_iter C_unit)
  have hC_req_ge1 : 1 ≤ C_req := le_max_left _ _
  have hC_req_pos : 0 < C_req := zero_lt_one.trans_le hC_req_ge1
  set ε₀ : ℝ := min 1 (min (η / C) (C_req ^ (α₀ - α)))
  have hε₀_pos : 0 < ε₀ := lt_min zero_lt_one (lt_min (div_pos hη hC_pos)
    (Real.rpow_pos_of_pos hC_req_pos _))
  refine ⟨ε₀, hε₀_pos, fun {p T} hp_pert hT0_mem hT_le ↦ ?_⟩
  have hT_lim : MemSobolev B_lim (α + 4 * δ) T :=
    memSobolev_of_algHom (ρ 0) (hρ_seq 0) (hρ_norm 0) hT0_mem
  rcases eq_or_lt_of_le (sobolevNorm_nonneg (B := B 0) (α + 4 * δ) T) with hT0 | hT_pos
  · have hTz : T = 0 := eq_zero_of_sobolevNorm_eq_zero hT0_mem hT0.symm
    subst hTz
    have hI_s₀ : MemSobolev B_lim s₀ (idMatrix d) := memSobolev_idMatrix hs₀_pos.le
    have hcomm0 : commMatrix (diagMatrix p) (idMatrix d) = 0 := by
      ext i j; by_cases hij : i = j <;> simp [commMatrix_diagMatrix_left, hij]
    have hI_diag_I : mulMatrix (idMatrix d) (mulMatrix (0 + diagMatrix p) (idMatrix d)) =
        diagMatrix p + 0 := by
      rw [zero_add, add_zero, mulMatrix_idMatrix_left, mulMatrix_idMatrix_right]
    have hI_diag_I2 : mulMatrix (mulMatrix (idMatrix d) (0 + diagMatrix p)) (idMatrix d) =
        diagMatrix p + 0 := by
      rw [zero_add, add_zero, mulMatrix_idMatrix_left, mulMatrix_idMatrix_right]
    refine ⟨idMatrix d, idMatrix d, 0, hI_s₀, hI_s₀, memDiagInf_zero,
      mulMatrix_idMatrix_left _, mulMatrix_idMatrix_left _,
      by rw [hcomm0]; exact MemSobolev.zero hs₀_pos.le,
      by simp [hcomm0], hI_diag_I, hI_diag_I2,
      by simp [Real.zero_rpow (div_pos hδ hα_sub).ne'],
      by simp [Real.zero_rpow (div_pos hδ hα_sub).ne'],
      by simp, by simpa only [sobolevNorm_zero] using hη.le,
      by simp [(tameC0_pos hα₀).le],
      fun _ ↦ by simp [Real.zero_rpow (inv_ne_zero hα_sub.ne')],
      fun _ _ ↦ ⟨isRealMatrix_zero, isRealMatrix_idMatrix, isRealMatrix_idMatrix⟩⟩
  · set t : ℝ := sobolevNorm (B 0) (α + 4 * δ) T
    have ht_le1 : t ≤ 1 := hT_le.trans (min_le_left _ _)
    have ht_le_η : t ≤ η / C := hT_le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have ht_le_C : t ≤ C_req ^ (α₀ - α) := hT_le.trans ((min_le_right _ _).trans (min_le_right _ _))
    set θ₀ : ℝ := t ^ (-(1 / (α - α₀)))
    have hθ₀_ge : C_req ≤ θ₀ := by
      have h1 := Real.rpow_le_rpow_of_nonpos hT_pos ht_le_C
        (neg_nonpos.mpr (one_div_nonneg.mpr hα_sub.le))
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
    have hT_chain := fun k ↦ memSobolev_and_norm_le_chain ι hι_seq hι_norm hT0_mem k
    obtain ⟨W, R, Q, Qinv, Vinv, Dstep, hQ0, hQi0, _, _, hl⟩ :=
      hiter hθ₀_iter hp_pert (fun k ↦ (hT_chain k).1)
        (fun k ↦ (hT_chain k).2.trans (le_of_eq hθ₀_t.symm))
    have hs₀_mem : s₀ ∈ Set.Icc α₀ α₁ := ⟨hs₀_gt.le, by dsimp only [s₀, α₁]; linarith⟩
    have hQ_lim : ∀ l, 1 ≤ l → MemSobolev B_lim s₀ (Q l) := fun l hl1 ↦
      memSobolev_of_algHom (ρ l) (hρ_seq l) (hρ_norm l)
        ((hl l hl1).2.2.2.2.2.2.2.2.2.2.2.2.2 s₀ hs₀_mem).2.2.2.2.2.2.1
    have hQi_lim : ∀ l, 1 ≤ l → MemSobolev B_lim s₀ (Qinv l) := fun l hl1 ↦
      memSobolev_of_algHom (ρ l) (hρ_seq l) (hρ_norm l)
        ((hl l hl1).2.2.2.2.2.2.2.2.2.2.2.2.2 s₀ hs₀_mem).2.2.2.2.2.2.2.1
    have hQ_diff_lim : ∀ l, 1 ≤ l →
        sobolevNorm B_lim s₀ (Q l - Q (l - 1)) ≤ scaleTheta θ₀ Θ (l - 1) ^ (-δ) := fun l hl1 ↦ by
      have hstep_bds := (hl l hl1).2.2.2.2.2.2.2.2.2.2.2.2.2 s₀ hs₀_mem
      have hQprev : MemSobolev (B l) s₀ (Q (l - 1)) := by
        rcases eq_or_lt_of_le (Nat.zero_le (l - 1)) with h0 | hpos
        · rw [← h0, hQ0]; exact memSobolev_idMatrix hs₀_pos.le
        · have hm := ((hl (l - 1) hpos).2.2.2.2.2.2.2.2.2.2.2.2.2 s₀ hs₀_mem).2.2.2.2.2.2.1
          have heq : (l - 1) + 1 = l := Nat.sub_add_cancel hl1
          exact heq ▸ memSobolev_of_algHom (ι (l - 1)) (hι_seq (l - 1)) (hι_norm (l - 1)) hm
      have hle := sobolevNorm_le_of_algHom (ρ l) (hρ_seq l) (hρ_norm l)
        (hstep_bds.2.2.2.2.2.2.1.sub hQprev)
      have hbd := hstep_bds.2.2.2.2.2.2.2.2.2.2.2
      rw [show s₀ - α + τ + 6 * δ = -δ by dsimp only [s₀]; ring] at hbd
      exact hle.trans hbd
    have hQi_diff_lim : ∀ l, 1 ≤ l →
        sobolevNorm B_lim s₀ (Qinv l - Qinv (l - 1)) ≤ scaleTheta θ₀ Θ (l - 1) ^ (-δ) :=
      fun l hl1 ↦ by
      have hstep_bds := (hl l hl1).2.2.2.2.2.2.2.2.2.2.2.2.2 s₀ hs₀_mem
      have hQiprev : MemSobolev (B l) s₀ (Qinv (l - 1)) := by
        rcases eq_or_lt_of_le (Nat.zero_le (l - 1)) with h0 | hpos
        · rw [← h0, hQi0]; exact memSobolev_idMatrix hs₀_pos.le
        · have hm := ((hl (l - 1) hpos).2.2.2.2.2.2.2.2.2.2.2.2.2 s₀ hs₀_mem).2.2.2.2.2.2.2.1
          have heq : (l - 1) + 1 = l := Nat.sub_add_cancel hl1
          exact heq ▸ memSobolev_of_algHom (ι (l - 1)) (hι_seq (l - 1)) (hι_norm (l - 1)) hm
      have hle := sobolevNorm_le_of_algHom (ρ l) (hρ_seq l) (hρ_norm l)
        (hstep_bds.2.2.2.2.2.2.2.1.sub hQiprev)
      have hbd := hstep_bds.2.2.2.2.2.2.2.2.2.2.1
      rw [show s₀ - α + τ + 6 * δ = -δ by dsimp only [s₀]; ring] at hbd
      exact hle.trans hbd
    have hconvQ := converge_telescoping_matrix (B := B_lim) hs₀_pos.le hδ hθ₀_ge1 hΘ1 hQ0
      hQ_lim hQ_diff_lim
    have hconvQi := converge_telescoping_matrix (B := B_lim) hs₀_pos.le hδ hθ₀_ge1 hΘ1 hQi0
      hQi_lim hQi_diff_lim
    have hconvD := converge_diag_series (B := B_lim) (by linarith : α₀ < α) hθ₀_ge1 hΘ1
      (fun l ↦ memDiagInf_of_algHom (ρ (l + 1)) (hρ_seq (l + 1)) (hρ_norm (l + 1))
        (hl (l + 1) (Nat.succ_pos l)).2.2.2.2.2.1)
      (fun l ↦ (sobolevNorm_le_of_algHom (ρ (l + 1)) (hρ_seq (l + 1)) (hρ_norm (l + 1))
        ((hl (l + 1) (Nat.succ_pos l)).2.2.2.2.2.1.1 0 le_rfl)).trans
        (hl (l + 1) (Nat.succ_pos l)).2.2.2.2.2.2.1)
    set Qp := idMatrix d + matrixSeries fun n : ℕ ↦ Q (n + 1) - Q n
    set Qpinv := idMatrix d + matrixSeries fun n : ℕ ↦ Qinv (n + 1) - Qinv n
    set Dp := matrixSeries Dstep
    have hQp_mem : MemSobolev B_lim s₀ Qp := hconvQ.1
    have hQpi_mem : MemSobolev B_lim s₀ Qpinv := hconvQi.1
    have hDp_diag : MemDiagInf B_lim Dp := hconvD.1
    have hQpiQp : mulMatrix Qpinv Qp = idMatrix d := by
      have hmul_tend := tendsto_sobolevNorm_mulMatrix (B := B_lim) hs₀_gt_half
        (fun k ↦ hQi_lim (k + 1) (Nat.succ_pos k)) (fun k ↦ hQ_lim (k + 1) (Nat.succ_pos k))
        hQpi_mem hQp_mem
        (hconvQi.2.2.1.comp (tendsto_add_atTop_nat 1))
        (hconvQ.2.2.1.comp (tendsto_add_atTop_nat 1))
      have hconst : ∀ k, mulMatrix (Qinv (k + 1)) (Q (k + 1)) = idMatrix d :=
        fun k ↦ (hl (k + 1) (Nat.succ_pos k)).2.2.2.1
      have hzero : sobolevNorm B_lim s₀ (idMatrix d - mulMatrix Qpinv Qp) = 0 := by
        have ht : Tendsto (fun _ : ℕ ↦ sobolevNorm B_lim s₀ (idMatrix d - mulMatrix Qpinv Qp))
            atTop (𝓝 0) := by simpa only [hconst] using hmul_tend
        exact tendsto_nhds_unique tendsto_const_nhds ht
      exact (sub_eq_zero.mp (eq_zero_of_sobolevNorm_eq_zero
        ((memSobolev_idMatrix hs₀_pos.le).sub (memSobolev_mulMatrix hs₀_gt_half le_rfl
          hQpi_mem hQp_mem)) hzero)).symm
    have hQpQpi : mulMatrix Qp Qpinv = idMatrix d := by
      have hmul_tend := tendsto_sobolevNorm_mulMatrix (B := B_lim) hs₀_gt_half
        (fun k ↦ hQ_lim (k + 1) (Nat.succ_pos k)) (fun k ↦ hQi_lim (k + 1) (Nat.succ_pos k))
        hQp_mem hQpi_mem
        (hconvQ.2.2.1.comp (tendsto_add_atTop_nat 1))
        (hconvQi.2.2.1.comp (tendsto_add_atTop_nat 1))
      have hconst : ∀ k, mulMatrix (Q (k + 1)) (Qinv (k + 1)) = idMatrix d :=
        fun k ↦ (hl (k + 1) (Nat.succ_pos k)).2.2.2.2.1
      have hzero : sobolevNorm B_lim s₀ (idMatrix d - mulMatrix Qp Qpinv) = 0 := by
        have ht : Tendsto (fun _ : ℕ ↦ sobolevNorm B_lim s₀ (idMatrix d - mulMatrix Qp Qpinv))
            atTop (𝓝 0) := by simpa only [hconst] using hmul_tend
        exact tendsto_nhds_unique tendsto_const_nhds ht
      exact (sub_eq_zero.mp (eq_zero_of_sobolevNorm_eq_zero
        ((memSobolev_idMatrix hs₀_pos.le).sub (memSobolev_mulMatrix hs₀_gt_half le_rfl
          hQp_mem hQpi_mem)) hzero)).symm
    have hT_s₀ : MemSobolev B_lim s₀ T := hT_lim.mono hs₀_pos.le (by dsimp only [s₀]; linarith)
    have hDp_s₀ : MemSobolev B_lim s₀ Dp := hDp_diag.1 s₀ hs₀_pos.le
    have hTsubDp_s₀ : MemSobolev B_lim s₀ (T - Dp) := hT_s₀.sub hDp_s₀
    have hTQ_eq : mulMatrix T Qp + commMatrix (diagMatrix p) Qp = mulMatrix Qp Dp := by
      let Sk : ℕ → (Fin d → ℤ) → (Fin d → ℤ) → ℂ := fun k ↦
        ∑ i ∈ Finset.range (k + 1), smoothPiece T θ₀ Θ i
      let Dk : ℕ → (Fin d → ℤ) → (Fin d → ℤ) → ℂ := fun k ↦
        ∑ i ∈ Finset.range (k + 1), Dstep i
      have hSk_mem : ∀ k, MemSobolev B_lim s₀ (Sk k) := fun k ↦
        (memSobolev_finset_sum (Finset.range (k + 1)) hs₀_pos.le _
          fun i _ ↦ memSobolev_smoothPiece θ₀ Θ hT_lim.memToeplitz hs₀_pos.le i).1
      have hDk_mem : ∀ k, MemSobolev B_lim s₀ (Dk k) := fun k ↦
        (memSobolev_finset_sum (Finset.range (k + 1)) hs₀_pos.le _ fun i _ ↦
          (memDiagInf_of_algHom (ρ (i + 1)) (hρ_seq (i + 1)) (hρ_norm (i + 1))
            (hl (i + 1) (Nat.succ_pos i)).2.2.2.2.2.1).1 s₀ hs₀_pos.le).1
      have hRk_mem : ∀ k, MemSobolev B_lim s₀ (R (k + 1)) := fun k ↦
        memSobolev_of_algHom (ρ (k + 1)) (hρ_seq (k + 1)) (hρ_norm (k + 1))
          ((hl (k + 1) (Nat.succ_pos k)).2.2.2.2.2.2.2.2.2.2.2.2.2 s₀ hs₀_mem).2.2.2.2.1
      have hSk_tend : Tendsto (fun k ↦ sobolevNorm B_lim s₀ (Sk k - T)) atTop (𝓝 0) :=
        tendsto_smoothPiece_sum_sub hα₀ hτ hδ hα hθ₀_ge1 hΘ1 hT_lim
      have hRk_tend : Tendsto (fun k ↦ sobolevNorm B_lim s₀ (R (k + 1))) atTop (𝓝 0) :=
        squeeze_zero (fun _ ↦ sobolevNorm_nonneg _ _) (fun k ↦
          (sobolevNorm_le_of_algHom (ρ (k + 1)) (hρ_seq (k + 1)) (hρ_norm (k + 1))
            ((hl (k + 1) (Nat.succ_pos k)).2.2.2.2.2.2.2.2.2.2.2.2.2 s₀ hs₀_mem).2.2.2.2.1).trans
          ((hl (k + 1) (Nat.succ_pos k)).2.2.2.2.2.2.2.2.2.2.2.2.2 s₀ hs₀_mem).2.2.2.2.2.1)
          ((tendsto_scaleTheta_rpow_neg hθ₀_ge1 hΘ1
            (by dsimp only [s₀]; linarith : s₀ - α < 0)).comp
            (tendsto_add_atTop_nat 1))
      have hEk_tend :
          Tendsto (fun k ↦ sobolevNorm B_lim s₀ ((Dk k + R (k + 1)) - Dp)) atTop (𝓝 0) := by
        have htD := (hconvD.2.2.1 s₀ hs₀_pos.le).comp (tendsto_add_atTop_nat 1)
        refine squeeze_zero (fun _ ↦ sobolevNorm_nonneg _ _) (fun k ↦ ?_)
          (by simpa only [add_zero] using htD.add hRk_tend)
        rw [show (Dk k + R (k + 1)) - Dp = (Dk k - Dp) + R (k + 1) by abel]
        exact sobolevNorm_add_le ((hDk_mem k).sub hDp_s₀) (hRk_mem k)
      have hstep_id : ∀ k, mulMatrix (Sk k) (Q (k + 1)) + commMatrix (diagMatrix p) (Q (k + 1)) =
          mulMatrix (Q (k + 1)) (Dk k + R (k + 1)) := fun k ↦ by
        have hlk := hl (k + 1) (Nat.succ_pos k)
        have hDQk := memSobolev_of_algHom (ρ (k + 1)) (hρ_seq (k + 1)) (hρ_norm (k + 1))
          hlk.2.2.2.2.2.2.2.2.2.1
        have hconj_k : mulMatrix (Qinv (k + 1)) (mulMatrix (Sk k + diagMatrix p) (Q (k + 1))) =
            diagMatrix p + (Dk k + R (k + 1)) := by
          rw [← add_assoc]; exact hlk.2.2.2.2.2.2.2.2.2.2.1
        exact extract_intertwine_of_conj hα₀ ((hSk_mem k).mono hα₀_pos.le hs₀_gt.le)
          ((hQ_lim (k + 1) (Nat.succ_pos k)).mono hα₀_pos.le hs₀_gt.le)
          ((hQi_lim (k + 1) (Nat.succ_pos k)).mono hα₀_pos.le hs₀_gt.le)
          hDQk hlk.2.2.2.1 hlk.2.2.2.2.1 hconj_k
      have htSQ := tendsto_sobolevNorm_mulMatrix (B := B_lim) hs₀_gt_half hSk_mem
        (fun k ↦ hQ_lim (k + 1) (Nat.succ_pos k)) hT_s₀ hQp_mem hSk_tend
        (hconvQ.2.2.1.comp (tendsto_add_atTop_nat 1))
      have htQE := tendsto_sobolevNorm_mulMatrix (B := B_lim) hs₀_gt_half
        (fun k ↦ hQ_lim (k + 1) (Nat.succ_pos k)) (fun k ↦ (hDk_mem k).add (hRk_mem k))
        hQp_mem hDp_s₀ (hconvQ.2.2.1.comp (tendsto_add_atTop_nat 1)) hEk_tend
      ext i j
      have ht1 := tendsto_entry_of_tendsto_sobolevNorm
        (fun k ↦ (memSobolev_mulMatrix hs₀_gt_half le_rfl (hSk_mem k)
          (hQ_lim (k + 1) (Nat.succ_pos k))).sub
          (memSobolev_mulMatrix hs₀_gt_half le_rfl hT_s₀ hQp_mem)) htSQ i j
      have ht2 := tendsto_entry_of_tendsto_sobolevNorm
        (fun k ↦ (memSobolev_mulMatrix hs₀_gt_half le_rfl (hQ_lim (k + 1) (Nat.succ_pos k))
          ((hDk_mem k).add (hRk_mem k))).sub
          (memSobolev_mulMatrix hs₀_gt_half le_rfl hQp_mem hDp_s₀)) htQE i j
      have htQ := tendsto_entry_of_tendsto_sobolevNorm
        (fun k ↦ (hQ_lim (k + 1) (Nat.succ_pos k)).sub hQp_mem)
        (hconvQ.2.2.1.comp (tendsto_add_atTop_nat 1)) i j
      have htLHS : Tendsto (fun k ↦ (mulMatrix (Sk k) (Q (k + 1)) +
            commMatrix (diagMatrix p) (Q (k + 1))) i j) atTop
          (𝓝 (mulMatrix T Qp i j + (p i - p j) * Qp i j)) := by
        simpa only [Pi.add_apply, commMatrix_diagMatrix_left] using
          ht1.add (htQ.const_mul (p i - p j))
      have htLHS' : Tendsto (fun k ↦ (mulMatrix (Sk k) (Q (k + 1)) +
            commMatrix (diagMatrix p) (Q (k + 1))) i j) atTop (𝓝 (mulMatrix Qp Dp i j)) := by
        simpa only [← hstep_id] using ht2
      have heq := tendsto_nhds_unique htLHS htLHS'
      simpa only [Pi.add_apply, commMatrix_diagMatrix_left] using heq
    have hDQp_mem : MemSobolev B_lim s₀ (commMatrix (diagMatrix p) Qp) := by
      have heq : commMatrix (diagMatrix p) Qp = mulMatrix Qp Dp - mulMatrix T Qp := by
        rw [← hTQ_eq]; abel
      rw [heq]
      exact (memSobolev_mulMatrix hs₀_gt_half le_rfl hQp_mem hDp_s₀).sub
        (memSobolev_mulMatrix hs₀_gt_half le_rfl hT_s₀ hQp_mem)
    have hDp_eq_diag : Dp = diagMatrix fun i ↦ Dp i i := by
      ext i j; by_cases hij : i = j
      · subst hij; simp
      · have h0 := congrFun (congrFun hDp_diag.2 i) j
        simpa [mainDiag_apply, hij] using h0.symm
    have hinter : mulMatrix (T - Dp) Qp = -commMatrix (diagMatrix fun i ↦ p i + Dp i i) Qp := by
      rw [mulMatrix_sub_left hα₀ (hT_s₀.mono hα₀_pos.le hs₀_gt.le)
        (hDp_s₀.mono hα₀_pos.le hs₀_gt.le) (hQp_mem.mono hα₀_pos.le hs₀_gt.le)]
      ext i j
      have h1 := congrFun (congrFun hTQ_eq i) j
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, commMatrix_diagMatrix_left] at h1 ⊢
      have hDpQ : mulMatrix Dp Qp i j = Dp i i * Qp i j := by
        conv_lhs => rw [hDp_eq_diag]
        rw [mulMatrix_diagMatrix_left]
      have hQDp : mulMatrix Qp Dp i j = Qp i j * Dp j j := by
        conv_lhs => rw [hDp_eq_diag]
        rw [mulMatrix_diagMatrix_right]
      rw [hDpQ]; rw [hQDp] at h1
      linear_combination h1
    have hdiag_add : diagMatrix (fun i ↦ p i + Dp i i) = diagMatrix p + Dp := by
      conv_rhs => rw [hDp_eq_diag]
      ext i j; by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    have hconj_raw := mulMatrix_conj_diag_of_intertwine hα₀
      (hTsubDp_s₀.mono hα₀_pos.le hs₀_gt.le) (hQp_mem.mono hα₀_pos.le hs₀_gt.le)
      (hQpi_mem.mono hα₀_pos.le hs₀_gt.le) hQpiQp hinter
    have hT_add_eq : (T - Dp) + diagMatrix (fun i ↦ p i + Dp i i) = T + diagMatrix p := by
      rw [hdiag_add]; abel
    rw [hT_add_eq, hdiag_add] at hconj_raw
    have hQp_bd : sobolevNorm B_lim s₀ (Qp - idMatrix d) ≤ C * t ^ (δ / (α - α₀)) := by
      have h1 := hconvQ.2.1
      rw [hθ₀_δ] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right hC₁_le_C (Real.rpow_nonneg hT_pos.le _))
    have hQpi_bd : sobolevNorm B_lim s₀ (Qpinv - idMatrix d) ≤ C * t ^ (δ / (α - α₀)) := by
      have h1 := hconvQi.2.1
      rw [hθ₀_δ] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right hC₁_le_C (Real.rpow_nonneg hT_pos.le _))
    have hDp_bd : sobolevNorm B_lim 0 Dp ≤ C * t := by
      have h1 := hconvD.2.1
      rw [hθ₀_t] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right hC₂_le_C hT_pos.le)
    have hDp_η : sobolevNorm B_lim 0 Dp ≤ η := by
      calc sobolevNorm B_lim 0 Dp ≤ C * t := hDp_bd
        _ ≤ C * (η / C) := mul_le_mul_of_nonneg_left ht_le_η hC_pos.le
        _ = η := mul_div_cancel₀ η hC_pos.ne'
    have hQp_small : sobolevNorm B_lim α₀ (Qp - idMatrix d) ≤ 1 / (8 * tameC0 d α₀) := by
      have h1 : sobolevNorm B_lim α₀ (Qp - idMatrix d) ≤ C₁ * θ₀ ^ (-δ) :=
        (sobolevNorm_mono hs₀_gt.le (hQp_mem.sub (memSobolev_idMatrix hs₀_pos.le))).trans hconvQ.2.1
      have hC0_pos : 0 < tameC0 d α₀ := tameC0_pos hα₀
      have hpow : 8 * tameC0 d α₀ * C₁ ≤ θ₀ ^ δ := by
        have h := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hθ₀_unit hδ.le
        rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hδ.ne', Real.rpow_one] at h
      have hinv : θ₀ ^ (-δ) ≤ (8 * tameC0 d α₀ * C₁)⁻¹ := by
        rw [Real.rpow_neg hθ₀_pos.le]
        exact inv_anti₀ (by positivity) hpow
      calc sobolevNorm B_lim α₀ (Qp - idMatrix d) ≤ C₁ * θ₀ ^ (-δ) := h1
        _ ≤ C₁ * (8 * tameC0 d α₀ * C₁)⁻¹ := mul_le_mul_of_nonneg_left hinv hC₁_pos.le
        _ = 1 / (8 * tameC0 d α₀) := by field_simp [hC0_pos.ne', hC₁_pos.ne']
    have hDp_lit : 1 ≤ α - α₀ → sobolevNorm B_lim 0 Dp ≤ C * t ^ (1 / (α - α₀)) := fun hge1 ↦ by
      have hexp : 1 / (α - α₀) ≤ 1 := by rw [div_le_one hα_sub]; exact hge1
      have hpow : t ≤ t ^ (1 / (α - α₀)) := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hT_pos ht_le1 hexp
      exact hDp_bd.trans (mul_le_mul_of_nonneg_left hpow hC_pos.le)
    have hreal : (∀ i, (p i).im = 0) → IsRealMatrix T →
        IsRealMatrix Dp ∧ IsRealMatrix Qp ∧ IsRealMatrix Qpinv := fun hpr hTr ↦
      ⟨hconvD.2.2.2 fun l ↦ ((hl (l + 1) (Nat.succ_pos l)).2.2.2.2.2.2.2.2.2.2.2.2.1 hpr hTr).1,
       hconvQ.2.2.2 fun l hl1 ↦ ((hl l hl1).2.2.2.2.2.2.2.2.2.2.2.2.1 hpr hTr).2.2.2.1,
       hconvQi.2.2.2 fun l hl1 ↦ ((hl l hl1).2.2.2.2.2.2.2.2.2.2.2.2.1 hpr hTr).2.2.2.2.1⟩
    exact ⟨Qp, Qpinv, Dp, hQp_mem, hQpi_mem, hDp_diag, hQpiQp, hQpQpi, hDQp_mem, hinter,
      hconj_raw.1, hconj_raw.2, hQp_bd, hQpi_bd, hDp_bd, hDp_η, hQp_small, hDp_lit, hreal⟩

/-- Direct reducibility under perturbative distality stability:
for `δ > 0, α₀ > d / 2, τ > 0, α > α₀ + τ + 7δ`, there exists `C = C(d, δ, τ, α₀, α) > 0` such
that for every `γ > 0` and `η > 0`, there exists `ε₀ = ε₀(d, η, δ, τ, γ, α₀, α) > 0` with the
following property: if `D + D' ∈ DC_B(τ, γ)` for every `D' ∈ ℳ_0^∞` with `‖D'‖_0 ≤ η`, and
`T ∈ ℳ^{α + 4δ}` satisfies `‖T‖_{α + 4δ} ≤ ε₀`, then there exist invertible
`Q_+, Q_+^{-1} ∈ ℳ^{α - τ - 7δ}` and diagonal `D_+ ∈ ℳ_0^∞` satisfying
`Q_+^{-1} (T + D) Q_+ = D + D_+`, `‖Q_+ - I‖_{α - τ - 7δ} ≤ C ‖T‖_{α + 4δ}^{δ / (α - α₀)}`,
`‖Q_+^{-1} - I‖_{α - τ - 7δ} ≤ C ‖T‖_{α + 4δ}^{δ / (α - α₀)}`, and `‖D_+‖_0 ≤ C ‖T‖_{α + 4δ}`
(which also yields `≤ C ‖T‖_{α + 4δ}^{1 / (α - α₀)}` whenever `1 ≤ α - α₀`). Moreover, if both `p`
and `T` are real symmetric, then `U = unitaryMatrixOf B Q_+ = Q_+ (Q_+^t Q_+)^{-1/2}` is real
orthogonal (`U^t U = U U^t = I`), satisfies `U^t (T + D) U = D + D_+`, and obeys
`‖U - I‖_{α - τ - 7δ} ≤ C ‖T‖_{α + 4δ}^{δ / (α - α₀)}`. -/
theorem main_theorem_direct {d : ℕ} {B : Type*} [NormedCommRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] [NormOneClass B] [TransInvSeqBanachAlgebra d B]
    {δ α₀ τ α : ℝ} (hδ : 0 < δ) (hα₀ : (d : ℝ) / 2 < α₀) (hτ : 0 < τ)
    (hα : α₀ + τ + 7 * δ < α) :
    ∃ C > 0, ∀ {γ η : ℝ}, 0 < γ → 0 < η → ∃ ε₀ > 0,
      ∀ {p : (Fin d → ℤ) → ℂ} {T : (Fin d → ℤ) → (Fin d → ℤ) → ℂ},
        (∀ D' : (Fin d → ℤ) → (Fin d → ℤ) → ℂ,
          MemDiagInf B D' → sobolevNorm B 0 D' ≤ η →
          IsDistalSeq B τ γ (fun i ↦ p i + D' i i)) →
        MemSobolev B (α + 4 * δ) T → sobolevNorm B (α + 4 * δ) T ≤ ε₀ →
        ∃ Qp Qpinv Dp : (Fin d → ℤ) → (Fin d → ℤ) → ℂ,
          MemSobolev B (α - τ - 7 * δ) Qp ∧
          MemSobolev B (α - τ - 7 * δ) Qpinv ∧
          MemDiagInf B Dp ∧
          mulMatrix Qpinv Qp = idMatrix d ∧
          mulMatrix Qp Qpinv = idMatrix d ∧
          MemSobolev B (α - τ - 7 * δ) (commMatrix (diagMatrix p) Qp) ∧
          mulMatrix (T - Dp) Qp = -commMatrix (diagMatrix fun i ↦ p i + Dp i i) Qp ∧
          mulMatrix Qpinv (mulMatrix (T + diagMatrix p) Qp) = diagMatrix p + Dp ∧
          mulMatrix (mulMatrix Qpinv (T + diagMatrix p)) Qp = diagMatrix p + Dp ∧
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
            mulMatrix (T - Dp) U = -commMatrix (diagMatrix fun i ↦ p i + Dp i i) U ∧
            mulMatrix (transposeMatrix U) (mulMatrix (T + diagMatrix p) U) = diagMatrix p + Dp ∧
            mulMatrix (mulMatrix (transposeMatrix U) (T + diagMatrix p)) U = diagMatrix p + Dp ∧
            sobolevNorm B (α - τ - 7 * δ) (U - idMatrix d) ≤
              C * sobolevNorm B (α + 4 * δ) T ^ (δ / (α - α₀))) := by
  have hα₀_pos : 0 < α₀ := lt_of_le_of_lt (by positivity) hα₀
  set s₀ : ℝ := α - τ - 7 * δ
  have hs₀_gt : α₀ < s₀ := by dsimp only [s₀]; linarith
  have hs₀_pos : 0 < s₀ := hα₀_pos.trans hs₀_gt
  obtain ⟨C₀, hC₀_pos, hgr⟩ := main_theorem_direct_graded (d := d) (B := fun _ ↦ B) (B_lim := B)
    (fun _ ↦ AlgHom.id ℂ B) (fun _ _ _ ↦ rfl) (fun _ _ ↦ le_rfl)
    (fun _ ↦ AlgHom.id ℂ B) (fun _ _ _ ↦ rfl) (fun _ _ ↦ le_rfl) hδ hα₀ hτ hα
  set C : ℝ := (8 + tameK1 d α₀ s₀) * C₀
  have hK1_pos : 0 < tameK1 d α₀ s₀ := tameK1_pos hα₀ hs₀_pos
  have hC₀_le : C₀ ≤ C := le_mul_of_one_le_left hC₀_pos.le (by linarith)
  refine ⟨C, hC₀_pos.trans_le hC₀_le, fun {γ η} hγ hη ↦ ?_⟩
  obtain ⟨ε₀, hε₀_pos, hmain⟩ := hgr hγ hη le_rfl
  refine ⟨ε₀, hε₀_pos, fun {p T} hp_pert hT hT_le ↦ ?_⟩
  obtain ⟨Qp, Qpinv, Dp, hQp, hQpi, hDp, hQpiQp, hQpQpi, hDQp, hinter, hconj1, hconj2,
    hQp_bd, hQpi_bd, hDp_bd, hDp_η, hQp_small, hDp_lit, hreal⟩ :=
    hmain (fun k D' hD' hD'_bd ↦ (hp_pert D' hD' hD'_bd).mono_params le_rfl (by positivity)
      (by rw [one_mul]; exact div_le_self hγ.le (one_le_pow₀ one_le_two))) hT hT_le
  have hQp_bd' : sobolevNorm B s₀ (Qp - idMatrix d) ≤
      C * sobolevNorm B (α + 4 * δ) T ^ (δ / (α - α₀)) :=
    hQp_bd.trans (mul_le_mul_of_nonneg_right hC₀_le (Real.rpow_nonneg (sobolevNorm_nonneg _ _) _))
  have hQpi_bd' : sobolevNorm B s₀ (Qpinv - idMatrix d) ≤
      C * sobolevNorm B (α + 4 * δ) T ^ (δ / (α - α₀)) :=
    hQpi_bd.trans (mul_le_mul_of_nonneg_right hC₀_le (Real.rpow_nonneg (sobolevNorm_nonneg _ _) _))
  have hDp_bd' : sobolevNorm B 0 Dp ≤ C * sobolevNorm B (α + 4 * δ) T :=
    hDp_bd.trans (mul_le_mul_of_nonneg_right hC₀_le (sobolevNorm_nonneg _ _))
  have hDp_lit' : 1 ≤ α - α₀ → sobolevNorm B 0 Dp ≤
      C * sobolevNorm B (α + 4 * δ) T ^ (1 / (α - α₀)) := fun hge1 ↦
    (hDp_lit hge1).trans
      (mul_le_mul_of_nonneg_right hC₀_le (Real.rpow_nonneg (sobolevNorm_nonneg _ _) _))
  have hunitary : (∀ i, (p i).im = 0) → IsRealMatrix T → IsSymmMatrix T →
      let U := unitaryMatrixOf B Qp
      MemSobolev B s₀ U ∧ IsRealMatrix U ∧
      mulMatrix (transposeMatrix U) U = idMatrix d ∧
      mulMatrix U (transposeMatrix U) = idMatrix d ∧
      mulMatrix (T - Dp) U = -commMatrix (diagMatrix fun i ↦ p i + Dp i i) U ∧
      mulMatrix (transposeMatrix U) (mulMatrix (T + diagMatrix p) U) = diagMatrix p + Dp ∧
      mulMatrix (mulMatrix (transposeMatrix U) (T + diagMatrix p)) U = diagMatrix p + Dp ∧
      sobolevNorm B s₀ (U - idMatrix d) ≤
        C * sobolevNorm B (α + 4 * δ) T ^ (δ / (α - α₀)) := by
    intro hpr hTr hTsym
    have hDp_sym : IsSymmMatrix Dp := by
      obtain ⟨b, hb⟩ := memDiagInf_iff_exists_diagOfElem.mp hDp
      rw [hb]; exact isSymmMatrix_diagOfElem b
    have hTsubDp_sym : IsSymmMatrix (T - Dp) := by
      ext i j; simp only [transposeMatrix_apply, Pi.sub_apply]
      rw [← transposeMatrix_apply T, ← transposeMatrix_apply Dp, hTsym, hDp_sym]
    have hT_α₀ : MemSobolev B α₀ T := hT.mono hα₀_pos.le (by linarith)
    have hTsubDp_α₀ : MemSobolev B α₀ (T - Dp) := hT_α₀.sub (hDp.1 α₀ hα₀_pos.le)
    have hp'_dist : IsDistalSeq B τ γ (fun i ↦ p i + Dp i i) := hp_pert Dp hDp hDp_η
    have hup := unitary_upgrade_of_intertwine hα₀ hs₀_gt.le hTsubDp_α₀ hTsubDp_sym hQp
      (hQpi.mono hα₀_pos.le hs₀_gt.le) (hreal hpr hTr).2.1 hQpiQp hQpQpi hp'_dist.injective
      hinter hQp_small
    have hDp_eq_diag : Dp = diagMatrix fun i ↦ Dp i i := by
      ext i j; by_cases hij : i = j
      · subst hij; simp
      · have h0 := congrFun (congrFun hDp.2 i) j
        simpa [mainDiag_apply, hij] using h0.symm
    have hdiag_add : diagMatrix (fun i ↦ p i + Dp i i) = diagMatrix p + Dp := by
      conv_rhs => rw [hDp_eq_diag]
      ext i j; by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    have hT_add_eq : (T - Dp) + diagMatrix (fun i ↦ p i + Dp i i) = T + diagMatrix p := by
      rw [hdiag_add]; abel
    have hc1 := hup.2.2.2.2.2.1
    have hc2 := hup.2.2.2.2.2.2.1
    rw [hT_add_eq, hdiag_add] at hc1 hc2
    have hU_bd : sobolevNorm B s₀ (unitaryMatrixOf B Qp - idMatrix d) ≤
        C * sobolevNorm B (α + 4 * δ) T ^ (δ / (α - α₀)) :=
      hup.2.2.2.2.2.2.2.1.trans (by
        rw [show C * sobolevNorm B (α + 4 * δ) T ^ (δ / (α - α₀)) =
          (8 + tameK1 d α₀ s₀) * (C₀ * sobolevNorm B (α + 4 * δ) T ^ (δ / (α - α₀))) by ring]
        exact mul_le_mul_of_nonneg_left hQp_bd (by linarith))
    exact ⟨hup.1, hup.2.1, hup.2.2.1, hup.2.2.2.1, hup.2.2.2.2.1, hc1, hc2, hU_bd⟩
  exact ⟨Qp, Qpinv, Dp, hQp, hQpi, hDp, hQpiQp, hQpQpi, hDQp, hinter, hconj1, hconj2,
    hQp_bd', hQpi_bd', hDp_bd', hDp_lit', hreal, hunitary⟩

end MainTheorem2

/-! ### 2. Erratum counterexample for Theorem 2.2 (`\label{mthm2}`) -/

section DirectErratum

/-- Counterexample to the superlinear `‖D_+‖_0` exponent `1 / (α - α₀)` when `0 < α - α₀ < 1` in
direct reducibility: at `d = 1`, `B = (Fin 1 → ℤ) →ᵇ ℂ`, `p(i) = i 0`, `η = 1 / 4`, `γ = 1 / 2`,
`α₀ = 3 / 4`, `τ = 1 / 10`, `δ = 1 / 100`, `α = 1`, every diagonal perturbation `‖D'‖_0 ≤ η`
preserves `(τ, γ)`-distality, yet `T = ε I` refutes `‖D_+‖_0 ≤ C ‖T‖_{α + 4δ}^{1 / (α - α₀)}`. -/
theorem not_mthm2_literal_Dplus_exponent_fin1 :
    let B := (Fin 1 → ℤ) →ᵇ ℂ
    let p : (Fin 1 → ℤ) → ℂ := fun i ↦ (i 0 : ℂ)
    let δ : ℝ := 1 / 100
    let α₀ : ℝ := 3 / 4
    let τ : ℝ := 1 / 10
    let γ : ℝ := 1 / 2
    let η : ℝ := 1 / 4
    let α : ℝ := 1
    (0 < δ ∧ (1 : ℝ) / 2 < α₀ ∧ 0 < τ ∧ 0 < γ ∧ 0 < η ∧ α₀ + τ + 7 * δ < α ∧
      ∀ D' : (Fin 1 → ℤ) → (Fin 1 → ℤ) → ℂ, MemDiagInf B D' → sobolevNorm B 0 D' ≤ η →
        IsDistalSeq B τ γ (fun i ↦ p i + D' i i)) ∧
    ¬ ∃ ε₀ > 0, ∃ C > 0, ∀ T : (Fin 1 → ℤ) → (Fin 1 → ℤ) → ℂ,
      MemSobolev B (α + 4 * δ) T → IsRealMatrix T → IsSymmMatrix T →
      sobolevNorm B (α + 4 * δ) T ≤ ε₀ →
      ∃ Qp Dp : (Fin 1 → ℤ) → (Fin 1 → ℤ) → ℂ,
        MemSobolev B (α - τ - 7 * δ) Qp ∧ MemDiagInf B Dp ∧
        mulMatrix (T - Dp) Qp = -commMatrix (diagMatrix fun i ↦ p i + Dp i i) Qp ∧
        sobolevNorm B (α - τ - 7 * δ) (Qp - idMatrix 1) ≤
          C * sobolevNorm B (α + 4 * δ) T ^ (δ / (α - α₀)) ∧
        sobolevNorm B 0 Dp ≤ C * sobolevNorm B (α + 4 * δ) T ^ (1 / (α - α₀)) := by
  intro B p δ α₀ τ γ η α
  have hpert : ∀ D' : (Fin 1 → ℤ) → (Fin 1 → ℤ) → ℂ, MemDiagInf B D' → sobolevNorm B 0 D' ≤ η →
      IsDistalSeq B τ γ (fun i ↦ p i + D' i i) := by
    intro D' hD' hD'_bd
    refine ⟨by norm_num [τ], by norm_num [γ], fun k hk ↦ ?_⟩
    have hnorm_k : ‖k‖ = |(k 0 : ℝ)| := by
      rw [Pi.norm_def, Finset.univ_unique]; simp [Int.norm_eq_abs]
    have hk1 : (1 : ℝ) ≤ ‖k‖ := one_le_norm_of_ne_zero hk
    have hD'_pt : ∀ i : Fin 1 → ℤ, ‖D' i i‖ ≤ 1 / 4 := fun i ↦ by
      have h1 := norm_entry_le_sobolevNorm (hD'.1 0 le_rfl) i i
      simp only [sub_self, japaneseBracket_zero, Real.one_rpow, mul_one] at h1
      exact h1.trans hD'_bd
    have hlow : ∀ i : Fin 1 → ℤ,
        1 / 2 ≤ ‖(p i + D' i i) - (p (i - k) + D' (i - k) (i - k))‖ := fun i ↦ by
      have hp_diff : ‖p i - p (i - k)‖ = |(k 0 : ℝ)| := by
        simp only [p, Pi.sub_apply, Int.cast_sub, sub_sub_cancel, Complex.norm_intCast]
      have hdecomp : (p i + D' i i) - (p (i - k) + D' (i - k) (i - k)) =
          (p i - p (i - k)) + (D' i i - D' (i - k) (i - k)) := by ring
      rw [hdecomp]
      have htri1 := norm_sub_norm_le (p i - p (i - k)) (-(D' i i - D' (i - k) (i - k)))
      rw [sub_neg_eq_add, norm_neg, hp_diff] at htri1
      have htri2 := (norm_sub_le (D' i i) (D' (i - k) (i - k))).trans
        (add_le_add (hD'_pt i) (hD'_pt (i - k)))
      linarith [hnorm_k, hk1]
    have hne : ∀ i : Fin 1 → ℤ, (p i + D' i i) - (p (i - k) + D' (i - k) (i - k)) ≠ 0 :=
      fun i ↦ norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (hlow i))
    let invF : B := BoundedContinuousFunction.mkOfBound
      ⟨fun i ↦ ((p i + D' i i) - (p (i - k) + D' (i - k) (i - k)))⁻¹,
        continuous_of_discreteTopology⟩
      4 (fun i j ↦ by
        rw [dist_eq_norm]
        have h1 : ∀ m, ‖((p m + D' m m) - (p (m - k) + D' (m - k) (m - k)))⁻¹‖ ≤ 2 := fun m ↦ by
          rw [norm_inv]
          have := (inv_le_inv₀ (lt_of_lt_of_le (by norm_num) (hlow m)) (by norm_num)).mpr (hlow m)
          norm_num at this; exact this
        change ‖((p i + D' i i) - (p (i - k) + D' (i - k) (i - k)))⁻¹ -
          ((p j + D' j j) - (p (j - k) + D' (j - k) (j - k)))⁻¹‖ ≤ 4
        have := (norm_sub_le _ _).trans (add_le_add (h1 i) (h1 j))
        linarith)
    refine ⟨hne, invF, fun i ↦ rfl, ?_⟩
    have hnorm_le : ‖invF‖ ≤ 2 := by
      refine (BoundedContinuousFunction.norm_le (by norm_num : (0 : ℝ) ≤ 2)).mpr fun i ↦ ?_
      change ‖((p i + D' i i) - (p (i - k) + D' (i - k) (i - k)))⁻¹‖ ≤ 2
      rw [norm_inv]
      have := (inv_le_inv₀ (lt_of_lt_of_le (by norm_num) (hlow i)) (by norm_num)).mpr (hlow i)
      norm_num at this; exact this
    have h1_le_kτ : 1 ≤ ‖k‖ ^ τ := Real.one_le_rpow hk1 (by norm_num [τ])
    calc ‖invF‖ ≤ 2 := hnorm_le
      _ = γ⁻¹ * 1 := by norm_num [γ]
      _ ≤ γ⁻¹ * ‖k‖ ^ τ := mul_le_mul_of_nonneg_left h1_le_kτ (by norm_num [γ])
  refine ⟨⟨by norm_num [δ], by norm_num [α₀], by norm_num [τ], by norm_num [γ], by norm_num [η],
    by norm_num [α₀, τ, δ, α], hpert⟩, ?_⟩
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
  have hT_real : IsRealMatrix T := fun i j ↦ by by_cases hij : i = j <;> simp [T, hij]
  have hT_sym : IsSymmMatrix T := by ext i j; simp [T, eq_comm]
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
  have hTsubDp_diag : T - Dp = diagMatrix fun i ↦ (ε : ℂ) - Dp i i := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [T]
    · have h0 := congrFun (congrFun hDp.2 i) j
      have hDp0 : Dp i j = 0 := by simpa [mainDiag_apply, hij] using h0.symm
      simp [T, hij, hDp0]
  rw [hTsubDp_diag, mulMatrix_diagMatrix_left] at h00
  simp only [Pi.neg_apply, commMatrix_diagMatrix_left, sub_self, zero_mul, neg_zero] at h00
  have hDp00 : (ε : ℂ) - Dp 0 0 = 0 := (mul_eq_zero.mp h00).resolve_right hQp00_ne
  have hDp00_eq : Dp 0 0 = (ε : ℂ) := (sub_eq_zero.mp hDp00).symm
  have hε_le_Dp : ε ≤ sobolevNorm B 0 Dp := by
    have h1 := norm_entry_le_sobolevNorm (hDp.1 0 le_rfl) 0 0
    simp only [hDp00_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε_pos,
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

end DirectErratum

end Papers.arxiv_2201_07405
end
