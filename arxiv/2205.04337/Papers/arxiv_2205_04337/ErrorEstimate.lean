module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamza Zougheib, Toufic El Arwadi, Mohammad
   El-Hindi, "Energy decay analysis for Porous elastic system with microtemperature : A second
   spectrum approach", arXiv:2205.04337, https://arxiv.org/abs/2205.04337. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2205_04337.ErrorBounds
public import PaperLib.NumericalAnalysis.TimeIntegration.DiscreteGronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# A Priori Error Estimates (Theorem 4a) and Unified Discrete Grönwall Bound

Second half of Section 5 (`main.tex:868-943`) of `arXiv:2205.04337v1` under standard Lean
axioms (the `s = 2` `O(1 / Δt²)` porosity-rate blowup counterexample and discrete-compatible
6-term **Theorem 4b** live in `Papers.«arxiv-2205.04337».ErrorEstimateRepair`):

- `projectedError_gronwall_bound`: unified `O(h² + Δt²)` discrete Grönwall bound on `errorEnergyZ`
  for any `HasH1ErrorRegularity` exact trajectory.
- `apriori_error_five_terms_ritzInit` (**Theorem 4a**): unconditional `O(h² + Δt²)` a priori error
  estimate for `û_h^n - u_t(t_n)`, `z_h^n - u_{tt}(t_n)`, `û_{hx}^n - u_{tx}(t_n)`,
  `u_{hx}^n - u_x(t_n)`, `φ_{hx}^n - φ_x(t_n)`, `φ_h^n - φ(t_n)`, and `w_h^n - w(t_n)` under raw
  Ritz initialization `ritzInitialState`.

## Formalization notes

- Under the raw Ritz initialization `(u_h^0, û_h^0, φ_h^0, w_h^0) = (P_h^0 u₀, P_h^0 u₁, P_h^0 φ₀,
  P_h^0 w₀)` (`main.tex:549-550`, `arXiv:2205.04337v1`), the sixth term `‖φ̂_h^n - φ_t(t_n)‖²` in
  Theorem 4 (`main.tex:639`) exhibits an `O(1 / Δt²)` initial-layer jump at `n = 1` whenever
  `P_h^0 φ₀` fails discrete Eq. 2 (proved in `ErrorEstimateRepair`). The remaining seven error
  quantities hold unconditionally (`apriori_error_five_terms_ritzInit`).
-/

public section
noncomputable section
namespace Papers.arxiv_2205_04337

open MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Interval

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup
attribute [local instance] TauCeti.W1p0.instInnerProductSpace

/-! ### Summation-by-parts term bound and unified Grönwall error bound -/

private lemma sbp_term_bound {P : PorousCoefficients} {T Δt c₁ S0 w C_a : ℝ} {Z : ℕ → ℝ}
    (A B : ℕ → BeamL2 P.l)
    {N j : ℕ} (hΔt : 0 < Δt) (hNT : (N : ℝ) * Δt ≤ T) (hc₁ : 0 < c₁) (hw : 0 < w)
    (hS0 : 0 ≤ S0) (hCa : 0 ≤ C_a) (hZ_nn : ∀ i, 0 ≤ Z i)
    (hBw : ∀ k, w * ‖B k‖ ^ 2 ≤ Z k) (hA : ∀ n, 1 ≤ n → n ≤ N → w⁻¹ * ‖A n‖ ^ 2 ≤ C_a * S0)
    (hAd : ∀ n, 2 ≤ n → n ≤ N → w⁻¹ * ‖backwardDiff Δt (A n) (A (n - 1))‖ ^ 2 ≤ C_a * S0)
    (hj1 : 1 ≤ j) (hjN : j ≤ N) :
    2 * (Δt * ∑ n ∈ Finset.Icc 1 j, ⟪A n, backwardDiff Δt (B n) (B (n - 1))⟫_ℝ) ≤
      (c₁ / 8) * Z j + (1 / 2 : ℝ) * Z 0 + (1 / 2 : ℝ) * (Δt * ∑ n ∈ Finset.Icc 1 j, Z n) +
        ((16 / c₁ + 4 + 2 * T) * C_a) * S0 := by
  rw [sum_Icc_inner_backwardDiff hΔt.ne' A B hj1]
  have hεj : 0 < (c₁ / 16) * w := by positivity
  have hε0 : 0 < (1 / 4 : ℝ) * w := by positivity
  have hbd_j : ⟪A j, B j⟫_ℝ ≤ (4 / c₁) * (w⁻¹ * ‖A j‖ ^ 2) + (c₁ / 16) * (w * ‖B j‖ ^ 2) := by
    have h := inner_le_young (A j) (B j) hεj
    have hc : 1 / (4 * ((c₁ / 16) * w)) = (4 / c₁) * w⁻¹ := by field_simp [hc₁.ne', hw.ne']; ring
    rw [hc] at h; linarith
  have hbd_0 : -⟪A 1, B 0⟫_ℝ ≤ 1 * (w⁻¹ * ‖A 1‖ ^ 2) + (1 / 4 : ℝ) * (w * ‖B 0‖ ^ 2) := by
    have h := neg_inner_le_young (A 1) (B 0) hε0
    have hc : 1 / (4 * ((1 / 4 : ℝ) * w)) = w⁻¹ := by field_simp [hw.ne']
    rw [hc] at h; linarith
  have hsum_d : -Δt * ∑ n ∈ Finset.Icc 2 j, ⟪backwardDiff Δt (A n) (A (n - 1)), B (n - 1)⟫_ℝ ≤
      T * (C_a * S0) + (1 / 4 : ℝ) * (Δt * ∑ n ∈ Finset.Icc 1 j, Z n) := by
    have hpt : ∀ n ∈ Finset.Icc 2 j, -⟪backwardDiff Δt (A n) (A (n - 1)), B (n - 1)⟫_ℝ ≤
        C_a * S0 + (1 / 4 : ℝ) * Z (n - 1) := by
      intro n hn; rw [Finset.mem_Icc] at hn
      have h := neg_inner_le_young (backwardDiff Δt (A n) (A (n - 1))) (B (n - 1)) hε0
      have hc : 1 / (4 * ((1 / 4 : ℝ) * w)) = w⁻¹ := by field_simp [hw.ne']
      rw [hc] at h; linarith [hAd n hn.1 (hn.2.trans hjN), hBw (n - 1)]
    have hs1 := Finset.sum_le_sum hpt
    rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum] at hs1
    have hZ_shift : ∑ n ∈ Finset.Icc 2 j, Z (n - 1) ≤ ∑ n ∈ Finset.Icc 1 j, Z n := by
      have hbij : ∑ n ∈ Finset.Icc 2 j, Z (n - 1) = ∑ m ∈ Finset.Icc 1 (j - 1), Z m :=
        Finset.sum_bij (fun n _ ↦ n - 1)
          (fun n hn ↦ by rw [Finset.mem_Icc] at hn ⊢; omega)
          (fun n₁ hn₁ n₂ hn₂ h ↦ by rw [Finset.mem_Icc] at hn₁ hn₂; omega)
          (fun m hm ↦ ⟨m + 1, by rw [Finset.mem_Icc] at hm ⊢; omega, by omega⟩)
          (fun _ _ ↦ rfl)
      rw [hbij]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.sub_le j 1))
        fun i _ _ ↦ hZ_nn i
    have hcard : ((Finset.Icc 2 j).card : ℝ) * Δt ≤ T := by
      have hc : (Finset.Icc 2 j).card ≤ N := by rw [Nat.card_Icc]; omega
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hΔt.le).trans hNT
    have hmul := mul_le_mul_of_nonneg_left hs1 hΔt.le
    nlinarith [mul_le_mul_of_nonneg_right hcard (mul_nonneg hCa hS0)]
  have hj_est := hA j hj1 hjN; have h1_est := hA 1 le_rfl (hj1.trans hjN)
  have hZ_j := hBw j; have hZ_0 := hBw 0
  have hS_nn : 0 ≤ C_a * S0 := mul_nonneg hCa hS0
  have h8c : 0 ≤ (8 / c₁ + 2) * (C_a * S0) :=
    mul_nonneg (add_nonneg (div_nonneg (by norm_num) hc₁.le) (by norm_num)) hS_nn
  have hBj : 2 * ((4 / c₁) * (w⁻¹ * ‖A j‖ ^ 2)) ≤ (8 / c₁) * (C_a * S0) :=
    (mul_le_mul_of_nonneg_left hj_est (div_nonneg (by norm_num : (0 : ℝ) ≤ 8) hc₁.le)).trans_eq'
      (by ring)
  have hZj : 2 * ((c₁ / 16) * (w * ‖B j‖ ^ 2)) ≤ (c₁ / 8) * Z j :=
    (mul_le_mul_of_nonneg_left hZ_j (div_nonneg hc₁.le (by norm_num : (0 : ℝ) ≤ 8))).trans_eq'
      (by ring)
  have hdiff : ((16 / c₁ + 4 + 2 * T) * C_a) * S0 -
      ((8 / c₁) * (C_a * S0) + 2 * (C_a * S0) + 2 * T * (C_a * S0)) =
      (8 / c₁ + 2) * (C_a * S0) := by ring
  calc 2 * (⟪A j, B j⟫_ℝ - ⟪A 1, B 0⟫_ℝ -
          Δt * ∑ n ∈ Finset.Icc 2 j, ⟪backwardDiff Δt (A n) (A (n - 1)), B (n - 1)⟫_ℝ)
      = 2 * ⟪A j, B j⟫_ℝ + 2 * (-⟪A 1, B 0⟫_ℝ) +
          2 * (-Δt * ∑ n ∈ Finset.Icc 2 j, ⟪backwardDiff Δt (A n) (A (n - 1)), B (n - 1)⟫_ℝ) := by
        ring
    _ ≤ 2 * ((4 / c₁) * (w⁻¹ * ‖A j‖ ^ 2) + (c₁ / 16) * (w * ‖B j‖ ^ 2)) +
          2 * (1 * (w⁻¹ * ‖A 1‖ ^ 2) + (1 / 4 : ℝ) * (w * ‖B 0‖ ^ 2)) +
          2 * (T * (C_a * S0) + (1 / 4 : ℝ) * (Δt * ∑ n ∈ Finset.Icc 1 j, Z n)) := by
        have hm := add_le_add (add_le_add hbd_j hbd_0) hsum_d; linarith only [hm]
    _ ≤ ((8 / c₁) * (C_a * S0) + (c₁ / 8) * Z j) + (2 * (C_a * S0) + (1 / 2 : ℝ) * Z 0) +
          (2 * T * (C_a * S0) + (1 / 2 : ℝ) * (Δt * ∑ n ∈ Finset.Icc 1 j, Z n)) := by
        linarith only [hBj, hZj, h1_est, hZ_0]
    _ ≤ (c₁ / 8) * Z j + (1 / 2 : ℝ) * Z 0 + (1 / 2 : ℝ) * (Δt * ∑ n ∈ Finset.Icc 1 j, Z n) +
          ((16 / c₁ + 4 + 2 * T) * C_a) * S0 := by linarith only [h8c, hdiff]

private lemma gronwall_coeff_S0_bound {c₁ T K : ℝ} (hc₁ : 0 < c₁) (hT : 0 < T) (hK15 : 15 ≤ K) :
    2 * T * K ^ 6 + ((16 / c₁ + 4 + 2 * T) * K ^ 3 + (16 / c₁ + 4 + 2 * T) * K ^ 3 +
      (16 / c₁ + 4 + 2 * T) * (9 * K ^ 3) + (16 / c₁ + 4 + 2 * T) * K ^ 3) ≤
      (2 * T + 1) * (2 * K ^ 6 + (64 / c₁) * K ^ 6) := by
  have hK3_nn : 0 ≤ K ^ 3 := pow_nonneg (by linarith only [hK15]) 3
  have hK3_big : 24 * K ^ 3 ≤ K ^ 6 := by
    have : 24 ≤ K ^ 3 := by nlinarith only [hK15, sq_nonneg K]
    nlinarith only [this, hK3_nn]
  have h192_0 : 192 * K ^ 3 ≤ 64 * K ^ 6 := by linarith only [hK3_big, hK3_nn]
  have h192 : (192 / c₁) * K ^ 3 ≤ (64 / c₁) * K ^ 6 := by
    have hdiv := mul_le_mul_of_nonneg_left h192_0 (inv_nonneg.mpr hc₁.le)
    simpa only [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hdiv
  have h48 : 48 * K ^ 3 ≤ 2 * K ^ 6 := by linarith only [hK3_big, hK3_nn]
  have h24T : 24 * T * K ^ 3 ≤ T * K ^ 6 :=
    (mul_le_mul_of_nonneg_left hK3_big hT.le).trans_eq' (by ring)
  have hextra : 0 ≤ T * K ^ 6 + 2 * T * ((64 / c₁) * K ^ 6) := by positivity
  have hexp1 : 2 * T * K ^ 6 + ((16 / c₁ + 4 + 2 * T) * K ^ 3 + (16 / c₁ + 4 + 2 * T) * K ^ 3 +
      (16 / c₁ + 4 + 2 * T) * (9 * K ^ 3) + (16 / c₁ + 4 + 2 * T) * K ^ 3) =
      2 * T * K ^ 6 + (192 / c₁) * K ^ 3 + 48 * K ^ 3 + 24 * T * K ^ 3 := by ring
  have hexp2 : (2 * T + 1) * (2 * K ^ 6 + (64 / c₁) * K ^ 6) =
      4 * T * K ^ 6 + 2 * K ^ 6 + (64 / c₁) * K ^ 6 + 2 * T * ((64 / c₁) * K ^ 6) := by ring
  rw [hexp1, hexp2]; linarith only [h192, h48, h24T, hextra]

/-- **Unified `O(h² + Δt²)` discrete Grönwall bound on `errorEnergyZ`** for any `(NP)` trajectory
and any `HasH1ErrorRegularity` exact trajectory on `[0, T]` (`0 < T`). -/
theorem projectedError_gronwall_bound (P : PorousCoefficients) {T : ℝ} (hT : 0 < T)
    {u u_t u_tt u_ttt φ φ_t φ_tt w w_t w_tt : ℝ → BeamH10 P.l}
    (hreg : HasH1ErrorRegularity P T u u_t u_tt u_ttt φ φ_t φ_tt w w_t w_tt) :
    ∃ (C_init C_err Δt₀ : ℝ), 0 < C_init ∧ 0 < C_err ∧ 0 < Δt₀ ∧
      ∀ {s : ℕ} (hs : 2 ≤ s) {Δt : ℝ}, 0 < Δt → Δt ≤ Δt₀ →
        ∀ {N : ℕ}, (N : ℝ) * Δt ≤ T →
          ∀ {init : DiscreteState P hs} {seq : ℕ → DiscreteState P hs},
            DiscreteTrajectoryNP P hs Δt N init seq →
              ∀ n, 1 ≤ n → n ≤ N →
                errorEnergyZ P hs (projectedErrorState P hs Δt u u_t u_tt φ w seq n) ≤
                  C_init * errorEnergyZ P hs (projectedErrorState P hs Δt u u_t u_tt φ w seq 0) +
                    C_err * ((meshStep P s) ^ 2 + Δt ^ 2) := by
  set c₁ := errorCoercivityConst P; have hc₁_pos : 0 < c₁ := errorCoercivityConst_pos P
  set K := errorCoeffScale P; set M := errorH1RegScale P T u u_t u_tt u_ttt φ φ_t φ_tt w w_t w_tt
  have hK15 := errorCoeffScale_ge_15 P; have hM1 := errorH1RegScale_ge_one P hT.le hreg
  set C_g : ℝ := 8 / c₁; set Δt₀ : ℝ := c₁ / 16
  have hCg_pos : 0 < C_g := div_pos (by norm_num) hc₁_pos
  have hΔt₀_pos : 0 < Δt₀ := div_pos hc₁_pos (by norm_num)
  set C_sbp : ℝ := (64 / c₁) * K ^ 6
  set C_for : ℝ := (2 / c₁) * ((2 * T + 1) * (2 * K ^ 6 + C_sbp) * M ^ 2)
  refine ⟨2 * (8 / c₁) * Real.exp (2 * C_g * T), 2 * C_for * Real.exp (2 * C_g * T), Δt₀,
    by positivity, by positivity, hΔt₀_pos, ?_⟩
  intro s hs Δt hΔt hΔt_le N hNT init seq htraj
  set E := projectedErrorState P hs Δt u u_t u_tt φ w seq
  set Z : ℕ → ℝ := fun n ↦ errorEnergyZ P hs (E n)
  set h := meshStep P s; set S0 : ℝ := M ^ 2 * (h ^ 2 + Δt ^ 2)
  have hS0 : 0 ≤ S0 := by positivity
  have hZ_nn : ∀ i, 0 ≤ Z i := fun i ↦ errorEnergyZ_nonneg P hs (E i)
  let A₁ : ℕ → BeamL2 P.l := fun n ↦
    (-(P.J * P.μ / P.b)) • h10GradL P.l (ritzTruncError P hs Δt u u_t n : BeamH10 P.l)
  let A₂ : ℕ → BeamL2 P.l := fun n ↦ (P.J / P.b) •
    backwardDiff Δt (eq1GradResidual P hs φ (timeGrid Δt n))
      (eq1GradResidual P hs φ (timeGrid Δt (n - 1)))
  let A₃ : ℕ → BeamL2 P.l := fun n ↦ eq2GradResidual P hs u u_tt w (timeGrid Δt n)
  let A₄ : ℕ → BeamL2 P.l := fun n ↦ eq2ValResidual P hs φ (timeGrid Δt n)
  let Bv : ℕ → BeamL2 P.l := fun n ↦ h10GradL P.l ((E n).2.1 : BeamH10 P.l)
  let Bgq : ℕ → BeamL2 P.l := fun n ↦ h10GradL P.l ((E n).2.2.2.1 : BeamH10 P.l)
  let Bvq : ℕ → BeamL2 P.l := fun n ↦ h10ValL P.l ((E n).2.2.2.1 : BeamH10 P.l)
  obtain ⟨ha1, ha1d, ha2, ha2d, ha3, ha3d, ha4, ha4d⟩ :=
    sbp_sequences_bounds P hs hT hΔt hNT hreg
  have hBv : ∀ k, (P.J * P.μ / P.b) * ‖Bv k‖ ^ 2 ≤ Z k := fun k ↦
    (errorEnergyZ_comp_bounds P hs (E k)).2.2.1
  have hBgq : ∀ k, P.δ * ‖Bgq k‖ ^ 2 ≤ Z k := fun k ↦
    (errorEnergyZ_comp_bounds P hs (E k)).2.2.2.2.1
  have hBvq : ∀ k, P.ξ * ‖Bvq k‖ ^ 2 ≤ Z k := fun k ↦
    (errorEnergyZ_comp_bounds P hs (E k)).2.2.2.2.2.1
  have hgron_ineq : ∀ j, 1 ≤ j → j ≤ N →
      Z j ≤ (8 / c₁) * Z 0 + C_for * (h ^ 2 + Δt ^ 2) + C_g * Δt * ∑ n ∈ Finset.Icc 1 j, Z n := by
    intro j hj1 hjN
    have hpt : ∀ n ∈ Finset.Icc 1 j, discreteEnergy P hs (E n) - discreteEnergy P hs (E (n - 1)) ≤
        Δt * Z n + Δt * (K ^ 6 * S0) + Δt * ⟪A₁ n, backwardDiff Δt (Bv n) (Bv (n - 1))⟫_ℝ +
        Δt * ⟪A₂ n, backwardDiff Δt (Bv n) (Bv (n - 1))⟫_ℝ +
        Δt * ⟪A₃ n, backwardDiff Δt (Bgq n) (Bgq (n - 1))⟫_ℝ +
        Δt * ⟪A₄ n, backwardDiff Δt (Bvq n) (Bvq (n - 1))⟫_ℝ := by
      intro n hn; rw [Finset.mem_Icc] at hn
      have hmul := mul_le_mul_of_nonneg_left
        (step_nonSBP_bound P hs hT hΔt hNT hn.1 (hn.2.trans hjN) htraj hreg) hΔt.le
      rw [mul_div_cancel₀ _ hΔt.ne'] at hmul
      have hbd_v := map_backwardDiff (h10GradL P.l) Δt ((E n).2.1 : BeamH10 P.l)
        ((E (n - 1)).2.1 : BeamH10 P.l)
      have hbd_gq := map_backwardDiff (h10GradL P.l) Δt ((E n).2.2.2.1 : BeamH10 P.l)
        ((E (n - 1)).2.2.2.1 : BeamH10 P.l)
      have hbd_vq := map_backwardDiff (h10ValL P.l) Δt ((E n).2.2.2.1 : BeamH10 P.l)
        ((E (n - 1)).2.2.2.1 : BeamH10 P.l)
      have hA1 : ⟪A₁ n, backwardDiff Δt (Bv n) (Bv (n - 1))⟫_ℝ =
          -(P.J * P.μ / P.b) * ⟪h10GradL P.l (ritzTruncError P hs Δt u u_t n : BeamH10 P.l),
            backwardDiff Δt (Bv n) (Bv (n - 1))⟫_ℝ := by dsimp only [A₁]; rw [real_inner_smul_left]
      have hA2 : ⟪A₂ n, backwardDiff Δt (Bv n) (Bv (n - 1))⟫_ℝ = (P.J / P.b) * ⟪backwardDiff Δt
          (eq1GradResidual P hs φ (timeGrid Δt n)) (eq1GradResidual P hs φ (timeGrid Δt (n - 1))),
          backwardDiff Δt (Bv n) (Bv (n - 1))⟫_ℝ := by dsimp only [A₂]; rw [real_inner_smul_left]
      rw [hA1, hA2, ← hbd_v, ← hbd_gq, ← hbd_vq]
      change discreteEnergy P hs (E n) - discreteEnergy P hs (E (n - 1)) ≤ _; linarith only [hmul]
    have hsum := Finset.sum_le_sum hpt
    have htele : ∑ n ∈ Finset.Icc 1 j,
        (discreteEnergy P hs (E n) - discreteEnergy P hs (E (n - 1))) =
        discreteEnergy P hs (E j) - discreteEnergy P hs (E 0) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hj1)
      simpa using sum_Icc_sub_pred_add_lagged_eq (fun n ↦ discreteEnergy P hs (E n)) (fun _ ↦ 0) 0 m
    rw [htele] at hsum
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
      Nat.card_Icc] at hsum
    have hjT : ((j : ℝ) * Δt) ≤ T :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjN) hΔt.le).trans hNT
    have hcard_mul : Δt * (((j + 1 - 1 : ℕ) : ℝ) * (K ^ 6 * S0)) ≤ T * (K ^ 6 * S0) := by
      rw [Nat.add_sub_cancel]
      exact (mul_le_mul_of_nonneg_right hjT (mul_nonneg (by positivity) hS0)).trans_eq' (by ring)
    have hwv : 0 < P.J * P.μ / P.b := by
      have := P.J_pos; have := P.μ_pos; have := P.b_pos; positivity
    have hb1 := sbp_term_bound A₁ Bv hΔt hNT hc₁_pos hwv hS0 (by positivity) hZ_nn hBv ha1 ha1d
      hj1 hjN
    have hb2 := sbp_term_bound A₂ Bv hΔt hNT hc₁_pos hwv hS0 (by positivity) hZ_nn hBv ha2 ha2d
      hj1 hjN
    have hb3 := sbp_term_bound A₃ Bgq hΔt hNT hc₁_pos P.δ_pos hS0 (by positivity) hZ_nn hBgq
      (fun n _ hnN ↦ ha3 n hnN) (fun n hn2 hnN ↦ ha3d n (by omega) hnN) hj1 hjN
    have hb4 := sbp_term_bound A₄ Bvq hΔt hNT hc₁_pos P.ξ_pos hS0 (by positivity) hZ_nn hBvq
      (fun n _ hnN ↦ ha4 n hnN) (fun n hn2 hnN ↦ ha4d n (by omega) hnN) hj1 hjN
    have heq_j := (errorEnergyZ_equiv_two_mul_discreteEnergy P hs (E j)).1
    have heq_0 := (errorEnergyZ_equiv_two_mul_discreteEnergy P hs (E 0)).2
    have hmul_S := mul_le_mul_of_nonneg_right (gronwall_coeff_S0_bound hc₁_pos hT hK15) hS0
    have hhalf : (c₁ / 2) * Z j ≤ 4 * Z 0 + (2 * T + 1) * (2 * K ^ 6 + C_sbp) * S0 +
        4 * (Δt * ∑ n ∈ Finset.Icc 1 j, Z n) := by
      change errorCoercivityConst P * Z j ≤ 2 * discreteEnergy P hs (E j) at heq_j
      change 2 * discreteEnergy P hs (E 0) ≤ 2 * Z 0 at heq_0
      have h2c : c₁ = errorCoercivityConst P := rfl
      linarith only [hsum, hcard_mul, hb1, hb2, hb3, hb4, heq_j, heq_0, hmul_S, h2c]
    have hmul2 :=
      mul_le_mul_of_nonneg_left hhalf (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hc₁_pos.le)
    have hlhs : (2 / c₁) * ((c₁ / 2) * Z j) = Z j := by field_simp [hc₁_pos.ne']
    rw [hlhs] at hmul2
    calc Z j ≤ (2 / c₁) * (4 * Z 0 + (2 * T + 1) * (2 * K ^ 6 + C_sbp) * S0 +
            4 * (Δt * ∑ n ∈ Finset.Icc 1 j, Z n)) := hmul2
      _ = (8 / c₁) * Z 0 + C_for * (h ^ 2 + Δt ^ 2) + C_g * Δt * ∑ n ∈ Finset.Icc 1 j, Z n := by
          dsimp only [C_for, C_g, S0]; ring
  intro n hn1 hnN
  have hstep : C_g * Δt ≤ 1 / 2 := by
    calc (8 / c₁) * Δt ≤ (8 / c₁) * (c₁ / 16) :=
          mul_le_mul_of_nonneg_left hΔt_le (div_nonneg (by norm_num) hc₁_pos.le)
      _ = 1 / 2 := by field_simp [hc₁_pos.ne']; ring
  set R_const : ℝ := (8 / c₁) * Z 0 + C_for * (h ^ 2 + Δt ^ 2)
  have hR_nn : 0 ≤ R_const := by have := hZ_nn 0; positivity
  have hgron := implicit_discrete_gronwall_exp (A := Z) (R := fun _ ↦ R_const) (C₀ := 1)
    (C₁ := C_g) (k := Δt) (m := n) (J := N) hZ_nn hR_nn (fun _ _ _ _ _ ↦ le_rfl) zero_le_one
    hCg_pos.le hΔt.le hstep (fun j hj1 hjN ↦ by simpa only [one_mul] using hgron_ineq j hj1 hjN)
    hn1 hnN
  have hexp : Real.exp (2 * C_g * Δt * (N : ℝ)) ≤ Real.exp (2 * C_g * T) :=
    Real.exp_le_exp.mpr (by
      calc 2 * C_g * Δt * (N : ℝ) = (2 * C_g) * ((N : ℝ) * Δt) := by ring
        _ ≤ (2 * C_g) * T := mul_le_mul_of_nonneg_left hNT (by positivity))
  calc Z n ≤ 2 * 1 * Real.exp (2 * C_g * Δt * (N : ℝ)) * R_const := hgron
    _ ≤ 2 * Real.exp (2 * C_g * T) * R_const := by
        rw [mul_one]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (by norm_num)) hR_nn
    _ = 2 * (8 / c₁) * Real.exp (2 * C_g * T) * Z 0 +
          2 * C_for * Real.exp (2 * C_g * T) * (h ^ 2 + Δt ^ 2) := by dsimp only [R_const]; ring

/-! ### Theorem 4a: Unconditional 5-term + acceleration error estimate under raw Ritz init -/

private lemma norm_sq_triangle_proj {P : PorousCoefficients} (a p e : BeamL2 P.l) :
    ‖a - e‖ ^ 2 ≤ 2 * ‖a - p‖ ^ 2 + 2 * ‖p - e‖ ^ 2 := by
  have h : a - e = (a - p) + (p - e) := by abel
  have ht := norm_add_le (a - p) (p - e); rw [← h] at ht
  nlinarith only [ht, sq_nonneg (‖a - p‖ - ‖p - e‖), norm_nonneg (a - e)]

private lemma seven_terms_algebra {C_Z w_min S b1 b2 b3 b4 b5 b6 b7 B : ℝ}
    (hB : B = b1 + b2 + b3 + b4 + b5 + b6 + b7) :
    (2 * (C_Z / w_min) * S + 2 * (b1 * S)) + (2 * (C_Z / w_min) * S + 2 * (b2 * S)) +
      (2 * (C_Z / w_min) * S + 2 * (b3 * S)) + (2 * (C_Z / w_min) * S + 2 * (b4 * S)) +
      (2 * (C_Z / w_min) * S + 2 * (b5 * S)) + (2 * (C_Z / w_min) * S + 2 * (b6 * S)) +
      (2 * (C_Z / w_min) * S + 2 * (b7 * S)) =
      (2 * (7 / w_min) * C_Z + 2 * B) * S := by
  rw [hB]; ring

private lemma errorEnergyZ_of_coe_zeros (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (S : DiscreteState P hs) (h1 : (S.1 : BeamH10 P.l) = 0) (h2 : (S.2.1 : BeamH10 P.l) = 0)
    (h4 : (S.2.2.2.1 : BeamH10 P.l) = 0) (h5 : (S.2.2.2.2 : BeamH10 P.l) = 0) :
    errorEnergyZ P hs S =
      (P.J * P.ρ / P.b) * ‖h10ValL P.l (S.2.2.1 : BeamH10 P.l)‖ ^ 2 := by
  rw [errorEnergyZ_def, h1, h2, h4, h5]
  simp only [map_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, add_zero, zero_add]

private lemma coe_projErr_1 (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) (Δt : ℝ)
    (u u_t u_tt φ w : ℝ → BeamH10 P.l) (seq : ℕ → DiscreteState P hs) (n : ℕ) :
    ((projectedErrorState P hs Δt u u_t u_tt φ w seq n).1 : BeamH10 P.l) =
      ((seq n).1 : BeamH10 P.l) - ritzProjL P hs (u (timeGrid Δt n)) := by
  rw [projectedErrorState_def]; dsimp only; rw [Submodule.coe_sub, coe_ritzProjOntoL_apply]

private lemma coe_projErr_2 (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) (Δt : ℝ)
    (u u_t u_tt φ w : ℝ → BeamH10 P.l) (seq : ℕ → DiscreteState P hs) (n : ℕ) :
    ((projectedErrorState P hs Δt u u_t u_tt φ w seq n).2.1 : BeamH10 P.l) =
      ((seq n).2.1 : BeamH10 P.l) - ritzProjL P hs (u_t (timeGrid Δt n)) := by
  rw [projectedErrorState_def]; dsimp only; rw [Submodule.coe_sub, coe_ritzProjOntoL_apply]

private lemma coe_projErr_3 (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) (Δt : ℝ)
    (u u_t u_tt φ w : ℝ → BeamH10 P.l) (seq : ℕ → DiscreteState P hs) (n : ℕ) :
    ((projectedErrorState P hs Δt u u_t u_tt φ w seq n).2.2.1 : BeamH10 P.l) =
      (effectiveAccel P hs seq n : BeamH10 P.l) - ritzProjL P hs (u_tt (timeGrid Δt n)) := by
  rw [projectedErrorState_def]; dsimp only; rw [Submodule.coe_sub, coe_ritzProjOntoL_apply]

private lemma coe_projErr_4 (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) (Δt : ℝ)
    (u u_t u_tt φ w : ℝ → BeamH10 P.l) (seq : ℕ → DiscreteState P hs) (n : ℕ) :
    ((projectedErrorState P hs Δt u u_t u_tt φ w seq n).2.2.2.1 : BeamH10 P.l) =
      ((seq n).2.2.2.1 : BeamH10 P.l) - ritzProjL P hs (φ (timeGrid Δt n)) := by
  rw [projectedErrorState_def]; dsimp only; rw [Submodule.coe_sub, coe_ritzProjOntoL_apply]

private lemma coe_projErr_5 (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) (Δt : ℝ)
    (u u_t u_tt φ w : ℝ → BeamH10 P.l) (seq : ℕ → DiscreteState P hs) (n : ℕ) :
    ((projectedErrorState P hs Δt u u_t u_tt φ w seq n).2.2.2.2 : BeamH10 P.l) =
      ((seq n).2.2.2.2 : BeamH10 P.l) - ritzProjL P hs (w (timeGrid Δt n)) := by
  rw [projectedErrorState_def]; dsimp only; rw [Submodule.coe_sub, coe_ritzProjOntoL_apply]

private def ritzSupScale (P : PorousCoefficients) (T : ℝ)
    (u u_t u_tt φ w : ℝ → BeamH20 P.l) : ℝ :=
  supNormOn T (fun t ↦ h20LaplacianL P.l (u_t t)) ^ 2 * P.l ^ 2 +
    supNormOn T (fun t ↦ h20LaplacianL P.l (u_tt t)) ^ 2 * P.l ^ 2 +
    supNormOn T (fun t ↦ h20LaplacianL P.l (u_t t)) ^ 2 +
    supNormOn T (fun t ↦ h20LaplacianL P.l (u t)) ^ 2 +
    supNormOn T (fun t ↦ h20LaplacianL P.l (φ t)) ^ 2 +
    supNormOn T (fun t ↦ h20LaplacianL P.l (φ t)) ^ 2 * P.l ^ 2 +
    supNormOn T (fun t ↦ h20LaplacianL P.l (w t)) ^ 2 * P.l ^ 2

private lemma seven_terms_from_errorEnergyZ_core (P : PorousCoefficients) {T : ℝ}
    {s : ℕ} (hs : 2 ≤ s) {Δt : ℝ} {N n : ℕ} (hΔt : 0 < Δt) (hNT : (N : ℝ) * Δt ≤ T)
    (hn1 : 1 ≤ n) (hnN : n ≤ N) (seq : ℕ → DiscreteState P hs)
    {u u_t u_tt φ w : ℝ → BeamH20 P.l}
    (hcu : ContinuousOn u (Icc 0 T)) (hcut : ContinuousOn u_t (Icc 0 T))
    (hcutt : ContinuousOn u_tt (Icc 0 T)) (hcφ : ContinuousOn φ (Icc 0 T))
    (hcw : ContinuousOn w (Icc 0 T))
    {C_Z w_min : ℝ} (hw_min : 0 < w_min)
    (hw1 : w_min ≤ P.ρ) (hw2 : w_min ≤ P.J * P.ρ / P.b) (hw3 : w_min ≤ P.J * P.μ / P.b)
    (hw4 : w_min ≤ P.μ) (hw5 : w_min ≤ P.δ) (hw6 : w_min ≤ P.ξ) (hw7 : w_min ≤ P.α)
    (hZ_bd : errorEnergyZ P hs (projectedErrorState P hs Δt
      (fun t ↦ h20ToH10L P.l (u t)) (fun t ↦ h20ToH10L P.l (u_t t))
      (fun t ↦ h20ToH10L P.l (u_tt t)) (fun t ↦ h20ToH10L P.l (φ t))
      (fun t ↦ h20ToH10L P.l (w t)) seq n) ≤ C_Z * (meshStep P s ^ 2 + Δt ^ 2)) :
    let tn := timeGrid Δt n
    ‖h10ValL P.l ((seq n).2.1 : BeamH10 P.l) - h20ValL P.l (u_t tn)‖ ^ 2 +
      ‖h10ValL P.l ((seq n).2.2.1 : BeamH10 P.l) - h20ValL P.l (u_tt tn)‖ ^ 2 +
      ‖h10GradL P.l ((seq n).2.1 : BeamH10 P.l) - h20GradL P.l (u_t tn)‖ ^ 2 +
      ‖h10GradL P.l ((seq n).1 : BeamH10 P.l) - h20GradL P.l (u tn)‖ ^ 2 +
      ‖h10GradL P.l ((seq n).2.2.2.1 : BeamH10 P.l) - h20GradL P.l (φ tn)‖ ^ 2 +
      ‖h10ValL P.l ((seq n).2.2.2.1 : BeamH10 P.l) - h20ValL P.l (φ tn)‖ ^ 2 +
      ‖h10ValL P.l ((seq n).2.2.2.2 : BeamH10 P.l) - h20ValL P.l (w tn)‖ ^ 2 ≤
      (2 * (7 / w_min) * C_Z + 2 * ritzSupScale P T u u_t u_tt φ w) *
        (meshStep P s ^ 2 + Δt ^ 2) := by
  intro tn
  set S : ℝ := meshStep P s ^ 2 + Δt ^ 2
  have hc := errorEnergyZ_comp_bounds P hs (projectedErrorState P hs Δt
    (fun t ↦ h20ToH10L P.l (u t)) (fun t ↦ h20ToH10L P.l (u_t t))
    (fun t ↦ h20ToH10L P.l (u_tt t)) (fun t ↦ h20ToH10L P.l (φ t))
    (fun t ↦ h20ToH10L P.l (w t)) seq n)
  have htnI := timeGrid_mem_Icc hΔt hNT hnN
  have hl_s : meshStep P s ^ 4 ≤ P.l ^ 2 * meshStep P s ^ 2 := by
    have h2 : meshStep P s ^ 2 ≤ P.l ^ 2 :=
      pow_le_pow_left₀ (meshStep_nonneg P s) (meshStep_le_length P (by omega)) 2
    calc meshStep P s ^ 4 = meshStep P s ^ 2 * meshStep P s ^ 2 := by ring
      _ ≤ P.l ^ 2 * meshStep P s ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  have hlap (f : ℝ → BeamH20 P.l) (hf : ContinuousOn f (Icc 0 T)) :
      ‖h20LaplacianL P.l (f tn)‖ ≤ supNormOn T (fun t ↦ h20LaplacianL P.l (f t)) :=
    norm_le_supNormOn ((h20LaplacianL P.l).continuous.comp_continuousOn hf) htnI
  have hrg (f : ℝ → BeamH20 P.l) (hf : ContinuousOn f (Icc 0 T)) :
      ‖h10GradL P.l (ritzProjL P hs (h20ToH10L P.l (f tn))) - h20GradL P.l (f tn)‖ ^ 2 ≤
        supNormOn T (fun t ↦ h20LaplacianL P.l (f t)) ^ 2 * S := by
    rw [norm_sub_rev, h20GradL_apply, ← map_sub]
    have hsq := pow_le_pow_left₀ (norm_nonneg _)
      ((norm_h10Grad_h20_sub_ritzProjL_le P hs (f tn)).trans
        (mul_le_mul_of_nonneg_left (hlap f hf) (meshStep_nonneg P s))) 2
    rw [mul_pow] at hsq
    exact (hsq.trans_eq (mul_comm _ _)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg Δt)) (sq_nonneg _))
  have hrv (f : ℝ → BeamH20 P.l) (hf : ContinuousOn f (Icc 0 T)) :
      ‖h10ValL P.l (ritzProjL P hs (h20ToH10L P.l (f tn))) - h20ValL P.l (f tn)‖ ^ 2 ≤
        supNormOn T (fun t ↦ h20LaplacianL P.l (f t)) ^ 2 * P.l ^ 2 * S := by
    rw [norm_sub_rev, h20ValL_apply, ← map_sub]
    have hsq := pow_le_pow_left₀ (norm_nonneg _)
      ((norm_h10Val_h20_sub_ritzProjL_le P hs (f tn)).trans
        (mul_le_mul_of_nonneg_left (hlap f hf) (sq_nonneg (meshStep P s)))) 2
    rw [mul_pow, show (meshStep P s ^ 2) ^ 2 = meshStep P s ^ 4 by ring] at hsq
    have h1 := (hsq.trans_eq (mul_comm _ _)).trans (mul_le_mul_of_nonneg_left hl_s (sq_nonneg _))
    have h2 : supNormOn T (fun t ↦ h20LaplacianL P.l (f t)) ^ 2 * (P.l ^ 2 * meshStep P s ^ 2) =
        supNormOn T (fun t ↦ h20LaplacianL P.l (f t)) ^ 2 * P.l ^ 2 * meshStep P s ^ 2 := by ring
    exact (h1.trans_eq h2).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg Δt)) (by positivity))
  have heff_n : effectiveAccel P hs seq n = (seq n).2.2.1 :=
    ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
  have hcomp_bd {w_c : ℝ} (hwc : w_min ≤ w_c) {d : BeamL2 P.l} (hx : w_c * ‖d‖ ^ 2 ≤ C_Z * S) :
      ‖d‖ ^ 2 ≤ (C_Z / w_min) * S := by
    have h1 := (mul_le_mul_of_nonneg_right hwc (sq_nonneg ‖d‖)).trans hx
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hw_min.le)
    rw [← mul_assoc, inv_mul_cancel₀ hw_min.ne', one_mul] at h2
    exact h2.trans_eq (by ring)
  have htermV (f : ℝ → BeamH20 P.l) (hf : ContinuousOn f (Icc 0 T)) (v_h : BeamH10 P.l) {w_c : ℝ}
      (hwc : w_min ≤ w_c)
      (hx : w_c * ‖h10ValL P.l (v_h - ritzProjL P hs (h20ToH10L P.l (f tn)))‖ ^ 2 ≤ C_Z * S) :
      ‖h10ValL P.l v_h - h20ValL P.l (f tn)‖ ^ 2 ≤ 2 * (C_Z / w_min) * S +
        2 * (supNormOn T (fun t ↦ h20LaplacianL P.l (f t)) ^ 2 * P.l ^ 2 * S) := by
    have hE := hcomp_bd hwc hx; rw [map_sub] at hE
    have htr := norm_sq_triangle_proj (h10ValL P.l v_h)
      (h10ValL P.l (ritzProjL P hs (h20ToH10L P.l (f tn)))) (h20ValL P.l (f tn))
    have hrvf := hrv f hf
    linarith only [htr, hE, hrvf]
  have htermG (f : ℝ → BeamH20 P.l) (hf : ContinuousOn f (Icc 0 T)) (v_h : BeamH10 P.l) {w_c : ℝ}
      (hwc : w_min ≤ w_c)
      (hx : w_c * ‖h10GradL P.l (v_h - ritzProjL P hs (h20ToH10L P.l (f tn)))‖ ^ 2 ≤ C_Z * S) :
      ‖h10GradL P.l v_h - h20GradL P.l (f tn)‖ ^ 2 ≤ 2 * (C_Z / w_min) * S +
        2 * (supNormOn T (fun t ↦ h20LaplacianL P.l (f t)) ^ 2 * S) := by
    have hE := hcomp_bd hwc hx; rw [map_sub] at hE
    have htr := norm_sq_triangle_proj (h10GradL P.l v_h)
      (h10GradL P.l (ritzProjL P hs (h20ToH10L P.l (f tn)))) (h20GradL P.l (f tn))
    have hrgf := hrg f hf
    linarith only [htr, hE, hrgf]
  have b1 := htermV u_t hcut ((seq n).2.1 : BeamH10 P.l) hw1 (by
    have hz := hc.1.trans hZ_bd; rwa [coe_projErr_2] at hz)
  have b2 := htermV u_tt hcutt ((seq n).2.2.1 : BeamH10 P.l) hw2 (by
    have hz := hc.2.1.trans hZ_bd; rwa [coe_projErr_3, heff_n] at hz)
  have b3 := htermG u_t hcut ((seq n).2.1 : BeamH10 P.l) hw3 (by
    have hz := hc.2.2.1.trans hZ_bd; rwa [coe_projErr_2] at hz)
  have b4 := htermG u hcu ((seq n).1 : BeamH10 P.l) hw4 (by
    have hz := hc.2.2.2.1.trans hZ_bd; rwa [coe_projErr_1] at hz)
  have b5 := htermG φ hcφ ((seq n).2.2.2.1 : BeamH10 P.l) hw5 (by
    have hz := hc.2.2.2.2.1.trans hZ_bd; rwa [coe_projErr_4] at hz)
  have b6 := htermV φ hcφ ((seq n).2.2.2.1 : BeamH10 P.l) hw6 (by
    have hz := hc.2.2.2.2.2.1.trans hZ_bd; rwa [coe_projErr_4] at hz)
  have b7 := htermV w hcw ((seq n).2.2.2.2 : BeamH10 P.l) hw7 (by
    have hz := hc.2.2.2.2.2.2.trans hZ_bd; rwa [coe_projErr_5] at hz)
  have hsum := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add b1 b2) b3) b4)
    b5) b6) b7
  refine hsum.trans_eq ?_
  simpa only [mul_assoc] using seven_terms_algebra (S := S) (ritzSupScale.eq_1 P T u u_t u_tt φ w)


private lemma errorEnergyZ_projected_ritzInit_zero (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (Δt : ℝ) {u u_t u_tt φ w : ℝ → BeamH20 P.l} {seq : ℕ → DiscreteState P hs}
    (h0 : seq 0 = ritzInitialState P hs (u 0) (u_t 0) (u_tt 0) (φ 0) (w 0))
    (heq1 : WeakEq1 P (h20ToH10L P.l (u 0)) (h20ValL P.l (u_tt 0)) (h20ToH10L P.l (φ 0))) :
    errorEnergyZ P hs (projectedErrorState P hs Δt
      (fun t ↦ h20ToH10L P.l (u t)) (fun t ↦ h20ToH10L P.l (u_t t))
      (fun t ↦ h20ToH10L P.l (u_tt t)) (fun t ↦ h20ToH10L P.l (φ t))
      (fun t ↦ h20ToH10L P.l (w t)) seq 0) ≤
      (P.J * P.ρ / P.b) *
        (‖h20GradL P.l (u_tt 0)‖ + (P.b / P.ρ) * ‖h20LaplacianL P.l (φ 0)‖) ^ 2 *
        (meshStep P s) ^ 2 := by
  let u1 := fun t ↦ h20ToH10L P.l (u t); let ut1 := fun t ↦ h20ToH10L P.l (u_t t)
  let utt1 := fun t ↦ h20ToH10L P.l (u_tt t); let φ1 := fun t ↦ h20ToH10L P.l (φ t)
  let w1 := fun t ↦ h20ToH10L P.l (w t)
  let E0 := projectedErrorState P hs Δt u1 ut1 utt1 φ1 w1 seq 0
  have h1 : (E0.1 : BeamH10 P.l) = 0 := by
    rw [coe_projErr_1, timeGrid_zero,
      congrArg (fun S : DiscreteState P hs ↦ (S.1 : BeamH10 P.l)) h0, ritzInitialState_def]
    exact sub_eq_zero.mpr (coe_ritzProjOntoL_apply P hs _)
  have h2 : (E0.2.1 : BeamH10 P.l) = 0 := by
    rw [coe_projErr_2, timeGrid_zero,
      congrArg (fun S : DiscreteState P hs ↦ (S.2.1 : BeamH10 P.l)) h0, ritzInitialState_def]
    exact sub_eq_zero.mpr (coe_ritzProjOntoL_apply P hs _)
  have h4 : (E0.2.2.2.1 : BeamH10 P.l) = 0 := by
    rw [coe_projErr_4, timeGrid_zero,
      congrArg (fun S : DiscreteState P hs ↦ (S.2.2.2.1 : BeamH10 P.l)) h0, ritzInitialState_def]
    exact sub_eq_zero.mpr (coe_ritzProjOntoL_apply P hs _)
  have h5 : (E0.2.2.2.2 : BeamH10 P.l) = 0 := by
    rw [coe_projErr_5, timeGrid_zero,
      congrArg (fun S : DiscreteState P hs ↦ (S.2.2.2.2 : BeamH10 P.l)) h0, ritzInitialState_def]
    exact sub_eq_zero.mpr (coe_ritzProjOntoL_apply P hs _)
  have h3 : (E0.2.2.1 : BeamH10 P.l) =
      (zCompatZero P hs (u 0) (φ 0) : BeamH10 P.l) - ritzProjL P hs (h20ToH10L P.l (u_tt 0)) := by
    rw [coe_projErr_3, effectiveAccel_def, timeGrid_zero,
      congrArg (fun S : DiscreteState P hs ↦ S.1) h0,
      congrArg (fun S : DiscreteState P hs ↦ S.2.2.2.1) h0, ritzInitialState_def]
    simp only [↓reduceIte]; rfl
  rw [show projectedErrorState P hs Δt
      (fun t ↦ h20ToH10L P.l (u t)) (fun t ↦ h20ToH10L P.l (u_t t))
      (fun t ↦ h20ToH10L P.l (u_tt t)) (fun t ↦ h20ToH10L P.l (φ t))
      (fun t ↦ h20ToH10L P.l (w t)) seq 0 = E0 from rfl,
    errorEnergyZ_of_coe_zeros P hs E0 h1 h2 h4 h5, h3]
  have hζ0 := norm_zCompatZero_sub_ritzProjL_le P hs heq1
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hζ0 2; rw [mul_pow] at hsq
  have hJrb : 0 ≤ P.J * P.ρ / P.b := by
    have := P.J_pos; have := P.ρ_pos; have := P.b_pos; positivity
  exact (mul_le_mul_of_nonneg_left hsq hJrb).trans_eq (by ring)

/-- **Theorem 4a (unconditional 5-term + acceleration `O(h² + Δt²)` estimate under raw Ritz
initialization)**: for every `IsRegularExactSolution` on `[0, T]` (`0 < T`), starting from
`ritzInitialState`, all five spatial/velocity/porous/thermal error components (plus acceleration)
converge unconditionally at rate `O(h² + Δt²)`. -/
theorem apriori_error_five_terms_ritzInit (P : PorousCoefficients) {T : ℝ} (hT : 0 < T)
    {u u_t u_tt u_ttt : ℝ → BeamH20 P.l} {u_tttt : ℝ → BeamH10 P.l}
    {φ φ_t φ_tt : ℝ → BeamH20 P.l} {φ_ttt : ℝ → BeamH10 P.l}
    {w w_t : ℝ → BeamH20 P.l} {w_tt w_ttt : ℝ → BeamH10 P.l}
    (hsol : IsRegularExactSolution P T u u_t u_tt u_ttt u_tttt φ φ_t φ_tt φ_ttt w w_t w_tt w_ttt) :
    ∃ (C Δt₀ : ℝ), 0 < C ∧ 0 < Δt₀ ∧
      ∀ {s : ℕ} (hs : 2 ≤ s) {Δt : ℝ}, 0 < Δt → Δt ≤ Δt₀ →
        ∀ {N : ℕ}, (N : ℝ) * Δt ≤ T → ∀ {seq : ℕ → DiscreteState P hs},
          DiscreteTrajectoryNP P hs Δt N
            (ritzInitialState P hs (u 0) (u_t 0) (u_tt 0) (φ 0) (w 0)) seq →
            ∀ n, 1 ≤ n → n ≤ N →
              let tn := timeGrid Δt n
              ‖h10ValL P.l ((seq n).2.1 : BeamH10 P.l) - h20ValL P.l (u_t tn)‖ ^ 2 +
                ‖h10ValL P.l ((seq n).2.2.1 : BeamH10 P.l) - h20ValL P.l (u_tt tn)‖ ^ 2 +
                ‖h10GradL P.l ((seq n).2.1 : BeamH10 P.l) - h20GradL P.l (u_t tn)‖ ^ 2 +
                ‖h10GradL P.l ((seq n).1 : BeamH10 P.l) - h20GradL P.l (u tn)‖ ^ 2 +
                ‖h10GradL P.l ((seq n).2.2.2.1 : BeamH10 P.l) - h20GradL P.l (φ tn)‖ ^ 2 +
                ‖h10ValL P.l ((seq n).2.2.2.1 : BeamH10 P.l) - h20ValL P.l (φ tn)‖ ^ 2 +
                ‖h10ValL P.l ((seq n).2.2.2.2 : BeamH10 P.l) - h20ValL P.l (w tn)‖ ^ 2 ≤
                C * ((meshStep P s) ^ 2 + Δt ^ 2) := by
  obtain ⟨C_init, C_err, Δt₀, hCi, hCe, hΔt₀, hgron⟩ :=
    projectedError_gronwall_bound P hT hsol.toH1Base
  have hρ := P.ρ_pos; have hJ := P.J_pos; have hb := P.b_pos
  have hμ := P.μ_pos; have hδ := P.δ_pos; have hξ := P.ξ_pos; have hα := P.α_pos
  let w_min : ℝ := min P.ρ (min (P.J * P.ρ / P.b) (min (P.J * P.μ / P.b)
    (min P.μ (min P.δ (min P.ξ P.α)))))
  have hw_min : 0 < w_min := by positivity
  let L₂ : ℝ := ‖h20GradL P.l (u_tt 0)‖ + (P.b / P.ρ) * ‖h20LaplacianL P.l (φ 0)‖
  have hL2_nn : 0 ≤ L₂ := by positivity
  let B_ritz : ℝ := ritzSupScale P T u u_t u_tt φ w
  have hBr_nn : 0 ≤ B_ritz := by dsimp only [B_ritz, ritzSupScale]; positivity
  let C_Z : ℝ := C_init * ((P.J * P.ρ / P.b) * L₂ ^ 2) + C_err
  have hCZ_pos : 0 < C_Z := by positivity
  let C : ℝ := 2 * (7 / w_min) * C_Z + 2 * B_ritz + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨C, Δt₀, hC_pos, hΔt₀, ?_⟩
  intro s hs Δt hΔt hΔt_le N hNT seq htraj n hn1 hnN
  dsimp only
  have hZ0 := errorEnergyZ_projected_ritzInit_zero P hs Δt htraj.1 (hsol.eq1 0 ⟨le_rfl, hT.le⟩)
  have hZn := hgron hs hΔt hΔt_le hNT htraj n hn1 hnN
  have hZ_bd : errorEnergyZ P hs (projectedErrorState P hs Δt
      (fun t ↦ h20ToH10L P.l (u t)) (fun t ↦ h20ToH10L P.l (u_t t))
      (fun t ↦ h20ToH10L P.l (u_tt t)) (fun t ↦ h20ToH10L P.l (φ t))
      (fun t ↦ h20ToH10L P.l (w t)) seq n) ≤ C_Z * (meshStep P s ^ 2 + Δt ^ 2) := by
    have hleS : (meshStep P s) ^ 2 ≤ meshStep P s ^ 2 + Δt ^ 2 :=
      le_add_of_nonneg_right (sq_nonneg Δt)
    have hcm := mul_le_mul_of_nonneg_left hleS
      (by positivity : 0 ≤ C_init * ((P.J * P.ρ / P.b) * L₂ ^ 2))
    have hm := add_le_add_left (mul_le_mul_of_nonneg_left hZ0 hCi.le)
      (C_err * (meshStep P s ^ 2 + Δt ^ 2))
    have h1 := hZn.trans hm
    have h2 : C_init * ((P.J * P.ρ / P.b) * L₂ ^ 2 * meshStep P s ^ 2) +
        C_err * (meshStep P s ^ 2 + Δt ^ 2) ≤ C_Z * (meshStep P s ^ 2 + Δt ^ 2) := by
      dsimp only [C_Z]; linarith only [hcm]
    exact h1.trans h2
  have hw1 : w_min ≤ P.ρ := min_le_left _ _
  have hw2 : w_min ≤ P.J * P.ρ / P.b := (min_le_right _ _).trans (min_le_left _ _)
  have hw3 : w_min ≤ P.J * P.μ / P.b :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hw4 : w_min ≤ P.μ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hw5 : w_min ≤ P.δ := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hw6 : w_min ≤ P.ξ := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))))
  have hw7 : w_min ≤ P.α := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))))
  have h7 := seven_terms_from_errorEnergyZ_core P hs hΔt hNT hn1 hnN seq hsol.continuousOn_u
    hsol.continuousOn_ut hsol.continuousOn_utt hsol.continuousOn_φ hsol.continuousOn_w
    hw_min hw1 hw2 hw3 hw4 hw5 hw6 hw7 hZ_bd
  dsimp only at h7
  have hleC : 2 * (7 / w_min) * C_Z + 2 * B_ritz ≤ C := by dsimp only [C]; linarith only
  exact h7.trans (mul_le_mul_of_nonneg_right hleC (by positivity))

end Papers.arxiv_2205_04337
