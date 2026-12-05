module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aren Karapetyan, Andrea Iannelli, John
   Lygeros, "On the Regret of $\mathcal{H}_{\infty}$ Control", arXiv:2203.16237,
   https://arxiv.org/abs/2203.16237. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_16237.Examples

/-!
# Counterexamples to Source Statement Discrepancies

Compiling counterexamples on the Section V scalar system ($A = B = Q = R = Q_T = 1$, $x_0 = 4$)
of Aren Karapetyan, Andrea Iannelli, and John Lygeros, *On the Regret of
$\mathcal{H}_{\infty}$ Control* (`arXiv:2203.16237`), establishing three formal discrepancies
in `main.tex` under all standing assumptions:

- `erratum_main319_negative_lqrGain_not_schurStable`: the negative sign in
  $K = -(R + B^\top P B)^{-1} B^\top P A$ (`main.tex:319`) yields an unstable closed loop
  $F_{\mathrm{err}} = \varphi I_1$ ($\varphi > 1$) violating `main.tex:321`.
- `erratum_main400_g_sum_rhs_eq_zero_ne_lhs`: the infinite-horizon cross-term identity
  $\sum_{i=0}^{T-1} g_i = 2 \Delta w^\top L_g^\top (H \otimes I_{nT}) L_g w$ (`main.tex:400`)
  prints $w$ instead of $w^\star$; at $w = 0 \in \bar{\mathcal{L}}_2$, the right-hand side vanishes
  while the true sum is strictly negative.
- `erratum_main502_finite_g_sum_rhs_eq_zero_ne_lhs`: the analogous finite-horizon identity
  $\sum_{i=0}^{T-1} g_i = 2 \Delta w^\top L_g^{f\top} H^d L_g^f w$ (`main.tex:502`) prints $w$
  instead of $w^\star$; at $T = 100$ and $w = 0 \in \bar{\mathcal{L}}_2$, the right-hand side
  vanishes while the true sum is strictly negative.
-/

public section

namespace Papers.arxiv_2203_16237

open Filter Matrix
open scoped Topology Matrix

section PrivateHelpers

private lemma fin1_eq_smul_one (M : Matrix (Fin 1) (Fin 1) ℝ) :
    M = (M 0 0) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j
  fin_cases i; fin_cases j
  simp

private lemma fin1_isSymm_smul_one (a : ℝ) :
    (a • (1 : Matrix (Fin 1) (Fin 1) ℝ)).IsSymm := by
  ext i j
  fin_cases i; fin_cases j
  rfl

private lemma fin1_posSemidef_iff (a : ℝ) :
    (a • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef ↔ 0 ≤ a := by
  refine ⟨fun h ↦ ?_, fun ha ↦ ?_⟩
  · have h0 := h.dotProduct_mulVec_nonneg (fun _ ↦ (1 : ℝ))
    simpa [dotProduct, Matrix.mulVec] using h0
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr (fin1_isSymm_smul_one a)) fun x ↦ ?_
    simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    nlinarith [mul_self_nonneg (x 0)]

private lemma fin1_posDef_iff (a : ℝ) :
    (a • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef ↔ 0 < a := by
  refine ⟨fun h ↦ ?_, fun ha ↦ ?_⟩
  · have h0 := h.dotProduct_mulVec_pos (x := fun _ ↦ (1 : ℝ))
      (fun h1 ↦ one_ne_zero (congrFun h1 0))
    simpa [dotProduct, Matrix.mulVec] using h0
  · refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr (fin1_isSymm_smul_one a)) fun x hx ↦ ?_
    have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by rw [Fin.fin_one_eq_zero i, h0]; rfl)
    simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    exact (mul_pos ha (mul_self_pos.mpr hx0)).trans_eq (by ring)

private lemma fin1_inv_smul_one {a : ℝ} (ha : a ≠ 0) :
    (a • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ = a⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ ha, one_smul]

private lemma fin1_pow_smul_one (a : ℝ) (k : ℕ) :
    (a • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ^ k = (a ^ k) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, pow_succ]

private lemma fin1_isSchurStable_iff (a : ℝ) :
    (a • (1 : Matrix (Fin 1) (Fin 1) ℝ)).IsSchurStable ↔ |a| < 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ Matrix.isSchurStable_smul_one h⟩
  rw [Matrix.isSchurStable_iff] at h
  have h00 : Tendsto (fun k : ℕ ↦ ((a • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ^ k) 0 0) atTop (𝓝 0) :=
    (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp h) 0)) 0
  have hpow : Tendsto (fun k : ℕ ↦ a ^ k) atTop (𝓝 0) := by
    refine h00.congr fun k ↦ ?_
    simp [fin1_pow_smul_one]
  exact tendsto_pow_atTop_nhds_zero_iff.mp hpow

private lemma fin1_lqrControlHessian_smul_one (a : ℝ) :
    Matrix.lqrControlHessian (1 : Matrix (Fin 1) (Fin 1) ℝ) 1
        (a • (1 : Matrix (Fin 1) (Fin 1) ℝ)) =
      (1 + a) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [Matrix.lqrControlHessian_def]
  ext i j; fin_cases i; fin_cases j
  simp

private lemma fin1_lqrGain_smul_one {a : ℝ} (ha : 1 + a ≠ 0) :
    Matrix.lqrGain (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) 1
        (a • (1 : Matrix (Fin 1) (Fin 1) ℝ)) =
      (a / (1 + a)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [Matrix.lqrGain_def, fin1_lqrControlHessian_smul_one, fin1_inv_smul_one ha]
  ext i j; fin_cases i; fin_cases j
  simp [div_eq_inv_mul]; ring

private lemma fin1_hinfLambdaStep_smul_one (γ a : ℝ) :
    hinfLambdaStep (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) γ
        (a • (1 : Matrix (Fin 1) (Fin 1) ℝ)) =
      (1 + (1 - γ⁻¹ ^ 2) * a) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j; fin_cases i; fin_cases j
  simp [hinfLambdaStep_def]; ring

private lemma fin1_hinfSaddleStep_smul_one {γ a : ℝ} (hd : 1 + (1 - γ⁻¹ ^ 2) * a ≠ 0) :
    hinfSaddleStep (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 γ
        (a • (1 : Matrix (Fin 1) (Fin 1) ℝ)) =
      (1 + (1 - γ⁻¹ ^ 2) * a)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [hinfSaddleStep_def, fin1_hinfLambdaStep_smul_one, fin1_inv_smul_one hd, Matrix.mul_one]

private lemma scalar_goldenRatio_sq :
    ((1 + √5) / 2 : ℝ) ^ 2 = (1 + √5) / 2 + 1 := by
  have h5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith [h5]

private lemma scalar_goldenRatio_gt_one : (1 : ℝ) < (1 + √5) / 2 := by
  have h5 : (1 : ℝ) < √5 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

private lemma scalarHInf_alpha_pos {γ : ℝ} (hγ : γ ∈ Set.Icc (7 / 4 : ℝ) 2) :
    0 < 1 - γ⁻¹ ^ 2 := by
  have hinv_hi : γ⁻¹ ≤ 4 / 7 := by
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 7 / 4) hγ.1
    norm_num at this
    exact this
  have hinv_nn : 0 ≤ γ⁻¹ := inv_nonneg.mpr (by linarith [hγ.1])
  have hsq : γ⁻¹ ^ 2 ≤ 16 / 49 := by nlinarith
  linarith

end PrivateHelpers

section ErrataCounterexamples

/-- **Counterexample to `main.tex:319`**: defining the infinite-horizon offline LQR feedback gain
with a spurious negative sign $K_{\mathrm{err}} := -(R + B^\top P B)^{-1} B^\top P A$ on the
Section V scalar system ($A = B = Q = R = 1$, $P = \varphi I_1$) produces
$F_{\mathrm{err}} = A - B K_{\mathrm{err}} = \varphi I_1$ ($\varphi = (1+\sqrt{5})/2 > 1$),
which is **not** Schur stable (`¬ IsSchurStable F_err`, so `¬ F_err.realSpectralRadius < 1`) and
violates the Lyapunov equation $P = F^\top P F + Q + K^\top R K$ (`main.tex:321`). Removing the
spurious negative sign (`Matrix.lqrGain`) yields a Schur-stable closed loop satisfying
`main.tex:321`. -/
theorem erratum_main319_negative_lqrGain_not_schurStable :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let P := sectionVDareP
    let K_err := -((R + Bᵀ * P * B)⁻¹ * Bᵀ * P * A)
    let F_err := A - B * K_err
    let K_ok := Matrix.lqrGain A B R P
    Matrix.IsStabilizingDARE A B Q R P ∧
      F_err = P ∧
      ¬ F_err.IsSchurStable ∧
      ¬ (F_err.realSpectralRadius < 1) ∧
      F_errᵀ * P * F_err + Q + K_errᵀ * R * K_err ≠ P ∧
      (A - B * K_ok).IsSchurStable ∧
      (A - B * K_ok)ᵀ * P * (A - B * K_ok) + Q + K_okᵀ * R * K_ok = P := by
  intro A B Q R P K_err F_err K_ok
  rcases sectionV_scalar_dare with ⟨hP, _, _⟩
  rcases Matrix.isStabilizingDARE_iff.mp hP with ⟨hP_psd, hdare, hF_ok⟩
  let φ : ℝ := (1 + √5) / 2
  have hφ_gt : 1 < φ := scalar_goldenRatio_gt_one
  have hφ_sq : φ ^ 2 = φ + 1 := scalar_goldenRatio_sq
  have h1φ_pos : 0 < 1 + φ := by linarith
  have hH_inv : (R + Bᵀ * P * B)⁻¹ = (1 + φ)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    have hH : R + Bᵀ * P * B = (1 + φ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      dsimp only [R, B, P]
      rw [sectionVDareP_def]
      ext i j; fin_cases i; fin_cases j; simp [φ]
    rw [hH, fin1_inv_smul_one h1φ_pos.ne']
  have hK_eq : K_err = (-(φ / (1 + φ))) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    dsimp only [K_err]
    rw [hH_inv]
    dsimp only [B, P, A]
    rw [sectionVDareP_def]
    ext i j; fin_cases i; fin_cases j
    simp [φ]
    ring
  have hFerr_eq : F_err = P := by
    have h1 : 1 + φ / (1 + φ) = φ := by
      rw [show 1 + φ = φ ^ 2 by linarith]; field_simp [hφ_gt.ne']; linarith
    dsimp only [F_err, A, B, P]
    rw [hK_eq, Matrix.one_mul, sectionVDareP_def]
    ext i j; fin_cases i; fin_cases j
    simpa [φ] using h1
  have hnot_schur : ¬ F_err.IsSchurStable := by
    rw [hFerr_eq]
    dsimp only [P]
    rw [sectionVDareP_def, fin1_isSchurStable_iff, abs_of_pos (by change 0 < φ; linarith)]
    exact not_lt.mpr hφ_gt.le
  have hnot_rad : ¬ (F_err.realSpectralRadius < 1) := by
    rwa [realSpectralRadius_lt_one_iff_isSchurStable]
  have hnot_lyap : F_errᵀ * P * F_err + Q + K_errᵀ * R * K_err ≠ P := by
    intro heq
    have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) heq
    have hP00 : P 0 0 = φ := by dsimp only [P]; rw [sectionVDareP_def]; simp [φ]
    have hF00 : F_err 0 0 = φ := by rw [hFerr_eq, hP00]
    have hK00 : K_err 0 0 = -(φ / (1 + φ)) := by rw [hK_eq]; simp
    have hpos : (F_errᵀ * P * F_err + Q + K_errᵀ * R * K_err) 0 0 =
        φ ^ 3 + 1 + (φ / (1 + φ)) ^ 2 := by
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, hF00, hP00, hK00]
      simp [Q, R]; ring
    rw [hpos, hP00] at h00
    have hge : φ + 1 < φ ^ 3 + 1 + (φ / (1 + φ)) ^ 2 := by nlinarith [sq_nonneg (φ / (1 + φ))]
    linarith
  have hlyap_ok : (A - B * K_ok)ᵀ * P * (A - B * K_ok) + Q + K_okᵀ * R * K_ok = P := by
    have hJ :=
      Matrix.riccatiStep_eq_joseph A B Matrix.PosDef.one.posSemidef Matrix.PosDef.one hP_psd
    dsimp only [A, B, Q, R, P] at hdare hJ ⊢
    rw [hdare] at hJ
    dsimp only [K_ok, A, B, R, P]
    conv_rhs => rw [hJ]
    abel
  exact ⟨hP, hFerr_eq, hnot_schur, hnot_rad, hnot_lyap, hF_ok, hlyap_ok⟩

/-- **Counterexample to `main.tex:400`**: the proof of Theorem 1 states
$\sum_{i=0}^{T-1} g_i = 2 \Delta w^\top L_g^\top (H \otimes I_{nT}) L_g w$ with $w$ instead of
$w^\star$ on the right-hand side, whereas $g_i := 2 G_i^{\Delta w \top} H G_i^{w^\star}$
(`main.tex:367`) uses $w^\star$. On the Section V scalar system with $w = 0 \in \bar{\mathcal{L}}_2$
(`UnitBallL2 0`) and admissible $(\bar{\gamma}, M)$, the true sum $\sum_{i=0}^{\infty} g_i$
(and its $T = 1$ truncation $2 (P \Delta w_0)^\top H (P w^\star_0)$) is strictly negative while the
$L_g w$ expression with $w = 0$ vanishes identically. -/
theorem erratum_main400_g_sum_rhs_eq_zero_ne_lhs :
    ∃ γ ∈ Set.Icc (7 / 4 : ℝ) 2, ∃ M : Matrix (Fin 1) (Fin 1) ℝ,
      IsHInfAdmissibleInitInf (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
        1 1 γ M sectionVInitState ∧
      let P := sectionVDareP
      let H := lqrQuadCoupling (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 P
      let wStar := hinfWorstDisturbanceInf (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 γ M sectionVInitState
      let w : ℕ → Fin 1 → ℝ := 0
      let dw := disturbanceGapInf w wStar
      UnitBallL2 w ∧
      2 * ((P *ᵥ dw 0) ⬝ᵥ (H *ᵥ (P *ᵥ wStar 0))) < 0 ∧
      2 * ((P *ᵥ dw 0) ⬝ᵥ (H *ᵥ (P *ᵥ w 0))) = 0 ∧
      (∑' i : ℕ, 2 * (offlineGInf (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
          1 P dw i ⬝ᵥ (H *ᵥ offlineGInf (1 : Matrix (Fin 1) (Fin 1) ℝ)
            (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 P wStar i))) < 0 ∧
      (∑' i : ℕ, 2 * (offlineGInf (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
          1 P dw i ⬝ᵥ (H *ᵥ offlineGInf (1 : Matrix (Fin 1) (Fin 1) ℝ)
            (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 P w i))) = 0 := by
  obtain ⟨γ, hγ, M, hadm⟩ := sectionV_scalar_hinf_inf_admissible
  rcases sectionV_scalar_dare with ⟨hP, _, _⟩
  rcases Matrix.isStabilizingDARE_iff.mp hP with ⟨_, _, hF⟩
  refine ⟨γ, hγ, M, hadm, ?_⟩
  intro P H wStar w dw
  have hw_l2 : IsL2Signal w := by
    rw [isL2Signal_def]
    refine memℓp_gen ?_
    simp [w]
  have hw_unit : UnitBallL2 w := by
    refine (unitBallL2_iff w).mpr ⟨hw_l2, ?_⟩
    simp [w, infL2Norm_def]
  have hwStar_l2 : IsL2Signal wStar := isL2Signal_hinfWorstDisturbanceInf hadm.1 sectionVInitState
  have hdw_eq : dw = -wStar := by
    funext t; simp [dw, disturbanceGapInf_def, w]
  have hG_dw : ∀ i : ℕ, offlineGInf (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
      1 P dw i = -(offlineGInf (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
      1 P wStar i) := fun i ↦ by
    have hadd := (summable_offlineGInf (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 P hF hwStar_l2 i).hasSum.neg.tsum_eq
    rw [offlineGInf_def, offlineGInf_def, hdw_eq]
    simpa [Pi.neg_apply, Matrix.mulVec_neg] using hadd
  have hG_w0 : ∀ i : ℕ, offlineGInf (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
      1 P w i = 0 := fun i ↦ by
    simp [offlineGInf_def, w]
  have hH_pd : H.PosDef := by
    let φ : ℝ := (1 + √5) / 2
    have hφ_gt : 1 < φ := scalar_goldenRatio_gt_one
    have h1φ_pos : 0 < 1 + φ := by linarith
    have hH_eq : H = (1 + φ)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      dsimp only [H, P]
      rw [lqrQuadCoupling_def, sectionVDareP_def, fin1_lqrControlHessian_smul_one,
        fin1_inv_smul_one h1φ_pos.ne', Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
    rw [hH_eq, fin1_posDef_iff]
    exact inv_pos.mpr h1φ_pos
  have hm_pos : 0 < M 0 0 := by
    have hm_eq := fin1_eq_smul_one M
    by_contra hle
    push Not at hle
    have hM0 : M = 0 := by
      have hpsd := (fin1_posSemidef_iff (M 0 0)).mp (hm_eq ▸ hadm.1.1.2.1)
      have : M 0 0 = 0 := le_antisymm hle hpsd
      rw [hm_eq, this, zero_smul]
    have hric : hinfRiccatiStep (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
        1 1 γ M = 1 := by
      rw [hM0, hinfRiccatiStep_def]; simp
    have h10 : (1 : Matrix (Fin 1) (Fin 1) ℝ) = 0 := hric.symm.trans (hadm.1.1.2.2.2.trans hM0)
    exact one_ne_zero (congrArg (fun A : Matrix (Fin 1) (Fin 1) ℝ ↦ A 0 0) h10)
  have hwStar0_ne : wStar 0 ≠ 0 := by
    intro h0
    have hLunit : IsUnit (hinfLambdaStep (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (1 : Matrix (Fin 1) (Fin 1) ℝ) γ M) :=
      isUnit_hinfLambdaStep (1 : Matrix (Fin 1) (Fin 1) ℝ) hadm.1.1.1 Matrix.PosDef.one
        hadm.1.1.2.1 hadm.1.1.2.2.1
    have hS00 : hinfSaddleStep (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
        1 γ M 0 0 ≠ 0 := by
      intro hS0
      have hSeq : hinfSaddleStep (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
          1 γ M = 0 := by
        rw [fin1_eq_smul_one (hinfSaddleStep (1 : Matrix (Fin 1) (Fin 1) ℝ)
          (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 γ M), hS0, zero_smul]
      have h1_eq : (1 : Matrix (Fin 1) (Fin 1) ℝ) = 0 := by
        have := congrArg (hinfLambdaStep (1 : Matrix (Fin 1) (Fin 1) ℝ)
          (1 : Matrix (Fin 1) (Fin 1) ℝ) γ M * ·) hSeq
        rw [hinfSaddleStep_def, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _
          ((Matrix.isUnit_iff_isUnit_det _).mp hLunit), Matrix.one_mul, Matrix.mul_zero] at this
        exact this
      exact one_ne_zero (congrArg (fun A : Matrix (Fin 1) (Fin 1) ℝ ↦ A 0 0) h1_eq)
    have hw_val : wStar 0 0 = γ⁻¹ ^ 2 * M 0 0 * hinfSaddleStep (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 γ M 0 0 * 4 := by
      dsimp only [wStar]
      rw [hinfWorstDisturbanceInf_def, hinfWorstTrajectoryInf_zero]
      simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]
      ring
    have hw_ne0 : wStar 0 0 ≠ 0 := by
      rw [hw_val]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hadm.1.1.1.ne'))
        hm_pos.ne') hS00) (by norm_num)
    exact hw_ne0 (congrFun h0 0)
  have hP_pd : P.PosDef := by
    dsimp only [P]
    rw [sectionVDareP_def, fin1_posDef_iff]
    linarith [scalar_goldenRatio_gt_one]
  have hPw_ne : P *ᵥ wStar 0 ≠ 0 := fun h ↦ hwStar0_ne (hP_pd.mulVec_injective (by simpa using h))
  have hlhs_t1 : 2 * ((P *ᵥ dw 0) ⬝ᵥ (H *ᵥ (P *ᵥ wStar 0))) < 0 := by
    have hpos : 0 < (P *ᵥ wStar 0) ⬝ᵥ (H *ᵥ (P *ᵥ wStar 0)) := by
      simpa only [star_trivial] using hH_pd.dotProduct_mulVec_pos hPw_ne
    have heq : (P *ᵥ dw 0) ⬝ᵥ (H *ᵥ (P *ᵥ wStar 0)) =
        -((P *ᵥ wStar 0) ⬝ᵥ (H *ᵥ (P *ᵥ wStar 0))) := by
      rw [hdw_eq, Pi.neg_apply, Matrix.mulVec_neg, neg_dotProduct]
    linarith
  have hrhs_t1 : 2 * ((P *ᵥ dw 0) ⬝ᵥ (H *ᵥ (P *ᵥ w 0))) = 0 := by simp [w]
  have hlhs_inf :
      (∑' i : ℕ, 2 * (offlineGInf (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
          1 P dw i ⬝ᵥ (H *ᵥ offlineGInf (1 : Matrix (Fin 1) (Fin 1) ℝ)
            (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 P wStar i))) < 0 := by
    have hterm_eq : ∀ i : ℕ,
        2 * (offlineGInf (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
            1 P dw i ⬝ᵥ (H *ᵥ offlineGInf (1 : Matrix (Fin 1) (Fin 1) ℝ)
              (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 P wStar i)) =
          -(2 * (offlineGInf (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
            1 P wStar i ⬝ᵥ (H *ᵥ offlineGInf (1 : Matrix (Fin 1) (Fin 1) ℝ)
              (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 P wStar i))) := fun i ↦ by
      rw [hG_dw i, neg_dotProduct]; ring
    have hs_sum := summable_dotProduct_lqrQuadCoupling_offlineGInf
      (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 P hF hwStar_l2
    have hnonneg : ∀ i : ℕ,
        0 ≤ offlineGInf (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
            1 P wStar i ⬝ᵥ (H *ᵥ offlineGInf (1 : Matrix (Fin 1) (Fin 1) ℝ)
              (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 P wStar i) := fun i ↦
      hH_pd.posSemidef.dotProduct_mulVec_nonneg _
    have hα_pos : 0 < 1 - γ⁻¹ ^ 2 := scalarHInf_alpha_pos hγ
    have hden_pos : 0 < 1 + (1 - γ⁻¹ ^ 2) * M 0 0 := by positivity
    have hL_eq : hinfLambdaStep (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
        γ M = (1 + (1 - γ⁻¹ ^ 2) * M 0 0) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      conv_lhs => rw [fin1_eq_smul_one M, fin1_hinfLambdaStep_smul_one]
    have hS_eq : hinfSaddleStep (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
        1 γ M = (1 + (1 - γ⁻¹ ^ 2) * M 0 0)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      rw [hinfSaddleStep_def, hL_eq, fin1_inv_smul_one hden_pos.ne', Matrix.mul_one]
    have hs_inv_pos : 0 < (1 + (1 - γ⁻¹ ^ 2) * M 0 0)⁻¹ := inv_pos.mpr hden_pos
    have hw_pos : ∀ j : ℕ, 0 < wStar j 0 := fun j ↦ by
      dsimp only [wStar]
      rw [hinfWorstDisturbanceInf_def, hinfWorstTrajectoryInf_def, hS_eq, fin1_pow_smul_one,
        fin1_eq_smul_one M, smul_mul_smul_comm, Matrix.mul_one, smul_smul]
      simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
        sectionVInitState_apply]
      have hγ_pos : 0 < γ := by linarith [hγ.1]
      positivity
    have hG0_ne : offlineGInf (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
        1 P wStar 0 ≠ 0 := by
      let F := (1 : Matrix (Fin 1) (Fin 1) ℝ) -
        (1 : Matrix (Fin 1) (Fin 1) ℝ) * Matrix.lqrGain (1 : Matrix (Fin 1) (Fin 1) ℝ)
          (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 P
      have hFeq : F = F 0 0 • (1 : Matrix (Fin 1) (Fin 1) ℝ) := fin1_eq_smul_one F
      have hF00_pos : 0 < F 0 0 := by
        let φ : ℝ := (1 + √5) / 2
        have hφ_gt : 1 < φ := scalar_goldenRatio_gt_one
        have h1φ_pos : 0 < 1 + φ := by linarith
        have hK : Matrix.lqrGain (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
            1 P = (φ / (1 + φ)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
          dsimp only [P]
          rw [sectionVDareP_def]
          exact fin1_lqrGain_smul_one h1φ_pos.ne'
        have hF_sc : F = (1 - φ / (1 + φ)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
          dsimp only [F]; rw [hK, Matrix.one_mul]
          ext i j; fin_cases i; fin_cases j; simp
        have h00 : F 0 0 = 1 - φ / (1 + φ) := by rw [hF_sc]; simp
        rw [h00, sub_pos, div_lt_one h1φ_pos]; linarith
      have hterm : ∀ j : ℕ, ((Fᵀ ^ j *ᵥ (P *ᵥ wStar j)) 0) =
          P 0 0 * ((F 0 0) ^ j * wStar j 0) := fun j ↦ by
        have hFpow : (Fᵀ ^ j) 0 0 = F 0 0 ^ j := by
          conv_lhs => rw [hFeq, Matrix.transpose_smul, Matrix.transpose_one, fin1_pow_smul_one]
          simp
        simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
          Finset.sum_singleton, hFpow]
        ring
      have hterm_pos : ∀ j : ℕ, 0 < (Fᵀ ^ j *ᵥ (P *ᵥ wStar j)) 0 := fun j ↦ by
        rw [hterm j]
        have hP00 : 0 < P 0 0 := by
          dsimp only [P]; rw [sectionVDareP_def]; simp; linarith [scalar_goldenRatio_gt_one]
        exact mul_pos hP00 (mul_pos (pow_pos hF00_pos j) (hw_pos j))
      have hsum_pos : 0 < (offlineGInf (1 : Matrix (Fin 1) (Fin 1) ℝ)
          (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 P wStar 0) 0 := by
        have hsum0 := summable_offlineGInf (1 : Matrix (Fin 1) (Fin 1) ℝ)
          (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 P hF hwStar_l2 0
        have hsumm : Summable (fun j : ℕ ↦ (Fᵀ ^ j *ᵥ (P *ᵥ wStar j)) 0) := by
          simpa only [F, zero_add] using Pi.summable.mp hsum0 0
        have hproj : offlineGInf (1 : Matrix (Fin 1) (Fin 1) ℝ)
            (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 P wStar 0 0 =
            ∑' j : ℕ, (Fᵀ ^ j *ᵥ (P *ᵥ wStar j)) 0 := by
          rw [offlineGInf_def]
          change (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0)
            (∑' j : ℕ, _) = _
          rw [(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).map_tsum hsum0]
          simp [F]
        rw [hproj]
        exact lt_of_lt_of_le (hterm_pos 0) (hsumm.le_tsum 0 fun j _ ↦ (hterm_pos j).le)
      intro hz
      exact hsum_pos.ne' (congrFun hz 0)
    have hG0_pos : 0 < (offlineGInf (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 P wStar 0) ⬝ᵥ (H *ᵥ offlineGInf
          (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 P wStar 0) := by
      simpa only [star_trivial] using hH_pd.dotProduct_mulVec_pos hG0_ne
    have hsum_pos : 0 < ∑' i : ℕ, 2 * (offlineGInf (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 P wStar i ⬝ᵥ (H *ᵥ offlineGInf
          (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 P wStar i)) :=
      lt_of_lt_of_le (mul_pos (by norm_num) hG0_pos)
        ((hs_sum.mul_left 2).le_tsum 0 fun i _ ↦ mul_nonneg (by norm_num) (hnonneg i))
    have hneg : (∑' i : ℕ, 2 * (offlineGInf (1 : Matrix (Fin 1) (Fin 1) ℝ)
          (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 P dw i ⬝ᵥ (H *ᵥ offlineGInf
            (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 P wStar i))) =
        -(∑' i : ℕ, 2 * (offlineGInf (1 : Matrix (Fin 1) (Fin 1) ℝ)
          (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 P wStar i ⬝ᵥ (H *ᵥ offlineGInf
            (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 P wStar i))) := by
      simp_rw [hterm_eq]
      exact (hs_sum.mul_left 2).hasSum.neg.tsum_eq
    rw [hneg]
    linarith
  have hrhs_inf :
      (∑' i : ℕ, 2 * (offlineGInf (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
        1 P dw i ⬝ᵥ (H *ᵥ offlineGInf (1 : Matrix (Fin 1) (Fin 1) ℝ)
          (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 P w i))) = 0 := by
    simp_rw [hG_w0, Matrix.mulVec_zero, dotProduct_zero, mul_zero, tsum_zero]
  exact ⟨hw_unit, hlhs_t1, hrhs_t1, hlhs_inf, hrhs_inf⟩

/-- **Counterexample to `main.tex:502`**: the proof of Theorem 2 states the finite-horizon analog
$\sum_{i=0}^{T-1} g_i = 2 \Delta w^\top L_g^{f\top} H^d L_g^f w$ with $w$ instead of $w^\star$ on
the right-hand side, whereas
$g_i := 2 \underline{G}_i^{\Delta w \top} H_i \underline{G}_i^{w^\star}$ (`main.tex:472`)
uses $w^\star$. On the Section V scalar system ($T = 100$) with $w = 0 \in \bar{\mathcal{L}}_2$
(`UnitBallL2 0`) and an admissible attenuation level $\bar{\gamma} \in [7/4, 2]$, the true
finite-horizon sum $\sum_{i=0}^{99} g_i$ is strictly negative while the $L_g^f w$ expression
vanishes identically. -/
theorem erratum_main502_finite_g_sum_rhs_eq_zero_ne_lhs :
    ∃ γ ∈ Set.Icc (7 / 4 : ℝ) 2,
      IsHInfAdmissibleInitFinite (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
        1 1 1 100 γ sectionVInitState ∧
      let P := riccatiBackwardSeq (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 1 100
      let H := fun i ↦ lqrQuadCoupling (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 (P (i + 1))
      let G := offlineGFinite (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 1 100
      let wStar := hinfWorstDisturbanceFinite (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 1 γ 100 sectionVInitState
      let w : ℕ → Fin 1 → ℝ := 0
      let dw := w - wStar
      UnitBallL2 w ∧
      (∑ i ∈ Finset.range 100, 2 * (G dw i ⬝ᵥ (H i *ᵥ G wStar i))) < 0 ∧
      (∑ i ∈ Finset.range 100, 2 * (G dw i ⬝ᵥ (H i *ᵥ G w i))) = 0 := by
  obtain ⟨γ, hγ, hadm⟩ := sectionV_scalar_hinf_finite_admissible
  refine ⟨γ, hγ, hadm, ?_⟩
  intro P H G wStar w dw
  have hw_l2 : IsL2Signal w := by
    rw [isL2Signal_def]
    refine memℓp_gen ?_
    simp [w]
  have hw_unit : UnitBallL2 w := by
    refine (unitBallL2_iff w).mpr ⟨hw_l2, ?_⟩
    simp [w, infL2Norm_def]
  have hdw_eq : dw = -wStar := by
    funext t; simp [dw, w]
  have hG_dw : ∀ i : ℕ, G dw i = -(G wStar i) := fun i ↦ by
    dsimp only [G]
    rw [offlineGFinite_def, offlineGFinite_def, hdw_eq, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Pi.neg_apply, Matrix.mulVec_neg]
  have hG_w0 : ∀ i : ℕ, G w i = 0 := fun i ↦ by
    simp [G, offlineGFinite_def, w]
  have hH_psd : ∀ i : ℕ, (H i).PosSemidef := fun i ↦ by
    have hP_psd := posSemidef_riccatiBackwardSeq (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one.posSemidef Matrix.PosDef.one
      Matrix.PosDef.one.posSemidef 100 (i + 1)
    have hP_eq := fin1_eq_smul_one (P (i + 1))
    have hp0 : 0 ≤ P (i + 1) 0 0 := (fin1_posSemidef_iff _).mp (hP_eq ▸ hP_psd)
    have h1p : 0 < 1 + P (i + 1) 0 0 := by linarith
    have hHeq : H i = (1 + P (i + 1) 0 0)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      dsimp only [H]
      rw [lqrQuadCoupling_def, hP_eq, fin1_lqrControlHessian_smul_one,
        fin1_inv_smul_one (by simpa using h1p.ne'), Matrix.one_mul, Matrix.transpose_one,
        Matrix.mul_one]
      simp
    rw [hHeq, fin1_posSemidef_iff]
    exact inv_nonneg.mpr h1p.le
  have hH99_pd : (H 99).PosDef := by
    have hHess : Matrix.lqrControlHessian (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 =
        (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      rw [Matrix.lqrControlHessian_def]
      ext i j; fin_cases i; fin_cases j
      norm_num
    have hHeq : H 99 = (2 : ℝ)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      dsimp only [H, P]
      rw [show (99 : ℕ) + 1 = 100 by rfl, riccatiBackwardSeq_self, lqrQuadCoupling_def,
        hHess, fin1_inv_smul_one (by norm_num), Matrix.one_mul, Matrix.transpose_one,
        Matrix.mul_one]
    rw [hHeq, fin1_posDef_iff]
    norm_num
  have hM_pos : ∀ k : ℕ, 0 ≤ (hinfRiccatiIter (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 1 γ k) 0 0 ∧
      0 < (hinfRiccatiIter (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 1 γ k) 0 0 := fun k ↦ by
    have hα : 0 < 1 - γ⁻¹ ^ 2 := scalarHInf_alpha_pos hγ
    induction k with
    | zero =>
      simp only [hinfRiccatiIter_zero, Matrix.one_apply_eq]
      exact ⟨zero_le_one, zero_lt_one⟩
    | succ k ih =>
      have hk := ih.1
      have hden : 0 < 1 + (1 - γ⁻¹ ^ 2) * (hinfRiccatiIter (1 : Matrix (Fin 1) (Fin 1) ℝ)
          (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 1 γ k) 0 0 := by nlinarith
      have hM_eq := fin1_eq_smul_one (hinfRiccatiIter (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 1 γ k)
      have hlam_eq : hinfLambdaStep (1 : Matrix (Fin 1) (Fin 1) ℝ)
          (1 : Matrix (Fin 1) (Fin 1) ℝ) γ (hinfRiccatiIter (1 : Matrix (Fin 1) (Fin 1) ℝ)
            (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 1 γ k) =
          (1 + (1 - γ⁻¹ ^ 2) * (hinfRiccatiIter (1 : Matrix (Fin 1) (Fin 1) ℝ)
            (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 1 γ k) 0 0) •
            (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        conv_lhs => rw [hM_eq, fin1_hinfLambdaStep_smul_one]
      have hsucc : hinfRiccatiIter (1 : Matrix (Fin 1) (Fin 1) ℝ)
          (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 1 γ (k + 1) =
          (1 + (hinfRiccatiIter (1 : Matrix (Fin 1) (Fin 1) ℝ)
            (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 1 γ k) 0 0 /
            (1 + (1 - γ⁻¹ ^ 2) * (hinfRiccatiIter (1 : Matrix (Fin 1) (Fin 1) ℝ)
              (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 1 γ k) 0 0)) •
            (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        rw [hinfRiccatiIter_succ, hinfRiccatiStep_def, hlam_eq, fin1_inv_smul_one hden.ne']
        conv_lhs => rw [hM_eq]
        ext a b; fin_cases a; fin_cases b
        simp [div_eq_mul_inv]; ring
      rw [hsucc, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      have hval : 0 < 1 + (hinfRiccatiIter (1 : Matrix (Fin 1) (Fin 1) ℝ)
          (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 1 γ k) 0 0 /
          (1 + (1 - γ⁻¹ ^ 2) * (hinfRiccatiIter (1 : Matrix (Fin 1) (Fin 1) ℝ)
            (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 1 γ k) 0 0) :=
        add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hk hden.le)
      exact ⟨hval.le, hval⟩
  have hx_pos : ∀ t ≤ 99, 0 < hinfWorstTrajectoryFinite (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 1 γ 100 sectionVInitState t 0 := by
    have hα : 0 < 1 - γ⁻¹ ^ 2 := scalarHInf_alpha_pos hγ
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      have ht99 : t ≤ 99 := Nat.le_of_lt ht
      have ht100 : t < 100 := by omega
      have hx_t := ih ht99
      have hM_nn := (hM_pos (100 - 1 - t)).1
      have hden : 0 < 1 + (1 - γ⁻¹ ^ 2) * (hinfRiccatiIter (1 : Matrix (Fin 1) (Fin 1) ℝ)
          (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 1 γ (100 - 1 - t)) 0 0 := by nlinarith
      have hM_eq := fin1_eq_smul_one (hinfRiccatiIter (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 1 γ (100 - 1 - t))
      have hS_eq : hinfSaddleStep (1 : Matrix (Fin 1) (Fin 1) ℝ)
          (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 γ (hinfRiccatiIter (1 : Matrix (Fin 1) (Fin 1) ℝ)
            (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 1 γ (100 - 1 - t)) =
          (1 + (1 - γ⁻¹ ^ 2) * (hinfRiccatiIter (1 : Matrix (Fin 1) (Fin 1) ℝ)
            (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 1 γ (100 - 1 - t)) 0 0)⁻¹ •
            (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        conv_lhs => rw [hM_eq]
        exact fin1_hinfSaddleStep_smul_one hden.ne'
      rw [hinfWorstTrajectoryFinite_succ, hS_eq]
      simp only [ht100, ↓reduceIte, Matrix.mulVec, dotProduct, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, Matrix.smul_apply, Matrix.one_apply_eq,
        smul_eq_mul, mul_one]
      exact mul_pos (inv_pos.mpr hden) hx_t
  have hw99_ne : wStar 99 ≠ 0 := by
    have hα : 0 < 1 - γ⁻¹ ^ 2 := scalarHInf_alpha_pos hγ
    have hden0 : 0 < 1 + (1 - γ⁻¹ ^ 2) * 1 := by linarith
    have hL0 : hinfLambdaStep (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (1 : Matrix (Fin 1) (Fin 1) ℝ) γ 1 =
        (1 + (1 - γ⁻¹ ^ 2) * 1) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; fin_cases i; fin_cases j
      simp [hinfLambdaStep_def]
    have hS0 : hinfSaddleStep (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 γ 1 =
        (1 + (1 - γ⁻¹ ^ 2) * 1)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      rw [hinfSaddleStep_def, hL0, fin1_inv_smul_one hden0.ne', Matrix.mul_one]
    have hγ_pos : 0 < γ := by linarith [hγ.1]
    have hw99_pos : 0 < wStar 99 0 := by
      dsimp only [wStar]
      rw [hinfWorstDisturbanceFinite_of_lt _ _ _ _ _ _ _ _ (by omega),
        show (100 : ℕ) - 1 - 99 = 0 by omega, hinfRiccatiIter_zero, Matrix.one_mul, hS0]
      simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      exact mul_pos (mul_pos (pow_pos (inv_pos.mpr hγ_pos) 2) (inv_pos.mpr (by linarith)))
        (hx_pos 99 le_rfl)
    intro hz
    exact hw99_pos.ne' (congrFun hz 0)
  have hG99_eq : G wStar 99 = wStar 99 := by
    dsimp only [G]
    rw [offlineGFinite_def]
    simp only [show (100 : ℕ) - 99 = 1 by rfl, Finset.sum_range_one, add_zero,
      show (99 : ℕ) + 1 = 100 by rfl, stateTransition_self, Matrix.transpose_one,
      Matrix.one_mulVec]
    change P 100 *ᵥ wStar 99 = wStar 99
    rw [show P 100 = 1 from riccatiBackwardSeq_self _ _ _ _ _ 100, Matrix.one_mulVec]
  have hterm_99_pos : 0 < 2 * (G wStar 99 ⬝ᵥ (H 99 *ᵥ G wStar 99)) := by
    have hpos : 0 < G wStar 99 ⬝ᵥ (H 99 *ᵥ G wStar 99) := by
      simpa only [star_trivial] using hH99_pd.dotProduct_mulVec_pos (hG99_eq.symm ▸ hw99_ne)
    linarith
  have hterm_nonneg : ∀ i : ℕ, 0 ≤ 2 * (G wStar i ⬝ᵥ (H i *ᵥ G wStar i)) := fun i ↦
    mul_nonneg (by norm_num) ((hH_psd i).dotProduct_mulVec_nonneg _)
  have hsum_pos : 0 < ∑ i ∈ Finset.range 100, 2 * (G wStar i ⬝ᵥ (H i *ᵥ G wStar i)) :=
    lt_of_lt_of_le hterm_99_pos
      (Finset.single_le_sum (fun i _ ↦ hterm_nonneg i) (Finset.mem_range.mpr (by omega)))
  have hlhs_fin : (∑ i ∈ Finset.range 100, 2 * (G dw i ⬝ᵥ (H i *ᵥ G wStar i))) < 0 := by
    have heq : (∑ i ∈ Finset.range 100, 2 * (G dw i ⬝ᵥ (H i *ᵥ G wStar i))) =
        -(∑ i ∈ Finset.range 100, 2 * (G wStar i ⬝ᵥ (H i *ᵥ G wStar i))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hG_dw i, neg_dotProduct]; ring
    rw [heq]
    linarith
  have hrhs_fin : (∑ i ∈ Finset.range 100, 2 * (G dw i ⬝ᵥ (H i *ᵥ G w i))) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp [hG_w0 i]
  exact ⟨hw_unit, hlhs_fin, hrhs_fin⟩

end ErrataCounterexamples

end Papers.arxiv_2203_16237

end
