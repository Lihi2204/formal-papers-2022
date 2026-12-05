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

public import Papers.arxiv_2203_16237.InfiniteHorizonRegret
public import Papers.arxiv_2203_16237.FiniteHorizonRegret
public import Papers.arxiv_2203_16237.CEController

public import Mathlib.Algebra.Order.Star.Real

import Mathlib.Topology.Order.IntermediateValue

/-!
# Section V Scalar Example and Main Theorem Instantiations

Formalizes the scalar system from Section V (`main.tex:572-579`) of Aren Karapetyan, Andrea
Iannelli, and John Lygeros, *On the Regret of $\mathcal{H}_{\infty}$ Control* (`arXiv:2203.16237`),
witnessing all standing assumptions simultaneously:

- Stabilizing LQR DARE solution $P = \varphi I_1$ ($\varphi = (1+\sqrt{5})/2$), stabilizability, and
  detectability on `Fin 1` with $A = B = Q = R = Q_T = 1$ and $x_0 = 4$.
- Intermediate-value existence of admissible attenuation levels $\bar{\gamma} \in [7/4, 2]$ for both
  the infinite-horizon problem (`IsHInfAdmissibleInitInf`) and the $T = 100$ finite-horizon problem
  (`IsHInfAdmissibleInitFinite`).
- Concrete instantiations of Theorem 1 (`hinf_infiniteHorizon_regret_bound`), Theorem 2
  (`hinf_finiteHorizon_regret_bound`), Proposition 1 (`ce_infiniteHorizon_regret_bound`), and the
  strict comparison (`ce_regret_bound_lt_hinf_regret_bound`).
-/

public section

namespace Papers.arxiv_2203_16237

open Filter Matrix
open scoped Topology InnerProductSpace Matrix Matrix.Norms.L2Operator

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

private lemma fin1_l2_opNorm_smul_one (a : ℝ) :
    ‖a • (1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = |a| := by
  rw [Matrix.cstar_norm_def]
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg a) fun x ↦ ?_
    have hnorm : ∀ y : Fin 1 → ℝ, ‖WithLp.toLp 2 y‖ = |y 0| := fun y ↦ by
      simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
    rw [Matrix.toEuclideanCLM_toLp, hnorm, hnorm]
    simp [Matrix.mulVec, dotProduct, abs_mul]
  · let e : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    have he : ‖e‖ = 1 := by simp [e, EuclideanSpace.norm_eq]
    have hle := ContinuousLinearMap.le_opNorm
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (a • (1 : Matrix (Fin 1) (Fin 1) ℝ))) e
    have hlhs : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (a • (1 : Matrix (Fin 1) (Fin 1) ℝ)) e‖ = |a| := by
      rw [Matrix.toEuclideanCLM_toLp]
      simp [EuclideanSpace.norm_eq, Matrix.mulVec, dotProduct, Real.sqrt_sq_eq_abs]
    rw [hlhs, he, mul_one] at hle
    exact hle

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

private lemma fin1_hinfRiccatiStep_smul_one {γ a : ℝ} (hd : 1 + (1 - γ⁻¹ ^ 2) * a ≠ 0) :
    hinfRiccatiStep (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 γ
        (a • (1 : Matrix (Fin 1) (Fin 1) ℝ)) =
      (1 + a / (1 + (1 - γ⁻¹ ^ 2) * a)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [hinfRiccatiStep_def, fin1_hinfLambdaStep_smul_one, fin1_inv_smul_one hd]
  ext i j; fin_cases i; fin_cases j
  simp [div_eq_mul_inv]; ring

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

private noncomputable def scalarHInfM (γ : ℝ) : ℝ :=
  (1 + √(1 + 4 / (1 - γ⁻¹ ^ 2))) / 2

private noncomputable def scalarHInfS (γ : ℝ) : ℝ :=
  (1 + (1 - γ⁻¹ ^ 2) * scalarHInfM γ)⁻¹

private lemma scalarHInf_alpha_bounds {γ : ℝ} (hγ : γ ∈ Set.Icc (7 / 4 : ℝ) 2) :
    33 / 49 ≤ 1 - γ⁻¹ ^ 2 ∧ 1 - γ⁻¹ ^ 2 ≤ 3 / 4 := by
  have hγ_pos : 0 < γ := by linarith [hγ.1]
  have hinv_lo : 1 / 2 ≤ γ⁻¹ := by
    rw [one_div]
    exact (inv_anti₀ hγ_pos hγ.2)
  have hinv_hi : γ⁻¹ ≤ 4 / 7 := by
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 7 / 4) hγ.1
    norm_num at this
    exact this
  have hsq_lo : 1 / 4 ≤ γ⁻¹ ^ 2 := by nlinarith
  have hsq_hi : γ⁻¹ ^ 2 ≤ 16 / 49 := by nlinarith
  exact ⟨by linarith, by linarith⟩

private lemma scalarHInfM_bounds {γ : ℝ} (hγ : γ ∈ Set.Icc (7 / 4 : ℝ) 2) :
    17 / 10 ≤ scalarHInfM γ ∧ scalarHInfM γ ≤ 37 / 20 := by
  obtain ⟨hα_lo, hα_hi⟩ := scalarHInf_alpha_bounds hγ
  have hα_pos : 0 < 1 - γ⁻¹ ^ 2 := by linarith
  have hrad_lo : (12 / 5 : ℝ) ^ 2 ≤ 1 + 4 / (1 - γ⁻¹ ^ 2) := by
    have : 4 / (3 / 4 : ℝ) ≤ 4 / (1 - γ⁻¹ ^ 2) :=
      div_le_div_of_nonneg_left (by norm_num) hα_pos hα_hi
    linarith
  have hrad_hi : 1 + 4 / (1 - γ⁻¹ ^ 2) ≤ (27 / 10 : ℝ) ^ 2 := by
    have : 4 / (1 - γ⁻¹ ^ 2) ≤ 4 / (33 / 49 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hα_lo
    linarith
  have h12 : √((12 / 5 : ℝ) ^ 2) = 12 / 5 := Real.sqrt_sq (by norm_num)
  have hsq_lo : 12 / 5 ≤ √(1 + 4 / (1 - γ⁻¹ ^ 2)) := h12 ▸ Real.sqrt_le_sqrt hrad_lo
  have hsq_hi : √(1 + 4 / (1 - γ⁻¹ ^ 2)) ≤ 27 / 10 :=
    (Real.sqrt_le_sqrt hrad_hi).trans_eq (Real.sqrt_sq (by norm_num))
  dsimp only [scalarHInfM]
  exact ⟨by linarith, by linarith⟩

private lemma scalarHInfM_lt_sq {γ : ℝ} (hγ : γ ∈ Set.Icc (7 / 4 : ℝ) 2) :
    scalarHInfM γ < γ ^ 2 := by
  have hm := (scalarHInfM_bounds hγ).2
  have hγsq : (49 / 16 : ℝ) ≤ γ ^ 2 := by nlinarith [hγ.1]
  linarith

private lemma scalarHInfM_fixed {γ : ℝ} (hγ : γ ∈ Set.Icc (7 / 4 : ℝ) 2) :
    1 + scalarHInfM γ / (1 + (1 - γ⁻¹ ^ 2) * scalarHInfM γ) = scalarHInfM γ := by
  obtain ⟨hα_lo, _⟩ := scalarHInf_alpha_bounds hγ
  set α : ℝ := 1 - γ⁻¹ ^ 2
  have hα_pos : 0 < α := by linarith
  have hm_pos : 0 < scalarHInfM γ := by linarith [(scalarHInfM_bounds hγ).1]
  have hden_pos : 0 < 1 + α * scalarHInfM γ := by positivity
  have hsq : (2 * scalarHInfM γ - 1) ^ 2 = 1 + 4 / α := by
    have hrad : 0 ≤ 1 + 4 / α := by positivity
    rw [show 2 * scalarHInfM γ - 1 = √(1 + 4 / α) by dsimp only [scalarHInfM, α]; ring]
    exact Real.sq_sqrt hrad
  have hquad : α * scalarHInfM γ ^ 2 - α * scalarHInfM γ - 1 = 0 := by
    have hmul : α * (2 * scalarHInfM γ - 1) ^ 2 = α * (1 + 4 / α) := congrArg (α * ·) hsq
    field_simp [hα_pos.ne'] at hmul
    linarith
  field_simp [hden_pos.ne']
  linarith

private lemma isHInfStabilizingARE_scalar {γ : ℝ} (hγ : γ ∈ Set.Icc (7 / 4 : ℝ) 2) :
    IsHInfStabilizingARE (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 γ
      (scalarHInfM γ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  obtain ⟨hα_lo, _⟩ := scalarHInf_alpha_bounds hγ
  have hm_lo := (scalarHInfM_bounds hγ).1
  have hγ_pos : 0 < γ := by linarith [hγ.1]
  have hξ_pos : 0 < γ ^ 2 - scalarHInfM γ := sub_pos.mpr (scalarHInfM_lt_sq hγ)
  have hL_pos : 0 < 1 + (1 - γ⁻¹ ^ 2) * scalarHInfM γ := by positivity
  have hL_gt : 1 < 1 + (1 - γ⁻¹ ^ 2) * scalarHInfM γ := by nlinarith
  refine ⟨⟨hγ_pos, (fin1_posSemidef_iff _).mpr (by linarith), ?_, ?_⟩, ?_⟩
  · rw [← sub_smul, fin1_posDef_iff]; exact hξ_pos
  · rw [fin1_hinfRiccatiStep_smul_one hL_pos.ne', scalarHInfM_fixed hγ]
  · rw [fin1_hinfSaddleStep_smul_one hL_pos.ne', fin1_isSchurStable_iff,
      abs_of_pos (inv_pos.mpr hL_pos)]
    exact inv_lt_one_of_one_lt₀ hL_gt

private lemma continuousOn_scalarHInfM :
    ContinuousOn scalarHInfM (Set.Icc (7 / 4 : ℝ) 2) := by
  have hα : ContinuousOn (fun γ : ℝ ↦ 1 - γ⁻¹ ^ 2) (Set.Icc (7 / 4) 2) :=
    continuousOn_const.sub
      ((continuousOn_id.inv₀ fun γ hγ ↦ (by linarith [hγ.1] : (0 : ℝ) < γ).ne').pow 2)
  have hrad : ContinuousOn (fun γ : ℝ ↦ 1 + 4 / (1 - γ⁻¹ ^ 2)) (Set.Icc (7 / 4) 2) :=
    continuousOn_const.add
      (continuousOn_const.div hα fun γ hγ ↦ by linarith [(scalarHInf_alpha_bounds hγ).1])
  exact (continuousOn_const.add hrad.sqrt).div_const 2

private lemma continuousOn_scalarHInfS :
    ContinuousOn scalarHInfS (Set.Icc (7 / 4 : ℝ) 2) := by
  have hα : ContinuousOn (fun γ : ℝ ↦ 1 - γ⁻¹ ^ 2) (Set.Icc (7 / 4) 2) :=
    continuousOn_const.sub
      ((continuousOn_id.inv₀ fun γ hγ ↦ (by linarith [hγ.1] : (0 : ℝ) < γ).ne').pow 2)
  have hden : ContinuousOn (fun γ : ℝ ↦ 1 + (1 - γ⁻¹ ^ 2) * scalarHInfM γ) (Set.Icc (7 / 4) 2) :=
    continuousOn_const.add (hα.mul continuousOn_scalarHInfM)
  exact hden.inv₀ fun γ hγ ↦ by
    have := (scalarHInf_alpha_bounds hγ).1
    have := (scalarHInfM_bounds hγ).1
    positivity

private noncomputable def scalarHInfFinM (γ : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => 1 + scalarHInfFinM γ k / (1 + (1 - γ⁻¹ ^ 2) * scalarHInfFinM γ k)

private lemma scalarHInfFinM_bounds {γ : ℝ} (hγ : γ ∈ Set.Icc (7 / 4 : ℝ) 2) (k : ℕ) :
    1 ≤ scalarHInfFinM γ k ∧ scalarHInfFinM γ k ≤ scalarHInfM γ := by
  obtain ⟨hα_lo, _⟩ := scalarHInf_alpha_bounds hγ
  set α : ℝ := 1 - γ⁻¹ ^ 2
  have hα_pos : 0 < α := by linarith
  have hm_lo := (scalarHInfM_bounds hγ).1
  induction k with
  | zero => simp [scalarHInfFinM]; linarith
  | succ k ih =>
    have hden : 0 < 1 + α * scalarHInfFinM γ k := by nlinarith [ih.1]
    have hdenM : 0 < 1 + α * scalarHInfM γ := by nlinarith
    have hdiff : scalarHInfFinM γ (k + 1) - scalarHInfM γ =
        (scalarHInfFinM γ k - scalarHInfM γ) /
          ((1 + α * scalarHInfFinM γ k) * (1 + α * scalarHInfM γ)) := by
      conv_lhs => rhs; rw [← scalarHInfM_fixed hγ]
      rw [scalarHInfFinM]
      have hsub : 1 + scalarHInfFinM γ k / (1 + α * scalarHInfFinM γ k) -
            (1 + scalarHInfM γ / (1 + α * scalarHInfM γ)) =
          scalarHInfFinM γ k / (1 + α * scalarHInfFinM γ k) -
            scalarHInfM γ / (1 + α * scalarHInfM γ) := by ring
      change 1 + scalarHInfFinM γ k / (1 + α * scalarHInfFinM γ k) -
          (1 + scalarHInfM γ / (1 + α * scalarHInfM γ)) = _
      rw [hsub, div_sub_div _ _ hden.ne' hdenM.ne']
      congr 1; ring
    refine ⟨?_, ?_⟩
    · rw [scalarHInfFinM]
      exact le_add_of_nonneg_right (div_nonneg (by linarith [ih.1]) (by simpa [α] using hden.le))
    · rw [← sub_nonpos, hdiff]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ih.2) (mul_pos hden hdenM).le

private lemma scalarHInfFinM_mono_succ {γ : ℝ} (hγ : γ ∈ Set.Icc (7 / 4 : ℝ) 2) (k : ℕ) :
    scalarHInfFinM γ k ≤ scalarHInfFinM γ (k + 1) := by
  obtain ⟨hα_lo, _⟩ := scalarHInf_alpha_bounds hγ
  set α : ℝ := 1 - γ⁻¹ ^ 2
  have hα_pos : 0 < α := by linarith
  induction k with
  | zero =>
    simp only [scalarHInfFinM]
    exact le_add_of_nonneg_right (div_nonneg zero_le_one (by change 0 ≤ 1 + α * 1; linarith))
  | succ k ih =>
    have h1 := (scalarHInfFinM_bounds hγ k).1
    have h2 := (scalarHInfFinM_bounds hγ (k + 1)).1
    have hden1 : 0 < 1 + α * scalarHInfFinM γ k := by nlinarith
    have hden2 : 0 < 1 + α * scalarHInfFinM γ (k + 1) := by nlinarith
    rw [scalarHInfFinM, scalarHInfFinM, ← sub_nonneg]
    have hsub : (1 + scalarHInfFinM γ (k + 1) / (1 + α * scalarHInfFinM γ (k + 1))) -
          (1 + scalarHInfFinM γ k / (1 + α * scalarHInfFinM γ k)) =
        scalarHInfFinM γ (k + 1) / (1 + α * scalarHInfFinM γ (k + 1)) -
          scalarHInfFinM γ k / (1 + α * scalarHInfFinM γ k) := by ring
    change 0 ≤ (1 + scalarHInfFinM γ (k + 1) / (1 + α * scalarHInfFinM γ (k + 1))) -
      (1 + scalarHInfFinM γ k / (1 + α * scalarHInfFinM γ k))
    rw [hsub, div_sub_div _ _ hden2.ne' hden1.ne']
    have hnum : scalarHInfFinM γ (k + 1) * (1 + α * scalarHInfFinM γ k) -
        (1 + α * scalarHInfFinM γ (k + 1)) * scalarHInfFinM γ k =
        scalarHInfFinM γ (k + 1) - scalarHInfFinM γ k := by ring
    rw [hnum]
    exact div_nonneg (sub_nonneg.mpr ih) (mul_pos hden2 hden1).le

private lemma scalarHInfFinM_mono {γ : ℝ} (hγ : γ ∈ Set.Icc (7 / 4 : ℝ) 2) {j k : ℕ}
    (hjk : j ≤ k) : scalarHInfFinM γ j ≤ scalarHInfFinM γ k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
  induction d with
  | zero => exact le_rfl
  | succ d ih => exact (ih (by omega)).trans (scalarHInfFinM_mono_succ hγ (j + d))

private lemma hinfRiccatiIter_scalar_eq {γ : ℝ} (hγ : γ ∈ Set.Icc (7 / 4 : ℝ) 2) (k : ℕ) :
    hinfRiccatiIter (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
      1 1 1 γ k = scalarHInfFinM γ k • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  obtain ⟨hα_lo, _⟩ := scalarHInf_alpha_bounds hγ
  induction k with
  | zero => simp [scalarHInfFinM]
  | succ k ih =>
    have hk := (scalarHInfFinM_bounds hγ k).1
    have hden : 0 < 1 + (1 - γ⁻¹ ^ 2) * scalarHInfFinM γ k := by nlinarith
    rw [hinfRiccatiIter_succ, ih, fin1_hinfRiccatiStep_smul_one hden.ne']
    rfl

private lemma continuousOn_scalarHInfFinM (k : ℕ) :
    ContinuousOn (fun γ : ℝ ↦ scalarHInfFinM γ k) (Set.Icc (7 / 4 : ℝ) 2) := by
  have hα : ContinuousOn (fun γ : ℝ ↦ 1 - γ⁻¹ ^ 2) (Set.Icc (7 / 4) 2) :=
    continuousOn_const.sub
      ((continuousOn_id.inv₀ fun γ hγ ↦ (by linarith [hγ.1] : (0 : ℝ) < γ).ne').pow 2)
  induction k with
  | zero => exact continuousOn_const
  | succ k ih =>
    have hden : ContinuousOn (fun γ : ℝ ↦ 1 + (1 - γ⁻¹ ^ 2) * scalarHInfFinM γ k)
        (Set.Icc (7 / 4) 2) := continuousOn_const.add (hα.mul ih)
    refine continuousOn_const.add (ih.div hden fun γ hγ ↦ ?_)
    have := (scalarHInf_alpha_bounds hγ).1
    have := (scalarHInfFinM_bounds hγ k).1
    positivity

private noncomputable def scalarHInfFinX (γ : ℝ) : ℕ → ℝ
  | 0 => 4
  | t + 1 =>
    if t < 100 then
      (1 + (1 - γ⁻¹ ^ 2) * scalarHInfFinM γ (99 - t))⁻¹ * scalarHInfFinX γ t
    else 0

private noncomputable def scalarHInfFinW (γ : ℝ) (t : ℕ) : ℝ :=
  if t < 100 then
    γ⁻¹ ^ 2 * scalarHInfFinM γ (99 - t) *
      (1 + (1 - γ⁻¹ ^ 2) * scalarHInfFinM γ (99 - t))⁻¹ * scalarHInfFinX γ t
  else 0

private lemma hinfWorstTrajectoryFinite_scalar_eq {γ : ℝ} (hγ : γ ∈ Set.Icc (7 / 4 : ℝ) 2)
    (t : ℕ) :
    hinfWorstTrajectoryFinite (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
      1 1 1 γ 100 (fun _ ↦ 4) t = fun _ ↦ scalarHInfFinX γ t := by
  obtain ⟨hα_lo, _⟩ := scalarHInf_alpha_bounds hγ
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [hinfWorstTrajectoryFinite_succ, scalarHInfFinX]
    by_cases ht : t < 100
    · simp only [ht, ↓reduceIte]
      have hidx : 100 - 1 - t = 99 - t := by omega
      have hk := (scalarHInfFinM_bounds hγ (99 - t)).1
      have hden : 0 < 1 + (1 - γ⁻¹ ^ 2) * scalarHInfFinM γ (99 - t) := by nlinarith
      rw [hidx, hinfRiccatiIter_scalar_eq hγ, fin1_hinfSaddleStep_smul_one hden.ne', ih]
      ext i; fin_cases i
      simp [Matrix.mulVec, dotProduct]
    · simp [ht]; rfl

private lemma hinfWorstDisturbanceFinite_scalar_eq {γ : ℝ} (hγ : γ ∈ Set.Icc (7 / 4 : ℝ) 2)
    (t : ℕ) :
    hinfWorstDisturbanceFinite (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
      1 1 1 γ 100 (fun _ ↦ 4) t = fun _ ↦ scalarHInfFinW γ t := by
  obtain ⟨hα_lo, _⟩ := scalarHInf_alpha_bounds hγ
  by_cases ht : t < 100
  · rw [hinfWorstDisturbanceFinite_of_lt _ _ _ _ _ _ _ _ ht]
    have hidx : 100 - 1 - t = 99 - t := by omega
    have hk := (scalarHInfFinM_bounds hγ (99 - t)).1
    have hden : 0 < 1 + (1 - γ⁻¹ ^ 2) * scalarHInfFinM γ (99 - t) := by nlinarith
    rw [hidx, hinfRiccatiIter_scalar_eq hγ, fin1_hinfSaddleStep_smul_one hden.ne',
      smul_mul_smul_comm, Matrix.mul_one, smul_smul, hinfWorstTrajectoryFinite_scalar_eq hγ t]
    ext i; fin_cases i
    simp [scalarHInfFinW, ht, Matrix.mulVec, dotProduct, mul_assoc]
  · have hle : 100 ≤ t := Nat.le_of_not_lt ht
    rw [hinfWorstDisturbanceFinite_of_le _ _ _ _ _ _ _ _ hle]
    ext i; fin_cases i
    simp [scalarHInfFinW, ht]

private lemma continuousOn_scalarHInfFinX (t : ℕ) :
    ContinuousOn (fun γ : ℝ ↦ scalarHInfFinX γ t) (Set.Icc (7 / 4 : ℝ) 2) := by
  have hα : ContinuousOn (fun γ : ℝ ↦ 1 - γ⁻¹ ^ 2) (Set.Icc (7 / 4) 2) :=
    continuousOn_const.sub
      ((continuousOn_id.inv₀ fun γ hγ ↦ (by linarith [hγ.1] : (0 : ℝ) < γ).ne').pow 2)
  induction t with
  | zero => exact continuousOn_const
  | succ t ih =>
    by_cases ht : t < 100
    · have hden : ContinuousOn (fun γ : ℝ ↦ 1 + (1 - γ⁻¹ ^ 2) * scalarHInfFinM γ (99 - t))
          (Set.Icc (7 / 4) 2) :=
        continuousOn_const.add (hα.mul (continuousOn_scalarHInfFinM (99 - t)))
      have hne : ∀ γ ∈ Set.Icc (7 / 4 : ℝ) 2,
          1 + (1 - γ⁻¹ ^ 2) * scalarHInfFinM γ (99 - t) ≠ 0 := fun γ hγ ↦ by
        have := (scalarHInf_alpha_bounds hγ).1
        have := (scalarHInfFinM_bounds hγ (99 - t)).1
        positivity
      have hfun : (fun γ : ℝ ↦ scalarHInfFinX γ (t + 1)) =
          fun γ : ℝ ↦ (1 + (1 - γ⁻¹ ^ 2) * scalarHInfFinM γ (99 - t))⁻¹ *
            scalarHInfFinX γ t := by
        funext γ; simp [scalarHInfFinX, ht]
      rw [hfun]
      exact (hden.inv₀ hne).mul ih
    · have hfun : (fun γ : ℝ ↦ scalarHInfFinX γ (t + 1)) = fun _ ↦ (0 : ℝ) := by
        funext γ; simp [scalarHInfFinX, ht]
      rw [hfun]
      exact continuousOn_const

private lemma continuousOn_scalarHInfFinW (t : ℕ) :
    ContinuousOn (fun γ : ℝ ↦ scalarHInfFinW γ t) (Set.Icc (7 / 4 : ℝ) 2) := by
  by_cases ht : t < 100
  · have hα : ContinuousOn (fun γ : ℝ ↦ 1 - γ⁻¹ ^ 2) (Set.Icc (7 / 4) 2) :=
      continuousOn_const.sub
        ((continuousOn_id.inv₀ fun γ hγ ↦ (by linarith [hγ.1] : (0 : ℝ) < γ).ne').pow 2)
    have hginv2 : ContinuousOn (fun γ : ℝ ↦ γ⁻¹ ^ 2) (Set.Icc (7 / 4) 2) :=
      (continuousOn_id.inv₀ fun γ hγ ↦ (by linarith [hγ.1] : (0 : ℝ) < γ).ne').pow 2
    have hm := continuousOn_scalarHInfFinM (99 - t)
    have hden : ContinuousOn (fun γ : ℝ ↦ 1 + (1 - γ⁻¹ ^ 2) * scalarHInfFinM γ (99 - t))
        (Set.Icc (7 / 4) 2) := continuousOn_const.add (hα.mul hm)
    have hne : ∀ γ ∈ Set.Icc (7 / 4 : ℝ) 2,
        1 + (1 - γ⁻¹ ^ 2) * scalarHInfFinM γ (99 - t) ≠ 0 := fun γ hγ ↦ by
      have := (scalarHInf_alpha_bounds hγ).1
      have := (scalarHInfFinM_bounds hγ (99 - t)).1
      positivity
    have hfun : (fun γ : ℝ ↦ scalarHInfFinW γ t) =
        fun γ : ℝ ↦ γ⁻¹ ^ 2 * scalarHInfFinM γ (99 - t) *
          (1 + (1 - γ⁻¹ ^ 2) * scalarHInfFinM γ (99 - t))⁻¹ * scalarHInfFinX γ t := by
      funext γ; simp [scalarHInfFinW, ht]
    rw [hfun]
    exact (((hginv2.mul hm).mul (hden.inv₀ hne)).mul (continuousOn_scalarHInfFinX t))
  · have hfun : (fun γ : ℝ ↦ scalarHInfFinW γ t) = fun _ ↦ (0 : ℝ) := by
      funext γ; simp [scalarHInfFinW, ht]
    rw [hfun]
    exact continuousOn_const

end PrivateHelpers

/-! ### Section V Scalar Example and Main Theorem Instantiations -/

section SectionVExample

/-- Initial state $x_0 = 4$ from the Section V numerical example (`main.tex:573`). -/
def sectionVInitState : Fin 1 → ℝ := fun _ ↦ 4

/-- Definitional formula for `sectionVInitState`. -/
theorem sectionVInitState_def : sectionVInitState = fun _ ↦ (4 : ℝ) := by
  unfold sectionVInitState; rfl

/-- Pointwise evaluation of `sectionVInitState`. -/
@[simp]
lemma sectionVInitState_apply (i : Fin 1) : sectionVInitState i = 4 := by
  unfold sectionVInitState; rfl

/-- Unique stabilizing LQR DARE solution $P = \varphi I_1$ ($\varphi = (1+\sqrt{5})/2$) for the
Section V scalar system $A = B = Q = R = 1$. -/
noncomputable def sectionVDareP : Matrix (Fin 1) (Fin 1) ℝ :=
  ((1 + √5) / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)

/-- Definitional formula for `sectionVDareP`. -/
theorem sectionVDareP_def :
    sectionVDareP = ((1 + √5) / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  unfold sectionVDareP; rfl

/-- Verification of LQR DARE admissibility, stabilizability, and detectability on the Section V
scalar system $A = B = Q = R = 1$ (`main.tex:573`). -/
theorem sectionV_scalar_dare :
    Matrix.IsStabilizingDARE (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
      1 1 sectionVDareP ∧
      Matrix.IsStabilizable (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) ∧
      Matrix.IsDetectable (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  let φ : ℝ := (1 + √5) / 2
  have hφ_gt : 1 < φ := scalar_goldenRatio_gt_one
  have hφ_sq : φ ^ 2 = φ + 1 := scalar_goldenRatio_sq
  have h1φ_pos : 0 < 1 + φ := by linarith
  have hH : Matrix.lqrControlHessian (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 sectionVDareP =
      (1 + φ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [sectionVDareP, fin1_lqrControlHessian_smul_one]
  have hK : Matrix.lqrGain (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
      1 sectionVDareP = (φ / (1 + φ)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [sectionVDareP]
    exact fin1_lqrGain_smul_one h1φ_pos.ne'
  have hric : Matrix.riccatiStep (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
      1 1 sectionVDareP = sectionVDareP := by
    have hsc : 1 + φ - φ * ((1 + φ)⁻¹ * φ) = φ := by
      have : φ * ((1 + φ)⁻¹ * φ) = φ ^ 2 / (1 + φ) := by ring
      rw [this, show 1 + φ = φ ^ 2 by linarith [hφ_sq], div_self (by positivity)]
      linarith [hφ_sq]
    rw [Matrix.riccatiStep_def, hH, fin1_inv_smul_one h1φ_pos.ne', sectionVDareP,
      Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, smul_mul_smul_comm,
      smul_mul_smul_comm, Matrix.mul_one]
    ext i j; fin_cases i; fin_cases j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply,
      smul_eq_mul, mul_one]
    simpa [φ, mul_assoc] using hsc
  have hF : ((1 : Matrix (Fin 1) (Fin 1) ℝ) -
      (1 : Matrix (Fin 1) (Fin 1) ℝ) * Matrix.lqrGain (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 sectionVDareP).IsSchurStable := by
    have hF_eq : (1 : Matrix (Fin 1) (Fin 1) ℝ) -
        (1 : Matrix (Fin 1) (Fin 1) ℝ) * Matrix.lqrGain (1 : Matrix (Fin 1) (Fin 1) ℝ)
          (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 sectionVDareP =
        (1 - φ / (1 + φ)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      rw [Matrix.one_mul, hK]
      ext i j; fin_cases i; fin_cases j; simp [φ]
    have hpos : 0 < 1 - φ / (1 + φ) := by rw [sub_pos, div_lt_one h1φ_pos]; linarith
    rw [hF_eq, fin1_isSchurStable_iff, abs_of_pos hpos, sub_lt_self_iff]
    exact div_pos (by linarith) h1φ_pos
  have hP_psd : sectionVDareP.PosSemidef := by
    rw [sectionVDareP, fin1_posSemidef_iff]
    change 0 ≤ φ
    linarith
  refine ⟨Matrix.isStabilizingDARE_iff.mpr ⟨hP_psd, hric, hF⟩, ?_, ?_⟩
  · exact Matrix.isStabilizable_iff.mpr
      ⟨(1 : Matrix (Fin 1) (Fin 1) ℝ), by simpa using Matrix.isSchurStable_zero⟩
  · exact Matrix.isDetectable_iff.mpr
      ⟨(1 : Matrix (Fin 1) (Fin 1) ℝ), by simpa using Matrix.isSchurStable_zero⟩

/-- Intermediate-value existence of an admissible infinite-horizon attenuation level
$\bar{\gamma} \in [7/4, 2]$ and stabilizing ARE solution $M(\bar{\gamma})$ for
`sectionVInitState` ($x_0 = 4$). -/
theorem sectionV_scalar_hinf_inf_admissible :
    ∃ γ ∈ Set.Icc (7 / 4 : ℝ) 2, ∃ M : Matrix (Fin 1) (Fin 1) ℝ,
      IsHInfAdmissibleInitInf (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
        1 1 γ M sectionVInitState := by
  let eFun : ℝ → ℝ := fun γ ↦
    (γ⁻¹ ^ 2 * scalarHInfM γ * scalarHInfS γ * 4) ^ 2 / (1 - scalarHInfS γ ^ 2)
  have heCont : ContinuousOn eFun (Set.Icc (7 / 4 : ℝ) 2) := by
    have hginv2 : ContinuousOn (fun γ : ℝ ↦ γ⁻¹ ^ 2) (Set.Icc (7 / 4) 2) :=
      (continuousOn_id.inv₀ fun γ hγ ↦ (by linarith [hγ.1] : (0 : ℝ) < γ).ne').pow 2
    have hnum : ContinuousOn (fun γ : ℝ ↦ (γ⁻¹ ^ 2 * scalarHInfM γ * scalarHInfS γ * 4) ^ 2)
        (Set.Icc (7 / 4) 2) :=
      (((hginv2.mul continuousOn_scalarHInfM).mul continuousOn_scalarHInfS).mul
        continuousOn_const).pow 2
    have hden : ContinuousOn (fun γ : ℝ ↦ 1 - scalarHInfS γ ^ 2) (Set.Icc (7 / 4) 2) :=
      continuousOn_const.sub (continuousOn_scalarHInfS.pow 2)
    refine hnum.div hden fun γ hγ ↦ ?_
    have := (scalarHInf_alpha_bounds hγ).1
    have := (scalarHInfM_bounds hγ).1
    have hs_pos : 0 < scalarHInfS γ := by rw [scalarHInfS]; positivity
    have hs_lt : scalarHInfS γ < 1 := by
      rw [scalarHInfS]
      exact inv_lt_one_of_one_lt₀ (by nlinarith)
    nlinarith
  have hα33 : 1 - (7 / 4 : ℝ)⁻¹ ^ 2 = 33 / 49 := by norm_num
  have hα34 : 1 - (2 : ℝ)⁻¹ ^ 2 = 3 / 4 := by norm_num
  have hlo : 1 ≤ eFun (7 / 4) := by
    have hγmem : (7 / 4 : ℝ) ∈ Set.Icc (7 / 4 : ℝ) 2 := ⟨le_rfl, by norm_num⟩
    have hm_hi := (scalarHInfM_bounds hγmem).2
    have hm_lo : 18 / 10 ≤ scalarHInfM (7 / 4) := by
      have hrad : (26 / 10 : ℝ) ^ 2 ≤ 1 + 4 / (1 - (7 / 4 : ℝ)⁻¹ ^ 2) := by
        rw [hα33]; norm_num
      have h26 : √((26 / 10 : ℝ) ^ 2) = 26 / 10 := Real.sqrt_sq (by norm_num)
      have hsq : 26 / 10 ≤ √(1 + 4 / (1 - (7 / 4 : ℝ)⁻¹ ^ 2)) := h26 ▸ Real.sqrt_le_sqrt hrad
      dsimp only [scalarHInfM]; linarith
    have hs_pos : 0 < scalarHInfS (7 / 4) := by
      rw [scalarHInfS, hα33]; positivity
    have hs_lo : 4 / 9 ≤ scalarHInfS (7 / 4) := by
      rw [scalarHInfS, hα33]
      have hden_le : 1 + (33 / 49 : ℝ) * scalarHInfM (7 / 4) ≤ 9 / 4 := by linarith
      have := inv_anti₀ (by positivity) hden_le
      norm_num at this; exact this
    have hs_lt : scalarHInfS (7 / 4) < 1 := by
      rw [scalarHInfS, hα33]
      exact inv_lt_one_of_one_lt₀ (by linarith)
    have hc0 : 1 ≤ (7 / 4 : ℝ)⁻¹ ^ 2 * scalarHInfM (7 / 4) * scalarHInfS (7 / 4) * 4 := by
      have h1 : (7 / 4 : ℝ)⁻¹ ^ 2 * (18 / 10) * (4 / 9) * 4 ≤
          (7 / 4 : ℝ)⁻¹ ^ 2 * scalarHInfM (7 / 4) * scalarHInfS (7 / 4) * 4 :=
        mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hm_lo (by norm_num))
          hs_lo (by norm_num) (by linarith [hm_lo])) (by norm_num)
      linarith
    have hden1 : 1 - scalarHInfS (7 / 4) ^ 2 ≤ 1 := by nlinarith
    have hden_pos : 0 < 1 - scalarHInfS (7 / 4) ^ 2 := by nlinarith
    exact (le_div_iff₀ hden_pos).mpr (by nlinarith)
  have hhi : eFun 2 ≤ 1 := by
    have hγmem : (2 : ℝ) ∈ Set.Icc (7 / 4 : ℝ) 2 := ⟨by norm_num, le_rfl⟩
    have hm_lo := (scalarHInfM_bounds hγmem).1
    have hm_hi : scalarHInfM 2 ≤ 18 / 10 := by
      have hrad : 1 + 4 / (1 - (2 : ℝ)⁻¹ ^ 2) ≤ (26 / 10 : ℝ) ^ 2 := by rw [hα34]; norm_num
      have hsq : √(1 + 4 / (1 - (2 : ℝ)⁻¹ ^ 2)) ≤ 26 / 10 :=
        (Real.sqrt_le_sqrt hrad).trans_eq (Real.sqrt_sq (by norm_num))
      dsimp only [scalarHInfM]; linarith
    have hs_pos : 0 < scalarHInfS 2 := by
      rw [scalarHInfS, hα34]; positivity
    have hs_hi : scalarHInfS 2 ≤ 40 / 91 := by
      rw [scalarHInfS, hα34]
      have hden_ge : 91 / 40 ≤ 1 + (3 / 4 : ℝ) * scalarHInfM 2 := by linarith
      have := inv_anti₀ (by norm_num) hden_ge
      norm_num at this; exact this
    have hc0 : (2 : ℝ)⁻¹ ^ 2 * scalarHInfM 2 * scalarHInfS 2 * 4 ≤ 72 / 91 := by
      have hprod : scalarHInfM 2 * scalarHInfS 2 ≤ (18 / 10) * (40 / 91) :=
        mul_le_mul hm_hi hs_hi hs_pos.le (by norm_num)
      linarith
    have hc0_nn : 0 ≤ (2 : ℝ)⁻¹ ^ 2 * scalarHInfM 2 * scalarHInfS 2 * 4 := by positivity
    have hnum_le : ((2 : ℝ)⁻¹ ^ 2 * scalarHInfM 2 * scalarHInfS 2 * 4) ^ 2 ≤ (72 / 91) ^ 2 := by
      nlinarith
    have hden_ge : 1 - (40 / 91 : ℝ) ^ 2 ≤ 1 - scalarHInfS 2 ^ 2 := by nlinarith
    have hden_pos : 0 < 1 - scalarHInfS 2 ^ 2 := by linarith
    exact (div_le_iff₀ hden_pos).mpr (by linarith)
  have hivt : (1 : ℝ) ∈ Set.Icc (eFun 2) (eFun (7 / 4)) := ⟨hhi, hlo⟩
  obtain ⟨γ, hγ, heq1⟩ := intermediate_value_Icc' (by norm_num : (7 / 4 : ℝ) ≤ 2) heCont hivt
  refine ⟨γ, hγ, scalarHInfM γ • (1 : Matrix (Fin 1) (Fin 1) ℝ), ?_, ?_⟩
  · exact isHInfStabilizingARE_scalar hγ
  · have hARE := isHInfStabilizingARE_scalar hγ
    have hw_l2 : IsL2Signal (hinfWorstDisturbanceInf (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 γ (scalarHInfM γ • (1 : Matrix (Fin 1) (Fin 1) ℝ))
        sectionVInitState) :=
      isL2Signal_hinfWorstDisturbanceInf hARE sectionVInitState
    refine (unitSphereL2_iff _).mpr ⟨hw_l2, ?_⟩
    obtain ⟨hα_lo, _⟩ := scalarHInf_alpha_bounds hγ
    have hm_lo := (scalarHInfM_bounds hγ).1
    have hL_pos : 0 < 1 + (1 - γ⁻¹ ^ 2) * scalarHInfM γ := by positivity
    have hS_eq : hinfSaddleStep (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
        1 γ (scalarHInfM γ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) =
        scalarHInfS γ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      rw [fin1_hinfSaddleStep_smul_one hL_pos.ne', scalarHInfS]
    have hw_form : ∀ t : ℕ,
        hinfWorstDisturbanceInf (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
          1 γ (scalarHInfM γ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) sectionVInitState t =
        fun _ ↦ γ⁻¹ ^ 2 * scalarHInfM γ * scalarHInfS γ * 4 * scalarHInfS γ ^ t := by
      intro t
      rw [hinfWorstDisturbanceInf_def, hinfWorstTrajectoryInf_def, hS_eq, fin1_pow_smul_one,
        smul_mul_smul_comm, Matrix.mul_one, smul_smul]
      ext i; fin_cases i
      simp [sectionVInitState, Matrix.mulVec, dotProduct]
      ring
    have hdot_eq : ∀ t : ℕ,
        hinfWorstDisturbanceInf (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
            1 γ (scalarHInfM γ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) sectionVInitState t ⬝ᵥ
          hinfWorstDisturbanceInf (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
            1 γ (scalarHInfM γ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) sectionVInitState t =
        (γ⁻¹ ^ 2 * scalarHInfM γ * scalarHInfS γ * 4) ^ 2 * (scalarHInfS γ ^ 2) ^ t := fun t ↦ by
      rw [hw_form t]
      simp only [dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      ring
    have hs_pos : 0 < scalarHInfS γ := by rw [scalarHInfS]; positivity
    have hs_lt : scalarHInfS γ < 1 := by
      rw [scalarHInfS]
      exact inv_lt_one_of_one_lt₀ (by nlinarith)
    have hs2_lt : scalarHInfS γ ^ 2 < 1 := by nlinarith
    have htsum : ∑' t : ℕ,
        hinfWorstDisturbanceInf (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
            1 γ (scalarHInfM γ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) sectionVInitState t ⬝ᵥ
          hinfWorstDisturbanceInf (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
            1 γ (scalarHInfM γ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) sectionVInitState t = eFun γ := by
      simp_rw [hdot_eq, tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg _) hs2_lt,
        ← div_eq_mul_inv]
      dsimp only [eFun]
    rw [infL2Norm_def, htsum, heq1, Real.sqrt_one]

/-- Intermediate-value existence of an admissible finite-horizon attenuation level
$\bar{\gamma} \in [7/4, 2]$ for horizon $T = 100$ and `sectionVInitState` ($x_0 = 4$). -/
theorem sectionV_scalar_hinf_finite_admissible :
    ∃ γ ∈ Set.Icc (7 / 4 : ℝ) 2,
      IsHInfAdmissibleInitFinite (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
        1 1 1 100 γ sectionVInitState := by
  let eFin : ℝ → ℝ := fun γ ↦ ∑ t ∈ Finset.range 100, scalarHInfFinW γ t ^ 2
  have heCont : ContinuousOn eFin (Set.Icc (7 / 4 : ℝ) 2) := by
    have hsum : ∀ s : Finset ℕ,
        ContinuousOn (fun γ ↦ ∑ t ∈ s, scalarHInfFinW γ t ^ 2) (Set.Icc (7 / 4 : ℝ) 2) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuousOn_const
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact ((continuousOn_scalarHInfFinW a).pow 2).add ih
    exact hsum (Finset.range 100)
  have hlo : 1 ≤ eFin (7 / 4) := by
    have hγmem : (7 / 4 : ℝ) ∈ Set.Icc (7 / 4 : ℝ) 2 := ⟨le_rfl, by norm_num⟩
    have hm1 : scalarHInfFinM (7 / 4) 1 = 131 / 82 := by
      rw [scalarHInfFinM, scalarHInfFinM]; norm_num
    have hm2 : scalarHInfFinM (7 / 4) 2 = 14760 / 8341 := by
      rw [scalarHInfFinM, hm1]; norm_num
    have hm99_lo : 14760 / 8341 ≤ scalarHInfFinM (7 / 4) 99 :=
      hm2 ▸ scalarHInfFinM_mono hγmem (by omega)
    have hm99_hi : scalarHInfFinM (7 / 4) 99 ≤ 37 / 20 :=
      (scalarHInfFinM_bounds hγmem 99).2.trans (scalarHInfM_bounds hγmem).2
    have hα33 : 1 - (7 / 4 : ℝ)⁻¹ ^ 2 = 33 / 49 := by norm_num
    have hden_le : 1 + (1 - (7 / 4 : ℝ)⁻¹ ^ 2) * scalarHInfFinM (7 / 4) 99 ≤ 9 / 4 := by
      rw [hα33]; linarith
    have hden_pos : 0 < 1 + (1 - (7 / 4 : ℝ)⁻¹ ^ 2) * scalarHInfFinM (7 / 4) 99 := by
      rw [hα33]; linarith
    have hinv_lo : 4 / 9 ≤ (1 + (1 - (7 / 4 : ℝ)⁻¹ ^ 2) * scalarHInfFinM (7 / 4) 99)⁻¹ := by
      rw [hα33]
      rw [hα33] at hden_pos hden_le
      have := inv_anti₀ hden_pos hden_le
      norm_num at this; exact this
    have hw0_ge : 1 ≤ scalarHInfFinW (7 / 4) 0 := by
      have hw0_eq : scalarHInfFinW (7 / 4) 0 =
          (7 / 4 : ℝ)⁻¹ ^ 2 * scalarHInfFinM (7 / 4) 99 *
            (1 + (1 - (7 / 4 : ℝ)⁻¹ ^ 2) * scalarHInfFinM (7 / 4) 99)⁻¹ * 4 := by
        simp [scalarHInfFinW, scalarHInfFinX]
      rw [hw0_eq]
      have h1 : (7 / 4 : ℝ)⁻¹ ^ 2 * (14760 / 8341) * (4 / 9) * 4 ≤
          (7 / 4 : ℝ)⁻¹ ^ 2 * scalarHInfFinM (7 / 4) 99 *
            (1 + (1 - (7 / 4 : ℝ)⁻¹ ^ 2) * scalarHInfFinM (7 / 4) 99)⁻¹ * 4 :=
        mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hm99_lo (by norm_num))
          hinv_lo (by norm_num) (by linarith)) (by norm_num)
      linarith
    have hw0_sq : 1 ≤ scalarHInfFinW (7 / 4) 0 ^ 2 := by nlinarith
    have hsingle : scalarHInfFinW (7 / 4) 0 ^ 2 ≤ eFin (7 / 4) :=
      Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.mpr (by omega))
    exact hw0_sq.trans hsingle
  have hhi : eFin 2 ≤ 1 := by
    have hγmem : (2 : ℝ) ∈ Set.Icc (7 / 4 : ℝ) 2 := ⟨by norm_num, le_rfl⟩
    have hm_hi : ∀ k : ℕ, scalarHInfFinM 2 k ≤ 18 / 10 := fun k ↦ by
      have hrad : 1 + 4 / (1 - (2 : ℝ)⁻¹ ^ 2) ≤ (26 / 10 : ℝ) ^ 2 := by norm_num
      have hsq : √(1 + 4 / (1 - (2 : ℝ)⁻¹ ^ 2)) ≤ 26 / 10 :=
        (Real.sqrt_le_sqrt hrad).trans_eq (Real.sqrt_sq (by norm_num))
      have hm2 : scalarHInfM 2 ≤ 18 / 10 := by dsimp only [scalarHInfM]; linarith
      exact (scalarHInfFinM_bounds hγmem k).2.trans hm2
    have hm1 : scalarHInfFinM 2 1 = 11 / 7 := by
      rw [scalarHInfFinM, scalarHInfFinM]; norm_num
    have hα34 : 1 - (2 : ℝ)⁻¹ ^ 2 = 3 / 4 := by norm_num
    have hstep_le : ∀ t < 99,
        (1 + (1 - (2 : ℝ)⁻¹ ^ 2) * scalarHInfFinM 2 (99 - t))⁻¹ ≤ 28 / 61 := fun t ht ↦ by
      have hmk := hm1 ▸ scalarHInfFinM_mono hγmem (show 1 ≤ 99 - t by omega)
      rw [hα34]
      have hden_ge : 61 / 28 ≤ 1 + (3 / 4 : ℝ) * scalarHInfFinM 2 (99 - t) := by linarith
      have := inv_anti₀ (by norm_num) hden_ge
      norm_num at this; exact this
    have hx_bd : ∀ t ≤ 99, 0 ≤ scalarHInfFinX 2 t ∧ scalarHInfFinX 2 t ≤ 4 * (28 / 61) ^ t := by
      intro t ht
      induction t with
      | zero => simp [scalarHInfFinX]
      | succ t ih =>
        have ih' := ih (Nat.le_of_lt ht)
        have hlt100 : t < 100 := by omega
        simp only [scalarHInfFinX, hlt100, ↓reduceIte]
        have hmk := (scalarHInfFinM_bounds hγmem (99 - t)).1
        have hden_pos : 0 < 1 + (1 - (2 : ℝ)⁻¹ ^ 2) * scalarHInfFinM 2 (99 - t) := by
          norm_num; linarith
        refine ⟨mul_nonneg (inv_nonneg.mpr hden_pos.le) ih'.1, ?_⟩
        calc (1 + (1 - (2 : ℝ)⁻¹ ^ 2) * scalarHInfFinM 2 (99 - t))⁻¹ * scalarHInfFinX 2 t
            ≤ (28 / 61) * (4 * (28 / 61) ^ t) :=
              mul_le_mul (hstep_le t (by omega)) ih'.2 ih'.1 (by norm_num)
          _ = 4 * (28 / 61) ^ (t + 1) := by ring
    have hw_bd_lt : ∀ t < 99,
        scalarHInfFinW 2 t ^ 2 ≤ (252 / 305) ^ 2 * ((28 / 61 : ℝ) ^ 2) ^ t := fun t ht ↦ by
      have hmk_lo := (scalarHInfFinM_bounds hγmem (99 - t)).1
      have hden_pos : 0 < 1 + (1 - (2 : ℝ)⁻¹ ^ 2) * scalarHInfFinM 2 (99 - t) := by
        norm_num; linarith
      have hxt := hx_bd t (by omega)
      have hlt100 : t < 100 := by omega
      have hw_nn : 0 ≤ scalarHInfFinW 2 t := by
        simp only [scalarHInfFinW, hlt100, ↓reduceIte]
        exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by linarith))
          (inv_nonneg.mpr hden_pos.le)) hxt.1
      have hw_le : scalarHInfFinW 2 t ≤ (252 / 305) * (28 / 61) ^ t := by
        simp only [scalarHInfFinW, hlt100, ↓reduceIte]
        have h1 : (2 : ℝ)⁻¹ ^ 2 * scalarHInfFinM 2 (99 - t) ≤ (1 / 4) * (18 / 10) := by
          linarith [hm_hi (99 - t)]
        calc (2 : ℝ)⁻¹ ^ 2 * scalarHInfFinM 2 (99 - t) *
              (1 + (1 - (2 : ℝ)⁻¹ ^ 2) * scalarHInfFinM 2 (99 - t))⁻¹ * scalarHInfFinX 2 t
            ≤ (1 / 4) * (18 / 10) * (28 / 61) * (4 * (28 / 61) ^ t) :=
              mul_le_mul (mul_le_mul h1 (hstep_le t ht) (inv_nonneg.mpr hden_pos.le)
                (by norm_num)) hxt.2 hxt.1 (by norm_num)
          _ = (252 / 305) * (28 / 61) ^ t := by ring
      calc scalarHInfFinW 2 t ^ 2 ≤ ((252 / 305) * (28 / 61) ^ t) ^ 2 :=
            pow_le_pow_left₀ hw_nn hw_le 2
        _ = (252 / 305) ^ 2 * ((28 / 61 : ℝ) ^ 2) ^ t := by
            rw [mul_pow, ← pow_mul, mul_comm t 2, pow_mul]
    have hsum99 : ∑ t ∈ Finset.range 99, scalarHInfFinW 2 t ^ 2 ≤ 14 / 15 := by
      have h1 : ∑ t ∈ Finset.range 99, scalarHInfFinW 2 t ^ 2 ≤
          (252 / 305) ^ 2 * ∑ t ∈ Finset.range 99, ((28 / 61 : ℝ) ^ 2) ^ t := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun t ht ↦ hw_bd_lt t (Finset.mem_range.mp ht)
      have hgeom : ∑ t ∈ Finset.range 99, ((28 / 61 : ℝ) ^ 2) ^ t ≤
          (1 - (28 / 61 : ℝ) ^ 2)⁻¹ :=
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).sum_le_tsum
          (Finset.range 99) fun _ _ ↦ by positivity).trans_eq
            (tsum_geometric_of_lt_one (by norm_num) (by norm_num))
      have h2 := mul_le_mul_of_nonneg_left hgeom (by norm_num : (0 : ℝ) ≤ (252 / 305) ^ 2)
      linarith
    have hw99 : scalarHInfFinW 2 99 ^ 2 ≤ 1 / 15 := by
      have hx99 := hx_bd 99 le_rfl
      have hpow99 : (28 / 61 : ℝ) ^ 99 ≤ (1 / 2 : ℝ) ^ 10 := by
        have h1 : (28 / 61 : ℝ) ^ 99 ≤ (28 / 61 : ℝ) ^ 10 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        exact h1.trans (pow_le_pow_left₀ (by norm_num) (by norm_num) 10)
      have hm0 : scalarHInfFinM 2 0 = 1 := rfl
      have hw99_eq : scalarHInfFinW 2 99 = (1 / 7 : ℝ) * scalarHInfFinX 2 99 := by
        simp [scalarHInfFinW, hm0]; norm_num
      have hw99_le : 0 ≤ scalarHInfFinW 2 99 ∧ scalarHInfFinW 2 99 ≤ 1 / 10 := by
        rw [hw99_eq]
        refine ⟨mul_nonneg (by norm_num) hx99.1, ?_⟩
        have hx99_le : scalarHInfFinX 2 99 ≤ 4 * (1 / 2 : ℝ) ^ 10 :=
          hx99.2.trans (mul_le_mul_of_nonneg_left hpow99 (by norm_num))
        linarith
      nlinarith [hw99_le.1, hw99_le.2]
    dsimp only [eFin]
    rw [show (100 : ℕ) = 99 + 1 by rfl, Finset.sum_range_succ]
    linarith
  have hivt : (1 : ℝ) ∈ Set.Icc (eFin 2) (eFin (7 / 4)) := ⟨hhi, hlo⟩
  obtain ⟨γ, hγ, heq1⟩ := intermediate_value_Icc' (by norm_num : (7 / 4 : ℝ) ≤ 2) heCont hivt
  have hγ_pos : 0 < γ := by linarith [hγ.1]
  refine ⟨γ, hγ, ⟨hγ_pos, fun k _ ↦ ?_⟩, ?_⟩
  · rw [hinfRiccatiIter_scalar_eq hγ k, ← sub_smul, fin1_posDef_iff]
    exact sub_pos.mpr ((scalarHInfFinM_bounds hγ k).2.trans_lt (scalarHInfM_lt_sq hγ))
  · have hsum_eq :
        ∑ t ∈ Finset.range 100,
          hinfWorstDisturbanceFinite (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
              1 1 1 γ 100 sectionVInitState t ⬝ᵥ
            hinfWorstDisturbanceFinite (1 : Matrix (Fin 1) (Fin 1) ℝ)
              (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 1 γ 100 sectionVInitState t = eFin γ := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hinit : sectionVInitState = fun _ ↦ 4 := rfl
      rw [hinit, hinfWorstDisturbanceFinite_scalar_eq hγ t]
      simp [dotProduct, sq]
    rw [finL2Norm_def, hsum_eq, heq1, Real.sqrt_one]

/-- Instantiation of **Theorem 1 (`hinf_infiniteHorizon_regret_bound`)** on the Section V scalar
system ($A = B = Q = R = Q_T = 1$, $x_0 = 4$). -/
theorem sectionV_theorem1_regret_bound :
    ∃ γ ∈ Set.Icc (7 / 4 : ℝ) 2, ∃ M : Matrix (Fin 1) (Fin 1) ℝ,
      IsHInfAdmissibleInitInf (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
        1 1 γ M sectionVInitState ∧
      let KInf := hinfFeedbackGain (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
        1 γ M
      let K := Matrix.lqrGain (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
        1 sectionVDareP
      let PInf := Matrix.steinSeries ((1 : Matrix (Fin 1) (Fin 1) ℝ) -
        (1 : Matrix (Fin 1) (Fin 1) ℝ) * KInf) (1 + KInfᵀ * 1 * KInf)
      let H := lqrQuadCoupling (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 sectionVDareP
      let lamInf := (1 + ((1 : Matrix (Fin 1) (Fin 1) ℝ) -
        (1 : Matrix (Fin 1) (Fin 1) ℝ) * KInf).realSpectralRadius) / 2
      let lam := (1 + ((1 : Matrix (Fin 1) (Fin 1) ℝ) -
        (1 : Matrix (Fin 1) (Fin 1) ℝ) * K).realSpectralRadius) / 2
      let lamBar := max lamInf lam
      let wStar := hinfWorstDisturbanceInf (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 γ M sectionVInitState
      ∃ c > 1,
        let k₁ := hinfRegretK1 PInf sectionVDareP H c lamBar lam 4
        let k₂ := hinfRegretK2 PInf sectionVDareP H c lam
        0 ≤ k₁ ∧ 0 ≤ k₂ ∧
          ∀ {w : ℕ → Fin 1 → ℝ}, UnitBallL2 w →
            let uInf := policyControl (1 : Matrix (Fin 1) (Fin 1) ℝ)
              (1 : Matrix (Fin 1) (Fin 1) ℝ) sectionVInitState
              (staticFeedbackPolicy KInf) w
            infDynamicRegret (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
                1 1 1 sectionVInitState uInf w ≤
              k₁ * infL2Norm (disturbanceGapInf w wStar) +
                k₂ * infL2Norm (disturbanceGapInf w wStar) ^ 2 := by
  obtain ⟨γ, hγ, M, hadm⟩ := sectionV_scalar_hinf_inf_admissible
  rcases sectionV_scalar_dare with ⟨hP, _, hdet⟩
  have hx0 : √(sectionVInitState ⬝ᵥ sectionVInitState) ≤ (4 : ℝ) := by
    simp [sectionVInitState, dotProduct]
  refine ⟨γ, hγ, M, hadm, ?_⟩
  obtain ⟨c, hc, hk1, hk2, hbd⟩ := hinf_infiniteHorizon_regret_bound
    (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
    (p := Fin 1) (C := (1 : Matrix (Fin 1) (Fin 1) ℝ))
    (by simp) Matrix.PosDef.one Matrix.PosSemidef.one hdet hP hadm.1 (by norm_num : (0 : ℝ) ≤ 4)
  exact ⟨c, hc, hk1, hk2, fun {w} hw ↦ hbd sectionVInitState hadm.2 hx0 hw⟩

/-- Instantiation of **Theorem 2 (`hinf_finiteHorizon_regret_bound`)** on the Section V scalar
system with horizon $T = 100$ and explicit Loewner upper bounds $\bar{P}' = 4 I_1$, $\bar{H} = I_1$.
-/
theorem sectionV_theorem2_regret_bound :
    ∃ γ ∈ Set.Icc (7 / 4 : ℝ) 2,
      IsHInfAdmissibleInitFinite (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
        1 1 1 100 γ sectionVInitState ∧
      let Pbar : Matrix (Fin 1) (Fin 1) ℝ := (4 : ℝ) • 1
      let Hbar : Matrix (Fin 1) (Fin 1) ℝ := 1
      let τBar := √((Matrix.PosSemidef.smul
          (Matrix.PosSemidef.one (R := ℝ) (n := Fin 1))
          (by norm_num : (0 : ℝ) ≤ 4)).isHermitian.maxEigenvalue /
        (Matrix.PosDef.one (R := ℝ) (n := Fin 1)).isHermitian.minEigenvalue)
      let ηBar := √(1 - 1 / τBar ^ 2)
      let k₁' := hinfRegretK1Finite Pbar Hbar τBar ηBar 4 100
      let k₂' := hinfRegretK2Finite Pbar Hbar τBar ηBar 100
      let wStar := hinfWorstDisturbanceFinite (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 1 γ 100 sectionVInitState
      0 ≤ k₁' ∧ 0 ≤ k₂' ∧
        ∀ {w : ℕ → Fin 1 → ℝ}, finL2Norm 100 w ≤ 1 →
          let uInf := policyControl (1 : Matrix (Fin 1) (Fin 1) ℝ)
            (1 : Matrix (Fin 1) (Fin 1) ℝ) sectionVInitState
            (timeFeedbackPolicy (hinfGainFinite (1 : Matrix (Fin 1) (Fin 1) ℝ)
              (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 1 γ 100)) w
          finDynamicRegret (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
              1 1 1 100 sectionVInitState uInf w ≤
            k₁' * finL2Norm 100 (w - wStar) + k₂' * finL2Norm 100 (w - wStar) ^ 2 := by
  obtain ⟨γ, hγ, hadm⟩ := sectionV_scalar_hinf_finite_admissible
  have hPbar : ((4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef :=
    Matrix.PosSemidef.smul (Matrix.PosSemidef.one (R := ℝ) (n := Fin 1))
      (by norm_num : (0 : ℝ) ≤ 4)
  have hP_le : ∀ t ≤ 100,
      ((4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) -
        riccatiBackwardSeq (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
          1 1 1 100 t).PosSemidef := by
    have hbackP : ∀ t ≤ 100, ∃ p : ℝ, 0 ≤ p ∧ p ≤ 4 ∧
        riccatiBackwardSeq (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
          1 1 1 100 t = p • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      intro t ht
      obtain ⟨k, hk⟩ : ∃ k, 100 - t = k := ⟨100 - t, rfl⟩
      induction k generalizing t with
      | zero =>
        have ht100 : t = 100 := by omega
        subst ht100
        exact ⟨1, zero_le_one, by norm_num, by simp⟩
      | succ k ih =>
        have htlt : t < 100 := by omega
        rcases ih (t + 1) (by omega) (by omega) with ⟨p, hp0, _, hpt1⟩
        have h1p : 0 < 1 + p := by linarith
        refine ⟨1 + p / (1 + p), by positivity, ?_, ?_⟩
        · have : p / (1 + p) ≤ 1 := (div_le_one h1p).mpr (by linarith)
          linarith
        · rw [riccatiBackwardSeq_of_lt _ _ _ _ _ htlt, hpt1, Matrix.riccatiStep_def,
            fin1_lqrControlHessian_smul_one, fin1_inv_smul_one h1p.ne']
          ext i j; fin_cases i; fin_cases j
          simp; field_simp [h1p.ne']; ring
    intro t ht
    rcases hbackP t ht with ⟨p, _, hp4, hpt⟩
    rw [hpt, ← sub_smul, fin1_posSemidef_iff]
    linarith
  have hPInf_le : ∀ t ≤ 100,
      ((4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) -
        hinfBackwardSeq (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
          1 1 1 γ 100 t).PosSemidef := by
    obtain ⟨hα_lo, hα_hi⟩ := scalarHInf_alpha_bounds hγ
    have hback : ∀ t ≤ 100, ∃ p : ℝ, 0 ≤ p ∧ p ≤ 4 ∧
        hinfBackwardSeq (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
          1 1 1 γ 100 t = p • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      intro t ht
      obtain ⟨k, hk⟩ : ∃ k, 100 - t = k := ⟨100 - t, rfl⟩
      induction k generalizing t with
      | zero =>
        have ht100 : t = 100 := by omega
        subst ht100
        exact ⟨1, zero_le_one, by norm_num, by simp⟩
      | succ k ih =>
        have htlt : t < 100 := by omega
        rcases ih (t + 1) (by omega) (by omega) with ⟨p, hp0, hp4, hpt1⟩
        have hidx : 100 - 1 - t = k := by omega
        have hmk := scalarHInfFinM_bounds hγ k
        have hm_hi := hmk.2.trans (scalarHInfM_bounds hγ).2
        have hden_pos : 0 < 1 + (1 - γ⁻¹ ^ 2) * scalarHInfFinM γ k := by nlinarith [hmk.1]
        have hK : hinfGainFinite (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
            1 1 1 γ 100 t =
            (scalarHInfFinM γ k / (1 + (1 - γ⁻¹ ^ 2) * scalarHInfFinM γ k)) •
              (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
          rw [hinfGainFinite_of_lt _ _ _ _ _ _ _ htlt, hidx, hinfRiccatiIter_scalar_eq hγ k,
            hinfFeedbackGain_def, fin1_hinfLambdaStep_smul_one, fin1_inv_smul_one hden_pos.ne']
          ext i j; fin_cases i; fin_cases j
          simp [div_eq_mul_inv]; ring
        set kf := scalarHInfFinM γ k / (1 + (1 - γ⁻¹ ^ 2) * scalarHInfFinM γ k)
        have hkf_lo : 4 / 7 ≤ kf := by
          dsimp only [kf]
          rw [le_div_iff₀ hden_pos]
          nlinarith [hmk.1, hα_hi]
        have hkf_hi : kf ≤ 1 := by
          dsimp only [kf]
          rw [div_le_one hden_pos]
          nlinarith [hmk.1, hα_lo]
        refine ⟨(1 - kf) ^ 2 * p + 1 + kf ^ 2, by positivity, ?_, ?_⟩
        · have h1k : 0 ≤ 1 - kf ∧ 1 - kf ≤ 3 / 7 := ⟨by linarith, by linarith⟩
          nlinarith [sq_nonneg kf, sq_nonneg (1 - kf)]
        · rw [hinfBackwardSeq_of_lt _ _ _ _ _ _ htlt, hinfClosedLoopFiniteSeq_def, hK, hpt1]
          ext i j; fin_cases i; fin_cases j
          simp [Matrix.mul_apply]; ring
    intro t ht
    rcases hback t ht with ⟨p, _, hp4, hpt⟩
    rw [hpt, ← sub_smul, fin1_posSemidef_iff]
    linarith
  have hH_le : ∀ i < 100,
      ((1 : Matrix (Fin 1) (Fin 1) ℝ) -
        lqrQuadCoupling (1 : Matrix (Fin 1) (Fin 1) ℝ) 1
          (riccatiBackwardSeq (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
            1 1 1 100 (i + 1))).PosSemidef := by
    intro i _
    have hpsd := posSemidef_riccatiBackwardSeq (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one.posSemidef Matrix.PosDef.one
      Matrix.PosSemidef.one 100 (i + 1)
    have hp_eq : riccatiBackwardSeq (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
        1 1 1 100 (i + 1) =
        ((riccatiBackwardSeq (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
          1 1 1 100 (i + 1)) 0 0) • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
      fin1_eq_smul_one _
    have hp0 : 0 ≤ (riccatiBackwardSeq (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 1 100 (i + 1)) 0 0 :=
      (fin1_posSemidef_iff _).mp (hp_eq ▸ hpsd)
    have h1p : 0 < 1 + (riccatiBackwardSeq (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 1 100 (i + 1)) 0 0 := by linarith
    have hH_eq : (1 : Matrix (Fin 1) (Fin 1) ℝ) -
        lqrQuadCoupling (1 : Matrix (Fin 1) (Fin 1) ℝ) 1
          (riccatiBackwardSeq (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
            1 1 1 100 (i + 1)) =
        (1 - (1 + (riccatiBackwardSeq (1 : Matrix (Fin 1) (Fin 1) ℝ)
          (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 1 100 (i + 1)) 0 0)⁻¹) •
          (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      rw [lqrQuadCoupling_def, hp_eq, fin1_lqrControlHessian_smul_one,
        fin1_inv_smul_one h1p.ne']
      ext a b; fin_cases a; fin_cases b; simp
    rw [hH_eq, fin1_posSemidef_iff, sub_nonneg, inv_le_one_iff₀]
    right; linarith
  have hx0 : √(sectionVInitState ⬝ᵥ sectionVInitState) ≤ (4 : ℝ) := by
    simp [sectionVInitState, dotProduct]
  refine ⟨γ, hγ, hadm, ?_⟩
  intro Pbar Hbar
  dsimp only [Pbar, Hbar]
  have h0 : finL2Norm 100 (0 : ℕ → Fin 1 → ℝ) ≤ 1 := by simp [finL2Norm_def]
  obtain ⟨hk1, hk2, _⟩ := hinf_finiteHorizon_regret_bound (1 : Matrix (Fin 1) (Fin 1) ℝ)
    (1 : Matrix (Fin 1) (Fin 1) ℝ) (Matrix.PosDef.one (R := ℝ) (n := Fin 1))
    (Matrix.PosDef.one (R := ℝ) (n := Fin 1))
    (by simp [Matrix.PosSemidef.zero]) hadm hx0 h0 hPbar hP_le hPInf_le hH_le
  refine ⟨hk1, hk2, fun {w} hw ↦ (hinf_finiteHorizon_regret_bound (1 : Matrix (Fin 1) (Fin 1) ℝ)
    (1 : Matrix (Fin 1) (Fin 1) ℝ) (Matrix.PosDef.one (R := ℝ) (n := Fin 1))
    (Matrix.PosDef.one (R := ℝ) (n := Fin 1))
    (by simp [Matrix.PosSemidef.zero]) hadm hx0 hw hPbar hP_le hPInf_le hH_le).2.2⟩

/-- Instantiation of **Proposition 1 (`ce_infiniteHorizon_regret_bound`)** and strict comparison
(`ce_regret_bound_lt_hinf_regret_bound`) on the Section V scalar system with explicit constant
$c = 2$ and positive norm gap $\delta = \|\Delta w\| = \|\Delta \bar{w}\| > 0$. -/
theorem sectionV_proposition1_ce_bound_and_comparison {wBar w : ℕ → Fin 1 → ℝ}
    (hwBar : IsL2Signal wBar) (hw : IsL2Signal w) :
    let K := Matrix.lqrGain (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
      1 sectionVDareP
    let H := lqrQuadCoupling (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 sectionVDareP
    let lam := (1 + ((1 : Matrix (Fin 1) (Fin 1) ℝ) -
      (1 : Matrix (Fin 1) (Fin 1) ℝ) * K).realSpectralRadius) / 2
    infDynamicRegret (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 1
        sectionVInitState (ceControlInf (1 : Matrix (Fin 1) (Fin 1) ℝ)
          (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 sectionVDareP sectionVInitState wBar w) w ≤
      ceRegretK2 sectionVDareP H 2 lam *
        infL2Norm (predictionErrorInf w wBar) ^ 2 ∧
      ∀ {γ : ℝ} {M : Matrix (Fin 1) (Fin 1) ℝ},
        IsHInfStabilizingARE (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
          1 1 γ M →
        ∀ {δ : ℝ}, 0 < δ →
          let KInf := hinfFeedbackGain (1 : Matrix (Fin 1) (Fin 1) ℝ)
            (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 γ M
          let PInf := Matrix.steinSeries ((1 : Matrix (Fin 1) (Fin 1) ℝ) -
            (1 : Matrix (Fin 1) (Fin 1) ℝ) * KInf) (1 + KInfᵀ * 1 * KInf)
          let lamInf := (1 + ((1 : Matrix (Fin 1) (Fin 1) ℝ) -
            (1 : Matrix (Fin 1) (Fin 1) ℝ) * KInf).realSpectralRadius) / 2
          let lamBar := max lamInf lam
          ceRegretK2 sectionVDareP H 2 lam * δ ^ 2 <
            hinfRegretK1 PInf sectionVDareP H 2 lamBar lam 4 * δ +
              hinfRegretK2 PInf sectionVDareP H 2 lam * δ ^ 2 := by
  intro K H lam
  rcases sectionV_scalar_dare with ⟨hP, _, hdet⟩
  rcases Matrix.isStabilizingDARE_iff.mp hP with ⟨_, _, hF⟩
  have hρ : ((1 : Matrix (Fin 1) (Fin 1) ℝ) -
      (1 : Matrix (Fin 1) (Fin 1) ℝ) * K).realSpectralRadius < 1 :=
    (realSpectralRadius_lt_one_iff_isSchurStable _).mpr hF
  have hlam : lam ∈ Set.Ioo (0 : ℝ) 1 := gelfand_decay_rate_mem_Ioo hρ
  have hF_bd : ∀ k ≥ 1,
      ‖((1 : Matrix (Fin 1) (Fin 1) ℝ) - (1 : Matrix (Fin 1) (Fin 1) ℝ) * K) ^ k‖ ≤
        2 * lam ^ k := by
    intro k _
    let F := (1 : Matrix (Fin 1) (Fin 1) ℝ) - (1 : Matrix (Fin 1) (Fin 1) ℝ) * K
    have hFeq : F = F 0 0 • (1 : Matrix (Fin 1) (Fin 1) ℝ) := fin1_eq_smul_one F
    have hFst : F.IsSchurStable := hF
    have hρF : |F 0 0| < 1 := by
      rw [hFeq, fin1_isSchurStable_iff] at hFst
      exact hFst
    have h_abs_le_ρ : |F 0 0| ≤ F.realSpectralRadius := by
      by_contra hlt
      push Not at hlt
      obtain ⟨r, hr1, hr2⟩ : ∃ r : ℝ, F.realSpectralRadius < r ∧ r < |F 0 0| :=
        ⟨(F.realSpectralRadius + |F 0 0|) / 2, by linarith, by linarith⟩
      obtain ⟨C, _, hC_bd⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt
        (F.map Complex.ofRealHom) (by simpa [← realSpectralRadius_eq_gelfandRadius] using hr1)
      have hpow : ∀ m : ℕ, (F ^ m).map Complex.ofRealHom = (F.map Complex.ofRealHom) ^ m := by
        intro m
        induction m with
        | zero => ext a b; simp [Matrix.one_apply]
        | succ m ih => rw [pow_succ, pow_succ, ← ih]; ext a b; simp [Matrix.mul_apply]
      have hC_pos : ∀ j : ℕ, |F 0 0| ^ j ≤ C * r ^ j := fun j ↦ by
        have h1 : |F 0 0| ^ j = ‖F ^ j‖ := by
          conv_rhs => rw [hFeq]
          rw [fin1_pow_smul_one, fin1_l2_opNorm_smul_one, abs_pow]
        have h2 : ‖F ^ j‖ ≤ ‖(F.map Complex.ofRealHom) ^ j‖ := by
          have hnorm_sub : ‖F ^ j‖ ≤ ‖(F ^ j).map Complex.ofRealHom‖ := by
            rw [Matrix.cstar_norm_def, Matrix.cstar_norm_def]
            refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
            rcases x with ⟨x⟩
            let xc : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 (fun idx ↦ (x idx : ℂ))
            have hxc : ‖xc‖ = ‖WithLp.toLp 2 x‖ := by
              simp only [EuclideanSpace.norm_eq, xc, Complex.norm_real]
            have hmap : toEuclideanCLM (𝕜 := ℂ) ((F ^ j).map Complex.ofRealHom) xc =
                WithLp.toLp 2 (fun i ↦
                  ((toEuclideanCLM (𝕜 := ℝ) (F ^ j) (WithLp.toLp 2 x)) i : ℂ)) := by
              rw [Matrix.toEuclideanCLM_toLp, Matrix.toEuclideanCLM_toLp]
              ext i
              simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.ofRealHom_eq_coe,
                Complex.ofReal_sum, Complex.ofReal_mul]
            have hn : ‖toEuclideanCLM (𝕜 := ℝ) (F ^ j) (WithLp.toLp 2 x)‖ =
                ‖toEuclideanCLM (𝕜 := ℂ) ((F ^ j).map Complex.ofRealHom) xc‖ := by
              rw [hmap]
              simp only [Matrix.toEuclideanCLM_toLp, EuclideanSpace.norm_eq, Complex.norm_real]
            rw [hn, ← hxc]; exact ContinuousLinearMap.le_opNorm _ xc
          rwa [hpow j] at hnorm_sub
        exact (h1 ▸ h2).trans (hC_bd j)
      have hzero : Tendsto (fun j : ℕ ↦ (r / |F 0 0|) ^ j) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_iff.mpr (by
          rw [abs_of_nonneg (div_nonneg (by linarith [F.realSpectralRadius_nonneg]) (abs_nonneg _)),
            div_lt_one (by linarith [F.realSpectralRadius_nonneg])]; exact hr2)
      have hr_pos : 0 < |F 0 0| := by linarith [F.realSpectralRadius_nonneg]
      have hbd1 : ∀ j : ℕ, 1 ≤ C * (r / |F 0 0|) ^ j := fun j ↦ by
        have := div_le_div_of_nonneg_right (hC_pos j) (pow_pos hr_pos j).le
        rw [div_self (pow_pos hr_pos j).ne'] at this
        exact this.trans_eq (by rw [mul_div_assoc, div_pow])
      have hlim1 : (1 : ℝ) ≤ C * 0 :=
        le_of_tendsto_of_tendsto' tendsto_const_nhds (hzero.const_mul C) hbd1
      linarith
    have hF_le_lam : |F 0 0| ≤ lam := by dsimp only [lam]; linarith
    change ‖F ^ k‖ ≤ 2 * lam ^ k
    rw [hFeq, fin1_pow_smul_one, fin1_l2_opNorm_smul_one, abs_pow]
    calc |F 0 0| ^ k ≤ lam ^ k := pow_le_pow_left₀ (abs_nonneg _) hF_le_lam k
      _ ≤ 2 * lam ^ k := by linarith [pow_nonneg hlam.1.le k]
  refine ⟨ce_infiniteHorizon_regret_bound (1 : Matrix (Fin 1) (Fin 1) ℝ)
    (1 : Matrix (Fin 1) (Fin 1) ℝ) (p := Fin 1) (C := (1 : Matrix (Fin 1) (Fin 1) ℝ))
    (by simp) Matrix.PosDef.one Matrix.PosSemidef.one hdet hP
    (by norm_num : (1 : ℝ) < 2) hlam hF_bd sectionVInitState hwBar hw, ?_⟩
  intro γ M hM δ hδ KInf PInf lamInf lamBar
  have hFInf : ((1 : Matrix (Fin 1) (Fin 1) ℝ) -
      (1 : Matrix (Fin 1) (Fin 1) ℝ) * KInf).IsSchurStable :=
    isSchurStable_hinfClosedLoop_of_isDetectable hM
      (by simp : (1 : Matrix (Fin 1) (Fin 1) ℝ) = (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ * 1)
      Matrix.PosDef.one hdet
  have hρInf : ((1 : Matrix (Fin 1) (Fin 1) ℝ) -
      (1 : Matrix (Fin 1) (Fin 1) ℝ) * KInf).realSpectralRadius < 1 :=
    (realSpectralRadius_lt_one_iff_isSchurStable _).mpr hFInf
  have hlamInf : lamInf ∈ Set.Ioo (0 : ℝ) 1 := gelfand_decay_rate_mem_Ioo hρInf
  have hlamBar : lamBar ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_lt_of_le hlamInf.1 (le_max_left _ _), max_lt hlamInf.2 hlam.2⟩
  have hPnorm : 0 < ‖sectionVDareP‖ := by
    rw [sectionVDareP, fin1_l2_opNorm_smul_one,
      abs_of_pos (by linarith [scalar_goldenRatio_gt_one])]
    linarith [scalar_goldenRatio_gt_one]
  exact ce_regret_bound_lt_hinf_regret_bound PInf sectionVDareP H hδ
    (lt_of_lt_of_le hPnorm (le_max_right _ _)) (by norm_num) hlamBar (by norm_num)

end SectionVExample

end Papers.arxiv_2203_16237

end
