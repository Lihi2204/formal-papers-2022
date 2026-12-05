module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vo Anh Khoa, Nguyen Dat Thuc, Ajith
   Gunaratne, "Analysis and simulation of a variational stabilization for the Helmholtz equation
   with noisy Cauchy data", arXiv:2206.11323 (v2), https://arxiv.org/abs/2206.11323, DOI:
   https://doi.org/10.1007/s10543-023-00978-8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_11323.CauchyProblem
public import Papers.arxiv_2206_11323.WeakSolutionUniqueness

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Calculus.MeanValue

/-!
# Section 2 Discrepancies, Sharp `Q₁` Repair, and Section 3 Lipschitz Stability

This module formalizes the Section 2 high-frequency and low-frequency counterexamples, the sharp
`x`-dependent `Q₁` repair, and the unconditional Section 3 Lipschitz stability estimates of the
stabilized weak-solution scheme in `arXiv:2206.11323v2` under standard Lean axioms.

## Main results

* `not_sup_exp_relation_bound`: counterexample at `k = 1`, `γ = exp 4`, `j = 1`, `x = 1`
  refuting both the literal `L315--318` exponential-sum bound and the `4 γ⁻²` bound on `‖Q₁ u(1)‖²`.
* `norm_operatorQ1_sq_le_sharp`: sharp `x`-dependent bound on `‖Q₁ u(x)‖²` with factor
  `4 γ^{-2(1-x)}`, repairing `L311--318` and `\eqref{estQ}` under `u_x(1) ∈ H¹₀(0, 1)`.
* `not_norm_operatorQ2_sq_le_norm_operatorQ1_sq`: counterexample at `k = 4`, `γ = exp 4`, `j = 0`,
  `x = 0` refuting `\eqref{Q2}` (`L319--323`, `‖Q₂ u(x)‖² ≤ ‖Q₁ u(x)‖²`).
* `weakSolution_lipschitz_l2`, `weakSolution_lipschitz_l2_v2`, `weakSolution_lipschitz_grad_y`,
  `weakSolution_lipschitz_deriv_x`: unconditional Lipschitz stability of the stabilized weak
  solution in `L²`, `H¹₀` `y`-gradient, and `x`-derivative (`L686--690`).

## Source correspondence

`elsarticle-template.tex` (`arXiv:2206.11323v2`):
* Section 2 (`L311--318`), `\eqref{estQ}`: `not_sup_exp_relation_bound`,
  `norm_operatorQ1_sq_le_sharp`.
* Section 2 (`L319--323`), `\eqref{Q2}`: `not_norm_operatorQ2_sq_le_norm_operatorQ1_sq`.
* Section 3 (`L686--690`), Lipschitz stability of the weak-solution scheme:
  `weakSolution_lipschitz_l2`, `weakSolution_lipschitz_l2_v2`, `weakSolution_lipschitz_grad_y`,
  `weakSolution_lipschitz_deriv_x`.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_11323

open MeasureTheory Set
open scoped RealInnerProductSpace

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-! ### Elementary Spectral and Exponential Helpers -/

private lemma norm_dirichletSineL2 (j : ℕ) : ‖dirichletSineL2 j‖ = 1 := by
  have hsq : ‖dirichletSineL2 j‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_dirichletSineL2 j j]; simp
  nlinarith [norm_nonneg (dirichletSineL2 j)]

private lemma two_pow_lt_exp_of_le (n : ℕ) (hn : 0 < n) {x : ℝ} (hx : (n : ℝ) ≤ x) :
    (2 : ℝ) ^ n < Real.exp x := by
  have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hpow : (2 : ℝ) ^ n < Real.exp (n : ℝ) := by
    rw [← mul_one (n : ℝ), Real.exp_nat_mul]
    exact pow_lt_pow_left₀ h2 (by positivity) hn.ne'
  exact hpow.trans_le (Real.exp_le_exp.mpr hx)

private lemma sinh_nonneg_of_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ Real.sinh t := by
  rw [Real.sinh_eq]; linarith [Real.exp_le_exp.mpr (by linarith : -t ≤ t)]

private lemma mem_setB_one_exp4 : (1 : ℕ) ∈ setB 1 (Real.exp 4) := by
  rw [mem_setB_iff, eigenFreq_def, dirichletEigenvalue_def, Real.log_exp]
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  push_cast; constructor <;> nlinarith

private lemma mem_setA3_zero_of_four_le {k : ℝ} (hk : 4 ≤ k) : (0 : ℕ) ∈ setA3 k := by
  rw [mem_setA3_iff, eigenFreq_def, dirichletEigenvalue_def]
  have hpi_pos : 0 < Real.pi := Real.pi_pos; have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  push_cast; nlinarith

private lemma proj01_of_mem {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : proj01 x = ⟨x, hx⟩ :=
  Set.projIcc_of_mem zero_le_one hx

private lemma proj01_val_of_mem {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : (proj01 x).1 = x :=
  congrArg Subtype.val (proj01_of_mem hx)

private lemma hasDerivAt_mul_const (c t : ℝ) : HasDerivAt (fun s : ℝ ↦ c * s) c t := by
  simpa using (hasDerivAt_id t).const_mul c

private lemma singleModeA1_hasDeriv_h1 (k : ℝ) (j : ℕ) (c : ℝ) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t ↦ h2ToH1L (singleModeA1U k j c (proj01 t)))
        (singleModeA1Ux k j c (proj01 x)) (Set.Icc 0 1) x := by
  let r : ℝ := Real.sqrt (eigenFreq k j)
  have hr : ∀ t : ℝ, HasDerivAt (fun s ↦ c * Real.cosh (r * s)) (c * r * Real.sinh (r * t)) t :=
    fun t ↦ ((hasDerivAt_mul_const r t).cosh.const_mul c).congr_deriv (by ring)
  intro x hx
  have hder := ((hr x).smul_const (h01InclL (dirichletSineH01 j))).hasDerivWithinAt
    (s := Set.Icc 0 1)
  rw [singleModeA1Ux_apply, ← h01InclL_apply, proj01_val_of_mem hx]
  refine hder.congr (fun t ht ↦ ?_) ?_
  · rw [singleModeA1U_apply, map_smul, h2ToH1L_dirichletSineH2, proj01_val_of_mem ht]
  · rw [singleModeA1U_apply, map_smul, h2ToH1L_dirichletSineH2, proj01_val_of_mem hx]

private lemma singleModeA3_hasDeriv_h1 (k : ℝ) (j : ℕ) (c : ℝ) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t ↦ h2ToH1L (singleModeA3U k j c (proj01 t)))
        (singleModeA3Ux k j c (proj01 x)) (Set.Icc 0 1) x := by
  let r : ℝ := Real.sqrt (-eigenFreq k j)
  have hr : ∀ t : ℝ,
      HasDerivAt (fun s ↦ c * Real.cos (r * s)) (-(c * r * Real.sin (r * t))) t :=
    fun t ↦ ((hasDerivAt_mul_const r t).cos.const_mul c).congr_deriv (by ring)
  intro x hx
  have hder := ((hr x).smul_const (h01InclL (dirichletSineH01 j))).hasDerivWithinAt
    (s := Set.Icc 0 1)
  rw [singleModeA3Ux_apply, ← h01InclL_apply, proj01_val_of_mem hx]
  refine (hder.congr_deriv (neg_smul _ _)).congr (fun t ht ↦ ?_) ?_
  · rw [singleModeA3U_apply, map_smul, h2ToH1L_dirichletSineH2, proj01_val_of_mem ht]
  · rw [singleModeA3U_apply, map_smul, h2ToH1L_dirichletSineH2, proj01_val_of_mem hx]

/-! ### Section 2 Discrepancies and Sharp `Q₁` Estimate -/

/-- Counterexample at `k = 1`, `γ = exp 4`, `j = 1 ∈ B`, `x = 1` refuting both the literal
unguarded exponential-sum bound of `L315--318` and the combined `4 γ⁻²` bound for `‖Q₁ u(1)‖²`
over `IsHelmholtzCauchySol`. -/
theorem not_sup_exp_relation_bound :
    (¬ ∀ (k γ : ℝ) (u0 : H1Unit) (u : C(Set.Icc (0 : ℝ) 1, H2Unit))
        (ux : C(Set.Icc (0 : ℝ) 1, H1Unit)),
      0 < k → 1 < γ → k ≤ Real.log γ → IsHelmholtzCauchySol k u0 0 u ux →
      (∀ x ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun t ↦ h2ToH1L (u (proj01 t))) (ux (proj01 x)) (Set.Icc 0 1) x) →
      ux ⟨1, right_mem_Icc.mpr zero_le_one⟩ ∈
        TauCeti.w1p0Submodule MeasureTheory.volume unitIntervalOpen 2 →
      (∑' j : ℕ,
        if 0 < eigenFreq k j ∧ (Real.log γ) ^ 2 < eigenFreq k j then
          (eigenFreq k j) ^ 2 * Real.exp (2 * Real.sqrt (eigenFreq k j)) *
            ⟪h2ValL (u ⟨1, right_mem_Icc.mpr zero_le_one⟩),
              dirichletSineL2 j⟫ ^ 2
        else 0) ≤
        2 * ‖u ⟨1, right_mem_Icc.mpr zero_le_one⟩‖ ^ 2 +
          2 * ‖ux ⟨1, right_mem_Icc.mpr zero_le_one⟩‖ ^ 2) ∧
    (¬ ∀ (k γ : ℝ) (u0 : H1Unit) (u : C(Set.Icc (0 : ℝ) 1, H2Unit))
        (ux : C(Set.Icc (0 : ℝ) 1, H1Unit)),
      0 < k → 1 < γ → k ≤ Real.log γ → IsHelmholtzCauchySol k u0 0 u ux →
      (∀ x ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun t ↦ h2ToH1L (u (proj01 t))) (ux (proj01 x)) (Set.Icc 0 1) x) →
      ux ⟨1, right_mem_Icc.mpr zero_le_one⟩ ∈
        TauCeti.w1p0Submodule MeasureTheory.volume unitIntervalOpen 2 →
      ‖operatorQ1 k γ (h2ValL (u ⟨1, right_mem_Icc.mpr zero_le_one⟩))‖ ^ 2 ≤
        4 * γ ^ (-2 : ℝ) *
          (2 * ‖u ⟨1, right_mem_Icc.mpr zero_le_one⟩‖ ^ 2 +
            2 * ‖ux ⟨1, right_mem_Icc.mpr zero_le_one⟩‖ ^ 2)) := by
  let x₁ : Set.Icc (0 : ℝ) 1 := ⟨1, right_mem_Icc.mpr zero_le_one⟩
  let u0 : H1Unit := (1 : ℝ) • h01InclL (dirichletSineH01 1)
  let u := singleModeA1U 1 1 1; let ux := singleModeA1Ux 1 1 1
  have hB' := (mem_setB_iff 1 (Real.exp 4) 1).mp mem_setB_one_exp4
  have hA1 : (1 : ℕ) ∈ setA1 1 := (mem_setA1_iff 1 1).mpr hB'.1
  have hsol : IsHelmholtzCauchySol 1 u0 0 u ux := singleModeA1CauchySol hA1 1
  have hder_h1 := singleModeA1_hasDeriv_h1 1 1 1
  have hux1_mem : ux x₁ ∈ TauCeti.w1p0Submodule MeasureTheory.volume unitIntervalOpen 2 := by
    dsimp only [ux, x₁]
    rw [singleModeA1Ux_apply]
    exact Submodule.smul_mem _ _ (dirichletSineH01 1).2
  have hγ : (1 : ℝ) < Real.exp 4 := Real.one_lt_exp_iff.mpr (by norm_num)
  have hklog : (1 : ℝ) ≤ Real.log (Real.exp 4) := by rw [Real.log_exp]; norm_num
  let μ := dirichletEigenvalue 1; let lam := eigenFreq 1 1; let r := Real.sqrt lam
  have hlam_gt : (35 : ℝ) < lam := by
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    rw [show lam = 4 * Real.pi ^ 2 - 1 by
      dsimp only [lam]; rw [eigenFreq_def, dirichletEigenvalue_def]; push_cast; ring]
    nlinarith
  have hμ_eq : μ = lam + 1 := by dsimp only [μ, lam]; rw [eigenFreq_def]; ring
  have hu1_val : h2ValL (u x₁) = Real.cosh r • dirichletSineL2 1 := by
    dsimp only [u, x₁]; rw [singleModeA1U_apply, map_smul, h2ValL_dirichletSineH2]; simp [r, lam]
  have hinner_single : ∀ j : ℕ, ⟪h2ValL (u x₁), dirichletSineL2 j⟫ =
      if j = 1 then Real.cosh r else 0 := fun j ↦ by
    by_cases h1 : j = 1 <;>
      simp [hu1_val, inner_smul_left, conj_trivial, inner_dirichletSineL2,
        norm_dirichletSineL2, h1, Ne.symm]
  have hrhs_le : 2 * ‖u x₁‖ ^ 2 + 2 * ‖ux x₁‖ ^ 2 ≤ 5 * lam ^ 2 * Real.cosh r ^ 2 := by
    have hu_norm : ‖u x₁‖ ^ 2 = Real.cosh r ^ 2 * (1 + μ + μ ^ 2) := by
      dsimp only [u, x₁]
      rw [singleModeA1U_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
        norm_dirichletSineH2_sq]
      simp [r, lam, μ]
    have hux_norm : ‖ux x₁‖ ^ 2 = lam * Real.sinh r ^ 2 * (1 + μ) := by
      dsimp only [ux, x₁]
      rw [singleModeA1Ux_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Submodule.norm_coe,
        norm_dirichletSineH01_sq]
      simp only [r, lam, μ, mul_one, mul_pow]
      rw [Real.sq_sqrt hB'.1.le]; ring
    have hsinh : Real.sinh r ^ 2 ≤ Real.cosh r ^ 2 := by
      rw [Real.sinh_eq, Real.cosh_eq]; nlinarith [Real.exp_pos r, Real.exp_pos (-r)]
    have hlam_nn : 0 ≤ lam := hB'.1.le
    have h1p : 0 ≤ 1 + (lam + 1) := by linarith
    have h1 : 2 * (lam * Real.sinh r ^ 2 * (1 + (lam + 1))) ≤
        2 * (lam * Real.cosh r ^ 2 * (1 + (lam + 1))) := by gcongr
    have h2 : (4 * lam ^ 2 + 10 * lam + 6) * Real.cosh r ^ 2 ≤ 5 * lam ^ 2 * Real.cosh r ^ 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
    rw [hu_norm, hux_norm, hμ_eq]; linarith
  have hc : 0 < lam ^ 2 * Real.cosh r ^ 2 :=
    mul_pos (sq_pos_of_pos hB'.1) (sq_pos_of_pos (Real.cosh_pos r))
  have h8 : (256 : ℝ) < Real.exp 8 := by
    have h := two_pow_lt_exp_of_le 8 (by norm_num) (le_refl (8 : ℝ))
    norm_num at h; exact h
  have hB1 : 0 < eigenFreq 1 1 ∧ (Real.log (Real.exp 4)) ^ 2 < eigenFreq 1 1 := hB'
  constructor
  · intro hforall
    have hbound := hforall 1 (Real.exp 4) u0 u ux one_pos hγ hklog hsol hder_h1 hux1_mem
    have hts : ∑' j : ℕ,
        (if 0 < eigenFreq 1 j ∧ (Real.log (Real.exp 4)) ^ 2 < eigenFreq 1 j then
          (eigenFreq 1 j) ^ 2 * Real.exp (2 * Real.sqrt (eigenFreq 1 j)) *
            ⟪h2ValL (u x₁), dirichletSineL2 j⟫ ^ 2
        else 0) = lam ^ 2 * Real.exp (2 * r) * Real.cosh r ^ 2 := by
      rw [tsum_eq_single 1]
      · simp only [hB1.1, hB1.2, and_self, ↓reduceIte, hinner_single 1]; rfl
      · intro j hj; simp [hinner_single j, hj]
    change (∑' j : ℕ, _) ≤ 2 * ‖u x₁‖ ^ 2 + 2 * ‖ux x₁‖ ^ 2 at hbound
    rw [hts] at hbound
    have hr_gt : (4 : ℝ) < r := by
      by_contra hnot
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_of_not_gt hnot) 2
      rw [Real.sq_sqrt hB'.1.le] at hsq; linarith
    have hexp_gt : (256 : ℝ) < Real.exp (2 * r) := h8.trans (Real.exp_lt_exp.mpr (by linarith))
    have hlt : 5 * lam ^ 2 * Real.cosh r ^ 2 < lam ^ 2 * Real.exp (2 * r) * Real.cosh r ^ 2 := by
      nlinarith
    linarith
  · intro hforall
    have hbound := hforall 1 (Real.exp 4) u0 u ux one_pos hγ hklog hsol hder_h1 hux1_mem
    change ‖operatorQ1 1 (Real.exp 4) (h2ValL (u x₁))‖ ^ 2 ≤
      4 * (Real.exp 4) ^ (-2 : ℝ) * (2 * ‖u x₁‖ ^ 2 + 2 * ‖ux x₁‖ ^ 2) at hbound
    have hQ1_eq : ‖operatorQ1 1 (Real.exp 4) (h2ValL (u x₁))‖ ^ 2 =
        4 * lam ^ 2 * Real.cosh r ^ 2 := by
      rw [norm_operatorQ1_sq_eq_tsum 1 (Real.exp 4) (hsol.dirichlet_y x₁)]
      have hts : ∑' j : ℕ,
          (if 0 < eigenFreq 1 j ∧ (Real.log (Real.exp 4)) ^ 2 < eigenFreq 1 j then
            (eigenFreq 1 j) ^ 2 * ⟪h2ValL (u x₁), dirichletSineL2 j⟫ ^ 2
          else 0) = lam ^ 2 * Real.cosh r ^ 2 := by
        rw [tsum_eq_single 1]
        · simp only [hB1.1, hB1.2, and_self, ↓reduceIte, hinner_single 1]; rfl
        · intro j hj; simp [hinner_single j, hj]
      rw [hts]; ring
    have hrpow : (Real.exp 4) ^ (-2 : ℝ) = Real.exp (-8) := by
      rw [Real.rpow_def_of_pos (Real.exp_pos 4), Real.log_exp]; ring_nf
    rw [hQ1_eq, hrpow] at hbound
    have hexp_mul : 5 * Real.exp (-8) < 1 := by
      have hprod : 5 * Real.exp (-8) * Real.exp 8 < 1 * Real.exp 8 := by
        rw [mul_assoc, ← Real.exp_add]; simpa using (lt_trans (by norm_num) h8)
      exact lt_of_mul_lt_mul_right hprod (Real.exp_pos 8).le
    have hle' := mul_le_mul_of_nonneg_left hrhs_le (by positivity : 0 ≤ 4 * Real.exp (-8))
    have h4c : 0 < 4 * lam ^ 2 * Real.cosh r ^ 2 := by positivity
    nlinarith

private lemma operatorQ1_term_le_sharp {k γ : ℝ} (hγ : 1 < γ) {u0 : H1Unit}
    {u : C(Set.Icc (0 : ℝ) 1, H2Unit)} {ux : C(Set.Icc (0 : ℝ) 1, H1Unit)}
    (hsol : IsHelmholtzCauchySol k u0 0 u ux) (x : Set.Icc (0 : ℝ) 1) (j : ℕ) :
    (if 0 < eigenFreq k j ∧ (Real.log γ) ^ 2 < eigenFreq k j then
      (eigenFreq k j) ^ 2 * ⟪h2ValL (u x), dirichletSineL2 j⟫ ^ 2 else 0) ≤
    γ ^ (-2 * (1 - x.1)) *
      (2 * (dirichletEigenvalue j ^ 2 *
          ⟪h2ValL (u ⟨1, right_mem_Icc.mpr zero_le_one⟩), dirichletSineL2 j⟫ ^ 2) +
        2 * (dirichletEigenvalue j *
          ⟪h1ValL (ux ⟨1, right_mem_Icc.mpr zero_le_one⟩),
            dirichletSineL2 j⟫ ^ 2)) := by
  let x₁ : Set.Icc (0 : ℝ) 1 := ⟨1, right_mem_Icc.mpr zero_le_one⟩
  have hγpos : 0 < γ := zero_lt_one.trans hγ
  have hw_nn : 0 ≤ γ ^ (-2 * (1 - x.1)) := Real.rpow_nonneg hγpos.le _
  have hμ := (dirichletEigenvalue_pos j).le
  have hRHS_nn : 0 ≤ 2 * (dirichletEigenvalue j ^ 2 *
        ⟪h2ValL (u x₁), dirichletSineL2 j⟫ ^ 2) +
      2 * (dirichletEigenvalue j *
        ⟪h1ValL (ux x₁), dirichletSineL2 j⟫ ^ 2) :=
    add_nonneg (mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
      (mul_nonneg (by norm_num) (mul_nonneg hμ (sq_nonneg _)))
  split_ifs with hj
  · have hA1 : j ∈ setA1 k := (mem_setA1_iff k j).mpr hj.1
    let lam := eigenFreq k j; let r := Real.sqrt lam
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hj.1
    have hr2 : r ^ 2 = lam := Real.sq_sqrt hj.1.le
    have hlog_lt : Real.log γ < r := by
      by_contra hnot
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_of_not_gt hnot) 2
      rw [hr2] at hsq; linarith [hj.2]
    have hexp_le : Real.exp (-2 * (1 - x.1) * r) ≤ γ ^ (-2 * (1 - x.1)) := by
      have h1mx : 0 ≤ 1 - x.1 := sub_nonneg.mpr x.2.2
      rw [Real.rpow_def_of_pos hγpos (-2 * (1 - x.1)), mul_comm (Real.log γ) (-2 * (1 - x.1))]
      exact Real.exp_le_exp.mpr (by nlinarith)
    let a := ⟪h2ValL (u x), dirichletSineL2 j⟫
    let b := r⁻¹ * ⟪h1ValL (ux x), dirichletSineL2 j⟫
    have hab_eq : a * b = (Real.cosh (r * x.1) * Real.sinh (r * x.1)) *
        ⟪h1ValL u0, dirichletSineL2 j⟫ ^ 2 := by
      have ha_eq := fourier_coeff_eq_cosh_of_mem_A1 hsol hA1 x
      have hb_eq := inv_sqrt_mul_fourier_coeff_ux_eq_sinh_of_mem_A1 hsol hA1 x
      dsimp only [a, b]; rw [ha_eq, hb_eq]; ring
    have hab_nn : 0 ≤ a * b := hab_eq ▸ mul_nonneg (mul_nonneg (Real.cosh_pos _).le
      (sinh_nonneg_of_nonneg (mul_nonneg hr_pos.le x.2.1))) (sq_nonneg _)
    have ha2_le : a ^ 2 ≤ (a + b) ^ 2 := by nlinarith [sq_nonneg b]
    have hrel_sq : (lam * Real.exp ((1 - x.1) * r) * (a + b)) ^ 2 =
        (lam * ⟪h2ValL (u x₁), dirichletSineL2 j⟫ +
          r * ⟪h1ValL (ux x₁), dirichletSineL2 j⟫) ^ 2 := by
      dsimp only [lam, r, a, b, x₁]; rw [fourier_coeff_relation hsol hA1 x]
    have hcross : (lam * ⟪h2ValL (u x₁), dirichletSineL2 j⟫ +
          r * ⟪h1ValL (ux x₁), dirichletSineL2 j⟫) ^ 2 ≤
        2 * (lam ^ 2 * ⟪h2ValL (u x₁), dirichletSineL2 j⟫ ^ 2) +
          2 * (lam * ⟪h1ValL (ux x₁), dirichletSineL2 j⟫ ^ 2) := by
      have hsq : ∀ A B : ℝ, (A + B) ^ 2 ≤ 2 * A ^ 2 + 2 * B ^ 2 :=
        fun A B ↦ by nlinarith [sq_nonneg (A - B)]
      calc (lam * ⟪h2ValL (u x₁), dirichletSineL2 j⟫ +
              r * ⟪h1ValL (ux x₁), dirichletSineL2 j⟫) ^ 2
          ≤ 2 * (lam * ⟪h2ValL (u x₁), dirichletSineL2 j⟫) ^ 2 +
              2 * (r * ⟪h1ValL (ux x₁), dirichletSineL2 j⟫) ^ 2 := hsq _ _
        _ = 2 * (lam ^ 2 * ⟪h2ValL (u x₁), dirichletSineL2 j⟫ ^ 2) +
              2 * (lam * ⟪h1ValL (ux x₁), dirichletSineL2 j⟫ ^ 2) := by
            rw [mul_pow, mul_pow, hr2]
    have hlam_le : lam ≤ dirichletEigenvalue j := by
      dsimp only [lam]; rw [eigenFreq_def]; linarith [sq_nonneg k]
    have hlam2_le := pow_le_pow_left₀ hj.1.le hlam_le 2
    have hpoly_le : 2 * (lam ^ 2 * ⟪h2ValL (u x₁), dirichletSineL2 j⟫ ^ 2) +
          2 * (lam * ⟪h1ValL (ux x₁), dirichletSineL2 j⟫ ^ 2) ≤
        2 * (dirichletEigenvalue j ^ 2 *
            ⟪h2ValL (u x₁), dirichletSineL2 j⟫ ^ 2) +
          2 * (dirichletEigenvalue j *
            ⟪h1ValL (ux x₁), dirichletSineL2 j⟫ ^ 2) := by
      have hs1 : 0 ≤ ⟪h2ValL (u x₁), dirichletSineL2 j⟫ ^ 2 := sq_nonneg _
      have hs2 : 0 ≤ ⟪h1ValL (ux x₁), dirichletSineL2 j⟫ ^ 2 := sq_nonneg _
      nlinarith
    have hcancel : Real.exp (-2 * (1 - x.1) * r) * (Real.exp ((1 - x.1) * r)) ^ 2 = 1 := by
      rw [sq, ← Real.exp_add, ← Real.exp_add,
        show -2 * (1 - x.1) * r + ((1 - x.1) * r + (1 - x.1) * r) = 0 by ring, Real.exp_zero]
    calc lam ^ 2 * a ^ 2
        ≤ lam ^ 2 * (a + b) ^ 2 := mul_le_mul_of_nonneg_left ha2_le (sq_nonneg _)
      _ = Real.exp (-2 * (1 - x.1) * r) * (Real.exp ((1 - x.1) * r)) ^ 2 *
            (lam ^ 2 * (a + b) ^ 2) := by rw [hcancel, one_mul]
      _ = Real.exp (-2 * (1 - x.1) * r) * (lam * Real.exp ((1 - x.1) * r) * (a + b)) ^ 2 := by
          ring
      _ ≤ Real.exp (-2 * (1 - x.1) * r) * _ := by
          rw [hrel_sq]; exact mul_le_mul_of_nonneg_left (hcross.trans hpoly_le) (Real.exp_pos _).le
      _ ≤ γ ^ (-2 * (1 - x.1)) * _ := mul_le_mul_of_nonneg_right hexp_le hRHS_nn
  · exact mul_nonneg hw_nn hRHS_nn

/-- Sharp `x`-dependent high-frequency repair of `L311--318` + `\eqref{estQ}`: for `1 < γ`,
any `IsHelmholtzCauchySol k u0 0 u ux` with `u_x(1) ∈ H¹₀(0, 1)`, and every `x ∈ [0, 1]`,
`‖Q₁ u(x)‖² ≤ 4 γ^{-2(1-x)} (2 ‖u(1)‖²_{H²} + 2 ‖u_x(1)‖²_{H¹})`. -/
theorem norm_operatorQ1_sq_le_sharp {k γ : ℝ} (hγ : 1 < γ) {u0 : H1Unit}
    {u : C(Set.Icc (0 : ℝ) 1, H2Unit)} {ux : C(Set.Icc (0 : ℝ) 1, H1Unit)}
    (hsol : IsHelmholtzCauchySol k u0 0 u ux)
    (hux1 : ux ⟨1, right_mem_Icc.mpr zero_le_one⟩ ∈
      TauCeti.w1p0Submodule MeasureTheory.volume unitIntervalOpen 2)
    (x : Set.Icc (0 : ℝ) 1) :
    ‖operatorQ1 k γ (h2ValL (u x))‖ ^ 2 ≤
      4 * γ ^ (-2 * (1 - x.1)) *
        (2 * ‖u ⟨1, right_mem_Icc.mpr zero_le_one⟩‖ ^ 2 +
          2 * ‖ux ⟨1, right_mem_Icc.mpr zero_le_one⟩‖ ^ 2) := by
  let x₁ : Set.Icc (0 : ℝ) 1 := ⟨1, right_mem_Icc.mpr zero_le_one⟩
  have hw_nn : 0 ≤ γ ^ (-2 * (1 - x.1)) := Real.rpow_nonneg (zero_lt_one.trans hγ).le _
  have hsum_f := summable_operatorQ1_sq_of_h2_dirichlet k γ (hsol.dirichlet_y x)
  have hsum_u1 := (hasSum_norm_h2SecondDeriv_sq (hsol.dirichlet_y x₁)).mul_left (2 : ℝ)
  have hsum_ux1_base : HasSum (fun j : ℕ ↦
      dirichletEigenvalue j *
        ⟪h1ValL (ux x₁), dirichletSineL2 j⟫ ^ 2) (‖h1GradL (ux x₁)‖ ^ 2) := by
    have h := hasSum_norm_h01Grad_sq ⟨ux x₁, hux1⟩
    simpa only [h01ValL_apply, h1ValL_apply, h01GradL_apply, h1GradL_apply] using h
  have hsum_g := (hsum_u1.add (hsum_ux1_base.mul_left 2)).mul_left (γ ^ (-2 * (1 - x.1)))
  have htsum_le := hsum_f.tsum_le_tsum (operatorQ1_term_le_sharp hγ hsol x) hsum_g.summable
  rw [hsum_g.tsum_eq] at htsum_le
  have hu1_sq : ‖h2SecondDerivL (u x₁)‖ ^ 2 ≤ ‖u x₁‖ ^ 2 := by
    rw [norm_h2Unit_sq_eq (u x₁)]
    linarith [sq_nonneg ‖h2ValL (u x₁)‖, sq_nonneg ‖h1GradL (h2ToH1L (u x₁))‖]
  have hux1_sq : ‖h1GradL (ux x₁)‖ ^ 2 ≤ ‖ux x₁‖ ^ 2 := by
    rw [norm_h1Unit_sq_eq (ux x₁)]; linarith [sq_nonneg ‖h1ValL (ux x₁)‖]
  rw [norm_operatorQ1_sq_eq_tsum k γ (hsol.dirichlet_y x)]
  have hstep : 4 * (γ ^ (-2 * (1 - x.1)) *
        (2 * ‖h2SecondDerivL (u x₁)‖ ^ 2 + 2 * ‖h1GradL (ux x₁)‖ ^ 2)) ≤
      4 * γ ^ (-2 * (1 - x.1)) * (2 * ‖u x₁‖ ^ 2 + 2 * ‖ux x₁‖ ^ 2) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hw_nn) (by norm_num)
  exact (mul_le_mul_of_nonneg_left htsum_le (by norm_num)).trans hstep

/-- Counterexample at `k = 4`, `γ = exp 4`, `j = 0 ∈ A₃`, `x = 0` refuting `\eqref{Q2}`
(`L319--323`, `‖Q₂ u(x)‖² ≤ ‖Q₁ u(x)‖²`) under `1 < γ`, `0 < k ≤ log γ`, and
`IsHelmholtzCauchySol`. -/
theorem not_norm_operatorQ2_sq_le_norm_operatorQ1_sq :
    ¬ ∀ (k γ : ℝ) (u0 : H1Unit) (u : C(Set.Icc (0 : ℝ) 1, H2Unit))
        (ux : C(Set.Icc (0 : ℝ) 1, H1Unit)),
      1 < γ → 0 < k → k ≤ Real.log γ → IsHelmholtzCauchySol k u0 0 u ux →
      (∀ x ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun t ↦ h2ToH1L (u (proj01 t))) (ux (proj01 x)) (Set.Icc 0 1) x) →
      ∀ x : Set.Icc (0 : ℝ) 1,
        ‖operatorQ2 k (h2ValL (u x))‖ ^ 2 ≤ ‖operatorQ1 k γ (h2ValL (u x))‖ ^ 2 := by
  intro hforall
  have hA3 : (0 : ℕ) ∈ setA3 4 := mem_setA3_zero_of_four_le (le_refl 4)
  let u0 : H1Unit := (1 : ℝ) • h01InclL (dirichletSineH01 0)
  let u := singleModeA3U 4 0 1; let ux := singleModeA3Ux 4 0 1
  let x₀ : Set.Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  have hsol : IsHelmholtzCauchySol 4 u0 0 u ux := singleModeA3CauchySol hA3 1
  have hder_h1 := singleModeA3_hasDeriv_h1 4 0 1
  have hbound := hforall 4 (Real.exp 4) u0 u ux (Real.one_lt_exp_iff.mpr (by norm_num))
    (by norm_num) (by rw [Real.log_exp]) hsol hder_h1 x₀
  have hu0_val : h2ValL (u x₀) = dirichletSineL2 0 := by
    dsimp only [u, x₀]
    rw [singleModeA3U_apply, mul_zero, Real.cos_zero, mul_one, one_smul, h2ValL_dirichletSineH2]
  have hlam : eigenFreq 4 0 < 0 := (mem_setA3_iff 4 0).mp hA3
  have hnot : ¬ (0 < eigenFreq 4 0 ∧ (Real.log (Real.exp 4)) ^ 2 < eigenFreq 4 0) :=
    fun h ↦ absurd hlam (not_lt_of_gt h.1)
  have hQ1 : operatorQ1 4 (Real.exp 4) (h2ValL (u x₀)) = 0 := by
    rw [hu0_val, operatorQ1_dirichletSineL2]; simp only [hnot, ↓reduceIte, zero_smul]
  have hQ2 : ‖operatorQ2 4 (h2ValL (u x₀))‖ ^ 2 = 4 * (eigenFreq 4 0) ^ 2 := by
    rw [hu0_val, operatorQ2_dirichletSineL2]; simp only [hlam, ↓reduceIte]
    rw [norm_smul, Real.norm_eq_abs, norm_dirichletSineL2 0, mul_one, sq_abs]; ring
  rw [hQ1, norm_zero, zero_pow two_ne_zero, hQ2] at hbound
  have hpos : 0 < 4 * (eigenFreq 4 0) ^ 2 := mul_pos (by norm_num) (sq_pos_of_ne_zero hlam.ne)
  linarith

/-! ### Section 3 (`L686--690`) Lipschitz Stability of the Stabilized Scheme -/

private lemma linear_ode_bounds {y z : ℝ → ℝ} {c M : ℝ} (hM : 0 ≤ M) (hcM : c ≤ M ^ 2)
    (hy : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt y (z t) (Set.Icc 0 1) t)
    (hz : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt z (c * y t) (Set.Icc 0 1) t)
    (hz0 : z 0 = 0) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    y t ^ 2 ≤ Real.exp (2 * M * t) * y 0 ^ 2 ∧
      z t ^ 2 ≤ |c| * Real.exp (2 * M * t) * y 0 ^ 2 := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have hexp_ge : 1 ≤ Real.exp (2 * M * t) := Real.one_le_exp (by positivity [ht.1])
  rcases lt_trichotomy c 0 with hc_neg | hc_zero | hc_pos
  · have hE := isPreconnected_Icc.eq_of_hasDerivWithinAt_zero
      (f := fun s ↦ (-c) * (y s * y s) + z s * z s)
      (fun s hs ↦ ((((hy s hs).mul (hy s hs)).const_mul (-c)).add
        ((hz s hs).mul (hz s hs))).congr_deriv (by ring)) ht h0
    simp only [← sq, hz0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hE
    have hy2 : y t ^ 2 ≤ y 0 ^ 2 :=
      le_of_mul_le_mul_left (by linarith [sq_nonneg (z t)]) (neg_pos.mpr hc_neg)
    have hz2 : z t ^ 2 ≤ (-c) * y 0 ^ 2 := by
      linarith [mul_nonneg (neg_pos.mpr hc_neg).le (sq_nonneg (y t))]
    rw [abs_of_neg hc_neg]
    exact ⟨hy2.trans (le_mul_of_one_le_left (sq_nonneg _) hexp_ge),
      hz2.trans (by nlinarith [neg_pos.mpr hc_neg, sq_nonneg (y 0)])⟩
  · subst hc_zero
    have hz_eq : ∀ s ∈ Set.Icc (0 : ℝ) 1, z s = 0 := fun s hs ↦ by
      have h := isPreconnected_Icc.eq_of_hasDerivWithinAt_zero
        (fun τ hτ ↦ by simpa only [zero_mul] using hz τ hτ) hs h0
      rwa [hz0] at h
    have hy_eq : y t = y 0 := isPreconnected_Icc.eq_of_hasDerivWithinAt_zero
      (fun s hs ↦ by have h := hy s hs; rwa [hz_eq s hs] at h) ht h0
    rw [hy_eq, hz_eq t ht]
    exact ⟨le_mul_of_one_le_left (sq_nonneg _) hexp_ge, by simp⟩
  · let r : ℝ := Real.sqrt c
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hc_pos
    have hr2 : r ^ 2 = c := Real.sq_sqrt hc_pos.le
    have hrM : r ≤ M := Real.sqrt_le_iff.mpr ⟨hM, hcM⟩
    have hp := isPreconnected_Icc.eq_of_hasDerivWithinAt_zero (fun s hs ↦ by
      have hexp : HasDerivWithinAt (fun τ ↦ Real.exp (-(r * τ)))
          (-r * Real.exp (-(r * s))) (Set.Icc 0 1) s :=
        ((hasDerivAt_mul_const r s).neg.exp.congr_deriv (by dsimp; ring)).hasDerivWithinAt
      exact (hexp.mul (((hy s hs).const_mul r).add (hz s hs))).congr_deriv
        (by simp only [Pi.add_apply]; linear_combination -(Real.exp (-(r * s)) * y s * hr2))) ht h0
    have hm := isPreconnected_Icc.eq_of_hasDerivWithinAt_zero (fun s hs ↦ by
      have hexp : HasDerivWithinAt (fun τ ↦ Real.exp (r * τ)) (r * Real.exp (r * s))
          (Set.Icc 0 1) s :=
        ((hasDerivAt_mul_const r s).exp.congr_deriv (by ring)).hasDerivWithinAt
      exact (hexp.mul (((hy s hs).const_mul r).sub (hz s hs))).congr_deriv
        (by simp only [Pi.sub_apply]; linear_combination Real.exp (r * s) * y s * hr2)) ht h0
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, mul_zero, neg_zero, Real.exp_zero,
      hz0, add_zero, sub_zero, one_mul] at hp hm
    have hp' := congrArg (Real.exp (r * t) * ·) hp
    have hm' := congrArg (Real.exp (-(r * t)) * ·) hm
    simp only [← mul_assoc, ← Real.exp_add, add_neg_cancel, neg_add_cancel, Real.exp_zero,
      one_mul] at hp' hm'
    have hy_eq : y t = Real.cosh (r * t) * y 0 :=
      mul_left_cancel₀ hr_pos.ne' (by rw [Real.cosh_eq]; linarith)
    have hz_eq : z t = r * Real.sinh (r * t) * y 0 := by rw [Real.sinh_eq]; linarith
    have hexp_mono : Real.exp (r * t) ≤ Real.exp (M * t) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hrM ht.1)
    have hcosh_le : Real.cosh (r * t) ≤ Real.exp (M * t) :=
      (show Real.cosh (r * t) ≤ Real.exp (r * t) by
        rw [Real.cosh_eq]
        linarith [Real.exp_le_exp.mpr (show -(r * t) ≤ r * t by nlinarith [ht.1])]).trans
        hexp_mono
    have hsinh_le : Real.sinh (r * t) ≤ Real.exp (M * t) :=
      (show Real.sinh (r * t) ≤ Real.exp (r * t) by
        rw [Real.sinh_eq]; linarith [Real.exp_pos (-(r * t)), Real.exp_pos (r * t)]).trans
        hexp_mono
    have hexp2 : Real.exp (M * t) ^ 2 = Real.exp (2 * M * t) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hcsq : Real.cosh (r * t) ^ 2 ≤ Real.exp (2 * M * t) :=
      hexp2 ▸ pow_le_pow_left₀ (Real.cosh_pos _).le hcosh_le 2
    have hssq : Real.sinh (r * t) ^ 2 ≤ Real.exp (2 * M * t) :=
      hexp2 ▸ pow_le_pow_left₀ (sinh_nonneg_of_nonneg (mul_nonneg hr_pos.le ht.1)) hsinh_le 2
    refine ⟨?_, ?_⟩
    · rw [hy_eq, mul_pow]; exact mul_le_mul_of_nonneg_right hcsq (sq_nonneg _)
    · rw [hz_eq, mul_pow, mul_pow, hr2, abs_of_pos hc_pos, mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hssq (sq_nonneg _)) hc_pos.le

private lemma weakSolution_diff_ode_bounds {k γ : ℝ} {u0₁ u0₂ : H01Unit}
    {u₁ u₂ : C(Set.Icc (0 : ℝ) 1, H01Unit)} {ux₁ ux₂ : C(Set.Icc (0 : ℝ) 1, UnitIntervalL2)}
    {uxx₁ uxx₂ : Lp H1UnitDual 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))}
    (h1 : IsWeakSolution k γ (h01InclL u0₁) u₁ ux₁ uxx₁)
    (h2 : IsWeakSolution k γ (h01InclL u0₂) u₂ ux₂ uxx₂)
    (x : Set.Icc (0 : ℝ) 1) (j : ℕ) :
    let M : ℝ := max |k| |Real.log γ|
    ⟪h01ValL (u₁ x) - h01ValL (u₂ x), dirichletSineL2 j⟫ ^ 2 ≤
      Real.exp (2 * M * x.1) * ⟪h01ValL u0₁ - h01ValL u0₂, dirichletSineL2 j⟫ ^ 2 ∧
    ⟪ux₁ x - ux₂ x, dirichletSineL2 j⟫ ^ 2 ≤
      |weakSolution_ode_coeff_freq k γ j| * Real.exp (2 * M * x.1) *
        ⟪h01ValL u0₁ - h01ValL u0₂, dirichletSineL2 j⟫ ^ 2 := by
  let M : ℝ := max |k| |Real.log γ|
  have hM : 0 ≤ M := le_trans (abs_nonneg k) (le_max_left _ _)
  have hcM : weakSolution_ode_coeff_freq k γ j ≤ M ^ 2 := by
    rw [weakSolution_ode_coeff_freq_def, eigenFreq_def]
    split_ifs with hj
    · exact (by simpa [sq_abs] using hj.2 : dirichletEigenvalue j - k ^ 2 ≤ |Real.log γ| ^ 2).trans
        (pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) 2)
    · exact (by rw [sq_abs]; linarith [(dirichletEigenvalue_pos j).le] :
          -(dirichletEigenvalue j - k ^ 2) ≤ |k| ^ 2).trans
        (pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2)
  let y : ℝ → ℝ := fun t ↦
    ⟪h01ValL (u₁ (proj01 t)) - h01ValL (u₂ (proj01 t)), dirichletSineL2 j⟫
  let z : ℝ → ℝ := fun t ↦ ⟪ux₁ (proj01 t) - ux₂ (proj01 t), dirichletSineL2 j⟫
  have hy_eq : y = fun t ↦ ⟪h01ValL (u₁ (proj01 t)), dirichletSineL2 j⟫ -
      ⟪h01ValL (u₂ (proj01 t)), dirichletSineL2 j⟫ := funext fun _ ↦ inner_sub_left _ _ _
  have hz_eq : z = fun t ↦ ⟪ux₁ (proj01 t), dirichletSineL2 j⟫ -
      ⟪ux₂ (proj01 t), dirichletSineL2 j⟫ := funext fun _ ↦ inner_sub_left _ _ _
  have hy : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt y (z t) (Set.Icc 0 1) t := fun t ht ↦ by
    rw [hy_eq, hz_eq]
    exact (weakSolution_fourier_ode h1 j).1 t ht |>.sub ((weakSolution_fourier_ode h2 j).1 t ht)
  have hz : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt z (weakSolution_ode_coeff_freq k γ j * y t) (Set.Icc 0 1) t :=
    fun t ht ↦ by
      rw [hz_eq, hy_eq, mul_sub]
      exact (weakSolution_fourier_ode h1 j).2 t ht |>.sub ((weakSolution_fourier_ode h2 j).2 t ht)
  have hz0 : z 0 = 0 := by
    dsimp only [z]
    rw [proj01_of_mem (left_mem_Icc.mpr zero_le_one), h1.init_deriv, h2.init_deriv, sub_self,
      inner_zero_left]
  have hy0 : y 0 = ⟪h01ValL u0₁ - h01ValL u0₂, dirichletSineL2 j⟫ := by
    dsimp only [y]
    rw [proj01_of_mem (left_mem_Icc.mpr zero_le_one), ← h1ValL_h01InclL, ← h1ValL_h01InclL,
      h1.init_val, h2.init_val, h1ValL_h01InclL, h1ValL_h01InclL]
  simpa only [y, z, proj01_of_mem x.2, hy0] using linear_ode_bounds hM hcM hy hz hz0 x.2

private lemma hasSum_inner_dirichletSineL2_sq (v : UnitIntervalL2) :
    HasSum (fun j : ℕ ↦ ⟪v, dirichletSineL2 j⟫ ^ 2) (‖v‖ ^ 2) := by
  have h := dirichletSineBasis.hasSum_inner_mul_inner v v
  rw [real_inner_self_eq_norm_sq] at h
  exact h.congr_fun fun j ↦ by
    rw [dirichletSineBasis_apply, real_inner_comm (dirichletSineL2 j) v, sq]

private lemma exp_max_le_rpow_mul_exp {k γ ρ : ℝ} (hγ : 1 ≤ γ) (hkρ : |k| < ρ)
    (x : Set.Icc (0 : ℝ) 1) :
    Real.exp (2 * max |k| |Real.log γ| * x.1) ≤ γ ^ (2 * x.1) * Real.exp (2 * ρ * x.1) := by
  have hlog_nn : 0 ≤ Real.log γ := Real.log_nonneg hγ
  have hρ_pos : 0 < ρ := lt_of_le_of_lt (abs_nonneg k) hkρ
  rw [Real.rpow_def_of_pos (lt_of_lt_of_le zero_lt_one hγ), ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hmax : max |k| |Real.log γ| ≤ Real.log γ + ρ := by
    rw [abs_of_nonneg hlog_nn]; exact max_le (by linarith) (by linarith)
  linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax zero_le_two) x.2.1]

/-- Unconditional `L²` Lipschitz stability of `IsWeakSolution` with respect to initial data
(Section 3, `L686--690`, independent of `Q`). -/
theorem weakSolution_lipschitz_l2 {k γ : ℝ} {u0₁ u0₂ : H01Unit}
    {u₁ u₂ : C(Set.Icc (0 : ℝ) 1, H01Unit)} {ux₁ ux₂ : C(Set.Icc (0 : ℝ) 1, UnitIntervalL2)}
    {uxx₁ uxx₂ : Lp H1UnitDual 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))}
    (h1 : IsWeakSolution k γ (h01InclL u0₁) u₁ ux₁ uxx₁)
    (h2 : IsWeakSolution k γ (h01InclL u0₂) u₂ ux₂ uxx₂)
    (x : Set.Icc (0 : ℝ) 1) :
    ‖h01ValL (u₁ x) - h01ValL (u₂ x)‖ ≤
      Real.exp (max |k| |Real.log γ| * x.1) * ‖h01ValL u0₁ - h01ValL u0₂‖ := by
  let M : ℝ := max |k| |Real.log γ|
  have hsL := hasSum_inner_dirichletSineL2_sq (h01ValL (u₁ x) - h01ValL (u₂ x))
  have hsR := (hasSum_inner_dirichletSineL2_sq (h01ValL u0₁ - h01ValL u0₂)).mul_left
    (Real.exp (2 * M * x.1))
  have hsq : ‖h01ValL (u₁ x) - h01ValL (u₂ x)‖ ^ 2 ≤
      (Real.exp (M * x.1) * ‖h01ValL u0₁ - h01ValL u0₂‖) ^ 2 := by
    rw [mul_pow, sq (Real.exp (M * x.1)), ← Real.exp_add, show M * x.1 + M * x.1 = 2 * M * x.1
      by ring, ← hsL.tsum_eq, ← hsR.tsum_eq]
    exact hsL.summable.tsum_le_tsum (fun j ↦ (weakSolution_diff_ode_bounds h1 h2 x j).1)
      hsR.summable
  exact le_of_sq_le_sq hsq (by positivity)

/-- `L²` Lipschitz stability estimate of Section 3 (`L686`) for any `1 ≤ γ` and `|k| < ρ`. -/
theorem weakSolution_lipschitz_l2_v2 {k γ ρ : ℝ} (hγ : 1 ≤ γ) (hkρ : |k| < ρ)
    {u0ε v0ε : H01Unit} {uε vε : C(Set.Icc (0 : ℝ) 1, H01Unit)}
    {uεx vεx : C(Set.Icc (0 : ℝ) 1, UnitIntervalL2)}
    {uεxx vεxx : Lp H1UnitDual 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))}
    (hu : IsWeakSolution k γ (h01InclL u0ε) uε uεx uεxx)
    (hv : IsWeakSolution k γ (h01InclL v0ε) vε vεx vεxx)
    (x : Set.Icc (0 : ℝ) 1) :
    ‖h01ValL (uε x) - h01ValL (vε x)‖ ^ 2 ≤
      ((ρ ^ 2 * ‖h01ValL u0ε - h01ValL v0ε‖ ^ 2 + ‖h01GradL u0ε - h01GradL v0ε‖ ^ 2) /
          (ρ ^ 2 - k ^ 2) + ‖h01ValL u0ε - h01ValL v0ε‖ ^ 2) *
        γ ^ (2 * x.1) * Real.exp (2 * ρ * x.1) := by
  have hρk : 0 < ρ ^ 2 - k ^ 2 := by
    have hsq := pow_lt_pow_left₀ hkρ (abs_nonneg k) two_ne_zero; rw [sq_abs] at hsq; linarith
  have hsq : ‖h01ValL (uε x) - h01ValL (vε x)‖ ^ 2 ≤
      Real.exp (2 * max |k| |Real.log γ| * x.1) * ‖h01ValL u0ε - h01ValL v0ε‖ ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (weakSolution_lipschitz_l2 hu hv x) 2
    rwa [mul_pow, sq (Real.exp _), ← Real.exp_add,
      show max |k| |Real.log γ| * x.1 + max |k| |Real.log γ| * x.1 =
        2 * max |k| |Real.log γ| * x.1 by ring] at h
  have hγ_pos : 0 < γ := lt_of_lt_of_le zero_lt_one hγ
  have hcoef : ‖h01ValL u0ε - h01ValL v0ε‖ ^ 2 ≤
      (ρ ^ 2 * ‖h01ValL u0ε - h01ValL v0ε‖ ^ 2 + ‖h01GradL u0ε - h01GradL v0ε‖ ^ 2) /
        (ρ ^ 2 - k ^ 2) + ‖h01ValL u0ε - h01ValL v0ε‖ ^ 2 := by
    linarith [show 0 ≤ (ρ ^ 2 * ‖h01ValL u0ε - h01ValL v0ε‖ ^ 2 +
      ‖h01GradL u0ε - h01GradL v0ε‖ ^ 2) / (ρ ^ 2 - k ^ 2) by positivity]
  calc ‖h01ValL (uε x) - h01ValL (vε x)‖ ^ 2
      ≤ Real.exp (2 * max |k| |Real.log γ| * x.1) * ‖h01ValL u0ε - h01ValL v0ε‖ ^ 2 := hsq
    _ ≤ (γ ^ (2 * x.1) * Real.exp (2 * ρ * x.1)) * ‖h01ValL u0ε - h01ValL v0ε‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (exp_max_le_rpow_mul_exp hγ hkρ x) (sq_nonneg _)
    _ = ‖h01ValL u0ε - h01ValL v0ε‖ ^ 2 * (γ ^ (2 * x.1) * Real.exp (2 * ρ * x.1)) := mul_comm _ _
    _ ≤ _ * (γ ^ (2 * x.1) * Real.exp (2 * ρ * x.1)) :=
        mul_le_mul_of_nonneg_right hcoef (by positivity)
    _ = _ := by ring

/-- `y`-gradient Lipschitz stability estimate of Section 3 (`L687`) for `1 ≤ γ`, `|k| < ρ`. -/
theorem weakSolution_lipschitz_grad_y {k γ ρ : ℝ} (hγ : 1 ≤ γ) (hkρ : |k| < ρ)
    {u0ε v0ε : H01Unit} {uε vε : C(Set.Icc (0 : ℝ) 1, H01Unit)}
    {uεx vεx : C(Set.Icc (0 : ℝ) 1, UnitIntervalL2)}
    {uεxx vεxx : Lp H1UnitDual 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))}
    (hu : IsWeakSolution k γ (h01InclL u0ε) uε uεx uεxx)
    (hv : IsWeakSolution k γ (h01InclL v0ε) vε vεx vεxx)
    (x : Set.Icc (0 : ℝ) 1) :
    ‖h01GradL (uε x) - h01GradL (vε x)‖ ^ 2 ≤
      (ρ ^ 2 * ‖h01ValL u0ε - h01ValL v0ε‖ ^ 2 + ‖h01GradL u0ε - h01GradL v0ε‖ ^ 2 +
          (ρ ^ 2 - k ^ 2) * ‖h01ValL u0ε - h01ValL v0ε‖ ^ 2) *
        γ ^ (2 * x.1) * Real.exp (2 * ρ * x.1) := by
  let M : ℝ := max |k| |Real.log γ|
  have hρk : 0 < ρ ^ 2 - k ^ 2 := by
    have hsq := pow_lt_pow_left₀ hkρ (abs_nonneg k) two_ne_zero; rw [sq_abs] at hsq; linarith
  have hsL : HasSum (fun j : ℕ ↦
      dirichletEigenvalue j * ⟪h01ValL (uε x) - h01ValL (vε x), dirichletSineL2 j⟫ ^ 2)
      (‖h01GradL (uε x) - h01GradL (vε x)‖ ^ 2) := by
    simpa only [map_sub] using hasSum_norm_h01Grad_sq (uε x - vε x)
  have hsR := (by simpa only [map_sub] using hasSum_norm_h01Grad_sq (u0ε - v0ε) :
    HasSum (fun j : ℕ ↦ dirichletEigenvalue j *
      ⟪h01ValL u0ε - h01ValL v0ε, dirichletSineL2 j⟫ ^ 2)
      (‖h01GradL u0ε - h01GradL v0ε‖ ^ 2)).mul_left (Real.exp (2 * M * x.1))
  have hgrad_le : ‖h01GradL (uε x) - h01GradL (vε x)‖ ^ 2 ≤
      Real.exp (2 * M * x.1) * ‖h01GradL u0ε - h01GradL v0ε‖ ^ 2 := by
    rw [← hsL.tsum_eq, ← hsR.tsum_eq]
    refine hsL.summable.tsum_le_tsum (fun j ↦ ?_) hsR.summable
    linarith [mul_le_mul_of_nonneg_left (weakSolution_diff_ode_bounds hu hv x j).1
      (dirichletEigenvalue_pos j).le]
  have hγ_pos : 0 < γ := lt_of_lt_of_le zero_lt_one hγ
  have hcoef : ‖h01GradL u0ε - h01GradL v0ε‖ ^ 2 ≤
      ρ ^ 2 * ‖h01ValL u0ε - h01ValL v0ε‖ ^ 2 + ‖h01GradL u0ε - h01GradL v0ε‖ ^ 2 +
        (ρ ^ 2 - k ^ 2) * ‖h01ValL u0ε - h01ValL v0ε‖ ^ 2 := by
    nlinarith [sq_nonneg ρ, sq_nonneg ‖h01ValL u0ε - h01ValL v0ε‖]
  calc ‖h01GradL (uε x) - h01GradL (vε x)‖ ^ 2
      ≤ Real.exp (2 * M * x.1) * ‖h01GradL u0ε - h01GradL v0ε‖ ^ 2 := hgrad_le
    _ ≤ (γ ^ (2 * x.1) * Real.exp (2 * ρ * x.1)) * ‖h01GradL u0ε - h01GradL v0ε‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (exp_max_le_rpow_mul_exp hγ hkρ x) (sq_nonneg _)
    _ = ‖h01GradL u0ε - h01GradL v0ε‖ ^ 2 * (γ ^ (2 * x.1) * Real.exp (2 * ρ * x.1)) :=
        mul_comm _ _
    _ ≤ _ * (γ ^ (2 * x.1) * Real.exp (2 * ρ * x.1)) :=
        mul_le_mul_of_nonneg_right hcoef (by positivity)
    _ = _ := by ring

/-- `x`-derivative Lipschitz stability estimate of Section 3 (`L688--689`) for `1 ≤ γ`,
`|k| < ρ`. -/
theorem weakSolution_lipschitz_deriv_x {k γ ρ : ℝ} (hγ : 1 ≤ γ) (hkρ : |k| < ρ)
    {u0ε v0ε : H01Unit} {uε vε : C(Set.Icc (0 : ℝ) 1, H01Unit)}
    {uεx vεx : C(Set.Icc (0 : ℝ) 1, UnitIntervalL2)}
    {uεxx vεxx : Lp H1UnitDual 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))}
    (hu : IsWeakSolution k γ (h01InclL u0ε) uε uεx uεxx)
    (hv : IsWeakSolution k γ (h01InclL v0ε) vε vεx vεxx)
    (x : Set.Icc (0 : ℝ) 1) :
    ‖uεx x - vεx x‖ ^ 2 ≤
      (ρ ^ 2 * ‖h01ValL u0ε - h01ValL v0ε‖ ^ 2 + ‖h01GradL u0ε - h01GradL v0ε‖ ^ 2 +
          (ρ ^ 2 - k ^ 2) * ‖h01ValL u0ε - h01ValL v0ε‖ ^ 2) *
        γ ^ (2 * x.1) * Real.exp (2 * ρ * x.1) *
        (Real.exp (ρ * x.1) + ρ / (ρ ^ 2 - k ^ 2)) ^ 2 := by
  let M : ℝ := max |k| |Real.log γ|
  have hρ_pos : 0 < ρ := lt_of_le_of_lt (abs_nonneg k) hkρ
  have hρk : 0 < ρ ^ 2 - k ^ 2 := by
    have hsq := pow_lt_pow_left₀ hkρ (abs_nonneg k) two_ne_zero; rw [sq_abs] at hsq; linarith
  have hsL := hasSum_inner_dirichletSineL2_sq (uεx x - vεx x)
  have hsGrad : HasSum (fun j : ℕ ↦
      dirichletEigenvalue j * ⟪h01ValL u0ε - h01ValL v0ε, dirichletSineL2 j⟫ ^ 2)
      (‖h01GradL u0ε - h01GradL v0ε‖ ^ 2) := by
    simpa only [map_sub] using hasSum_norm_h01Grad_sq (u0ε - v0ε)
  have hsR := (((hasSum_inner_dirichletSineL2_sq (h01ValL u0ε - h01ValL v0ε)).mul_left
    (ρ ^ 2)).add hsGrad).mul_left (Real.exp (2 * M * x.1))
  have hux_le : ‖uεx x - vεx x‖ ^ 2 ≤
      Real.exp (2 * M * x.1) *
        (ρ ^ 2 * ‖h01ValL u0ε - h01ValL v0ε‖ ^ 2 + ‖h01GradL u0ε - h01GradL v0ε‖ ^ 2) := by
    rw [← hsL.tsum_eq, ← hsR.tsum_eq]
    refine hsL.summable.tsum_le_tsum (fun j ↦ ?_) hsR.summable
    have hcoeff_abs : |weakSolution_ode_coeff_freq k γ j| ≤ ρ ^ 2 + dirichletEigenvalue j := by
      rw [weakSolution_ode_coeff_freq_def, eigenFreq_def]
      split_ifs
      · rw [abs_le]
        constructor <;> linarith [(dirichletEigenvalue_pos j).le, sq_nonneg k, sq_nonneg ρ]
      · rw [abs_neg, abs_le]
        constructor <;> linarith [(dirichletEigenvalue_pos j).le, sq_nonneg k, sq_nonneg ρ]
    have hb := (weakSolution_diff_ode_bounds hu hv x j).2
    have hmul := mul_le_mul_of_nonneg_right hcoeff_abs
      (mul_nonneg (Real.exp_pos (2 * M * x.1)).le
        (sq_nonneg ⟪h01ValL u0ε - h01ValL v0ε, dirichletSineL2 j⟫))
    linarith
  have hγ_pos : 0 < γ := lt_of_lt_of_le zero_lt_one hγ
  have hcoef : ρ ^ 2 * ‖h01ValL u0ε - h01ValL v0ε‖ ^ 2 + ‖h01GradL u0ε - h01GradL v0ε‖ ^ 2 ≤
      ρ ^ 2 * ‖h01ValL u0ε - h01ValL v0ε‖ ^ 2 + ‖h01GradL u0ε - h01GradL v0ε‖ ^ 2 +
        (ρ ^ 2 - k ^ 2) * ‖h01ValL u0ε - h01ValL v0ε‖ ^ 2 := by
    nlinarith [sq_nonneg ‖h01ValL u0ε - h01ValL v0ε‖]
  have hfac_ge : 1 ≤ (Real.exp (ρ * x.1) + ρ / (ρ ^ 2 - k ^ 2)) ^ 2 := by
    have h1 : 1 ≤ Real.exp (ρ * x.1) := Real.one_le_exp (mul_nonneg hρ_pos.le x.2.1)
    have h2 : 0 ≤ ρ / (ρ ^ 2 - k ^ 2) := by positivity
    nlinarith
  calc ‖uεx x - vεx x‖ ^ 2
      ≤ Real.exp (2 * M * x.1) *
          (ρ ^ 2 * ‖h01ValL u0ε - h01ValL v0ε‖ ^ 2 + ‖h01GradL u0ε - h01GradL v0ε‖ ^ 2) := hux_le
    _ ≤ (γ ^ (2 * x.1) * Real.exp (2 * ρ * x.1)) *
          (ρ ^ 2 * ‖h01ValL u0ε - h01ValL v0ε‖ ^ 2 + ‖h01GradL u0ε - h01GradL v0ε‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (exp_max_le_rpow_mul_exp hγ hkρ x) (by positivity)
    _ = (ρ ^ 2 * ‖h01ValL u0ε - h01ValL v0ε‖ ^ 2 + ‖h01GradL u0ε - h01GradL v0ε‖ ^ 2) *
          (γ ^ (2 * x.1) * Real.exp (2 * ρ * x.1)) := mul_comm _ _
    _ ≤ _ * (γ ^ (2 * x.1) * Real.exp (2 * ρ * x.1)) :=
        mul_le_mul_of_nonneg_right hcoef (by positivity)
    _ ≤ _ * (γ ^ (2 * x.1) * Real.exp (2 * ρ * x.1)) *
          (Real.exp (ρ * x.1) + ρ / (ρ ^ 2 - k ^ 2)) ^ 2 :=
        le_mul_of_one_le_right (by positivity) hfac_ge
    _ = _ := by ring

end Papers.arxiv_2206_11323
