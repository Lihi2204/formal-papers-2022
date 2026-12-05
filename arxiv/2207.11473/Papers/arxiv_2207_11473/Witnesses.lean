module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gwo Dong Lin, Jordan M. Stoyanov, "New
   Characterizations of the Gamma Distribution via Independence of Two Statistics by Using
   Anosov's Theorem", arXiv:2207.11473, https://arxiv.org/abs/2207.11473v1. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Star.Real
public import Papers.arxiv_2207_11473.MainCharacterization

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Concrete Joint-Hypothesis Non-Vacuity Witnesses

This module provides unconditional, non-degenerate joint-hypothesis non-vacuity witnesses for all
main theorems, ramifications, ODE specializations, corollaries, and two-sample results of Gwo Dong
Lin and Jordan M. Stoyanov, *New Characterizations of the Gamma Distribution via Independence of
Two Statistics by Using Anosov's Theorem* (`arXiv:2207.11473`).

## Main declarations

* `Papers.arxiv_2207_11473.anosov_and_theoremA_joint_witness`: concrete `n = 3` standard Gaussian
  witness jointly satisfying all hypotheses and conclusions of `anosov_theorem` and `theorem_A`.
* `Papers.arxiv_2207_11473.theoremB_and_remark3_joint_witness`: concrete `n = 3` Gamma `(2, 3)`
  and Dirac witness jointly satisfying all hypotheses and conclusions of `theorem_B`,
  `remark3_ode_of_contDiffOn`, and `remark3_isGammaDensityOnIoi_of_ode`.
* `Papers.arxiv_2207_11473.corollaries_all_joint_witness`: concrete non-degenerate parameter
  satisfaction and independence conclusions for Corollaries 2, 3, 4, 6, 7 (`n = 3`) and the Section
  6 two-sample characterizations `corollary1_fin_two_without_smoothness` and
  `corollary5_fin_two_without_smoothness` (`n = 2`).
-/

public section

noncomputable section

namespace Papers.arxiv_2207_11473

open MeasureTheory ProbabilityTheory Real Set Filter TauCeti TauCeti.Probability
open scoped Topology ENNReal NNReal BigOperators Matrix

private lemma setIntegral_one_pi_Icc {a b : ℝ} (hab : a < b) :
    0 < ∫ _ : Fin 1 → ℝ in Set.pi Set.univ (fun _ : Fin 1 ↦ Icc a b), (1 : ℝ) := by
  rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, volume_pi_pi]
  simp only [Fin.prod_univ_one, Real.volume_Icc, ENNReal.toReal_ofReal (sub_pos.mpr hab).le]
  exact sub_pos.mpr hab

private lemma anosovTorus_three_eq :
    anosovTorus 3 = Set.pi Set.univ (fun _ : Fin 1 ↦ Icc 0 (2 * Real.pi)) := by
  ext φ
  simp only [anosovTorus_def, Set.mem_ofPred_eq, Set.mem_univ_pi]
  refine ⟨fun ⟨_, h2⟩ j ↦ by fin_cases j; exact h2 _ rfl, fun h ↦ ⟨fun j hj ↦ ?_, fun j _ ↦ h j⟩⟩
  fin_cases j
  exact absurd hj (by decide)

private lemma studentizedDomain_three_eq :
    studentizedDomain 3 = Set.pi Set.univ (fun _ : Fin 1 ↦ Icc (-1 : ℝ) (-1 / 2)) := by
  ext t
  simp only [studentizedDomain_def, Set.mem_ofPred_eq, Set.mem_univ_pi]
  refine ⟨fun h idx ↦ ?_, fun h idx ↦ ?_⟩ <;> fin_cases idx <;>
    have h0 := h ⟨0, by decide⟩ <;> simp only [ite_true, Set.mem_Icc] at h0 ⊢ <;>
    norm_num at h0 ⊢ <;> exact h0

private lemma gaussianPDFReal_std_prod_three (x s : ℝ) :
    let f := ProbabilityTheory.gaussianPDFReal 0 1
    f (x + s) * f (x - s) * f x =
      (2 * Real.pi) ^ (3 / 2 : ℝ) * (f x) ^ 3 * (f s * f (-s) * f 0) := by
  intro f
  simp only [f, ProbabilityTheory.gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  have hpi : 0 < 2 * Real.pi := by positivity
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr hpi
  have hc_eq : (2 * Real.pi) ^ (3 / 2 : ℝ) = (Real.sqrt (2 * Real.pi)) ^ 3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((2 * Real.pi) ^ (1 / 2 : ℝ)) 3,
      ← Real.rpow_mul hpi.le]
    norm_num
  have hexp :
      Real.exp (-(x + s) ^ 2 / 2) * Real.exp (-(x - s) ^ 2 / 2) * Real.exp (-x ^ 2 / 2) =
        (Real.exp (-x ^ 2 / 2)) ^ 3 *
          (Real.exp (-s ^ 2 / 2) * Real.exp (-(-s) ^ 2 / 2) * Real.exp (-0 ^ 2 / 2)) := by
    simp only [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  calc ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x + s) ^ 2 / 2)) *
        ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x - s) ^ 2 / 2)) *
        ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2))
      = (Real.sqrt (2 * Real.pi))⁻¹ ^ 3 *
          ((Real.exp (-x ^ 2 / 2)) ^ 3 *
            (Real.exp (-s ^ 2 / 2) * Real.exp (-(-s) ^ 2 / 2) * Real.exp (-0 ^ 2 / 2))) := by
        rw [← hexp]; ring
    _ = (2 * Real.pi) ^ (3 / 2 : ℝ) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)) ^ 3 *
          (((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-s ^ 2 / 2)) *
            ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(-s) ^ 2 / 2)) *
            ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-0 ^ 2 / 2))) := by
        rw [hc_eq]; field_simp [hsqrt_pos.ne']

/-- Unconditional, non-degenerate joint-hypothesis witness for `anosov_theorem` and `theorem_A` at
`n = 3` using the standard Gaussian distribution `gaussianReal 0 1`, constant weight `T = 1`,
and contrast vector `σ = (1, -1, 0)`. -/
theorem anosov_and_theoremA_joint_witness :
    let F : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
    let f : ℝ → ℝ := ProbabilityTheory.gaussianPDFReal 0 1
    let T : (Fin 1 → ℝ) → ℝ := fun _ ↦ 1
    let σ : Fin 3 → (Fin 1 → ℝ) → ℝ := ![fun _ ↦ 1, fun _ ↦ -1, fun _ ↦ 0]
    let c : ℝ := (2 * Real.pi) ^ (3 / 2 : ℝ)
    HasPosContDensityOnUniv F f ∧
      (ContinuousOn T (anosovTorus 3) ∧ (∀ φ ∈ anosovTorus 3, 0 ≤ T φ) ∧
        0 < ∫ φ in anosovTorus 3, T φ) ∧
      (ContinuousOn T (studentizedDomain 3) ∧ (∀ t ∈ studentizedDomain 3, 0 ≤ T t) ∧
        0 < ∫ t in studentizedDomain 3, T t) ∧
      ((∀ j, ContinuousOn (σ j) (anosovTorus 3)) ∧ (∀ φ ∈ anosovTorus 3, ∑ j, σ j φ = 0) ∧
        (∀ φ ∈ anosovTorus 3, 0 < ∑ j, (σ j φ) ^ 2)) ∧
      ((∀ j, ContinuousOn (σ j) (studentizedDomain 3)) ∧
        (∀ t ∈ studentizedDomain 3, ∑ j, σ j t = 0) ∧
        (∀ t ∈ studentizedDomain 3, 0 < ∑ j, (σ j t) ^ 2)) ∧
      0 < c ∧
      (∀ x : ℝ, ∀ s : ℝ, 0 ≤ s →
        ∫ φ in anosovTorus 3, (∏ j, f (x + s * σ j φ)) * T φ =
          c * (f x) ^ 3 * ∫ φ in anosovTorus 3, (∏ j, f (s * σ j φ)) * T φ) ∧
      (∀ x : ℝ, ∀ s : ℝ, 0 ≤ s →
        ∫ t in studentizedDomain 3, (∏ j, f (x + s * σ j t)) * T t =
          c * (f x) ^ 3 * ∫ t in studentizedDomain 3, (∏ j, f (s * σ j t)) * T t) ∧
      IsNormalDensity f := by
  intro F f T σ c
  have hF : HasPosContDensityOnUniv F f := hasPosContDensityOnUniv_gaussianReal 0 one_ne_zero
  have hT_torus : ContinuousOn T (anosovTorus 3) ∧ (∀ φ ∈ anosovTorus 3, 0 ≤ T φ) ∧
      0 < ∫ φ in anosovTorus 3, T φ :=
    ⟨continuousOn_const, fun _ _ ↦ zero_le_one,
      anosovTorus_three_eq ▸ setIntegral_one_pi_Icc (by positivity)⟩
  have hT_stud : ContinuousOn T (studentizedDomain 3) ∧ (∀ t ∈ studentizedDomain 3, 0 ≤ T t) ∧
      0 < ∫ t in studentizedDomain 3, T t :=
    ⟨continuousOn_const, fun _ _ ↦ zero_le_one,
      studentizedDomain_three_eq ▸ setIntegral_one_pi_Icc (by norm_num)⟩
  have hσ_torus : (∀ j, ContinuousOn (σ j) (anosovTorus 3)) ∧
      (∀ φ ∈ anosovTorus 3, ∑ j, σ j φ = 0) ∧
      (∀ φ ∈ anosovTorus 3, 0 < ∑ j, (σ j φ) ^ 2) :=
    ⟨fun j ↦ by fin_cases j <;> exact continuousOn_const,
      fun φ _ ↦ by simp [σ, Fin.sum_univ_three],
      fun φ _ ↦ by simp [σ, Fin.sum_univ_three]⟩
  have hσ_stud : (∀ j, ContinuousOn (σ j) (studentizedDomain 3)) ∧
      (∀ t ∈ studentizedDomain 3, ∑ j, σ j t = 0) ∧
      (∀ t ∈ studentizedDomain 3, 0 < ∑ j, (σ j t) ^ 2) :=
    ⟨fun j ↦ by fin_cases j <;> exact continuousOn_const,
      fun t _ ↦ by simp [σ, Fin.sum_univ_three],
      fun t _ ↦ by simp [σ, Fin.sum_univ_three]⟩
  have hc : 0 < c := Real.rpow_pos_of_pos (by positivity) _
  have hprod_eval : ∀ (y s : ℝ) (u : Fin 1 → ℝ),
      (∏ j, f (y + s * σ j u)) * T u = f (y + s) * f (y - s) * f y := fun y s u ↦ by
    simp only [T, mul_one, Fin.prod_univ_three, σ, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring_nf
  have heq_domain : ∀ D : Set (Fin 1 → ℝ), ∀ x s : ℝ, 0 ≤ s →
      ∫ u in D, (∏ j, f (x + s * σ j u)) * T u =
        c * (f x) ^ 3 * ∫ u in D, (∏ j, f (s * σ j u)) * T u := fun D x s _ ↦ by
    simp_rw [hprod_eval x s, show ∀ u : Fin 1 → ℝ, (∏ j, f (s * σ j u)) * T u =
      (∏ j, f (0 + s * σ j u)) * T u from fun u ↦ by simp, hprod_eval 0 s, zero_add, zero_sub]
    rw [setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul,
      gaussianPDFReal_std_prod_three x s]
    ring
  have heq_torus := heq_domain (anosovTorus 3)
  have heq_stud := heq_domain (studentizedDomain 3)
  have hnorm : IsNormalDensity f := anosov_theorem (by decide : 3 ≤ 3) hF hT_torus.1 hT_torus.2.1
    hT_torus.2.2 hσ_torus.1 hσ_torus.2.1 hσ_torus.2.2 hc heq_torus
  exact ⟨hF, hT_torus, hT_stud, hσ_torus, hσ_stud, hc, heq_torus, heq_stud, hnorm⟩

private lemma gammaDensity_two_three_of_pos {x : ℝ} (hx : 0 < x) :
    gammaDensity 2 3 x = (1 / (Real.Gamma 2 * (3 : ℝ) ^ 2)) * x * Real.exp (-x / 3) := by
  rw [gammaDensity_of_pos hx, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
    show (3 : ℝ) ^ (2 : ℝ) = (3 : ℝ) ^ 2 by norm_num]

private lemma gammaDensity_two_three_prod_three {x u₁ u₂ u₃ : ℝ} (hx : 0 < x)
    (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) (hu₃ : 0 < u₃) (hsum : u₁ + u₂ + u₃ = 3) :
    let f := gammaDensity 2 3
    f (x * u₁) * f (x * u₂) * f (x * u₃) =
      (f 1)⁻¹ ^ 3 * (f x) ^ 3 * (f u₁ * f u₂ * f u₃) := by
  intro f
  dsimp only [f]
  rw [gammaDensity_two_three_of_pos (mul_pos hx hu₁),
    gammaDensity_two_three_of_pos (mul_pos hx hu₂),
    gammaDensity_two_three_of_pos (mul_pos hx hu₃),
    gammaDensity_two_three_of_pos zero_lt_one, gammaDensity_two_three_of_pos hx,
    gammaDensity_two_three_of_pos hu₁, gammaDensity_two_three_of_pos hu₂,
    gammaDensity_two_three_of_pos hu₃]
  set C : ℝ := 1 / (Real.Gamma 2 * (3 : ℝ) ^ 2)
  have hC_ne : C ≠ 0 := by
    have hG : 0 < Real.Gamma 2 := Real.Gamma_pos_of_pos zero_lt_two
    positivity
  have hexp :
      Real.exp (-(x * u₁) / 3) * Real.exp (-(x * u₂) / 3) * Real.exp (-(x * u₃) / 3) =
        (Real.exp (-1 / 3))⁻¹ ^ 3 * (Real.exp (-x / 3)) ^ 3 *
          (Real.exp (-u₁ / 3) * Real.exp (-u₂ / 3) * Real.exp (-u₃ / 3)) := by
    simp only [← Real.exp_neg, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    calc -(x * u₁) / 3 + -(x * u₂) / 3 + -(x * u₃) / 3
        = -x * (u₁ + u₂ + u₃) / 3 := by ring
      _ = -x * 3 / 3 := by rw [hsum]
      _ = 3 * -(-1 / 3) + 3 * (-x / 3) + (-u₁ / 3 + -u₂ / 3 + -u₃ / 3) := by linarith
  calc (C * (x * u₁) * Real.exp (-(x * u₁) / 3)) *
        (C * (x * u₂) * Real.exp (-(x * u₂) / 3)) *
        (C * (x * u₃) * Real.exp (-(x * u₃) / 3))
      = C ^ 3 * x ^ 3 * u₁ * u₂ * u₃ *
          ((Real.exp (-1 / 3))⁻¹ ^ 3 * (Real.exp (-x / 3)) ^ 3 *
            (Real.exp (-u₁ / 3) * Real.exp (-u₂ / 3) * Real.exp (-u₃ / 3))) := by
        rw [← hexp]; ring
    _ = (C * 1 * Real.exp (-1 / 3))⁻¹ ^ 3 * (C * x * Real.exp (-x / 3)) ^ 3 *
          ((C * u₁ * Real.exp (-u₁ / 3)) * (C * u₂ * Real.exp (-u₂ / 3)) *
            (C * u₃ * Real.exp (-u₃ / 3))) := by
        field_simp [hC_ne]

/-- Unconditional, non-degenerate joint-hypothesis witness for `theorem_B`,
`remark3_ode_of_contDiffOn`, and `remark3_isGammaDensityOnIoi_of_ode` at `n = 3` using the Gamma
law `gammaScaleMeasure 2 3`, Dirac measure at `t₀ = (-1/2)`, and contrast `σ = (1/2, -1/2, 0)`. -/
theorem theoremB_and_remark3_joint_witness :
    let F : Measure ℝ := ProbabilityTheory.gammaScaleMeasure 2 3
    let f : ℝ → ℝ := gammaDensity 2 3
    let t₀ : Fin 1 → ℝ := fun _ ↦ -1 / 2
    let G : Measure (Fin 1 → ℝ) := Measure.dirac t₀
    let σ : Fin 3 → (Fin 1 → ℝ) → ℝ := ![fun _ ↦ 1 / 2, fun _ ↦ -1 / 2, fun _ ↦ 0]
    let cTilde : ℝ := (f 1)⁻¹ ^ 3
    let s₀ : ℝ := 1
    HasPosContDensityOnIoi F f ∧
      ContDiffOn ℝ 2 f (Ioi 0) ∧
      G (studentizedDomain 3)ᶜ = 0 ∧
      ((∀ j, ContinuousOn (σ j) (studentizedDomain 3)) ∧
        (∀ t ∈ studentizedDomain 3, ∑ j, σ j t = 0) ∧
        (∀ t ∈ studentizedDomain 3, 0 < ∑ j, (σ j t) ^ 2)) ∧
      (0 < cTilde ∧ 0 < s₀) ∧
      (∀ x > 0, ∀ s ∈ Ico 0 s₀,
        ∫ t in studentizedDomain 3, (∏ j, f (x * (s * σ j t + 1))) ∂G =
          cTilde * (f x) ^ 3 * ∫ t in studentizedDomain 3, (∏ j, f (s * σ j t + 1)) ∂G) ∧
      (∃ c' : ℝ, ∀ x > 0,
        (deriv (deriv f) x * f x - (deriv f x) ^ 2) * x ^ 2 = c' * (f x) ^ 2) ∧
      IsGammaDensityOnIoi f ∧
      IsGammaDensity f := by
  intro F f t₀ G σ cTilde s₀
  have hF : HasPosContDensityOnIoi F f :=
    hasPosContDensityOnIoi_gammaScaleMeasure zero_lt_two (by norm_num)
  have hf_smooth : ContDiffOn ℝ 2 f (Ioi 0) :=
    ((contDiff_const.mul contDiff_id).mul
      (Real.contDiff_exp.comp (contDiff_id.neg.div_const 3))).contDiffOn.congr
      fun _ hx ↦ gammaDensity_two_three_of_pos hx
  have ht₀_mem : t₀ ∈ studentizedDomain 3 := by
    rw [studentizedDomain_three_eq, Set.mem_univ_pi]
    intro _
    norm_num [t₀]
  have hG_supp : G (studentizedDomain 3)ᶜ = 0 := by
    rw [Measure.dirac_apply' _ (measurableSet_studentizedDomain 3).compl,
      Set.indicator_of_notMem (Set.notMem_compl_iff.mpr ht₀_mem)]
  have hσ_cont : ∀ j, ContinuousOn (σ j) (studentizedDomain 3) :=
    fun j ↦ by fin_cases j <;> exact continuousOn_const
  have hσ_sum : ∀ t ∈ studentizedDomain 3, ∑ j, σ j t = 0 :=
    fun t _ ↦ by simp [σ, Fin.sum_univ_three]; norm_num
  have hσ_sq : ∀ t ∈ studentizedDomain 3, 0 < ∑ j, (σ j t) ^ 2 :=
    fun t _ ↦ by simp [σ, Fin.sum_univ_three]; norm_num
  have hcTilde : 0 < cTilde :=
    pow_pos (inv_pos.mpr (gammaDensity_pos zero_lt_two (by norm_num) zero_lt_one)) 3
  have hs₀ : 0 < s₀ := zero_lt_one
  have heq : ∀ x > 0, ∀ s ∈ Ico 0 s₀,
      ∫ t in studentizedDomain 3, (∏ j, f (x * (s * σ j t + 1))) ∂G =
        cTilde * (f x) ^ 3 * ∫ t in studentizedDomain 3, (∏ j, f (s * σ j t + 1)) ∂G := by
    intro x hx s hs
    classical
    dsimp only [G]
    rw [setIntegral_dirac _ t₀ (studentizedDomain 3),
      setIntegral_dirac _ t₀ (studentizedDomain 3), ite_eq_left ht₀_mem, ite_eq_left ht₀_mem]
    simp only [Fin.prod_univ_three, σ, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, mul_zero, zero_add]
    have hu₁ : 0 < s * (1 / 2 : ℝ) + 1 := by linarith [hs.1]
    have hu₂ : 0 < s * (-1 / 2 : ℝ) + 1 := by linarith [hs.2]
    exact gammaDensity_two_three_prod_three hx hu₁ hu₂ zero_lt_one (by ring)
  have hode : ∃ c' : ℝ, ∀ x > 0,
      (deriv (deriv f) x * f x - (deriv f x) ^ 2) * x ^ 2 = c' * (f x) ^ 2 :=
    remark3_ode_of_contDiffOn (by decide : 3 ≤ 3) hF hf_smooth hG_supp hσ_cont hσ_sum hσ_sq
      hcTilde hs₀ heq
  have hγ_ioi : IsGammaDensityOnIoi f :=
    theorem_B (by decide : 3 ≤ 3) hF hG_supp hσ_cont hσ_sum hσ_sq hcTilde hs₀ heq
  have hγ_dens : IsGammaDensity f :=
    (isGammaDensity_def f).mpr ⟨2, zero_lt_two, 3, by norm_num, fun _ ↦ rfl⟩
  exact ⟨hF, hf_smooth, hG_supp, ⟨hσ_cont, hσ_sum, hσ_sq⟩, ⟨hcTilde, hs₀⟩, heq, hode, hγ_ioi,
    hγ_dens⟩

/-- Unconditional, non-degenerate joint-hypothesis witness for Corollaries 2, 3, 4, 6, 7 at `n = 3`
and the Section 6 two-sample smoothness-free characterizations
`corollary1_fin_two_without_smoothness` and `corollary5_fin_two_without_smoothness` at `n = 2`. -/
theorem corollaries_all_joint_witness :
    let F : Measure ℝ := ProbabilityTheory.gammaScaleMeasure 2 3
    let P₃ : Measure (Fin 3 → ℝ) := Measure.pi fun _ : Fin 3 ↦ F
    let P₂ : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ F
    let a₂ : Fin 3 → ℝ := ![-1, 0, 2]
    let p₃ : ℝ := 3 / 2
    let a₃ : Fin 3 → ℝ := ![1, 0, 2]
    let p₄ : ℝ := 3 / 2
    let a₄ : Fin 3 → Fin 3 → ℝ := fun i j ↦ if i = 0 ∧ j = 2 then 1 else 0
    let A₆ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 2, 3]
    let p₇ : ℝ := 1
    let q₇ : ℝ := 2
    let a₇ : Fin 3 → Fin 3 → ℝ := fun i j ↦ if (i = 0 ∧ j = 0) ∨ (i = 2 ∧ j = 2) then 1 else 0
    (Monotone a₂ ∧ (∃ i j, a₂ i ≠ a₂ j)) ∧
      IndepFun (ProbabilityTheory.sampleMean : (Fin 3 → ℝ) → ℝ)
        (fun x ↦ (∑ i : Fin 3, a₂ i * (TauCeti.orderStatistic i x -
          ProbabilityTheory.sampleMean x)) / ProbabilityTheory.sampleMean x) P₃ ∧
      (0 < p₃ ∧ 0 < a₃ 0 ∧ 0 < a₃ 2 ∧ (∀ i, 0 ≤ a₃ i)) ∧
      IndepFun (ProbabilityTheory.sampleMean : (Fin 3 → ℝ) → ℝ)
        (fun x ↦ (∑ i : Fin 3, a₃ i * |TauCeti.orderStatistic i x -
          ProbabilityTheory.sampleMean x| ^ p₃) ^ (1 / p₃) / ProbabilityTheory.sampleMean x) P₃ ∧
      ((∀ i j, 0 ≤ a₄ i j) ∧ 0 < a₄ 0 2 + a₄ 2 0) ∧
      IndepFun (ProbabilityTheory.sampleMean : (Fin 3 → ℝ) → ℝ)
        (fun x ↦ (∑ i : Fin 3, ∑ j : Fin 3, a₄ i j *
          |TauCeti.orderStatistic i x - TauCeti.orderStatistic j x| ^ p₄) ^ (1 / p₄) /
          ProbabilityTheory.sampleMean x) P₃ ∧
      A₆.PosDef ∧
      IndepFun (ProbabilityTheory.sampleMean : (Fin 3 → ℝ) → ℝ)
        (fun x ↦ (∑ i : Fin 3, ∑ j : Fin 3, A₆ i j *
          (TauCeti.orderStatistic i x - ProbabilityTheory.sampleMean x) *
          (TauCeti.orderStatistic j x - ProbabilityTheory.sampleMean x)) ^ (1 / (2 : ℝ)) /
          ProbabilityTheory.sampleMean x) P₃ ∧
      ((∀ i j, 0 ≤ a₇ i j) ∧ 0 < a₇ 0 0 ∧ 0 < a₇ 2 2) ∧
      IndepFun (ProbabilityTheory.sampleMean : (Fin 3 → ℝ) → ℝ)
        (fun x ↦ (∑ i : Fin 3, ∑ j : Fin 3, a₇ i j *
          |TauCeti.orderStatistic i x - ProbabilityTheory.sampleMean x| ^ p₇ *
          |TauCeti.orderStatistic j x - ProbabilityTheory.sampleMean x| ^ q₇) ^ (1 / (p₇ + q₇)) /
          ProbabilityTheory.sampleMean x) P₃ ∧
      IndepFun (ProbabilityTheory.sampleMean : (Fin 2 → ℝ) → ℝ)
        (fun x ↦ ProbabilityTheory.sampleRange x / ProbabilityTheory.sampleMean x) P₂ ∧
      IndepFun (ProbabilityTheory.sampleMean : (Fin 2 → ℝ) → ℝ)
        (fun x ↦ ProbabilityTheory.sampleGiniMeanDiff x / ProbabilityTheory.sampleMean x) P₂ := by
  intro F P₃ P₂ a₂ p₃ a₃ p₄ a₄ A₆ p₇ q₇ a₇
  have hF : HasPosContDensityOnIoi F (gammaDensity 2 3) :=
    hasPosContDensityOnIoi_gammaScaleMeasure zero_lt_two (by norm_num)
  have hγ : ProbabilityTheory.IsGammaLaw F :=
    ProbabilityTheory.isGammaLaw_gammaScaleMeasure zero_lt_two (by norm_num)
  let _ : IsProbabilityMeasure F := hγ.isProbabilityMeasure
  have hind₃ : iIndepFun (fun (i : Fin 3) (x : Fin 3 → ℝ) ↦ x i) P₃ :=
    iIndepFun_pi (μ := fun _ : Fin 3 ↦ F) fun _ ↦ aemeasurable_id
  have hlaw₃ : ∀ i : Fin 3, HasLaw (fun x : Fin 3 → ℝ ↦ x i) F P₃ :=
    fun i ↦ (measurePreserving_eval (fun _ : Fin 3 ↦ F) i).hasLaw
  have hind₂ : iIndepFun (fun (i : Fin 2) (x : Fin 2 → ℝ) ↦ x i) P₂ :=
    iIndepFun_pi (μ := fun _ : Fin 2 ↦ F) fun _ ↦ aemeasurable_id
  have hlaw₂ : ∀ i : Fin 2, HasLaw (fun x : Fin 2 → ℝ ↦ x i) F P₂ :=
    fun i ↦ (measurePreserving_eval (fun _ : Fin 2 ↦ F) i).hasLaw
  have ha₂_mono : Monotone a₂ := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [a₂]; norm_num
  have ha₂_ne : ∃ i j, a₂ i ≠ a₂ j := ⟨0, 1, by simp [a₂]⟩
  have hp₃ : 0 < p₃ := by norm_num
  have ha₃0 : 0 < a₃ ⟨0, by omega⟩ := by norm_num [a₃]
  have ha₃2 : 0 < a₃ ⟨3 - 1, by omega⟩ := by norm_num [a₃]
  have ha₃_nn : ∀ i, 0 ≤ a₃ i := fun i ↦ by fin_cases i <;> norm_num [a₃]
  have hp₄ : 0 < p₄ := by norm_num
  have ha₄_nn : ∀ i j, 0 ≤ a₄ i j := fun i j ↦ by dsimp [a₄]; split_ifs <;> norm_num
  have ha₄_pos : 0 < a₄ ⟨0, by omega⟩ ⟨3 - 1, by omega⟩ + a₄ ⟨3 - 1, by omega⟩ ⟨0, by omega⟩ := by
    norm_num [a₄]
  have hA₆ : A₆.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hp₇ : 0 < p₇ := zero_lt_one
  have hq₇ : 0 < q₇ := zero_lt_two
  have ha₇_nn : ∀ i j, 0 ≤ a₇ i j := fun i j ↦ by dsimp [a₇]; split_ifs <;> norm_num
  have ha₇00 : 0 < a₇ ⟨0, by omega⟩ ⟨0, by omega⟩ := by norm_num [a₇]
  have ha₇22 : 0 < a₇ ⟨3 - 1, by omega⟩ ⟨3 - 1, by omega⟩ := by norm_num [a₇]
  exact ⟨⟨ha₂_mono, ha₂_ne⟩,
    (corollary2_linearOrderStat_characterization (by decide : 3 ≤ 3) hF ha₂_mono ha₂_ne
      hind₃ hlaw₃).mpr hγ,
    ⟨hp₃, ha₃0, ha₃2, ha₃_nn⟩,
    (corollary3_weightedPow_characterization (by decide : 3 ≤ 3) hF hp₃ ha₃0 ha₃2 ha₃_nn
      hind₃ hlaw₃).mpr hγ,
    ⟨ha₄_nn, ha₄_pos⟩,
    (corollary4_pairwiseDiff_characterization (by decide : 3 ≤ 3) hF hp₄ ha₄_nn ha₄_pos
      hind₃ hlaw₃).mpr hγ,
    hA₆,
    (corollary6_quadForm_characterization (by decide : 3 ≤ 3) hF hA₆ hind₃ hlaw₃).mpr hγ,
    ⟨ha₇_nn, ha₇00, ha₇22⟩,
    (corollary7_bilinearPow_characterization (by decide : 3 ≤ 3) hF hp₇ hq₇ ha₇_nn ha₇00 ha₇22
      hind₃ hlaw₃).mpr hγ,
    (corollary1_fin_two_without_smoothness hγ.measure_Iic_zero hγ.ne_dirac
      hind₂ hlaw₂).mpr hγ,
    (corollary5_fin_two_without_smoothness hγ.measure_Iic_zero hγ.ne_dirac
      hind₂ hlaw₂).mpr hγ⟩

end Papers.arxiv_2207_11473
