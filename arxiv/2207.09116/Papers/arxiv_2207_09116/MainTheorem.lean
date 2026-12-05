module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huimin Yu, Xiaomin Zhang, Jiawei Sun,
   "Time-periodic solution to nonhomogeneous isentropic compressible Euler equations with
   time-periodic boundary conditions", arXiv:2207.09116, https://arxiv.org/abs/2207.09116.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2207_09116.InitialBoundarySolver

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Main Existence, Time-Periodicity, and Uniqueness Theorem (Theorem 1.1)

Global existence, post-transient $P$-periodicity `(1.9)`, uniform $BC^1([0, \infty) \times [0, L])$
small-perturbation estimate `(1.10)`, and global uniqueness for supersonic classical solutions of
the 1D nonhomogeneous isentropic compressible Euler initial-boundary value problem `(1.1)`–`(1.7)`
in `arXiv:2207.09116v1`, together with an explicit non-degenerate supersonic forcing witness.

## Main declarations

- `Papers.arxiv_2207_09116.theorem1_1_main`: Theorem 1.1, constructing the unique
  global $C^1([0, \infty) \times [0, L])$ supersonic solution $(\rho, u)$ to `(1.1)`–`(1.7)` by
  gluing the $P$-periodic Cauchy solution of Theorem 4.1 with the compatible initial-boundary
  value solution of Theorem 4.2 across the characteristic cone $\{t = T_0\}$, proving
  $P$-periodicity `(1.9)` for $t > T_0$, establishing the $BC^1$ estimate `(1.10)`, and proving
  uniqueness among classical solutions.
- `Papers.arxiv_2207_09116.theorem1_1_nonvacuity_witness`: explicit non-degenerate supersonic
  witness ($a = 1$, $\gamma = 2$, $L = 1$, $P = 2\pi$, $\underline{\rho} = 1$, $\underline{u} = 4$,
  $\alpha(t) = \sin t$, $\rho_l(t) = 1 + \delta(1 - \cos t)$, $u_l(t) = u_\alpha(t)$) verifying
  joint consistency of all hypotheses and conclusions of `theorem1_1_main`.

## Source correspondence

Corresponds to Section 1 (`Theorem 1.1`, `(1.1)`–`(1.10)` / `(1.8)`–`(1.10)` /
`\label{PC1}` / `\label{a5}`) and the assembly proof in Section 4 (`Manuscript1.tex`, lines
105–115 and 646–650, `arXiv:2207.09116v1`).

## Formalization notes

First-order corner compatibility $\rho_l'(0) = 0$ and $u_l'(0) = \alpha(0)\underline{u}$ is made
explicit alongside `(1.4)`; see `CornerCompatibility.lean`,
`InitialBoundarySolver.lean`, and `Papers/arxiv_2207_09116/README.md`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2207_09116

open Complex CompressibleEuler Filter MeasureTheory Set TauCeti TopologicalSpace
open scoped ContDiff Real Topology

/-! ### 1. Period Dilation and Physical-to-Perturbation Boundary Conversion -/

section BoundaryConversion

private lemma exists_c2_bound_Icc {a b : ℝ} (hab : a < b) {ϕ : ℝ → ℝ}
    (hϕ : ContDiffOn ℝ 2 ϕ (Icc a b)) :
    ∃ M > 0, ∀ y ∈ Ioo a b, |deriv ϕ y| ≤ M ∧ |iteratedDeriv 2 ϕ y| ≤ M := by
  have hIcc : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hne : (Icc a b).Nonempty := ⟨a, left_mem_Icc.mpr hab.le⟩
  obtain ⟨y₁, -, hy₁⟩ :=
    isCompact_Icc.exists_isMaxOn hne (hϕ.continuousOn_derivWithin hIcc one_le_two).abs
  obtain ⟨y₂, -, hy₂⟩ :=
    isCompact_Icc.exists_isMaxOn hne
      (hϕ.continuousOn_iteratedDerivWithin (by norm_num : ((2 : ℕ) : WithTop ℕ∞) ≤ 2) hIcc).abs
  let M : ℝ := max (max |derivWithin ϕ (Icc a b) y₁| |iteratedDerivWithin 2 ϕ (Icc a b) y₂|) 1
  refine ⟨M, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun y hy ↦ ⟨?_, ?_⟩⟩
  · have hnhds : Icc a b ∈ 𝓝 y := mem_of_superset (Ioo_mem_nhds hy.1 hy.2) Ioo_subset_Icc_self
    have hdiff : DifferentiableAt ℝ ϕ y :=
      (hϕ.differentiableOn (by norm_num) y (Ioo_subset_Icc_self hy)).differentiableAt hnhds
    have hdw : deriv ϕ y = derivWithin ϕ (Icc a b) y :=
      hdiff.hasDerivAt.deriv.symm ▸
        (hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (hIcc y (Ioo_subset_Icc_self hy))).symm
    rw [hdw]
    exact (hy₁ (Ioo_subset_Icc_self hy)).trans ((le_max_left _ _).trans (le_max_left _ _))
  · have hcdAt : ContDiffAt ℝ ((2 : ℕ) : WithTop ℕ∞) ϕ y :=
      (hϕ y (Ioo_subset_Icc_self hy)).contDiffAt
        (mem_of_superset (Ioo_mem_nhds hy.1 hy.2) Ioo_subset_Icc_self)
    rw [← iteratedDerivWithin_eq_iteratedDeriv hIcc hcdAt (Ioo_subset_Icc_self hy)]
    exact (hy₂ (Ioo_subset_Icc_self hy)).trans ((le_max_right _ _).trans (le_max_left _ _))

private def dilateCoeff (k : ℕ) (a : CircleSobolev 2 ℂ) (m : ℤ) : ℂ :=
  if (k : ℤ) ∣ m then a.coeff (m / (k : ℤ)) else 0

private lemma memℓp_dilateCoeff {k : ℕ} (hk : 1 ≤ k) (a : CircleSobolev 2 ℂ) :
    Memℓp (fun m : ℤ ↦ CircleSobolev.weight 2 m • dilateCoeff k a m) 2 := by
  have hk0 : (k : ℤ) ≠ 0 := by omega
  have hkr_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hinj : Function.Injective (fun n : ℤ ↦ (k : ℤ) * n) := mul_right_injective₀ hk0
  have ha_sum : Summable (fun n : ℤ ↦ ‖CircleSobolev.weight 2 n • a.coeff n‖ ^ 2) := by
    have hs := a.memℓp_weight_smul_coeff.summable (by norm_num)
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hs
  have hcomp : Summable ((fun m : ℤ ↦ ‖CircleSobolev.weight 2 m • dilateCoeff k a m‖ ^ 2) ∘
      fun n : ℤ ↦ (k : ℤ) * n) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
      (ha_sum.mul_left ((k : ℝ) ^ 4))
    have hdiv : ((k : ℤ) * n) / (k : ℤ) = n := Int.mul_ediv_cancel_left n hk0
    simp only [Function.comp_apply, dilateCoeff, dvd_mul_right, ↓reduceIte, hdiv, norm_smul,
      Real.norm_eq_abs]
    have hw_le : |CircleSobolev.weight 2 ((k : ℤ) * n)| ≤
        (k : ℝ) ^ 2 * |CircleSobolev.weight 2 n| := by
      rw [abs_of_nonneg (CircleSobolev.weight_nonneg 2 _),
        abs_of_nonneg (CircleSobolev.weight_nonneg 2 _),
        CircleSobolev.weight_def, CircleSobolev.weight_def,
        Real.rpow_two, Real.rpow_two, Int.cast_mul, Int.cast_natCast, abs_mul,
        abs_of_nonneg (Nat.cast_nonneg k)]
      have h1 : 1 + (k : ℝ) * |(n : ℝ)| ≤ (k : ℝ) * (1 + |(n : ℝ)|) := by
        nlinarith [abs_nonneg (n : ℝ)]
      calc (1 + (k : ℝ) * |(n : ℝ)|) ^ 2
          ≤ ((k : ℝ) * (1 + |(n : ℝ)|)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        _ = (k : ℝ) ^ 2 * (1 + |(n : ℝ)|) ^ 2 := by ring
    have h2 : (|CircleSobolev.weight 2 ((k : ℤ) * n)| * ‖a.coeff n‖) ^ 2 ≤
        ((k : ℝ) ^ 2 * (|CircleSobolev.weight 2 n| * ‖a.coeff n‖)) ^ 2 :=
      pow_le_pow_left₀ (by positivity)
        ((mul_le_mul_of_nonneg_right hw_le (norm_nonneg _)).trans_eq (by ring)) 2
    exact h2.trans_eq (by ring)
  have hsupp : ∀ m : ℤ, m ∉ Set.range (fun n : ℤ ↦ (k : ℤ) * n) →
      ‖CircleSobolev.weight 2 m • dilateCoeff k a m‖ ^ 2 = 0 := by
    intro m hm
    have hndvd : ¬((k : ℤ) ∣ m) := fun ⟨n, hn⟩ ↦ hm ⟨n, hn.symm⟩
    simp [dilateCoeff, hndvd]
  rw [memℓp_gen_iff (by norm_num)]
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (hinj.summable_iff hsupp).mp hcomp

private def dilatePeriodCircleSobolevTwo {k : ℕ} (hk : 1 ≤ k) (a : CircleSobolev 2 ℂ) :
    CircleSobolev 2 ℂ :=
  ⟨dilateCoeff k a, memℓp_dilateCoeff hk a⟩

private lemma dilatePeriodCircleSobolevTwo_props (P : ℝ) [hP : Fact (0 < P)] {k : ℕ}
    (hk : 1 ≤ k) (a : CircleSobolev 2 ℂ) (ha_real : IsRealValued a) :
    let Q := (k : ℝ) * P
    have : Fact (0 < Q) := ⟨mul_pos (Nat.cast_pos.mpr (by omega)) hP.out⟩
    let b := dilatePeriodCircleSobolevTwo hk a
    IsRealValued b ∧
    (∀ t : ℝ, realToContinuousMap Q (by norm_num : (1 : ℝ) / 2 < 2) b t =
      realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) a t) ∧
    periodicH2EnergySq Q b = (k : ℝ) * periodicH2EnergySq P a := by
  intro Q hQ b
  have hk0 : (k : ℤ) ≠ 0 := by omega
  have hkr_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hreal_b : IsRealValued b := by
    intro m
    change dilateCoeff k a (-m) = star (dilateCoeff k a m)
    by_cases hd : (k : ℤ) ∣ m
    · have hdm : (k : ℤ) ∣ -m := dvd_neg.mpr hd
      simp only [dilateCoeff, hd, hdm, ↓reduceIte, Int.neg_ediv_of_dvd hd]
      exact ha_real (m / (k : ℤ))
    · have hndm : ¬((k : ℤ) ∣ -m) := fun h ↦ hd (dvd_neg.mp h)
      simp [dilateCoeff, hd, hndm]
  have hval_b : ∀ t : ℝ, realToContinuousMap Q (by norm_num : (1 : ℝ) / 2 < 2) b t =
      realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) a t := by
    intro t
    have hinj : Function.Injective (fun n : ℤ ↦ (k : ℤ) * n) := mul_right_injective₀ hk0
    have hsum_Q : HasSum (fun m : ℤ ↦ fourier m (t : AddCircle Q) * b.coeff m)
        (CircleSobolev.toContinuousMap Q (by norm_num : (1 : ℝ) / 2 < 2) b (t : AddCircle Q)) := by
      simpa [ContinuousMap.smul_apply', smul_eq_mul] using
        (CircleSobolev.hasSum_toContinuousMap Q (by norm_num : (1 : ℝ) / 2 < 2) b).mapL
          (ContinuousMap.evalCLM ℂ (t : AddCircle Q))
    have hsum_P : HasSum (fun n : ℤ ↦ fourier n (t : AddCircle P) * a.coeff n)
        (CircleSobolev.toContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) a (t : AddCircle P)) := by
      simpa [ContinuousMap.smul_apply', smul_eq_mul] using
        (CircleSobolev.hasSum_toContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) a).mapL
          (ContinuousMap.evalCLM ℂ (t : AddCircle P))
    have hcomp_Q : HasSum ((fun m : ℤ ↦ fourier m (t : AddCircle Q) * b.coeff m) ∘
        fun n : ℤ ↦ (k : ℤ) * n)
        (CircleSobolev.toContinuousMap Q (by norm_num) b (t : AddCircle Q)) := by
      refine (hinj.hasSum_iff fun m hm ↦ ?_).mpr hsum_Q
      have hndvd : ¬((k : ℤ) ∣ m) := fun ⟨n, hn⟩ ↦ hm ⟨n, hn.symm⟩
      change fourier m (t : AddCircle Q) * dilateCoeff k a m = 0
      simp [dilateCoeff, hndvd]
    have hterm : ∀ n : ℤ,
        fourier ((k : ℤ) * n) (t : AddCircle Q) * b.coeff ((k : ℤ) * n) =
          fourier n (t : AddCircle P) * a.coeff n := by
      intro n
      have hdiv : ((k : ℤ) * n) / (k : ℤ) = n := Int.mul_ediv_cancel_left n hk0
      have hb_eq : b.coeff ((k : ℤ) * n) = a.coeff n := by
        change dilateCoeff k a ((k : ℤ) * n) = a.coeff n
        simp [dilateCoeff, hdiv]
      rw [hb_eq]; congr 1
      rw [fourier_coe_apply, fourier_coe_apply]
      congr 1
      have hQ_eq : (Q : ℂ) = (k : ℂ) * (P : ℂ) := by
        dsimp only [Q]; push_cast; rfl
      rw [Int.cast_mul, Int.cast_natCast, hQ_eq]
      field_simp [Nat.cast_ne_zero.mpr (by omega : k ≠ 0),
        Complex.ofReal_ne_zero.mpr hP.out.ne']
    have hC_eq : CircleSobolev.toContinuousMap Q (by norm_num) b (t : AddCircle Q) =
        CircleSobolev.toContinuousMap P (by norm_num) a (t : AddCircle P) :=
      hcomp_Q.unique (hsum_P.congr_fun fun n ↦ by dsimp only [Function.comp_apply]; exact hterm n)
    simp only [realToContinuousMap_def, hC_eq]
  have hen_b : periodicH2EnergySq Q b = (k : ℝ) * periodicH2EnergySq P a := by
    have hinj : Function.Injective (fun n : ℤ ↦ (k : ℤ) * n) := mul_right_injective₀ hk0
    have hhs_Q : HasSum (fun m : ℤ ↦
        Q * (1 + (2 * π * (m : ℝ) / Q) ^ 2 + (2 * π * (m : ℝ) / Q) ^ 4) * ‖b.coeff m‖ ^ 2)
        (periodicH2EnergySq Q b) := by
      have hs := (((CircleSobolev.hasSum_norm_sq
          (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) b)).add
          (CircleSobolev.hasSum_norm_sq (CircleSobolev.derivative Q (s := 0) (by norm_num)
            (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) b)))).add
          (CircleSobolev.hasSum_norm_sq (CircleSobolev.derivative Q (s := 0) (by norm_num)
            (CircleSobolev.derivative Q (s := 1) (by norm_num) b)))).mul_left Q
      rw [← periodicH2EnergySq_def] at hs
      refine hs.congr_fun fun m ↦ ?_
      simp only [CircleSobolev.coeff_inclusion, CircleSobolev.coeff_derivative, mul_zero,
        CircleSobolev.weight_zero_left, one_mul, norm_smul]
      have hnorm : ‖(2 * (π : ℂ) * I * (m : ℂ) / (Q : ℂ))‖ = 2 * π / Q * |(m : ℝ)| := by
        simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_of_pos hQ.out]; ring
      rw [hnorm]; have hm : (2 * π / Q * |(m : ℝ)|) ^ 2 = (2 * π * (m : ℝ) / Q) ^ 2 := by
        rw [mul_pow, sq_abs]; ring
      rw [show (2 * π * (m : ℝ) / Q) ^ 4 = ((2 * π * (m : ℝ) / Q) ^ 2) ^ 2 by ring, ← hm]; ring
    have hhs_P : HasSum (fun n : ℤ ↦
        P * (1 + (2 * π * (n : ℝ) / P) ^ 2 + (2 * π * (n : ℝ) / P) ^ 4) * ‖a.coeff n‖ ^ 2)
        (periodicH2EnergySq P a) := by
      have hs := (((CircleSobolev.hasSum_norm_sq
          (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) a)).add
          (CircleSobolev.hasSum_norm_sq (CircleSobolev.derivative P (s := 0) (by norm_num)
            (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) a)))).add
          (CircleSobolev.hasSum_norm_sq (CircleSobolev.derivative P (s := 0) (by norm_num)
            (CircleSobolev.derivative P (s := 1) (by norm_num) a)))).mul_left P
      rw [← periodicH2EnergySq_def] at hs
      refine hs.congr_fun fun n ↦ ?_
      simp only [CircleSobolev.coeff_inclusion, CircleSobolev.coeff_derivative, mul_zero,
        CircleSobolev.weight_zero_left, one_mul, norm_smul]
      have hnorm : ‖(2 * (π : ℂ) * I * (n : ℂ) / (P : ℂ))‖ = 2 * π / P * |(n : ℝ)| := by
        simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_of_pos hP.out]; ring
      rw [hnorm]; have hn : (2 * π / P * |(n : ℝ)|) ^ 2 = (2 * π * (n : ℝ) / P) ^ 2 := by
        rw [mul_pow, sq_abs]; ring
      rw [show (2 * π * (n : ℝ) / P) ^ 4 = ((2 * π * (n : ℝ) / P) ^ 2) ^ 2 by ring, ← hn]; ring
    have hcomp_en : HasSum ((fun m : ℤ ↦
        Q * (1 + (2 * π * (m : ℝ) / Q) ^ 2 + (2 * π * (m : ℝ) / Q) ^ 4) * ‖b.coeff m‖ ^ 2) ∘
        fun n : ℤ ↦ (k : ℤ) * n) (periodicH2EnergySq Q b) := by
      refine (hinj.hasSum_iff fun m hm ↦ ?_).mpr hhs_Q
      have hndvd : ¬((k : ℤ) ∣ m) := fun ⟨n, hn⟩ ↦ hm ⟨n, hn.symm⟩
      change Q * (1 + (2 * π * (m : ℝ) / Q) ^ 2 + (2 * π * (m : ℝ) / Q) ^ 4) *
        ‖dilateCoeff k a m‖ ^ 2 = 0
      simp [dilateCoeff, hndvd]
    refine hcomp_en.unique ((hhs_P.mul_left (k : ℝ)).congr_fun fun n ↦ ?_)
    dsimp only [Function.comp_apply]
    have hdiv : ((k : ℤ) * n) / (k : ℤ) = n := Int.mul_ediv_cancel_left n hk0
    have hb_eq : b.coeff ((k : ℤ) * n) = a.coeff n := by
      change dilateCoeff k a ((k : ℤ) * n) = a.coeff n
      simp [dilateCoeff, hdiv]
    rw [hb_eq]
    have hfreq : 2 * π * (((k : ℤ) * n : ℤ) : ℝ) / Q = 2 * π * (n : ℝ) / P := by
      dsimp only [Q]; push_cast; field_simp [hkr_ne, hP.out.ne']
    rw [hfreq]; dsimp only [Q]; ring
  exact ⟨hreal_b, hval_b, hen_b⟩

private lemma boundary_data_to_circleSobolevTwo (a γ : ℝ) {P ρBar uBar : ℝ} [hP : Fact (0 < P)]
    (hρBar : 0 < ρBar)
    {α : ℝ → ℝ} (hα : IsAdmissibleForcing P α) :
    ∃ δ_bd > 0, ∃ C_bd > 0,
      ∀ {ρL uL : ℝ → ℝ} (w_ρ w_u : TauCeti.Wkp volume (intervalOpens 0 P) 2 2),
        ContDiff ℝ 1 ρL → ContDiff ℝ 1 uL →
        Function.Periodic ρL P → Function.Periodic uL P →
        (TauCeti.Wkp.value 2 w_ρ =ᵐ[volume.restrict (Ioo 0 P)] fun t ↦ ρL t - ρBar) →
        (TauCeti.Wkp.value 2 w_u =ᵐ[volume.restrict (Ioo 0 P)]
          fun t ↦ uL t - bgVelocity uBar α t) →
        ‖w_ρ‖ ^ 2 + ‖w_u‖ ^ 2 ≤ δ_bd ^ 2 →
        ∃ a₀₁ a₀₂ : CircleSobolev 2 ℂ,
          IsRealValued a₀₁ ∧ IsRealValued a₀₂ ∧
          (∀ t : ℝ, realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) a₀₁ t =
            riemannBoundaryR a γ ρL uL t - bgRiemannR a γ ρBar uBar α t) ∧
          (∀ t : ℝ, realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) a₀₂ t =
            riemannBoundaryS a γ ρL uL t - bgRiemannS a γ ρBar uBar α t) ∧
          periodicH2EnergySq P a₀₁ + periodicH2EnergySq P a₀₂ ≤
            C_bd * (‖w_ρ‖ ^ 2 + ‖w_u‖ ^ 2) := by
  let R : ℝ := ρBar / 2
  have hR : 0 < R := half_pos hρBar
  let κ : ℝ := Real.sqrt (a * γ) / (γ - 1)
  let ϕ : ℝ → ℝ := fun y ↦ κ * ((ρBar + y) ^ ((γ - 1) / 2) - ρBar ^ ((γ - 1) / 2))
  have hϕ0 : ϕ 0 = 0 := by simp [ϕ]
  have hϕ_cd2 : ContDiffOn ℝ 2 ϕ (Icc (-(3 * R / 2)) (3 * R / 2)) := by
    have hpos : ∀ y ∈ Icc (-(3 * R / 2)) (3 * R / 2), ρBar + y ≠ 0 := fun y hy ↦ by
      have := hy.1; dsimp only [R] at this; linarith
    exact contDiffOn_const.mul
      (((contDiffOn_const.add contDiffOn_id).rpow_const_of_ne hpos).sub contDiffOn_const)
  have hϕ_cd : ContDiffOn ℝ 2 ϕ (Icc (-R) R) :=
    hϕ_cd2.mono (Icc_subset_Icc (by linarith) (by linarith))
  obtain ⟨M, hM, hϕ_bd_oo⟩ :=
    exists_c2_bound_Icc (by linarith : -(3 * R / 2) < 3 * R / 2) hϕ_cd2
  have hϕ_bd : ∀ y ∈ Icc (-R) R, |deriv ϕ y| ≤ M ∧ |iteratedDeriv 2 ϕ y| ≤ M :=
    fun y hy ↦ hϕ_bd_oo y ⟨by linarith [hy.1], by linarith [hy.2]⟩
  obtain ⟨C_ϕ, hC_ϕ, hcomp⟩ :=
    exists_circleSobolevTwo_comp_of_contDiff P hR hM hϕ0 hϕ_cd hϕ_bd
  obtain ⟨c₂, _, hc₂, _, hequiv₂⟩ := exists_periodicH2EnergySq_equiv P
  have hce_pos : 0 < circleEmbedConst 2 + 1 := by linarith [circleEmbedConst_nonneg 2]
  let δ_bd : ℝ := min 1 ((R / 2) * Real.sqrt c₂ / (circleEmbedConst 2 + 1))
  have hδ_bd : 0 < δ_bd := lt_min zero_lt_one
    (div_pos (mul_pos (half_pos hR) (Real.sqrt_pos.mpr hc₂)) hce_pos)
  let C_bd : ℝ := 4 * max (1 / 4) C_ϕ
  have hwkp_lift : ∀ {g : ℝ → ℝ} (hg_cd : ContDiff ℝ 1 g) (hg_per : Function.Periodic g P)
      {b : ℝ} (_ : b = 0 + P) (w : TauCeti.Wkp volume (intervalOpens 0 b) 2 2),
      (TauCeti.Wkp.value 2 w =ᵐ[volume.restrict (Ioo 0 b)] g) →
      ∃ a : CircleSobolev 2 ℂ, IsRealValued a ∧
        (∀ t : ℝ, realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) a t = g t) ∧
        periodicH2EnergySq P a = ‖w‖ ^ 2 := by
    rintro g hg_cd hg_per _ rfl w hw
    obtain ⟨a, ha1, ha2, -, ha4⟩ := wkp2_to_circleSobolevTwo P 0 w hg_cd hg_per hw
    exact ⟨a, ha1, ha2, ha4⟩
  refine ⟨δ_bd, hδ_bd, C_bd, by positivity,
    fun {ρL uL} w_ρ w_u hρL_cd huL_cd hρL_per huL_per hw_ρ hw_u hnorm ↦ ?_⟩
  obtain ⟨a_ρ, ha_ρ_real, ha_ρ_eq, ha_ρ_en⟩ :=
    hwkp_lift (hρL_cd.sub contDiff_const) (fun t ↦ by simp [hρL_per t]) (zero_add P).symm w_ρ hw_ρ
  obtain ⟨a_u, ha_u_real, ha_u_eq, ha_u_en⟩ :=
    hwkp_lift (huL_cd.sub (contDiff_one_bgVelocity hα.continuous uBar))
      (fun t ↦ by simp [huL_per t, bgVelocity_periodic hα uBar t]) (zero_add P).symm w_u hw_u
  have ha_ρ_le1 : periodicH2EnergySq P a_ρ ≤ 1 := by
    have h1 : ‖w_ρ‖ ^ 2 ≤ δ_bd ^ 2 :=
      (le_add_of_nonneg_right (sq_nonneg _)).trans hnorm
    have h2 : δ_bd ^ 2 ≤ 1 ^ 2 :=
      pow_le_pow_left₀ hδ_bd.le (min_le_left _ _) 2
    linarith [ha_ρ_en]
  have ha_ρ_sup : ∀ t : ℝ,
      |realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) a_ρ t| ≤ R / 2 := by
    intro t
    have hn_sq : ‖a_ρ‖ ^ 2 ≤ ((R / 2) / (circleEmbedConst 2 + 1)) ^ 2 := by
      have h1 : ‖w_ρ‖ ^ 2 ≤ ((R / 2) * Real.sqrt c₂ / (circleEmbedConst 2 + 1)) ^ 2 :=
        ((le_add_of_nonneg_right (sq_nonneg _)).trans hnorm).trans
          (pow_le_pow_left₀ hδ_bd.le (min_le_right _ _) 2)
      rw [div_pow, mul_pow, Real.sq_sqrt hc₂.le] at h1
      rw [div_pow, le_div_iff₀ (sq_pos_of_pos hce_pos)]
      have h3 := (hequiv₂ a_ρ).1
      rw [ha_ρ_en] at h3
      rw [le_div_iff₀ (sq_pos_of_pos hce_pos)] at h1
      nlinarith
    have hn : ‖a_ρ‖ ≤ (R / 2) / (circleEmbedConst 2 + 1) :=
      (pow_le_pow_iff_left₀ (norm_nonneg _) (div_nonneg (half_pos hR).le hce_pos.le)
        two_ne_zero).1 hn_sq
    calc |realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) a_ρ t|
        ≤ circleEmbedConst 2 * ‖a_ρ‖ := abs_realToContinuousMap_le P (by norm_num) a_ρ t
      _ ≤ (circleEmbedConst 2 + 1) * ((R / 2) / (circleEmbedConst 2 + 1)) :=
          mul_le_mul (by linarith) hn (norm_nonneg _) hce_pos.le
      _ = R / 2 := mul_div_cancel₀ _ hce_pos.ne'
  obtain ⟨b_c, hb_c_real, hb_c_eq, hb_c_en⟩ := hcomp a_ρ ha_ρ_real ha_ρ_sup ha_ρ_le1
  let a₀₁ : CircleSobolev 2 ℂ := (1 / 2 : ℝ) • a_u - b_c
  let a₀₂ : CircleSobolev 2 ℂ := (1 / 2 : ℝ) • a_u + b_c
  have hreal_smul : IsRealValued ((1 / 2 : ℝ) • a_u) := isRealValued_real_smul (1 / 2) ha_u_real
  have hρL_pos : ∀ t : ℝ, 0 < ρL t := fun t ↦ by
    have h1 := (abs_le.mp (ha_ρ_sup t)).1
    rw [ha_ρ_eq t] at h1; dsimp only [R] at h1; linarith
  have hdiff_c : ∀ t : ℝ,
      realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) b_c t =
        (1 / (γ - 1)) * (isenSoundSpeed a γ (ρL t) - isenSoundSpeed a γ ρBar) := fun t ↦ by
    rw [hb_c_eq t, ha_ρ_eq t]
    dsimp only [ϕ, κ]
    rw [isenSoundSpeed_def, isenSoundSpeed_def]
    have hadd : ρBar + (ρL t - ρBar) = ρL t := by ring
    rw [hadd]; ring
  refine ⟨a₀₁, a₀₂, isRealValued_sub hreal_smul hb_c_real, isRealValued_add hreal_smul hb_c_real,
    fun t ↦ ?_, fun t ↦ ?_, ?_⟩
  · dsimp only [a₀₁]
    rw [realToContinuousMap_sub, realToContinuousMap_smul, ha_u_eq t, hdiff_c t,
      riemannBoundaryR_def, riemannInvariantR_def, bgRiemannR_def, riemannInvariantR_def]; ring
  · dsimp only [a₀₂]
    rw [realToContinuousMap_add, realToContinuousMap_smul, ha_u_eq t, hdiff_c t,
      riemannBoundaryS_def, riemannInvariantS_def, bgRiemannS_def, riemannInvariantS_def]; ring
  · have h_en_smul : periodicH2EnergySq P ((1 / 2 : ℝ) • a_u) =
        (1 / 4 : ℝ) * periodicH2EnergySq P a_u := by
      have hcsmul : (1 / 2 : ℝ) • a_u = ((1 / 2 : ℂ)) • a_u :=
        CircleSobolev.ext
          (funext fun n ↦ by simp [CircleSobolev.coeff_real_smul, Complex.real_smul])
      rw [hcsmul]
      simp only [periodicH2EnergySq_def, map_smul, norm_smul]
      norm_num; ring
    have h_para (x y : CircleSobolev 2 ℂ) :
        periodicH2EnergySq P (x - y) + periodicH2EnergySq P (x + y) ≤
          4 * (periodicH2EnergySq P x + periodicH2EnergySq P y) := by
      have hsq (u v : CircleSobolev 0 ℂ) : ‖u - v‖ ^ 2 + ‖u + v‖ ^ 2 ≤ 4 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
        have h1 : ‖u - v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le u v) 2
        have h2 : ‖u + v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2
        nlinarith [sq_nonneg (‖u‖ - ‖v‖)]
      simp only [periodicH2EnergySq_def, map_sub, map_add]
      have hsum3 := add_le_add
        (add_le_add
          (hsq (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) x)
            (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) y))
          (hsq (CircleSobolev.derivative P (s := 0) (by norm_num)
              (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) x))
            (CircleSobolev.derivative P (s := 0) (by norm_num)
              (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) y))))
        (hsq (CircleSobolev.derivative P (s := 0) (by norm_num)
            (CircleSobolev.derivative P (s := 1) (by norm_num) x))
          (CircleSobolev.derivative P (s := 0) (by norm_num)
            (CircleSobolev.derivative P (s := 1) (by norm_num) y)))
      nlinarith [hP.out]
    have h_sum := h_para ((1 / 2 : ℝ) • a_u) b_c
    have hm1 : (1 / 4 : ℝ) ≤ max (1 / 4) C_ϕ := le_max_left _ _
    have hm2 : C_ϕ ≤ max (1 / 4) C_ϕ := le_max_right _ _
    dsimp only [a₀₁, a₀₂, C_bd]
    rw [← ha_ρ_en, ← ha_u_en]
    nlinarith [periodicH2EnergySq_nonneg P a_u, periodicH2EnergySq_nonneg P a_ρ]

end BoundaryConversion

/-! ### 2. Characteristic-Cone Gluing and Euler Solution Recovery -/

section GluingAndRecovery

private lemma glue_periodic_and_ibvp_perturbation {a γ L P ρBar uBar B_ibvp B_per : ℝ}
    (hL : 0 < L) (hP : 0 < P)
    (hsnc : isenSoundSpeed a γ ρBar < uBar)
    {α : ℝ → ℝ} (hα : IsAdmissibleForcing P α) (hB_ibvp : 0 ≤ B_ibvp)
    {m₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {m_per m_ibvp : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)}
    (hm_per_pde : SatisfiesPerturbationPDEOn a γ ρBar uBar α (fullStripDomain L) m_per)
    (hm_per_per : ∀ x ∈ Icc 0 L, Function.Periodic (fun t ↦ m_per (t, x)) P)
    (hm_per_bd : ∀ t : ℝ, m_per (t, 0) = m₀ t)
    (hm_per_bc1 : MemBC1On (rectStripDomain (L / ((uBar - isenSoundSpeed a γ ρBar) / 2))
      (L / ((uBar - isenSoundSpeed a γ ρBar) / 2) + P) L) m_per)
    (hm_per_c1 : c1NormOn (rectStripDomain (L / ((uBar - isenSoundSpeed a γ ρBar) / 2))
      (L / ((uBar - isenSoundSpeed a γ ρBar) / 2) + P) L) m_per ≤ B_per)
    (hm_ibvp_pde : SatisfiesPerturbationPDEOn a γ ρBar uBar α
      (rectStripDomain 0 (L / ((uBar - isenSoundSpeed a γ ρBar) / 2) + 1) L) m_ibvp)
    (hm_ibvp_bd : ∀ t ∈ Icc 0 (L / ((uBar - isenSoundSpeed a γ ρBar) / 2) + 1),
      m_ibvp (t, 0) = m₀ t)
    (hm_ibvp_init : ∀ x ∈ Icc 0 L, m_ibvp (0, x) = 0)
    (hm_ibvp_sup : ∀ p ∈ rectStripDomain 0 (L / ((uBar - isenSoundSpeed a γ ρBar) / 2) + 1) L,
      let r := bgRiemannR a γ ρBar uBar α p.1 + m_ibvp p 0
      let s := bgRiemannS a γ ρBar uBar α p.1 + m_ibvp p 1
      (uBar - isenSoundSpeed a γ ρBar) / 2 ≤ lambda1OfRiemann γ r s ∧
      lambda1OfRiemann γ r s < lambda2OfRiemann γ r s)
    (hm_ibvp_bc1 : MemBC1On
      (rectStripDomain 0 (L / ((uBar - isenSoundSpeed a γ ρBar) / 2) + 1) L) m_ibvp)
    (hm_ibvp_c1 : c1NormOn
      (rectStripDomain 0 (L / ((uBar - isenSoundSpeed a γ ρBar) / 2) + 1) L) m_ibvp ≤ B_ibvp) :
    let T₀ := L / ((uBar - isenSoundSpeed a γ ρBar) / 2)
    let m : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun p ↦ if p.1 ≤ T₀ then m_ibvp p else m_per p
    SatisfiesPerturbationPDEOn a γ ρBar uBar α (halfStripDomain L) m ∧
    (∀ x ∈ Icc 0 L, m (0, x) = 0) ∧
    (∀ t : ℝ, 0 ≤ t → m (t, 0) = m₀ t) ∧
    (∀ t x, T₀ < t → x ∈ Icc 0 L → m (t + P, x) = m (t, x)) ∧
    MemBC1On (halfStripDomain L) m ∧
    c1NormOn (halfStripDomain L) m ≤ max B_ibvp B_per := by
  let lam₀ : ℝ := (uBar - isenSoundSpeed a γ ρBar) / 2
  have hlam₀ : 0 < lam₀ := half_pos (sub_pos.mpr hsnc)
  let T₀ : ℝ := L / lam₀
  have hT₀ : 0 < T₀ := div_pos hL hlam₀
  let T₁ : ℝ := T₀ + 1
  have hT₁ : T₀ < T₁ := lt_add_one T₀
  have hT₁_pos : 0 < T₁ := hT₀.trans hT₁
  let Ω := halfStripDomain L
  let Ω_ibvp := rectStripDomain 0 T₁ L
  let Ω_per := rectStripDomain T₀ (T₀ + P) L
  have hΩ_ud : UniqueDiffOn ℝ Ω := uniqueDiffOn_halfStripDomain hL
  have hΩi_ud : UniqueDiffOn ℝ Ω_ibvp := uniqueDiffOn_rectStripDomain hT₁_pos hL
  have hΩp_ud : UniqueDiffOn ℝ Ω_per :=
    uniqueDiffOn_rectStripDomain (lt_add_of_pos_right T₀ hP) hL
  have hsub_i : Ω_ibvp ⊆ fullStripDomain L := fun p hp ↦ ⟨trivial, hp.2⟩
  have hm_per_rect : SatisfiesPerturbationPDEOn a γ ρBar uBar α Ω_ibvp m_per := by
    rw [satisfiesPerturbationPDEOn_def] at hm_per_pde ⊢
    refine ⟨hm_per_pde.1.mono hsub_i, fun p hp ↦ hm_per_pde.2.1 p (hsub_i hp), fun p hp ↦ ?_⟩
    have hmd :=
      (hm_per_pde.1.differentiableOn one_ne_zero p (hsub_i hp)).hasFDerivWithinAt.mono hsub_i
    rw [partialT_eq_of_hasFDerivWithinAt hΩi_ud hp hmd,
      partialX_eq_of_hasFDerivWithinAt hΩi_ud hp hmd]
    exact hm_per_pde.2.2 p (hsub_i hp)
  have hoverlap : ∀ t ∈ Icc T₀ T₁, ∀ x ∈ Icc 0 L, m_ibvp (t, x) = m_per (t, x) :=
    eq_on_overlap_of_same_boundary hL hlam₀ hT₁ hα.continuous hm_ibvp_pde hm_per_rect
      hm_ibvp_sup fun t ht ↦ (hm_ibvp_bd t ht).trans (hm_per_bd t).symm
  let m : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun p ↦ if p.1 ≤ T₀ then m_ibvp p else m_per p
  have hm_eq_ibvp : EqOn m m_ibvp Ω_ibvp := fun p hp ↦ by
    dsimp only [m]; split_ifs with hle
    · rfl
    · exact (hoverlap p.1 ⟨(not_le.mp hle).le, hp.1.2⟩ p.2 hp.2).symm
  have hm_eq_per : EqOn m m_per (Ioi T₀ ×ˢ Icc 0 L) := fun p hp ↦ by
    dsimp only [m]; simp [not_le.mpr hp.1]
  have hm_cd : ContDiffOn ℝ 1 m Ω := by
    intro p hp
    rcases lt_or_ge p.1 T₁ with hlt | hge
    · have hnhd : Ω_ibvp ∈ 𝓝[Ω] p :=
        mem_nhdsWithin.mpr ⟨Iio T₁ ×ˢ univ, isOpen_Iio.prod isOpen_univ, ⟨hlt, trivial⟩,
          fun q hq ↦ ⟨⟨hq.2.1, hq.1.1.le⟩, hq.2.2⟩⟩
      exact ((hm_ibvp_pde.1.congr hm_eq_ibvp) p ⟨⟨hp.1, hlt.le⟩, hp.2⟩).mono_of_mem_nhdsWithin hnhd
    · have hp_gt : T₀ < p.1 := lt_of_lt_of_le hT₁ hge
      have hnhd : (Ioi T₀ ×ˢ Icc 0 L) ∈ 𝓝[Ω] p :=
        mem_nhdsWithin.mpr ⟨Ioi T₀ ×ˢ univ, isOpen_Ioi.prod isOpen_univ, ⟨hp_gt, trivial⟩,
          fun q hq ↦ ⟨hq.1.1, hq.2.2⟩⟩
      have hm_per_sub : ContDiffOn ℝ 1 m_per (Ioi T₀ ×ˢ Icc 0 L) :=
        hm_per_pde.1.mono (fun _ hq ↦ ⟨trivial, hq.2⟩)
      exact ((hm_per_sub.congr hm_eq_per) p
        ⟨Set.mem_Ioi.mpr hp_gt, hp.2⟩).mono_of_mem_nhdsWithin hnhd
  have hm_deriv_ibvp : ∀ p ∈ Ω, p.1 < T₁ →
      partialT Ω m p = partialT Ω_ibvp m_ibvp p ∧ partialX Ω m p = partialX Ω_ibvp m_ibvp p := by
    intro p hp hlt
    have hp_i : p ∈ Ω_ibvp := ⟨⟨hp.1, hlt.le⟩, hp.2⟩
    have hnhd : Ω_ibvp ∈ 𝓝[Ω] p :=
      mem_nhdsWithin.mpr ⟨Iio T₁ ×ˢ univ, isOpen_Iio.prod isOpen_univ, ⟨hlt, trivial⟩,
        fun q hq ↦ ⟨⟨hq.2.1, hq.1.1.le⟩, hq.2.2⟩⟩
    have hmd_Ω : HasFDerivWithinAt m (fderivWithin ℝ m_ibvp Ω_ibvp p) Ω p :=
      ((hm_ibvp_pde.1.differentiableOn one_ne_zero p hp_i).hasFDerivWithinAt.congr_of_eventuallyEq
        (eventuallyEq_of_mem self_mem_nhdsWithin hm_eq_ibvp)
        (hm_eq_ibvp hp_i)).mono_of_mem_nhdsWithin hnhd
    exact ⟨partialT_eq_of_hasFDerivWithinAt hΩ_ud hp hmd_Ω,
      partialX_eq_of_hasFDerivWithinAt hΩ_ud hp hmd_Ω⟩
  have hm_deriv_per : ∀ p ∈ Ω, T₀ < p.1 →
      partialT Ω m p = partialT (fullStripDomain L) m_per p ∧
      partialX Ω m p = partialX (fullStripDomain L) m_per p := by
    intro p hp hgt
    have hp_f : p ∈ fullStripDomain L := ⟨trivial, hp.2⟩
    have hnhd : (Ioi T₀ ×ˢ Icc 0 L) ∈ 𝓝[Ω] p :=
      mem_nhdsWithin.mpr ⟨Ioi T₀ ×ˢ univ, isOpen_Ioi.prod isOpen_univ, ⟨hgt, trivial⟩,
        fun q hq ↦ ⟨hq.1.1, hq.2.2⟩⟩
    have hmd_f := (hm_per_pde.1.differentiableOn one_ne_zero p hp_f).hasFDerivWithinAt
    have hmd_sub : HasFDerivWithinAt m_per (fderivWithin ℝ m_per (fullStripDomain L) p)
        (Ioi T₀ ×ˢ Icc 0 L) p :=
      hmd_f.mono (fun _ hq ↦ ⟨trivial, hq.2⟩)
    have hmd_Ω : HasFDerivWithinAt m (fderivWithin ℝ m_per (fullStripDomain L) p) Ω p :=
      (hmd_sub.congr_of_eventuallyEq
        (eventuallyEq_of_mem self_mem_nhdsWithin hm_eq_per)
        (hm_eq_per ⟨Set.mem_Ioi.mpr hgt, hp.2⟩)).mono_of_mem_nhdsWithin hnhd
    exact ⟨partialT_eq_of_hasFDerivWithinAt hΩ_ud hp hmd_Ω,
      partialX_eq_of_hasFDerivWithinAt hΩ_ud hp hmd_Ω⟩
  have hm_pde : SatisfiesPerturbationPDEOn a γ ρBar uBar α Ω m := by
    rw [satisfiesPerturbationPDEOn_def]
    refine ⟨hm_cd, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
    · rcases lt_or_ge p.1 T₁ with hlt | hge
      · have hp_i : p ∈ Ω_ibvp := ⟨⟨hp.1, hlt.le⟩, hp.2⟩
        rw [hm_eq_ibvp hp_i]; exact hm_ibvp_pde.2.1 p hp_i
      · have hp_gt : T₀ < p.1 := lt_of_lt_of_le hT₁ hge
        rw [hm_eq_per ⟨Set.mem_Ioi.mpr hp_gt, hp.2⟩]; exact hm_per_pde.2.1 p ⟨trivial, hp.2⟩
    · rcases lt_or_ge p.1 T₁ with hlt | hge
      · have hp_i : p ∈ Ω_ibvp := ⟨⟨hp.1, hlt.le⟩, hp.2⟩
        obtain ⟨hT, hX⟩ := hm_deriv_ibvp p hp hlt
        rw [hT, hX, hm_eq_ibvp hp_i]; exact hm_ibvp_pde.2.2 p hp_i
      · have hp_gt : T₀ < p.1 := lt_of_lt_of_le hT₁ hge
        obtain ⟨hT, hX⟩ := hm_deriv_per p hp hp_gt
        rw [hT, hX, hm_eq_per ⟨Set.mem_Ioi.mpr hp_gt, hp.2⟩]; exact hm_per_pde.2.2 p ⟨trivial, hp.2⟩
  have hm_init : ∀ x ∈ Icc 0 L, m (0, x) = 0 := fun x hx ↦ by
    simp only [m, hT₀.le, ↓reduceIte]; exact hm_ibvp_init x hx
  have hm_bd : ∀ t : ℝ, 0 ≤ t → m (t, 0) = m₀ t := fun t ht ↦ by
    dsimp only [m]; split_ifs with hle
    · exact hm_ibvp_bd t ⟨ht, hle.trans hT₁.le⟩
    · exact hm_per_bd t
  have hm_per_t : ∀ t x, T₀ < t → x ∈ Icc 0 L → m (t + P, x) = m (t, x) := fun t x ht hx ↦ by
    have htP : T₀ < t + P := by linarith
    rw [hm_eq_per ⟨Set.mem_Ioi.mpr htP, hx⟩, hm_eq_per ⟨Set.mem_Ioi.mpr ht, hx⟩]
    exact hm_per_per x hx t
  have hm_bnd : ∀ p ∈ Ω,
      ‖m p‖ + ‖partialT Ω m p‖ + ‖partialX Ω m p‖ ≤ max B_ibvp B_per := by
    intro p hp
    rcases lt_or_ge p.1 T₁ with hlt | hge
    · have hp_i : p ∈ Ω_ibvp := ⟨⟨hp.1, hlt.le⟩, hp.2⟩
      obtain ⟨hT, hX⟩ := hm_deriv_ibvp p hp hlt
      rw [hm_eq_ibvp hp_i, hT, hX]
      exact (norm_add_partials_le_c1NormOn hm_ibvp_bc1 hp_i).trans
        (hm_ibvp_c1.trans (le_max_left _ _))
    · have hp_gt : T₀ < p.1 := lt_of_lt_of_le hT₁ hge
      obtain ⟨hT, hX⟩ := hm_deriv_per p hp hp_gt
      rw [hm_eq_per ⟨Set.mem_Ioi.mpr hp_gt, hp.2⟩, hT, hX]
      let n : ℤ := ⌊(p.1 - T₀) / P⌋
      let t' : ℝ := p.1 - (n : ℝ) * P
      have hdiv_nn : 0 ≤ (p.1 - T₀) / P := div_nonneg (sub_nonneg.mpr hp_gt.le) hP.le
      have hn_le : (n : ℝ) ≤ (p.1 - T₀) / P := Int.floor_le _
      have hlt_n1 : (p.1 - T₀) / P < (n : ℝ) + 1 := Int.lt_floor_add_one _
      have ht'_mem : t' ∈ Icc T₀ (T₀ + P) := by
        refine ⟨?_, ?_⟩
        · rw [le_div_iff₀ hP] at hn_le; dsimp only [t']; linarith
        · rw [div_lt_iff₀ hP] at hlt_n1; dsimp only [t']; linarith
      have hp'_p : (t', p.2) ∈ Ω_per := ⟨ht'_mem, hp.2⟩
      have hp'_f : (t', p.2) ∈ fullStripDomain L := ⟨trivial, hp.2⟩
      have hshift_eq : EqOn m_per (fun q : ℝ × ℝ ↦ m_per (q.1 + (n : ℝ) * P, q.2))
          (fullStripDomain L) := fun q hq ↦ by
        have hz := Function.Periodic.zsmul (hm_per_per q.2 hq.2) n q.1
        rw [zsmul_eq_mul] at hz
        exact hz.symm
      have hshift_pt : m_per p = m_per (t', p.2) := by
        have heq : p = (t' + (n : ℝ) * P, p.2) := Prod.ext (by dsimp only [t']; ring) rfl
        rw [heq]
        have hz := Function.Periodic.zsmul (hm_per_per p.2 hp.2) n t'
        rwa [zsmul_eq_mul] at hz
      have hmd_f := (hm_per_pde.1.differentiableOn one_ne_zero p ⟨trivial, hp.2⟩).hasFDerivWithinAt
      have hmd_p := (hm_per_pde.1.differentiableOn one_ne_zero (t', p.2) hp'_f).hasFDerivWithinAt
      have hshift_der :
          fderivWithin ℝ m_per (fullStripDomain L) (t', p.2) =
            fderivWithin ℝ m_per (fullStripDomain L) p := by
        have hcomp_d : HasFDerivWithinAt (fun q : ℝ × ℝ ↦ m_per (q.1 + (n : ℝ) * P, q.2))
            (fderivWithin ℝ m_per (fullStripDomain L) p) (fullStripDomain L) (t', p.2) := by
          have hp_eq : (t' + (n : ℝ) * P, p.2) = p := Prod.ext (by dsimp only [t']; ring) rfl
          have haff : HasFDerivAt (fun q : ℝ × ℝ ↦ (q.1 + (n : ℝ) * P, q.2))
              (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (t', p.2) := by
            have hf1 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 + (n : ℝ) * P)
                (ContinuousLinearMap.fst ℝ ℝ ℝ) (t', p.2) :=
              (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (t', p.2))).add_const ((n : ℝ) * P)
            have hf2 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2)
                (ContinuousLinearMap.snd ℝ ℝ ℝ) (t', p.2) :=
              hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (t', p.2))
            simpa using hf1.prodMk hf2
          have hmd_f' : HasFDerivWithinAt m_per (fderivWithin ℝ m_per (fullStripDomain L) p)
              (fullStripDomain L) (t' + (n : ℝ) * P, p.2) := hp_eq ▸ hmd_f
          have hmaps : MapsTo (fun q : ℝ × ℝ ↦ (q.1 + (n : ℝ) * P, q.2))
              (fullStripDomain L) (fullStripDomain L) := fun _ hq ↦ ⟨trivial, hq.2⟩
          exact (hmd_f'.comp (t', p.2) haff.hasFDerivWithinAt hmaps).congr_fderiv
            (ContinuousLinearMap.comp_id _)
        have hcomp_d' := hcomp_d.congr_of_eventuallyEq
          (eventuallyEq_of_mem self_mem_nhdsWithin hshift_eq) (hshift_eq hp'_f)
        exact hcomp_d'.fderivWithin (uniqueDiffOn_fullStripDomain hL _ hp'_f)
      have hT_eq : partialT (fullStripDomain L) m_per p = partialT Ω_per m_per (t', p.2) := by
        rw [partialT_def, ← hshift_der,
          ← partialT_eq_of_hasFDerivWithinAt hΩp_ud hp'_p (hmd_p.mono fun _ hq ↦ ⟨trivial, hq.2⟩)]
      have hX_eq : partialX (fullStripDomain L) m_per p = partialX Ω_per m_per (t', p.2) := by
        rw [partialX_def, ← hshift_der,
          ← partialX_eq_of_hasFDerivWithinAt hΩp_ud hp'_p (hmd_p.mono fun _ hq ↦ ⟨trivial, hq.2⟩)]
      rw [hshift_pt, hT_eq, hX_eq]
      exact (norm_add_partials_le_c1NormOn hm_per_bc1 hp'_p).trans
        (hm_per_c1.trans (le_max_right _ _))
  obtain ⟨hm_bc1, hm_c1⟩ :=
    memBC1On_and_c1NormOn_le_of_bound hm_cd (le_trans hB_ibvp (le_max_left _ _)) hm_bnd
  exact ⟨hm_pde, hm_init, hm_bd, hm_per_t, hm_bc1, hm_c1⟩

private lemma euclidean2_abs_apply_le (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    |v i| ≤ ‖v‖ := by
  have hsq : |v i| ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    fin_cases i
    · exact le_add_of_nonneg_right (sq_nonneg _)
    · exact le_add_of_nonneg_left (sq_nonneg _)
  exact (pow_le_pow_iff_left₀ (abs_nonneg _) (norm_nonneg _) two_ne_zero).1 hsq

private lemma euler_solution_from_perturbation_bc1 {a γ L P ρBar uBar : ℝ}
    (ha : 0 < a) (hγ : 1 < γ) (hL : 0 < L) (hρBar : 0 < ρBar)
    {α : ℝ → ℝ} (hα : IsAdmissibleForcing P α) :
    ∃ δ_m > 0, δ_m ≤ isenSoundSpeed a γ ρBar / (2 * (γ - 1)) ∧ ∃ C_eu > 0,
      ∀ {T₀ : ℝ} {ρL uL : ℝ → ℝ} {m : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)},
        (∀ t : ℝ, 0 ≤ t → 0 < ρL t) →
        SatisfiesPerturbationPDEOn a γ ρBar uBar α (halfStripDomain L) m →
        (∀ x ∈ Icc 0 L, m (0, x) = 0) →
        (∀ t : ℝ, 0 ≤ t → m (t, 0) =
          vec2OfComponents (riemannBoundaryR a γ ρL uL t - bgRiemannR a γ ρBar uBar α t)
            (riemannBoundaryS a γ ρL uL t - bgRiemannS a γ ρBar uBar α t)) →
        (∀ t x, T₀ < t → x ∈ Icc 0 L → m (t + P, x) = m (t, x)) →
        MemBC1On (halfStripDomain L) m →
        c1NormOn (halfStripDomain L) m ≤ δ_m →
        ∃ ρ u : ℝ × ℝ → ℝ,
          SatisfiesNonhomogEulerIBVP a γ L ρBar uBar α ρL uL ρ u ∧
          (∀ p ∈ halfStripDomain L, 0 < ρ p ∧ isenSoundSpeed a γ (ρ p) < u p) ∧
          (∀ t x, T₀ < t → x ∈ Icc 0 L →
            ρ (t + P, x) = ρ (t, x) ∧ u (t + P, x) = u (t, x)) ∧
          MemBC1On (halfStripDomain L) (fun p ↦ ρ p - ρBar) ∧
          MemBC1On (halfStripDomain L) (fun p ↦ u p - bgVelocity uBar α p.1) ∧
          c1NormOn (halfStripDomain L) (fun p ↦ ρ p - ρBar) +
            c1NormOn (halfStripDomain L) (fun p ↦ u p - bgVelocity uBar α p.1) ≤
            C_eu * c1NormOn (halfStripDomain L) m := by
  let cBar : ℝ := isenSoundSpeed a γ ρBar
  have hcBar_pos : 0 < cBar := isenSoundSpeed_pos ha (zero_lt_one.trans hγ) hρBar
  let R_z : ℝ := cBar / (γ - 1)
  have hRz_pos : 0 < R_z := div_pos hcBar_pos (sub_pos.mpr hγ)
  let hk_pos : 0 < Real.sqrt (a * γ) := Real.sqrt_pos.mpr (mul_pos ha (by linarith))
  let ψ : ℝ → ℝ := fun z ↦ ((cBar + ((γ - 1) / 2) * z) / Real.sqrt (a * γ)) ^ (2 / (γ - 1)) - ρBar
  have hψ0 : ψ 0 = 0 := by
    dsimp only [ψ, cBar]
    rw [mul_zero, add_zero, isenSoundSpeed_def,
      mul_div_cancel_left₀ _ hk_pos.ne', ← Real.rpow_mul hρBar.le]
    have h1 : ((γ - 1) / 2) * (2 / (γ - 1)) = 1 := by
      field_simp [(sub_pos.mpr hγ).ne']
    rw [h1, Real.rpow_one, sub_self]
  have hψ_cd2 : ContDiffOn ℝ 2 ψ (Icc (-(3 * R_z / 2)) (3 * R_z / 2)) := by
    have hpos : ∀ z ∈ Icc (-(3 * R_z / 2)) (3 * R_z / 2),
        (cBar + ((γ - 1) / 2) * z) / Real.sqrt (a * γ) ≠ 0 :=
      fun z hz ↦ by
        have h1 : 0 < cBar + ((γ - 1) / 2) * z := by
          have hge := mul_le_mul_of_nonneg_left hz.1 (div_nonneg (sub_pos.mpr hγ).le two_pos.le)
          have hmul : ((γ - 1) / 2) * (-(3 * R_z / 2)) = -(3 * cBar / 4) := by
            dsimp only [R_z]; field_simp [(sub_pos.mpr hγ).ne']; ring
          linarith
        exact (div_pos h1 hk_pos).ne'
    exact (((contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id)).div_const
      _).rpow_const_of_ne hpos).sub contDiffOn_const
  have hψ_cd : ContDiffOn ℝ 2 ψ (Icc (-R_z) R_z) :=
    hψ_cd2.mono (Icc_subset_Icc (by linarith) (by linarith))
  obtain ⟨M_ψ, hMψ_pos, hψ_bd_oo⟩ :=
    exists_c2_bound_Icc (by linarith : -(3 * R_z / 2) < 3 * R_z / 2) hψ_cd2
  have hψ_bd : ∀ z ∈ Icc (-R_z) R_z, |deriv ψ z| ≤ M_ψ ∧ |iteratedDeriv 2 ψ z| ≤ M_ψ :=
    fun z hy ↦ hψ_bd_oo z ⟨by linarith [hy.1], by linarith [hy.2]⟩
  let δ_m : ℝ := R_z / 4
  let C_eu : ℝ := 2 * M_ψ + 2
  have hδ_le : δ_m ≤ isenSoundSpeed a γ ρBar / (2 * (γ - 1)) := by
    have h1 : δ_m ≤ R_z / 2 := by dsimp only [δ_m]; linarith
    have h2 : R_z / 2 = isenSoundSpeed a γ ρBar / (2 * (γ - 1)) := by
      dsimp only [R_z, cBar]; field_simp [(sub_pos.mpr hγ).ne']
    exact h1.trans_eq h2
  refine ⟨δ_m, by positivity, hδ_le,
    C_eu, by positivity, fun {T₀ ρL uL m} hρL hm_pde hm_init hm_bd hm_per hm_bc1 hm_c1 ↦ ?_⟩
  let r : ℝ × ℝ → ℝ := fun q ↦ bgRiemannR a γ ρBar uBar α q.1 + m q 0
  let s : ℝ × ℝ → ℝ := fun q ↦ bgRiemannS a γ ρBar uBar α q.1 + m q 1
  obtain ⟨hr_ibvp, hsup_rs⟩ :=
    satisfiesRiemannIBVP_of_satisfiesPerturbationPDEOn hL hα.continuous hm_pde hm_init hm_bd
  let Ω := halfStripDomain L
  have hΩ_ud : UniqueDiffOn ℝ Ω := uniqueDiffOn_halfStripDomain hL
  let m0 : ℝ × ℝ → ℝ := fun q ↦ m q 0
  let m1 : ℝ × ℝ → ℝ := fun q ↦ m q 1
  have hm0_cd : ContDiffOn ℝ 1 m0 Ω := contDiffOn_coord_of_euclidean2 hm_pde.1 0
  have hm1_cd : ContDiffOn ℝ 1 m1 Ω := contDiffOn_coord_of_euclidean2 hm_pde.1 1
  let B_m : ℝ := c1NormOn Ω m
  have hBm_nn : 0 ≤ B_m := c1NormOn_nonneg Ω m
  have hcomp_bd : ∀ p ∈ Ω,
      |m0 p| + |partialT Ω m0 p| + |partialX Ω m0 p| ≤ B_m ∧
      |m1 p| + |partialT Ω m1 p| + |partialX Ω m1 p| ≤ B_m := by
    intro p hp
    have hmd := hm_pde.1.differentiableOn one_ne_zero p hp
    have hall := norm_add_partials_le_c1NormOn hm_bc1 hp
    have h0 : |m0 p| ≤ ‖m p‖ := euclidean2_abs_apply_le (m p) 0
    have h1 : |m1 p| ≤ ‖m p‖ := euclidean2_abs_apply_le (m p) 1
    have hT0 : |partialT Ω m0 p| ≤ ‖partialT Ω m p‖ := by
      dsimp only [m0]; rw [← partialT_euclidean2_apply hΩ_ud hp hmd 0]
      exact euclidean2_abs_apply_le _ 0
    have hT1 : |partialT Ω m1 p| ≤ ‖partialT Ω m p‖ := by
      dsimp only [m1]; rw [← partialT_euclidean2_apply hΩ_ud hp hmd 1]
      exact euclidean2_abs_apply_le _ 1
    have hX0 : |partialX Ω m0 p| ≤ ‖partialX Ω m p‖ := by
      dsimp only [m0]; rw [← partialX_euclidean2_apply hΩ_ud hp hmd 0]
      exact euclidean2_abs_apply_le _ 0
    have hX1 : |partialX Ω m1 p| ≤ ‖partialX Ω m p‖ := by
      dsimp only [m1]; rw [← partialX_euclidean2_apply hΩ_ud hp hmd 1]
      exact euclidean2_abs_apply_le _ 1
    exact ⟨by dsimp only [B_m]; linarith, by dsimp only [B_m]; linarith⟩
  let zFn : ℝ × ℝ → ℝ := fun q ↦ m1 q - m0 q
  have hz_cd : ContDiffOn ℝ 1 zFn Ω := hm1_cd.sub hm0_cd
  have hz_mem : ∀ p ∈ Ω, zFn p ∈ Ioo (-R_z) R_z := fun p hp ↦ by
    have h0 := (hcomp_bd p hp).1; have h1 := (hcomp_bd p hp).2
    have hsum : B_m ≤ R_z / 4 := hm_c1
    have habs : |zFn p| ≤ R_z / 2 := by
      dsimp only [zFn]
      have h2B : |m1 p| + |m0 p| ≤ 2 * B_m := by
        linarith [abs_nonneg (partialT Ω m0 p), abs_nonneg (partialX Ω m0 p),
          abs_nonneg (partialT Ω m1 p), abs_nonneg (partialX Ω m1 p)]
      calc |m1 p - m0 p| ≤ |m1 p| + |m0 p| := abs_sub _ _
        _ ≤ 2 * B_m := h2B
        _ ≤ 2 * (R_z / 4) := mul_le_mul_of_nonneg_left hsum two_pos.le
        _ = R_z / 2 := by ring
    exact abs_lt.mp (habs.trans_lt (half_lt_self hRz_pos))
  have hrs_lt : ∀ p ∈ halfStripDomain L, r p < s p := fun p hp ↦ by
    have hzp := (hz_mem p hp).1
    have hsr : s p - r p = 2 * R_z + zFn p := by
      dsimp only [r, s, zFn, R_z, cBar]
      have hbg := bgRiemannS_sub_bgRiemannR a γ ρBar uBar α p.1
      linear_combination hbg
    linarith
  obtain ⟨heuler, hρ_pos⟩ :=
    satisfiesNonhomogEulerIBVP_of_satisfiesRiemannIBVP ha hγ hL hρBar.le
      (fun t ht ↦ (hρL t ht).le) hr_ibvp hrs_lt
  let ρ : ℝ × ℝ → ℝ := fun q ↦ densityOfRiemann a γ (r q) (s q)
  let u : ℝ × ℝ → ℝ := fun q ↦ velocityOfRiemann (r q) (s q)
  have hsup_eu : ∀ p ∈ Ω, 0 < ρ p ∧ isenSoundSpeed a γ (ρ p) < u p := fun p hp ↦ by
    refine ⟨hρ_pos p hp, ?_⟩
    have hl1 := (hsup_rs p hp).1
    rw [lambda1OfRiemann_eq_velocity_sub_soundSpeed,
      ← isenSoundSpeed_densityOfRiemann ha hγ (hrs_lt p hp)] at hl1
    dsimp only [ρ, u]; linarith
  have hper_eu : ∀ t x, T₀ < t → x ∈ Icc 0 L →
      ρ (t + P, x) = ρ (t, x) ∧ u (t + P, x) = u (t, x) := fun t x ht hx ↦ by
    have hmp := hm_per t x ht hx
    have hrp : r (t + P, x) = r (t, x) := by
      dsimp only [r]; rw [bgRiemannR_periodic hα a γ ρBar uBar t, congrArg (fun v ↦ v 0) hmp]
    have hsp : s (t + P, x) = s (t, x) := by
      dsimp only [s]; rw [bgRiemannS_periodic hα a γ ρBar uBar t, congrArg (fun v ↦ v 1) hmp]
    exact ⟨by dsimp only [ρ]; rw [hrp, hsp], by dsimp only [u]; rw [hrp, hsp]⟩
  have hu_eq : (fun p ↦ u p - bgVelocity uBar α p.1) = fun p ↦ m0 p + m1 p := by
    ext p; dsimp only [u, r, s, m0, m1]
    rw [velocityOfRiemann_def, bgRiemannR_eq_half_sub, bgRiemannS_eq_half_add]; ring
  have hu_bnd : ∀ p ∈ Ω,
      ‖u p - bgVelocity uBar α p.1‖ +
      ‖partialT Ω (fun q ↦ u q - bgVelocity uBar α q.1) p‖ +
      ‖partialX Ω (fun q ↦ u q - bgVelocity uBar α q.1) p‖ ≤ 2 * B_m := by
    intro p hp
    have hu_pt : u p - bgVelocity uBar α p.1 = m0 p + m1 p := congrFun hu_eq p
    rw [hu_pt, hu_eq]
    have hd0 := hm0_cd.differentiableOn one_ne_zero p hp
    have hd1 := hm1_cd.differentiableOn one_ne_zero p hp
    rw [partialT_add hΩ_ud hp hd0 hd1, partialX_add hΩ_ud hp hd0 hd1]
    simp only [Real.norm_eq_abs]
    linarith [abs_add_le (m0 p) (m1 p), abs_add_le (partialT Ω m0 p) (partialT Ω m1 p),
      abs_add_le (partialX Ω m0 p) (partialX Ω m1 p), (hcomp_bd p hp).1, (hcomp_bd p hp).2]
  obtain ⟨hu_bc1, hu_c1⟩ :=
    memBC1On_and_c1NormOn_le_of_bound (by rw [hu_eq]; exact hm0_cd.add hm1_cd)
      (by positivity) hu_bnd
  have hρ_eq : (fun p ↦ ρ p - ρBar) = fun p ↦ ψ (zFn p) := by
    ext p
    have hsr : s p - r p = (2 / (γ - 1)) * cBar + zFn p := by
      dsimp only [r, s, zFn, cBar]
      have hbg := bgRiemannS_sub_bgRiemannR a γ ρBar uBar α p.1
      linear_combination hbg
    have hsc : soundSpeedOfRiemann γ (r p) (s p) = cBar + ((γ - 1) / 2) * zFn p := by
      rw [soundSpeedOfRiemann_def, hsr]; field_simp [(sub_pos.mpr hγ).ne']
    dsimp only [ρ, ψ]
    rw [densityOfRiemann_def, hsc]
  have hψ_lip : ∀ z ∈ Ioo (-R_z) R_z, |ψ z| ≤ M_ψ * |z| := fun z hz ↦ by
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
      (fun w hw ↦ ((hψ_cd w (Ioo_subset_Icc_self hw)).contDiffAt
        (Icc_mem_nhds hw.1 hw.2)).differentiableAt (by norm_num))
      (fun w hw ↦ by rw [Real.norm_eq_abs]; exact (hψ_bd w (Ioo_subset_Icc_self hw)).1)
      (convex_Ioo (-R_z) R_z) ⟨neg_lt_zero.mpr hRz_pos, hRz_pos⟩ hz
    simpa [hψ0, Real.norm_eq_abs] using h
  have hρ_bnd : ∀ p ∈ Ω,
      ‖ρ p - ρBar‖ + ‖partialT Ω (fun q ↦ ρ q - ρBar) p‖ +
      ‖partialX Ω (fun q ↦ ρ q - ρBar) p‖ ≤ 2 * M_ψ * B_m := by
    intro p hp
    have hρ_pt : ρ p - ρBar = ψ (zFn p) := congrFun hρ_eq p
    rw [hρ_pt, hρ_eq]
    have hzp := hz_mem p hp
    have hψd : HasDerivAt ψ (deriv ψ (zFn p)) (zFn p) :=
      ((hψ_cd (zFn p) (Ioo_subset_Icc_self hzp)).contDiffAt
        (Icc_mem_nhds hzp.1 hzp.2)).differentiableAt (by norm_num) |>.hasDerivAt
    have hzd := hz_cd.differentiableOn one_ne_zero p hp
    have hd0 := hm0_cd.differentiableOn one_ne_zero p hp
    have hd1 := hm1_cd.differentiableOn one_ne_zero p hp
    rw [partialT_comp_scalar hΩ_ud hp hψd hzd, partialX_comp_scalar hΩ_ud hp hψd hzd]
    have hzT : partialT Ω zFn p = partialT Ω m1 p - partialT Ω m0 p :=
      partialT_sub hΩ_ud hp hd1 hd0
    have hzX : partialX Ω zFn p = partialX Ω m1 p - partialX Ω m0 p :=
      partialX_sub hΩ_ud hp hd1 hd0
    rw [hzT, hzX]
    simp only [Real.norm_eq_abs, abs_mul]
    have hM := (hψ_bd (zFn p) (Ioo_subset_Icc_self hzp)).1
    have h0 := (hcomp_bd p hp).1; have h1 := (hcomp_bd p hp).2
    have hsum : |zFn p| + |partialT Ω m1 p - partialT Ω m0 p| +
        |partialX Ω m1 p - partialX Ω m0 p| ≤ 2 * B_m := by
      dsimp only [zFn]
      linarith [abs_sub (m1 p) (m0 p), abs_sub (partialT Ω m1 p) (partialT Ω m0 p),
        abs_sub (partialX Ω m1 p) (partialX Ω m0 p)]
    calc |ψ (zFn p)| + |deriv ψ (zFn p)| * |partialT Ω m1 p - partialT Ω m0 p| +
          |deriv ψ (zFn p)| * |partialX Ω m1 p - partialX Ω m0 p|
        ≤ M_ψ * |zFn p| + M_ψ * |partialT Ω m1 p - partialT Ω m0 p| +
          M_ψ * |partialX Ω m1 p - partialX Ω m0 p| := by
          nlinarith [hψ_lip (zFn p) hzp, abs_nonneg (partialT Ω m1 p - partialT Ω m0 p),
            abs_nonneg (partialX Ω m1 p - partialX Ω m0 p)]
      _ = M_ψ * (|zFn p| + |partialT Ω m1 p - partialT Ω m0 p| +
            |partialX Ω m1 p - partialX Ω m0 p|) := by ring
      _ ≤ M_ψ * (2 * B_m) := mul_le_mul_of_nonneg_left hsum hMψ_pos.le
      _ = 2 * M_ψ * B_m := by ring
  have hρ_cd : ContDiffOn ℝ 1 (fun p ↦ ρ p - ρBar) Ω := by
    rw [hρ_eq]
    have hψ1 : ContDiffOn ℝ 1 ψ (Icc (-R_z) R_z) := hψ_cd.of_le one_le_two
    exact hψ1.comp hz_cd (fun p hp ↦ Ioo_subset_Icc_self (hz_mem p hp))
  obtain ⟨hρ_bc1, hρ_c1⟩ :=
    memBC1On_and_c1NormOn_le_of_bound hρ_cd (by positivity) hρ_bnd
  refine ⟨ρ, u, heuler, hsup_eu, hper_eu, hρ_bc1, hu_bc1, ?_⟩
  dsimp only [C_eu, B_m]; linarith

end GluingAndRecovery

/-! ### 3. Theorem 1.1 and Explicit Non-Degenerate Supersonic Witness -/

section Theorem11

/-- Global existence, post-transient time-periodicity, bounded-$C^1$ stability, and uniqueness for
the 1D nonhomogeneous isentropic compressible Euler initial-boundary value problem: for any
polytropic gas ($a > 0$, $\gamma > 1$) on $[0, \infty) \times [0, L]$ ($L > 0$), supersonic
background state $(\underline{\rho}, \underline{u})$ with
$\underline{u} > \underline{c} := \sqrt{a\gamma}\underline{\rho}^{(\gamma-1)/2}$, and
$P$-periodic admissible forcing $\alpha$ ($P > 0$), there exist $\varepsilon_0 > 0$, $T_0 > 0$,
and $C_0 > 0$ such that for any $\varepsilon \le \varepsilon_0$ and any continuous $P$-periodic
$H^2(0, P)$ boundary data $(\rho_l, u_l)$ satisfying zero- and first-order compatibility at
$(0, 0)$ and $\|\rho_l - \underline{\rho}\|_{H^2(0, P)} + \|u_l - u_\alpha\|_{H^2(0, P)} \le
\varepsilon$, the initial-boundary value problem admits a unique classical supersonic solution
$(\rho, u) \in C^1([0, \infty) \times [0, L])$ satisfying:
1. $P$-periodicity in time ($\rho(t + P, x) = \rho(t, x)$ and $u(t + P, x) = u(t, x)$ for all
   $t > T_0$ and $x \in [0, L]$);
2. uniform smallness in $BC^1([0, \infty) \times [0, L])$,
   $\|\rho - \underline{\rho}\|_{C^1} + \|u - u_\alpha\|_{C^1} \le C_0 \varepsilon$. -/
theorem theorem1_1_main {a γ L P ρBar uBar : ℝ}
    (ha : 0 < a) (hγ : 1 < γ) (hL : 0 < L) (hP : 0 < P)
    (hρBar : 0 < ρBar) (huBar : 0 < uBar)
    (hsnc : isenSoundSpeed a γ ρBar < uBar)
    {α : ℝ → ℝ} (hα : IsAdmissibleForcing P α) :
    ∃ ε₀ > 0, ∃ T₀ > 0, ∃ C₀ > 0,
      ∀ {ε : ℝ}, ε ≤ ε₀ →
      ∀ {ρL uL : ℝ → ℝ}
        (w_ρ w_u : TauCeti.Wkp volume (intervalOpens 0 P) 2 2),
        Continuous ρL → Continuous uL →
        Function.Periodic ρL P → Function.Periodic uL P →
        ρL 0 = ρBar → uL 0 = uBar →
        HasDerivAt ρL 0 0 → HasDerivAt uL (α 0 * uBar) 0 →
        (TauCeti.Wkp.value 2 w_ρ =ᵐ[volume.restrict (Ioo 0 P)] fun t ↦ ρL t - ρBar) →
        (TauCeti.Wkp.value 2 w_u =ᵐ[volume.restrict (Ioo 0 P)]
          fun t ↦ uL t - bgVelocity uBar α t) →
        ‖w_ρ‖ + ‖w_u‖ ≤ ε →
        ∃ ρ u : ℝ × ℝ → ℝ,
          SatisfiesNonhomogEulerIBVP a γ L ρBar uBar α ρL uL ρ u ∧
          (∀ p ∈ halfStripDomain L, 0 < ρ p ∧ isenSoundSpeed a γ (ρ p) < u p) ∧
          (∀ t x, T₀ < t → x ∈ Icc 0 L →
            ρ (t + P, x) = ρ (t, x) ∧ u (t + P, x) = u (t, x)) ∧
          MemBC1On (halfStripDomain L) (fun p ↦ ρ p - ρBar) ∧
          MemBC1On (halfStripDomain L) (fun p ↦ u p - bgVelocity uBar α p.1) ∧
          c1NormOn (halfStripDomain L) (fun p ↦ ρ p - ρBar) +
            c1NormOn (halfStripDomain L) (fun p ↦ u p - bgVelocity uBar α p.1) ≤
            C₀ * ε ∧
          ∀ {ρ' u' : ℝ × ℝ → ℝ},
            SatisfiesNonhomogEulerIBVP a γ L ρBar uBar α ρL uL ρ' u' →
            ∀ p ∈ halfStripDomain L, ρ' p = ρ p ∧ u' p = u p := by
  have : Fact (0 < P) := ⟨hP⟩
  let lam₀ : ℝ := (uBar - isenSoundSpeed a γ ρBar) / 2
  have hlam₀ : 0 < lam₀ := half_pos (sub_pos.mpr hsnc)
  let T₀ : ℝ := L / lam₀
  have hT₀ : 0 < T₀ := div_pos hL hlam₀
  let T₁ : ℝ := T₀ + 1
  have hT₁_gt : L / ((uBar - isenSoundSpeed a γ ρBar) / 2) < T₁ := by
    dsimp only [T₁, T₀, lam₀]; linarith
  have hT₁_pos : 0 < T₁ := hT₀.trans (lt_add_one T₀)
  obtain ⟨δ_bd, hδ_bd, C_bd, hC_bd, hconv⟩ :=
    boundary_data_to_circleSobolevTwo a γ (P := P) hρBar hα
  obtain ⟨ε_per, hε_per, C_per, hC_per, h_cauchy⟩ :=
    theorem4_1_periodic_cauchy (a := a) (γ := γ) (L := L) (P := P) (ρBar := ρBar) (uBar := uBar)
      ha hγ hL hρBar huBar hsnc hα
  obtain ⟨c_P, _, hc_P, _, hequiv_P⟩ := exists_periodicH2EnergySq_equiv P
  obtain ⟨C_c1_per, hC_c1_per, h_bc1_per⟩ :=
    memBC1On_rect_of_periodic_slice_solution (a := a) (γ := γ) (L := L) (Q := P)
      (ta := T₀) (tb := T₀ + P) (ρBar := ρBar) (uBar := uBar) (lam₀ := lam₀) (C_en := C_per)
      hL (lt_add_of_pos_right T₀ hP) hlam₀ hC_per hα
  obtain ⟨ε_ibvp, hε_ibvp, C_ibvp, hC_ibvp, h_ibvp⟩ :=
    theorem4_2_initial_boundary_bc1 ha hγ hL hP hρBar huBar hsnc hT₁_gt hα
  obtain ⟨δ_m, hδ_m, hδ_m_le, C_eu, hC_eu, h_eu⟩ :=
    euler_solution_from_perturbation_bc1 (uBar := uBar) ha hγ hL hρBar hα
  let k : ℕ := max 1 (Nat.ceil (T₁ / P))
  have hk1 : 1 ≤ k := le_max_left _ _
  let Q : ℝ := (k : ℝ) * P
  have hQ_pos : 0 < Q := mul_pos (Nat.cast_pos.mpr (by omega)) hP
  have : Fact (0 < Q) := ⟨hQ_pos⟩
  have hT₁Q : T₁ - 0 ≤ Q := by
    rw [sub_zero]
    have hceil : T₁ / P ≤ (Nat.ceil (T₁ / P) : ℝ) := Nat.le_ceil _
    have hle : (Nat.ceil (T₁ / P) : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_right 1 _
    rw [div_le_iff₀ hP] at hceil
    calc T₁ ≤ (Nat.ceil (T₁ / P) : ℝ) * P := hceil
      _ ≤ (k : ℝ) * P := mul_le_mul_of_nonneg_right hle hP.le
  have hcBar_pos : 0 < isenSoundSpeed a γ ρBar :=
    isenSoundSpeed_pos ha (zero_lt_one.trans hγ) hρBar
  let δ_rs : ℝ := isenSoundSpeed a γ ρBar / (γ - 1)
  have hδ_rs : 0 < δ_rs := div_pos hcBar_pos (sub_pos.mpr hγ)
  let K_sup : ℝ := circleEmbedConst 2 * Real.sqrt (C_per / c_P) + 1
  have hK_sup : 0 < K_sup := by
    have := mul_nonneg (circleEmbedConst_nonneg 2) (Real.sqrt_nonneg (C_per / c_P))
    dsimp only [K_sup]; linarith
  let ε_per' : ℝ := min ε_per ((δ_rs / 2) / K_sup)
  have hε_per' : 0 < ε_per' := lt_min hε_per (div_pos (half_pos hδ_rs) hK_sup)
  let K_per : ℝ := Real.sqrt C_bd
  let K_ibvp : ℝ := Real.sqrt ((k : ℝ) * C_bd)
  let K_m : ℝ := max (C_ibvp * K_ibvp) (C_c1_per * K_per)
  have hKm_pos : 0 < K_m := lt_max_of_lt_left (mul_pos hC_ibvp (Real.sqrt_pos.mpr (by positivity)))
  let ε₀ : ℝ := min (min δ_bd (ε_per' / K_per)) (min (ε_ibvp / K_ibvp) (δ_m / K_m))
  have hε₀ : 0 < ε₀ := lt_min
    (lt_min hδ_bd (div_pos hε_per' (Real.sqrt_pos.mpr hC_bd)))
    (lt_min (div_pos hε_ibvp (Real.sqrt_pos.mpr (by positivity))) (div_pos hδ_m hKm_pos))
  refine ⟨ε₀, hε₀, T₀, hT₀, C_eu * K_m, mul_pos hC_eu hKm_pos,
    fun {ε} hε_le {ρL uL} w_ρ w_u hρL_cont huL_cont hρL_per huL_per
      hρL0 huL0 hdρL0 hduL0 hw_ρ hw_u hw_norm ↦ ?_⟩
  have hε_nn : 0 ≤ ε := (add_nonneg (norm_nonneg w_ρ) (norm_nonneg w_u)).trans hw_norm
  have hρL_cd : ContDiff ℝ 1 ρL := by
    have hsub_cd : ContDiff ℝ 1 (fun t ↦ ρL t - ρBar) :=
      contDiff_one_of_periodic_wkp_two hP w_ρ (hρL_cont.sub continuous_const)
        (fun t ↦ congrArg (· - ρBar) (hρL_per t)) (hdρL0.differentiableAt.sub_const ρBar) hw_ρ
    have heq : ρL = fun t ↦ (ρL t - ρBar) + ρBar := funext fun t ↦ by ring
    rw [heq]; exact hsub_cd.add contDiff_const
  have huL_cd : ContDiff ℝ 1 uL := by
    have hbg_cd : ContDiff ℝ 1 (bgVelocity uBar α) := contDiff_one_bgVelocity hα.continuous uBar
    have hsub_cd : ContDiff ℝ 1 (fun t ↦ uL t - bgVelocity uBar α t) :=
      contDiff_one_of_periodic_wkp_two hP w_u (huL_cont.sub hbg_cd.continuous)
        (fun t ↦ by rw [huL_per t, bgVelocity_periodic hα uBar t])
        (hduL0.differentiableAt.sub (hasDerivAt_bgVelocity hα.continuous uBar 0).differentiableAt)
        hw_u
    have heq : uL = fun t ↦ (uL t - bgVelocity uBar α t) + bgVelocity uBar α t :=
      funext fun t ↦ by ring
    rw [heq]; exact hsub_cd.add hbg_cd
  have hsum_sq : ‖w_ρ‖ ^ 2 + ‖w_u‖ ^ 2 ≤ ε ^ 2 := by
    have h1 : ‖w_ρ‖ ^ 2 + ‖w_u‖ ^ 2 ≤ (‖w_ρ‖ + ‖w_u‖) ^ 2 := by
      nlinarith [norm_nonneg w_ρ, norm_nonneg w_u]
    exact h1.trans (pow_le_pow_left₀ (by positivity) hw_norm 2)
  have hε_bd : ‖w_ρ‖ ^ 2 + ‖w_u‖ ^ 2 ≤ δ_bd ^ 2 := hsum_sq.trans
    (pow_le_pow_left₀ hε_nn (hε_le.trans ((min_le_left _ _).trans (min_le_left _ _))) 2)
  obtain ⟨a₀₁, a₀₂, ha₀₁_real, ha₀₂_real, ha₀₁_eq, ha₀₂_eq, ha₀_en⟩ :=
    hconv w_ρ w_u hρL_cd huL_cd hρL_per huL_per hw_ρ hw_u hε_bd
  have ha₀_eps : periodicH2EnergySq P a₀₁ + periodicH2EnergySq P a₀₂ ≤ (K_per * ε) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hC_bd.le]
    exact ha₀_en.trans (mul_le_mul_of_nonneg_left hsum_sq hC_bd.le)
  have hKper_ε' : K_per * ε ≤ ε_per' := by
    have hle := hε_le.trans ((min_le_left _ _).trans (min_le_right _ _))
    calc K_per * ε ≤ K_per * (ε_per' / K_per) :=
          mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg _)
      _ = ε_per' := mul_div_cancel₀ _ (Real.sqrt_pos.mpr hC_bd).ne'
  have hKper_ε : K_per * ε ≤ ε_per := hKper_ε'.trans (min_le_left _ _)
  obtain ⟨u₁, u₂, _, _, m_per, hu₁_0, hu₂_0, _, _, _, _, _, _, _, _, _, hu_per_en, _,
      hm_per_rep, _, hm_per_pde, hm_per_per, hlam_per, -⟩ :=
    h_cauchy ⟨le_rfl, hL.le⟩ ha₀₁_real ha₀₂_real
      (ha₀_eps.trans (pow_le_pow_left₀ (by positivity) hKper_ε 2))
  let m₀ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
    vec2OfComponents (riemannBoundaryR a γ ρL uL t - bgRiemannR a γ ρBar uBar α t)
      (riemannBoundaryS a γ ρL uL t - bgRiemannS a γ ρBar uBar α t)
  have hm_per_bd : ∀ t : ℝ, m_per (t, 0) = m₀ t := fun t ↦ by
    rw [hm_per_rep t 0, hu₁_0, hu₂_0, ha₀₁_eq t, ha₀₂_eq t]
  have hm₀_cd : ContDiffOn ℝ 1 m₀ (Icc 0 T₁) := by
    have hmap : MapsTo (fun t : ℝ ↦ (t, (0 : ℝ))) (Icc 0 T₁) (fullStripDomain L) :=
      fun _ _ ↦ ⟨trivial, le_rfl, hL.le⟩
    have hinj_cd : ContDiffOn ℝ 1 (fun t : ℝ ↦ (t, (0 : ℝ))) (Icc 0 T₁) :=
      contDiffOn_id.prodMk contDiffOn_const
    exact (hm_per_pde.1.comp hinj_cd hmap).congr fun t _ ↦ (hm_per_bd t).symm
  have hper_slice_en : ∀ x ∈ Icc 0 L,
      periodicH2EnergySq P (u₁ x) + periodicH2EnergySq P (u₂ x) ≤ C_per * (K_per * ε) ^ 2 :=
    fun x hx ↦ (hu_per_en x hx).trans (mul_le_mul_of_nonneg_left ha₀_eps hC_per.le)
  have hslice_sup_le : ∀ (u : CircleSobolev 2 ℂ),
      periodicH2EnergySq P u ≤ C_per * (K_per * ε) ^ 2 →
      ∀ t : ℝ, |realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) u t| ≤ δ_rs / 2 := by
    intro u hen t
    have hdiv_nn : 0 ≤ C_per / c_P := (div_pos hC_per hc_P).le
    have hB_nn : 0 ≤ K_per * ε := by positivity
    have hnorm_sq : ‖u‖ ^ 2 ≤ (Real.sqrt (C_per / c_P) * (K_per * ε)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hdiv_nn, div_mul_eq_mul_div, le_div_iff₀ hc_P]
      linarith [(hequiv_P u).1]
    have hnorm_u : ‖u‖ ≤ Real.sqrt (C_per / c_P) * (K_per * ε) :=
      (pow_le_pow_iff_left₀ (norm_nonneg u) (mul_nonneg (Real.sqrt_nonneg _) hB_nn)
        two_ne_zero).1 hnorm_sq
    calc |realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) u t|
        ≤ circleEmbedConst 2 * ‖u‖ := abs_realToContinuousMap_le P (by norm_num) u t
      _ ≤ circleEmbedConst 2 * (Real.sqrt (C_per / c_P) * (K_per * ε)) :=
          mul_le_mul_of_nonneg_left hnorm_u (circleEmbedConst_nonneg 2)
      _ ≤ K_sup * (K_per * ε) := by
          dsimp only [K_sup]; rw [add_one_mul]; linarith
      _ ≤ K_sup * ((δ_rs / 2) / K_sup) :=
          mul_le_mul_of_nonneg_left (hKper_ε'.trans (min_le_right _ _)) hK_sup.le
      _ = δ_rs / 2 := mul_div_cancel₀ (δ_rs / 2) hK_sup.ne'
  obtain ⟨hm_per_bc1, hm_per_c1⟩ := h_bc1_per u₁ u₂ m_per (K_per * ε) (by positivity)
    hm_per_rep hm_per_pde
    (fun ⟨t, x⟩ hp ↦ by
      have hx : x ∈ Icc 0 L := hp.2
      have hm0 : m_per (t, x) 0 =
          realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) (u₁ x) t := by
        rw [hm_per_rep t x, vec2OfComponents_zero_apply]
      have hm1 : m_per (t, x) 1 =
          realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) (u₂ x) t := by
        rw [hm_per_rep t x, vec2OfComponents_one_apply]
      have hlam1_ge : lam₀ ≤ lambda1OfRiemann γ (bgRiemannR a γ ρBar uBar α t + m_per (t, x) 0)
          (bgRiemannS a γ ρBar uBar α t + m_per (t, x) 1) := by
        have hl := (hlam_per (t, x) ⟨trivial, hx⟩).1
        rw [pertLambda1_def] at hl
        rw [hm0, hm1]; exact hl
      have hen1 : periodicH2EnergySq P (u₁ x) ≤ C_per * (K_per * ε) ^ 2 := by
        linarith [hper_slice_en x hx, periodicH2EnergySq_nonneg P (u₂ x)]
      have hen2 : periodicH2EnergySq P (u₂ x) ≤ C_per * (K_per * ε) ^ 2 := by
        linarith [hper_slice_en x hx, periodicH2EnergySq_nonneg P (u₁ x)]
      have hm0_le : m_per (t, x) 0 ≤ δ_rs / 2 :=
        (le_abs_self _).trans (by rw [hm0]; exact hslice_sup_le (u₁ x) hen1 t)
      have hm1_ge : -(δ_rs / 2) ≤ m_per (t, x) 1 :=
        (abs_le.mp (by rw [hm1]; exact hslice_sup_le (u₂ x) hen2 t)).1
      have hbg_diff : bgRiemannS a γ ρBar uBar α t - bgRiemannR a γ ρBar uBar α t = 2 * δ_rs := by
        rw [bgRiemannS_sub_bgRiemannR]; dsimp only [δ_rs]; ring
      have hrs : bgRiemannR a γ ρBar uBar α t + m_per (t, x) 0 <
          bgRiemannS a γ ρBar uBar α t + m_per (t, x) 1 := by linarith
      exact ⟨hlam1_ge, lambda1OfRiemann_lt_lambda2OfRiemann hγ hrs⟩)
    hper_slice_en
  obtain ⟨hb₁_real, hb₁_val, hb₁_en⟩ := dilatePeriodCircleSobolevTwo_props P hk1 a₀₁ ha₀₁_real
  obtain ⟨hb₂_real, hb₂_val, hb₂_en⟩ := dilatePeriodCircleSobolevTwo_props P hk1 a₀₂ ha₀₂_real
  let w₁ : TauCeti.Wkp volume (intervalOpens 0 T₁) 2 2 :=
    circleToWkp2OnL Q hT₁Q (dilatePeriodCircleSobolevTwo hk1 a₀₁)
  let w₂ : TauCeti.Wkp volume (intervalOpens 0 T₁) 2 2 :=
    circleToWkp2OnL Q hT₁Q (dilatePeriodCircleSobolevTwo hk1 a₀₂)
  have hw12_eps : ‖w₁‖ ^ 2 + ‖w₂‖ ^ 2 ≤ (K_ibvp * ε) ^ 2 := by
    have hn1 := norm_sq_circleToWkp2OnL_le Q hT₁Q (dilatePeriodCircleSobolevTwo hk1 a₀₁)
    have hn2 := norm_sq_circleToWkp2OnL_le Q hT₁Q (dilatePeriodCircleSobolevTwo hk1 a₀₂)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    calc ‖w₁‖ ^ 2 + ‖w₂‖ ^ 2
        ≤ (k : ℝ) * (periodicH2EnergySq P a₀₁ + periodicH2EnergySq P a₀₂) := by
          linarith [hb₁_en, hb₂_en]
      _ ≤ (k : ℝ) * (C_bd * ε ^ 2) :=
          mul_le_mul_of_nonneg_left (ha₀_en.trans (mul_le_mul_of_nonneg_left hsum_sq hC_bd.le))
            (Nat.cast_nonneg k)
      _ = (k : ℝ) * C_bd * ε ^ 2 := by ring
  have hKibvp_ε : K_ibvp * ε ≤ ε_ibvp := by
    have hle := hε_le.trans ((min_le_right _ _).trans (min_le_left _ _))
    calc K_ibvp * ε ≤ K_ibvp * (ε_ibvp / K_ibvp) :=
          mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg _)
      _ = ε_ibvp := mul_div_cancel₀ _ (Real.sqrt_pos.mpr (by positivity)).ne'
  have hm₀_0 : m₀ 0 = 0 := by
    dsimp only [m₀]
    rw [riemannBoundaryR_def, riemannBoundaryS_def,
      bgRiemannR_def, bgRiemannS_def, hρL0, huL0, bgVelocity_zero_time]; simp
  have hdm₀_0 : HasDerivWithinAt m₀ 0 (Icc 0 T₁) 0 := by
    have hsc_d : HasDerivAt (fun t ↦ isenSoundSpeed a γ (ρL t)) 0 0 := by
      have heq : (fun t ↦ isenSoundSpeed a γ (ρL t)) =
          fun t ↦ Real.sqrt (a * γ) * (ρL t) ^ ((γ - 1) / 2) :=
        funext fun t ↦ isenSoundSpeed_def a γ (ρL t)
      rw [heq]
      exact ((hdρL0.rpow_const (Or.inl (hρL0 ▸ hρBar.ne'))).const_mul
        (Real.sqrt (a * γ))).congr_deriv (by ring)
    have hbg_d : HasDerivAt (bgVelocity uBar α) (α 0 * uBar) 0 := by
      refine (hasDerivAt_bgVelocity hα.continuous uBar 0).congr_deriv ?_
      rw [bgVelocity_zero_time]
    have hr_d : HasDerivAt
        (fun t ↦ riemannBoundaryR a γ ρL uL t - bgRiemannR a γ ρBar uBar α t) 0 0 := by
      have heq : (fun t ↦ riemannBoundaryR a γ ρL uL t - bgRiemannR a γ ρBar uBar α t) =
          fun t ↦ (1 / 2) * (uL t - bgVelocity uBar α t) -
            (1 / (γ - 1)) * (isenSoundSpeed a γ (ρL t) - isenSoundSpeed a γ ρBar) :=
        funext fun t ↦ by
          rw [riemannBoundaryR_def, riemannInvariantR_def, bgRiemannR_def, riemannInvariantR_def]
          ring
      rw [heq]
      exact (((hduL0.sub hbg_d).const_mul (1 / 2)).sub
        ((hsc_d.sub_const (isenSoundSpeed a γ ρBar)).const_mul (1 / (γ - 1)))).congr_deriv
        (by ring)
    have hs_d : HasDerivAt
        (fun t ↦ riemannBoundaryS a γ ρL uL t - bgRiemannS a γ ρBar uBar α t) 0 0 := by
      have heq : (fun t ↦ riemannBoundaryS a γ ρL uL t - bgRiemannS a γ ρBar uBar α t) =
          fun t ↦ (1 / 2) * (uL t - bgVelocity uBar α t) +
            (1 / (γ - 1)) * (isenSoundSpeed a γ (ρL t) - isenSoundSpeed a γ ρBar) :=
        funext fun t ↦ by
          rw [riemannBoundaryS_def, riemannInvariantS_def, bgRiemannS_def, riemannInvariantS_def]
          ring
      rw [heq]
      exact (((hduL0.sub hbg_d).const_mul (1 / 2)).add
        ((hsc_d.sub_const (isenSoundSpeed a γ ρBar)).const_mul (1 / (γ - 1)))).congr_deriv
        (by ring)
    have hvec_d : HasDerivAt m₀ 0 0 := by
      have h0_smul : (0 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          (0 : ℝ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) = 0 := by simp
      have hsum := ((hr_d.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
        (hs_d.smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))).congr_deriv h0_smul
      have heq_m₀ : m₀ = fun t ↦
          (riemannBoundaryR a γ ρL uL t - bgRiemannR a γ ρBar uBar α t) •
            EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          (riemannBoundaryS a γ ρL uL t - bgRiemannS a γ ρBar uBar α t) •
            EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := funext fun t ↦ by
        dsimp only [m₀]; rw [vec2OfComponents_def]
      rw [heq_m₀]; exact hsum
    exact hvec_d.hasDerivWithinAt
  obtain ⟨_, _, _, _, m_ibvp, _, _, _, _, _, _, _, _, _, hm_ibvp_pde, hm_ibvp_bc1, hm_ibvp_c1,
      hm_ibvp_bd, hm_ibvp_init, hm_ibvp_sup, -⟩ :=
    h_ibvp w₁ w₂ m₀ hm₀_cd.continuousOn
      ((value_circleToWkp2OnL_ae Q hT₁Q _).trans (Eventually.of_forall fun t ↦ by
        dsimp only [m₀]; rw [hb₁_val t, ha₀₁_eq t, vec2OfComponents_zero_apply]))
      ((value_circleToWkp2OnL_ae Q hT₁Q _).trans (Eventually.of_forall fun t ↦ by
        dsimp only [m₀]; rw [hb₂_val t, ha₀₂_eq t, vec2OfComponents_one_apply]))
      hm₀_0 hdm₀_0 (hw12_eps.trans (pow_le_pow_left₀ (by positivity) hKibvp_ε 2))
  let m : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun p ↦ if p.1 ≤ T₀ then m_ibvp p else m_per p
  have hglue :=
    glue_periodic_and_ibvp_perturbation
      (B_ibvp := C_ibvp * (K_ibvp * ε)) (B_per := C_c1_per * (K_per * ε))
      hL hP hsnc hα (by positivity)
      hm_per_pde hm_per_per hm_per_bd hm_per_bc1 hm_per_c1
      hm_ibvp_pde hm_ibvp_bd hm_ibvp_init hm_ibvp_sup hm_ibvp_bc1
      (hm_ibvp_c1.trans (mul_le_mul_of_nonneg_left
        ((Real.sqrt_le_sqrt hw12_eps).trans_eq (Real.sqrt_sq (by positivity))) hC_ibvp.le))
  change SatisfiesPerturbationPDEOn a γ ρBar uBar α (halfStripDomain L) m ∧
    (∀ x ∈ Icc 0 L, m (0, x) = 0) ∧
    (∀ t : ℝ, 0 ≤ t → m (t, 0) = m₀ t) ∧
    (∀ t x, T₀ < t → x ∈ Icc 0 L → m (t + P, x) = m (t, x)) ∧
    MemBC1On (halfStripDomain L) m ∧
    c1NormOn (halfStripDomain L) m ≤
      max (C_ibvp * (K_ibvp * ε)) (C_c1_per * (K_per * ε)) at hglue
  obtain ⟨hm_pde, hm_init, hm_bd, hm_per_t, hm_bc1, hm_c1⟩ := hglue
  have hKm_ε : K_m * ε ≤ δ_m := by
    have hle := hε_le.trans ((min_le_right _ _).trans (min_le_right _ _))
    calc K_m * ε ≤ K_m * (δ_m / K_m) := mul_le_mul_of_nonneg_left hle hKm_pos.le
      _ = δ_m := mul_div_cancel₀ _ hKm_pos.ne'
  have hm_c1_Km : c1NormOn (halfStripDomain L) m ≤ K_m * ε := by
    refine hm_c1.trans (max_le ?_ ?_)
    · rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) hε_nn
    · rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hε_nn
  have hρL_pos : ∀ t : ℝ, 0 ≤ t → 0 < ρL t := fun t ht ↦ by
    have hc_pos_of_ne : ∀ s : ℝ, 0 ≤ s → ρL s = 0 → False := fun s hs hs0 ↦ by
      have hbd0 : m (s, 0) = m₀ s := hm_bd s hs
      have hm0_le : ‖m (s, 0)‖ ≤ δ_m := by
        have hp0 : (s, (0 : ℝ)) ∈ halfStripDomain L := ⟨hs, le_rfl, hL.le⟩
        have hall := norm_add_partials_le_c1NormOn hm_bc1 hp0
        have hle_c1 : ‖m (s, 0)‖ ≤ c1NormOn (halfStripDomain L) m := by
          linarith [norm_nonneg (partialT (halfStripDomain L) m (s, 0)),
            norm_nonneg (partialX (halfStripDomain L) m (s, 0))]
        exact hle_c1.trans (hm_c1_Km.trans hKm_ε)
      rw [hbd0] at hm0_le
      have h0 : |m₀ s 0| ≤ ‖m₀ s‖ := euclidean2_abs_apply_le (m₀ s) 0
      have h1' : |m₀ s 1| ≤ ‖m₀ s‖ := euclidean2_abs_apply_le (m₀ s) 1
      have heq : isenSoundSpeed a γ (ρL s) - isenSoundSpeed a γ ρBar =
          ((γ - 1) / 2) * (m₀ s 1 - m₀ s 0) := by
        dsimp only [m₀]; rw [vec2OfComponents_one_apply, vec2OfComponents_zero_apply,
          riemannBoundaryS_def, riemannInvariantS_def, bgRiemannS_def, riemannInvariantS_def,
          riemannBoundaryR_def, riemannInvariantR_def, bgRiemannR_def, riemannInvariantR_def]
        field_simp [(sub_pos.mpr hγ).ne']
        ring
      have hc0 : isenSoundSpeed a γ (ρL s) = 0 := by
        rw [hs0, isenSoundSpeed_def, Real.zero_rpow (div_pos (sub_pos.mpr hγ) two_pos).ne',
          mul_zero]
      have htri : |m₀ s 1 - m₀ s 0| ≤ isenSoundSpeed a γ ρBar / (γ - 1) := by
        calc |m₀ s 1 - m₀ s 0| ≤ |m₀ s 1| + |m₀ s 0| := abs_sub _ _
          _ ≤ 2 * δ_m := by linarith
          _ ≤ 2 * (isenSoundSpeed a γ ρBar / (2 * (γ - 1))) :=
              mul_le_mul_of_nonneg_left hδ_m_le two_pos.le
          _ = isenSoundSpeed a γ ρBar / (γ - 1) := by
              field_simp [(sub_pos.mpr hγ).ne']
      have hc_diff : |isenSoundSpeed a γ (ρL s) - isenSoundSpeed a γ ρBar| ≤
          isenSoundSpeed a γ ρBar / 2 := by
        rw [heq, abs_mul, abs_of_pos (div_pos (sub_pos.mpr hγ) two_pos)]
        calc ((γ - 1) / 2) * |m₀ s 1 - m₀ s 0|
            ≤ ((γ - 1) / 2) * (isenSoundSpeed a γ ρBar / (γ - 1)) :=
              mul_le_mul_of_nonneg_left htri (by positivity)
          _ = isenSoundSpeed a γ ρBar / 2 := by field_simp [(sub_pos.mpr hγ).ne']
      rw [hc0, zero_sub, abs_neg, abs_of_pos hcBar_pos] at hc_diff
      linarith [hcBar_pos]
    by_contra hnp; push Not at hnp
    have hmem0 : (0 : ℝ) ∈ Icc (ρL t) (ρL 0) := ⟨hnp, hρL0 ▸ hρBar.le⟩
    obtain ⟨s, hs_mem, hs0⟩ := intermediate_value_Icc' ht hρL_cont.continuousOn hmem0
    exact hc_pos_of_ne s hs_mem.1 hs0
  obtain ⟨ρ, u, heuler, hsup_eu, hper_eu, hρ_bc1, hu_bc1, hc1_eu⟩ :=
    h_eu hρL_pos hm_pde hm_init hm_bd hm_per_t hm_bc1 (hm_c1_Km.trans hKm_ε)
  refine ⟨ρ, u, heuler, hsup_eu, hper_eu, hρ_bc1, hu_bc1,
    (hc1_eu.trans (mul_le_mul_of_nonneg_left hm_c1_Km hC_eu.le)).trans_eq (by ring),
    fun {ρ' u'} heuler' p hp ↦ ?_⟩
  exact global_eulerIBVP_unique_of_supersonic_solution ha hγ hL hα.continuous
    heuler (fun q hq ↦ ⟨(hsup_eu q hq).1, by
      rw [eulerLambda1_def]; exact sub_pos.mpr (hsup_eu q hq).2⟩)
    heuler' p hp

/-- **Non-vacuity witness for `theorem1_1_main`**: explicit supersonic polytropic gas with
$a = 1$, $\gamma = 2$, $L = 1$, $P = 2\pi$, $\underline{\rho} = 1$, $\underline{u} = 4$
($\underline{c} = \sqrt{2} < 4$), non-zero admissible periodic forcing $\alpha(t) = \sin t$, and
genuinely time-varying compatible $H^2(0, 2\pi)$ boundary data $\rho_l(t) = 1 + \delta(1 - \cos t)$,
$u_l(t) = u_\alpha(t)$ satisfying all hypotheses and conclusions of `theorem1_1_main`. -/
theorem theorem1_1_nonvacuity_witness :
    ∃ (a γ L P ρBar uBar : ℝ) (α : ℝ → ℝ),
      0 < a ∧ 1 < γ ∧ 0 < L ∧ 0 < P ∧ 0 < ρBar ∧ 0 < uBar ∧
      isenSoundSpeed a γ ρBar < uBar ∧ IsAdmissibleForcing P α ∧
      (∃ t : ℝ, α t ≠ 0) ∧
      ∃ ε > 0, ∃ T₀ > 0, ∃ C₀ > 0,
      ∃ (ρL uL : ℝ → ℝ) (w_ρ w_u : TauCeti.Wkp volume (intervalOpens 0 P) 2 2),
        Continuous ρL ∧ Continuous uL ∧
        Function.Periodic ρL P ∧ Function.Periodic uL P ∧
        ρL 0 = ρBar ∧ uL 0 = uBar ∧
        HasDerivAt ρL 0 0 ∧ HasDerivAt uL (α 0 * uBar) 0 ∧
        (TauCeti.Wkp.value 2 w_ρ =ᵐ[volume.restrict (Ioo 0 P)] fun t ↦ ρL t - ρBar) ∧
        (TauCeti.Wkp.value 2 w_u =ᵐ[volume.restrict (Ioo 0 P)]
          fun t ↦ uL t - bgVelocity uBar α t) ∧
        ‖w_ρ‖ + ‖w_u‖ ≤ ε ∧
        (∃ t : ℝ, ρL t ≠ ρBar) ∧
        ∃ ρ u : ℝ × ℝ → ℝ,
          SatisfiesNonhomogEulerIBVP a γ L ρBar uBar α ρL uL ρ u ∧
          (∀ p ∈ halfStripDomain L, 0 < ρ p ∧ isenSoundSpeed a γ (ρ p) < u p) ∧
          (∀ t x, T₀ < t → x ∈ Icc 0 L →
            ρ (t + P, x) = ρ (t, x) ∧ u (t + P, x) = u (t, x)) ∧
          MemBC1On (halfStripDomain L) (fun p ↦ ρ p - ρBar) ∧
          MemBC1On (halfStripDomain L) (fun p ↦ u p - bgVelocity uBar α p.1) ∧
          c1NormOn (halfStripDomain L) (fun p ↦ ρ p - ρBar) +
            c1NormOn (halfStripDomain L) (fun p ↦ u p - bgVelocity uBar α p.1) ≤ C₀ * ε := by
  have hP : (0 : ℝ) < 2 * π := Real.two_pi_pos
  have : Fact (0 < 2 * π) := ⟨hP⟩
  have hsnc : isenSoundSpeed 1 2 1 < 4 := by
    rw [isenSoundSpeed_def]; norm_num
    calc Real.sqrt 2 < Real.sqrt 16 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 4 := by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsin_int : ∀ b : ℝ, ∫ s in (0 : ℝ)..b, Real.sin s = 1 - Real.cos b := fun b ↦ by
    have hderiv : ∀ s ∈ Set.uIcc 0 b, HasDerivAt (fun x ↦ -Real.cos x) (Real.sin s) s :=
      fun s _ ↦ ((Real.hasDerivAt_cos s).neg.congr_deriv (neg_neg (Real.sin s)))
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Real.continuous_sin.intervalIntegrable 0 b)
    simp only [Real.cos_zero] at h
    linarith
  have hα : IsAdmissibleForcing (2 * π) Real.sin := by
    refine ⟨Real.contDiff_sin, fun t ↦ Real.sin_add_two_pi t, fun t _ ↦ ?_, ?_⟩
    · rw [forcingIntegral_def, hsin_int t]
      linarith [Real.cos_le_one t]
    · rw [hsin_int (2 * π), Real.cos_two_pi, sub_self]
  obtain ⟨ε₀, hε₀, T₀, hT₀, C₀, hC₀, hmain⟩ :=
    theorem1_1_main (a := 1) (γ := 2) (L := 1) (P := 2 * π) (ρBar := 1) (uBar := 4)
      zero_lt_one one_lt_two zero_lt_one hP zero_lt_one (by norm_num) hsnc hα
  let K_w : ℝ := Real.sqrt (2 * π * 5) + 1
  have hKw : 0 < K_w := by dsimp only [K_w]; positivity
  let δ : ℝ := ε₀ / (2 * K_w)
  have hδ : 0 < δ := div_pos hε₀ (by positivity)
  let ρL : ℝ → ℝ := fun t ↦ 1 + δ * (1 - Real.cos t)
  let uL : ℝ → ℝ := bgVelocity 4 Real.sin
  have hρL_cont : Continuous ρL :=
    continuous_const.add (continuous_const.mul (continuous_const.sub Real.continuous_cos))
  have huL_cont : Continuous uL := (contDiff_one_bgVelocity Real.continuous_sin 4).continuous
  have hρL_per : Function.Periodic ρL (2 * π) := fun t ↦ by
    dsimp only [ρL]; rw [Real.cos_add_two_pi]
  have huL_per : Function.Periodic uL (2 * π) := bgVelocity_periodic hα 4
  have hρL0 : ρL 0 = 1 := by simp [ρL]
  have huL0 : uL 0 = 4 := bgVelocity_zero_time 4 Real.sin
  have hd_sub1 : ∀ t : ℝ, HasDerivAt (fun s ↦ ρL s - (1 : ℝ)) (δ * Real.sin t) t := fun t ↦ by
    have h1 := ((hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_cos t)).const_mul δ
    have h2 := ((hasDerivAt_const t (1 : ℝ)).add h1).sub (hasDerivAt_const t (1 : ℝ))
    exact h2.congr_deriv (by ring)
  have hdρL0 : HasDerivAt ρL 0 0 := by
    have h1 := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (Real.hasDerivAt_cos 0)).const_mul δ
    exact ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add h1).congr_deriv (by simp)
  have hduL0 : HasDerivAt uL (Real.sin 0 * 4) 0 := by
    refine (hasDerivAt_bgVelocity Real.continuous_sin 4 0).congr_deriv ?_
    rw [bgVelocity_zero_time]
  have hf_cd : ContDiffOn ℝ 2 (fun t ↦ ρL t - 1) (Icc 0 (2 * π)) :=
    ((contDiff_const.add (contDiff_const.mul (contDiff_const.sub Real.contDiff_cos))).sub
      contDiff_const).contDiffOn
  obtain ⟨w_ρ, hw_ρ_ae, hw_ρ_grad, hw_ρ_hess⟩ := exists_wkp_two_of_contDiffOn_Icc hP hf_cd
  obtain ⟨w_u, hw_u0, hw_u_grad, hw_u_hess⟩ := exists_wkp_two_of_contDiffOn_Icc hP
    (contDiffOn_const (c := (0 : ℝ)))
  have hw_u_ae : TauCeti.Wkp.value 2 w_u =ᵐ[volume.restrict (Ioo 0 (2 * π))]
      fun t ↦ uL t - bgVelocity 4 Real.sin t :=
    hw_u0.trans (Eventually.of_forall fun t ↦ by simp [uL])
  have hw_u_norm : ‖w_u‖ = 0 := by
    have hsq0 : ‖w_u‖ ^ 2 = 0 := by
      have hae0 : (fun t ↦ TauCeti.Wkp.value 2 w_u t ^ 2 +
          TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 w_u) t ^ 2 +
          TauCeti.Wkp.iteratedGradient 1 w_u t 1 ^ 2) =ᵐ[volume.restrict (Ioo 0 (2 * π))]
          fun _ ↦ (0 : ℝ) := by
        filter_upwards [hw_u0, hw_u_grad, hw_u_hess] with t ht0 ht1 ht2
        rw [ht0, ht1, ht2]
        simp
      rw [norm_sq_wkp_two_eq_setIntegral_Ioo w_u, integral_congr_ae hae0, integral_zero]
    exact sq_eq_zero_iff.mp hsq0
  have hw_ρ_sq : ‖w_ρ‖ ^ 2 = ∫ t in (0 : ℝ)..(2 * π),
      ((ρL t - 1) ^ 2 + deriv (fun s ↦ ρL s - 1) t ^ 2 +
        iteratedDeriv 2 (fun s ↦ ρL s - 1) t ^ 2) := by
    have hae : (fun t ↦ TauCeti.Wkp.value 2 w_ρ t ^ 2 +
        TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 w_ρ) t ^ 2 +
        TauCeti.Wkp.iteratedGradient 1 w_ρ t 1 ^ 2) =ᵐ[volume.restrict (Ioo 0 (2 * π))]
        fun t ↦ (ρL t - 1) ^ 2 + deriv (fun s ↦ ρL s - 1) t ^ 2 +
          iteratedDeriv 2 (fun s ↦ ρL s - 1) t ^ 2 := by
      filter_upwards [hw_ρ_ae, hw_ρ_grad, hw_ρ_hess] with t ht0 ht1 ht2
      rw [ht0, ht1, ht2]
    rw [norm_sq_wkp_two_eq_setIntegral_Ioo w_ρ, integral_congr_ae hae,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hP.le]
  have hw_ρ_norm : ‖w_ρ‖ ≤ δ * Real.sqrt (2 * π * 5) := by
    have hsq : ‖w_ρ‖ ^ 2 ≤ (δ * Real.sqrt (2 * π * 5)) ^ 2 := by
      rw [hw_ρ_sq, mul_pow, Real.sq_sqrt (by positivity)]
      have hint_le : ∫ t in (0 : ℝ)..(2 * π),
          ((ρL t - 1) ^ 2 + deriv (fun s ↦ ρL s - 1) t ^ 2 +
            iteratedDeriv 2 (fun s ↦ ρL s - 1) t ^ 2) ≤
          ∫ _ in (0 : ℝ)..(2 * π), 5 * δ ^ 2 := by
        refine intervalIntegral.integral_mono_on hP.le
          (by
            have hc : ContDiff ℝ 2 (fun s ↦ ρL s - (1 : ℝ)) :=
              (contDiff_const.add (contDiff_const.mul (contDiff_const.sub Real.contDiff_cos))).sub
                contDiff_const
            exact (((hc.continuous.pow 2).add ((hc.continuous_deriv one_le_two).pow 2)).add
              ((hc.continuous_iteratedDeriv 2 le_rfl).pow 2)).intervalIntegrable 0 (2 * π))
          (continuous_const.intervalIntegrable 0 (2 * π)) fun t _ ↦ ?_
        have h0 : ρL t - 1 = δ * (1 - Real.cos t) := by dsimp only [ρL]; ring
        have hd1 : deriv (fun s ↦ ρL s - (1 : ℝ)) t = δ * Real.sin t := (hd_sub1 t).deriv
        have hd2 : iteratedDeriv 2 (fun s ↦ ρL s - (1 : ℝ)) t = δ * Real.cos t := by
          rw [iteratedDeriv_succ, iteratedDeriv_one]
          have hd1_fn : deriv (fun s ↦ ρL s - (1 : ℝ)) = fun s ↦ δ * Real.sin s :=
            funext fun s ↦ (hd_sub1 s).deriv
          rw [hd1_fn]
          exact ((Real.hasDerivAt_sin t).const_mul δ).deriv
        rw [h0, hd1, hd2]
        have hcos : (1 - Real.cos t) ^ 2 ≤ 4 := by
          have hle2 : |1 - Real.cos t| ≤ 2 :=
            abs_le.mpr ⟨by linarith [Real.cos_le_one t], by linarith [Real.neg_one_le_cos t]⟩
          calc (1 - Real.cos t) ^ 2 = |1 - Real.cos t| ^ 2 := (sq_abs _).symm
            _ ≤ 2 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hle2 2
            _ = 4 := by norm_num
        have hsc : Real.sin t ^ 2 + Real.cos t ^ 2 = 1 := Real.sin_sq_add_cos_sq t
        nlinarith [sq_nonneg δ]
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint_le
      linarith [show 2 * π * (5 * δ ^ 2) = δ ^ 2 * (2 * π * 5) by ring]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq
  have hw_le : ‖w_ρ‖ + ‖w_u‖ ≤ ε₀ := by
    rw [hw_u_norm, add_zero]
    calc ‖w_ρ‖ ≤ δ * Real.sqrt (2 * π * 5) := hw_ρ_norm
      _ ≤ δ * K_w := mul_le_mul_of_nonneg_left (by dsimp only [K_w]; linarith) hδ.le
      _ = ε₀ / 2 := by dsimp only [δ]; field_simp [hKw.ne']
      _ ≤ ε₀ := half_le_self hε₀.le
  obtain ⟨ρ, u, heuler, hsup, hper, hρ_bc1, hu_bc1, hc1_le, -⟩ :=
    hmain le_rfl w_ρ w_u hρL_cont huL_cont hρL_per huL_per hρL0 huL0 hdρL0 hduL0
      hw_ρ_ae hw_u_ae hw_le
  refine ⟨1, 2, 1, 2 * π, 1, 4, Real.sin, zero_lt_one, one_lt_two, zero_lt_one, hP,
    zero_lt_one, by norm_num, hsnc, hα, ⟨π / 2, by simp⟩, ε₀, hε₀, T₀, hT₀, C₀, hC₀,
    ρL, uL, w_ρ, w_u, hρL_cont, huL_cont, hρL_per, huL_per, hρL0, huL0, hdρL0, hduL0,
    hw_ρ_ae, hw_u_ae, hw_le, ⟨π, ?_⟩, ρ, u, heuler, hsup, hper, hρ_bc1, hu_bc1, hc1_le⟩
  dsimp only [ρL]
  rw [Real.cos_pi]
  linarith

end Theorem11

end Papers.arxiv_2207_09116

end
