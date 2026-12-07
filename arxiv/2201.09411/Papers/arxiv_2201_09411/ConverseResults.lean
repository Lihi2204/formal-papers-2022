module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ye Zhang, Chuchu Chen, "Stochastic
   asymptotical regularization for linear inverse problems", arXiv:2201.09411 (v1),
   https://arxiv.org/abs/2201.09411, DOI: https://doi.org/10.1088/1361-6420/aca70f. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2201_09411.GaussianWienerSeries
public import Papers.arxiv_2201_09411.GreenBenchmark
public import Papers.arxiv_2201_09411.GreenOperator
public import Papers.arxiv_2201_09411.HilbertSarFlow
public import Papers.arxiv_2201_09411.IndexFunctions
public import Papers.arxiv_2201_09411.ModalSarFlow
public import Papers.arxiv_2201_09411.SingularShowalter
public import Papers.arxiv_2201_09411.StochasticFlow

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 2.4 Converse Theorem and Variance-Controlled Equivalence

Formalizes Section 2.4 of Ye Zhang and Chuchu Chen, *Stochastic asymptotical regularization for
linear inverse problems* (`arXiv:2201.09411v1`, `ChenZhang.tex`),
under standard Lean axioms:

1. **Spectral tail & FTC–Tonelli identity**:
   `spectralTail`, `summable_spectralTail_term`, `showalterMean_sub_norm_sq_eq_spectralTail`,
   `InSourceClassConst.to_sigma_half`.
2. **Converse equivalence `(i) ↔ (ii)`**:
   `iff_showalterMean_sq_le_spectralTail_le`.
3. **Noise-rate `(i) ↔ (iii)`: disproofs & variance-controlled repairs**:
   `not_isBoundedAuxFun_sqrt_holderIndex_one`, `converseCounterexamplePhi`,
   `not_literal_converse_iii_of_inSourceClass`, `showalterMean_sq_le_of_sarMildSolutionL2_sq_le`,
   `iff_showalterMean_sq_le_spectralTail_le_sarMildSolutionL2`, `boundedHolderIndex`,
   `iff_sarMildSolutionL2_boundedHolderIndex`, `boundedLogIndex`,
   `iff_sarMildSolutionL2_boundedLogIndex`.
4. **Variational inequalities**: Remark 2
   (`spectralTail_le_of_variational_ineq`, `variational_ineq_of_spectralTail_le`,
   `iff_spectralTail_le_variational_ineq`, `variational_ineq_of_hasSourceCondition`,
   `range_cfc_of_variational_ineq`, `hasSourceCondition_of_variational_ineq`) lives in
   `Papers.arxiv_2201_09411.VariationalInequalities`.
-/

public section

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2201_09411

/-! ### 1. Qualification Exponent Reduction (`σ > 0` to `σ' = 1 / 2`) -/

section QualificationReduction

/-- Any qualification bound `InSourceClassConst φ M Cσ σ` with `σ > 0` yields a bound with
`σ' = 1 / 2` on `(0, M]`, via dyadic telescoping and `u ^ k ≤ k! 2 ^ k exp (u / 2)`. -/
theorem InSourceClassConst.to_sigma_half {φ : ℝ → ℝ} {M Cσ σ : ℝ}
    (h : InSourceClassConst φ M Cσ σ) :
    ∃ C' > 0, InSourceClassConst φ M C' (1 / 2) := by
  by_cases hM : 0 < M
  · classical
    set B : ℝ := max 1 (Cσ * Real.exp (2 * σ))
    have hB1 : 1 ≤ B := le_max_left _ _
    have hB0 : 0 < B := zero_lt_one.trans_le hB1
    have hpow : ∀ n : ℕ, ∀ y ∈ Set.Ioc 0 M, φ y ≤ B ^ n * φ (y / (2 : ℝ) ^ n) := fun n ↦ by
      induction n with
      | zero => intro y _; simp
      | succ n ih =>
        intro y hy
        set y' : ℝ := y / (2 : ℝ) ^ n
        have hy' : 0 < y' := div_pos hy.1 (by positivity)
        have hd := h.div_le ⟨hy', (div_le_self hy.1.le (one_le_pow₀ one_le_two)).trans hy.2⟩
          (div_pos two_pos hy')
        rw [inv_div, show y' * (2 / y') * σ = 2 * σ by field_simp [hy'.ne']] at hd
        have hstep : φ y' ≤ B * φ (y' / 2) :=
          ((div_le_iff₀ (h.isIndexFunction.pos (half_pos hy'))).mp hd).trans
            (mul_le_mul_of_nonneg_right (le_max_right _ _)
              (h.isIndexFunction.nonneg (half_pos hy')))
        calc φ y ≤ B ^ n * φ y' := ih y hy
          _ ≤ B ^ n * (B * φ (y' / 2)) := mul_le_mul_of_nonneg_left hstep (pow_nonneg hB0.le n)
          _ = B ^ (n + 1) * φ (y / (2 : ℝ) ^ (n + 1)) := by
              dsimp only [y']; rw [pow_succ', div_div, ← pow_succ]; ring
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt B one_lt_two
    set C' : ℝ := B * (2 : ℝ) ^ k * (k.factorial : ℝ)
    have hC'1 : 1 ≤ C' := one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hB1 (one_le_pow₀ one_le_two))
      (by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos k))
    refine ⟨C', zero_lt_one.trans_le hC'1, (inSourceClassConst_iff _ _ _ _).mpr
      ⟨h.isIndexFunction, zero_lt_one.trans_le hC'1, by norm_num, fun x hx t ht ↦ ?_⟩⟩
    have ht_inv : 0 < t⁻¹ := inv_pos.mpr ht
    by_cases hxt : x * t ≤ 1
    · have hx_le : x ≤ t⁻¹ := by rw [inv_eq_one_div, le_div_iff₀ ht]; linarith
      exact ((div_le_one (h.isIndexFunction.pos ht_inv)).mpr
        (h.isIndexFunction.monotoneOn hx.1 ht_inv hx_le)).trans
        (one_le_mul_of_one_le_of_one_le hC'1
          (Real.one_le_exp_iff.mpr (by positivity [hx.1.le, ht.le])))
    · push Not at hxt
      have hex : ∃ n : ℕ, x * t < (2 : ℝ) ^ n := pow_unbounded_of_one_lt (x * t) one_lt_two
      set N : ℕ := Nat.find hex
      have hNs : x * t < (2 : ℝ) ^ N := Nat.find_spec hex
      have hN0 : 0 < N := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, pow_zero] at hNs; linarith
      set m : ℕ := N - 1
      have hNm : N = m + 1 := (Nat.sub_add_cancel hN0).symm
      have hm_le : (2 : ℝ) ^ m ≤ x * t := not_lt.mp (Nat.find_min hex (by omega : m < N))
      have hdiv_le : x / (2 : ℝ) ^ N ≤ t⁻¹ := by
        rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) ht]; linarith
      have hφx : φ x ≤ B ^ (m + 1) * φ t⁻¹ := hNm ▸ (hpow N x hx).trans
        (mul_le_mul_of_nonneg_left (h.isIndexFunction.monotoneOn
          (div_pos hx.1 (by positivity)) ht_inv hdiv_le) (pow_nonneg hB0.le N))
      have hBm : B ^ (m + 1) ≤ B * (x * t) ^ k := (pow_succ' B m).symm ▸
        mul_le_mul_of_nonneg_left (((pow_le_pow_left₀ hB0.le hk.le m).trans_eq
          (by rw [← pow_mul, ← pow_mul, mul_comm])).trans
          (pow_le_pow_left₀ (by positivity) hm_le k)) hB0.le
      have hm := (div_le_iff₀ (Nat.cast_pos.mpr k.factorial_pos)).mp
        (Real.pow_div_factorial_le_exp (x * t * (1 / 2)) (by positivity) k)
      have hpe : (x * t) ^ k ≤ (2 : ℝ) ^ k * k.factorial * Real.exp (x * t * (1 / 2)) := by
        calc (x * t) ^ k = (x * t * (1 / 2)) ^ k * (2 : ℝ) ^ k := by
              rw [← mul_pow]; congr 1; ring
          _ ≤ Real.exp (x * t * (1 / 2)) * k.factorial * (2 : ℝ) ^ k :=
              mul_le_mul_of_nonneg_right hm (by positivity)
          _ = (2 : ℝ) ^ k * k.factorial * Real.exp (x * t * (1 / 2)) := by ring
      exact (div_le_iff₀ (h.isIndexFunction.pos ht_inv)).mpr (hφx.trans
        (mul_le_mul_of_nonneg_right (hBm.trans ((mul_le_mul_of_nonneg_left hpe hB0.le).trans_eq
          (by dsimp [C']; ring))) (h.isIndexFunction.nonneg ht_inv)))
  · refine ⟨1, zero_lt_one, (inSourceClassConst_iff _ _ _ _).mpr ⟨h.isIndexFunction,
      zero_lt_one, by norm_num, fun x hx _ _ ↦ absurd (hx.1.trans_le hx.2) hM⟩⟩

end QualificationReduction

/-! ### 2. Spectral Tail & FTC–Tonelli Identity -/

section SpectralTail

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Spectral tail function `ω(s) = ‖E_{[0, s]}(x₀ - x†)‖²`, realized in the
singular basis `u` of `(ker A)ᗮ`. -/
noncomputable def spectralTail (A : X →L[ℝ] Y)
    (u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ)
    (lam : ℕ → ℝ) (x₀ x_dag : X) (s : ℝ) : ℝ :=
  ∑' j : ℕ, if (lam j) ^ 2 ≤ s then ⟪x₀ - x_dag, (u j : X)⟫_ℝ ^ 2 else 0

theorem spectralTail_def (A : X →L[ℝ] Y)
    (u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) (lam : ℕ → ℝ) (x₀ x_dag : X) :
    spectralTail A u lam x₀ x_dag = fun s : ℝ ↦
      ∑' j : ℕ, if (lam j) ^ 2 ≤ s then ⟪x₀ - x_dag, (u j : X)⟫_ℝ ^ 2 else 0 := by rfl

@[simp]
theorem spectralTail_apply (A : X →L[ℝ] Y)
    (u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ)
    (lam : ℕ → ℝ) (x₀ x_dag : X) (s : ℝ) :
    spectralTail A u lam x₀ x_dag s =
      ∑' j : ℕ, if (lam j) ^ 2 ≤ s then ⟪x₀ - x_dag, (u j : X)⟫_ℝ ^ 2 else 0 := by rfl

theorem spectralTail_nonneg (A : X →L[ℝ] Y)
    (u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) (lam : ℕ → ℝ) (x₀ x_dag : X)
    (s : ℝ) : 0 ≤ spectralTail A u lam x₀ x_dag s :=
  tsum_nonneg fun _ ↦ by split_ifs <;> positivity

theorem summable_spectralTail_term {A : X →L[ℝ] Y}
    (u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) (lam : ℕ → ℝ) {x₀ x_dag : X}
    (hx : x₀ - x_dag ∈ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) (s : ℝ) :
    Summable fun j : ℕ ↦
      if (lam j) ^ 2 ≤ s then ⟪x₀ - x_dag, (u j : X)⟫_ℝ ^ 2 else 0 :=
  Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
    (fun _ ↦ by split_ifs <;> simp [sq_nonneg]) (summable_inner_u_sq_of_mem_ker_perp u hx)

theorem monotone_spectralTail {A : X →L[ℝ] Y}
    (u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) (lam : ℕ → ℝ) {x₀ x_dag : X}
    (hx : x₀ - x_dag ∈ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) :
    Monotone (spectralTail A u lam x₀ x_dag) := fun s₁ s₂ hs ↦
  Summable.tsum_le_tsum (fun j ↦ by
    by_cases h1 : (lam j) ^ 2 ≤ s₁
    · simp [h1, h1.trans hs]
    · simp only [h1, ↓reduceIte]; split_ifs <;> positivity)
    (summable_spectralTail_term u lam hx s₁) (summable_spectralTail_term u lam hx s₂)

theorem spectralTail_le_norm_sq {A : X →L[ℝ] Y}
    (u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) (lam : ℕ → ℝ) {x₀ x_dag : X}
    (hx : x₀ - x_dag ∈ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) (s : ℝ) :
    spectralTail A u lam x₀ x_dag s ≤ ‖x₀ - x_dag‖ ^ 2 := by
  rw [spectralTail_apply, ← tsum_inner_u_sq_of_mem_ker_perp u hx]
  exact Summable.tsum_le_tsum (fun _ ↦ by split_ifs <;> simp [sq_nonneg])
    (summable_spectralTail_term u lam hx s) (summable_inner_u_sq_of_mem_ker_perp u hx)

theorem spectralTail_eq_norm_sq_of_norm_sq_le [CompleteSpace X] [CompleteSpace Y]
    {A : X →L[ℝ] Y} {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ}
    {v : ℕ → Y} {lam : ℕ → ℝ} (hA : IsSingularBasis A u v lam) {x₀ x_dag : X}
    (hx : x₀ - x_dag ∈ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) {s : ℝ} (hs : ‖A‖ ^ 2 ≤ s) :
    spectralTail A u lam x₀ x_dag s = ‖x₀ - x_dag‖ ^ 2 := by
  rw [spectralTail_apply, ← tsum_inner_u_sq_of_mem_ker_perp u hx]
  refine tsum_congr fun j ↦ ?_
  have hle := (hA.lam_antitone (Nat.zero_le j)).trans_eq (lam_zero_eq_opNorm hA)
  simp [(pow_le_pow_left₀ (hA.lam_pos j).le hle 2).trans hs]

end SpectralTail

section SpectralRepresentation

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

private lemma intervalIntegral_mul_exp_const {k a b t : ℝ} (hk : k ≠ 0) (ht : 0 < t) :
    (k * t) * ∫ s in a..b, Real.exp (-k * s * t) =
      Real.exp (-k * a * t) - Real.exp (-k * b * t) := by
  let G : ℝ → ℝ := fun s ↦ -Real.exp (-k * s * t) / (k * t)
  have hd : ∀ s ∈ Set.uIcc a b, HasDerivAt G (Real.exp (-k * s * t)) s := fun s _ ↦
    (((Real.hasDerivAt_exp _).comp s (by simpa [mul_assoc] using
      (((hasDerivAt_id s).mul_const t).const_mul (-k)))).neg.div_const (k * t)).congr_deriv
      (by field_simp [hk, ht.ne'])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun s ↦ Real.exp (-k * s * t)).intervalIntegrable a b)]
  dsimp only [G]; field_simp [hk, ht.ne']; ring

private lemma intervalIntegral_ite_le_exp {c M t : ℝ} (hc0 : 0 ≤ c) (hcM : c ≤ M) (ht : 0 < t) :
    (2 * t) * (∫ s in (0 : ℝ)..M, if c ≤ s then Real.exp (-2 * s * t) else 0) =
      Real.exp (-2 * c * t) - Real.exp (-2 * M * t) := by
  let g : ℝ → ℝ := fun s ↦ if c ≤ s then Real.exp (-2 * s * t) else 0
  have hae0 : g =ᵐ[volume.restrict (Ioc 0 c)] (fun _ ↦ (0 : ℝ)) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact ite_eq_right_iff.mpr fun hcs ↦ absurd hs.2 (not_lt.mpr hcs)
  have hi1 : IntervalIntegrable g volume 0 c :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hc0).mpr
      ((integrableOn_zero (μ := volume) (s := Ioc 0 c)).congr_fun_ae hae0.symm)
  have hi2 : IntervalIntegrable g volume c M :=
    ((by fun_prop : Continuous fun s ↦ Real.exp (-2 * s * t)).intervalIntegrable c M).congr
      fun s hs ↦ by
        rw [Set.uIoc_of_le hcM] at hs; exact (ite_eq_left_iff.mpr fun h ↦ absurd hs.1.le h).symm
  have hleft : (∫ s in (0 : ℝ)..c, g s) = 0 := by
    rw [intervalIntegral.integral_of_le hc0, integral_congr_ae hae0]; simp
  have hright : (∫ s in c..M, g s) = ∫ s in c..M, Real.exp (-2 * s * t) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [Set.uIcc_of_le hcM] at hs; exact ite_eq_left_iff.mpr fun h ↦ absurd hs.1 h
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, hleft, zero_add, hright,
    intervalIntegral_mul_exp_const two_ne_zero ht]

/-- Exact FTC–Tonelli representation of the deterministic Showalter bias. -/
theorem showalterMean_sub_norm_sq_eq_spectralTail {A : X →L[ℝ] Y}
    {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y} {lam : ℕ → ℝ}
    (hA : IsSingularBasis A u v lam) {x₀ x_dag : X} {y : Y} (hy : A x_dag = y)
    (hx : x₀ - x_dag ∈ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) {t : ℝ} (ht : 0 ≤ t) :
    ‖showalterMean A x₀ y t - x_dag‖ ^ 2 =
      Real.exp (-2 * ‖A‖ ^ 2 * t) * ‖x₀ - x_dag‖ ^ 2 +
        (2 * t) * ∫ s in (0 : ℝ)..(‖A‖ ^ 2),
          spectralTail A u lam x₀ x_dag s * Real.exp (-2 * s * t) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  · rw [showalterMean_exact_sub A x₀ x_dag hy t, ← tsum_norm_exp_neg_smul_gramOp_sq hA t hx]
    set M : ℝ := ‖A‖ ^ 2
    let a : ℕ → ℝ := fun j ↦ ⟪x₀ - x_dag, (u j : X)⟫_ℝ ^ 2
    let F : ℕ → ℝ → ℝ := fun j s ↦ (if (lam j) ^ 2 ≤ s then a j else 0) * Real.exp (-2 * s * t)
    have ha_sum : Summable a := summable_inner_u_sq_of_mem_ker_perp u hx
    have hF_meas : ∀ j, AEStronglyMeasurable (F j) (volume.restrict (Set.uIoc 0 M)) := fun j ↦
      ((Measurable.ite (measurableSet_Ici : MeasurableSet {s : ℝ | (lam j) ^ 2 ≤ s})
        measurable_const measurable_const).mul (by fun_prop :
          Continuous fun s ↦ Real.exp (-2 * s * t)).measurable).aestronglyMeasurable
    have hbound : ∀ j, ∀ᵐ s ∂volume, s ∈ Set.uIoc 0 M → ‖F j s‖ ≤ a j := fun j ↦
      Eventually.of_forall fun s hs ↦ by
        rw [Set.uIoc_of_le (sq_nonneg ‖A‖)] at hs
        have hF_nn : 0 ≤ F j s := by dsimp [F]; split_ifs <;> positivity
        have hexp : Real.exp (-2 * s * t) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [hs.1.le, ht_pos.le])
        rw [Real.norm_of_nonneg hF_nn]; dsimp only [F]
        split_ifs
        · exact mul_le_of_le_one_right (sq_nonneg _) hexp
        · rw [zero_mul]; exact sq_nonneg _
    have hhas : HasSum (fun j : ℕ ↦ ∫ s in (0 : ℝ)..M, F j s)
        (∫ s in (0 : ℝ)..M, spectralTail A u lam x₀ x_dag s * Real.exp (-2 * s * t)) :=
      intervalIntegral.hasSum_integral_of_dominated_convergence (fun j _ ↦ a j) hF_meas hbound
        (Eventually.of_forall fun _ _ ↦ ha_sum) intervalIntegrable_const
        (Eventually.of_forall fun s _ ↦ by
          rw [spectralTail_apply]; exact (summable_spectralTail_term u lam hx s).hasSum.mul_right _)
    have hmode : ∀ j : ℕ, Real.exp (-2 * (lam j) ^ 2 * t) * a j =
        Real.exp (-2 * M * t) * a j + (2 * t) * ∫ s in (0 : ℝ)..M, F j s := fun j ↦ by
      have hcM : (lam j) ^ 2 ≤ M := pow_le_pow_left₀ (hA.lam_pos j).le
        ((hA.lam_antitone (Nat.zero_le j)).trans_eq (lam_zero_eq_opNorm hA)) 2
      have hpull : (∫ s in (0 : ℝ)..M, F j s) = a j * ∫ s in (0 : ℝ)..M,
          if (lam j) ^ 2 ≤ s then Real.exp (-2 * s * t) else 0 := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun s _ ↦ by dsimp only [F]; split_ifs <;> ring
      rw [hpull, show (2 * t) * (a j * ∫ s in (0 : ℝ)..M,
          if (lam j) ^ 2 ≤ s then Real.exp (-2 * s * t) else 0) = a j * ((2 * t) *
            ∫ s in (0 : ℝ)..M, if (lam j) ^ 2 ≤ s then Real.exp (-2 * s * t) else 0) by ring,
        intervalIntegral_ite_le_exp (sq_nonneg _) hcM ht_pos]; ring
    calc (∑' j : ℕ, Real.exp (-2 * (lam j) ^ 2 * t) * a j)
        = ∑' j : ℕ, (Real.exp (-2 * M * t) * a j + (2 * t) * ∫ s in (0 : ℝ)..M, F j s) :=
          tsum_congr hmode
      _ = (∑' j : ℕ, Real.exp (-2 * M * t) * a j) +
            (∑' j : ℕ, (2 * t) * ∫ s in (0 : ℝ)..M, F j s) :=
          (ha_sum.mul_left _).tsum_add (hhas.summable.mul_left (2 * t))
      _ = Real.exp (-2 * M * t) * ‖x₀ - x_dag‖ ^ 2 + (2 * t) * ∫ s in (0 : ℝ)..M,
            spectralTail A u lam x₀ x_dag s * Real.exp (-2 * s * t) := by
          rw [tsum_mul_left, tsum_mul_left, tsum_inner_u_sq_of_mem_ker_perp u hx, hhas.tsum_eq]

end SpectralRepresentation

/-! ### 3. Converse Theorem `(i) ↔ (ii)` -/

section ConverseBiasTail

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Direct implication `(i) → (ii)` of the Converse Theorem: Showalter bias decay `O(φ(t⁻¹))`
yields spectral tail decay `ω(s) ≤ (exp 2 * C_3) φ(s)` for all `s > 0`. -/
theorem spectralTail_le_of_showalterMean_sq_le {A : X →L[ℝ] Y}
    {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y} {lam : ℕ → ℝ}
    (hA : IsSingularBasis A u v lam) {x₀ x_dag : X} {y : Y} (hy : A x_dag = y)
    (hx : x₀ - x_dag ∈ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) {φ : ℝ → ℝ} {C_3 : ℝ}
    (h1 : ∀ t > 0, ‖showalterMean A x₀ y t - x_dag‖ ^ 2 ≤ C_3 * φ t⁻¹) :
    ∀ s > 0, spectralTail A u lam x₀ x_dag s ≤ (Real.exp 2 * C_3) * φ s := fun s hs ↦ by
  have htail_le : spectralTail A u lam x₀ x_dag s ≤
      Real.exp 2 * ‖showalterMean A x₀ y s⁻¹ - x_dag‖ ^ 2 := by
    rw [showalterMean_exact_sub A x₀ x_dag hy s⁻¹,
      ← tsum_norm_exp_neg_smul_gramOp_sq hA s⁻¹ hx, spectralTail_apply, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun j ↦ ?_) (summable_spectralTail_term u lam hx s)
      ((summable_norm_exp_neg_smul_gramOp_sq hA s⁻¹ hx).mul_left (Real.exp 2))
    by_cases hjs : (lam j) ^ 2 ≤ s
    · simp only [hjs, ↓reduceIte]
      have hmul : (lam j) ^ 2 * s⁻¹ ≤ 1 :=
        (mul_le_mul_of_nonneg_right hjs (inv_nonneg.mpr hs.le)).trans_eq (mul_inv_cancel₀ hs.ne')
      have hexp : 1 ≤ Real.exp 2 * Real.exp (-2 * (lam j) ^ 2 * s⁻¹) := by
        rw [← Real.exp_add, Real.one_le_exp_iff]; linarith
      nlinarith [sq_nonneg ⟪x₀ - x_dag, (u j : X)⟫_ℝ]
    · simp only [hjs, ↓reduceIte]; positivity
  have h1s := h1 s⁻¹ (inv_pos.mpr hs); rw [inv_inv] at h1s
  exact htail_le.trans ((mul_le_mul_of_nonneg_left h1s (Real.exp_pos 2).le).trans_eq (by ring))

omit [CompleteSpace X] [CompleteSpace Y] in
private lemma integrableOn_spectralTail_mul_exp {A : X →L[ℝ] Y}
    (u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) (lam : ℕ → ℝ) {x₀ x_dag : X}
    (hx : x₀ - x_dag ∈ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) {a b : ℝ} (hab : a ≤ b) (t : ℝ) :
    IntervalIntegrable (fun s : ℝ ↦ spectralTail A u lam x₀ x_dag s * Real.exp (-2 * s * t))
      volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  refine Integrable.mono'
    ((by fun_prop : Continuous fun s : ℝ ↦ ‖x₀ - x_dag‖ ^ 2 * Real.exp (-2 * s * t))
      |>.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    ((monotone_spectralTail u lam hx).measurable.aestronglyMeasurable.mul
      (by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-2 * s * t)).aestronglyMeasurable)
    (Eventually.of_forall fun s ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (spectralTail_nonneg _ _ _ _ _ s) (Real.exp_pos _).le)]
      exact mul_le_mul_of_nonneg_right (spectralTail_le_norm_sq u lam hx s) (Real.exp_pos _).le)

/-- Converse implication `(ii) → (i)` of the Converse Theorem: spectral tail decay `O(φ(λ))`
with `φ ∈ InSourceClass φ (‖A‖ ^ 2) σ` yields deterministic Showalter bias rate `O(φ(t⁻¹))`. -/
theorem showalterMean_sq_le_of_spectralTail_le {A : X →L[ℝ] Y}
    {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y} {lam : ℕ → ℝ}
    (hA : IsSingularBasis A u v lam) {x₀ x_dag : X} {y : Y} (hy : A x_dag = y)
    (hx : x₀ - x_dag ∈ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) {φ : ℝ → ℝ} {σ : ℝ}
    (hφ : InSourceClass φ (‖A‖ ^ 2) σ) {C_4 : ℝ} (hC4 : 0 ≤ C_4)
    (h2 : ∀ s > 0, spectralTail A u lam x₀ x_dag s ≤ C_4 * φ s) :
    ∃ C_3 > 0, ∀ t > 0, ‖showalterMean A x₀ y t - x_dag‖ ^ 2 ≤ C_3 * φ t⁻¹ := by
  obtain ⟨_, -, hφ_const⟩ := (inSourceClass_iff _ _ _).mp hφ
  obtain ⟨C', hC'_pos, hφ'⟩ := hφ_const.to_sigma_half
  have hM_pos : 0 < ‖A‖ ^ 2 := sq_pos_of_pos ((lam_zero_eq_opNorm hA) ▸ hA.lam_pos 0)
  set M : ℝ := ‖A‖ ^ 2
  set C_3 : ℝ := max 1 (C_4 * (1 + 3 * C'))
  have hC4_le : C_4 ≤ C_3 := (le_mul_of_one_le_right hC4 (by linarith)).trans (le_max_right _ _)
  refine ⟨C_3, zero_lt_one.trans_le (le_max_left _ _), fun t ht ↦ ?_⟩
  have ht_inv : 0 < t⁻¹ := inv_pos.mpr ht
  have htail_M : ‖x₀ - x_dag‖ ^ 2 ≤ C_4 * φ M :=
    (spectralTail_eq_norm_sq_of_norm_sq_le hA hx (le_refl M)) ▸ h2 M hM_pos
  by_cases htM : t ≤ M⁻¹
  · have hnorm_le : ‖showalterMean A x₀ y t - x_dag‖ ^ 2 ≤ ‖x₀ - x_dag‖ ^ 2 := by
      rw [showalterMean_exact_sub A x₀ x_dag hy t, ← tsum_norm_exp_neg_smul_gramOp_sq hA t hx,
        ← tsum_inner_u_sq_of_mem_ker_perp u hx]
      exact Summable.tsum_le_tsum (fun j ↦ mul_le_of_le_one_left (sq_nonneg _)
        (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (lam j), ht.le])))
        (summable_norm_exp_neg_smul_gramOp_sq hA t hx) (summable_inner_u_sq_of_mem_ker_perp u hx)
    exact (hnorm_le.trans htail_M).trans <| (mul_le_mul_of_nonneg_left
      (hφ'.isIndexFunction.monotoneOn hM_pos ht_inv ((le_inv_comm₀ ht hM_pos).mp htM)) hC4).trans
        (mul_le_mul_of_nonneg_right hC4_le (hφ'.isIndexFunction.nonneg ht_inv))
  · push Not at htM
    have ht_inv_lt_M : t⁻¹ < M := (inv_lt_comm₀ hM_pos ht).mp htM
    rw [showalterMean_sub_norm_sq_eq_spectralTail hA hy hx ht.le]
    have hi_1 := integrableOn_spectralTail_mul_exp u lam hx ht_inv.le t
    have hi_2 := integrableOn_spectralTail_mul_exp u lam hx ht_inv_lt_M.le t
    have hpart1 : (2 * t) * (∫ s in (0 : ℝ)..t⁻¹,
        spectralTail A u lam x₀ x_dag s * Real.exp (-2 * s * t)) ≤ C_4 * φ t⁻¹ := by
      have him := intervalIntegral.integral_mono_on ht_inv.le hi_1
        ((by fun_prop : Continuous fun s ↦ (C_4 * φ t⁻¹) * Real.exp (-2 * s * t))
          |>.intervalIntegrable 0 t⁻¹) fun s hs ↦ mul_le_mul_of_nonneg_right
          ((monotone_spectralTail u lam hx hs.2).trans (h2 t⁻¹ ht_inv)) (Real.exp_pos _).le
      rw [intervalIntegral.integral_const_mul] at him
      have hexp1 : (2 * t) * ∫ s in (0 : ℝ)..t⁻¹, Real.exp (-2 * s * t) ≤ 1 := by
        rw [intervalIntegral_mul_exp_const two_ne_zero ht, mul_zero, zero_mul, Real.exp_zero]
        linarith [Real.exp_pos (-2 * t⁻¹ * t)]
      exact ((mul_le_mul_of_nonneg_left him (by positivity)).trans_eq (by ring)).trans
        (mul_le_of_le_one_right (mul_nonneg hC4 (hφ'.isIndexFunction.nonneg ht_inv)) hexp1)
    have hpart2 : (2 * t) * (∫ s in t⁻¹..M,
        spectralTail A u lam x₀ x_dag s * Real.exp (-2 * s * t)) ≤ 2 * C_4 * C' * φ t⁻¹ := by
      have him := intervalIntegral.integral_mono_on ht_inv_lt_M.le hi_2
        ((by fun_prop : Continuous fun s ↦ (C_4 * C' * φ t⁻¹) * Real.exp (-1 * s * t))
          |>.intervalIntegrable t⁻¹ M) fun s hs ↦ by
        have hs_pos : 0 < s := ht_inv.trans_le hs.1
        have hφs :=
          hφ'.exp_neg_mul_indexZeroExt_le_of_sigma_le_one (by norm_num) ⟨hs_pos.le, hs.2⟩ ht
        rw [indexZeroExt_of_pos φ hs_pos] at hφs
        calc spectralTail A u lam x₀ x_dag s * Real.exp (-2 * s * t)
            ≤ (C_4 * φ s) * (Real.exp (-s * t) * Real.exp (-1 * s * t)) :=
              mul_le_mul (h2 s hs_pos) (le_of_eq (by rw [← Real.exp_add]; congr 1; ring))
                (Real.exp_pos _).le (mul_nonneg hC4 (hφ'.isIndexFunction.nonneg hs_pos))
          _ ≤ (C_4 * C' * φ t⁻¹) * Real.exp (-1 * s * t) := by
              nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hφs hC4)
                (Real.exp_pos (-1 * s * t)).le]
      rw [intervalIntegral.integral_const_mul] at him
      have hexp2 : (2 * t) * ∫ s in t⁻¹..M, Real.exp (-1 * s * t) ≤ 2 := by
        have hm := intervalIntegral_mul_exp_const (k := 1) (a := t⁻¹) (b := M) one_ne_zero ht
        have he1 : Real.exp (-1 * t⁻¹ * t) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [ht_inv.le, ht.le])
        nlinarith [Real.exp_pos (-1 * M * t)]
      exact ((mul_le_mul_of_nonneg_left him (by positivity)).trans_eq (by ring)).trans
        ((mul_le_mul_of_nonneg_left hexp2 (mul_nonneg (mul_nonneg hC4 hC'_pos.le)
          (hφ'.isIndexFunction.nonneg ht_inv))).trans_eq (by ring))
    have hbdry : Real.exp (-2 * M * t) * ‖x₀ - x_dag‖ ^ 2 ≤ C_4 * C' * φ t⁻¹ := by
      have hφM :=
        hφ'.exp_neg_mul_indexZeroExt_le_of_sigma_le_one (by norm_num) ⟨hM_pos.le, le_rfl⟩ ht
      rw [indexZeroExt_of_pos φ hM_pos] at hφM
      have hexp_le := Real.exp_le_exp.mpr (by nlinarith [hM_pos.le, ht.le] : -2 * M * t ≤ -M * t)
      exact (mul_le_mul hexp_le htail_M (sq_nonneg _) (Real.exp_pos _).le).trans
        ((mul_le_mul_of_nonneg_left hφM hC4).trans_eq' (by ring)) |>.trans_eq (by ring)
    rw [show ‖A‖ ^ 2 = M by rfl, ← intervalIntegral.integral_add_adjacent_intervals hi_1 hi_2,
      mul_add]
    have hC3_le := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) (C_4 * (1 + 3 * C')))
      (hφ'.isIndexFunction.nonneg ht_inv)
    dsimp only [C_3]; linarith

/-- **Converse Theorem `(i) ↔ (ii)`**:
under `φ ∈ InSourceClass φ (‖A‖ ^ 2) σ` (`σ > 0`), deterministic Showalter bias decay
`‖showalterMean A x₀ y t - x_dag‖² ≤ C_3 φ(t⁻¹)` is equivalent to spectral tail decay
`spectralTail A u lam x₀ x_dag s ≤ C_4 φ(s)`. -/
theorem iff_showalterMean_sq_le_spectralTail_le {A : X →L[ℝ] Y}
    {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y} {lam : ℕ → ℝ}
    (hA : IsSingularBasis A u v lam) {x₀ x_dag : X} {y : Y} (hy : A x_dag = y)
    (hx : x₀ - x_dag ∈ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ)
    {φ : ℝ → ℝ} {σ : ℝ} (hφ : InSourceClass φ (‖A‖ ^ 2) σ) :
    (∃ C_3 > 0, ∀ t > 0, ‖showalterMean A x₀ y t - x_dag‖ ^ 2 ≤ C_3 * φ t⁻¹) ↔
      (∃ C_4 > 0, ∀ s > 0, spectralTail A u lam x₀ x_dag s ≤ C_4 * φ s) :=
  ⟨fun ⟨C_3, hC3, h1⟩ ↦ ⟨Real.exp 2 * C_3, mul_pos (Real.exp_pos 2) hC3,
      spectralTail_le_of_showalterMean_sq_le hA hy hx h1⟩,
    fun ⟨_, hC4, h2⟩ ↦ showalterMean_sq_le_of_spectralTail_le hA hy hx hφ hC4.le h2⟩

end ConverseBiasTail

/-! ### 4. Noise-Rate Equivalence `(i) ↔ (iii)`: Literal Counterexamples & Sharp Repairs -/

section ConverseStochastic

/-- **Literal disproof 1** for `φ = holderIndex 1`: the noise-scaling
choice `f(t) = C_φ √(φ(t⁻¹))` is unbounded near `t = 0⁺`, hence NOT in `L^∞(ℝ_+)`. -/
theorem not_isBoundedAuxFun_sqrt_holderIndex_one {C_φ : ℝ} (hC : 0 < C_φ) :
    ¬ IsBoundedAuxFun (fun t : ℝ ↦ C_φ * Real.sqrt (holderIndex 1 t⁻¹)) := by
  intro hf
  set M : ℝ := auxSupNorm (fun t : ℝ ↦ C_φ * Real.sqrt (holderIndex 1 t⁻¹))
  set B : ℝ := max M 0 + 1
  have hB_pos : 0 < B := by positivity
  set eps : ℝ := (C_φ / B) ^ 2
  have hae := ae_restrict_of_ae_restrict_of_subset (fun _ (h : _ ∈ Ioo 0 eps) ↦ h.1.le)
    (ae_abs_le_auxSupNorm_Ici hf)
  have hae_gt : ∀ᵐ t ∂(volume.restrict (Ioo 0 eps)),
      M < |C_φ * Real.sqrt (holderIndex 1 t⁻¹)| := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have h1 : B * Real.sqrt t < C_φ := by
      simpa [mul_comm] using
        (lt_div_iff₀' hB_pos).mp ((Real.sqrt_lt' (div_pos hC hB_pos)).mpr ht.2)
    have hval : B < C_φ * Real.sqrt (holderIndex 1 t⁻¹) := by
      rw [holderIndex_of_pos 1 (inv_pos.mpr ht.1), Real.rpow_one, Real.sqrt_inv]
      exact ((lt_mul_inv_iff₀ (Real.sqrt_pos.mpr ht.1)).mpr h1).trans_eq (by ring)
    exact (by linarith [le_max_left M 0] : M < B).trans_le (hval.le.trans (le_abs_self _))
  have : NeZero (volume.restrict (Ioo 0 eps)) := ⟨fun h0 ↦ by
    have hmem : volume (Ioo 0 eps) = 0 := by simpa using Measure.ext_iff.mp h0 (Ioo 0 eps)
    rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_eq_zero] at hmem
    linarith [sq_pos_of_pos (div_pos hC hB_pos)]⟩
  obtain ⟨t, h1, h2⟩ := (hae.and hae_gt).exists; linarith

private lemma isIndexFunction_div_one_add {ψ : ℝ → ℝ} (hψ : IsIndexFunction ψ) :
    IsIndexFunction (fun x : ℝ ↦ if 0 < x then ψ x / (1 + ψ x) else 0) := by
  refine IsIndexFunction.congr ((isIndexFunction_iff _).mpr
    ⟨fun x hx ↦ div_pos (hψ.pos hx) (add_pos one_pos (hψ.pos hx)),
      hψ.continuousOn.div (continuousOn_const.add hψ.continuousOn)
        (fun x hx ↦ (add_pos one_pos (hψ.pos hx)).ne'),
      fun x hx y hy hxy ↦ ?_,
      (hψ.tendsto_zero.div (tendsto_const_nhds.add hψ.tendsto_zero) (by norm_num)).trans_eq
        (by simp)⟩)
    (fun _ hx ↦ (ite_eq_left_iff.mpr fun h ↦ absurd hx h).symm)
  have hlt := hψ.strictMonoOn hx hy hxy
  rw [div_lt_div_iff₀ (add_pos one_pos (hψ.pos hx)) (add_pos one_pos (hψ.pos hy))]
  change ψ x * (1 + ψ y) < ψ y * (1 + ψ x); linarith

/-- Bounded qualification index function `φ(x) = (x / (1 + x)) ^ 2` on `(0, ∞)` (extended by `0`
on `(-∞, 0]`) used to refute literal `(i) → (iii)` even when `f(t) = √(φ(t⁻¹)) ∈ L^∞`. -/
noncomputable def converseCounterexamplePhi (x : ℝ) : ℝ :=
  if 0 < x then (x / (1 + x)) ^ 2 else 0

theorem converseCounterexamplePhi_def :
    converseCounterexamplePhi = fun x : ℝ ↦ if 0 < x then (x / (1 + x)) ^ 2 else 0 := by rfl

@[simp]
theorem converseCounterexamplePhi_apply (x : ℝ) :
    converseCounterexamplePhi x = if 0 < x then (x / (1 + x)) ^ 2 else 0 := by rfl

theorem converseCounterexamplePhi_of_pos {x : ℝ} (hx : 0 < x) :
    converseCounterexamplePhi x = (x / (1 + x)) ^ 2 := ite_eq_left_iff.mpr fun h ↦ absurd hx h

theorem converseCounterexamplePhi_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    converseCounterexamplePhi x = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx)

theorem isIndexFunction_converseCounterexamplePhi :
    IsIndexFunction converseCounterexamplePhi := by
  have h1 := isIndexFunction_div_one_add isIndexFunction_id
  refine IsIndexFunction.congr ((isIndexFunction_iff _).mpr
    ⟨fun _ hx ↦ sq_pos_of_pos (h1.pos hx), h1.continuousOn.pow 2,
      fun x hx y hy hxy ↦ pow_lt_pow_left₀ (h1.strictMonoOn hx hy hxy) (h1.nonneg hx) two_ne_zero,
      (h1.tendsto_zero.pow 2).trans_eq (by simp)⟩) fun x hx ↦ ?_
  rw [converseCounterexamplePhi_of_pos hx, ite_eq_left_iff.mpr fun h ↦ absurd hx.out h]; rfl

theorem inSourceClassConst_converseCounterexamplePhi (M : ℝ) :
    InSourceClassConst converseCounterexamplePhi M 8 (1 / 2) := by
  refine (inSourceClassConst_iff _ _ _ _).mpr
    ⟨isIndexFunction_converseCounterexamplePhi, by norm_num, by norm_num, fun x hx t ht ↦ ?_⟩
  have ht_inv : 0 < t⁻¹ := inv_pos.mpr ht
  by_cases hxt : x ≤ t⁻¹
  · exact ((div_le_one (isIndexFunction_converseCounterexamplePhi.pos ht_inv)).mpr
      (isIndexFunction_converseCounterexamplePhi.monotoneOn hx.1 ht_inv hxt)).trans
      (one_le_mul_of_one_le_of_one_le (by norm_num)
        (Real.one_le_exp_iff.mpr (by positivity [hx.1.le, ht.le])))
  · push Not at hxt
    rw [converseCounterexamplePhi_of_pos hx.1, converseCounterexamplePhi_of_pos ht_inv]
    have hratio : (x / (1 + x)) / (t⁻¹ / (1 + t⁻¹)) ≤ x * t := by
      rw [show (x / (1 + x)) / (t⁻¹ / (1 + t⁻¹)) = x * (t + 1) / (1 + x) by field_simp [ht.ne'],
        div_le_iff₀ (by linarith [hx.1])]
      have h1xt : 1 < x * t := by rw [inv_eq_one_div, div_lt_iff₀ ht] at hxt; linarith
      nlinarith [hx.1]
    have hdiv_le : (x / (1 + x)) ^ 2 / (t⁻¹ / (1 + t⁻¹)) ^ 2 ≤ (x * t) ^ 2 := by
      rw [← div_pow]; exact pow_le_pow_left₀ (by positivity [hx.1.le, ht_inv.le]) hratio 2
    have hpe := Real.pow_div_factorial_le_exp (x * t * (1 / 2)) (by positivity [hx.1.le, ht.le]) 2
    rw [show (2 : ℕ).factorial = 2 by decide] at hpe
    exact hdiv_le.trans (by linarith)

theorem inSourceClass_converseCounterexamplePhi (M : ℝ) :
    InSourceClass converseCounterexamplePhi M (1 / 2) :=
  (inSourceClassConst_converseCounterexamplePhi M).inSourceClass

private lemma sqrt_converseCounterexamplePhi_eq (t : ℝ) :
    Real.sqrt (converseCounterexamplePhi t⁻¹) = if 0 < t then (1 + t)⁻¹ else 0 := by
  by_cases ht : 0 < t
  · rw [converseCounterexamplePhi_of_pos (inv_pos.mpr ht), ite_eq_left_iff.mpr fun h ↦ absurd ht h,
      show t⁻¹ / (1 + t⁻¹) = (1 + t)⁻¹ by field_simp [ht.ne', (by linarith : 1 + t ≠ 0)]; ring,
      Real.sqrt_sq (inv_nonneg.mpr (by linarith))]
  · rw [converseCounterexamplePhi_of_nonpos (inv_nonpos.mpr (not_lt.mp ht)), Real.sqrt_zero,
      ite_eq_right_iff.mpr fun h ↦ absurd h ht]

private lemma intervalIntegrable_modalVar_of_bound {q_j lam_j C_φ t : ℝ} (hq : 0 ≤ q_j)
    (ht : 0 ≤ t) {f : ℝ → ℝ} (hf : IsBoundedAuxFun f) (hbd : ∀ s ≥ 0, |f s| ≤ C_φ) :
    IntervalIntegrable (fun s ↦ q_j * Real.exp (-2 * lam_j ^ 2 * (t - s)) * (f s) ^ 2)
      volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  have hmeas_f : AEStronglyMeasurable f (volume.restrict (Ioc 0 t)) :=
    ((isBoundedAuxFun_iff f).mp hf).aestronglyMeasurable.mono_measure
      (Measure.restrict_mono (fun _ (h : _ ∈ Ioc 0 t) ↦ h.1.le) le_rfl)
  refine ((by fun_prop : Continuous fun s : ℝ ↦
      q_j * Real.exp (-2 * lam_j ^ 2 * (t - s)) * C_φ ^ 2).continuousOn.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self).mono'
    ((by fun_prop : Continuous fun s : ℝ ↦
      q_j * Real.exp (-2 * lam_j ^ 2 * (t - s))).aestronglyMeasurable.mul (hmeas_f.pow 2)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hq (Real.exp_pos _).le) (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_left
    ((sq_abs (f s)) ▸ pow_le_pow_left₀ (abs_nonneg _) (hbd s hs.1.le) 2)
    (mul_nonneg hq (Real.exp_pos _).le)

/-- **Literal disproof 2**: even when `φ = converseCounterexamplePhi` is
bounded and satisfies `InSourceClass φ M (1 / 2)` for every `M`, and `f(t) = √(φ(t⁻¹))` satisfies
both `IsBoundedAuxFun f` and `f(t) → 0`, on `(greenOp, greenCovEigenval)` with `x₀ = x_dag = 0`
and `y = 0`, `(i)` and `(ii)` hold trivially while `(iii)` fails (`Var(t) ≫ φ(t⁻¹)`). -/
theorem not_literal_converse_iii_of_inSourceClass
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {β : ℕ → ℝ≥0 → Ω → ℝ}
    (hβ : IsIndepBrownianFamily β P) :
    let φ := converseCounterexamplePhi
    let f : ℝ → ℝ := fun t ↦ Real.sqrt (φ t⁻¹)
    InSourceClass φ (‖greenOp‖ ^ 2) (1 / 2) ∧
      IsBoundedAuxFun f ∧ Tendsto f atTop (𝓝 0) ∧
      (∃ C_3 > 0, ∀ t > 0, ‖showalterMean greenOp (0 : Lp ℝ 2 unitIccMeasure) 0 t - 0‖ ^ 2 ≤
        C_3 * φ t⁻¹) ∧
      (∃ C_4 > 0, ∀ s > 0, spectralTail greenOp greenKerPerpBasis greenSingularVal
        (0 : Lp ℝ 2 unitIccMeasure) 0 s ≤ C_4 * φ s) ∧
      ¬ ∃ C_5 > 0, ∀ t : ℝ≥0, 0 < t →
        ∫ ω, ‖(sarMildSolutionL2 greenOp 0 0 hβ greenKerPerpBasis greenSingularVal
          greenCovEigenval f t) ω - 0‖ ^ 2 ∂P ≤ C_5 * φ (t : ℝ)⁻¹ := by
  intro φ f
  have hf_le1 : ∀ s : ℝ, |f s| ≤ 1 := fun s ↦ by
    dsimp only [f, φ]; rw [sqrt_converseCounterexamplePhi_eq]
    split_ifs with hs
    · rw [abs_of_nonneg (inv_nonneg.mpr (by linarith))]; exact inv_le_one_of_one_le₀ (by linarith)
    · simp
  have hf : IsBoundedAuxFun f :=
    IsBoundedAuxFun.of_bound (aestronglyMeasurable_Ici_of_continuousOn_Ioi
      ((((continuousOn_const (c := (1 : ℝ))).add continuousOn_id).inv₀
        fun x hx ↦ (add_pos one_pos hx).ne').congr fun x hx ↦ by
          dsimp only [f, φ]
          rw [sqrt_converseCounterexamplePhi_eq, ite_eq_left_iff.mpr fun h ↦ absurd hx.out h]
          rfl))
      fun s _ ↦ hf_le1 s
  have hf0 : Tendsto f atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_inv_atTop_zero
      (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _) (by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        dsimp only [f, φ]
        rw [sqrt_converseCounterexamplePhi_eq, ite_eq_left_iff.mpr fun h ↦ absurd ht h]
        exact inv_anti₀ ht (by linarith))
  refine ⟨inSourceClass_converseCounterexamplePhi _, hf, hf0,
    ⟨1, zero_lt_one, fun t ht ↦ ?_⟩, ⟨1, zero_lt_one, fun s hs ↦ ?_⟩, ?_⟩
  · rw [showalterMean_exact_sub greenOp 0 0 (map_zero greenOp) t, sub_self, map_zero, norm_zero,
      zero_pow two_ne_zero, one_mul]
    exact isIndexFunction_converseCounterexamplePhi.nonneg (inv_pos.mpr ht)
  · rw [spectralTail_apply]; simp only [sub_self, inner_zero_left, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, ite_self, tsum_zero, one_mul]
    exact isIndexFunction_converseCounterexamplePhi.nonneg hs
  · rintro ⟨C_5, hC5_pos, h3⟩
    set c : ℝ := Real.exp (-1) / (4 * 3 ^ 6 * Real.pi ^ 4)
    have hc_pos : 0 < c := by positivity
    let t : ℝ≥0 := ⟨max 1 ((C_5 / c + 1) ^ 2), le_trans zero_le_one (le_max_left _ _)⟩
    have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := le_max_left _ _
    have ht_pos : 0 < (t : ℝ) := zero_lt_one.trans_le ht_ge1
    have hmse := h3 t ht_pos
    rw [bias_variance_decomposition_sarMildSolutionL2 greenOp 0 0 0 hβ greenKerPerpBasis
      isSingularBasis_greenOp.lam_pos greenCovEigenval_nonneg
      summableInvGramTrace_greenCovEigenval hf t,
      showalterMean_exact_sub greenOp 0 0 (map_zero greenOp) (t : ℝ), sub_self, map_zero,
      norm_zero, zero_pow two_ne_zero, zero_add,
      integral_norm_sarNoiseL2_sq hβ greenKerPerpBasis isSingularBasis_greenOp.lam_pos
        greenCovEigenval_nonneg summableInvGramTrace_greenCovEigenval hf t] at hmse
    set j : ℕ := Nat.ceil ((t : ℝ) ^ (1 / 4 : ℝ))
    have hmode_le : modalSarVariance (greenSingularVal j) (greenCovEigenval j) f t ≤
        ∑' k, modalSarVariance (greenSingularVal k) (greenCovEigenval k) f t :=
      (summable_modalSarVariance isSingularBasis_greenOp.lam_pos
        greenCovEigenval_nonneg summableInvGramTrace_greenCovEigenval hf t).le_tsum j
        fun k _ ↦ modalSarVariance_nonneg (greenCovEigenval_nonneg k) (greenSingularVal k) f t
    have hj1_ge : (t : ℝ) ^ (1 / 4 : ℝ) ≤ (j : ℝ) + 1 := (Nat.le_ceil _).trans (by linarith)
    have hj1_le : (j : ℝ) + 1 ≤ 3 * (t : ℝ) ^ (1 / 4 : ℝ) := by
      have h14 : 1 ≤ (t : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow ht_ge1 (by norm_num)
      linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ (t : ℝ) ^ (1 / 4 : ℝ))]
    have hlam_sq_t : 2 * (greenSingularVal j) ^ 2 * (t : ℝ) ≤ 1 := by
      have hj4 : (t : ℝ) ≤ ((j : ℝ) + 1) ^ 4 := by
        have hp := pow_le_pow_left₀ (by positivity) hj1_ge 4
        rwa [← Real.rpow_natCast ((t : ℝ) ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul ht_pos.le,
          show (1 / 4 : ℝ) * (4 : ℕ) = 1 by norm_num, Real.rpow_one] at hp
      have hlam_eq : (greenSingularVal j) ^ 2 = 1 / (((j : ℝ) + 1) ^ 4 * Real.pi ^ 4) := by
        rw [greenSingularVal_apply, one_div, inv_pow]; ring
      have hpi2 : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
      have hpi4 : (81 : ℝ) ≤ Real.pi ^ 4 := by nlinarith
      rw [hlam_eq, show 2 * (1 / (((j : ℝ) + 1) ^ 4 * Real.pi ^ 4)) * (t : ℝ) =
        (2 * (t : ℝ)) / (((j : ℝ) + 1) ^ 4 * Real.pi ^ 4) by ring, div_le_one (by positivity)]
      nlinarith
    have hint_all := intervalIntegrable_modalVar_of_bound (lam_j := greenSingularVal j)
      (greenCovEigenval_nonneg j) ht_pos.le hf fun s _ ↦ hf_le1 s
    have hi01 := hint_all.mono_set (Set.uIcc_subset_uIcc_left
      (by rw [Set.uIcc_of_le ht_pos.le]; exact ⟨zero_le_one, ht_ge1⟩))
    have hi1t := hint_all.mono_set (Set.uIcc_subset_uIcc_right
      (by rw [Set.uIcc_of_le ht_pos.le]; exact ⟨zero_le_one, ht_ge1⟩))
    have h1t_nn : 0 ≤ ∫ s in (1 : ℝ)..(t : ℝ), greenCovEigenval j *
        Real.exp (-2 * (greenSingularVal j) ^ 2 * ((t : ℝ) - s)) * (f s) ^ 2 :=
      intervalIntegral.integral_nonneg ht_ge1 fun _ _ ↦ by positivity [greenCovEigenval_nonneg j]
    have hlow_01 : greenCovEigenval j * Real.exp (-1) * (1 / 4) ≤
        ∫ s in (0 : ℝ)..1, greenCovEigenval j *
          Real.exp (-2 * (greenSingularVal j) ^ 2 * ((t : ℝ) - s)) * (f s) ^ 2 := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      have hconst : greenCovEigenval j * Real.exp (-1) * (1 / 4) =
          ∫ _ in Ioc (0 : ℝ) 1, greenCovEigenval j * Real.exp (-1) * (1 / 4) ∂volume := by simp
      rw [hconst]
      refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hi01) measurableSet_Ioc
        fun s hs ↦ ?_
      have hexp_ge : Real.exp (-1) ≤ Real.exp (-2 * (greenSingularVal j) ^ 2 * ((t : ℝ) - s)) :=
        Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (greenSingularVal j), hs.1])
      have hfs_ge : (1 / 4 : ℝ) ≤ (f s) ^ 2 := by
        dsimp only [f, φ]
        rw [sqrt_converseCounterexamplePhi_eq, ite_eq_left_iff.mpr fun h ↦ absurd hs.1 h,
          inv_pow, one_div]
        exact inv_anti₀ (sq_pos_of_pos (by linarith [hs.1])) (by nlinarith [hs.1, hs.2])
      exact mul_le_mul (mul_le_mul_of_nonneg_left hexp_ge (greenCovEigenval_nonneg j)) hfs_ge
        (by norm_num) (mul_nonneg (greenCovEigenval_nonneg j) (Real.exp_pos _).le)
    have hqj_lb : (1 / (3 ^ 6 * Real.pi ^ 4)) * (t : ℝ) ^ (-3 / 2 : ℝ) ≤ greenCovEigenval j := by
      have hj6 : ((j : ℝ) + 1) ^ 6 ≤ 3 ^ 6 * (t : ℝ) ^ (3 / 2 : ℝ) := by
        have hrw : ((t : ℝ) ^ (1 / 4 : ℝ)) ^ 6 = (t : ℝ) ^ (3 / 2 : ℝ) := by
          rw [← Real.rpow_natCast ((t : ℝ) ^ (1 / 4 : ℝ)) 6, ← Real.rpow_mul ht_pos.le]
          congr 1; norm_num
        exact (pow_le_pow_left₀ (by positivity) hj1_le 6).trans_eq (by rw [mul_pow, hrw])
      have hq_inv : greenCovEigenval j = (((j : ℝ) + 1) ^ 6 * Real.pi ^ 4)⁻¹ := by
        rw [greenCovEigenval_apply, greenSingularVal_apply]
        have hne : ((j : ℝ) + 1) * Real.pi ≠ 0 := by positivity
        field_simp [hne]
      rw [hq_inv, show (-3 / 2 : ℝ) = -(3 / 2) by norm_num, Real.rpow_neg ht_pos.le, one_div,
        ← mul_inv]
      exact inv_anti₀ (by positivity) (by nlinarith [pow_pos Real.pi_pos 4])
    have hvar_lb : c * (t : ℝ) ^ (-3 / 2 : ℝ) ≤
        modalSarVariance (greenSingularVal j) (greenCovEigenval j) f t := by
      rw [modalSarVariance_def, ← intervalIntegral.integral_add_adjacent_intervals hi01 hi1t]
      have h2 := (mul_le_mul_of_nonneg_left hqj_lb (by positivity :
        0 ≤ Real.exp (-1) * (1 / 4))).trans_eq (by ring :
          Real.exp (-1) * (1 / 4) * greenCovEigenval j =
            greenCovEigenval j * Real.exp (-1) * (1 / 4))
      have hc_eq : c * (t : ℝ) ^ (-3 / 2 : ℝ) =
          (Real.exp (-1) * (1 / 4)) * ((1 / (3 ^ 6 * Real.pi ^ 4)) * (t : ℝ) ^ (-3 / 2 : ℝ)) := by
        dsimp only [c]; ring
      linarith
    have hφ_ub : φ (t : ℝ)⁻¹ ≤ (t : ℝ) ^ (-2 : ℝ) := by
      dsimp only [φ]; rw [converseCounterexamplePhi_of_pos (inv_pos.mpr ht_pos)]
      exact (pow_le_pow_left₀ (div_nonneg (inv_nonneg.mpr ht_pos.le) (by positivity))
        (div_le_self (inv_nonneg.mpr ht_pos.le) (by linarith [inv_pos.mpr ht_pos])) 2).trans_eq
        (by rw [Real.rpow_neg ht_pos.le, Real.rpow_two, inv_pow])
    have h1 := mul_le_mul_of_nonneg_right (hvar_lb.trans (hmode_le.trans (hmse.trans
      (mul_le_mul_of_nonneg_left hφ_ub hC5_pos.le)))) (Real.rpow_nonneg ht_pos.le 2)
    have hl : c * (t : ℝ) ^ (-3 / 2 : ℝ) * (t : ℝ) ^ (2 : ℝ) = c * Real.sqrt (t : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add ht_pos, Real.sqrt_eq_rpow]; congr 2; norm_num
    have hr : C_5 * (t : ℝ) ^ (-2 : ℝ) * (t : ℝ) ^ (2 : ℝ) = C_5 := by
      rw [mul_assoc, ← Real.rpow_add ht_pos, neg_add_cancel, Real.rpow_zero, mul_one]
    have hsqrt_gt : C_5 / c + 1 ≤ Real.sqrt (t : ℝ) :=
      (Real.sqrt_sq (by positivity : 0 ≤ C_5 / c + 1)).symm ▸
        Real.sqrt_le_sqrt (by exact le_max_right _ _)
    have hcc : c * (C_5 / c + 1) = C_5 + c := by field_simp [hc_pos.ne']
    nlinarith [mul_le_mul_of_nonneg_left hsqrt_gt hc_pos.le]

/-- Unconditional implication `(iii) → (i)`: mean-square convergence rate `O(φ(t⁻¹))` immediately
implies deterministic bias convergence rate `O(φ(t⁻¹))` via the bias-variance decomposition. -/
theorem showalterMean_sq_le_of_sarMildSolutionL2_sq_le {Ω X Y : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {β : ℕ → ℝ≥0 → Ω → ℝ}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {A : X →L[ℝ] Y} {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ}
    {v : ℕ → Y} {lam q : ℕ → ℝ} (hA : IsSingularBasis A u v lam)
    (hq : ∀ j, 0 ≤ q j) (htr : SummableInvGramTrace lam q)
    {x₀ x_dag : X} {y : Y} (hβ : IsIndepBrownianFamily β P)
    {f : ℝ → ℝ} (hf : IsBoundedAuxFun f) {φ : ℝ → ℝ} {C_5 : ℝ}
    (h3 : ∀ t : ℝ≥0, 0 < t →
      ∫ ω, ‖(sarMildSolutionL2 A x₀ y hβ u lam q f t) ω - x_dag‖ ^ 2 ∂P ≤ C_5 * φ (t : ℝ)⁻¹) :
    ∀ t > 0, ‖showalterMean A x₀ y t - x_dag‖ ^ 2 ≤ C_5 * φ t⁻¹ := fun t ht ↦ by
  let t_nn : ℝ≥0 := ⟨t, ht.le⟩
  have hbv :=
    bias_variance_decomposition_sarMildSolutionL2 A x₀ x_dag y hβ u hA.lam_pos hq htr hf t_nn
  have hvar_nn : 0 ≤ ∫ ω, ‖(sarNoiseL2 hβ u lam q f t_nn) ω‖ ^ 2 ∂P :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have h3t := h3 t_nn ht
  rw [show (t_nn : ℝ) = t from rfl] at hbv h3t; linarith

/-- **Repaired Converse Equivalence `(i) ↔ (ii) ↔ (iii)`**:
when total SAR noise variance is bounded by `C_v φ(t⁻¹)` for `t ≥ t₀` (`t₀ > 0`), mean-square SAR
convergence `(iii)` is equivalent to deterministic Showalter bias `(i)` and to spectral tail decay
`(ii)`. -/
theorem iff_showalterMean_sq_le_spectralTail_le_sarMildSolutionL2 {Ω X Y : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {β : ℕ → ℝ≥0 → Ω → ℝ}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {A : X →L[ℝ] Y} {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ}
    {v : ℕ → Y} {lam q : ℕ → ℝ} (hA : IsSingularBasis A u v lam)
    (hq : ∀ j, 0 ≤ q j) (htr : SummableInvGramTrace lam q)
    {x₀ x_dag : X} {y : Y} (hy : A x_dag = y)
    (hx : x₀ - x_dag ∈ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ)
    (hβ : IsIndepBrownianFamily β P) {f : ℝ → ℝ} (hf : IsBoundedAuxFun f)
    {φ : ℝ → ℝ} {σ : ℝ} (hφ : InSourceClass φ (‖A‖ ^ 2) σ)
    {t₀ : ℝ≥0} (ht₀ : 0 < t₀) {C_v : ℝ}
    (hvar : ∀ t : ℝ≥0, t₀ ≤ t →
      ∑' j : ℕ, modalSarVariance (lam j) (q j) f t ≤ C_v * φ (t : ℝ)⁻¹) :
    ((∃ C_3 > 0, ∀ t > 0, ‖showalterMean A x₀ y t - x_dag‖ ^ 2 ≤ C_3 * φ t⁻¹) ↔
      (∃ C_4 > 0, ∀ s > 0, spectralTail A u lam x₀ x_dag s ≤ C_4 * φ s)) ∧
    ((∃ C_3 > 0, ∀ t > 0, ‖showalterMean A x₀ y t - x_dag‖ ^ 2 ≤ C_3 * φ t⁻¹) ↔
      (∃ C_5 > 0, ∀ t : ℝ≥0, 0 < t →
        ∫ ω, ‖(sarMildSolutionL2 A x₀ y hβ u lam q f t) ω - x_dag‖ ^ 2 ∂P ≤
          C_5 * φ (t : ℝ)⁻¹)) := by
  refine ⟨iff_showalterMean_sq_le_spectralTail_le hA hy hx hφ, ⟨?_, ?_⟩⟩
  · rintro ⟨C_3, _, h1⟩
    have hidx := hφ.isIndexFunction
    have hφ_t0 : 0 < φ (t₀ : ℝ)⁻¹ := hidx.pos (inv_pos.mpr ht₀)
    set V₀ : ℝ := (1 / 2) * (auxSupNorm f) ^ 2 * invGramTrace lam q
    set C_v' : ℝ := max C_v (V₀ / φ (t₀ : ℝ)⁻¹)
    refine ⟨C_3 + max C_v' 1, by linarith [le_max_right C_v' 1], fun t ht ↦ ?_⟩
    rw [bias_variance_decomposition_sarMildSolutionL2 A x₀ x_dag y hβ u hA.lam_pos hq htr hf t]
    have hvar_t : ∫ ω, ‖(sarNoiseL2 hβ u lam q f t) ω‖ ^ 2 ∂P ≤ C_v' * φ (t : ℝ)⁻¹ := by
      by_cases ht_ge : t₀ ≤ t
      · rw [integral_norm_sarNoiseL2_sq hβ u hA.lam_pos hq htr hf t]
        exact (hvar t ht_ge).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (hidx.nonneg (inv_pos.mpr ht)))
      · push Not at ht_ge
        have hbd := integral_norm_sarNoiseL2_sq_le_half_invGramTrace hβ u hA.lam_pos hq htr hf t
        have hφ_le := hidx.monotoneOn (inv_pos.mpr ht₀) (inv_pos.mpr ht) (inv_anti₀ ht ht_ge.le)
        have hV₀_le : V₀ ≤ (V₀ / φ (t₀ : ℝ)⁻¹) * φ (t : ℝ)⁻¹ := calc
          V₀ = (V₀ / φ (t₀ : ℝ)⁻¹) * φ (t₀ : ℝ)⁻¹ := (div_mul_cancel₀ _ hφ_t0.ne').symm
          _ ≤ (V₀ / φ (t₀ : ℝ)⁻¹) * φ (t : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hφ_le
              (div_nonneg (mul_nonneg (by positivity) (invGramTrace_nonneg hq)) hφ_t0.le)
        exact hbd.trans (hV₀_le.trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (hidx.nonneg (inv_pos.mpr ht))))
    have hnoise := hvar_t.trans
      (mul_le_mul_of_nonneg_right (le_max_left C_v' 1) (hidx.nonneg (inv_pos.mpr ht)))
    linarith [h1 (t : ℝ) ht]
  · rintro ⟨C_5, hC5, h3⟩
    exact ⟨C_5, hC5, showalterMean_sq_le_of_sarMildSolutionL2_sq_le hA hq htr hβ hf h3⟩

private lemma inSourceClass_div_one_add {φ ψ : ℝ → ℝ} {M σ : ℝ} (hφ : IsIndexFunction φ)
    (hψ : InSourceClass ψ M σ) (heq : ∀ x > 0, φ x = ψ x / (1 + ψ x)) :
    InSourceClass φ M σ := by
  have hψ_idx := hψ.isIndexFunction
  refine inSourceClass_of_isCoveredBy hφ hψ ((isCoveredBy_iff _ _ _).mpr ?_)
  by_cases hM : 0 < M
  · refine ⟨1 / (1 + ψ M), div_pos zero_lt_one (by linarith [hψ_idx.pos hM]),
      1, zero_lt_one, fun t ht x hx ↦ ?_⟩
    have ht_inv : 0 < t⁻¹ := inv_pos.mpr (by linarith)
    have hx_pos : 0 < x := ht_inv.trans_le hx.1
    rw [show ψ t⁻¹ / φ t⁻¹ = 1 + ψ t⁻¹ by
        rw [heq t⁻¹ ht_inv]; field_simp [(hψ_idx.pos ht_inv).ne'],
      show ψ x / φ x = 1 + ψ x by rw [heq x hx_pos]; field_simp [(hψ_idx.pos hx_pos).ne']]
    have hle := hψ_idx.monotoneOn ht_inv hM (hx.1.trans hx.2)
    have h1M : 0 < 1 + ψ M := by linarith [hψ_idx.pos hM]
    calc 1 / (1 + ψ M) * (1 + ψ t⁻¹) ≤ 1 / (1 + ψ M) * (1 + ψ M) :=
          mul_le_mul_of_nonneg_left (by linarith) (div_nonneg zero_le_one h1M.le)
      _ = 1 := div_mul_cancel₀ _ h1M.ne'
      _ ≤ 1 + ψ x := le_add_of_nonneg_right (hψ_idx.nonneg hx_pos)
  · exact ⟨1, zero_lt_one, 1, zero_lt_one, fun t ht x hx ↦
      False.elim (by linarith [inv_pos.mpr (by linarith : 0 < t), hx.1, hx.2])⟩

private lemma isBoundedAuxFun_sqrt_of_le_one {φ : ℝ → ℝ} (hφ : IsIndexFunction φ)
    (hbd : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) {C_φ : ℝ} (hC : 0 < C_φ) :
    IsBoundedAuxFun (fun t : ℝ ↦ C_φ * Real.sqrt (φ t⁻¹)) ∧
      ∀ s, |C_φ * Real.sqrt (φ s⁻¹)| ≤ C_φ := by
  have hle : ∀ s, |C_φ * Real.sqrt (φ s⁻¹)| ≤ C_φ := fun s ↦
    (abs_of_nonneg (mul_nonneg hC.le (Real.sqrt_nonneg _))).trans_le
      (mul_le_of_le_one_right hC.le (Real.sqrt_le_one.mpr (hbd _).2))
  refine ⟨IsBoundedAuxFun.of_bound (aestronglyMeasurable_Ici_of_continuousOn_Ioi ?_)
    fun s _ ↦ hle s, hle⟩
  exact continuousOn_const.mul ((hφ.continuousOn.comp
    (continuousOn_id.inv₀ fun _ (hx : _ ∈ Ioi (0 : ℝ)) ↦ hx.out.ne')
    fun _ (hx : _ ∈ Ioi (0 : ℝ)) ↦ inv_pos.mpr hx.out).sqrt)

private lemma div_one_add_mem_Icc {φ ψ : ℝ → ℝ} (hψ : IsIndexFunction ψ)
    (heq : ∀ x, φ x = if 0 < x then ψ x / (1 + ψ x) else 0) (x : ℝ) :
    0 ≤ φ x ∧ φ x ≤ 1 := by
  rw [heq]; split_ifs with hx
  · exact ⟨div_nonneg (hψ.nonneg hx) (by linarith [hψ.nonneg hx]),
      (div_le_one (by linarith [hψ.nonneg hx])).mpr (by linarith [hψ.nonneg hx])⟩
  · norm_num

private lemma integral_modalVar_left_exp_le {q_j lam_j t a C_φ : ℝ} (hq : 0 ≤ q_j)
    (hlam : lam_j ≠ 0) (ht : 0 < t) (ha0 : 0 ≤ a) (hat2 : a ≤ t / 2) {f g : ℝ → ℝ}
    (hf : IsBoundedAuxFun f) (hbd : ∀ s ≥ 0, |f s| ≤ C_φ)
    (hg_int : IntervalIntegrable g volume 0 a) (hfg : ∀ s ∈ Set.Ioc 0 a, (f s) ^ 2 ≤ g s) :
    (∫ s in (0 : ℝ)..a, q_j * Real.exp (-2 * lam_j ^ 2 * (t - s)) * (f s) ^ 2) ≤
      (q_j / lam_j ^ 2) * (t⁻¹ * ∫ s in (0 : ℝ)..a, g s) := by
  have hi_1 := (intervalIntegrable_modalVar_of_bound (lam_j := lam_j) hq ht.le hf hbd).mono_set
    (Set.uIcc_subset_uIcc_left
      (by rw [Set.uIcc_of_le ht.le]; exact ⟨ha0, hat2.trans (half_le_self ht.le)⟩))
  have hdom : (∫ s in (0 : ℝ)..a, q_j * Real.exp (-2 * lam_j ^ 2 * (t - s)) * (f s) ^ 2) ≤
      (q_j * Real.exp (-lam_j ^ 2 * t)) * ∫ s in (0 : ℝ)..a, g s := by
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le ha0,
      intervalIntegral.integral_of_le ha0]
    refine setIntegral_mono_on ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha0).mp hi_1)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha0).mp (hg_int.const_mul _))
      measurableSet_Ioc fun s hs ↦ ?_
    have hexp : Real.exp (-2 * lam_j ^ 2 * (t - s)) ≤ Real.exp (-lam_j ^ 2 * t) :=
      Real.exp_le_exp.mpr (by nlinarith [sq_nonneg lam_j, hs.2, hat2])
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hexp hq) (hfg s hs) (sq_nonneg _)
      (mul_nonneg hq (Real.exp_pos _).le)).trans_eq (by ring)
  have hg_nn : 0 ≤ ∫ s in (0 : ℝ)..a, g s := by
    rw [intervalIntegral.integral_of_le ha0]
    exact setIntegral_nonneg measurableSet_Ioc fun s hs ↦ (sq_nonneg _).trans (hfg s hs)
  have hmul : q_j * Real.exp (-lam_j ^ 2 * t) * t ≤ q_j / lam_j ^ 2 := by
    have hlt : (lam_j ^ 2 * t) * Real.exp (-(lam_j ^ 2 * t)) ≤ 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
      linarith [Real.add_one_le_exp (lam_j ^ 2 * t)]
    exact ((show q_j * Real.exp (-lam_j ^ 2 * t) * t =
      (q_j / lam_j ^ 2) * ((lam_j ^ 2 * t) * Real.exp (-(lam_j ^ 2 * t))) by
        field_simp [pow_ne_zero 2 hlam])).symm ▸
      mul_le_of_le_one_right (div_nonneg hq (sq_nonneg _)) hlt
  calc (∫ s in (0 : ℝ)..a, q_j * Real.exp (-2 * lam_j ^ 2 * (t - s)) * (f s) ^ 2)
      ≤ (q_j * Real.exp (-lam_j ^ 2 * t) * t) * (t⁻¹ * ∫ s in (0 : ℝ)..a, g s) :=
        hdom.trans_eq (by field_simp [ht.ne'])
    _ ≤ (q_j / lam_j ^ 2) * (t⁻¹ * ∫ s in (0 : ℝ)..a, g s) :=
        mul_le_mul_of_nonneg_right hmul (mul_nonneg (inv_nonneg.mpr ht.le) hg_nn)

private lemma tsum_modalSarVariance_le_of_split {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {A : X →L[ℝ] Y} {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ}
    {v : ℕ → Y} {lam q : ℕ → ℝ} (hA : IsSingularBasis A u v lam)
    (hq : ∀ j, 0 ≤ q j) (htr : SummableInvGramTrace lam q)
    {f : ℝ → ℝ} (hf : IsBoundedAuxFun f) {C_φ : ℝ} (hbd : ∀ s ≥ 0, |f s| ≤ C_φ)
    {t : ℝ≥0} {a M₁ M₂ : ℝ} (ha0 : 0 ≤ a) (hat : a ≤ (t : ℝ)) (hM2 : 0 ≤ M₂)
    (hleft : ∀ j : ℕ, (∫ s in (0 : ℝ)..a,
        q j * Real.exp (-2 * (lam j) ^ 2 * ((t : ℝ) - s)) * (f s) ^ 2) ≤
        (q j / (lam j) ^ 2) * M₁)
    (hright : ∀ s ∈ Set.Icc a (t : ℝ), (f s) ^ 2 ≤ M₂) :
    ∑' j : ℕ, modalSarVariance (lam j) (q j) f t ≤ invGramTrace lam q * (M₁ + M₂ / 2) := by
  have hmode : ∀ j : ℕ, modalSarVariance (lam j) (q j) f t ≤
      (q j / (lam j) ^ 2) * (M₁ + M₂ / 2) := fun j ↦ by
    have hint_all := intervalIntegrable_modalVar_of_bound (lam_j := lam j) (hq j)
      t.coe_nonneg hf hbd
    have hi_1 := hint_all.mono_set (Set.uIcc_subset_uIcc_left
      (by rw [Set.uIcc_of_le t.coe_nonneg]; exact ⟨ha0, hat⟩))
    have hi_2 := hint_all.mono_set (Set.uIcc_subset_uIcc_right
      (by rw [Set.uIcc_of_le t.coe_nonneg]; exact ⟨ha0, hat⟩))
    have hpart2 : (∫ s in a..(t : ℝ),
        q j * Real.exp (-2 * (lam j) ^ 2 * ((t : ℝ) - s)) * (f s) ^ 2) ≤
        (q j / (lam j) ^ 2) * (M₂ / 2) := by
      have him := intervalIntegral.integral_mono_on hat hi_2
        ((by fun_prop : Continuous fun s ↦
          M₂ * (q j * Real.exp (-2 * (lam j) ^ 2 * ((t : ℝ) - s)))).intervalIntegrable a (t : ℝ))
        fun s hs ↦ (mul_le_mul_of_nonneg_left (hright s hs)
          (mul_nonneg (hq j) (Real.exp_pos _).le)).trans_eq (by ring)
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at him
      set c : ℝ := 2 * (lam j) ^ 2
      have hc : 0 < c := by positivity [hA.lam_pos j]
      have hexp_le : (∫ s in a..(t : ℝ), Real.exp (-2 * (lam j) ^ 2 * ((t : ℝ) - s))) ≤ c⁻¹ := by
        let G : ℝ → ℝ := fun s ↦ Real.exp (-c * ((t : ℝ) - s)) / c
        have hd : ∀ s ∈ Set.uIcc a (t : ℝ),
            HasDerivAt G (Real.exp (-2 * (lam j) ^ 2 * ((t : ℝ) - s))) s := fun s _ ↦ by
          have hlin : HasDerivAt (fun u : ℝ ↦ -c * ((t : ℝ) - u)) c s := by
            simpa using ((hasDerivAt_const s (t : ℝ)).sub (hasDerivAt_id s)).const_mul (-c)
          exact ((Real.hasDerivAt_exp _).comp s hlin |>.div_const c).congr_deriv
            (by dsimp [c]; field_simp [(hA.lam_pos j).ne'])
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((by fun_prop : Continuous _).intervalIntegrable a (t : ℝ))]
        simp only [G, sub_self, mul_zero, Real.exp_zero, div_eq_mul_inv, one_mul]
        linarith [mul_nonneg (Real.exp_pos (-c * ((t : ℝ) - a))).le (inv_nonneg.mpr hc.le)]
      calc (∫ s in a..(t : ℝ), q j * Real.exp (-2 * (lam j) ^ 2 * ((t : ℝ) - s)) * (f s) ^ 2)
          ≤ M₂ * (q j * ∫ s in a..(t : ℝ), Real.exp (-2 * (lam j) ^ 2 * ((t : ℝ) - s))) := him
        _ ≤ M₂ * (q j * c⁻¹) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le (hq j)) hM2
        _ = (q j / (lam j) ^ 2) * (M₂ / 2) := by dsimp only [c]; ring
    rw [modalSarVariance_def, ← intervalIntegral.integral_add_adjacent_intervals hi_1 hi_2]
    exact (add_le_add (hleft j) hpart2).trans_eq (by ring)
  have htsum := Summable.tsum_le_tsum hmode (summable_modalSarVariance hA.lam_pos hq htr hf t)
    (((summableInvGramTrace_iff lam q).mp htr).mul_right (M₁ + M₂ / 2))
  rwa [tsum_mul_right, ← invGramTrace_def] at htsum

/-- Bounded Hölder index function `x ↦ x^p / (1 + x^p)` on `(0, ∞)` (extended by `0` on
`(-∞, 0]`). For `0 < p < 1`, it satisfies both `InSourceClass` and unconditional `(i) ↔ (iii)`. -/
noncomputable def boundedHolderIndex (p x : ℝ) : ℝ :=
  if 0 < x then x ^ p / (1 + x ^ p) else 0

theorem boundedHolderIndex_def (p : ℝ) :
    boundedHolderIndex p = fun x : ℝ ↦ if 0 < x then x ^ p / (1 + x ^ p) else 0 := by rfl

@[simp]
theorem boundedHolderIndex_apply (p x : ℝ) :
    boundedHolderIndex p x = if 0 < x then x ^ p / (1 + x ^ p) else 0 := by rfl

theorem boundedHolderIndex_of_pos (p : ℝ) {x : ℝ} (hx : 0 < x) :
    boundedHolderIndex p x = x ^ p / (1 + x ^ p) := ite_eq_left_iff.mpr fun h ↦ absurd hx h

theorem boundedHolderIndex_of_nonpos (p : ℝ) {x : ℝ} (hx : x ≤ 0) :
    boundedHolderIndex p x = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx)

theorem isIndexFunction_boundedHolderIndex {p : ℝ} (hp : 0 < p) :
    IsIndexFunction (boundedHolderIndex p) :=
  (isIndexFunction_div_one_add (isIndexFunction_holderIndex hp)).congr fun x hx ↦ by
    dsimp only; rw [ite_eq_left_iff.mpr fun h ↦ absurd hx.out h, holderIndex_of_pos p hx.out,
      boundedHolderIndex_of_pos p hx.out]

theorem inSourceClass_boundedHolderIndex {p σ : ℝ} (hp : 0 < p) (hσ : 0 < σ) (M : ℝ) :
    InSourceClass (boundedHolderIndex p) M σ :=
  inSourceClass_div_one_add (isIndexFunction_boundedHolderIndex hp)
    (inSourceClass_holderIndex hp hσ M) fun _ hx ↦ by
      rw [boundedHolderIndex_of_pos p hx, holderIndex_of_pos p hx]

/-- **Unconditional Hölder converse equivalence (`0 < p < 1`)**: for
`φ = boundedHolderIndex p` and `f(t) = C_φ √(φ(t⁻¹))`, `f ∈ L^∞(ℝ_+)` and total variance is
`O(φ(t⁻¹))`, so `(i) ↔ (ii) ↔ (iii)` holds unconditionally. -/
theorem iff_sarMildSolutionL2_boundedHolderIndex {Ω X Y : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {β : ℕ → ℝ≥0 → Ω → ℝ}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {A : X →L[ℝ] Y} {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ}
    {v : ℕ → Y} {lam q : ℕ → ℝ} (hA : IsSingularBasis A u v lam)
    (hq : ∀ j, 0 ≤ q j) (htr : SummableInvGramTrace lam q)
    {x₀ x_dag : X} {y : Y} (hy : A x_dag = y)
    (hx : x₀ - x_dag ∈ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ)
    (hβ : IsIndepBrownianFamily β P) {p C_φ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hCφ : 0 < C_φ) :
    let φ := boundedHolderIndex p
    let f : ℝ → ℝ := fun t ↦ C_φ * Real.sqrt (φ t⁻¹)
    IsBoundedAuxFun f ∧
      ((∃ C_3 > 0, ∀ t > 0, ‖showalterMean A x₀ y t - x_dag‖ ^ 2 ≤ C_3 * φ t⁻¹) ↔
        (∃ C_4 > 0, ∀ s > 0, spectralTail A u lam x₀ x_dag s ≤ C_4 * φ s)) ∧
      ((∃ C_3 > 0, ∀ t > 0, ‖showalterMean A x₀ y t - x_dag‖ ^ 2 ≤ C_3 * φ t⁻¹) ↔
        (∃ C_5 > 0, ∀ t : ℝ≥0, 0 < t →
          ∫ ω, ‖(sarMildSolutionL2 A x₀ y hβ u lam q f t) ω - x_dag‖ ^ 2 ∂P ≤
            C_5 * φ (t : ℝ)⁻¹)) := by
  intro φ f
  have hφ_idx := isIndexFunction_boundedHolderIndex hp0
  have hbd01 := div_one_add_mem_Icc (φ := φ) (isIndexFunction_holderIndex hp0) fun x ↦ by
    dsimp only [φ]; by_cases hx : 0 < x
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h, boundedHolderIndex_of_pos p hx,
        holderIndex_of_pos p hx]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx, boundedHolderIndex_of_nonpos p (not_lt.mp hx)]
  obtain ⟨hf_bounded, hf_le⟩ := isBoundedAuxFun_sqrt_of_le_one hφ_idx hbd01 hCφ
  have hvar : ∀ t : ℝ≥0, (1 : ℝ≥0) ≤ t →
      ∑' j : ℕ, modalSarVariance (lam j) (q j) f t ≤
        (invGramTrace lam q * C_φ ^ 2 * (2 / (1 - p) + (2 : ℝ) ^ p)) * φ (t : ℝ)⁻¹ := by
    intro t ht1
    have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := ht1
    have ht_pos : 0 < (t : ℝ) := zero_lt_one.trans_le ht_ge1
    have ht2_pos : 0 < (t : ℝ) / 2 := half_pos ht_pos
    have h1p : 0 < 1 - p := sub_pos.mpr hp1
    have hfs_sq_le : ∀ s > 0, (f s) ^ 2 ≤ C_φ ^ 2 * s ^ (-p) := fun s hs ↦ by
      dsimp only [f, φ]
      rw [mul_pow, Real.sq_sqrt (hφ_idx.nonneg (inv_pos.mpr hs)),
        boundedHolderIndex_of_pos p (inv_pos.mpr hs), Real.inv_rpow hs.le, Real.rpow_neg hs.le]
      exact mul_le_mul_of_nonneg_left
        (div_le_self (by positivity) (le_add_of_nonneg_right (by positivity))) (sq_nonneg _)
    have hint_eval : (t : ℝ)⁻¹ * ∫ s in (0 : ℝ)..((t : ℝ) / 2), C_φ ^ 2 * s ^ (-p) ≤
        C_φ ^ 2 / (1 - p) * (t : ℝ) ^ (-p) := by
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
        Real.zero_rpow (by linarith), sub_zero, show -p + 1 = 1 - p by ring]
      have hp1_le : ((t : ℝ) / 2) ^ (1 - p) ≤ (t : ℝ) * (t : ℝ) ^ (-p) :=
        (Real.rpow_le_rpow ht2_pos.le (half_le_self ht_pos.le) h1p.le).trans_eq
          (by rw [show (1 - p : ℝ) = 1 + (-p) by ring, Real.rpow_add ht_pos, Real.rpow_one])
      calc (t : ℝ)⁻¹ * (C_φ ^ 2 * (((t : ℝ) / 2) ^ (1 - p) / (1 - p)))
          ≤ (t : ℝ)⁻¹ * (C_φ ^ 2 * (((t : ℝ) * (t : ℝ) ^ (-p)) / (1 - p))) := by gcongr
        _ = C_φ ^ 2 / (1 - p) * (t : ℝ) ^ (-p) := by field_simp [ht_pos.ne']
    have hleft : ∀ j : ℕ, (∫ s in (0 : ℝ)..((t : ℝ) / 2),
        q j * Real.exp (-2 * (lam j) ^ 2 * ((t : ℝ) - s)) * (f s) ^ 2) ≤
        (q j / (lam j) ^ 2) * (C_φ ^ 2 / (1 - p) * (t : ℝ) ^ (-p)) := fun j ↦
      (integral_modalVar_left_exp_le (hq j) (hA.lam_pos j).ne' ht_pos ht2_pos.le le_rfl
        hf_bounded (fun s _ ↦ hf_le s)
        ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul (C_φ ^ 2))
        fun s hs ↦ hfs_sq_le s hs.1).trans
        (mul_le_mul_of_nonneg_left hint_eval (div_nonneg (hq j) (sq_nonneg _)))
    have hright : ∀ s ∈ Set.Icc ((t : ℝ) / 2) (t : ℝ),
        (f s) ^ 2 ≤ C_φ ^ 2 * (2 : ℝ) ^ p * (t : ℝ) ^ (-p) := fun s hs ↦ by
      have hpow_2t : ((t : ℝ) / 2) ^ (-p) = (2 : ℝ) ^ p * (t : ℝ) ^ (-p) := by
        rw [Real.rpow_neg (by positivity), Real.div_rpow ht_pos.le (by positivity), inv_div,
          Real.rpow_neg ht_pos.le, div_eq_mul_inv, mul_comm]
      exact (hfs_sq_le s (ht2_pos.trans_le hs.1)).trans
        ((mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_nonpos ht2_pos hs.1
          (by linarith : -p ≤ 0)).trans_eq hpow_2t) (sq_nonneg _)).trans_eq (by ring))
    have htsum := tsum_modalSarVariance_le_of_split hA hq htr hf_bounded (fun s _ ↦ hf_le s)
      ht2_pos.le (half_le_self ht_pos.le) (by positivity) hleft hright
    have htp_le : (t : ℝ) ^ (-p) ≤ 2 * φ (t : ℝ)⁻¹ := by
      dsimp only [φ]
      rw [boundedHolderIndex_of_pos p (inv_pos.mpr ht_pos), Real.inv_rpow ht_pos.le,
        Real.rpow_neg ht_pos.le, mul_div_assoc', le_div_iff₀ (by positivity)]
      nlinarith [inv_le_one_of_one_le₀ (Real.one_le_rpow ht_ge1 hp0.le),
        inv_nonneg.mpr (Real.rpow_nonneg ht_pos.le p)]
    calc ∑' j : ℕ, modalSarVariance (lam j) (q j) f t
        ≤ invGramTrace lam q * C_φ ^ 2 * (1 / (1 - p) + (2 : ℝ) ^ p / 2) * (t : ℝ) ^ (-p) :=
          htsum.trans_eq (by ring)
      _ ≤ invGramTrace lam q * C_φ ^ 2 * (1 / (1 - p) + (2 : ℝ) ^ p / 2) * (2 * φ (t : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left htp_le (by positivity [invGramTrace_nonneg hq (lam := lam)])
      _ = (invGramTrace lam q * C_φ ^ 2 * (2 / (1 - p) + (2 : ℝ) ^ p)) * φ (t : ℝ)⁻¹ := by ring
  exact ⟨hf_bounded, iff_showalterMean_sq_le_spectralTail_le_sarMildSolutionL2 hA hq htr hy hx hβ
    hf_bounded (inSourceClass_boundedHolderIndex hp0 (by norm_num : (0 : ℝ) < 1 / 2) (‖A‖ ^ 2))
    zero_lt_one hvar⟩

/-- Bounded logarithmic index function `x ↦ concaveLogIndex μ x / (1 + concaveLogIndex μ x)` on
`(0, ∞)` (extended by `0` on `(-∞, 0]`). For all `μ > 0`, it satisfies both `InSourceClass` and
unconditional `(i) ↔ (ii) ↔ (iii)`. -/
noncomputable def boundedLogIndex (μ x : ℝ) : ℝ :=
  if 0 < x then concaveLogIndex μ x / (1 + concaveLogIndex μ x) else 0

theorem boundedLogIndex_def (μ : ℝ) :
    boundedLogIndex μ =
      fun x : ℝ ↦ if 0 < x then concaveLogIndex μ x / (1 + concaveLogIndex μ x) else 0 := by rfl

@[simp]
theorem boundedLogIndex_apply (μ x : ℝ) :
    boundedLogIndex μ x =
      if 0 < x then concaveLogIndex μ x / (1 + concaveLogIndex μ x) else 0 := by rfl

theorem boundedLogIndex_of_pos (μ : ℝ) {x : ℝ} (hx : 0 < x) :
    boundedLogIndex μ x = concaveLogIndex μ x / (1 + concaveLogIndex μ x) :=
  ite_eq_left_iff.mpr fun h ↦ absurd hx h

theorem boundedLogIndex_of_nonpos (μ : ℝ) {x : ℝ} (hx : x ≤ 0) :
    boundedLogIndex μ x = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx)

theorem isIndexFunction_boundedLogIndex {μ : ℝ} (hμ : 0 < μ) :
    IsIndexFunction (boundedLogIndex μ) :=
  (isIndexFunction_div_one_add (isIndexFunction_concaveLogIndex hμ)).congr fun x hx ↦ by
    dsimp only; rw [ite_eq_left_iff.mpr fun h ↦ absurd hx.out h, boundedLogIndex_of_pos μ hx.out]

theorem inSourceClass_boundedLogIndex {μ σ : ℝ} (hμ : 0 < μ) (hσ : 0 < σ) (M : ℝ) :
    InSourceClass (boundedLogIndex μ) M σ :=
  inSourceClass_div_one_add (isIndexFunction_boundedLogIndex hμ)
    (inSourceClass_concaveLogIndex hμ hσ M) fun _ hx ↦ boundedLogIndex_of_pos μ hx

/-- **Unconditional logarithmic converse equivalence (`μ > 0`)**: for
`φ = boundedLogIndex μ` and `f(t) = C_φ √(φ(t⁻¹))`, `f ∈ L^∞(ℝ_+)` and total variance is
`O(φ(t⁻¹))`, so `(i) ↔ (ii) ↔ (iii)` holds unconditionally. -/
theorem iff_sarMildSolutionL2_boundedLogIndex {Ω X Y : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {β : ℕ → ℝ≥0 → Ω → ℝ}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {A : X →L[ℝ] Y} {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ}
    {v : ℕ → Y} {lam q : ℕ → ℝ} (hA : IsSingularBasis A u v lam)
    (hq : ∀ j, 0 ≤ q j) (htr : SummableInvGramTrace lam q)
    {x₀ x_dag : X} {y : Y} (hy : A x_dag = y)
    (hx : x₀ - x_dag ∈ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ)
    (hβ : IsIndepBrownianFamily β P) {μ C_φ : ℝ} (hμ : 0 < μ) (hCφ : 0 < C_φ) :
    let φ := boundedLogIndex μ
    let f : ℝ → ℝ := fun t ↦ C_φ * Real.sqrt (φ t⁻¹)
    IsBoundedAuxFun f ∧
      ((∃ C_3 > 0, ∀ t > 0, ‖showalterMean A x₀ y t - x_dag‖ ^ 2 ≤ C_3 * φ t⁻¹) ↔
        (∃ C_4 > 0, ∀ s > 0, spectralTail A u lam x₀ x_dag s ≤ C_4 * φ s)) ∧
      ((∃ C_3 > 0, ∀ t > 0, ‖showalterMean A x₀ y t - x_dag‖ ^ 2 ≤ C_3 * φ t⁻¹) ↔
        (∃ C_5 > 0, ∀ t : ℝ≥0, 0 < t →
          ∫ ω, ‖(sarMildSolutionL2 A x₀ y hβ u lam q f t) ω - x_dag‖ ^ 2 ∂P ≤
            C_5 * φ (t : ℝ)⁻¹)) := by
  intro φ f
  have hφ_idx := isIndexFunction_boundedLogIndex hμ
  have hlog_idx := isIndexFunction_concaveLogIndex hμ
  have hbd01 := div_one_add_mem_Icc (φ := φ) hlog_idx fun _ ↦ rfl
  obtain ⟨hf_bounded, hf_le⟩ := isBoundedAuxFun_sqrt_of_le_one hφ_idx hbd01 hCφ
  let t₀_r : ℝ := max 4 (Real.exp (2 * (μ + 1)))
  have ht₀_ge4 : 4 ≤ t₀_r := le_max_left _ _
  let t₀ : ℝ≥0 := ⟨t₀_r, by linarith⟩
  set C_v : ℝ := invGramTrace lam q * C_φ ^ 2 * (2 * (2 * μ) ^ μ + (2 : ℝ) ^ μ)
  have hvar : ∀ t : ℝ≥0, t₀ ≤ t →
      ∑' j : ℕ, modalSarVariance (lam j) (q j) f t ≤ C_v * φ (t : ℝ)⁻¹ := by
    intro t ht
    have ht_ge4 : 4 ≤ (t : ℝ) := ht₀_ge4.trans ht
    have ht_pos : 0 < (t : ℝ) := by linarith
    have hsqrt_pos : 0 < Real.sqrt (t : ℝ) := Real.sqrt_pos.mpr ht_pos
    have hsqrt_le2 : Real.sqrt (t : ℝ) ≤ (t : ℝ) / 2 := by
      have hge2 : 2 ≤ Real.sqrt (t : ℝ) :=
        (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)).symm ▸ Real.sqrt_le_sqrt (by linarith)
      nlinarith [Real.sq_sqrt ht_pos.le]
    have hsqrt_le_t : Real.sqrt (t : ℝ) ≤ (t : ℝ) := by nlinarith [Real.sq_sqrt ht_pos.le]
    have hsqrt_inv_le : (Real.sqrt (t : ℝ))⁻¹ ≤ Real.exp (-μ - 1) := by
      have he1 : Real.exp (μ + 1) ≤ Real.sqrt (t : ℝ) := by
        rw [← Real.sqrt_sq (Real.exp_pos _).le, ← Real.exp_nat_mul]
        exact Real.sqrt_le_sqrt (by simpa [mul_comm] using (le_max_right 4 _).trans ht)
      exact (inv_anti₀ (Real.exp_pos _) he1).trans_eq (by rw [← Real.exp_neg]; congr 1; ring)
    have hlog_ge1 : 1 ≤ Real.log (t : ℝ) := (Real.log_exp 1) ▸ Real.log_le_log (Real.exp_pos 1)
      ((Real.exp_le_exp.mpr (by linarith)).trans ((le_max_right 4 _).trans ht))
    have hlog_pos : 0 < Real.log (t : ℝ) := by linarith
    have hφ_t_eq : concaveLogIndex μ (t : ℝ)⁻¹ = (Real.log (t : ℝ)) ^ (-μ) := by
      rw [concaveLogIndex_of_mem_Ioc μ ⟨inv_pos.mpr ht_pos,
        (inv_anti₀ hsqrt_pos hsqrt_le_t).trans hsqrt_inv_le⟩, one_div, inv_inv]
    have hinv_sqrt_le_φ : (Real.sqrt (t : ℝ))⁻¹ ≤ (2 * μ) ^ μ * (Real.log (t : ℝ)) ^ (-μ) := by
      have hlog_bd : Real.log (t : ℝ) ≤ (2 * μ) * (t : ℝ) ^ (1 / (2 * μ)) := by
        have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht_pos (1 / (2 * μ)))
        rw [Real.log_rpow ht_pos] at h1
        have h2 := mul_le_mul_of_nonneg_left
          (by linarith : (1 / (2 * μ)) * Real.log (t : ℝ) ≤ (t : ℝ) ^ (1 / (2 * μ)))
          (by positivity : 0 ≤ 2 * μ)
        have hm : 2 * μ * (1 / (2 * μ) * Real.log (t : ℝ)) = Real.log (t : ℝ) := by
          field_simp [hμ.ne']
        linarith
      have hp := Real.rpow_le_rpow hlog_pos.le hlog_bd hμ.le
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg ht_pos.le _), ← Real.rpow_mul ht_pos.le,
        show (1 / (2 * μ)) * μ = 1 / 2 by field_simp [hμ.ne'], ← Real.sqrt_eq_rpow] at hp
      rw [Real.rpow_neg hlog_pos.le, le_mul_inv_iff₀ (Real.rpow_pos_of_pos hlog_pos μ),
        inv_mul_le_iff₀ hsqrt_pos]; linarith
    have hlog_sqrt_le : concaveLogIndex μ (Real.sqrt (t : ℝ))⁻¹ ≤
        (2 : ℝ) ^ μ * (Real.log (t : ℝ)) ^ (-μ) := by
      rw [concaveLogIndex_of_mem_Ioc μ ⟨inv_pos.mpr hsqrt_pos, hsqrt_inv_le⟩,
        one_div, inv_inv, Real.sqrt_eq_rpow, Real.log_rpow ht_pos, Real.rpow_neg (by positivity),
        Real.rpow_neg hlog_pos.le, Real.mul_rpow (by norm_num) hlog_pos.le,
        show (1 / 2 : ℝ) ^ μ = ((2 : ℝ) ^ μ)⁻¹ by rw [one_div, Real.inv_rpow (by norm_num)],
        mul_inv, inv_inv, mul_comm]
    have hφ_t_lb : (Real.log (t : ℝ)) ^ (-μ) ≤ 2 * φ (t : ℝ)⁻¹ := by
      dsimp only [φ]
      rw [boundedLogIndex_of_pos μ (inv_pos.mpr ht_pos), hφ_t_eq, mul_div_assoc',
        le_div_iff₀ (by linarith [Real.rpow_nonneg hlog_pos.le (-μ)])]
      have hle1 : (Real.log (t : ℝ)) ^ (-μ) ≤ 1 := by
        rw [Real.rpow_neg hlog_pos.le]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow hlog_ge1 hμ.le)
      nlinarith [Real.rpow_nonneg hlog_pos.le (-μ)]
    have hleft : ∀ j : ℕ, (∫ s in (0 : ℝ)..(Real.sqrt (t : ℝ)),
        q j * Real.exp (-2 * (lam j) ^ 2 * ((t : ℝ) - s)) * (f s) ^ 2) ≤
        (q j / (lam j) ^ 2) * (C_φ ^ 2 * (2 * μ) ^ μ * (Real.log (t : ℝ)) ^ (-μ)) := fun j ↦ by
      have hint_c : (t : ℝ)⁻¹ * ∫ _ in (0 : ℝ)..(Real.sqrt (t : ℝ)), C_φ ^ 2 ≤
          C_φ ^ 2 * (2 * μ) ^ μ * (Real.log (t : ℝ)) ^ (-μ) := by
        have hrew : (t : ℝ)⁻¹ * (Real.sqrt (t : ℝ) * C_φ ^ 2) =
            C_φ ^ 2 * (Real.sqrt (t : ℝ))⁻¹ := by
          conv_lhs => lhs; rw [← Real.mul_self_sqrt ht_pos.le]
          field_simp [hsqrt_pos.ne']
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, hrew]
        exact (mul_le_mul_of_nonneg_left hinv_sqrt_le_φ (sq_nonneg _)).trans_eq (by ring)
      exact (integral_modalVar_left_exp_le (hq j) (hA.lam_pos j).ne' ht_pos hsqrt_pos.le
        hsqrt_le2 hf_bounded (fun s _ ↦ hf_le s) intervalIntegrable_const fun s _ ↦
        (sq_abs (f s)) ▸ pow_le_pow_left₀ (abs_nonneg _) (hf_le s) 2).trans
        (mul_le_mul_of_nonneg_left hint_c (div_nonneg (hq j) (sq_nonneg _)))
    have hright : ∀ s ∈ Set.Icc (Real.sqrt (t : ℝ)) (t : ℝ),
        (f s) ^ 2 ≤ C_φ ^ 2 * (2 : ℝ) ^ μ * (Real.log (t : ℝ)) ^ (-μ) := fun s hs ↦ by
      have hs_pos : 0 < s := hsqrt_pos.trans_le hs.1
      dsimp only [f, φ]
      rw [mul_pow, Real.sq_sqrt (hφ_idx.nonneg (inv_pos.mpr hs_pos)),
        boundedLogIndex_of_pos μ (inv_pos.mpr hs_pos)]
      have hle1 : concaveLogIndex μ s⁻¹ / (1 + concaveLogIndex μ s⁻¹) ≤
          concaveLogIndex μ (Real.sqrt (t : ℝ))⁻¹ :=
        (div_le_self (hlog_idx.nonneg (inv_pos.mpr hs_pos))
          (le_add_of_nonneg_right (hlog_idx.nonneg (inv_pos.mpr hs_pos)))).trans
          (hlog_idx.monotoneOn (inv_pos.mpr hs_pos) (inv_pos.mpr hsqrt_pos)
            (inv_anti₀ hsqrt_pos hs.1))
      exact (mul_le_mul_of_nonneg_left (hle1.trans hlog_sqrt_le) (sq_nonneg _)).trans_eq (by ring)
    have htsum := tsum_modalSarVariance_le_of_split hA hq htr hf_bounded (fun s _ ↦ hf_le s)
      hsqrt_pos.le hsqrt_le_t (by positivity) hleft hright
    calc ∑' j : ℕ, modalSarVariance (lam j) (q j) f t
        ≤ invGramTrace lam q * C_φ ^ 2 * ((2 * μ) ^ μ + (2 : ℝ) ^ μ / 2) *
            (Real.log (t : ℝ)) ^ (-μ) := htsum.trans_eq (by ring)
      _ ≤ invGramTrace lam q * C_φ ^ 2 * ((2 * μ) ^ μ + (2 : ℝ) ^ μ / 2) * (2 * φ (t : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left hφ_t_lb (by positivity [invGramTrace_nonneg hq (lam := lam)])
      _ = C_v * φ (t : ℝ)⁻¹ := by dsimp only [C_v]; ring
  exact ⟨hf_bounded, iff_showalterMean_sq_le_spectralTail_le_sarMildSolutionL2 hA hq htr hy hx hβ
    hf_bounded (inSourceClass_boundedLogIndex hμ (by norm_num : (0 : ℝ) < 1 / 2) (‖A‖ ^ 2))
    (show (0 : ℝ≥0) < t₀ by dsimp only [t₀]; exact_mod_cast (by positivity : 0 < t₀_r)) hvar⟩

end ConverseStochastic

end Papers.arxiv_2201_09411
