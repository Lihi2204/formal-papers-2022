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

public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2201_09411.GaussianWienerSeries
public import Papers.arxiv_2201_09411.GreenBenchmark
public import Papers.arxiv_2201_09411.GreenOperator
public import Papers.arxiv_2201_09411.HilbertSarFlow
public import Papers.arxiv_2201_09411.IndexFunctions
public import Papers.arxiv_2201_09411.ModalSarFlow
public import Papers.arxiv_2201_09411.SingularShowalter
public import Papers.arxiv_2201_09411.StochasticFlow

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Regularization Properties and A Priori Convergence Rates for SAR

Formalizes Sections 2.2–2.3 (Theorem 1, Eqs. (20)–(28); Theorem 2, Eq. (29)) of Ye Zhang and
Chuchu Chen, *Stochastic asymptotical regularization for linear inverse problems*
(`arXiv:2201.09411v1`, `ChenZhang.tex`), under standard Lean axioms:

1. **Arbitrary-`σ` source-class upgrade**: upgrades `InSourceClassConst φ M Cσ σ` (`M > 0`,
   `σ > 0`) to `σ' = 1 / 2 ≤ 1`, extending `InSourceClass.norm_exp_neg_smul_gramOp_le`.
2. **Theorem 1**: disproves the literal `f ∈ I` and
   `δ * t^* → 0` statement on `greenOp` (`not_literal_regularizationThm_greenOp`), and proves
   the repaired `L²`-MSE
   convergence under `IsBoundedAuxFun f`, `Tendsto f atTop (𝓝 0)`, and `δ ^ 2 * t^* → 0`.
3. **Theorem 2**: lower-bounds the `greenOp`/`greenCovOp` noise
   variance (`greenOp_sarNoiseL2_norm_sq_ge`), disproves the literal `O(δ ^ (4 / 3))` rate for
   `p = 1` without a stronger trace condition (`not_literal_regularizationThmRate_holderIndex_one`),
   proves unconditional deterministic Showalter rates and unconditional stochastic MSE rates for
   `p ∈ (0, 1 / 2)` (including `greenBenchX`) and `concaveLogIndex μ`, and proves the repaired
   stochastic rate for `p > 1 / 2` under `Summable (fun j ↦ q j / (lam j) ^ (4 * p))` (see
   `RegularizationBoundaryRates` for the critical `p = 1 / 2` boundary case).
-/

public section

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2201_09411

/-! ### 1. Arbitrary-`σ` Upgrade for Exponential Qualification Classes -/

section ArbitrarySigmaUpgrade

private lemma inSourceClassConst_iter_half {φ : ℝ → ℝ} {M Cσ σ : ℝ}
    (h : InSourceClassConst φ M Cσ σ) (hM : 0 < M) {x : ℝ} (hx : x ∈ Set.Ioc 0 M) :
    ∀ k : ℕ, φ x ≤ (max 1 (Cσ * Real.exp (2 * σ))) ^ k * φ (x / (2 : ℝ) ^ k) := by
  intro k; induction k with
  | zero => simp
  | succ k ih =>
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ one_le_two
    have hy0 : 0 < x / (2 : ℝ) ^ k := div_pos hx.1 (by positivity)
    have hstep := h.apply_two_div_le hM (div_le_div_of_nonneg_left zero_le_two hy0
      ((div_le_self hx.1.le hpow).trans hx.2))
    rw [show 2 / (2 / (x / (2 : ℝ) ^ k)) = x / (2 : ℝ) ^ k by field_simp [hy0.ne'],
      inv_div, show (x / (2 : ℝ) ^ k) / 2 = x / (2 : ℝ) ^ (k + 1) by rw [pow_succ]; ring] at hstep
    have hstep' := hstep.trans (mul_le_mul_of_nonneg_right (le_max_right 1 _)
      (h.isIndexFunction.nonneg (div_pos hx.1 (by positivity))))
    exact ih.trans ((mul_le_mul_of_nonneg_left hstep'
      (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _)).trans_eq (by rw [pow_succ']; ring))

private lemma inSourceClassConst_to_sigma_half {φ : ℝ → ℝ} {M Cσ σ : ℝ}
    (h : InSourceClassConst φ M Cσ σ) (hM : 0 < M) :
    ∃ C' > 0, InSourceClassConst φ M C' (1 / 2) := by
  classical
  set B : ℝ := max 1 (Cσ * Real.exp (2 * σ))
  have hB_pos : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt B one_lt_two
  set C' : ℝ := B * (2 : ℝ) ^ m * (Nat.factorial m : ℝ)
  have hC'_ge1 : 1 ≤ C' := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ one_le_two
    have h2 : (1 : ℝ) ≤ (Nat.factorial m : ℝ) := by exact_mod_cast Nat.factorial_pos m
    have hB1 : 1 ≤ B := le_max_left _ _
    nlinarith [mul_le_mul hB1 h1 zero_le_one (by positivity)]
  have hC'_pos : 0 < C' := zero_lt_one.trans_le hC'_ge1
  refine ⟨C', hC'_pos, (inSourceClassConst_iff _ _ _ _).mpr
    ⟨h.isIndexFunction, hC'_pos, by norm_num, fun x hx t ht ↦ ?_⟩⟩
  have ht_inv_pos : 0 < t⁻¹ := inv_pos.mpr ht
  have hφt_pos : 0 < φ t⁻¹ := h.isIndexFunction.pos ht_inv_pos
  by_cases hxt : x * t ≤ 1
  · have hφ_le : φ x / φ t⁻¹ ≤ 1 := (div_le_one hφt_pos).mpr
      (h.isIndexFunction.monotoneOn hx.1 ht_inv_pos (by rw [← one_div, le_div_iff₀ ht]; exact hxt))
    have hexp1 : 1 ≤ Real.exp (x * t * (1 / 2)) :=
      Real.one_le_exp_iff.mpr (by positivity [hx.1.le, ht.le])
    exact hφ_le.trans (hC'_ge1.trans (le_mul_of_one_le_right hC'_pos.le hexp1))
  · push Not at hxt
    have hex : ∃ n : ℕ, x * t < (2 : ℝ) ^ n := pow_unbounded_of_one_lt (x * t) one_lt_two
    set n : ℕ := Nat.find hex
    have hn_lt : x * t < (2 : ℝ) ^ n := Nat.find_spec hex
    obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero (n := n) fun h0 ↦ by
      rw [h0, pow_zero] at hn_lt; linarith
    rw [hk_eq] at hn_lt
    have hk_le : (2 : ℝ) ^ k ≤ x * t := not_lt.mp (Nat.find_min hex (by omega))
    have hx_div_le : x / (2 : ℝ) ^ (k + 1) ≤ t⁻¹ := by
      rw [div_le_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_right hn_lt.le ht_inv_pos.le
      rw [mul_assoc, mul_inv_cancel₀ ht.ne', mul_one] at hmul
      exact hmul.trans_eq (mul_comm _ _)
    have hdiv_le : φ x / φ t⁻¹ ≤ B ^ (k + 1) := (div_le_iff₀ hφt_pos).mpr <|
      (inSourceClassConst_iter_half h hM hx (k + 1)).trans (mul_le_mul_of_nonneg_left
        (h.isIndexFunction.monotoneOn (div_pos hx.1 (by positivity)) ht_inv_pos hx_div_le)
        (pow_nonneg hB_pos.le _))
    have hBk_le : B ^ k ≤ (x * t) ^ m := calc
      B ^ k ≤ ((2 : ℝ) ^ m) ^ k := pow_le_pow_left₀ hB_pos.le hm.le k
      _ = ((2 : ℝ) ^ k) ^ m := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ (x * t) ^ m := pow_le_pow_left₀ (by positivity) hk_le m
    have hfac_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := by exact_mod_cast Nat.factorial_pos m
    have hpow_le : (x * t * (1 / 2)) ^ m ≤ (Nat.factorial m : ℝ) * Real.exp (x * t * (1 / 2)) :=
      ((div_le_iff₀ hfac_pos).mp
        (Real.pow_div_factorial_le_exp (x * t * (1 / 2)) (by positivity) m)).trans_eq (mul_comm _ _)
    have hxt_le : (x * t) ^ m ≤
        (2 : ℝ) ^ m * (Nat.factorial m : ℝ) * Real.exp (x * t * (1 / 2)) := by
      conv_lhs => rw [show x * t = 2 * (x * t * (1 / 2)) by ring, mul_pow]
      exact (mul_le_mul_of_nonneg_left hpow_le (by positivity)).trans_eq (by ring)
    calc φ x / φ t⁻¹ ≤ B * B ^ k := hdiv_le.trans_eq (pow_succ' B k)
      _ ≤ B * (x * t) ^ m := mul_le_mul_of_nonneg_left hBk_le hB_pos.le
      _ ≤ B * ((2 : ℝ) ^ m * (Nat.factorial m : ℝ) * Real.exp (x * t * (1 / 2))) :=
        mul_le_mul_of_nonneg_left hxt_le hB_pos.le
      _ = C' * Real.exp (x * t * (1 / 2)) := by dsimp only [C']; ring

/-- General Showalter source-condition estimate without the `σ ≤ 1` restriction:
for any `σ > 0`, `HasSourceCondition A x₀ x_dag φ ρ` and `InSourceClass φ (‖A‖ ^ 2) σ` imply
`∃ C > 0, ∀ t > 0, ‖NormedSpace.exp (-t • A.gramOp) (x₀ - x_dag)‖ ≤ C * ρ * φ t⁻¹`. -/
theorem InSourceClass.norm_exp_neg_smul_gramOp_le {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {A : X →L[ℝ] Y} {x₀ x_dag : X} {φ : ℝ → ℝ} {ρ σ : ℝ}
    (hsrc : HasSourceCondition A x₀ x_dag φ ρ) (hφ : InSourceClass φ (‖A‖ ^ 2) σ) :
    ∃ C > 0, ∀ t > 0, ‖NormedSpace.exp (-t • A.gramOp) (x₀ - x_dag)‖ ≤ C * ρ * φ t⁻¹ := by
  rcases (norm_nonneg A).eq_or_lt' with hA0 | hA_pos
  · obtain ⟨v, hv_norm, hxv⟩ := (hasSourceCondition_def _ _ _ _ _).mp hsrc
    have hg0 : A.gramOp = 0 := by rw [ContinuousLinearMap.gramOp_def, norm_eq_zero.mp hA0]; simp
    have hnorm0 : ‖cfc (indexZeroExt φ) A.gramOp‖ ≤ 0 := norm_cfc_le le_rfl fun s hs ↦ by
      have hs0 : s = 0 := by
        rcases subsingleton_or_nontrivial (X →L[ℝ] X) with _ | _
        · exact False.elim
            (hs ⟨⟨0, 0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩, Subsingleton.elim _ _⟩)
        · have hs_le := spectrum.norm_le_norm_of_mem hs
          rw [hg0, norm_zero] at hs_le; exact norm_eq_zero.mp (le_antisymm hs_le (norm_nonneg s))
      rw [hs0, indexZeroExt_zero, norm_zero]
    refine ⟨1, zero_lt_one, fun t ht ↦ ?_⟩
    rw [hxv, norm_eq_zero.mp (le_antisymm hnorm0 (norm_nonneg _)), zero_apply, map_zero, norm_zero]
    exact mul_nonneg (mul_nonneg zero_le_one ((norm_nonneg v).trans hv_norm))
      (hφ.isIndexFunction.nonneg (inv_pos.mpr ht))
  · obtain ⟨_, -, hconst⟩ := (inSourceClass_iff _ _ _).mp hφ
    obtain ⟨C', hC'_pos, hconst'⟩ := inSourceClassConst_to_sigma_half hconst (sq_pos_of_pos hA_pos)
    exact ⟨C', hC'_pos, fun _ ht ↦ hsrc.norm_exp_neg_smul_gramOp_le hconst' (by norm_num) ht⟩

end ArbitrarySigmaUpgrade

/-! ### 2. Regularization Property (Theorem 1, Eqs. (20)–(28)) -/

section TheoremOneRegularization

/-- `L¹` integrability of the squared modal SAR variance integrand on `(0, t]`. -/
lemma integrableOn_modalSarIntegrand_sq {lam_j q_j : ℝ} (hq : 0 ≤ q_j)
    {f : ℝ → ℝ} (hf : IsBoundedAuxFun f) (t : ℝ≥0) :
    IntegrableOn (fun s ↦ q_j * Real.exp (-2 * lam_j ^ 2 * ((t : ℝ) - s)) * (f s) ^ 2)
      (Set.Ioc 0 (t : ℝ)) volume := by
  have hmeas_f : AEStronglyMeasurable f (volume.restrict (Set.Ioc 0 (t : ℝ))) :=
    ((isBoundedAuxFun_iff f).mp hf).aestronglyMeasurable.mono_measure
      (Measure.restrict_mono (fun _ hx ↦ (Set.mem_Ioc.mp hx).1.le) le_rfl)
  have hdom : IntegrableOn (fun s ↦
      q_j * Real.exp (-2 * lam_j ^ 2 * ((t : ℝ) - s)) * (auxSupNorm f) ^ 2)
      (Set.Ioc 0 (t : ℝ)) volume :=
    ((by fun_prop : Continuous fun s ↦
      q_j * Real.exp (-2 * lam_j ^ 2 * ((t : ℝ) - s)) * (auxSupNorm f) ^ 2)
      |>.continuousOn).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  refine hdom.mono' (((by fun_prop : Continuous fun s ↦
      q_j * Real.exp (-2 * lam_j ^ 2 * ((t : ℝ) - s))).aestronglyMeasurable).mul (hmeas_f.pow 2)) ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (fun _ hx ↦ (Set.mem_Ioc.mp hx).1.le)
    (ae_abs_le_auxSupNorm_Ici hf)] with s hs
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hq (Real.exp_pos _).le) (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_left (sq_abs (f s) ▸ pow_le_pow_left₀ (abs_nonneg _) hs 2)
    (mul_nonneg hq (Real.exp_pos _).le)

private lemma intervalIntegral_exp_neg_two_mul_le {lam_j q_j M : ℝ} (hlam : 0 < lam_j)
    (hq : 0 ≤ q_j) (hM : 0 ≤ M) {a b t : ℝ} (hbt : b ≤ t) :
    (∫ s in a..b, q_j * Real.exp (-2 * lam_j ^ 2 * (t - s)) * M) ≤
      (q_j / (2 * lam_j ^ 2)) * M := by
  let c : ℝ := 2 * lam_j ^ 2
  have hc_pos : 0 < c := by positivity
  let G : ℝ → ℝ := fun s ↦ (q_j * M) * (Real.exp (-c * (t - s)) / c)
  have hd : ∀ s ∈ Set.uIcc a b,
      HasDerivAt G (q_j * Real.exp (-2 * lam_j ^ 2 * (t - s)) * M) s := fun s _ ↦ by
    have hlin : HasDerivAt (fun u : ℝ ↦ -c * (t - u)) c s := by
      simpa using ((hasDerivAt_const s t).sub (hasDerivAt_id s)).const_mul (-c)
    refine (((Real.hasDerivAt_exp _).comp s hlin |>.div_const c).const_mul (q_j * M)).congr_deriv
      ?_
    dsimp only [c]; field_simp [hc_pos.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous _).intervalIntegrable a b)]
  have h1 : Real.exp (-c * (t - b)) / c - Real.exp (-c * (t - a)) / c ≤ 1 / c :=
    (sub_le_self _ (div_nonneg (Real.exp_pos _).le hc_pos.le)).trans
      (div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr (by nlinarith)) hc_pos.le)
  exact ((mul_le_mul_of_nonneg_left h1 (mul_nonneg hq hM)).trans_eq' (by ring)).trans_eq
    (by dsimp only [c]; ring)

private lemma isIndexFunction_div_one_add : IsIndexFunction (fun s : ℝ ↦ s / (1 + s)) := by
  rw [isIndexFunction_iff]
  refine ⟨fun s hs ↦ div_pos hs (by linarith),
    continuousOn_id.div (continuousOn_const.add continuousOn_id)
      (fun s hs ↦ by change 1 + s ≠ 0; linarith [Set.mem_Ioi.mp hs]),
    fun x hx y hy hxy ↦ (div_lt_div_iff₀ (by linarith [Set.mem_Ioi.mp hx])
      (by linarith [Set.mem_Ioi.mp hy])).mpr (by nlinarith), ?_⟩
  have hc : ContinuousAt (fun s : ℝ ↦ s / (1 + s)) 0 :=
    ContinuousAt.div continuousAt_id (ContinuousAt.add continuousAt_const continuousAt_id)
      (by norm_num)
  simpa [ContinuousAt] using hc.mono_left nhdsWithin_le_nhds

private lemma isBoundedAuxFun_div_one_add : IsBoundedAuxFun (fun s : ℝ ↦ s / (1 + s)) := by
  refine IsBoundedAuxFun.of_bound
    (aestronglyMeasurable_Ici_of_continuousOn_Ioi isIndexFunction_div_one_add.continuousOn)
    (M := 1) fun s hs ↦ ?_
  rw [abs_of_nonneg (div_nonneg hs (by linarith)), div_le_one (by linarith)]; linarith

private lemma modalSarVariance_div_one_add_ge {lam_j q_j : ℝ} (hlam : 0 < lam_j) (hq : 0 < q_j)
    {t : ℝ≥0} (ht : 1 + 1 / lam_j ^ 2 ≤ (t : ℝ)) :
    q_j / (16 * lam_j ^ 2) ≤ modalSarVariance lam_j q_j (fun s : ℝ ↦ s / (1 + s)) t := by
  let f : ℝ → ℝ := fun s ↦ s / (1 + s)
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by linarith [show 0 < 1 / lam_j ^ 2 by positivity]
  let g : ℝ → ℝ := fun s ↦ q_j * Real.exp (-2 * lam_j ^ 2 * ((t : ℝ) - s)) * (f s) ^ 2
  have hg_int : IntervalIntegrable g volume 1 (t : ℝ) :=
    ((Continuous.continuousOn (by fun_prop)).mul
      ((continuousOn_id.div (continuousOn_const.add continuousOn_id)
        fun s hs ↦ by change 1 + s ≠ 0; linarith [hs.1]).pow 2)).intervalIntegrable_of_Icc ht1
  have h1t_le : (∫ s in (1 : ℝ)..(t : ℝ), g s) ≤ modalSarVariance lam_j q_j f t := by
    rw [modalSarVariance_def, intervalIntegral.integral_of_le ht1,
      intervalIntegral.integral_of_le t.coe_nonneg]
    exact setIntegral_mono_set
      (integrableOn_modalSarIntegrand_sq hq.le isBoundedAuxFun_div_one_add t)
      (Eventually.of_forall fun _ ↦
        mul_nonneg (mul_nonneg hq.le (Real.exp_pos _).le) (sq_nonneg _))
      (Eventually.of_forall (Set.Ioc_subset_Ioc_left zero_le_one))
  let h : ℝ → ℝ := fun s ↦ (q_j / 4) * Real.exp (-2 * lam_j ^ 2 * ((t : ℝ) - s))
  have hh_int : IntervalIntegrable h volume 1 (t : ℝ) :=
    (by fun_prop : Continuous h).intervalIntegrable _ _
  have h1t_lb : (∫ s in (1 : ℝ)..(t : ℝ), h s) ≤ ∫ s in (1 : ℝ)..(t : ℝ), g s := by
    refine intervalIntegral.integral_mono_on ht1 hh_int hg_int fun s hs ↦ ?_
    have hfs : (1 / 2 : ℝ) ≤ f s :=
      (div_le_div_iff₀ (by norm_num) (by linarith [hs.1])).mpr (by linarith [hs.1])
    have hsq : (1 / 4 : ℝ) ≤ (f s) ^ 2 := by linarith [sq_nonneg (f s - 1 / 2)]
    exact (show h s = q_j * Real.exp (-2 * lam_j ^ 2 * ((t : ℝ) - s)) * (1 / 4) by
      dsimp [h]; ring).trans_le (mul_le_mul_of_nonneg_left hsq (by positivity))
  let c : ℝ := 2 * lam_j ^ 2
  have hc_pos : 0 < c := by positivity
  let G : ℝ → ℝ := fun s ↦ (q_j / 4) * (Real.exp (-c * ((t : ℝ) - s)) / c)
  have hd : ∀ s ∈ Set.uIcc (1 : ℝ) (t : ℝ), HasDerivAt G (h s) s := fun s _ ↦ by
    have hlin : HasDerivAt (fun u : ℝ ↦ -c * ((t : ℝ) - u)) c s := by
      simpa using ((hasDerivAt_const s (t : ℝ)).sub (hasDerivAt_id s)).const_mul (-c)
    refine (((Real.hasDerivAt_exp _).comp s hlin |>.div_const c).const_mul (q_j / 4)).congr_deriv
      ?_
    dsimp only [h, c]; field_simp [hc_pos.ne']
  have heval : (∫ s in (1 : ℝ)..(t : ℝ), h s) =
      (q_j / (8 * lam_j ^ 2)) * (1 - Real.exp (-2 * lam_j ^ 2 * ((t : ℝ) - 1))) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hh_int]
    simp only [G, sub_self, mul_zero, Real.exp_zero, c]; field_simp [hlam.ne']; ring
  have hexp_le : Real.exp (-2 * lam_j ^ 2 * ((t : ℝ) - 1)) ≤ 1 / 2 := by
    have hmul : 1 ≤ lam_j ^ 2 * ((t : ℝ) - 1) := by
      simpa [div_eq_mul_inv] using (div_le_iff₀' (sq_pos_of_pos hlam)).mp (by linarith)
    have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    calc Real.exp (-2 * lam_j ^ 2 * ((t : ℝ) - 1)) ≤ Real.exp (-2) :=
        Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp 2)⁻¹ := Real.exp_neg 2
      _ ≤ 3⁻¹ := inv_anti₀ (by norm_num) h3
      _ ≤ 1 / 2 := by norm_num
  have hprod_ge : q_j / (16 * lam_j ^ 2) ≤
      (q_j / (8 * lam_j ^ 2)) * (1 - Real.exp (-2 * lam_j ^ 2 * ((t : ℝ) - 1))) :=
    (show q_j / (16 * lam_j ^ 2) = (q_j / (8 * lam_j ^ 2)) * (1 / 2) by ring).trans_le
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  exact hprod_ge.trans (heval ▸ h1t_lb.trans h1t_le)

private lemma greenOp_zero_mse_eq_tsum {f : ℝ → ℝ} (hf : IsBoundedAuxFun f) (t : ℝ≥0) :
    let P := Measure.infinitePi fun _ : ℕ ↦ stdWienerInfinitePi
    let hβ := isIndepBrownianFamily_infinitePi_gluedWienerProcess
    (∫ ω, ‖(sarMildSolutionL2 greenOp 0 0 hβ greenKerPerpBasis greenSingularVal
      greenCovEigenval f t) ω - 0‖ ^ 2 ∂P) =
      ∑' j : ℕ, modalSarVariance (greenSingularVal j) (greenCovEigenval j) f t := by
  intro P hβ
  have hsm0 : showalterMean greenOp 0 0 (t : ℝ) = 0 := by
    have h := showalterMean_exact_sub greenOp 0 0 (map_zero greenOp) t
    rwa [sub_self, map_zero, sub_zero] at h
  rw [bias_variance_decomposition_sarMildSolutionL2 greenOp 0 0 0 hβ greenKerPerpBasis
    greenSingularVal_pos greenCovEigenval_nonneg summableInvGramTrace_greenCovEigenval hf,
    hsm0, sub_self, norm_zero, sq, mul_zero, zero_add,
    integral_norm_sarNoiseL2_sq hβ greenKerPerpBasis greenSingularVal_pos
      greenCovEigenval_nonneg summableInvGramTrace_greenCovEigenval hf]

/-- **Literal disproof of Theorem 1**:
on `(greenOp, greenCovOp)` with `x₀ = x† = 0`, `y = y^δ = 0`, `f(s) = s / (1 + s) ∈ I`, and
`t*(δ) = δ^(-1/2)`, all literal assumptions of Theorem 1 hold (`t*(δ) → ∞`, `δ * t*(δ) → 0`),
yet `𝔼‖x^δ(t*(δ)) - x†‖²` stays bounded away from `0`. -/
theorem not_literal_regularizationThm_greenOp :
    let P := Measure.infinitePi fun _ : ℕ ↦ stdWienerInfinitePi
    let β : ℕ → ℝ≥0 → (ℕ → ℕ → C(unitInterval, ℝ)) → ℝ := fun j t ω ↦ gluedWienerProcess t (ω j)
    let f : ℝ → ℝ := fun s ↦ s / (1 + s)
    let tStar : ℝ → ℝ≥0 := fun δ ↦ (δ ^ (-1 / 2 : ℝ)).toNNReal
    IsIndepBrownianFamily β P ∧ IsIndexFunction f ∧ IsBoundedAuxFun f ∧
      Tendsto (fun δ : ℝ ↦ (tStar δ : ℝ)) (𝓝[>] 0) atTop ∧
      Tendsto (fun δ : ℝ ↦ δ * (tStar δ : ℝ)) (𝓝[>] 0) (𝓝 0) ∧
      ¬ Tendsto (fun δ : ℝ ↦
        ∫ ω, ‖(sarMildSolutionL2 greenOp 0 0
          isIndepBrownianFamily_infinitePi_gluedWienerProcess greenKerPerpBasis
          greenSingularVal greenCovEigenval f (tStar δ)) ω - 0‖ ^ 2 ∂P)
        (𝓝[>] 0) (𝓝 0) := by
  intro P β f tStar
  have hβ := isIndepBrownianFamily_infinitePi_gluedWienerProcess
  have hf_bd : IsBoundedAuxFun f := isBoundedAuxFun_div_one_add
  have ht_pos_on : ∀ δ ∈ Set.Ioi (0 : ℝ), (tStar δ : ℝ) = δ ^ (-1 / 2 : ℝ) := fun δ hδ ↦
    Real.coe_toNNReal _ (Real.rpow_nonneg hδ.le _)
  have hsqrt_tend : Tendsto (fun δ : ℝ ↦ δ ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have hcont := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).continuousAt (x := 0)
    rw [ContinuousAt, Real.zero_rpow (by norm_num)] at hcont
    exact hcont.mono_left nhdsWithin_le_nhds
  have ht_inf : Tendsto (fun δ : ℝ ↦ (tStar δ : ℝ)) (𝓝[>] 0) atTop := by
    refine (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hsqrt_tend, ?_⟩)).congr' ?_
    · filter_upwards [self_mem_nhdsWithin] with δ hδ; exact Real.rpow_pos_of_pos hδ (1 / 2)
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      dsimp only [Function.comp_apply]; rw [ht_pos_on δ hδ, ← Real.rpow_neg hδ.le]; norm_num
  have ht_mul : Tendsto (fun δ : ℝ ↦ δ * (tStar δ : ℝ)) (𝓝[>] 0) (𝓝 0) :=
    hsqrt_tend.congr' <| by
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      calc δ ^ (1 / 2 : ℝ) = δ ^ (1 : ℝ) * δ ^ (-1 / 2 : ℝ) := by rw [← Real.rpow_add hδ]; norm_num
        _ = δ * (tStar δ : ℝ) := by rw [Real.rpow_one, ht_pos_on δ hδ]
  refine ⟨hβ, isIndexFunction_div_one_add, hf_bd, ht_inf, ht_mul, fun hconv ↦ ?_⟩
  set c₀ : ℝ := greenCovEigenval 0 / (16 * (greenSingularVal 0) ^ 2)
  have hc₀_pos : 0 < c₀ := by positivity [greenCovEigenval_pos 0, greenSingularVal_pos 0]
  have hev_lb : ∀ᶠ δ : ℝ in 𝓝[>] 0, c₀ ≤ ∫ ω, ‖(sarMildSolutionL2 greenOp 0 0 hβ
      greenKerPerpBasis greenSingularVal greenCovEigenval f (tStar δ)) ω - 0‖ ^ 2 ∂P := by
    filter_upwards [ht_inf (eventually_ge_atTop (1 + 1 / (greenSingularVal 0) ^ 2))] with δ hδ
    rw [greenOp_zero_mse_eq_tsum hf_bd]
    exact (modalSarVariance_div_one_add_ge (greenSingularVal_pos 0)
      (greenCovEigenval_pos 0) hδ).trans
      ((summable_modalSarVariance greenSingularVal_pos greenCovEigenval_nonneg
        summableInvGramTrace_greenCovEigenval hf_bd (tStar δ)).le_tsum 0 fun j _ ↦
          modalSarVariance_nonneg (greenCovEigenval_nonneg j) _ _ _)
  linarith [ge_of_tendsto hconv hev_lb]

/-- **Repaired Theorem 1**:
under `IsBoundedAuxFun f`, `Tendsto f atTop (𝓝 0)`, `‖yδ δ - y‖ ≤ δ`, `t*(δ) → ∞`, and
`δ ^ 2 * t*(δ) → 0`, the SAR mild solution `x^δ(t*(δ))` converges in `L²(P)` to `x†`. -/
theorem tendsto_mse_sarMildSolutionL2_at_stoppingTime
    {Ω X Y : Type*} [MeasurableSpace Ω] {P : Measure Ω} {β : ℕ → ℝ≥0 → Ω → ℝ}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {A : X →L[ℝ] Y} {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y}
    {lam q : ℕ → ℝ} (hA : IsSingularBasis A u v lam) (hq : ∀ j, 0 ≤ q j)
    (htr : SummableInvGramTrace lam q) {x₀ x_dag : X} {y : Y} (hy : A x_dag = y)
    (hx : x₀ - x_dag ∈ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ)
    (hβ : IsIndepBrownianFamily β P) {f : ℝ → ℝ} (hf : IsBoundedAuxFun f)
    (hf0 : Tendsto f atTop (𝓝 0)) {yδ : ℝ → Y} (hyδ : ∀ δ > 0, ‖yδ δ - y‖ ≤ δ)
    {tStar : ℝ → ℝ≥0} (ht_inf : Tendsto (fun δ ↦ (tStar δ : ℝ)) (𝓝[>] 0) atTop)
    (ht_prod : Tendsto (fun δ ↦ δ ^ 2 * (tStar δ : ℝ)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun δ ↦
      ∫ ω, ‖(sarMildSolutionL2 A x₀ (yδ δ) hβ u lam q f (tStar δ)) ω - x_dag‖ ^ 2 ∂P)
      (𝓝[>] 0) (𝓝 0) := by
  have hbias0 : Tendsto (fun t : ℝ ↦ ‖NormedSpace.exp (-t • A.gramOp) (x₀ - x_dag)‖) atTop (𝓝 0) :=
    (tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_showalterMean_exact A hy hx)).congr
      fun t ↦ by rw [showalterMean_exact_sub A x₀ x_dag hy t]
  have hbias_t : Tendsto
      (fun δ ↦ ‖NormedSpace.exp (-(tStar δ : ℝ) • A.gramOp) (x₀ - x_dag)‖)
      (𝓝[>] 0) (𝓝 0) := hbias0.comp ht_inf
  have hdet_lim : Tendsto (fun δ ↦
      (‖NormedSpace.exp (-(tStar δ : ℝ) • A.gramOp) (x₀ - x_dag)‖ +
        vainikkoConst * Real.sqrt (δ ^ 2 * (tStar δ : ℝ))) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.sqrt_zero, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow] using
      (hbias_t.add ((ht_prod.sqrt).const_mul vainikkoConst)).pow 2
  have ht_nn : Tendsto tStar (𝓝[>] 0) atTop := tendsto_atTop.mpr fun b ↦ by
    filter_upwards [ht_inf (eventually_ge_atTop (b : ℝ))] with δ hδ; exact_mod_cast hδ
  have hvar_lim : Tendsto (fun δ ↦
      ∫ ω, ‖(sarNoiseL2 hβ u lam q f (tStar δ)) ω‖ ^ 2 ∂P) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_integral_norm_sarNoiseL2_sq_atTop hβ u hA.lam_pos hq htr hf hf0).comp ht_nn
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    ?_ (by simpa only [add_zero] using hdet_lim.add hvar_lim)
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hmaster := integral_norm_sarMildSolutionL2_sub_sq_le hA hq htr x₀ x_dag (yδ := yδ δ)
    hy hβ hf (tStar δ)
  have hsqrt_le : vainikkoConst * Real.sqrt (tStar δ : ℝ) * ‖yδ δ - y‖ ≤
      vainikkoConst * Real.sqrt (δ ^ 2 * (tStar δ : ℝ)) :=
    (mul_le_mul_of_nonneg_left (hyδ δ hδ)
      (mul_nonneg vainikkoConst_pos.le (Real.sqrt_nonneg _))).trans_eq
      (by rw [Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq hδ.le]; ring)
  have hsq : (‖NormedSpace.exp (-(tStar δ : ℝ) • A.gramOp) (x₀ - x_dag)‖ +
      vainikkoConst * Real.sqrt (tStar δ : ℝ) * ‖yδ δ - y‖) ^ 2 ≤
      (‖NormedSpace.exp (-(tStar δ : ℝ) • A.gramOp) (x₀ - x_dag)‖ +
      vainikkoConst * Real.sqrt (δ ^ 2 * (tStar δ : ℝ))) ^ 2 :=
    pow_le_pow_left₀ (add_nonneg (norm_nonneg _) (mul_nonneg
      (mul_nonneg vainikkoConst_pos.le (Real.sqrt_nonneg _)) (norm_nonneg _)))
      (add_le_add_right hsqrt_le _) 2
  exact hmaster.trans (add_le_add hsq le_rfl)

/-- Corollary of `tendsto_mse_sarMildSolutionL2_at_stoppingTime` under the literal condition
`δ * t*(δ) → 0`, once `f` satisfies `IsBoundedAuxFun f` and
`Tendsto f atTop (𝓝 0)`. -/
theorem tendsto_mse_sarMildSolutionL2_of_mul_tendsto_zero
    {Ω X Y : Type*} [MeasurableSpace Ω] {P : Measure Ω} {β : ℕ → ℝ≥0 → Ω → ℝ}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {A : X →L[ℝ] Y} {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y}
    {lam q : ℕ → ℝ} (hA : IsSingularBasis A u v lam) (hq : ∀ j, 0 ≤ q j)
    (htr : SummableInvGramTrace lam q) {x₀ x_dag : X} {y : Y} (hy : A x_dag = y)
    (hx : x₀ - x_dag ∈ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ)
    (hβ : IsIndepBrownianFamily β P) {f : ℝ → ℝ} (hf : IsBoundedAuxFun f)
    (hf0 : Tendsto f atTop (𝓝 0)) {yδ : ℝ → Y} (hyδ : ∀ δ > 0, ‖yδ δ - y‖ ≤ δ)
    {tStar : ℝ → ℝ≥0} (ht_inf : Tendsto (fun δ ↦ (tStar δ : ℝ)) (𝓝[>] 0) atTop)
    (ht_mul : Tendsto (fun δ ↦ δ * (tStar δ : ℝ)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun δ ↦
      ∫ ω, ‖(sarMildSolutionL2 A x₀ (yδ δ) hβ u lam q f (tStar δ)) ω - x_dag‖ ^ 2 ∂P)
      (𝓝[>] 0) (𝓝 0) :=
  tendsto_mse_sarMildSolutionL2_at_stoppingTime hA hq htr hy hx hβ hf hf0 hyδ ht_inf
    (by
      have hmul := (tendsto_id.mono_left nhdsWithin_le_nhds).mul ht_mul
      rw [mul_zero] at hmul; exact hmul.congr fun δ ↦ by dsimp only [id_eq]; ring)

end TheoremOneRegularization

/-! ### 3. A Priori Convergence Rates (Theorem 2, Eq. (29)) -/

section TheoremTwoRates

private lemma exp_neg_le_rpow_neg {r u : ℝ} (hr : 0 < r) (hu : 0 < u) :
    Real.exp (-u) ≤ r ^ r * u ^ (-r) := by
  have h1 : u / r ≤ Real.exp (u / r) := by linarith [Real.add_one_le_exp (u / r)]
  have h2 : (u / r) ^ r ≤ Real.exp u :=
    (Real.rpow_le_rpow (div_pos hu hr).le h1 hr.le).trans_eq
      (by rw [← Real.exp_mul, div_mul_cancel₀ u hr.ne'])
  rw [Real.div_rpow hu.le hr.le] at h2; rw [Real.exp_neg, Real.rpow_neg hu.le]
  exact (inv_anti₀ (div_pos (Real.rpow_pos_of_pos hu r) (Real.rpow_pos_of_pos hr r)) h2).trans_eq
    (by rw [inv_div, div_eq_mul_inv])

/-- Single-mode lower bound for `greenOp` and `greenCovOp`: if `f` is bounded on `[0, ∞)` and
`|f s| ≥ c_f > 0` on `[0, 1]`, then `𝔼‖sarNoiseL2 ... t‖² ≥ c₀ * t ^ (-3 / 2)` for all `t ≥ 1`. -/
theorem greenOp_sarNoiseL2_norm_sq_ge
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {β : ℕ → ℝ≥0 → Ω → ℝ}
    (hβ : IsIndepBrownianFamily β P) {f : ℝ → ℝ} (hf : IsBoundedAuxFun f)
    {c_f : ℝ} (hc_f : 0 < c_f) (hf_lb : ∀ s ∈ Set.Icc (0 : ℝ) 1, c_f ≤ |f s|) :
    ∃ c₀ > 0, ∀ t : ℝ≥0, 1 ≤ (t : ℝ) → c₀ * (t : ℝ) ^ (-3 / 2 : ℝ) ≤
      ∫ ω, ‖(sarNoiseL2 hβ greenKerPerpBasis greenSingularVal greenCovEigenval f t) ω‖ ^ 2
        ∂P := by
  set c₀ : ℝ := (Real.exp (-1) * c_f ^ 2) / (4 ^ 5 * 3 ^ 6)
  refine ⟨c₀, by positivity, fun t ht ↦ ?_⟩
  have ht_pos : 0 < (t : ℝ) := zero_lt_one.trans_le ht
  set j : ℕ := Nat.ceil ((2 * (t : ℝ)) ^ (1 / 4 : ℝ))
  have h2t_rt_ge1 : (1 : ℝ) ≤ (2 * (t : ℝ)) ^ (1 / 4 : ℝ) :=
    Real.one_le_rpow (by linarith) (by norm_num)
  have hj1_pos : 0 < (j : ℝ) + 1 := by positivity
  have hw_ge : (2 * (t : ℝ)) ^ (1 / 4 : ℝ) ≤ ((j : ℝ) + 1) * Real.pi :=
    ((Nat.le_ceil _).trans (by linarith)).trans
      (le_mul_of_one_le_right hj1_pos.le (by linarith [Real.pi_gt_three]))
  have hw4_ge : 2 * (t : ℝ) ≤ (((j : ℝ) + 1) * Real.pi) ^ 4 := by
    have hpow := pow_le_pow_left₀ (by positivity) hw_ge 4
    have h4 : ((2 * (t : ℝ)) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = 2 * (t : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    linarith
  have hlam_bd : 2 * (greenSingularVal j) ^ 2 * (t : ℝ) ≤ 1 := by
    rw [greenSingularVal_apply, div_pow, one_pow, ← pow_mul,
      show 2 * (1 / (((j : ℝ) + 1) * Real.pi) ^ (2 * 2)) * (t : ℝ) =
        (2 * (t : ℝ)) / (((j : ℝ) + 1) * Real.pi) ^ 4 by ring,
      div_le_one (pow_pos (mul_pos hj1_pos Real.pi_pos) 4)]
    exact hw4_ge
  let g : ℝ → ℝ := fun s ↦
    greenCovEigenval j * Real.exp (-2 * (greenSingularVal j) ^ 2 * ((t : ℝ) - s)) * (f s) ^ 2
  have hg_int := integrableOn_modalSarIntegrand_sq (lam_j := greenSingularVal j)
    (greenCovEigenval_nonneg j) hf t
  have hmono_set : (∫ s in (0 : ℝ)..1, g s) ≤
      modalSarVariance (greenSingularVal j) (greenCovEigenval j) f t := by
    rw [modalSarVariance_def, intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le t.coe_nonneg]
    exact setIntegral_mono_set hg_int (Eventually.of_forall fun _ ↦
      mul_nonneg (mul_nonneg (greenCovEigenval_nonneg j) (Real.exp_pos _).le) (sq_nonneg _))
      (Eventually.of_forall (Set.Ioc_subset_Ioc_right ht))
  have hconst_int : greenCovEigenval j * Real.exp (-1) * c_f ^ 2 ≤ ∫ s in (0 : ℝ)..1, g s := by
    rw [← show (∫ s in (0 : ℝ)..1, greenCovEigenval j * Real.exp (-1) * c_f ^ 2) =
        greenCovEigenval j * Real.exp (-1) * c_f ^ 2 by simp,
      intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_mono_ae_restrict (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (hg_int.mono_set (Set.Ioc_subset_Ioc_right ht)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hexp_ge : Real.exp (-1) ≤ Real.exp (-2 * (greenSingularVal j) ^ 2 * ((t : ℝ) - s)) :=
      Real.exp_le_exp.mpr <| by
        linarith [mul_le_mul_of_nonneg_left (show (t : ℝ) - s ≤ t by linarith [hs.1])
          (by positivity : 0 ≤ 2 * (greenSingularVal j) ^ 2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hexp_ge (greenCovEigenval_nonneg j))
      (sq_abs (f s) ▸ pow_le_pow_left₀ hc_f.le (hf_lb s (Set.Ioc_subset_Icc_self hs)) 2)
      (sq_nonneg c_f) (mul_nonneg (greenCovEigenval_nonneg j) (Real.exp_pos _).le)
  have hj6_ub : ((j : ℝ) + 1) ^ 6 ≤ 3 ^ 6 * 4 * (t : ℝ) ^ (3 / 2 : ℝ) := by
    have hj1_ub : (j : ℝ) + 1 ≤ 3 * (2 * (t : ℝ)) ^ (1 / 4 : ℝ) := by
      linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ (2 * (t : ℝ)) ^ (1 / 4 : ℝ))]
    have hpow := pow_le_pow_left₀ hj1_pos.le hj1_ub 6
    have hrhs : (3 * (2 * (t : ℝ)) ^ (1 / 4 : ℝ)) ^ 6 = 3 ^ 6 * (2 * (t : ℝ)) ^ (3 / 2 : ℝ) := by
      rw [mul_pow]; congr 1; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have h2_le : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 4 := by
      linarith [Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num : (3 / 2 : ℝ) ≤ 2),
        show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]
    rw [hrhs, Real.mul_rpow zero_le_two t.coe_nonneg] at hpow
    exact (hpow.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2_le
      (Real.rpow_nonneg t.coe_nonneg _)) (by positivity))).trans_eq (by ring)
  have hq_lb : (1 / (4 ^ 5 * 3 ^ 6 : ℝ)) * (t : ℝ) ^ (-3 / 2 : ℝ) ≤ greenCovEigenval j := by
    rw [greenCovEigenval_apply, greenSingularVal_apply, div_pow, one_pow, ← pow_mul, div_div,
      mul_pow]
    have hden_ub : Real.pi ^ 4 * ((j : ℝ) + 1) ^ 6 ≤ 4 ^ 5 * 3 ^ 6 * (t : ℝ) ^ (3 / 2 : ℝ) :=
      (mul_le_mul (pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_four.le 4) hj6_ub
        (by positivity) (by positivity)).trans_eq (by ring)
    have hinv := one_div_le_one_div_of_le (by positivity : 0 < Real.pi ^ 4 * ((j : ℝ) + 1) ^ 6)
      hden_ub
    calc (1 / (4 ^ 5 * 3 ^ 6 : ℝ)) * (t : ℝ) ^ (-3 / 2 : ℝ)
        = 1 / (4 ^ 5 * 3 ^ 6 * (t : ℝ) ^ (3 / 2 : ℝ)) := by
          rw [show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by norm_num, Real.rpow_neg t.coe_nonneg]; field_simp
      _ ≤ 1 / (Real.pi ^ 4 * ((j : ℝ) + 1) ^ 6) := hinv
      _ = 1 / ((((j : ℝ) + 1) ^ 4 * Real.pi ^ 4) * ((j : ℝ) + 1) ^ 2) := by ring
  have hvar_lb : c₀ * (t : ℝ) ^ (-3 / 2 : ℝ) ≤
      modalSarVariance (greenSingularVal j) (greenCovEigenval j) f t :=
    (show c₀ * (t : ℝ) ^ (-3 / 2 : ℝ) =
      ((1 / (4 ^ 5 * 3 ^ 6 : ℝ)) * (t : ℝ) ^ (-3 / 2 : ℝ)) * Real.exp (-1) * c_f ^ 2 by
      dsimp only [c₀]; ring).trans_le
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq_lb (Real.exp_pos _).le)
        (sq_nonneg _)).trans (hconst_int.trans hmono_set))
  rw [integral_norm_sarNoiseL2_sq hβ greenKerPerpBasis greenSingularVal_pos greenCovEigenval_nonneg
    summableInvGramTrace_greenCovEigenval hf]
  exact hvar_lb.trans ((summable_modalSarVariance greenSingularVal_pos greenCovEigenval_nonneg
    summableInvGramTrace_greenCovEigenval hf t).le_tsum j fun k _ ↦
    modalSarVariance_nonneg (greenCovEigenval_nonneg k) _ _ _)

/-- **Literal disproof of Theorem 2 for `p = 1`**:
on `(greenOp, greenCovOp)` with `φ = holderIndex 1`, `x₀ = x† = 0`, `y = y^δ = 0`,
`f(s) = (1 + s)⁻¹` (`|f(s)| ≤ holderIndex 1 s⁻¹`), and `t*(δ) = δ^(-2/3)`, all literal
hypotheses hold, yet the MSE cannot satisfy `O((holderIndex 1 (t*(δ))⁻¹)^2) = O(δ^(4/3))`. -/
theorem not_literal_regularizationThmRate_holderIndex_one :
    let P := Measure.infinitePi fun _ : ℕ ↦ stdWienerInfinitePi
    let β : ℕ → ℝ≥0 → (ℕ → ℕ → C(unitInterval, ℝ)) → ℝ := fun j t ω ↦ gluedWienerProcess t (ω j)
    let f : ℝ → ℝ := fun s ↦ (1 + s)⁻¹
    let φ : ℝ → ℝ := holderIndex 1
    let tStar : ℝ → ℝ≥0 := fun δ ↦ (δ ^ (-2 / 3 : ℝ)).toNNReal
    IsIndepBrownianFamily β P ∧ HasSourceCondition greenOp 0 0 φ 1 ∧
      InSourceClass φ (‖greenOp‖ ^ 2) 1 ∧ IsBoundedAuxFun f ∧ Tendsto f atTop (𝓝 0) ∧
      (∀ s > 0, |f s| ≤ φ s⁻¹) ∧
      (∀ δ > 0, (tStar δ : ℝ) ^ (-1 / 2 : ℝ) * φ (tStar δ : ℝ)⁻¹ = δ) ∧
      ¬ ∃ C > 0, ∃ δ₀ > 0, ∀ δ ∈ Set.Ioo 0 δ₀,
        ∫ ω, ‖(sarMildSolutionL2 greenOp 0 0
          isIndepBrownianFamily_infinitePi_gluedWienerProcess greenKerPerpBasis
          greenSingularVal greenCovEigenval f (tStar δ)) ω - 0‖ ^ 2 ∂P ≤
          C * (φ (tStar δ : ℝ)⁻¹) ^ 2 := by
  intro P β f φ tStar
  have hβ := isIndepBrownianFamily_infinitePi_gluedWienerProcess
  have hf_bd : IsBoundedAuxFun f :=
    IsBoundedAuxFun.of_bound (aestronglyMeasurable_Ici_of_continuousOn_Ioi
      ((continuousOn_const.add continuousOn_id).inv₀ fun s hs ↦ by
        change 1 + s ≠ 0; linarith [Set.mem_Ioi.mp hs])) (M := 1) fun s hs ↦ by
      rw [abs_of_nonneg (inv_nonneg.mpr (by linarith)), inv_le_one_iff₀]; exact Or.inr (by linarith)
  have ht_eq : ∀ δ > 0, (tStar δ : ℝ) = δ ^ (-2 / 3 : ℝ) := fun δ hδ ↦
    Real.coe_toNNReal _ (Real.rpow_nonneg hδ.le _)
  refine ⟨hβ, (hasSourceCondition_def _ _ _ _ _).mpr ⟨0, by norm_num, by rw [sub_self, map_zero]⟩,
    inSourceClass_holderIndex zero_lt_one zero_lt_one _, hf_bd,
    tendsto_inv_atTop_zero.comp (tendsto_const_nhds.add_atTop tendsto_id), fun s hs ↦ by
      dsimp only [f, φ]
      rw [abs_of_nonneg (inv_nonneg.mpr (by linarith)), holderIndex_of_pos 1 (inv_pos.mpr hs),
        Real.rpow_one]
      exact inv_anti₀ hs (by linarith),
    fun δ hδ ↦ by
      have ht_pos : 0 < (tStar δ : ℝ) := by rw [ht_eq δ hδ]; exact Real.rpow_pos_of_pos hδ _
      dsimp only [φ]
      rw [holderIndex_of_pos 1 (inv_pos.mpr ht_pos), Real.rpow_one, ← Real.rpow_neg_one,
        ← Real.rpow_add ht_pos, ht_eq δ hδ, ← Real.rpow_mul hδ.le]; norm_num,
    ?_⟩
  obtain ⟨c₀, hc₀_pos, hvar_lb⟩ := greenOp_sarNoiseL2_norm_sq_ge hβ hf_bd
    (by norm_num : (0 : ℝ) < 1 / 2) fun s hs ↦ by
      dsimp only [f]
      rw [abs_of_nonneg (inv_nonneg.mpr (by linarith [hs.1])), ← one_div,
        one_div_le_one_div (by norm_num) (by linarith [hs.1])]; linarith [hs.2]
  rintro ⟨C, hC_pos, δ₀, hδ₀_pos, hrate⟩
  set δ : ℝ := min (δ₀ / 2) (min 1 ((c₀ / (2 * C)) ^ 3))
  have hδ_pos : 0 < δ := by positivity
  have ht_ge1 : 1 ≤ (tStar δ : ℝ) := by
    rw [ht_eq δ hδ_pos, show (-2 / 3 : ℝ) = -(2 / 3 : ℝ) by norm_num, Real.rpow_neg hδ_pos.le,
      one_le_inv₀ (Real.rpow_pos_of_pos hδ_pos _)]
    exact Real.rpow_le_one hδ_pos.le ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)
  have hmse_lb : c₀ * δ ≤ ∫ ω, ‖(sarMildSolutionL2 greenOp 0 0 hβ greenKerPerpBasis
      greenSingularVal greenCovEigenval f (tStar δ)) ω - 0‖ ^ 2 ∂P := by
    rw [greenOp_zero_mse_eq_tsum hf_bd,
      ← integral_norm_sarNoiseL2_sq hβ greenKerPerpBasis greenSingularVal_pos
        greenCovEigenval_nonneg summableInvGramTrace_greenCovEigenval hf_bd]
    have hpow_eq : (tStar δ : ℝ) ^ (-3 / 2 : ℝ) = δ := by
      rw [ht_eq δ hδ_pos, ← Real.rpow_mul hδ_pos.le]; norm_num
    simpa only [hpow_eq] using hvar_lb (tStar δ) ht_ge1
  have hrhs_eq : (φ (tStar δ : ℝ)⁻¹) ^ 2 = δ ^ (4 / 3 : ℝ) := by
    have ht_pos : 0 < (tStar δ : ℝ) := zero_lt_one.trans_le ht_ge1
    dsimp only [φ]
    rw [holderIndex_of_pos 1 (inv_pos.mpr ht_pos), Real.rpow_one, ← Real.rpow_natCast,
      ← Real.rpow_neg_one, ← Real.rpow_mul ht_pos.le, ht_eq δ hδ_pos, ← Real.rpow_mul hδ_pos.le]
    norm_num
  have hcomb : c₀ * δ ≤ C * (δ * δ ^ (1 / 3 : ℝ)) := by
    have h := hrate δ ⟨hδ_pos, (min_le_left _ _).trans_lt (half_lt_self hδ₀_pos)⟩
    rw [hrhs_eq, show (4 / 3 : ℝ) = 1 + 1 / 3 by norm_num, Real.rpow_add hδ_pos, Real.rpow_one] at h
    exact hmse_lb.trans h
  have hδ13_le : δ ^ (1 / 3 : ℝ) ≤ c₀ / (2 * C) := by
    have hpow := Real.rpow_le_rpow hδ_pos.le ((min_le_right _ _).trans (min_le_right _ _))
      (by norm_num : (0 : ℝ) ≤ 1 / 3)
    have hcube : ((c₀ / (2 * C)) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) = c₀ / (2 * C) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    linarith
  have hcomb' : c₀ * δ ≤ (C * (c₀ / (2 * C))) * δ :=
    hcomb.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδ13_le hδ_pos.le)
      hC_pos.le).trans_eq (by ring))
  have hc₀_le := le_of_mul_le_mul_right hcomb' hδ_pos
  linarith [show C * (c₀ / (2 * C)) = c₀ / 2 by field_simp [hC_pos.ne']]

private lemma showalterMean_rate_on
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {A : X →L[ℝ] Y} {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y}
    {lam : ℕ → ℝ} (hA : IsSingularBasis A u v lam) {x₀ x_dag : X} {y : Y} (hy : A x_dag = y)
    {φ : ℝ → ℝ} {ρ σ : ℝ} (hsrc : HasSourceCondition A x₀ x_dag φ ρ)
    (hφ : InSourceClass φ (‖A‖ ^ 2) σ) {yδ : ℝ → Y} (hyδ : ∀ δ > 0, ‖yδ δ - y‖ ≤ δ)
    {tStar : ℝ → ℝ} {S : Set ℝ}
    (ht_solve : ∀ δ ∈ S, 0 < δ ∧ 0 < tStar δ ∧ (tStar δ) ^ (-1 / 2 : ℝ) * φ (tStar δ)⁻¹ = δ) :
    ∃ C > 0, ∀ δ ∈ S,
      ‖showalterMean A x₀ (yδ δ) (tStar δ) - x_dag‖ ^ 2 ≤ C * (φ (tStar δ)⁻¹) ^ 2 := by
  obtain ⟨C₁, hC₁_pos, hexp_bd⟩ := InSourceClass.norm_exp_neg_smul_gramOp_le hsrc hφ
  refine ⟨(C₁ * ρ + vainikkoConst) ^ 2 + 1, by positivity, fun δ hδ ↦ ?_⟩
  obtain ⟨hδ_pos, ht_pos, hθ⟩ := ht_solve δ hδ
  have hnorm_le := norm_showalterMean_sub_le hA x₀ x_dag hy ht_pos.le (yδ := yδ δ)
  have hbias_le := hexp_bd (tStar δ) ht_pos
  have hnoise_eq : Real.sqrt (tStar δ) * δ = φ (tStar δ)⁻¹ := by
    calc Real.sqrt (tStar δ) * δ
        = (tStar δ) ^ (1 / 2 : ℝ) * ((tStar δ) ^ (-1 / 2 : ℝ) * φ (tStar δ)⁻¹) := by
          rw [Real.sqrt_eq_rpow, hθ]
      _ = φ (tStar δ)⁻¹ := by rw [← mul_assoc, ← Real.rpow_add ht_pos]; norm_num
  have hnoise_le : vainikkoConst * Real.sqrt (tStar δ) * ‖yδ δ - y‖ ≤
      vainikkoConst * φ (tStar δ)⁻¹ :=
    (mul_le_mul_of_nonneg_left (hyδ δ hδ_pos)
      (mul_nonneg vainikkoConst_pos.le (Real.sqrt_nonneg _))).trans_eq
      (by rw [mul_assoc, hnoise_eq])
  have hlin : ‖showalterMean A x₀ (yδ δ) (tStar δ) - x_dag‖ ≤
      (C₁ * ρ + vainikkoConst) * φ (tStar δ)⁻¹ := by linarith
  have hsq : ‖showalterMean A x₀ (yδ δ) (tStar δ) - x_dag‖ ^ 2 ≤
      (C₁ * ρ + vainikkoConst) ^ 2 * (φ (tStar δ)⁻¹) ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) hlin 2).trans_eq (mul_pow _ _ 2)
  exact hsq.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))

/-- Unconditional deterministic Showalter rate for any
`φ ∈ InSourceClass φ (‖A‖^2) σ` (`σ > 0`) under `t*(δ)^(-1/2) * φ(t*(δ)⁻¹) = δ`. -/
theorem showalterMean_rate_of_hasSourceCondition
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {A : X →L[ℝ] Y} {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y}
    {lam : ℕ → ℝ} (hA : IsSingularBasis A u v lam)
    {x₀ x_dag : X} {y : Y} (hy : A x_dag = y)
    {φ : ℝ → ℝ} {ρ σ : ℝ} (hsrc : HasSourceCondition A x₀ x_dag φ ρ)
    (hφ : InSourceClass φ (‖A‖ ^ 2) σ) {yδ : ℝ → Y} (hyδ : ∀ δ > 0, ‖yδ δ - y‖ ≤ δ)
    {tStar : ℝ → ℝ} {δ₀ : ℝ}
    (ht_solve : ∀ δ ∈ Set.Ioo 0 δ₀, 0 < tStar δ ∧ (tStar δ) ^ (-1 / 2 : ℝ) * φ (tStar δ)⁻¹ = δ) :
    ∃ C > 0, ∀ δ ∈ Set.Ioo 0 δ₀,
      ‖showalterMean A x₀ (yδ δ) (tStar δ) - x_dag‖ ^ 2 ≤ C * (φ (tStar δ)⁻¹) ^ 2 :=
  showalterMean_rate_on hA hy hsrc hφ hyδ fun δ hδ ↦ ⟨hδ.1, ht_solve δ hδ⟩

private lemma holderIndex_theta_eq {p δ : ℝ} (hp_ne : 2 * p + 1 ≠ 0) (hδ : 0 < δ) :
    let t := δ ^ (-2 / (2 * p + 1))
    0 < t ∧ t ^ (-1 / 2 : ℝ) * holderIndex p t⁻¹ = δ ∧
      (holderIndex p t⁻¹) ^ 2 = δ ^ (4 * p / (2 * p + 1)) := by
  intro t; have ht : 0 < t := Real.rpow_pos_of_pos hδ _
  refine ⟨ht, ?_, ?_⟩
  · rw [holderIndex_of_pos p (inv_pos.mpr ht), Real.inv_rpow ht.le, ← Real.rpow_neg ht.le,
      ← Real.rpow_add ht, show (-1 / 2 : ℝ) + -p = -(2 * p + 1) / 2 by ring, ← Real.rpow_mul hδ.le,
      show (-2 / (2 * p + 1)) * (-(2 * p + 1) / 2) = 1 by field_simp [hp_ne], Real.rpow_one]
  · rw [holderIndex_of_pos p (inv_pos.mpr ht), Real.inv_rpow ht.le, ← Real.rpow_neg ht.le,
      ← Real.rpow_natCast, ← Real.rpow_mul ht.le, ← Real.rpow_mul hδ.le]
    congr 1; field_simp [hp_ne]; ring

/-- Unconditional deterministic Showalter rate `O(δ ^ (4p / (2p + 1)))` under Hölder source
conditions (`p > 0`). -/
theorem showalterMean_rate_holder
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {A : X →L[ℝ] Y} {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y}
    {lam : ℕ → ℝ} (hA : IsSingularBasis A u v lam)
    {x₀ x_dag : X} {y : Y} (hy : A x_dag = y)
    {p ρ : ℝ} (hp : 0 < p) (hsrc : HasSourceCondition A x₀ x_dag (holderIndex p) ρ)
    {yδ : ℝ → Y} (hyδ : ∀ δ > 0, ‖yδ δ - y‖ ≤ δ) :
    ∃ C > 0, ∀ δ > 0,
      ‖showalterMean A x₀ (yδ δ) (δ ^ (-2 / (2 * p + 1))) - x_dag‖ ^ 2 ≤
        C * δ ^ (4 * p / (2 * p + 1)) := by
  have hp_ne : 2 * p + 1 ≠ 0 := by linarith
  obtain ⟨C, hC_pos, hbd⟩ := showalterMean_rate_on hA hy hsrc
    (inSourceClass_holderIndex hp zero_lt_one _) hyδ (S := Set.Ioi 0)
    (tStar := fun δ ↦ δ ^ (-2 / (2 * p + 1))) fun δ hδ ↦
      ⟨hδ, (holderIndex_theta_eq hp_ne hδ).1, (holderIndex_theta_eq hp_ne hδ).2.1⟩
  exact ⟨C, hC_pos, fun δ hδ ↦ (holderIndex_theta_eq hp_ne hδ).2.2 ▸ hbd δ hδ⟩

/-- Existence of the exact logarithmic parameter choice `t ≥ exp(μ + 1)` solving
`t ^ (-1 / 2) * concaveLogIndex μ t⁻¹ = δ` for sufficiently small `δ > 0`. -/
theorem exists_theta_eq_concaveLogIndex {μ δ : ℝ} (hμ : 0 < μ) (hδ_pos : 0 < δ)
    (hδ_lt : δ < Real.exp (-(μ + 1) / 2) * (μ + 1) ^ (-μ)) :
    ∃ t : ℝ, Real.exp (μ + 1) ≤ t ∧ t ^ (-1 / 2 : ℝ) * concaveLogIndex μ t⁻¹ = δ := by
  let Θ : ℝ → ℝ := fun t ↦ t ^ (-1 / 2 : ℝ) * concaveLogIndex μ t⁻¹
  have ha_pos : 0 < Real.exp (μ + 1) := Real.exp_pos _
  have hΘ_a : Θ (Real.exp (μ + 1)) = Real.exp (-(μ + 1) / 2) * (μ + 1) ^ (-μ) := by
    have hmem : (Real.exp (μ + 1))⁻¹ ∈ Set.Ioc 0 (Real.exp (-μ - 1)) :=
      ⟨inv_pos.mpr ha_pos, le_of_eq (by rw [← Real.exp_neg]; congr 1; ring)⟩
    dsimp only [Θ]
    rw [concaveLogIndex_of_mem_Ioc μ hmem, one_div, inv_inv, Real.log_exp, ← Real.exp_mul,
      show (μ + 1) * (-1 / 2 : ℝ) = -(μ + 1) / 2 by ring]
  have hΘ_cont : ContinuousOn Θ (Set.Ici (Real.exp (μ + 1))) :=
    (continuousOn_id.rpow_const fun _ ht ↦ Or.inl (ha_pos.trans_le ht).ne').mul
      ((isIndexFunction_concaveLogIndex hμ).continuousOn.comp
        (continuousOn_id.inv₀ fun _ ht ↦ (ha_pos.trans_le ht).ne')
        fun _ ht ↦ inv_pos.mpr (ha_pos.trans_le ht))
  have h1 : Tendsto (fun t : ℝ ↦ t ^ (-1 / 2 : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr
      (fun t ↦ by rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring])
  have hΘ_tend : Tendsto Θ atTop (𝓝 0) := by
    simpa only [mul_zero] using h1.mul (isIndexFunction_concaveLogIndex hμ).tendsto_inv_atTop
  obtain ⟨b, hb_lt, hb_ge⟩ :=
    ((hΘ_tend.eventually (gt_mem_nhds hδ_pos)).and (eventually_gt_atTop (Real.exp (μ + 1)))).exists
  obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc' hb_ge.le
    (hΘ_cont.mono Set.Icc_subset_Ici_self) ⟨hb_lt.le, hΘ_a ▸ hδ_lt.le⟩
  exact ⟨t, ht_mem.1, ht_eq⟩

/-- Logarithmic-rate comparison: if `μ > 0`, `exp(μ + 1) ≤ t`, `0 < δ < 1`, and
`t ^ (-1 / 2) * concaveLogIndex μ t⁻¹ = δ`, then
`(concaveLogIndex μ t⁻¹) ^ 2 ≤ (1 / 2 + μ) ^ (2 * μ) * (Real.log δ⁻¹) ^ (-2 * μ)`. -/
theorem concaveLogIndex_rate_bound {μ t δ : ℝ} (hμ : 0 < μ) (ht : Real.exp (μ + 1) ≤ t)
    (hδ_pos : 0 < δ) (hδ_lt1 : δ < 1) (hθ : t ^ (-1 / 2 : ℝ) * concaveLogIndex μ t⁻¹ = δ) :
    (concaveLogIndex μ t⁻¹) ^ 2 ≤ (1 / 2 + μ) ^ (2 * μ) * (Real.log δ⁻¹) ^ (-2 * μ) := by
  have ht_pos : 0 < t := (Real.exp_pos _).trans_le ht
  have ht_inv_mem : t⁻¹ ∈ Set.Ioc 0 (Real.exp (-μ - 1)) :=
    ⟨inv_pos.mpr ht_pos, (inv_anti₀ (Real.exp_pos _) ht).trans_eq
      (by rw [← Real.exp_neg]; congr 1; ring)⟩
  have hlog_t_pos : 0 < Real.log t := by
    have h := Real.log_le_log (Real.exp_pos _) ht; rw [Real.log_exp] at h; linarith
  have hφ_eq : concaveLogIndex μ t⁻¹ = (Real.log t) ^ (-μ) := by
    rw [concaveLogIndex_of_mem_Ioc μ ht_inv_mem, one_div, inv_inv]
  have hδ_inv : δ⁻¹ = t ^ (1 / 2 : ℝ) * (Real.log t) ^ μ := by
    rw [← hθ, hφ_eq, mul_inv, ← Real.rpow_neg ht_pos.le, ← Real.rpow_neg hlog_t_pos.le]; norm_num
  have hlog_δ : Real.log δ⁻¹ = (1 / 2) * Real.log t + μ * Real.log (Real.log t) := by
    rw [hδ_inv, Real.log_mul (Real.rpow_pos_of_pos ht_pos _).ne'
      (Real.rpow_pos_of_pos hlog_t_pos _).ne', Real.log_rpow ht_pos, Real.log_rpow hlog_t_pos]
  have hlog_δ_le : Real.log δ⁻¹ ≤ (1 / 2 + μ) * Real.log t := by
    nlinarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hlog_t_pos) hμ.le]
  have hlog_δ_pos : 0 < Real.log δ⁻¹ := Real.log_pos ((one_lt_inv₀ hδ_pos).mpr hδ_lt1)
  have hpow_le : (Real.log t) ^ (-μ) ≤ ((1 / 2 + μ)⁻¹ * Real.log δ⁻¹) ^ (-μ) := by
    rw [Real.rpow_neg hlog_t_pos.le, Real.rpow_neg (by positivity)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) μ)
      (Real.rpow_le_rpow (by positivity) ((inv_mul_le_iff₀ (by linarith)).mpr hlog_δ_le) hμ.le)
  have hrhs_eq : ((1 / 2 + μ)⁻¹ * Real.log δ⁻¹) ^ (-μ) =
      (1 / 2 + μ) ^ μ * (Real.log δ⁻¹) ^ (-μ) := by
    rw [Real.mul_rpow (by positivity) hlog_δ_pos.le, Real.inv_rpow (by linarith),
      ← Real.rpow_neg (by linarith), neg_neg]
  rw [hφ_eq]
  refine (pow_le_pow_left₀ (Real.rpow_nonneg hlog_t_pos.le _)
    (hpow_le.trans_eq hrhs_eq) 2).trans_eq ?_
  rw [mul_pow, ← Real.rpow_natCast ((1 / 2 + μ) ^ μ) 2, ← Real.rpow_mul (by linarith),
    ← Real.rpow_natCast ((Real.log δ⁻¹) ^ (-μ)) 2, ← Real.rpow_mul hlog_δ_pos.le]
  congr 1 <;> ring_nf

/-- Unconditional deterministic Showalter rate `O((log δ⁻¹) ^ (-2 μ))` under logarithmic source
conditions (`μ > 0`). -/
theorem showalterMean_rate_concaveLog
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {A : X →L[ℝ] Y} {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y}
    {lam : ℕ → ℝ} (hA : IsSingularBasis A u v lam)
    {x₀ x_dag : X} {y : Y} (hy : A x_dag = y)
    {μ ρ : ℝ} (hμ : 0 < μ) (hsrc : HasSourceCondition A x₀ x_dag (concaveLogIndex μ) ρ)
    {yδ : ℝ → Y} (hyδ : ∀ δ > 0, ‖yδ δ - y‖ ≤ δ) {tStar : ℝ → ℝ} {δ₀ : ℝ} (hδ₀ : δ₀ ≤ 1)
    (ht_solve : ∀ δ ∈ Set.Ioo 0 δ₀, Real.exp (μ + 1) ≤ tStar δ ∧
      (tStar δ) ^ (-1 / 2 : ℝ) * concaveLogIndex μ (tStar δ)⁻¹ = δ) :
    ∃ C > 0, ∀ δ ∈ Set.Ioo 0 δ₀,
      ‖showalterMean A x₀ (yδ δ) (tStar δ) - x_dag‖ ^ 2 ≤ C * (Real.log δ⁻¹) ^ (-2 * μ) := by
  obtain ⟨C₁, hC₁_pos, hdet⟩ := showalterMean_rate_of_hasSourceCondition hA hy hsrc
    (inSourceClass_concaveLogIndex hμ zero_lt_one _) hyδ fun δ hδ ↦
      ⟨(Real.exp_pos _).trans_le (ht_solve δ hδ).1, (ht_solve δ hδ).2⟩
  refine ⟨C₁ * (1 / 2 + μ) ^ (2 * μ), mul_pos hC₁_pos (Real.rpow_pos_of_pos (by linarith) _),
    fun δ hδ ↦ (hdet δ hδ).trans ((mul_le_mul_of_nonneg_left
      (concaveLogIndex_rate_bound hμ (ht_solve δ hδ).1 hδ.1 (hδ.2.trans_le hδ₀)
        (ht_solve δ hδ).2) hC₁_pos.le).trans_eq (by ring))⟩

/-- Sub-interval integrability of the modal SAR variance integrand on `[u, v] ⊆ [0, t]`. -/
lemma intervalIntegrable_modalSar_sub {lam_j q_j : ℝ} (hq : 0 ≤ q_j) {f : ℝ → ℝ}
    (hf : IsBoundedAuxFun f) {t : ℝ≥0} {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hvt : v ≤ (t : ℝ)) :
    IntervalIntegrable (fun s ↦ q_j * Real.exp (-2 * lam_j ^ 2 * ((t : ℝ) - s)) * (f s) ^ 2)
      volume u v :=
  ((intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg).mpr
    (integrableOn_modalSarIntegrand_sq (lam_j := lam_j) hq hf t)).mono_set (by
      rw [Set.uIcc_of_le huv, Set.uIcc_of_le t.coe_nonneg]; exact Set.Icc_subset_Icc hu hvt)

/-- Three-way split of `modalSarVariance` over `[0, a]`, `[a, b]`, and `[b, t]`. -/
lemma modalSarVariance_split_two {lam_j q_j : ℝ} (hq : 0 ≤ q_j) {f : ℝ → ℝ}
    (hf : IsBoundedAuxFun f) (t : ℝ≥0) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbt : b ≤ (t : ℝ)) :
    modalSarVariance lam_j q_j f t =
      (∫ s in (0 : ℝ)..a, q_j * Real.exp (-2 * lam_j ^ 2 * ((t : ℝ) - s)) * (f s) ^ 2) +
      (∫ s in a..b, q_j * Real.exp (-2 * lam_j ^ 2 * ((t : ℝ) - s)) * (f s) ^ 2) +
      (∫ s in b..(t : ℝ), q_j * Real.exp (-2 * lam_j ^ 2 * ((t : ℝ) - s)) * (f s) ^ 2) := by
  rw [modalSarVariance_def, ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_modalSar_sub (lam_j := lam_j) hq hf le_rfl ha (hab.trans hbt))
      (intervalIntegrable_modalSar_sub (lam_j := lam_j) hq hf ha (hab.trans hbt) le_rfl),
    ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_modalSar_sub (lam_j := lam_j) hq hf ha hab hbt)
      (intervalIntegrable_modalSar_sub (lam_j := lam_j) hq hf (ha.trans hab) hbt le_rfl),
    add_assoc]

/-- Head-interval bound on `[0, a]` (`a ≤ t / 2`) for the modal SAR variance integrand. -/
lemma integral_head_modalSar_le {lam_j q_j r : ℝ} (hlam : 0 < lam_j) (hq : 0 ≤ q_j)
    (hr : 0 < r) {f : ℝ → ℝ} (hf : IsBoundedAuxFun f) (t : ℝ≥0) (ht_pos : 0 < (t : ℝ))
    {a : ℝ} (ha : 0 ≤ a) (hat : a ≤ (t : ℝ) / 2) :
    (∫ s in (0 : ℝ)..a, q_j * Real.exp (-2 * lam_j ^ 2 * ((t : ℝ) - s)) * (f s) ^ 2) ≤
      (a * (auxSupNorm f) ^ 2 * r ^ r) * (q_j / (lam_j ^ 2) ^ r) * (t : ℝ) ^ (-r) := by
  have h_le : (∫ s in (0 : ℝ)..a, q_j * Real.exp (-2 * lam_j ^ 2 * ((t : ℝ) - s)) * (f s) ^ 2) ≤
      ∫ _ in (0 : ℝ)..a, q_j * (r ^ r * (lam_j ^ 2 * (t : ℝ)) ^ (-r)) * (auxSupNorm f) ^ 2 := by
    rw [intervalIntegral.integral_of_le ha, intervalIntegral.integral_of_le ha]
    refine setIntegral_mono_ae_restrict
      ((integrableOn_modalSarIntegrand_sq (lam_j := lam_j) hq hf t).mono_set
        (Set.Ioc_subset_Ioc_right (by linarith)))
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae_restrict_of_subset (fun _ hx ↦ (Set.mem_Ioc.mp hx).1.le)
        (ae_abs_le_auxSupNorm_Ici hf)] with s hs hfs
    have hexp : Real.exp (-2 * lam_j ^ 2 * ((t : ℝ) - s)) ≤
        r ^ r * (lam_j ^ 2 * (t : ℝ)) ^ (-r) :=
      (Real.exp_le_exp.mpr (by nlinarith [hs.2, sq_nonneg lam_j])).trans
        (exp_neg_le_rpow_neg hr (mul_pos (sq_pos_of_pos hlam) ht_pos))
    exact mul_le_mul (mul_le_mul_of_nonneg_left hexp hq)
      (sq_abs (f s) ▸ pow_le_pow_left₀ (abs_nonneg _) hfs 2) (sq_nonneg _) (by positivity)
  refine h_le.trans_eq ?_
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero,
    Real.mul_rpow (sq_pos_of_pos hlam).le ht_pos.le, Real.rpow_neg (sq_pos_of_pos hlam).le,
    div_eq_mul_inv]
  ring

/-- Tail-interval bound on `[b, t]` when `|f s| ≤ M` on `[b, t]`. -/
lemma integral_tail_modalSar_le {lam_j q_j M : ℝ} (hlam : 0 < lam_j) (hq : 0 ≤ q_j)
    {f : ℝ → ℝ} (hf : IsBoundedAuxFun f) (t : ℝ≥0) {b : ℝ} (hb : 0 ≤ b)
    (hbt : b ≤ (t : ℝ)) (hf_bd : ∀ s ∈ Set.Icc b (t : ℝ), |f s| ≤ M) :
    (∫ s in b..(t : ℝ), q_j * Real.exp (-2 * lam_j ^ 2 * ((t : ℝ) - s)) * (f s) ^ 2) ≤
      (q_j / (2 * lam_j ^ 2)) * M ^ 2 :=
  (intervalIntegral.integral_mono_on hbt (intervalIntegrable_modalSar_sub hq hf hb hbt le_rfl)
    ((by fun_prop : Continuous _).intervalIntegrable _ _) fun s hs ↦
      mul_le_mul_of_nonneg_left (sq_abs (f s) ▸ pow_le_pow_left₀ (abs_nonneg _) (hf_bd s hs) 2)
        (mul_nonneg hq (Real.exp_pos _).le)).trans
    (intervalIntegral_exp_neg_two_mul_le hlam hq (sq_nonneg M) le_rfl)

private lemma integral_mid_modalSar_holder_le {lam_j q_j r p T_f C_f : ℝ}
    (hlam : 0 < lam_j) (hq : 0 ≤ q_j) (hr : 0 < r) (hp_ne : -2 * p + 1 ≠ 0)
    (hTf : 0 < T_f) (_hCf : 0 ≤ C_f) {f : ℝ → ℝ} (hf : IsBoundedAuxFun f)
    (hf_bd : ∀ s ≥ T_f, |f s| ≤ C_f * holderIndex p s⁻¹) (t : ℝ≥0) (ht : 2 * T_f ≤ (t : ℝ)) :
    (∫ s in T_f..((t : ℝ) / 2), q_j * Real.exp (-2 * lam_j ^ 2 * ((t : ℝ) - s)) * (f s) ^ 2) ≤
      (r ^ r * C_f ^ 2 * (q_j / (lam_j ^ 2) ^ r) * (t : ℝ) ^ (-r)) *
        (((t : ℝ) / 2) ^ (-2 * p + 1) - T_f ^ (-2 * p + 1)) / (-2 * p + 1) := by
  have ht_pos : 0 < (t : ℝ) := by linarith
  have hTf_half : T_f ≤ (t : ℝ) / 2 := by linarith
  let K : ℝ := q_j * (r ^ r * (lam_j ^ 2 * (t : ℝ)) ^ (-r)) * C_f ^ 2
  have h1 := intervalIntegrable_modalSar_sub (lam_j := lam_j) (t := t) hq hf hTf.le
    hTf_half (by linarith)
  have hpow_cont : ContinuousOn (fun s : ℝ ↦ s ^ (-2 * p)) (Set.Icc T_f ((t : ℝ) / 2)) :=
    continuousOn_id.rpow_const fun _ hs ↦ Or.inl (hTf.trans_le hs.1).ne'
  have h2 : IntervalIntegrable (fun s : ℝ ↦ K * s ^ (-2 * p)) volume T_f ((t : ℝ) / 2) :=
    (hpow_cont.const_mul K).intervalIntegrable_of_Icc (μ := volume) hTf_half
  have hmono : (∫ s in T_f..((t : ℝ) / 2),
      q_j * Real.exp (-2 * lam_j ^ 2 * ((t : ℝ) - s)) * (f s) ^ 2) ≤
      ∫ s in T_f..((t : ℝ) / 2), K * s ^ (-2 * p) := by
    refine intervalIntegral.integral_mono_on hTf_half h1 h2 fun s hs ↦ ?_
    have hs_pos : 0 < s := hTf.trans_le hs.1
    have hexp1 : Real.exp (-2 * lam_j ^ 2 * ((t : ℝ) - s)) ≤
        Real.exp (-(lam_j ^ 2 * (t : ℝ))) :=
      Real.exp_le_exp.mpr (by nlinarith [hs.2, sq_nonneg lam_j])
    have hexp := hexp1.trans (exp_neg_le_rpow_neg hr (mul_pos (sq_pos_of_pos hlam) ht_pos))
    have hfs : (f s) ^ 2 ≤ C_f ^ 2 * s ^ (-2 * p) := by
      have h1 := hf_bd s hs.1
      rw [holderIndex_of_pos p (inv_pos.mpr hs_pos), Real.inv_rpow hs_pos.le,
        ← Real.rpow_neg hs_pos.le] at h1
      calc (f s) ^ 2 = |f s| ^ 2 := (sq_abs _).symm
        _ ≤ (C_f * s ^ (-p)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = C_f ^ 2 * s ^ (-2 * p) := by
          rw [mul_pow, ← Real.rpow_natCast (s ^ (-p)) 2, ← Real.rpow_mul hs_pos.le]; congr 2; ring
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hexp hq) hfs (sq_nonneg _)
      (by positivity)).trans_eq (by dsimp only [K]; ring)
  have hint_rpow : (∫ s in T_f..((t : ℝ) / 2), s ^ (-2 * p)) =
      (((t : ℝ) / 2) ^ (-2 * p + 1) - T_f ^ (-2 * p + 1)) / (-2 * p + 1) := by
    have hd : ∀ s ∈ Set.uIcc T_f ((t : ℝ) / 2),
        HasDerivAt (fun u : ℝ ↦ u ^ (-2 * p + 1) / (-2 * p + 1)) (s ^ (-2 * p)) s := fun s hs ↦ by
      rw [Set.uIcc_of_le hTf_half] at hs
      refine ((Real.hasDerivAt_rpow_const (Or.inl (hTf.trans_le hs.1).ne')).div_const
        (-2 * p + 1)).congr_deriv ?_
      rw [add_sub_cancel_right, mul_div_cancel_left₀ _ hp_ne]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (hpow_cont.intervalIntegrable_of_Icc (μ := volume) hTf_half)]
    ring
  refine hmono.trans_eq ?_
  rw [intervalIntegral.integral_const_mul, hint_rpow]
  dsimp only [K]
  rw [Real.mul_rpow (sq_pos_of_pos hlam).le ht_pos.le, Real.rpow_neg (sq_pos_of_pos hlam).le,
    div_eq_mul_inv]
  ring

/-- Tail-interval bound on `[t / 2, t]` for Hölder-bounded auxiliary functions (`p ≥ 0`). -/
lemma integral_tail_modalSar_holder_le {lam_j q_j p T_f C_f : ℝ} (hlam : 0 < lam_j)
    (hq : 0 ≤ q_j) (hp : 0 ≤ p) (hTf : 0 < T_f) (hCf : 0 ≤ C_f) {f : ℝ → ℝ} (hf : IsBoundedAuxFun f)
    (hf_bd : ∀ s ≥ T_f, |f s| ≤ C_f * holderIndex p s⁻¹) (t : ℝ≥0) (ht : 2 * T_f ≤ (t : ℝ)) :
    (∫ s in ((t : ℝ) / 2)..(t : ℝ), q_j * Real.exp (-2 * lam_j ^ 2 * ((t : ℝ) - s)) * (f s) ^ 2) ≤
      (C_f ^ 2 * (2 : ℝ) ^ (2 * p) / 2) * (q_j / lam_j ^ 2) * (t : ℝ) ^ (-2 * p) := by
  have ht_pos : 0 < (t : ℝ) := by linarith
  have hti := integral_tail_modalSar_le (M := C_f * (2 : ℝ) ^ p * (t : ℝ) ^ (-p))
    (b := (t : ℝ) / 2) hlam hq hf t (by linarith) (by linarith) fun s hs ↦ by
      have hs_pos : 0 < s := by linarith [hs.1]
      have h1 := hf_bd s (by linarith [hs.1])
      rw [holderIndex_of_pos p (inv_pos.mpr hs_pos), Real.inv_rpow hs_pos.le,
        ← Real.rpow_neg hs_pos.le] at h1
      have h2 : s ^ (-p) ≤ ((t : ℝ) / 2) ^ (-p) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hs.1 (by linarith)
      have h3 : ((t : ℝ) / 2) ^ (-p) = (2 : ℝ) ^ p * (t : ℝ) ^ (-p) := by
        rw [div_eq_mul_inv, Real.mul_rpow ht_pos.le (by norm_num), Real.inv_rpow (by norm_num),
          ← Real.rpow_neg (by norm_num), neg_neg]; ring
      exact h1.trans ((mul_le_mul_of_nonneg_left (h2.trans_eq h3) hCf).trans_eq (by ring))
  refine hti.trans_eq ?_
  have h2p : ((2 : ℝ) ^ p) ^ 2 = (2 : ℝ) ^ (2 * p) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; congr 1; ring
  have htp : ((t : ℝ) ^ (-p)) ^ 2 = (t : ℝ) ^ (-2 * p) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]; congr 1; ring
  rw [mul_pow, mul_pow, h2p, htp]; ring

/-- Unconditional modal variance decay rate `O((q_j / λ_j^2) * t^(-2p))` for `p ∈ (0, 1 / 2)`
when `|f s| ≤ C_f * holderIndex p s⁻¹` for `s ≥ T_f`. -/
theorem modalSarVariance_le_holder_lt_half {p T_f C_f : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hTf : 0 < T_f) (hCf : 0 ≤ C_f) {f : ℝ → ℝ} (hf : IsBoundedAuxFun f)
    (hf_bd : ∀ s ≥ T_f, |f s| ≤ C_f * holderIndex p s⁻¹) :
    ∃ C > 0, ∀ {lam_j q_j : ℝ}, 0 < lam_j → 0 ≤ q_j → ∀ t : ℝ≥0, max 1 (2 * T_f) ≤ (t : ℝ) →
      modalSarVariance lam_j q_j f t ≤ C * (q_j / lam_j ^ 2) * (t : ℝ) ^ (-2 * p) := by
  have h12p : 0 < 1 - 2 * p := by linarith
  let C : ℝ := T_f * (auxSupNorm f) ^ 2 + C_f ^ 2 / (1 - 2 * p) +
    C_f ^ 2 * (2 : ℝ) ^ (2 * p) / 2 + 1
  refine ⟨C, by positivity, fun {lam_j q_j} hlam hq t ht ↦ ?_⟩
  have ht1 : 1 ≤ (t : ℝ) := (le_max_left _ _).trans ht
  have ht_pos : 0 < (t : ℝ) := zero_lt_one.trans_le ht1
  have ht2Tf : 2 * T_f ≤ (t : ℝ) := (le_max_right _ _).trans ht
  have hsplit := modalSarVariance_split_two (lam_j := lam_j) hq hf t hTf.le
    (show T_f ≤ (t : ℝ) / 2 by linarith) (by linarith)
  have hhead : (∫ s in (0 : ℝ)..T_f, q_j * Real.exp (-2 * lam_j ^ 2 * ((t : ℝ) - s)) * (f s) ^ 2) ≤
      (T_f * (auxSupNorm f) ^ 2) * (q_j / lam_j ^ 2) * (t : ℝ) ^ (-2 * p) := by
    have hh := integral_head_modalSar_le (r := 1) hlam hq one_pos hf t ht_pos hTf.le (by linarith)
    rw [Real.rpow_one, Real.rpow_one, mul_one] at hh
    have hrpow : (t : ℝ) ^ (-1 : ℝ) ≤ (t : ℝ) ^ (-2 * p) :=
      Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
    exact hh.trans (mul_le_mul_of_nonneg_left hrpow (by positivity))
  have hmid : (∫ s in T_f..((t : ℝ) / 2),
      q_j * Real.exp (-2 * lam_j ^ 2 * ((t : ℝ) - s)) * (f s) ^ 2) ≤
      (C_f ^ 2 / (1 - 2 * p)) * (q_j / lam_j ^ 2) * (t : ℝ) ^ (-2 * p) := by
    have hm := integral_mid_modalSar_holder_le (r := 1) hlam hq one_pos (by linarith) hTf hCf hf
      hf_bd t ht2Tf
    rw [Real.rpow_one, Real.rpow_one, one_mul] at hm
    have hnum : ((t : ℝ) / 2) ^ (-2 * p + 1) - T_f ^ (-2 * p + 1) ≤ (t : ℝ) ^ (-2 * p + 1) :=
      (sub_le_self _ (Real.rpow_nonneg hTf.le _)).trans
        (Real.rpow_le_rpow (by positivity) (by linarith) (by linarith))
    have hpow : (t : ℝ) ^ (-1 : ℝ) * (t : ℝ) ^ (-2 * p + 1) = (t : ℝ) ^ (-2 * p) := by
      rw [← Real.rpow_add ht_pos]; congr 1; ring
    have hK_nn : 0 ≤ C_f ^ 2 * (q_j / lam_j ^ 2) * (t : ℝ) ^ (-1 : ℝ) := by positivity
    have hdiv_le : C_f ^ 2 * (q_j / lam_j ^ 2) * (t : ℝ) ^ (-1 : ℝ) *
        (((t : ℝ) / 2) ^ (-2 * p + 1) - T_f ^ (-2 * p + 1)) / (-2 * p + 1) ≤
        C_f ^ 2 * (q_j / lam_j ^ 2) * (t : ℝ) ^ (-1 : ℝ) * (t : ℝ) ^ (-2 * p + 1) /
          (-2 * p + 1) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum hK_nn) (by linarith)
    refine hm.trans (hdiv_le.trans_eq ?_)
    calc (C_f ^ 2 * (q_j / lam_j ^ 2) * (t : ℝ) ^ (-1 : ℝ)) * (t : ℝ) ^ (-2 * p + 1) / (-2 * p + 1)
        = (C_f ^ 2 / (1 - 2 * p)) * (q_j / lam_j ^ 2) *
            ((t : ℝ) ^ (-1 : ℝ) * (t : ℝ) ^ (-2 * p + 1)) := by ring
      _ = (C_f ^ 2 / (1 - 2 * p)) * (q_j / lam_j ^ 2) * (t : ℝ) ^ (-2 * p) := by rw [hpow]
  have htail := integral_tail_modalSar_holder_le hlam hq hp0.le hTf hCf hf hf_bd t ht2Tf
  have hsum : modalSarVariance lam_j q_j f t ≤
      (T_f * (auxSupNorm f) ^ 2 + C_f ^ 2 / (1 - 2 * p) + C_f ^ 2 * (2 : ℝ) ^ (2 * p) / 2) *
        ((q_j / lam_j ^ 2) * (t : ℝ) ^ (-2 * p)) := by
    calc modalSarVariance lam_j q_j f t
        ≤ (T_f * (auxSupNorm f) ^ 2) * (q_j / lam_j ^ 2) * (t : ℝ) ^ (-2 * p) +
          (C_f ^ 2 / (1 - 2 * p)) * (q_j / lam_j ^ 2) * (t : ℝ) ^ (-2 * p) +
          (C_f ^ 2 * (2 : ℝ) ^ (2 * p) / 2) * (q_j / lam_j ^ 2) * (t : ℝ) ^ (-2 * p) := by linarith
      _ = _ := by ring
  have hC_ge : T_f * (auxSupNorm f) ^ 2 + C_f ^ 2 / (1 - 2 * p) +
      C_f ^ 2 * (2 : ℝ) ^ (2 * p) / 2 ≤ C := by dsimp only [C]; linarith
  exact hsum.trans ((mul_le_mul_of_nonneg_right hC_ge
    (mul_nonneg (div_nonneg hq (sq_nonneg lam_j)) (Real.rpow_nonneg ht_pos.le _))).trans_eq
    (by ring))

/-- Unconditional modal variance decay rate `O((q_j / λ_j^2) * (concaveLogIndex μ t⁻¹)^2)` for
`μ > 0` when `|f s| ≤ C_f * concaveLogIndex μ s⁻¹` for `s ≥ T_f`. -/
theorem modalSarVariance_le_concaveLog {μ T_f C_f : ℝ} (hμ : 0 < μ) (hTf : 0 < T_f) (hCf : 0 ≤ C_f)
    {f : ℝ → ℝ} (hf : IsBoundedAuxFun f)
    (hf_bd : ∀ s ≥ T_f, |f s| ≤ C_f * concaveLogIndex μ s⁻¹) :
    ∃ C > 0, ∀ {lam_j q_j : ℝ}, 0 < lam_j → 0 ≤ q_j → ∀ t : ℝ≥0,
      max (max 4 (Real.exp (2 * μ + 2))) (T_f ^ 2) ≤ (t : ℝ) →
      modalSarVariance lam_j q_j f t ≤
        C * (q_j / lam_j ^ 2) * (concaveLogIndex μ (t : ℝ)⁻¹) ^ 2 := by
  let C : ℝ := (auxSupNorm f) ^ 2 * (4 * μ) ^ (2 * μ) + (C_f * (2 : ℝ) ^ μ) ^ 2 / 2 + 1
  refine ⟨C, by positivity, fun {lam_j q_j} hlam hq t ht ↦ ?_⟩
  have ht4 : (4 : ℝ) ≤ (t : ℝ) := (le_max_left _ _).trans ((le_max_left _ _).trans ht)
  have ht_exp : Real.exp (2 * μ + 2) ≤ (t : ℝ) :=
    (le_max_right _ _).trans ((le_max_left _ _).trans ht)
  have ht_Tf : T_f ^ 2 ≤ (t : ℝ) := (le_max_right _ _).trans ht
  have ht_pos : 0 < (t : ℝ) := by linarith
  have hrt_ge2 : 2 ≤ Real.sqrt (t : ℝ) := Real.le_sqrt_of_sq_le (by linarith)
  have hrt_half : Real.sqrt (t : ℝ) ≤ (t : ℝ) / 2 := by nlinarith [Real.mul_self_sqrt ht_pos.le]
  have hTf_rt : T_f ≤ Real.sqrt (t : ℝ) :=
    (Real.sqrt_sq hTf.le).symm.trans_le (Real.sqrt_le_sqrt ht_Tf)
  have hexp_rt : Real.exp (μ + 1) ≤ Real.sqrt (t : ℝ) := by
    refine Real.le_sqrt_of_sq_le (ht_exp.trans_eq' ?_)
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hrt_mem : (Real.sqrt (t : ℝ))⁻¹ ∈ Set.Ioc 0 (Real.exp (-μ - 1)) :=
    ⟨inv_pos.mpr (by linarith), (inv_anti₀ (Real.exp_pos _) hexp_rt).trans_eq
      (by rw [← Real.exp_neg]; congr 1; ring)⟩
  have ht_mem : (t : ℝ)⁻¹ ∈ Set.Ioc 0 (Real.exp (-μ - 1)) :=
    ⟨inv_pos.mpr ht_pos, hrt_mem.2.trans' (inv_anti₀ (by linarith) (by linarith))⟩
  have hlog_pos : 0 < Real.log (t : ℝ) := Real.log_pos (by linarith)
  have hphi_t : concaveLogIndex μ (t : ℝ)⁻¹ = (Real.log (t : ℝ)) ^ (-μ) := by
    rw [concaveLogIndex_of_mem_Ioc μ ht_mem, one_div, inv_inv]
  have hsplit : modalSarVariance lam_j q_j f t =
      (∫ s in (0 : ℝ)..Real.sqrt (t : ℝ),
        q_j * Real.exp (-2 * lam_j ^ 2 * ((t : ℝ) - s)) * (f s) ^ 2) +
      (∫ s in Real.sqrt (t : ℝ)..(t : ℝ),
        q_j * Real.exp (-2 * lam_j ^ 2 * ((t : ℝ) - s)) * (f s) ^ 2) := by
    rw [modalSarVariance_def]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_modalSar_sub hq hf le_rfl (Real.sqrt_nonneg _)
        (hrt_half.trans (by linarith)))
      (intervalIntegrable_modalSar_sub hq hf (Real.sqrt_nonneg _) (hrt_half.trans (by linarith))
        le_rfl)).symm
  have hhead : (∫ s in (0 : ℝ)..Real.sqrt (t : ℝ),
      q_j * Real.exp (-2 * lam_j ^ 2 * ((t : ℝ) - s)) * (f s) ^ 2) ≤
      ((auxSupNorm f) ^ 2 * (4 * μ) ^ (2 * μ)) * (q_j / lam_j ^ 2) *
        (concaveLogIndex μ (t : ℝ)⁻¹) ^ 2 := by
    have hh := integral_head_modalSar_le (r := 1) hlam hq one_pos hf t ht_pos
      (Real.sqrt_nonneg _) hrt_half
    rw [Real.rpow_one, Real.rpow_one, mul_one] at hh
    have hrt_mul : Real.sqrt (t : ℝ) * (t : ℝ) ^ (-1 : ℝ) = Real.exp (-(Real.log (t : ℝ) / 2)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add ht_pos, Real.rpow_def_of_pos ht_pos]; congr 1; ring
    have hrpow_log : (2 * μ) ^ (2 * μ) * (Real.log (t : ℝ) / 2) ^ (-(2 * μ)) =
        (4 * μ) ^ (2 * μ) * (concaveLogIndex μ (t : ℝ)⁻¹) ^ 2 := by
      rw [div_eq_mul_inv, Real.mul_rpow hlog_pos.le (by norm_num), Real.inv_rpow zero_le_two,
        ← Real.rpow_neg zero_le_two, neg_neg, mul_comm ((Real.log (t : ℝ)) ^ (-(2 * μ))),
        ← mul_assoc, ← Real.mul_rpow (by positivity) zero_le_two,
        show 2 * μ * 2 = 4 * μ by ring, hphi_t, ← Real.rpow_natCast ((Real.log (t : ℝ)) ^ (-μ)) 2,
        ← Real.rpow_mul hlog_pos.le]
      congr 1; congr 1; ring
    have hfin := hrt_mul.symm ▸
      (exp_neg_le_rpow_neg (by linarith : 0 < 2 * μ) (half_pos hlog_pos)).trans_eq hrpow_log
    exact hh.trans (((mul_le_mul_of_nonneg_left hfin
      (mul_nonneg (sq_nonneg (auxSupNorm f)) (div_nonneg hq (sq_nonneg lam_j)))).trans_eq'
        (by ring)).trans_eq (by ring))
  have htail : (∫ s in Real.sqrt (t : ℝ)..(t : ℝ),
      q_j * Real.exp (-2 * lam_j ^ 2 * ((t : ℝ) - s)) * (f s) ^ 2) ≤
      ((C_f * (2 : ℝ) ^ μ) ^ 2 / 2) * (q_j / lam_j ^ 2) * (concaveLogIndex μ (t : ℝ)⁻¹) ^ 2 := by
    have hti := integral_tail_modalSar_le (M := C_f * (2 : ℝ) ^ μ * concaveLogIndex μ (t : ℝ)⁻¹)
      hlam hq hf t (Real.sqrt_nonneg _) (hrt_half.trans (by linarith)) fun s hs ↦ by
        have hs_pos : 0 < s := by linarith [hs.1]
        have hs_mem : s⁻¹ ∈ Set.Ioc 0 (Real.exp (-μ - 1)) :=
          ⟨inv_pos.mpr hs_pos, hrt_mem.2.trans' (inv_anti₀ (by linarith) hs.1)⟩
        have hlog_rt : Real.log (Real.sqrt (t : ℝ)) = 1 / 2 * Real.log (t : ℝ) := by
          rw [Real.log_sqrt ht_pos.le]; ring
        have hlog_mono : (Real.log s) ^ (-μ) ≤ (Real.log (Real.sqrt (t : ℝ))) ^ (-μ) :=
          Real.rpow_le_rpow_of_nonpos (by rw [hlog_rt]; positivity)
            (Real.log_le_log (by linarith) hs.1) (by linarith)
        have hlog_eq : (Real.log (Real.sqrt (t : ℝ))) ^ (-μ) =
            (2 : ℝ) ^ μ * concaveLogIndex μ (t : ℝ)⁻¹ := by
          rw [hlog_rt, hphi_t, Real.mul_rpow (by norm_num) hlog_pos.le, one_div,
            Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, neg_neg]
        refine (hf_bd s (hTf_rt.trans hs.1)).trans ?_
        rw [concaveLogIndex_of_mem_Ioc μ hs_mem, one_div, inv_inv]
        exact (mul_le_mul_of_nonneg_left (hlog_mono.trans_eq hlog_eq) hCf).trans_eq (by ring)
    refine hti.trans_eq ?_; rw [mul_pow]; ring
  have hsum : modalSarVariance lam_j q_j f t ≤
      ((auxSupNorm f) ^ 2 * (4 * μ) ^ (2 * μ) + (C_f * (2 : ℝ) ^ μ) ^ 2 / 2) *
        ((q_j / lam_j ^ 2) * (concaveLogIndex μ (t : ℝ)⁻¹) ^ 2) := by
    calc modalSarVariance lam_j q_j f t
        ≤ ((auxSupNorm f) ^ 2 * (4 * μ) ^ (2 * μ)) * (q_j / lam_j ^ 2) *
            (concaveLogIndex μ (t : ℝ)⁻¹) ^ 2 +
          ((C_f * (2 : ℝ) ^ μ) ^ 2 / 2) * (q_j / lam_j ^ 2) *
            (concaveLogIndex μ (t : ℝ)⁻¹) ^ 2 := by linarith
      _ = _ := by ring
  have hC_ge : (auxSupNorm f) ^ 2 * (4 * μ) ^ (2 * μ) + (C_f * (2 : ℝ) ^ μ) ^ 2 / 2 ≤ C := by
    dsimp only [C]; linarith
  exact hsum.trans ((mul_le_mul_of_nonneg_right hC_ge
    (mul_nonneg (div_nonneg hq (sq_nonneg lam_j)) (sq_nonneg _))).trans_eq (by ring))

/-- Repaired modal variance decay rate for `p > 1 / 2`: bounded by a linear combination of
`q_j / λ_j^2` and `q_j / λ_j^(4p)` times `t^(-2p)`. -/
theorem modalSarVariance_le_holder_gt_half {p T_f C_f : ℝ} (hp : 1 / 2 < p)
    (hTf : 0 < T_f) (hCf : 0 ≤ C_f) {f : ℝ → ℝ} (hf : IsBoundedAuxFun f)
    (hf_bd : ∀ s ≥ T_f, |f s| ≤ C_f * holderIndex p s⁻¹) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ {lam_j q_j : ℝ}, 0 < lam_j → 0 ≤ q_j →
      ∀ t : ℝ≥0, max 1 (2 * T_f) ≤ (t : ℝ) →
        modalSarVariance lam_j q_j f t ≤
          (C₁ * (q_j / lam_j ^ 2) + C₂ * (q_j / lam_j ^ (4 * p))) * (t : ℝ) ^ (-2 * p) := by
  have h2p1 : 0 < 2 * p - 1 := by linarith
  let C₁ : ℝ := C_f ^ 2 * (2 : ℝ) ^ (2 * p) / 2 + 1
  let C₂ : ℝ := T_f * (auxSupNorm f) ^ 2 * (2 * p) ^ (2 * p) +
    (2 * p) ^ (2 * p) * C_f ^ 2 * T_f ^ (1 - 2 * p) / (2 * p - 1) + 1
  refine ⟨C₁, by positivity, C₂, by positivity, fun {lam_j q_j} hlam hq t ht ↦ ?_⟩
  have ht_pos : 0 < (t : ℝ) := zero_lt_one.trans_le ((le_max_left _ _).trans ht)
  have ht2Tf : 2 * T_f ≤ (t : ℝ) := (le_max_right _ _).trans ht
  have hlam_rpow : (lam_j ^ 2) ^ (2 * p) = lam_j ^ (4 * p) := by
    rw [← Real.rpow_natCast lam_j 2, ← Real.rpow_mul hlam.le]; congr 1; ring
  have hsplit := modalSarVariance_split_two (lam_j := lam_j) hq hf t hTf.le
    (show T_f ≤ (t : ℝ) / 2 by linarith) (by linarith)
  have hhead : (∫ s in (0 : ℝ)..T_f, q_j * Real.exp (-2 * lam_j ^ 2 * ((t : ℝ) - s)) * (f s) ^ 2) ≤
      (T_f * (auxSupNorm f) ^ 2 * (2 * p) ^ (2 * p)) *
        (q_j / lam_j ^ (4 * p)) * (t : ℝ) ^ (-2 * p) := by
    simpa only [hlam_rpow, neg_mul] using integral_head_modalSar_le (r := 2 * p) hlam hq
      (by linarith) hf t ht_pos hTf.le (by linarith)
  have hmid : (∫ s in T_f..((t : ℝ) / 2),
      q_j * Real.exp (-2 * lam_j ^ 2 * ((t : ℝ) - s)) * (f s) ^ 2) ≤
      ((2 * p) ^ (2 * p) * C_f ^ 2 * T_f ^ (1 - 2 * p) / (2 * p - 1)) *
        (q_j / lam_j ^ (4 * p)) * (t : ℝ) ^ (-2 * p) := by
    have hm := integral_mid_modalSar_holder_le (r := 2 * p) hlam hq (by linarith) (by linarith)
      hTf hCf hf hf_bd t ht2Tf
    rw [hlam_rpow, show (t : ℝ) ^ (-(2 * p)) = (t : ℝ) ^ (-2 * p) by rw [neg_mul]] at hm
    have hnum : (T_f ^ (1 - 2 * p) - ((t : ℝ) / 2) ^ (1 - 2 * p)) ≤ T_f ^ (1 - 2 * p) :=
      sub_le_self _ (Real.rpow_nonneg (by positivity) _)
    have hflip : ((2 * p) ^ (2 * p) * C_f ^ 2 * (q_j / lam_j ^ (4 * p)) * (t : ℝ) ^ (-2 * p)) *
          (((t : ℝ) / 2) ^ (-2 * p + 1) - T_f ^ (-2 * p + 1)) / (-2 * p + 1) =
        ((2 * p) ^ (2 * p) * C_f ^ 2 * (q_j / lam_j ^ (4 * p)) * (t : ℝ) ^ (-2 * p)) *
          (T_f ^ (1 - 2 * p) - ((t : ℝ) / 2) ^ (1 - 2 * p)) / (2 * p - 1) := by
      rw [show (-2 * p + 1 : ℝ) = -(2 * p - 1) by ring, show (1 - 2 * p : ℝ) = -(2 * p - 1) by ring,
        div_neg, ← neg_div]
      ring
    rw [hflip] at hm
    exact hm.trans ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hnum (by positivity)) h2p1.le).trans_eq (by ring))
  have htail := integral_tail_modalSar_holder_le hlam hq (by linarith) hTf hCf hf hf_bd t ht2Tf
  have hsum : modalSarVariance lam_j q_j f t ≤
      ((C_f ^ 2 * (2 : ℝ) ^ (2 * p) / 2) * (q_j / lam_j ^ 2) +
        (T_f * (auxSupNorm f) ^ 2 * (2 * p) ^ (2 * p) +
          (2 * p) ^ (2 * p) * C_f ^ 2 * T_f ^ (1 - 2 * p) / (2 * p - 1)) *
            (q_j / lam_j ^ (4 * p))) * (t : ℝ) ^ (-2 * p) := by linarith
  refine hsum.trans (mul_le_mul_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_right (by dsimp only [C₁]; linarith) (div_nonneg hq (sq_nonneg _)))
    (mul_le_mul_of_nonneg_right (by dsimp only [C₂]; linarith)
      (div_nonneg hq (Real.rpow_nonneg hlam.le _)))) (Real.rpow_nonneg ht_pos.le _))

private lemma mse_rate_of_inSourceClass_and_variance
    {Ω X Y : Type*} [MeasurableSpace Ω] {P : Measure Ω} {β : ℕ → ℝ≥0 → Ω → ℝ}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {A : X →L[ℝ] Y} {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y}
    {lam q : ℕ → ℝ} (hA : IsSingularBasis A u v lam) (hq : ∀ j, 0 ≤ q j)
    (htr : SummableInvGramTrace lam q) {x₀ x_dag : X} {y : Y} (hy : A x_dag = y)
    (hβ : IsIndepBrownianFamily β P) {f : ℝ → ℝ} (hf : IsBoundedAuxFun f)
    {φ : ℝ → ℝ} {ρ σ : ℝ} (hsrc : HasSourceCondition A x₀ x_dag φ ρ)
    (hφ : InSourceClass φ (‖A‖ ^ 2) σ) {yδ : ℝ → Y} (hyδ : ∀ δ > 0, ‖yδ δ - y‖ ≤ δ)
    {tStar : ℝ → ℝ≥0} {S : Set ℝ}
    (ht_solve : ∀ δ ∈ S, 0 < δ ∧ 0 < (tStar δ : ℝ) ∧
      (tStar δ : ℝ) ^ (-1 / 2 : ℝ) * φ (tStar δ : ℝ)⁻¹ = δ)
    (hvar : ∃ C_v > 0, ∀ δ ∈ S,
      (∑' j, modalSarVariance (lam j) (q j) f (tStar δ)) ≤ C_v * (φ (tStar δ : ℝ)⁻¹) ^ 2) :
    ∃ C > 0, ∀ δ ∈ S,
      ∫ ω, ‖(sarMildSolutionL2 A x₀ (yδ δ) hβ u lam q f (tStar δ)) ω - x_dag‖ ^ 2 ∂P ≤
        C * (φ (tStar δ : ℝ)⁻¹) ^ 2 := by
  obtain ⟨C₁, hC₁_pos, hexp_bd⟩ := InSourceClass.norm_exp_neg_smul_gramOp_le hsrc hφ
  obtain ⟨C_v, hCv_pos, hvar_bd⟩ := hvar
  refine ⟨(C₁ * ρ + vainikkoConst) ^ 2 + C_v, by positivity, fun δ hδ ↦ ?_⟩
  obtain ⟨hδ_pos, ht_pos, hθ⟩ := ht_solve δ hδ
  have hmaster := integral_norm_sarMildSolutionL2_sub_sq_le hA hq htr x₀ x_dag (yδ := yδ δ)
    hy hβ hf (tStar δ)
  rw [integral_norm_sarNoiseL2_sq hβ u hA.lam_pos hq htr hf] at hmaster
  have hbias := hexp_bd (tStar δ) ht_pos
  have hnoise_eq : Real.sqrt (tStar δ : ℝ) * δ = φ (tStar δ : ℝ)⁻¹ := by
    calc Real.sqrt (tStar δ : ℝ) * δ
        = (tStar δ : ℝ) ^ (1 / 2 : ℝ) * ((tStar δ : ℝ) ^ (-1 / 2 : ℝ) * φ (tStar δ : ℝ)⁻¹) := by
          rw [Real.sqrt_eq_rpow, hθ]
      _ = φ (tStar δ : ℝ)⁻¹ := by rw [← mul_assoc, ← Real.rpow_add ht_pos]; norm_num
  have hnoise_le : vainikkoConst * Real.sqrt (tStar δ : ℝ) * ‖yδ δ - y‖ ≤
      vainikkoConst * φ (tStar δ : ℝ)⁻¹ :=
    (mul_le_mul_of_nonneg_left (hyδ δ hδ_pos)
      (mul_nonneg vainikkoConst_pos.le (Real.sqrt_nonneg _))).trans_eq
      (by rw [mul_assoc, hnoise_eq])
  have hlin : ‖NormedSpace.exp (-(tStar δ : ℝ) • A.gramOp) (x₀ - x_dag)‖ +
      vainikkoConst * Real.sqrt (tStar δ : ℝ) * ‖yδ δ - y‖ ≤
      (C₁ * ρ + vainikkoConst) * φ (tStar δ : ℝ)⁻¹ := by linarith
  have hdet_sq : (‖NormedSpace.exp (-(tStar δ : ℝ) • A.gramOp) (x₀ - x_dag)‖ +
      vainikkoConst * Real.sqrt (tStar δ : ℝ) * ‖yδ δ - y‖) ^ 2 ≤
      (C₁ * ρ + vainikkoConst) ^ 2 * (φ (tStar δ : ℝ)⁻¹) ^ 2 :=
    (pow_le_pow_left₀ (add_nonneg (norm_nonneg _)
      (mul_nonneg (mul_nonneg vainikkoConst_pos.le (Real.sqrt_nonneg _)) (norm_nonneg _)))
      hlin 2).trans_eq (mul_pow _ _ 2)
  linarith [hvar_bd δ hδ]

/-- Repaired Theorem 2 for general `φ ∈ InSourceClass`:
if `∑' j, modalSarVariance (lam j) (q j) f t ≤ C_v * (φ t⁻¹) ^ 2` for `t ≥ 1`, then the SAR MSE
achieves `O((φ (t*(δ)⁻¹))^2)`. -/
theorem tendsto_rate_sarMildSolutionL2_of_inSourceClass_variance_rate
    {Ω X Y : Type*} [MeasurableSpace Ω] {P : Measure Ω} {β : ℕ → ℝ≥0 → Ω → ℝ}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {A : X →L[ℝ] Y} {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y}
    {lam q : ℕ → ℝ} (hA : IsSingularBasis A u v lam) (hq : ∀ j, 0 ≤ q j)
    (htr : SummableInvGramTrace lam q) {x₀ x_dag : X} {y : Y} (hy : A x_dag = y)
    (hβ : IsIndepBrownianFamily β P) {f : ℝ → ℝ} (hf : IsBoundedAuxFun f)
    {φ : ℝ → ℝ} {ρ σ : ℝ} (hsrc : HasSourceCondition A x₀ x_dag φ ρ)
    (hφ : InSourceClass φ (‖A‖ ^ 2) σ) {yδ : ℝ → Y} (hyδ : ∀ δ > 0, ‖yδ δ - y‖ ≤ δ)
    (hvar : ∃ C_v > 0, ∀ t : ℝ≥0, 1 ≤ (t : ℝ) →
      (∑' j, modalSarVariance (lam j) (q j) f t) ≤ C_v * (φ (t : ℝ)⁻¹) ^ 2)
    {tStar : ℝ → ℝ≥0} {δ₀ : ℝ}
    (ht_solve : ∀ δ ∈ Set.Ioo 0 δ₀, 1 ≤ (tStar δ : ℝ) ∧
      (tStar δ : ℝ) ^ (-1 / 2 : ℝ) * φ (tStar δ : ℝ)⁻¹ = δ) :
    ∃ C > 0, ∀ δ ∈ Set.Ioo 0 δ₀,
      ∫ ω, ‖(sarMildSolutionL2 A x₀ (yδ δ) hβ u lam q f (tStar δ)) ω - x_dag‖ ^ 2 ∂P ≤
        C * (φ (tStar δ : ℝ)⁻¹) ^ 2 := by
  obtain ⟨C_v, hCv_pos, hv⟩ := hvar
  exact mse_rate_of_inSourceClass_and_variance hA hq htr hy hβ hf hsrc hφ hyδ
    (fun δ hδ ↦ ⟨hδ.1, zero_lt_one.trans_le (ht_solve δ hδ).1, (ht_solve δ hδ).2⟩)
    ⟨C_v, hCv_pos, fun δ hδ ↦ hv (tStar δ) (ht_solve δ hδ).1⟩

/-- Core Hölder convergence rate reduction from a variance decay bound `O(t ^ (-2 * p))`
(`p > 0`). -/
lemma tendsto_rate_sarMildSolutionL2_holder_core
    {Ω X Y : Type*} [MeasurableSpace Ω] {P : Measure Ω} {β : ℕ → ℝ≥0 → Ω → ℝ}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {A : X →L[ℝ] Y} {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y}
    {lam q : ℕ → ℝ} (hA : IsSingularBasis A u v lam) (hq : ∀ j, 0 ≤ q j)
    (htr : SummableInvGramTrace lam q) {x₀ x_dag : X} {y : Y} (hy : A x_dag = y)
    (hβ : IsIndepBrownianFamily β P) {p ρ T_f : ℝ} (hp0 : 0 < p) (_hTf : 0 < T_f)
    (hsrc : HasSourceCondition A x₀ x_dag (holderIndex p) ρ)
    {f : ℝ → ℝ} (hf : IsBoundedAuxFun f) {yδ : ℝ → Y} (hyδ : ∀ δ > 0, ‖yδ δ - y‖ ≤ δ)
    (hvar : ∃ C_v > 0, ∀ t : ℝ≥0, max 1 (2 * T_f) ≤ (t : ℝ) →
      (∑' j, modalSarVariance (lam j) (q j) f t) ≤ C_v * (t : ℝ) ^ (-2 * p)) :
    let tStar : ℝ → ℝ≥0 := fun δ ↦ (δ ^ (-2 / (2 * p + 1))).toNNReal
    ∃ C > 0, ∃ δ₀ > 0, ∀ δ ∈ Set.Ioo 0 δ₀,
      ∫ ω, ‖(sarMildSolutionL2 A x₀ (yδ δ) hβ u lam q f (tStar δ)) ω - x_dag‖ ^ 2 ∂P ≤
        C * δ ^ (4 * p / (2 * p + 1)) := by
  intro tStar
  have hp_ne : 2 * p + 1 ≠ 0 := by linarith
  set M₀ : ℝ := max 1 (2 * T_f)
  set δ₀ : ℝ := M₀ ^ (-(2 * p + 1) / 2)
  have hM₀_ge1 : 1 ≤ M₀ := le_max_left _ _
  have ht_ge : ∀ δ ∈ Set.Ioo 0 δ₀, M₀ ≤ (tStar δ : ℝ) ∧
      (tStar δ : ℝ) = δ ^ (-2 / (2 * p + 1)) := fun δ hδ ↦ by
    have ht_eq : (tStar δ : ℝ) = δ ^ (-2 / (2 * p + 1)) :=
      Real.coe_toNNReal _ (Real.rpow_nonneg hδ.1.le _)
    have hδ_le : δ₀ ^ (-2 / (2 * p + 1)) ≤ δ ^ (-2 / (2 * p + 1)) :=
      Real.rpow_le_rpow_of_nonpos hδ.1 hδ.2.le
        (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by linarith))
    have hM₀_eq : δ₀ ^ (-2 / (2 * p + 1)) = M₀ := by
      dsimp only [δ₀]; rw [← Real.rpow_mul (by linarith)]
      rw [show (-(2 * p + 1) / 2) * (-2 / (2 * p + 1)) = 1 by field_simp [hp_ne], Real.rpow_one]
    exact ⟨hM₀_eq ▸ ht_eq ▸ hδ_le, ht_eq⟩
  obtain ⟨C_v, hCv_pos, hvar_pt⟩ := hvar
  have hvar_sum : ∃ C_v' > 0, ∀ δ ∈ Set.Ioo 0 δ₀,
      (∑' j, modalSarVariance (lam j) (q j) f (tStar δ)) ≤
        C_v' * (holderIndex p (tStar δ : ℝ)⁻¹) ^ 2 := by
    refine ⟨C_v, hCv_pos, fun δ hδ ↦ ?_⟩
    obtain ⟨hM, _⟩ := ht_ge δ hδ
    have ht_pos : 0 < (tStar δ : ℝ) := by linarith
    rw [holderIndex_of_pos p (inv_pos.mpr ht_pos), Real.inv_rpow ht_pos.le,
      ← Real.rpow_neg ht_pos.le, ← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le,
      show (-p : ℝ) * (2 : ℕ) = -2 * p by ring]
    exact hvar_pt (tStar δ) hM
  obtain ⟨C, hC_pos, hmse⟩ := mse_rate_of_inSourceClass_and_variance hA hq htr hy hβ hf hsrc
    (inSourceClass_holderIndex hp0 zero_lt_one _) hyδ
    (fun (δ : ℝ) (hδ : δ ∈ Set.Ioo 0 δ₀) ↦ ⟨hδ.1, by linarith [(ht_ge δ hδ).1],
      (ht_ge δ hδ).2.symm ▸ (holderIndex_theta_eq hp_ne hδ.1).2.1⟩)
    hvar_sum
  exact ⟨C, hC_pos, δ₀, Real.rpow_pos_of_pos (by linarith) _, fun δ hδ ↦
    ((ht_ge δ hδ).2.symm ▸ (holderIndex_theta_eq hp_ne hδ.1).2.2) ▸ hmse δ hδ⟩

/-- Unconditional stochastic Theorem 2 rate `O(δ ^ (4p / (2p + 1)))` for `p ∈ (0, 1 / 2)`. -/
theorem tendsto_rate_sarMildSolutionL2_holder_lt_half
    {Ω X Y : Type*} [MeasurableSpace Ω] {P : Measure Ω} {β : ℕ → ℝ≥0 → Ω → ℝ}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {A : X →L[ℝ] Y} {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y}
    {lam q : ℕ → ℝ} (hA : IsSingularBasis A u v lam) (hq : ∀ j, 0 ≤ q j)
    (htr : SummableInvGramTrace lam q) {x₀ x_dag : X} {y : Y} (hy : A x_dag = y)
    (hβ : IsIndepBrownianFamily β P) {p ρ T_f C_f : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hsrc : HasSourceCondition A x₀ x_dag (holderIndex p) ρ)
    {f : ℝ → ℝ} (hf : IsBoundedAuxFun f) (hTf : 0 < T_f) (hCf : 0 ≤ C_f)
    (hf_bd : ∀ s ≥ T_f, |f s| ≤ C_f * holderIndex p s⁻¹)
    {yδ : ℝ → Y} (hyδ : ∀ δ > 0, ‖yδ δ - y‖ ≤ δ) :
    let tStar : ℝ → ℝ≥0 := fun δ ↦ (δ ^ (-2 / (2 * p + 1))).toNNReal
    ∃ C > 0, ∃ δ₀ > 0, ∀ δ ∈ Set.Ioo 0 δ₀,
      ∫ ω, ‖(sarMildSolutionL2 A x₀ (yδ δ) hβ u lam q f (tStar δ)) ω - x_dag‖ ^ 2 ∂P ≤
        C * δ ^ (4 * p / (2 * p + 1)) := by
  obtain ⟨C_v, hCv_pos, hvar_pt⟩ := modalSarVariance_le_holder_lt_half hp0 hp1 hTf hCf hf hf_bd
  refine tendsto_rate_sarMildSolutionL2_holder_core hA hq htr hy hβ hp0 hTf hsrc hf hyδ
    ⟨C_v * invGramTrace lam q + 1, by positivity [invGramTrace_nonneg (lam := lam) hq],
      fun t ht ↦ ?_⟩
  have ht_pos : 0 < (t : ℝ) := zero_lt_one.trans_le ((le_max_left _ _).trans ht)
  have htr' := (summableInvGramTrace_iff lam q).mp htr
  have htsum : (∑' j, modalSarVariance (lam j) (q j) f t) ≤
      (C_v * (t : ℝ) ^ (-2 * p)) * invGramTrace lam q := by
    rw [invGramTrace_def, ← tsum_mul_left]
    exact Summable.tsum_le_tsum (fun j ↦ (hvar_pt (hA.lam_pos j) (hq j) t ht).trans_eq (by ring))
      (summable_modalSarVariance hA.lam_pos hq htr hf t) (htr'.mul_left _)
  have hC_ge : C_v * invGramTrace lam q ≤ C_v * invGramTrace lam q + 1 := by linarith
  exact htsum.trans ((mul_le_mul_of_nonneg_right hC_ge
    (Real.rpow_nonneg ht_pos.le _)).trans_eq' (by ring))

/-- Concrete stochastic Theorem 2 rate `O(δ ^ (4p / (2p + 1)))` on `(greenOp, greenCovOp)` for
`greenBenchX` (`0 < p < 1 / 2`). -/
theorem tendsto_rate_sarMildSolutionL2_greenBenchX_holder_lt_half
    {p T_f C_f : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    {f : ℝ → ℝ} (hf : IsBoundedAuxFun f) (hTf : 0 < T_f) (hCf : 0 ≤ C_f)
    (hf_bd : ∀ s ≥ T_f, |f s| ≤ C_f * holderIndex p s⁻¹)
    {yδ : ℝ → MeasureTheory.Lp ℝ 2 unitIccMeasure}
    (hyδ : ∀ δ > 0, ‖yδ δ - greenBenchY‖ ≤ δ) :
    let P := Measure.infinitePi fun _ : ℕ ↦ stdWienerInfinitePi
    let hβ := isIndepBrownianFamily_infinitePi_gluedWienerProcess
    let tStar : ℝ → ℝ≥0 := fun δ ↦ (δ ^ (-2 / (2 * p + 1))).toNNReal
    ∃ C > 0, ∃ δ₀ > 0, ∀ δ ∈ Set.Ioo 0 δ₀,
      ∫ ω, ‖(sarMildSolutionL2 greenOp 0 (yδ δ) hβ greenKerPerpBasis greenSingularVal
        greenCovEigenval f (tStar δ)) ω - greenBenchX‖ ^ 2 ∂P ≤
        C * δ ^ (4 * p / (2 * p + 1)) := by
  obtain ⟨v, hv⟩ := exists_cfc_holderIndex_gramOp_eq_greenBenchX ⟨hp0, by linarith⟩
  have hsrc : HasSourceCondition greenOp 0 greenBenchX (holderIndex p) ‖v‖ :=
    (hasSourceCondition_def _ _ _ _ _).mpr ⟨-v, norm_neg v ▸ le_rfl, by rw [zero_sub, hv, map_neg]⟩
  exact tendsto_rate_sarMildSolutionL2_holder_lt_half isSingularBasis_greenOp
    greenCovEigenval_nonneg
    summableInvGramTrace_greenCovEigenval greenOp_greenBenchX
    isIndepBrownianFamily_infinitePi_gluedWienerProcess hp0 hp1 hsrc hf hTf hCf hf_bd hyδ

/-- Unconditional stochastic Theorem 2 rate `O((log δ⁻¹) ^ (-2 μ))` under logarithmic source
conditions (`μ > 0`). -/
theorem tendsto_rate_sarMildSolutionL2_concaveLog
    {Ω X Y : Type*} [MeasurableSpace Ω] {P : Measure Ω} {β : ℕ → ℝ≥0 → Ω → ℝ}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {A : X →L[ℝ] Y} {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y}
    {lam q : ℕ → ℝ} (hA : IsSingularBasis A u v lam) (hq : ∀ j, 0 ≤ q j)
    (htr : SummableInvGramTrace lam q) {x₀ x_dag : X} {y : Y} (hy : A x_dag = y)
    (hβ : IsIndepBrownianFamily β P) {μ ρ T_f C_f : ℝ} (hμ : 0 < μ)
    (hsrc : HasSourceCondition A x₀ x_dag (concaveLogIndex μ) ρ)
    {f : ℝ → ℝ} (hf : IsBoundedAuxFun f) (hTf : 0 < T_f) (hCf : 0 ≤ C_f)
    (hf_bd : ∀ s ≥ T_f, |f s| ≤ C_f * concaveLogIndex μ s⁻¹)
    {yδ : ℝ → Y} (hyδ : ∀ δ > 0, ‖yδ δ - y‖ ≤ δ)
    {tStar : ℝ → ℝ≥0} {δ₁ : ℝ} (hδ₁ : 0 < δ₁)
    (ht_solve : ∀ δ ∈ Set.Ioo 0 δ₁, Real.exp (μ + 1) ≤ (tStar δ : ℝ) ∧
      (tStar δ : ℝ) ^ (-1 / 2 : ℝ) * concaveLogIndex μ (tStar δ : ℝ)⁻¹ = δ) :
    ∃ C > 0, ∃ δ₀ > 0, ∀ δ ∈ Set.Ioo 0 δ₀,
      ∫ ω, ‖(sarMildSolutionL2 A x₀ (yδ δ) hβ u lam q f (tStar δ)) ω - x_dag‖ ^ 2 ∂P ≤
        C * (Real.log δ⁻¹) ^ (-2 * μ) := by
  let Θ : ℝ → ℝ := fun t ↦ t ^ (-1 / 2 : ℝ) * concaveLogIndex μ t⁻¹
  set M₀ : ℝ := max (max 4 (Real.exp (2 * μ + 2))) (T_f ^ 2)
  have hM₀_exp : Real.exp (μ + 1) ≤ M₀ :=
    (Real.exp_le_exp.mpr (by linarith)).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hΘ_pos : 0 < Θ M₀ := mul_pos (Real.rpow_pos_of_pos (by linarith [Real.exp_pos (μ + 1)]) _)
    ((isIndexFunction_concaveLogIndex hμ).pos (inv_pos.mpr (by linarith [Real.exp_pos (μ + 1)])))
  have hΘ_anti : StrictAntiOn Θ (Set.Ici (Real.exp (μ + 1))) := fun a ha b hb hab ↦ by
    have ha_pos : 0 < a := (Real.exp_pos _).trans_le ha
    have ha_mem : a⁻¹ ∈ Set.Ioc 0 (Real.exp (-μ - 1)) :=
      ⟨inv_pos.mpr ha_pos, (inv_anti₀ (Real.exp_pos _) ha).trans_eq
        (by rw [← Real.exp_neg]; congr 1; ring)⟩
    have hb_mem : b⁻¹ ∈ Set.Ioc 0 (Real.exp (-μ - 1)) :=
      ⟨inv_pos.mpr (ha_pos.trans hab), (inv_anti₀ (Real.exp_pos _) (ha.trans hab.le)).trans_eq
        (by rw [← Real.exp_neg]; congr 1; ring)⟩
    have hlog_a : 0 < Real.log a :=
      by linarith [Real.log_le_log (Real.exp_pos _) ha, Real.log_exp (μ + 1)]
    dsimp only [Θ]
    rw [concaveLogIndex_of_mem_Ioc μ ha_mem, concaveLogIndex_of_mem_Ioc μ hb_mem]
    simp_rw [one_div, inv_inv]
    exact mul_lt_mul'' (Real.rpow_lt_rpow_of_neg ha_pos hab (by norm_num))
      (Real.rpow_lt_rpow_of_neg hlog_a (Real.log_lt_log ha_pos hab) (by linarith))
      (Real.rpow_nonneg (ha_pos.trans hab).le _)
      (Real.rpow_nonneg (Real.log_pos ((Real.one_lt_exp_iff.mpr (by linarith)).trans_le
        ((Set.mem_Ici.mp ha).trans hab.le))).le _)
  set δ₀ : ℝ := min (min δ₁ 1) (Θ M₀)
  have hδ₀_pos : 0 < δ₀ := lt_min (lt_min hδ₁ zero_lt_one) hΘ_pos
  have hM₀_le : ∀ δ ∈ Set.Ioo 0 δ₀, M₀ ≤ (tStar δ : ℝ) := fun δ hδ ↦ by
    have hδ1 : δ ∈ Set.Ioo 0 δ₁ := ⟨hδ.1, hδ.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
    have hlt : Θ (tStar δ : ℝ) < Θ M₀ := calc
      Θ (tStar δ : ℝ) = δ := (ht_solve δ hδ1).2
      _ < Θ M₀ := hδ.2.trans_le (min_le_right _ _)
    by_contra! hgt
    exact hlt.not_ge (hΘ_anti.antitoneOn (ht_solve δ hδ1).1 hM₀_exp hgt.le)
  obtain ⟨C_v, hCv_pos, hvar_pt⟩ := modalSarVariance_le_concaveLog hμ hTf hCf hf hf_bd
  have hvar_sum : ∃ C' > 0, ∀ δ ∈ Set.Ioo 0 δ₀,
      (∑' j, modalSarVariance (lam j) (q j) f (tStar δ)) ≤
        C' * (concaveLogIndex μ (tStar δ : ℝ)⁻¹) ^ 2 := by
    refine ⟨C_v * invGramTrace lam q + 1, by positivity [invGramTrace_nonneg (lam := lam) hq],
      fun δ hδ ↦ ?_⟩
    have htr' := (summableInvGramTrace_iff lam q).mp htr
    have htsum : (∑' j, modalSarVariance (lam j) (q j) f (tStar δ)) ≤
        (C_v * (concaveLogIndex μ (tStar δ : ℝ)⁻¹) ^ 2) * invGramTrace lam q := by
      rw [invGramTrace_def, ← tsum_mul_left]
      exact Summable.tsum_le_tsum (fun j ↦ (hvar_pt (hA.lam_pos j) (hq j) (tStar δ)
        (hM₀_le δ hδ)).trans_eq (by ring)) (summable_modalSarVariance hA.lam_pos hq htr hf _)
        (htr'.mul_left _)
    have hC_ge : C_v * invGramTrace lam q ≤ C_v * invGramTrace lam q + 1 := by linarith
    exact htsum.trans ((mul_le_mul_of_nonneg_right hC_ge (sq_nonneg _)).trans_eq' (by ring))
  obtain ⟨C, hC_pos, hmse⟩ := mse_rate_of_inSourceClass_and_variance hA hq htr hy hβ hf hsrc
    (inSourceClass_concaveLogIndex hμ zero_lt_one _) hyδ
    (fun (δ : ℝ) (hδ : δ ∈ Set.Ioo 0 δ₀) ↦
      have hδ1 : δ ∈ Set.Ioo 0 δ₁ :=
        ⟨hδ.1, hδ.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
      ⟨hδ.1, (Real.exp_pos _).trans_le (ht_solve δ hδ1).1, (ht_solve δ hδ1).2⟩)
    hvar_sum
  refine ⟨C * (1 / 2 + μ) ^ (2 * μ), mul_pos hC_pos (Real.rpow_pos_of_pos (by linarith) _),
    δ₀, hδ₀_pos, fun δ hδ ↦ ?_⟩
  have hδ1 : δ ∈ Set.Ioo 0 δ₁ := ⟨hδ.1, hδ.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
  exact (hmse δ hδ).trans ((mul_le_mul_of_nonneg_left (concaveLogIndex_rate_bound hμ
    (ht_solve δ hδ1).1 hδ.1 (hδ.2.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    (ht_solve δ hδ1).2) hC_pos.le).trans_eq (by ring))

/-- Repaired stochastic Theorem 2 rate `O(δ ^ (4p / (2p + 1)))` for `p > 1 / 2` under the sharp
trace condition `Summable (fun j ↦ q j / (lam j) ^ (4 * p))`. -/
theorem tendsto_rate_sarMildSolutionL2_of_holder_trace
    {Ω X Y : Type*} [MeasurableSpace Ω] {P : Measure Ω} {β : ℕ → ℝ≥0 → Ω → ℝ}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {A : X →L[ℝ] Y} {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y}
    {lam q : ℕ → ℝ} (hA : IsSingularBasis A u v lam) (hq : ∀ j, 0 ≤ q j)
    (htr : SummableInvGramTrace lam q) {p : ℝ} (hp : 1 / 2 < p)
    (htr_p : Summable (fun j ↦ q j / (lam j) ^ (4 * p)))
    {x₀ x_dag : X} {y : Y} (hy : A x_dag = y)
    (hβ : IsIndepBrownianFamily β P) {ρ T_f C_f : ℝ}
    (hsrc : HasSourceCondition A x₀ x_dag (holderIndex p) ρ)
    {f : ℝ → ℝ} (hf : IsBoundedAuxFun f) (hTf : 0 < T_f) (hCf : 0 ≤ C_f)
    (hf_bd : ∀ s ≥ T_f, |f s| ≤ C_f * holderIndex p s⁻¹)
    {yδ : ℝ → Y} (hyδ : ∀ δ > 0, ‖yδ δ - y‖ ≤ δ) :
    let tStar : ℝ → ℝ≥0 := fun δ ↦ (δ ^ (-2 / (2 * p + 1))).toNNReal
    ∃ C > 0, ∃ δ₀ > 0, ∀ δ ∈ Set.Ioo 0 δ₀,
      ∫ ω, ‖(sarMildSolutionL2 A x₀ (yδ δ) hβ u lam q f (tStar δ)) ω - x_dag‖ ^ 2 ∂P ≤
        C * δ ^ (4 * p / (2 * p + 1)) := by
  obtain ⟨C₁, hC₁_pos, C₂, hC₂_pos, hvar_pt⟩ :=
    modalSarVariance_le_holder_gt_half hp hTf hCf hf hf_bd
  let S₂ : ℝ := ∑' j, q j / (lam j) ^ (4 * p)
  have hS₂_nn : 0 ≤ S₂ :=
    tsum_nonneg fun j ↦ div_nonneg (hq j) (Real.rpow_nonneg (hA.lam_pos j).le _)
  refine tendsto_rate_sarMildSolutionL2_holder_core hA hq htr hy hβ (by linarith) hTf hsrc hf hyδ
    ⟨C₁ * invGramTrace lam q + C₂ * S₂ + 1, by positivity [invGramTrace_nonneg (lam := lam) hq],
      fun t ht ↦ ?_⟩
  have ht_pos : 0 < (t : ℝ) := zero_lt_one.trans_le ((le_max_left _ _).trans ht)
  have htr' := (summableInvGramTrace_iff lam q).mp htr
  have htsum := Summable.tsum_le_tsum (fun j ↦ hvar_pt (hA.lam_pos j) (hq j) t ht)
    (summable_modalSarVariance hA.lam_pos hq htr hf t)
    (((htr'.mul_left C₁).add (htr_p.mul_left C₂)).mul_right _)
  rw [tsum_mul_right, Summable.tsum_add (htr'.mul_left C₁) (htr_p.mul_left C₂),
    tsum_mul_left, tsum_mul_left, ← invGramTrace_def] at htsum
  exact htsum.trans (mul_le_mul_of_nonneg_right (by dsimp only [S₂]; linarith)
    (Real.rpow_nonneg ht_pos.le _))

end TheoremTwoRates
end Papers.arxiv_2201_09411
