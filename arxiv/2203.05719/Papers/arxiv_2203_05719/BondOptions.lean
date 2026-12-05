module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyong Chol O, Dae Song Choe, Gyong-Dok Rim,
   "Analytical Pricing of 2 Factor Structural PDE model for a Puttable Bond with Credit Risk",
   arXiv:2203.05719 (v1), https://arxiv.org/abs/2203.05719. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_05719.StraightBond
import Mathlib.Topology.Order.IntermediateValue

/-!
# Puttable and Callable Bonds with Credit Risk (Theorems 2 and 3)

This module formalizes Section 3 of Hyong-Chol O, Dae-Song Choe, and Gyong-Dok Rim,
*Analytical Pricing of 2 Factor Structural PDE model for a Puttable Bond with Credit Risk*
(`arXiv:2203.05719v1`):

* `optionStructuralDomain`: the solvency domain
  `Σ₁ = {(r, V, t) : 0 < t < T₁, r > 0, V > B Z(r, t; T)}` prior to the early redemption date `T₁`.
* `exists_unique_earlyRedemptionThreshold`: existence and uniqueness of the early redemption
  threshold `L > B` satisfying `R + W(L, T₁)(1 - R) = E` for `R < E < 1`.
* `bondPutOptionPrice` and `theorem2`: Theorem 2 (`(3.12)`–`(3.13)`), proving that the closed-form
  bivariate-normal formula solves the two-factor PDE `(3.1)` on `Σ₁` with absorbing default
  boundary condition `(3.2)` and terminal payoff `(3.3)`.
* `bondCallOptionPrice` and `theorem3`: Theorem 3 (`(3.15)`), proving the closed-form pricing
  formula for the embedded bond call option solving `(3.1)`–`(3.2)` with terminal payoff `(3.14)`.
* `puttableBondPrice` and `callableBondPrice`: the puttable and callable bond values on `[0, T₁]`
  from Remarks 4 and 6, together with bounds relative to the straight defaultable bond.

## Source correspondence

* Assumptions 8–9, equations `(3.1)`–`(3.13)`, Theorem 2, and Remark 4
  (`main.tex`, lines 237–331): `optionStructuralDomain`,
  `exists_unique_earlyRedemptionThreshold`, `bondPutOptionPrice`, `theorem2`, `puttableBondPrice`.
* Assumption 10, equations `(3.14)`–`(3.15)`, Theorem 3, and Remark 6
  (`main.tex`, lines 333–359): `bondCallOptionPrice`, `theorem3`, `callableBondPrice`.

## Formalization notes

* Uses the corrected numeraire variance `numeraireVolSq` (`+ 2 ρ s_r B̄(t, T) s_V`) in place of the
  unadjusted sign in equation `(2.13)`; see `Papers.«arxiv-2203.05719».ErrataCounterexample` and
  `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2203_05719

open MeasureTheory ProbabilityTheory Real Set Filter Topology TauCeti.Probability

/-- Solvency domain `Σ₁ = {(r, V, t) : 0 < t < T₁, r > 0, V > B Z(r, t; T)}` prior to early
redemption date `T₁` from equations `(3.1)`–`(3.2)` of `arXiv:2203.05719v1`. -/
def optionStructuralDomain (θ μ s_r B T₁ T : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p : ℝ × ℝ × ℝ | 0 < p.2.2 ∧ p.2.2 < T₁ ∧ 0 < p.1 ∧
    B * vasicekBondPrice θ μ s_r p.1 p.2.2 T < p.2.1}

/-- Membership characterization for `optionStructuralDomain`. -/
@[simp]
theorem mem_optionStructuralDomain_iff {θ μ s_r B T₁ T r V t : ℝ} :
    (r, V, t) ∈ optionStructuralDomain θ μ s_r B T₁ T ↔
      0 < t ∧ t < T₁ ∧ 0 < r ∧ B * vasicekBondPrice θ μ s_r r t T < V :=
  Iff.rfl

private lemma differentiableAt_deriv_of_contDiffAt_two_bo {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) : DifferentiableAt ℝ (deriv f) x := by
  have hf1 : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (m := 1) (by norm_num)
  have hclm : ContDiffAt ℝ 1 (fun L : ℝ →L[ℝ] ℝ ↦ L 1) (fderiv ℝ f x) :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt
  exact (hclm.comp x hf1).differentiableAt (by norm_num)

private lemma measurable_stdNormCDF : Measurable stdNormCDF :=
  (Differentiable.continuous fun x ↦ (hasDerivAt_stdNormCDF x).differentiableAt).measurable

private lemma measurable_putBarrierPayoff (B L E R τ₂ : ℝ) :
    Measurable (putBarrierPayoff B L E R τ₂) := by
  have heq : putBarrierPayoff B L E R τ₂ =
      (Ioo B L).indicator fun w ↦ E - R - (1 - R) *
        (stdNormCDF (normDist (w / B) τ₂) - (w / B) * stdNormCDF (normDist (B / w) τ₂)) := by
    ext w; exact putBarrierPayoff_def B L E R τ₂ w
  rw [heq]
  refine Measurable.indicator ?_ measurableSet_Ioo
  have h1 : Measurable (fun w : ℝ ↦ stdNormCDF (normDist (w / B) τ₂)) :=
    measurable_stdNormCDF.comp (by simp only [normDist_def]; fun_prop)
  have h2 : Measurable (fun w : ℝ ↦ stdNormCDF (normDist (B / w) τ₂)) :=
    measurable_stdNormCDF.comp (by simp only [normDist_def]; fun_prop)
  fun_prop

private lemma abs_putBarrierPayoff_le {B L E R τ₂ y : ℝ} (hB : 0 < B) (hBL : B < L) (hy : 0 < y) :
    |putBarrierPayoff B L E R τ₂ y| ≤ |E - R| + |1 - R| * (1 + L / B) := by
  simp only [putBarrierPayoff_def]
  by_cases hy_mem : y ∈ Ioo B L
  · rw [indicator_of_mem hy_mem]
    have h1 := stdNormCDF_pos (normDist (y / B) τ₂)
    have h2 := stdNormCDF_lt_one (normDist (y / B) τ₂)
    have h3 := stdNormCDF_pos (normDist (B / y) τ₂)
    have h4 := stdNormCDF_lt_one (normDist (B / y) τ₂)
    have hyB_pos : 0 < y / B := div_pos hy hB
    have hyL_le : y / B ≤ L / B := div_le_div_of_nonneg_right hy_mem.2.le hB.le
    have hdiff_abs : |stdNormCDF (normDist (y / B) τ₂) -
        (y / B) * stdNormCDF (normDist (B / y) τ₂)| ≤ 1 + L / B := by
      rw [abs_le]
      constructor <;> nlinarith
    calc |E - R - (1 - R) * (stdNormCDF (normDist (y / B) τ₂) -
            (y / B) * stdNormCDF (normDist (B / y) τ₂))|
        ≤ |E - R| + |(1 - R) * (stdNormCDF (normDist (y / B) τ₂) -
            (y / B) * stdNormCDF (normDist (B / y) τ₂))| := abs_sub _ _
      _ = |E - R| + |1 - R| * |stdNormCDF (normDist (y / B) τ₂) -
            (y / B) * stdNormCDF (normDist (B / y) τ₂)| := by rw [abs_mul]
      _ ≤ |E - R| + |1 - R| * (1 + L / B) := by gcongr
  · rw [indicator_of_notMem hy_mem, abs_zero]
    have : 0 ≤ L / B := div_nonneg (hB.trans hBL).le hB.le
    positivity

private lemma measurable_callBarrierPayoff (L B E R τ₂ : ℝ) :
    Measurable (callBarrierPayoff L B E R τ₂) := by
  have heq : callBarrierPayoff L B E R τ₂ =
      (Ioi L).indicator fun w ↦ R - E + (1 - R) *
        (stdNormCDF (normDist (w / B) τ₂) - (w / B) * stdNormCDF (normDist (B / w) τ₂)) := by
    ext w; exact callBarrierPayoff_def L B E R τ₂ w
  rw [heq]
  refine Measurable.indicator ?_ measurableSet_Ioi
  have h1 : Measurable (fun w : ℝ ↦ stdNormCDF (normDist (w / B) τ₂)) :=
    measurable_stdNormCDF.comp (by simp only [normDist_def]; fun_prop)
  have h2 : Measurable (fun w : ℝ ↦ stdNormCDF (normDist (B / w) τ₂)) :=
    measurable_stdNormCDF.comp (by simp only [normDist_def]; fun_prop)
  fun_prop

private lemma abs_callBarrierPayoff_le {θ s_r s_V ρ B L E R T₁ T y : ℝ}
    (hB : 0 < B) (hBL : B < L) (hT : T₁ < T) (hρ : |ρ| < 1) (hsV : s_V ≠ 0) (hy : 0 < y) :
    |callBarrierPayoff L B E R (integratedVar θ s_r s_V ρ T₁ T T) y| ≤
      |R - E| + |1 - R| * (1 + B / L) := by
  let τ₂ := integratedVar θ s_r s_V ρ T₁ T T
  have hLpos : 0 < L := hB.trans hBL
  simp only [callBarrierPayoff_def]
  by_cases hy_mem : y ∈ Ioi L
  · rw [indicator_of_mem hy_mem]
    have h1 := stdNormCDF_pos (normDist (y / B) τ₂)
    have h2 := stdNormCDF_lt_one (normDist (y / B) τ₂)
    have h3 := stdNormCDF_pos (normDist (B / y) τ₂)
    have hyB_pos : 0 < y / B := div_pos hy hB
    have hsimple : (y / B) * stdNormCDF (normDist (B / y) τ₂) ≤ 1 := by
      have hW_pos := survivalProb_pos (θ := θ) (s_r := s_r) (s_V := s_V) (ρ := ρ)
        (T := T) (t := T₁) hB (hBL.trans hy_mem) hT hρ hsV
      rw [survivalProb_def] at hW_pos
      dsimp only at hW_pos
      linarith
    have hdiff_abs : |stdNormCDF (normDist (y / B) τ₂) -
        (y / B) * stdNormCDF (normDist (B / y) τ₂)| ≤ 1 + B / L := by
      rw [abs_le]
      have hBy_nonneg : 0 ≤ B / L := div_nonneg hB.le hLpos.le
      constructor <;> nlinarith
    calc |R - E + (1 - R) * (stdNormCDF (normDist (y / B) τ₂) -
            (y / B) * stdNormCDF (normDist (B / y) τ₂))|
        ≤ |R - E| + |(1 - R) * (stdNormCDF (normDist (y / B) τ₂) -
            (y / B) * stdNormCDF (normDist (B / y) τ₂))| := abs_add_le _ _
      _ = |R - E| + |1 - R| * |stdNormCDF (normDist (y / B) τ₂) -
            (y / B) * stdNormCDF (normDist (B / y) τ₂)| := by rw [abs_mul]
      _ ≤ |R - E| + |1 - R| * (1 + B / L) := by gcongr
  · rw [indicator_of_notMem hy_mem, abs_zero]
    have : 0 ≤ B / L := div_nonneg hB.le hLpos.le
    positivity

private lemma tendsto_integratedVar_left_nhdsLT {θ s_r s_V ρ T₁ T : ℝ}
    (hρ : |ρ| < 1) (hsV : s_V ≠ 0) :
    Tendsto (fun t : ℝ ↦ integratedVar θ s_r s_V ρ t T₁ T) (𝓝[<] T₁) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hcont_int : Continuous (fun t ↦ integratedVar θ s_r s_V ρ t T₁ T) := by
      simp only [integratedVar_def]
      have hprim := intervalIntegral.continuous_primitive (μ := volume)
        (fun a b ↦ (continuous_numeraireVolSq θ s_r s_V ρ T).intervalIntegrable a b) T₁
      exact hprim.neg.congr fun t ↦ (intervalIntegral.integral_symm T₁ t).symm
    have h0 : integratedVar θ s_r s_V ρ T₁ T₁ T = 0 := integratedVar_self θ s_r s_V ρ T₁ T
    rw [← h0]
    exact hcont_int.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact integratedVar_pos_of_asset_vol_ne_zero ht hρ hsV

/-! ### 1. Early Redemption Boundary `L > B` -/

/-- **Existence and uniqueness of the early redemption threshold `L > B`** (Section 3.1,
`main.tex` lines 262–266): for `R < E < 1`, there exists a unique constant `L > B` such that
`R + W(L, T₁)(1 - R) = E`. -/
theorem exists_unique_earlyRedemptionThreshold {θ s_r s_V ρ B R E T₁ T : ℝ}
    (hB : 0 < B) (hRE : R < E) (hE1 : E < 1) (hT : T₁ < T) (hρ : |ρ| < 1) (hsV : s_V ≠ 0) :
    ∃! L : ℝ, B < L ∧ R + survivalProb θ s_r s_V ρ B T L T₁ * (1 - R) = E := by
  have h1R : 0 < 1 - R := by linarith
  let f : ℝ → ℝ := fun x ↦ R + survivalProb θ s_r s_V ρ B T x T₁ * (1 - R)
  have hf_mono : StrictMonoOn f (Ici B) := by
    intro x₁ hx₁ x₂ hx₂ hlt
    have hW := strictMonoOn_survivalProb (θ := θ) (s_r := s_r) (s_V := s_V) (ρ := ρ)
      (T := T) (t := T₁) hB hT hρ hsV hx₁ hx₂ hlt
    dsimp [f]
    nlinarith
  have hf_cont : ContinuousOn f (Ici B) := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le hB hx
    have hW_cont : ContinuousAt (fun y ↦ survivalProb θ s_r s_V ρ B T y T₁) x :=
      (hasDerivAt_survivalProb_x hB hx0 hT hρ hsV).continuousAt
    exact (continuousAt_const.add (hW_cont.mul continuousAt_const)).continuousWithinAt
  have hf_lim : Tendsto f atTop (𝓝 1) := by
    have hW_lim := tendsto_survivalProb_atTop (θ := θ) (s_r := s_r) (s_V := s_V) (ρ := ρ)
      (T := T) (t := T₁) hB hT hρ hsV
    have h1 : Tendsto (fun x ↦ R + survivalProb θ s_r s_V ρ B T x T₁ * (1 - R))
        atTop (𝓝 (R + 1 * (1 - R))) :=
      tendsto_const_nhds.add (hW_lim.mul_const (1 - R))
    have hval : R + 1 * (1 - R) = 1 := by ring
    rwa [hval] at h1
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (hf_lim.eventually (Ioi_mem_nhds hE1))
  let M : ℝ := max (B + 1) M₀
  have hBM : B ≤ M := by linarith [le_max_left (B + 1) M₀]
  have hEM : E ≤ f M := (hM₀ M (le_max_right (B + 1) M₀)).le
  have hfB : f B = R := by
    dsimp [f]
    rw [survivalProb_barrier θ s_r s_V ρ hB.ne' T T₁]
    ring
  have hmem : E ∈ Icc (f B) (f M) := ⟨by linarith, hEM⟩
  obtain ⟨L, hL_mem, hLE⟩ := intermediate_value_Icc hBM (hf_cont.mono (Icc_subset_Ici_self)) hmem
  have hBL : B < L := by
    rcases eq_or_lt_of_le hL_mem.1 with rfl | hlt
    · linarith
    · exact hlt
  refine ⟨L, ⟨hBL, hLE⟩, ?_⟩
  rintro L' ⟨hBL', hLE'⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [hf_mono hBL'.le hBL.le hlt]
  · linarith [hf_mono hBL.le hBL'.le hgt]

/-- Comparison of straight bond price against `E * Z(r, T₁; T)` below the early redemption
threshold `L` (Section 3.1, `main.tex` line 264). -/
theorem straightBondPrice_lt_exercise_iff {θ μ s_r s_V ρ B L E R r V T₁ T : ℝ}
    (hB : 0 < B) (hBL : B < L) (hR1 : R < 1) (hT : T₁ < T) (hρ : |ρ| < 1) (hsV : s_V ≠ 0)
    (hL : R + survivalProb θ s_r s_V ρ B T L T₁ * (1 - R) = E)
    (hBV : B * vasicekBondPrice θ μ s_r r T₁ T < V) :
    straightBondPrice θ μ s_r s_V ρ B R r V T₁ T < E * vasicekBondPrice θ μ s_r r T₁ T ↔
      V < L * vasicekBondPrice θ μ s_r r T₁ T := by
  let Z := vasicekBondPrice θ μ s_r r T₁ T
  have hZ : 0 < Z := vasicekBondPrice_pos θ μ s_r r T₁ T
  have h1R : 0 < 1 - R := sub_pos.mpr hR1
  have hxB : B ≤ V / Z := (le_div_iff₀ hZ).mpr hBV.le
  have hLB : B ≤ L := hBL.le
  have hmono := strictMonoOn_survivalProb (θ := θ) (s_r := s_r) (s_V := s_V) (ρ := ρ)
    (T := T) (t := T₁) hB hT hρ hsV
  rw [straightBondPrice_def]
  dsimp only
  change (R + survivalProb θ s_r s_V ρ B T (V / Z) T₁ * (1 - R)) * Z < E * Z ↔ V < L * Z
  rw [mul_lt_mul_iff_left₀ hZ, ← hL, add_lt_add_iff_left, mul_lt_mul_iff_left₀ h1R,
    ← div_lt_iff₀ hZ]
  exact ⟨fun hW ↦ by
      by_contra hge
      rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hgt
      · rw [heq] at hW; exact lt_irrefl _ hW
      · exact lt_irrefl _ (hW.trans (hmono hLB hxB hgt)),
    fun hxL ↦ hmono hxB hLB hxL⟩

/-- Terminal put option payoff identity `(3.3)` at `t = T₁` for `V > B * Z(r, T₁; T)`:
`(E Z(r, T₁; T) - C(r, V, T₁))⁺ = Z(r, T₁; T) * putBarrierPayoff B L E R τ₂ (V / Z(r, T₁; T))`. -/
theorem bondPutOption_terminal_eq {θ μ s_r s_V ρ B L E R r V T₁ T : ℝ}
    (hB : 0 < B) (hBL : B < L) (hR1 : R < 1) (hT : T₁ < T) (hρ : |ρ| < 1) (hsV : s_V ≠ 0)
    (hL : R + survivalProb θ s_r s_V ρ B T L T₁ * (1 - R) = E)
    (hBV : B * vasicekBondPrice θ μ s_r r T₁ T < V) :
    max (E * vasicekBondPrice θ μ s_r r T₁ T -
        straightBondPrice θ μ s_r s_V ρ B R r V T₁ T) 0 =
      vasicekBondPrice θ μ s_r r T₁ T *
        putBarrierPayoff B L E R (integratedVar θ s_r s_V ρ T₁ T T)
          (V / vasicekBondPrice θ μ s_r r T₁ T) := by
  let Z := vasicekBondPrice θ μ s_r r T₁ T
  have hZ : 0 < Z := vasicekBondPrice_pos θ μ s_r r T₁ T
  have hxB : B < V / Z := (lt_div_iff₀ hZ).mpr hBV
  by_cases hVL : V < L * Z
  · have hxL : V / Z < L := (div_lt_iff₀ hZ).mpr hVL
    have hC_lt : straightBondPrice θ μ s_r s_V ρ B R r V T₁ T < E * Z :=
      (straightBondPrice_lt_exercise_iff hB hBL hR1 hT hρ hsV hL hBV).mpr hVL
    rw [max_eq_left (sub_nonneg.mpr hC_lt.le), putBarrierPayoff_def,
      indicator_of_mem (⟨hxB, hxL⟩ : V / Z ∈ Ioo B L), straightBondPrice_def]
    dsimp only
    rw [survivalProb_def]
    dsimp only [Z]
    ring
  · have hC_ge : E * Z ≤ straightBondPrice θ μ s_r s_V ρ B R r V T₁ T :=
      not_lt.mp fun hlt ↦
        hVL ((straightBondPrice_lt_exercise_iff hB hBL hR1 hT hρ hsV hL hBV).mp hlt)
    have hnot : V / Z ∉ Ioo B L := fun hmem ↦ hVL ((div_lt_iff₀ hZ).mp hmem.2)
    rw [max_eq_right (sub_nonpos.mpr hC_ge), putBarrierPayoff_def, indicator_of_notMem hnot,
      mul_zero]

/-- Terminal call option payoff identity `(3.14)` at `t = T₁` for `V > B * Z(r, T₁; T)`:
`(C(r, V, T₁) - E Z(r, T₁; T))⁺ = Z(r, T₁; T) * callBarrierPayoff L B E R τ₂ (V / Z(r, T₁; T))`. -/
theorem bondCallOption_terminal_eq {θ μ s_r s_V ρ B L E R r V T₁ T : ℝ}
    (hB : 0 < B) (hBL : B < L) (hR1 : R < 1) (hT : T₁ < T) (hρ : |ρ| < 1) (hsV : s_V ≠ 0)
    (hL : R + survivalProb θ s_r s_V ρ B T L T₁ * (1 - R) = E)
    (hBV : B * vasicekBondPrice θ μ s_r r T₁ T < V) :
    max (straightBondPrice θ μ s_r s_V ρ B R r V T₁ T -
        E * vasicekBondPrice θ μ s_r r T₁ T) 0 =
      vasicekBondPrice θ μ s_r r T₁ T *
        callBarrierPayoff L B E R (integratedVar θ s_r s_V ρ T₁ T T)
          (V / vasicekBondPrice θ μ s_r r T₁ T) := by
  let Z := vasicekBondPrice θ μ s_r r T₁ T
  have hZ : 0 < Z := vasicekBondPrice_pos θ μ s_r r T₁ T
  by_cases hLV : L * Z < V
  · have hxL : L < V / Z := (lt_div_iff₀ hZ).mpr hLV
    have hC_ge : E * Z ≤ straightBondPrice θ μ s_r s_V ρ B R r V T₁ T :=
      not_lt.mp fun hlt ↦
        not_lt.mpr hLV.le ((straightBondPrice_lt_exercise_iff hB hBL hR1 hT hρ hsV hL hBV).mp hlt)
    rw [max_eq_left (sub_nonneg.mpr hC_ge), callBarrierPayoff_def,
      indicator_of_mem (hxL : V / Z ∈ Ioi L), straightBondPrice_def]
    dsimp only
    rw [survivalProb_def]
    dsimp only [Z]
    ring
  · have hnot : V / Z ∉ Ioi L := fun hxL ↦ hLV ((lt_div_iff₀ hZ).mp hxL)
    have hC_le : straightBondPrice θ μ s_r s_V ρ B R r V T₁ T ≤ E * Z := by
      rcases eq_or_lt_of_le (not_lt.mp hLV) with heq | hlt
      · rw [heq, straightBondPrice_def]
        dsimp only [Z]
        rw [mul_div_cancel_right₀ L hZ.ne', hL]
      · exact ((straightBondPrice_lt_exercise_iff hB hBL hR1 hT hρ hsV hL hBV).mpr hlt).le
    rw [max_eq_right (sub_nonpos.mpr hC_le), callBarrierPayoff_def, indicator_of_notMem hnot,
      mul_zero]

/-! ### 2. Bond Put Option Formula and Theorem 2 -/

/-- Closed-form bond put option price `P(r, V, t)` from equations `(3.12)`–`(3.13)` of
`arXiv:2203.05719v1`. -/
noncomputable def bondPutOptionPrice (θ μ s_r s_V ρ B L E R r V t T₁ T : ℝ) : ℝ :=
  let Z := vasicekBondPrice θ μ s_r r t T
  let τ₁ := integratedVar θ s_r s_V ρ t T₁ T
  let τ := integratedVar θ s_r s_V ρ t T T
  let δ := √(τ₁ / τ)
  let a := normDist (V / (B * Z)) τ
  let aTilde := normDist (B * Z / V) τ
  let b₁ := normDist (V / (B * Z)) τ₁
  let b₂ := normDist (V / (L * Z)) τ₁
  let bTilde₁ := normDist (B * Z / V) τ₁
  let bTilde₂ := normDist (B ^ 2 * Z / (L * V)) τ₁
  let b₃ := normDist (L * V / (B ^ 2 * Z)) τ₁
  let bTilde₃ := normDist (L * Z / V) τ₁
  Z * ((E - R) * (stdNormCDF b₁ - stdNormCDF b₂) -
      (1 - R) * (bivariateNormCDF a b₁ δ - bivariateNormCDF a b₂ δ +
        bivariateNormCDF a (-b₁) (-δ) - bivariateNormCDF a (-b₃) (-δ))) +
    (V / B) * (-(E - R) * (stdNormCDF bTilde₁ - stdNormCDF bTilde₂) +
      (1 - R) * (bivariateNormCDF aTilde bTilde₁ δ - bivariateNormCDF aTilde bTilde₂ δ +
        bivariateNormCDF aTilde (-bTilde₁) (-δ) - bivariateNormCDF aTilde (-bTilde₃) (-δ)))

/-- Definitional equation for `bondPutOptionPrice`. -/
theorem bondPutOptionPrice_def (θ μ s_r s_V ρ B L E R r V t T₁ T : ℝ) :
    bondPutOptionPrice θ μ s_r s_V ρ B L E R r V t T₁ T =
      let Z := vasicekBondPrice θ μ s_r r t T
      let τ₁ := integratedVar θ s_r s_V ρ t T₁ T
      let τ := integratedVar θ s_r s_V ρ t T T
      let δ := √(τ₁ / τ)
      let a := normDist (V / (B * Z)) τ
      let aTilde := normDist (B * Z / V) τ
      let b₁ := normDist (V / (B * Z)) τ₁
      let b₂ := normDist (V / (L * Z)) τ₁
      let bTilde₁ := normDist (B * Z / V) τ₁
      let bTilde₂ := normDist (B ^ 2 * Z / (L * V)) τ₁
      let b₃ := normDist (L * V / (B ^ 2 * Z)) τ₁
      let bTilde₃ := normDist (L * Z / V) τ₁
      Z * ((E - R) * (stdNormCDF b₁ - stdNormCDF b₂) -
          (1 - R) * (bivariateNormCDF a b₁ δ - bivariateNormCDF a b₂ δ +
            bivariateNormCDF a (-b₁) (-δ) - bivariateNormCDF a (-b₃) (-δ))) +
        (V / B) * (-(E - R) * (stdNormCDF bTilde₁ - stdNormCDF bTilde₂) +
          (1 - R) * (bivariateNormCDF aTilde bTilde₁ δ - bivariateNormCDF aTilde bTilde₂ δ +
            bivariateNormCDF aTilde (-bTilde₁) (-δ) - bivariateNormCDF aTilde (-bTilde₃) (-δ))) :=
  rfl

/-- Equivalence between `bondPutOptionPrice` `(3.12)` and the numeraire-scaled reflected
lognormal expectation of `putBarrierPayoff`. -/
theorem bondPutOptionPrice_eq_reflectedLognormalExpectation {θ μ s_r s_V ρ B L E R r V t T₁ T : ℝ}
    (hB : 0 < B) (hBL : B < L) (hV : 0 < V) (ht₁ : t < T₁) (hT : T₁ < T)
    (hρ : |ρ| < 1) (hsV : s_V ≠ 0) :
    bondPutOptionPrice θ μ s_r s_V ρ B L E R r V t T₁ T =
      vasicekBondPrice θ μ s_r r t T *
        reflectedLognormalExpectation
          (putBarrierPayoff B L E R (integratedVar θ s_r s_V ρ T₁ T T)) B
          (V / vasicekBondPrice θ μ s_r r t T) (integratedVar θ s_r s_V ρ t T₁ T) := by
  have hZ : 0 < vasicekBondPrice θ μ s_r r t T := vasicekBondPrice_pos θ μ s_r r t T
  have hx : 0 < V / vasicekBondPrice θ μ s_r r t T := div_pos hV hZ
  have hτ₁ : 0 < integratedVar θ s_r s_V ρ t T₁ T :=
    integratedVar_pos_of_asset_vol_ne_zero ht₁ hρ hsV
  have hτ₂ : 0 < integratedVar θ s_r s_V ρ T₁ T T :=
    integratedVar_pos_of_asset_vol_ne_zero hT hρ hsV
  have hτ_sum : integratedVar θ s_r s_V ρ t T₁ T + integratedVar θ s_r s_V ρ T₁ T T =
      integratedVar θ s_r s_V ρ t T T :=
    integratedVar_add θ s_r s_V ρ t T₁ T T
  rw [reflectedLognormalExpectation_putBarrierPayoff hB hBL hx hτ₁ hτ₂, hτ_sum,
    bondPutOptionPrice_def]
  set Z := vasicekBondPrice θ μ s_r r t T
  have h1 : V / Z / B = V / (B * Z) := by field_simp [hB.ne', hZ.ne']
  have h2 : B / (V / Z) = B * Z / V := by field_simp [hV.ne', hZ.ne']
  have h3 : V / Z / L = V / (L * Z) := by field_simp [(hB.trans hBL).ne', hZ.ne']
  have h4 : B ^ 2 / (L * (V / Z)) = B ^ 2 * Z / (L * V) := by
    field_simp [(hB.trans hBL).ne', hV.ne', hZ.ne']
  have h5 : L * (V / Z) / B ^ 2 = L * V / (B ^ 2 * Z) := by field_simp [hB.ne', hZ.ne']
  have h6 : L / (V / Z) = L * Z / V := by field_simp [hV.ne', hZ.ne']
  rw [h1, h2, h3, h4, h5, h6]
  field_simp [hB.ne', hZ.ne']
  ring

/-- Absorbing default boundary condition `(3.2)`: `P(r, B Z(r, t; T), t) = 0`. -/
theorem bondPutOptionPrice_barrier {θ μ s_r s_V ρ B L E R r t T₁ T : ℝ}
    (hB : 0 < B) (hBL : B < L) (ht₁ : t < T₁) (hT : T₁ < T) (hρ : |ρ| < 1) (hsV : s_V ≠ 0) :
    bondPutOptionPrice θ μ s_r s_V ρ B L E R r (B * vasicekBondPrice θ μ s_r r t T) t T₁ T = 0 := by
  have hZ := vasicekBondPrice_pos θ μ s_r r t T
  rw [bondPutOptionPrice_eq_reflectedLognormalExpectation hB hBL (mul_pos hB hZ) ht₁ hT hρ hsV]
  have hdiv : B * vasicekBondPrice θ μ s_r r t T / vasicekBondPrice θ μ s_r r t T = B := by
    field_simp [hZ.ne']
  rw [hdiv, reflectedLognormalExpectation_barrier _ hB.ne', mul_zero]

/-- Terminal convergence `(3.2)`/`(3.3)` of `bondPutOptionPrice` as `(V', t') → (V, T₁⁻)` for
`V > B Z(r, T₁; T)` and `V ≠ L Z(r, T₁; T)`. -/
theorem tendsto_bondPutOptionPrice_terminal {θ μ s_r s_V ρ B L E R r V T₁ T : ℝ}
    (hB : 0 < B) (hBL : B < L) (hR1 : R < 1) (hT : T₁ < T) (hρ : |ρ| < 1) (hsV : s_V ≠ 0)
    (hL : R + survivalProb θ s_r s_V ρ B T L T₁ * (1 - R) = E)
    (hBV : B * vasicekBondPrice θ μ s_r r T₁ T < V)
    (hLV : V ≠ L * vasicekBondPrice θ μ s_r r T₁ T) :
    Tendsto (fun p : ℝ × ℝ ↦ bondPutOptionPrice θ μ s_r s_V ρ B L E R r p.1 p.2 T₁ T)
      (𝓝 V ×ˢ 𝓝[<] T₁)
      (𝓝 (max (E * vasicekBondPrice θ μ s_r r T₁ T -
        straightBondPrice θ μ s_r s_V ρ B R r V T₁ T) 0)) := by
  let τ₂ := integratedVar θ s_r s_V ρ T₁ T T
  let ψ : ℝ → ℝ := putBarrierPayoff B L E R τ₂
  let Z₁ := vasicekBondPrice θ μ s_r r T₁ T
  have hZ₁ : 0 < Z₁ := vasicekBondPrice_pos θ μ s_r r T₁ T
  have hxB : B < V / Z₁ := (lt_div_iff₀ hZ₁).mpr hBV
  have hxL : V / Z₁ ≠ L := fun heq ↦ hLV ((div_eq_iff hZ₁.ne').mp heq)
  have hsupp : ∀ y ∈ Ioc 0 B, ψ y = 0 := fun y hy ↦ by
    simp [ψ, putBarrierPayoff_def, not_lt.mpr hy.2]
  have hcont : ContinuousAt ψ (V / Z₁) := by
    rcases lt_or_gt_of_ne hxL with hlt | hgt
    · have hev : ψ =ᶠ[𝓝 (V / Z₁)] fun w ↦
          E - R - (1 - R) * (stdNormCDF (normDist (w / B) τ₂) -
            (w / B) * stdNormCDF (normDist (B / w) τ₂)) := by
        filter_upwards [Ioo_mem_nhds hxB hlt] with w hw
        simp [ψ, putBarrierPayoff_def, hw]
      refine ContinuousAt.congr ?_ hev.symm
      have hw0 : 0 < V / Z₁ := hB.trans hxB
      have hτ₂ : 0 < τ₂ := integratedVar_pos_of_asset_vol_ne_zero hT hρ hsV
      have hN1 : ContinuousAt (fun w ↦ stdNormCDF (normDist (w / B) τ₂)) (V / Z₁) :=
        (hasDerivAt_stdNormCDF _).continuousAt.comp
          ((((continuousAt_id.div_const B).log (div_pos hw0 hB).ne').sub
            continuousAt_const).div_const (√τ₂))
      have hN2 : ContinuousAt (fun w ↦ stdNormCDF (normDist (B / w) τ₂)) (V / Z₁) :=
        (hasDerivAt_stdNormCDF _).continuousAt.comp
          ((((continuousAt_const.div continuousAt_id hw0.ne').log
            (div_pos hB hw0).ne').sub continuousAt_const).div_const (√τ₂))
      exact continuousAt_const.sub (continuousAt_const.mul (hN1.sub
        ((continuousAt_id.div_const B).mul hN2)))
    · have hev : ψ =ᶠ[𝓝 (V / Z₁)] 0 := by
        filter_upwards [Ioi_mem_nhds hgt] with w hw
        have hnot : w ∉ Ioo B L := fun hm ↦ lt_asymm hw hm.2
        simp [ψ, putBarrierPayoff_def, hnot]
      exact continuousAt_const.congr hev.symm
  have hZ_cont : Continuous (fun t ↦ vasicekBondPrice θ μ s_r r t T) :=
    (contDiff_vasicekBondPrice_time θ μ s_r r T (n := 0)).continuous
  have hZ_lim : Tendsto (fun t ↦ vasicekBondPrice θ μ s_r r t T) (𝓝[<] T₁) (𝓝 Z₁) :=
    hZ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hdiv_lim : Tendsto (fun p : ℝ × ℝ ↦ p.1 / vasicekBondPrice θ μ s_r r p.2 T)
      (𝓝 V ×ˢ 𝓝[<] T₁) (𝓝 (V / Z₁)) :=
    tendsto_fst.div (hZ_lim.comp tendsto_snd) hZ₁.ne'
  have hlim0 := (tendsto_reflectedLognormalExpectation_zero (measurable_putBarrierPayoff B L E R τ₂)
    (fun _ hy ↦ abs_putBarrierPayoff_le hB hBL hy) hsupp hcont hB hxB).comp
    (Tendsto.prodMk hdiv_lim
      ((tendsto_integratedVar_left_nhdsLT (θ := θ) (s_r := s_r) (T := T) hρ hsV).comp tendsto_snd))
  have htot := (hZ_lim.comp tendsto_snd).mul hlim0
  rw [← bondPutOption_terminal_eq hB hBL hR1 hT hρ hsV hL hBV] at htot
  refine htot.congr' ?_
  filter_upwards [prod_mem_prod (Ioi_mem_nhds (lt_trans (mul_pos hB hZ₁) hBV))
    self_mem_nhdsWithin] with p hp
  exact (bondPutOptionPrice_eq_reflectedLognormalExpectation hB hBL hp.1 hp.2 hT hρ hsV).symm

/-- Numeraire-scaled reflected lognormal expectations solve the two-factor structural PDE `(3.1)`
for any measurable payoff bounded on `(0, ∞)`. -/
private theorem reflectedLognormalExpectation_numeraire_pde
    {θ μ s_r s_V ρ B r V t T₁ T M : ℝ} {ψ : ℝ → ℝ}
    (hθ : θ ≠ 0) (hB : 0 < B) (hV : 0 < V) (ht₁ : t < T₁) (hρ : |ρ| < 1) (hsV : s_V ≠ 0)
    (hmeas : Measurable ψ) (hbdd : ∀ y > 0, |ψ y| ≤ M) :
    twoFactorBondPDE θ μ s_r s_V ρ
      (fun r' V' t' ↦ vasicekBondPrice θ μ s_r r' t' T *
        reflectedLognormalExpectation ψ B (V' / vasicekBondPrice θ μ s_r r' t' T)
          (integratedVar θ s_r s_V ρ t' T₁ T)) r V t = 0 := by
  have hZ : 0 < vasicekBondPrice θ μ s_r r t T := vasicekBondPrice_pos θ μ s_r r t T
  have hx₀ : 0 < V / vasicekBondPrice θ μ s_r r t T := div_pos hV hZ
  have hτ₁ : 0 < integratedVar θ s_r s_V ρ t T₁ T :=
    integratedVar_pos_of_asset_vol_ne_zero ht₁ hρ hsV
  obtain ⟨F, hF_eq⟩ : ∃ F : ℝ → ℝ → ℝ, F = reflectedLognormalExpectation ψ B := ⟨_, rfl⟩
  let u : ℝ → ℝ → ℝ := fun x s ↦ F x (integratedVar θ s_r s_V ρ s T₁ T)
  obtain ⟨hF_cd, hF_diff, hF_pde⟩ := reflectedLognormalExpectation_pde hmeas hbdd hB hx₀ hτ₁
  rw [← hF_eq] at hF_cd hF_diff hF_pde
  have hF_joint : DifferentiableAt ℝ (Function.uncurry F)
      (V / vasicekBondPrice θ μ s_r r t T, integratedVar θ s_r s_V ρ t T₁ T) := by
    rw [hF_eq]
    exact differentiableAt_uncurry_reflectedLognormalExpectation hmeas hbdd hB hx₀ hτ₁
  have hτ_diff : DifferentiableAt ℝ (fun s ↦ integratedVar θ s_r s_V ρ s T₁ T) t :=
    (hasDerivAt_integratedVar_left θ s_r s_V ρ t T₁ T).differentiableAt
  have hu_joint : DifferentiableAt ℝ (Function.uncurry u)
      (V / vasicekBondPrice θ μ s_r r t T, t) :=
    DifferentiableAt.comp (𝕜 := ℝ) (g := Function.uncurry F)
      (f := fun p : ℝ × ℝ ↦ (p.1, integratedVar θ s_r s_V ρ p.2 T₁ T))
      (V / vasicekBondPrice θ μ s_r r t T, t) hF_joint
      ((differentiableAt_fst (𝕜 := ℝ)).prodMk
        (DifferentiableAt.comp (𝕜 := ℝ) (g := fun s ↦ integratedVar θ s_r s_V ρ s T₁ T)
          (V / vasicekBondPrice θ μ s_r r t T, t) hτ_diff (differentiableAt_snd (𝕜 := ℝ))))
  have hu_x : ∀ᶠ x in 𝓝 (V / vasicekBondPrice θ μ s_r r t T),
      DifferentiableAt ℝ (fun y ↦ u y t) x := by
    filter_upwards [Ioi_mem_nhds hx₀] with x hx
    have hcd := (reflectedLognormalExpectation_pde hmeas hbdd hB hx hτ₁).1
    rw [← hF_eq] at hcd
    exact hcd.differentiableAt (by norm_num)
  have hu_xx : DifferentiableAt ℝ (deriv (fun y ↦ u y t))
      (V / vasicekBondPrice θ μ s_r r t T) :=
    differentiableAt_deriv_of_contDiffAt_two_bo hF_cd
  have hu_pde : deriv (fun s ↦ u (V / vasicekBondPrice θ μ s_r r t T) s) t +
      1 / 2 * numeraireVolSq θ s_r s_V ρ t T *
        (V / vasicekBondPrice θ μ s_r r t T) ^ 2 *
        deriv (deriv (fun y ↦ u y t)) (V / vasicekBondPrice θ μ s_r r t T) = 0 := by
    have hcomp : HasDerivAt (fun s ↦ u (V / vasicekBondPrice θ μ s_r r t T) s)
        (deriv (fun τ ↦ F (V / vasicekBondPrice θ μ s_r r t T) τ)
          (integratedVar θ s_r s_V ρ t T₁ T) * (-numeraireVolSq θ s_r s_V ρ t T)) t :=
      hF_diff.hasDerivAt.comp t (hasDerivAt_integratedVar_left θ s_r s_V ρ t T₁ T)
    rw [hcomp.deriv]
    dsimp [u] at hF_pde ⊢
    linear_combination (-numeraireVolSq θ s_r s_V ρ t T) * hF_pde
  have hrew : (fun r' V' t' ↦ vasicekBondPrice θ μ s_r r' t' T *
      reflectedLognormalExpectation ψ B (V' / vasicekBondPrice θ μ s_r r' t' T)
        (integratedVar θ s_r s_V ρ t' T₁ T)) =
      fun r' V' t' ↦ vasicekBondPrice θ μ s_r r' t' T *
        u (V' / vasicekBondPrice θ μ s_r r' t' T) t' := by
    ext r' V' t'
    simp [u, hF_eq]
  rw [hrew, twoFactorBondPDE_numeraire_transform hθ hu_joint hu_x hu_xx, hu_pde, mul_zero]

/-- Reflected lognormal expectation of a nonnegative measurable bounded payoff vanishing on
`(0, B]` is nonnegative on `(B, ∞)`. -/
private theorem reflectedLognormalExpectation_nonneg
    {B x τ M : ℝ} {ψ : ℝ → ℝ}
    (hB : 0 < B) (hx : B < x) (hτ : 0 < τ)
    (hmeas : Measurable ψ) (hbdd : ∀ y > 0, |ψ y| ≤ M)
    (hsupp : ∀ y ∈ Ioc 0 B, ψ y = 0) (hpos : ∀ y > B, 0 ≤ ψ y) :
    0 ≤ reflectedLognormalExpectation ψ B x τ := by
  have hx0 : 0 < x := hB.trans hx
  have hsq : 0 < √τ := sqrt_pos.mpr hτ
  let c : ℝ := 2 * log (x / B) / √τ
  rw [reflectedLognormalExpectation_def,
    integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul]
  have hshift := MeasureTheory.integral_add_right_eq_self (μ := volume)
    (fun w : ℝ ↦ gaussianPDFReal 0 1 w * ψ (lognormalSpot (B ^ 2 / x) τ w)) c
  rw [← hshift]
  have hspot : ∀ w : ℝ, lognormalSpot (B ^ 2 / x) τ (w + c) = lognormalSpot x τ w := by
    intro w
    rw [lognormalSpot_def, lognormalSpot_def]
    have hexp_arg : -τ / 2 + √τ * (w + c) = (-τ / 2 + √τ * w) + log (x / B) * (2 : ℝ) := by
      dsimp [c]
      field_simp [hsq.ne']
      ring
    rw [hexp_arg, exp_add, exp_mul, exp_log (div_pos hx0 hB)]
    norm_num
    field_simp [hB.ne', hx0.ne']
  have hcongr : (∫ w : ℝ, gaussianPDFReal 0 1 (w + c) * ψ (lognormalSpot (B ^ 2 / x) τ (w + c))) =
      ∫ w : ℝ, gaussianPDFReal 0 1 (w + c) * ψ (lognormalSpot x τ w) :=
    integral_congr_ae (ae_of_all _ fun w ↦ by dsimp only; rw [hspot w])
  rw [hcongr, ← integral_const_mul]
  have hspot_m : Measurable (lognormalSpot x τ) := by
    have heq : lognormalSpot x τ = fun z ↦ x * exp (-τ / 2 + √τ * z) :=
      funext (lognormalSpot_def x τ)
    rw [heq]; fun_prop
  have hint1 : Integrable (fun w : ℝ ↦ gaussianPDFReal 0 1 w * ψ (lognormalSpot x τ w)) := by
    have h1 : Integrable (fun w : ℝ ↦ ψ (lognormalSpot x τ w) * gaussianPDFReal 0 1 w) := by
      refine (integrable_gaussianPDFReal 0 1).bdd_mul (c := M) ?_ (ae_of_all _ fun w ↦ ?_)
      · exact (hmeas.comp hspot_m).aestronglyMeasurable
      · rw [Real.norm_eq_abs]; exact hbdd _ (lognormalSpot_pos hx0 τ w)
    simpa [mul_comm] using h1
  have hint2 : Integrable
      (fun w : ℝ ↦ (x / B) * (gaussianPDFReal 0 1 (w + c) * ψ (lognormalSpot x τ w))) := by
    refine Integrable.const_mul ?_ (x / B)
    have h2 : Integrable
        (fun w : ℝ ↦ ψ (lognormalSpot x τ w) * gaussianPDFReal 0 1 (w + c)) := by
      refine ((integrable_gaussianPDFReal 0 1).comp_add_right c).bdd_mul (c := M) ?_
        (ae_of_all _ fun w ↦ ?_)
      · exact (hmeas.comp hspot_m).aestronglyMeasurable
      · rw [Real.norm_eq_abs]; exact hbdd _ (lognormalSpot_pos hx0 τ w)
    simpa [mul_comm] using h2
  rw [sub_nonneg]
  refine integral_mono_ae hint2 hint1 (ae_of_all _ fun w ↦ ?_)
  dsimp only
  have hsp : 0 < lognormalSpot x τ w := lognormalSpot_pos hx0 τ w
  by_cases hgt : B < lognormalSpot x τ w
  · have hψ : 0 ≤ ψ (lognormalSpot x τ w) := hpos _ hgt
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hψ
    have hw : -normDist (x / B) τ < w := (lt_lognormalSpot_iff hx0 hB hτ w).mp hgt
    have hlog_pos : 0 < log (x / B) := log_pos ((one_lt_div hB).mpr hx)
    simp only [gaussianPDFReal_def, NNReal.coe_one, sub_zero, mul_one]
    have hpos_pref : 0 < (√(2 * π))⁻¹ := inv_pos.mpr (sqrt_pos.mpr (by positivity))
    have hmul : (x / B) * ((√(2 * π))⁻¹ * exp (-(w + c) ^ 2 / 2)) =
        (√(2 * π))⁻¹ * ((x / B) * exp (-(w + c) ^ 2 / 2)) := by ring
    rw [hmul]
    refine mul_le_mul_of_nonneg_left ?_ hpos_pref.le
    calc (x / B) * exp (-(w + c) ^ 2 / 2)
        = exp (log (x / B) - (w + c) ^ 2 / 2) := by
          rw [sub_eq_add_neg, neg_div, exp_add, exp_log (div_pos hx0 hB)]
      _ ≤ exp (-(w ^ 2) / 2) := by
          rw [exp_le_exp]
          have hw_mul : -(log (x / B) - τ / 2) < w * √τ := by
            rw [normDist_def, ← neg_div, div_lt_iff₀ hsq] at hw
            exact hw
          have hsq2 : √τ ^ 2 = τ := sq_sqrt hτ.le
          have hdiff : log (x / B) - (w + c) ^ 2 / 2 - -(w ^ 2) / 2 =
              -(2 * log (x / B) / τ) * (w * √τ + log (x / B) - τ / 2) := by
            dsimp [c]
            set s := √τ
            rw [← hsq2]
            field_simp [hsq.ne']
            ring
          have hfac1 : 0 < 2 * log (x / B) / τ := by positivity
          have hfac2 : 0 < w * √τ + log (x / B) - τ / 2 := by linarith
          nlinarith
  · push Not at hgt
    have hmem : lognormalSpot x τ w ∈ Ioc 0 B := ⟨hsp, hgt⟩
    simp [hsupp _ hmem]

/-- **Theorem 2** (`(3.12)` of `arXiv:2203.05719v1`):
Under Assumptions 1–9 (`θ ≠ 0`, `B > 0`, `0 ≤ R < E < 1`, `T₁ < T`, `|ρ| < 1`, `s_V ≠ 0`, and
`R + W(L, T₁)(1 - R) = E` with `L > B`), on the solvency domain `Σ₁`:
1. `P(r, V, t)` solves the two-factor structural PDE `(3.1)`.
2. `P(r, B Z(r, t; T), t) = 0` on the absorbing default boundary `(3.2)`.
3. `P(r, V', t') → (E Z(r, T₁; T) - C(r, V, T₁))⁺` as `(V', t') → (V, T₁⁻)` for `V > B Z(r, T₁; T)`,
   `V ≠ L Z(r, T₁; T)`.
4. `P(r, V, t) ≥ 0`. -/
theorem theorem2 {θ μ s_r s_V ρ B L E R r V t T₁ T : ℝ}
    (hθ : θ ≠ 0) (hB : 0 < B) (hBL : B < L) (_hR0 : 0 ≤ R) (hRE : R < E) (hE1 : E < 1)
    (hT : T₁ < T) (hρ : |ρ| < 1) (hsV : s_V ≠ 0)
    (hL : R + survivalProb θ s_r s_V ρ B T L T₁ * (1 - R) = E)
    (hdom : (r, V, t) ∈ optionStructuralDomain θ μ s_r B T₁ T) :
    twoFactorBondPDE θ μ s_r s_V ρ
      (fun r' V' t' ↦ bondPutOptionPrice θ μ s_r s_V ρ B L E R r' V' t' T₁ T) r V t = 0 ∧
    bondPutOptionPrice θ μ s_r s_V ρ B L E R r (B * vasicekBondPrice θ μ s_r r t T) t T₁ T = 0 ∧
    (∀ V' : ℝ, B * vasicekBondPrice θ μ s_r r T₁ T < V' →
      V' ≠ L * vasicekBondPrice θ μ s_r r T₁ T →
      Tendsto (fun p : ℝ × ℝ ↦ bondPutOptionPrice θ μ s_r s_V ρ B L E R r p.1 p.2 T₁ T)
        (𝓝 V' ×ˢ 𝓝[<] T₁)
        (𝓝 (max (E * vasicekBondPrice θ μ s_r r T₁ T -
          straightBondPrice θ μ s_r s_V ρ B R r V' T₁ T) 0))) ∧
    0 ≤ bondPutOptionPrice θ μ s_r s_V ρ B L E R r V t T₁ T := by
  rcases hdom with ⟨_, ht₁, _, hBV⟩
  dsimp only at ht₁ hBV
  have hR1 : R < 1 := hRE.trans hE1
  have hZ : 0 < vasicekBondPrice θ μ s_r r t T := vasicekBondPrice_pos θ μ s_r r t T
  have hV : 0 < V := lt_trans (mul_pos hB hZ) hBV
  let τ₂ := integratedVar θ s_r s_V ρ T₁ T T
  let ψ : ℝ → ℝ := putBarrierPayoff B L E R τ₂
  have hmeas : Measurable ψ := measurable_putBarrierPayoff B L E R τ₂
  have hbdd : ∀ y > 0, |ψ y| ≤ |E - R| + |1 - R| * (1 + L / B) :=
    fun _ hy ↦ abs_putBarrierPayoff_le hB hBL hy
  have hx₀ : B < V / vasicekBondPrice θ μ s_r r t T := (lt_div_iff₀ hZ).mpr hBV
  have hτ₁ : 0 < integratedVar θ s_r s_V ρ t T₁ T :=
    integratedVar_pos_of_asset_vol_ne_zero ht₁ hρ hsV
  have h2pde : twoFactorBondPDE θ μ s_r s_V ρ
      (fun r' V' t' ↦ bondPutOptionPrice θ μ s_r s_V ρ B L E R r' V' t' T₁ T) r V t = 0 := by
    have hev_t : (fun s ↦ bondPutOptionPrice θ μ s_r s_V ρ B L E R r V s T₁ T) =ᶠ[𝓝 t]
        fun s ↦ vasicekBondPrice θ μ s_r r s T *
          reflectedLognormalExpectation ψ B (V / vasicekBondPrice θ μ s_r r s T)
            (integratedVar θ s_r s_V ρ s T₁ T) := by
      filter_upwards [Iio_mem_nhds ht₁] with s hs
      exact bondPutOptionPrice_eq_reflectedLognormalExpectation hB hBL hV hs hT hρ hsV
    have hev_r : (fun r' ↦ bondPutOptionPrice θ μ s_r s_V ρ B L E R r' V t T₁ T) =ᶠ[𝓝 r]
        fun r' ↦ vasicekBondPrice θ μ s_r r' t T *
          reflectedLognormalExpectation ψ B (V / vasicekBondPrice θ μ s_r r' t T)
            (integratedVar θ s_r s_V ρ t T₁ T) :=
      Eventually.of_forall fun r' ↦
        bondPutOptionPrice_eq_reflectedLognormalExpectation hB hBL hV ht₁ hT hρ hsV
    have hev_V : (fun V' ↦ bondPutOptionPrice θ μ s_r s_V ρ B L E R r V' t T₁ T) =ᶠ[𝓝 V]
        fun V' ↦ vasicekBondPrice θ μ s_r r t T *
          reflectedLognormalExpectation ψ B (V' / vasicekBondPrice θ μ s_r r t T)
            (integratedVar θ s_r s_V ρ t T₁ T) := by
      filter_upwards [Ioi_mem_nhds hV] with V' hV'
      exact bondPutOptionPrice_eq_reflectedLognormalExpectation hB hBL hV' ht₁ hT hρ hsV
    have hev_rV : (fun r' ↦
        deriv (fun V' ↦ bondPutOptionPrice θ μ s_r s_V ρ B L E R r' V' t T₁ T) V) =ᶠ[𝓝 r]
        fun r' ↦ deriv (fun V' ↦ vasicekBondPrice θ μ s_r r' t T *
          reflectedLognormalExpectation ψ B (V' / vasicekBondPrice θ μ s_r r' t T)
            (integratedVar θ s_r s_V ρ t T₁ T)) V := by
      refine Eventually.of_forall fun r' ↦ Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [Ioi_mem_nhds hV] with V' hV'
      exact bondPutOptionPrice_eq_reflectedLognormalExpectation hB hBL hV' ht₁ hT hρ hsV
    rw [twoFactorBondPDE_def, hev_t.deriv_eq, hev_r.deriv.deriv_eq, hev_rV.deriv_eq,
      hev_V.deriv.deriv_eq, hev_r.deriv_eq, hev_V.deriv_eq,
      bondPutOptionPrice_eq_reflectedLognormalExpectation hB hBL hV ht₁ hT hρ hsV]
    change twoFactorBondPDE θ μ s_r s_V ρ
      (fun r' V' t' ↦ vasicekBondPrice θ μ s_r r' t' T *
        reflectedLognormalExpectation ψ B (V' / vasicekBondPrice θ μ s_r r' t' T)
          (integratedVar θ s_r s_V ρ t' T₁ T)) r V t = 0
    exact reflectedLognormalExpectation_numeraire_pde hθ hB hV ht₁ hρ hsV hmeas hbdd
  have hnonneg : 0 ≤ bondPutOptionPrice θ μ s_r s_V ρ B L E R r V t T₁ T := by
    rw [bondPutOptionPrice_eq_reflectedLognormalExpectation hB hBL hV ht₁ hT hρ hsV]
    refine mul_nonneg hZ.le (reflectedLognormalExpectation_nonneg hB hx₀ hτ₁ hmeas hbdd ?_ ?_)
    · intro y hy
      have hnot : y ∉ Ioo B L := fun hm ↦ not_lt_of_ge hy.2 hm.1
      simp [putBarrierPayoff_def, hnot]
    · intro y hy
      simp only [putBarrierPayoff_def]
      by_cases hz : y ∈ Ioo B L
      · rw [indicator_of_mem hz]
        have hW_lt := strictMonoOn_survivalProb (θ := θ) (s_r := s_r) (s_V := s_V) (ρ := ρ)
          (T := T) (t := T₁) hB hT hρ hsV hz.1.le hBL.le hz.2
        dsimp only at hW_lt
        rw [survivalProb_def] at hW_lt
        dsimp only at hW_lt
        have h1R : 0 < 1 - R := sub_pos.mpr hR1
        nlinarith
      · rw [indicator_of_notMem hz]
  exact ⟨h2pde, bondPutOptionPrice_barrier hB hBL ht₁ hT hρ hsV,
    fun V' hBV' hLV' ↦ tendsto_bondPutOptionPrice_terminal hB hBL hR1 hT hρ hsV hL hBV' hLV',
    hnonneg⟩

/-! ### 3. Bond Call Option Formula, Theorem 3, and Puttable/Callable Bonds -/

/-- Closed-form bond call option price `P(r, V, t)` from equation `(3.15)` of
`arXiv:2203.05719v1`. -/
noncomputable def bondCallOptionPrice (θ μ s_r s_V ρ B L E R r V t T₁ T : ℝ) : ℝ :=
  let Z := vasicekBondPrice θ μ s_r r t T
  let τ₁ := integratedVar θ s_r s_V ρ t T₁ T
  let τ := integratedVar θ s_r s_V ρ t T T
  let δ := √(τ₁ / τ)
  let a := normDist (V / (B * Z)) τ
  let aTilde := normDist (B * Z / V) τ
  let b₂ := normDist (V / (L * Z)) τ₁
  let bTilde₂ := normDist (B ^ 2 * Z / (L * V)) τ₁
  let b₃ := normDist (L * V / (B ^ 2 * Z)) τ₁
  let bTilde₃ := normDist (L * Z / V) τ₁
  Z * ((R - E) * stdNormCDF b₂ +
      (1 - R) * (bivariateNormCDF a b₂ δ + bivariateNormCDF a (-b₃) (-δ))) -
    (V / B) * ((R - E) * stdNormCDF bTilde₂ +
      (1 - R) * (bivariateNormCDF aTilde bTilde₂ δ + bivariateNormCDF aTilde (-bTilde₃) (-δ)))

/-- Definitional equation for `bondCallOptionPrice`. -/
theorem bondCallOptionPrice_def (θ μ s_r s_V ρ B L E R r V t T₁ T : ℝ) :
    bondCallOptionPrice θ μ s_r s_V ρ B L E R r V t T₁ T =
      let Z := vasicekBondPrice θ μ s_r r t T
      let τ₁ := integratedVar θ s_r s_V ρ t T₁ T
      let τ := integratedVar θ s_r s_V ρ t T T
      let δ := √(τ₁ / τ)
      let a := normDist (V / (B * Z)) τ
      let aTilde := normDist (B * Z / V) τ
      let b₂ := normDist (V / (L * Z)) τ₁
      let bTilde₂ := normDist (B ^ 2 * Z / (L * V)) τ₁
      let b₃ := normDist (L * V / (B ^ 2 * Z)) τ₁
      let bTilde₃ := normDist (L * Z / V) τ₁
      Z * ((R - E) * stdNormCDF b₂ +
          (1 - R) * (bivariateNormCDF a b₂ δ + bivariateNormCDF a (-b₃) (-δ))) -
        (V / B) * ((R - E) * stdNormCDF bTilde₂ +
          (1 - R) * (bivariateNormCDF aTilde bTilde₂ δ +
            bivariateNormCDF aTilde (-bTilde₃) (-δ))) :=
  rfl

/-- Equivalence between `bondCallOptionPrice` `(3.15)` and the numeraire-scaled reflected
lognormal expectation of `callBarrierPayoff`. -/
theorem bondCallOptionPrice_eq_reflectedLognormalExpectation {θ μ s_r s_V ρ B L E R r V t T₁ T : ℝ}
    (hB : 0 < B) (hL : 0 < L) (hV : 0 < V) (ht₁ : t < T₁) (hT : T₁ < T)
    (hρ : |ρ| < 1) (hsV : s_V ≠ 0) :
    bondCallOptionPrice θ μ s_r s_V ρ B L E R r V t T₁ T =
      vasicekBondPrice θ μ s_r r t T *
        reflectedLognormalExpectation
          (callBarrierPayoff L B E R (integratedVar θ s_r s_V ρ T₁ T T)) B
          (V / vasicekBondPrice θ μ s_r r t T) (integratedVar θ s_r s_V ρ t T₁ T) := by
  have hZ : 0 < vasicekBondPrice θ μ s_r r t T := vasicekBondPrice_pos θ μ s_r r t T
  have hx : 0 < V / vasicekBondPrice θ μ s_r r t T := div_pos hV hZ
  have hτ₁ : 0 < integratedVar θ s_r s_V ρ t T₁ T :=
    integratedVar_pos_of_asset_vol_ne_zero ht₁ hρ hsV
  have hτ₂ : 0 < integratedVar θ s_r s_V ρ T₁ T T :=
    integratedVar_pos_of_asset_vol_ne_zero hT hρ hsV
  have hτ_sum : integratedVar θ s_r s_V ρ t T₁ T + integratedVar θ s_r s_V ρ T₁ T T =
      integratedVar θ s_r s_V ρ t T T :=
    integratedVar_add θ s_r s_V ρ t T₁ T T
  rw [reflectedLognormalExpectation_callBarrierPayoff hB hL hx hτ₁ hτ₂, hτ_sum,
    bondCallOptionPrice_def]
  set Z := vasicekBondPrice θ μ s_r r t T
  have h1 : V / Z / B = V / (B * Z) := by field_simp [hB.ne', hZ.ne']
  have h2 : B / (V / Z) = B * Z / V := by field_simp [hV.ne', hZ.ne']
  have h3 : V / Z / L = V / (L * Z) := by field_simp [hL.ne', hZ.ne']
  have h4 : B ^ 2 / (L * (V / Z)) = B ^ 2 * Z / (L * V) := by
    field_simp [hL.ne', hV.ne', hZ.ne']
  have h5 : L * (V / Z) / B ^ 2 = L * V / (B ^ 2 * Z) := by field_simp [hB.ne', hZ.ne']
  have h6 : L / (V / Z) = L * Z / V := by field_simp [hV.ne', hZ.ne']
  rw [h1, h2, h3, h4, h5, h6]
  field_simp [hB.ne', hZ.ne']
  ring

/-- Absorbing default boundary condition `(3.2)` for the bond call option:
`P(r, B Z(r, t; T), t) = 0`. -/
theorem bondCallOptionPrice_barrier {θ μ s_r s_V ρ B L E R r t T₁ T : ℝ}
    (hB : 0 < B) (hL : 0 < L) (ht₁ : t < T₁) (hT : T₁ < T) (hρ : |ρ| < 1) (hsV : s_V ≠ 0) :
    bondCallOptionPrice θ μ s_r s_V ρ B L E R r
      (B * vasicekBondPrice θ μ s_r r t T) t T₁ T = 0 := by
  have hZ := vasicekBondPrice_pos θ μ s_r r t T
  rw [bondCallOptionPrice_eq_reflectedLognormalExpectation hB hL (mul_pos hB hZ) ht₁ hT hρ hsV]
  have hdiv : B * vasicekBondPrice θ μ s_r r t T / vasicekBondPrice θ μ s_r r t T = B := by
    field_simp [hZ.ne']
  rw [hdiv, reflectedLognormalExpectation_barrier _ hB.ne', mul_zero]

/-- Terminal convergence `(3.2)`/`(3.14)` of `bondCallOptionPrice` as `(V', t') → (V, T₁⁻)` for
`V > B Z(r, T₁; T)` and `V ≠ L Z(r, T₁; T)`. -/
theorem tendsto_bondCallOptionPrice_terminal {θ μ s_r s_V ρ B L E R r V T₁ T : ℝ}
    (hB : 0 < B) (hBL : B < L) (hR1 : R < 1) (hT : T₁ < T) (hρ : |ρ| < 1) (hsV : s_V ≠ 0)
    (hL : R + survivalProb θ s_r s_V ρ B T L T₁ * (1 - R) = E)
    (hBV : B * vasicekBondPrice θ μ s_r r T₁ T < V)
    (hLV : V ≠ L * vasicekBondPrice θ μ s_r r T₁ T) :
    Tendsto (fun p : ℝ × ℝ ↦ bondCallOptionPrice θ μ s_r s_V ρ B L E R r p.1 p.2 T₁ T)
      (𝓝 V ×ˢ 𝓝[<] T₁)
      (𝓝 (max (straightBondPrice θ μ s_r s_V ρ B R r V T₁ T -
        E * vasicekBondPrice θ μ s_r r T₁ T) 0)) := by
  let τ₂ := integratedVar θ s_r s_V ρ T₁ T T
  let ψ : ℝ → ℝ := callBarrierPayoff L B E R τ₂
  let Z₁ := vasicekBondPrice θ μ s_r r T₁ T
  have hZ₁ : 0 < Z₁ := vasicekBondPrice_pos θ μ s_r r T₁ T
  have hLpos : 0 < L := hB.trans hBL
  have hxB : B < V / Z₁ := (lt_div_iff₀ hZ₁).mpr hBV
  have hxL : V / Z₁ ≠ L := fun heq ↦ hLV ((div_eq_iff hZ₁.ne').mp heq)
  have hsupp : ∀ y ∈ Ioc 0 B, ψ y = 0 := fun y hy ↦ by
    have hnot : y ∉ Ioi L := fun hgt ↦ lt_asymm hgt (hy.2.trans_lt hBL)
    simp [ψ, callBarrierPayoff_def, hnot]
  have hcont : ContinuousAt ψ (V / Z₁) := by
    rcases lt_or_gt_of_ne hxL with hlt | hgt
    · have hev : ψ =ᶠ[𝓝 (V / Z₁)] 0 := by
        filter_upwards [Iio_mem_nhds hlt] with w hw
        have hnot : w ∉ Ioi L := fun hm ↦ lt_asymm hw hm
        simp [ψ, callBarrierPayoff_def, hnot]
      exact continuousAt_const.congr hev.symm
    · have hev : ψ =ᶠ[𝓝 (V / Z₁)] fun w ↦
          R - E + (1 - R) * (stdNormCDF (normDist (w / B) τ₂) -
            (w / B) * stdNormCDF (normDist (B / w) τ₂)) := by
        filter_upwards [Ioi_mem_nhds hgt] with w hw
        simp [ψ, callBarrierPayoff_def, hw]
      refine ContinuousAt.congr ?_ hev.symm
      have hw0 : 0 < V / Z₁ := hB.trans hxB
      have hτ₂ : 0 < τ₂ := integratedVar_pos_of_asset_vol_ne_zero hT hρ hsV
      have hN1 : ContinuousAt (fun w ↦ stdNormCDF (normDist (w / B) τ₂)) (V / Z₁) :=
        (hasDerivAt_stdNormCDF _).continuousAt.comp
          ((((continuousAt_id.div_const B).log (div_pos hw0 hB).ne').sub
            continuousAt_const).div_const (√τ₂))
      have hN2 : ContinuousAt (fun w ↦ stdNormCDF (normDist (B / w) τ₂)) (V / Z₁) :=
        (hasDerivAt_stdNormCDF _).continuousAt.comp
          ((((continuousAt_const.div continuousAt_id hw0.ne').log
            (div_pos hB hw0).ne').sub continuousAt_const).div_const (√τ₂))
      exact continuousAt_const.add (continuousAt_const.mul (hN1.sub
        ((continuousAt_id.div_const B).mul hN2)))
  have hZ_cont : Continuous (fun t ↦ vasicekBondPrice θ μ s_r r t T) :=
    (contDiff_vasicekBondPrice_time θ μ s_r r T (n := 0)).continuous
  have hZ_lim : Tendsto (fun t ↦ vasicekBondPrice θ μ s_r r t T) (𝓝[<] T₁) (𝓝 Z₁) :=
    hZ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hdiv_lim : Tendsto (fun p : ℝ × ℝ ↦ p.1 / vasicekBondPrice θ μ s_r r p.2 T)
      (𝓝 V ×ˢ 𝓝[<] T₁) (𝓝 (V / Z₁)) :=
    tendsto_fst.div (hZ_lim.comp tendsto_snd) hZ₁.ne'
  have hlim0 := (tendsto_reflectedLognormalExpectation_zero
    (measurable_callBarrierPayoff L B E R τ₂)
    (fun _ hy ↦ abs_callBarrierPayoff_le hB hBL hT hρ hsV hy) hsupp hcont hB hxB).comp
    (Tendsto.prodMk hdiv_lim
      ((tendsto_integratedVar_left_nhdsLT (θ := θ) (s_r := s_r) (T := T) hρ hsV).comp tendsto_snd))
  have htot := (hZ_lim.comp tendsto_snd).mul hlim0
  rw [← bondCallOption_terminal_eq hB hBL hR1 hT hρ hsV hL hBV] at htot
  refine htot.congr' ?_
  filter_upwards [prod_mem_prod (Ioi_mem_nhds (lt_trans (mul_pos hB hZ₁) hBV))
    self_mem_nhdsWithin] with p hp
  exact (bondCallOptionPrice_eq_reflectedLognormalExpectation hB hLpos hp.1 hp.2 hT hρ hsV).symm

/-- **Theorem 3** (`(3.15)` of `arXiv:2203.05719v1`):
Under Assumptions 1–7 and 9–10 (`θ ≠ 0`, `B > 0`, `0 ≤ R < E < 1`, `T₁ < T`, `|ρ| < 1`, `s_V ≠ 0`,
and `R + W(L, T₁)(1 - R) = E` with `L > B`), on the solvency domain `Σ₁`:
1. `P(r, V, t)` solves the two-factor structural PDE `(3.1)`.
2. `P(r, B Z(r, t; T), t) = 0` on the absorbing default boundary `(3.2)`.
3. `P(r, V', t') → (C(r, V, T₁) - E Z(r, T₁; T))⁺` as `(V', t') → (V, T₁⁻)` for `V > B Z(r, T₁; T)`,
   `V ≠ L Z(r, T₁; T)`.
4. `P(r, V, t) ≥ 0`. -/
theorem theorem3 {θ μ s_r s_V ρ B L E R r V t T₁ T : ℝ}
    (hθ : θ ≠ 0) (hB : 0 < B) (hBL : B < L) (_hR0 : 0 ≤ R) (hRE : R < E) (hE1 : E < 1)
    (hT : T₁ < T) (hρ : |ρ| < 1) (hsV : s_V ≠ 0)
    (hL : R + survivalProb θ s_r s_V ρ B T L T₁ * (1 - R) = E)
    (hdom : (r, V, t) ∈ optionStructuralDomain θ μ s_r B T₁ T) :
    twoFactorBondPDE θ μ s_r s_V ρ
      (fun r' V' t' ↦ bondCallOptionPrice θ μ s_r s_V ρ B L E R r' V' t' T₁ T) r V t = 0 ∧
    bondCallOptionPrice θ μ s_r s_V ρ B L E R r (B * vasicekBondPrice θ μ s_r r t T) t T₁ T = 0 ∧
    (∀ V' : ℝ, B * vasicekBondPrice θ μ s_r r T₁ T < V' →
      V' ≠ L * vasicekBondPrice θ μ s_r r T₁ T →
      Tendsto (fun p : ℝ × ℝ ↦ bondCallOptionPrice θ μ s_r s_V ρ B L E R r p.1 p.2 T₁ T)
        (𝓝 V' ×ˢ 𝓝[<] T₁)
        (𝓝 (max (straightBondPrice θ μ s_r s_V ρ B R r V' T₁ T -
          E * vasicekBondPrice θ μ s_r r T₁ T) 0))) ∧
    0 ≤ bondCallOptionPrice θ μ s_r s_V ρ B L E R r V t T₁ T := by
  rcases hdom with ⟨_, ht₁, _, hBV⟩
  dsimp only at ht₁ hBV
  have hR1 : R < 1 := hRE.trans hE1
  have hLpos : 0 < L := hB.trans hBL
  have hZ : 0 < vasicekBondPrice θ μ s_r r t T := vasicekBondPrice_pos θ μ s_r r t T
  have hV : 0 < V := lt_trans (mul_pos hB hZ) hBV
  let τ₂ := integratedVar θ s_r s_V ρ T₁ T T
  let ψ : ℝ → ℝ := callBarrierPayoff L B E R τ₂
  have hmeas : Measurable ψ := measurable_callBarrierPayoff L B E R τ₂
  have hbdd : ∀ y > 0, |ψ y| ≤ |R - E| + |1 - R| * (1 + B / L) :=
    fun _ hy ↦ abs_callBarrierPayoff_le hB hBL hT hρ hsV hy
  have hx₀ : B < V / vasicekBondPrice θ μ s_r r t T := (lt_div_iff₀ hZ).mpr hBV
  have hτ₁ : 0 < integratedVar θ s_r s_V ρ t T₁ T :=
    integratedVar_pos_of_asset_vol_ne_zero ht₁ hρ hsV
  have h2pde : twoFactorBondPDE θ μ s_r s_V ρ
      (fun r' V' t' ↦ bondCallOptionPrice θ μ s_r s_V ρ B L E R r' V' t' T₁ T) r V t = 0 := by
    have hev_t : (fun s ↦ bondCallOptionPrice θ μ s_r s_V ρ B L E R r V s T₁ T) =ᶠ[𝓝 t]
        fun s ↦ vasicekBondPrice θ μ s_r r s T *
          reflectedLognormalExpectation ψ B (V / vasicekBondPrice θ μ s_r r s T)
            (integratedVar θ s_r s_V ρ s T₁ T) := by
      filter_upwards [Iio_mem_nhds ht₁] with s hs
      exact bondCallOptionPrice_eq_reflectedLognormalExpectation hB hLpos hV hs hT hρ hsV
    have hev_r : (fun r' ↦ bondCallOptionPrice θ μ s_r s_V ρ B L E R r' V t T₁ T) =ᶠ[𝓝 r]
        fun r' ↦ vasicekBondPrice θ μ s_r r' t T *
          reflectedLognormalExpectation ψ B (V / vasicekBondPrice θ μ s_r r' t T)
            (integratedVar θ s_r s_V ρ t T₁ T) :=
      Eventually.of_forall fun r' ↦
        bondCallOptionPrice_eq_reflectedLognormalExpectation hB hLpos hV ht₁ hT hρ hsV
    have hev_V : (fun V' ↦ bondCallOptionPrice θ μ s_r s_V ρ B L E R r V' t T₁ T) =ᶠ[𝓝 V]
        fun V' ↦ vasicekBondPrice θ μ s_r r t T *
          reflectedLognormalExpectation ψ B (V' / vasicekBondPrice θ μ s_r r t T)
            (integratedVar θ s_r s_V ρ t T₁ T) := by
      filter_upwards [Ioi_mem_nhds hV] with V' hV'
      exact bondCallOptionPrice_eq_reflectedLognormalExpectation hB hLpos hV' ht₁ hT hρ hsV
    have hev_rV : (fun r' ↦
        deriv (fun V' ↦ bondCallOptionPrice θ μ s_r s_V ρ B L E R r' V' t T₁ T) V) =ᶠ[𝓝 r]
        fun r' ↦ deriv (fun V' ↦ vasicekBondPrice θ μ s_r r' t T *
          reflectedLognormalExpectation ψ B (V' / vasicekBondPrice θ μ s_r r' t T)
            (integratedVar θ s_r s_V ρ t T₁ T)) V := by
      refine Eventually.of_forall fun r' ↦ Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [Ioi_mem_nhds hV] with V' hV'
      exact bondCallOptionPrice_eq_reflectedLognormalExpectation hB hLpos hV' ht₁ hT hρ hsV
    rw [twoFactorBondPDE_def, hev_t.deriv_eq, hev_r.deriv.deriv_eq, hev_rV.deriv_eq,
      hev_V.deriv.deriv_eq, hev_r.deriv_eq, hev_V.deriv_eq,
      bondCallOptionPrice_eq_reflectedLognormalExpectation hB hLpos hV ht₁ hT hρ hsV]
    change twoFactorBondPDE θ μ s_r s_V ρ
      (fun r' V' t' ↦ vasicekBondPrice θ μ s_r r' t' T *
        reflectedLognormalExpectation ψ B (V' / vasicekBondPrice θ μ s_r r' t' T)
          (integratedVar θ s_r s_V ρ t' T₁ T)) r V t = 0
    exact reflectedLognormalExpectation_numeraire_pde hθ hB hV ht₁ hρ hsV hmeas hbdd
  have hnonneg : 0 ≤ bondCallOptionPrice θ μ s_r s_V ρ B L E R r V t T₁ T := by
    rw [bondCallOptionPrice_eq_reflectedLognormalExpectation hB hLpos hV ht₁ hT hρ hsV]
    refine mul_nonneg hZ.le (reflectedLognormalExpectation_nonneg hB hx₀ hτ₁ hmeas hbdd ?_ ?_)
    · intro y hy
      have hnot : y ∉ Ioi L := fun hm ↦ not_lt_of_ge (hy.2.trans_lt hBL).le hm
      simp [callBarrierPayoff_def, hnot]
    · intro y hy
      simp only [callBarrierPayoff_def]
      by_cases hz : y ∈ Ioi L
      · rw [indicator_of_mem hz]
        have hW_gt := strictMonoOn_survivalProb (θ := θ) (s_r := s_r) (s_V := s_V) (ρ := ρ)
          (T := T) (t := T₁) hB hT hρ hsV hBL.le (hBL.trans hz).le hz
        dsimp only at hW_gt
        rw [survivalProb_def, survivalProb_def] at hW_gt
        rw [survivalProb_def] at hL
        dsimp only at hW_gt hL
        have h1R : 0 < 1 - R := sub_pos.mpr hR1
        nlinarith
      · rw [indicator_of_notMem hz]
  exact ⟨h2pde, bondCallOptionPrice_barrier hB hLpos ht₁ hT hρ hsV,
    fun V' hBV' hLV' ↦ tendsto_bondCallOptionPrice_terminal hB hBL hR1 hT hρ hsV hL hBV' hLV',
    hnonneg⟩

/-- **Puttable bond price** on `[0, T₁]` from Remark 4 (`main.tex` line 329): sum of the straight
defaultable bond price `(2.19)` and the bond put option premium `(3.12)`. -/
noncomputable def puttableBondPrice (θ μ s_r s_V ρ B L E R r V t T₁ T : ℝ) : ℝ :=
  straightBondPrice θ μ s_r s_V ρ B R r V t T +
    bondPutOptionPrice θ μ s_r s_V ρ B L E R r V t T₁ T

/-- **Callable bond price** on `[0, T₁]` from Remark 6 (`main.tex` line 357): difference of the
straight defaultable bond price `(2.19)` and the bond call option premium `(3.15)`. -/
noncomputable def callableBondPrice (θ μ s_r s_V ρ B L E R r V t T₁ T : ℝ) : ℝ :=
  straightBondPrice θ μ s_r s_V ρ B R r V t T -
    bondCallOptionPrice θ μ s_r s_V ρ B L E R r V t T₁ T

/-- **Remarks 4 & 6 price ordering**: on the solvency domain `Σ₁`, the puttable bond is at least
as expensive as the straight bond, which in turn is at least as expensive as the callable bond:
`callableBondPrice ≤ straightBondPrice ≤ puttableBondPrice`. -/
theorem callableBondPrice_le_straight_le_puttable {θ μ s_r s_V ρ B L E R r V t T₁ T : ℝ}
    (hθ : θ ≠ 0) (hB : 0 < B) (hBL : B < L) (hR0 : 0 ≤ R) (hRE : R < E) (hE1 : E < 1)
    (hT : T₁ < T) (hρ : |ρ| < 1) (hsV : s_V ≠ 0)
    (hL : R + survivalProb θ s_r s_V ρ B T L T₁ * (1 - R) = E)
    (hdom : (r, V, t) ∈ optionStructuralDomain θ μ s_r B T₁ T) :
    callableBondPrice θ μ s_r s_V ρ B L E R r V t T₁ T ≤
        straightBondPrice θ μ s_r s_V ρ B R r V t T ∧
      straightBondPrice θ μ s_r s_V ρ B R r V t T ≤
        puttableBondPrice θ μ s_r s_V ρ B L E R r V t T₁ T := by
  have hput := (theorem2 hθ hB hBL hR0 hRE hE1 hT hρ hsV hL hdom).2.2.2
  have hcall := (theorem3 hθ hB hBL hR0 hRE hE1 hT hρ hsV hL hdom).2.2.2
  unfold callableBondPrice puttableBondPrice
  exact ⟨by linarith, by linarith⟩

end Papers.arxiv_2203_05719
