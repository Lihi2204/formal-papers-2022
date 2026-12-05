module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenwu Zhang, Hancheng Lu, Zhuojia Gu,
   "Analysis and Optimization of Cache-Enabled mmWave HetNets with Integrated Access and
   Backhaul", arXiv:2201.01037 (v1), https://arxiv.org/abs/2201.01037. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_01037.SinrCoverage
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Eq. (27) Printed Backhaul Exponent Discrepancy

Formalizes the printed negative-exponent Eq. (27) backhaul expression
(`Alter_APT1211revise.tex:732` vs. `1437-1441`) and proves a Table-II counterexample demonstrating
that `backhaulCoverage < printedNegExpBackhaulCoverage`, under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2201.01037».printedNegExpBackhaulLaplace`,
  `Papers.«arxiv-2201.01037».printedNegExpBackhaulSubCoverage`,
  `Papers.«arxiv-2201.01037».printedNegExpBackhaulCoverage`: printed Eq. (27) backhaul Laplace
  factor and coverage probability using `γ * r ^ (-α_k)`.
* `Papers.«arxiv-2201.01037».backhaulLaplace_lt_printedNegExp`: strict pointwise inequality
  `backhaulLaplace < printedNegExpBackhaulLaplace` for `1 < r`.
* `Papers.«arxiv-2201.01037».backhaulCoverage_lt_printedNegExp_of_ge`: strict integrated discrepancy
  `backhaulCoverage < printedNegExpBackhaulCoverage` across Table-II configurations
  (`600 ≤ P_m_tr`).

## Source correspondence & formalization notes

* Section III-C (`Alter_APT1211revise.tex:732` vs. `1437-1441`): printed Eq. (27) writes
  `L_{I_{bh}}^i(γ r^{-α_i})` instead of `L_{I_{bh}}^i(γ r^{α_i})`; for `r > 1`, replacing
  `r^{α_k}` by `r^{-α_k}` shrinks the Laplace argument and strictly inflates the integral under
  the Table-II configuration (`backhaulCoverage < printedNegExpBackhaulCoverage`).
-/

public section

namespace Papers.arxiv_2201_01037

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology

private theorem continuous_mul_linkStateProb_bh (β : ℝ) (k : LinkState) :
    Continuous fun u : ℝ ↦ u * linkStateProb β k u := by
  refine continuous_id.mul ?_
  cases k
  · rw [show linkStateProb β .los = fun u : ℝ ↦ Real.exp (-β * u) from
      funext (linkStateProb_los β)]
    fun_prop
  · rw [show linkStateProb β .nlos = fun u : ℝ ↦ 1 - Real.exp (-β * u) from
      funext (linkStateProb_nlos β)]
    fun_prop

/-- Printed eq. (19) backhaul Laplace factor replacing `γ * r ^ α_k` by `γ * r ^ (-α_k)`. -/
noncomputable def printedNegExpBackhaulLaplace
    (lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_m G_m γ : ℝ)
    (k : LinkState) (r : ℝ) : ℝ :=
  let pp := tierPathParams A_L α_L A_NL α_NL
  tierExteriorShotNoiseLaplace lam_m β θ M m A_L α_L A_NL α_NL (P_m_tr * B_m)
    (associationExclusionRadius 1 (pp k).1 (pp k).2 1 A_L α_L r)
    (associationExclusionRadius 1 (pp k).1 (pp k).2 1 A_NL α_NL r)
    (sinrLaplaceArg γ P_m_tr B_m G_m (pp k).1 (-(pp k).2) r)

theorem printedNegExpBackhaulLaplace_def
    (lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_m G_m γ : ℝ)
    (k : LinkState) (r : ℝ) :
    printedNegExpBackhaulLaplace lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_m G_m γ k r =
      let pp := tierPathParams A_L α_L A_NL α_NL
      tierExteriorShotNoiseLaplace lam_m β θ M m A_L α_L A_NL α_NL (P_m_tr * B_m)
        (associationExclusionRadius 1 (pp k).1 (pp k).2 1 A_L α_L r)
        (associationExclusionRadius 1 (pp k).1 (pp k).2 1 A_NL α_NL r)
        (sinrLaplaceArg γ P_m_tr B_m G_m (pp k).1 (-(pp k).2) r) := by rfl

/-- Printed eq. (19) conditional wireless backhaul SINR coverage `P_{bh,k}^{cov}(γ)` using
`printedNegExpBackhaulLaplace`. -/
noncomputable def printedNegExpBackhaulSubCoverage
    (lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_m G_m N₀ γ : ℝ) (k : LinkState) : ℝ :=
  if P_m_tr ≤ 0 then 0 else
    ∫ r in Ioi (0 : ℝ),
      Real.exp (-sinrLaplaceArg γ P_m_tr B_m G_m
        (tierPathParams A_L α_L A_NL α_NL k).1 (tierPathParams A_L α_L A_NL α_NL k).2 r * N₀) *
      printedNegExpBackhaulLaplace lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_m G_m γ k r *
      backhaulAssocSubDensity lam_m β A_L α_L A_NL α_NL k r

theorem printedNegExpBackhaulSubCoverage_def
    (lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_m G_m N₀ γ : ℝ) (k : LinkState) :
    printedNegExpBackhaulSubCoverage lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_m G_m N₀ γ k =
      if P_m_tr ≤ 0 then 0 else
        ∫ r in Ioi (0 : ℝ),
          Real.exp (-sinrLaplaceArg γ P_m_tr B_m G_m
            (tierPathParams A_L α_L A_NL α_NL k).1 (tierPathParams A_L α_L A_NL α_NL k).2 r *
              N₀) *
          printedNegExpBackhaulLaplace lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_m G_m γ k r *
          backhaulAssocSubDensity lam_m β A_L α_L A_NL α_NL k r := by rfl

/-- Total printed eq. (19) wireless backhaul SINR coverage probability summing LOS and NLOS. -/
noncomputable def printedNegExpBackhaulCoverage
    (lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_m G_m N₀ γ : ℝ) : ℝ :=
  ∑ k : LinkState,
    printedNegExpBackhaulSubCoverage lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_m G_m N₀ γ k

theorem printedNegExpBackhaulCoverage_def
    (lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_m G_m N₀ γ : ℝ) :
    printedNegExpBackhaulCoverage lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_m G_m N₀ γ =
      ∑ k : LinkState,
        printedNegExpBackhaulSubCoverage lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_m G_m N₀ γ
          k := by rfl

/-- Pointwise strict discrepancy on `1 < r`: replacing `r ^ α_k` by `r ^ (-α_k)` strictly inflates
the Laplace transform factor (`backhaulLaplace < printedNegExpBackhaulLaplace`). -/
theorem backhaulLaplace_lt_printedNegExp
    {lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_m G_m γ r : ℝ}
    (hlamm : 0 < lam_m) (hβ : 0 ≤ β) (hθ0 : 0 ≤ θ) (hθ2π : θ ≤ 2 * π)
    (hM : 0 < M) (hm : 0 ≤ m) (hAL : 0 < A_L) (hαL : 0 < α_L) (hANL : 0 < A_NL) (hαNL : 0 < α_NL)
    (hαL_exp : 0 < β ∨ 2 < α_L) (hαNL_exp : 2 < α_NL) (hmθ : 0 < m ∨ 0 < θ)
    (hPm : 0 < P_m_tr) (hBm : 0 < B_m) (hGm : 0 < G_m) (hγ : 0 < γ)
    (hr : 1 < r) (k : LinkState) :
    backhaulLaplace lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_m G_m γ k r <
      printedNegExpBackhaulLaplace lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_m G_m γ k r := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hAk : 0 < (tierPathParams A_L α_L A_NL α_NL k).1 := by
    cases k <;> simp [tierPathParams_los, tierPathParams_nlos, hAL, hANL]
  have hαk : 0 < (tierPathParams A_L α_L A_NL α_NL k).2 := by
    cases k <;> simp [tierPathParams_los, tierPathParams_nlos, hαL, hαNL]
  have hs_lt : sinrLaplaceArg γ P_m_tr B_m G_m (tierPathParams A_L α_L A_NL α_NL k).1
        (-(tierPathParams A_L α_L A_NL α_NL k).2) r <
      sinrLaplaceArg γ P_m_tr B_m G_m (tierPathParams A_L α_L A_NL α_NL k).1
        (tierPathParams A_L α_L A_NL α_NL k).2 r := by
    simp only [sinrLaplaceArg_def]
    refine div_lt_div_of_pos_right ?_ (by positivity)
    exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_exponent_lt hr (by linarith)) hγ
  have hs_nn : 0 ≤ sinrLaplaceArg γ P_m_tr B_m G_m (tierPathParams A_L α_L A_NL α_NL k).1
      (-(tierPathParams A_L α_L A_NL α_NL k).2) r :=
    sinrLaplaceArg_nonneg hγ.le hPm hBm hGm hAk hr0.le
  have hs'_nn : 0 ≤ sinrLaplaceArg γ P_m_tr B_m G_m (tierPathParams A_L α_L A_NL α_NL k).1
      (tierPathParams A_L α_L A_NL α_NL k).2 r :=
    sinrLaplaceArg_nonneg hγ.le hPm hBm hGm hAk hr0.le
  rw [backhaulLaplace_def, printedNegExpBackhaulLaplace_def]
  exact tierExteriorShotNoiseLaplace_strictAntiOn_s hlamm hβ hθ0 hθ2π hM hm hAL hANL.le
    (mul_pos hPm hBm)
    (associationExclusionRadius_pos zero_lt_one hAk zero_lt_one hAL hr0)
    (associationExclusionRadius_pos zero_lt_one hAk zero_lt_one hANL hr0)
    hαL_exp hαNL_exp hmθ hs_nn hs'_nn hs_lt

private theorem aestronglyMeasurable_printedBackhaulIntegrand
    {lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_m G_m N₀ γ : ℝ}
    (hAL : 0 ≤ A_L) (hANL : 0 ≤ A_NL) (k : LinkState) :
    AEStronglyMeasurable (fun r ↦
        Real.exp (-sinrLaplaceArg γ P_m_tr B_m G_m
          (tierPathParams A_L α_L A_NL α_NL k).1 (tierPathParams A_L α_L A_NL α_NL k).2 r * N₀) *
        printedNegExpBackhaulLaplace lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_m G_m γ k r *
        backhaulAssocSubDensity lam_m β A_L α_L A_NL α_NL k r)
      (volume.restrict (Ioi 0)) := by
  let pp := tierPathParams A_L α_L A_NL α_NL
  have hAk0 : 0 ≤ (pp k).1 := by cases k <;> simp [pp, hAL, hANL]
  have hs_pos : Measurable fun r : ℝ ↦
      sinrLaplaceArg γ P_m_tr B_m G_m (pp k).1 (pp k).2 r := by
    simp only [sinrLaplaceArg_def]
    exact (measurable_const.mul (measurable_id.pow_const _)).div_const _
  have hs_neg : Measurable fun r : ℝ ↦
      sinrLaplaceArg γ P_m_tr B_m G_m (pp k).1 (-(pp k).2) r := by
    simp only [sinrLaplaceArg_def]
    exact (measurable_const.mul (measurable_id.pow_const _)).div_const _
  have hRm (A_j α_j : ℝ) : Measurable fun r : ℝ ↦
      associationExclusionRadius 1 (pp k).1 (pp k).2 1 A_j α_j r := by
    simp_rw [associationExclusionRadius_def]
    exact measurable_const.mul (measurable_id.pow_const _)
  have hint_ae (G A_j α_j : ℝ) (j : LinkState) {R : ℝ → ℝ} (hRm_j : Measurable R)
      (hR0 : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ R r) :
      AEStronglyMeasurable
        (fun r ↦ ∫ u in Ioi (R r),
          exteriorLaplaceIntegrand (sinrLaplaceArg γ P_m_tr B_m G_m (pp k).1 (-(pp k).2) r)
            (P_m_tr * B_m) G A_j α_j β j u)
        (volume.restrict (Ioi 0)) := by
    let F : ℝ × ℝ → ℝ := fun z ↦
      if 0 < z.2 ∧ R z.1 < z.2 then
        exteriorLaplaceIntegrand (sinrLaplaceArg γ P_m_tr B_m G_m (pp k).1 (-(pp k).2) z.1)
          (P_m_tr * B_m) G A_j α_j β j z.2
      else 0
    have hFm : Measurable F := by
      have hs_snd : Measurable fun z : ℝ × ℝ ↦
          exteriorLaplaceIntegrand (sinrLaplaceArg γ P_m_tr B_m G_m (pp k).1 (-(pp k).2) z.1)
            (P_m_tr * B_m) G A_j α_j β j z.2 := by
        simp_rw [exteriorLaplaceIntegrand_def]
        have hx : Measurable fun z : ℝ × ℝ ↦
            sinrLaplaceArg γ P_m_tr B_m G_m (pp k).1 (-(pp k).2) z.1 *
              (P_m_tr * B_m) * G * A_j * z.2 ^ (-α_j) :=
          ((((hs_neg.comp measurable_fst).mul_const _).mul_const _).mul_const _).mul
            (measurable_snd.pow_const _)
        exact ((hx.div (measurable_const.add hx)).mul
          ((measurable_linkStateProb β j).comp measurable_snd)).mul measurable_snd
      exact Measurable.ite ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt (hRm_j.comp measurable_fst) measurable_snd)) hs_snd measurable_const
    have hsm_int : AEStronglyMeasurable (fun r : ℝ ↦ ∫ u : ℝ, F (r, u))
        (volume.restrict (Ioi 0)) :=
      (hFm.stronglyMeasurable.integral_prod_right' (ν := volume)).aestronglyMeasurable
    refine hsm_int.congr ((ae_restrict_mem measurableSet_Ioi).mono fun r hr ↦ ?_)
    have heq_ind : (fun u : ℝ ↦ F (r, u)) =
        (Ioi (R r)).indicator (exteriorLaplaceIntegrand
          (sinrLaplaceArg γ P_m_tr B_m G_m (pp k).1 (-(pp k).2) r)
          (P_m_tr * B_m) G A_j α_j β j) := by
      ext u
      by_cases hu : R r < u
      · have hu0 : 0 < u := (hR0 r hr).trans_lt hu
        simp [F, hu, hu0]
      · simp [F, hu]
    dsimp only; rw [heq_ind, integral_indicator measurableSet_Ioi]
  have hLap_ae : AEStronglyMeasurable (fun r ↦
      printedNegExpBackhaulLaplace lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_m G_m γ k r)
      (volume.restrict (Ioi 0)) := by
    simp_rw [printedNegExpBackhaulLaplace_def, tierExteriorShotNoiseLaplace_def]
    refine Finset.aestronglyMeasurable_fun_prod _ fun g _ ↦
      Real.continuous_exp.comp_aestronglyMeasurable (AEStronglyMeasurable.const_mul ?_ _)
    exact (hint_ae _ _ _ .los (hRm A_L α_L) fun r hr ↦
        associationExclusionRadius_nonneg zero_le_one hAk0 zero_le_one hAL hr.out.le).add
      (hint_ae _ _ _ .nlos (hRm A_NL α_NL) fun r hr ↦
        associationExclusionRadius_nonneg zero_le_one hAk0 zero_le_one hANL hr.out.le)
  have hdens_m : Measurable fun r ↦ backhaulAssocSubDensity lam_m β A_L α_L A_NL α_NL k r := by
    simp_rw [backhaulAssocSubDensity_def, thinnedStateVoidProb_def, thinnedStateVoidIntegral_def]
    have hV (k' : LinkState) : Measurable fun r : ℝ ↦
        Real.exp (-2 * π * lam_m * ∫ u in (0 : ℝ)..associationExclusionRadius
          1 (pp k).1 (pp k).2 1 (pp k').1 (pp k').2 r, u * linkStateProb β k' u) := by
      refine Real.continuous_exp.measurable.comp (measurable_const.mul ?_)
      have hI : Measurable fun R : ℝ ↦ ∫ u in (0 : ℝ)..R, u * linkStateProb β k' u :=
        (intervalIntegral.continuous_primitive (fun a b ↦
          (continuous_mul_linkStateProb_bh β k').intervalIntegrable a b) 0).measurable
      exact hI.comp (hRm (pp k').1 (pp k').2)
    exact (((measurable_const.mul measurable_id).mul (measurable_linkStateProb β k)).mul
      (Finset.measurable_prod _ fun k' _ ↦ hV k'))
  have hexp_m : Measurable fun r ↦ Real.exp (-sinrLaplaceArg γ P_m_tr B_m G_m
      (pp k).1 (pp k).2 r * N₀) :=
    Real.continuous_exp.measurable.comp (hs_pos.neg.mul_const N₀)
  exact (hexp_m.aestronglyMeasurable.mul hLap_ae).mul hdens_m.aestronglyMeasurable

private theorem integrableOn_printedBackhaulIntegrand
    {lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_m G_m N₀ γ : ℝ}
    (hlamm : 0 ≤ lam_m) (hβ : 0 ≤ β) (hθ0 : 0 ≤ θ) (hθ2π : θ ≤ 2 * π)
    (hM : 0 ≤ M) (hm : 0 ≤ m) (hAL : 0 < A_L) (hαL : 0 < α_L) (hANL : 0 < A_NL) (hαNL : 0 < α_NL)
    (hPm : 0 < P_m_tr) (hBm : 0 < B_m) (hGm : 0 < G_m) (hN0 : 0 ≤ N₀) (hγ : 0 ≤ γ)
    (k : LinkState) :
    IntegrableOn (fun r ↦
        Real.exp (-sinrLaplaceArg γ P_m_tr B_m G_m
          (tierPathParams A_L α_L A_NL α_NL k).1 (tierPathParams A_L α_L A_NL α_NL k).2 r * N₀) *
        printedNegExpBackhaulLaplace lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_m G_m γ k r *
        backhaulAssocSubDensity lam_m β A_L α_L A_NL α_NL k r)
      (Ioi 0) := by
  have hdens : IntegrableOn (backhaulAssocSubDensity lam_m β A_L α_L A_NL α_NL k) (Ioi 0) := by
    have heq : backhaulAssocSubDensity lam_m β A_L α_L A_NL α_NL k =
        tierAssocSubDensity 0 lam_m β 1 1 A_L α_L A_NL α_NL .mbs k :=
      funext (backhaulAssocSubDensity_eq_tierAssocSubDensity lam_m β A_L α_L A_NL α_NL k)
    rw [heq]
    rcases eq_or_lt_of_le hlamm with rfl | hlamm_pos
    · have hzero : tierAssocSubDensity 0 (0 : ℝ) β 1 1 A_L α_L A_NL α_NL .mbs k = 0 :=
        funext fun r ↦ by simp [tierAssocSubDensity_def]
      rw [hzero]
      exact integrableOn_zero
    · exact integrableOn_tierAssocSubDensity le_rfl hlamm_pos.le hβ one_pos one_pos hAL hαL
        hANL hαNL .mbs k
  refine hdens.mono' (aestronglyMeasurable_printedBackhaulIntegrand hAL.le hANL.le k)
    ((ae_restrict_mem measurableSet_Ioi).mono fun r (hr : 0 < r) ↦ ?_)
  have hAk : 0 < (tierPathParams A_L α_L A_NL α_NL k).1 := by
    cases k <;> simp [tierPathParams_los, tierPathParams_nlos, hAL, hANL]
  have hexp0 : 0 ≤ Real.exp (-sinrLaplaceArg γ P_m_tr B_m G_m
      (tierPathParams A_L α_L A_NL α_NL k).1 (tierPathParams A_L α_L A_NL α_NL k).2 r * N₀) :=
    (Real.exp_pos _).le
  have hexp1 : Real.exp (-sinrLaplaceArg γ P_m_tr B_m G_m
      (tierPathParams A_L α_L A_NL α_NL k).1 (tierPathParams A_L α_L A_NL α_NL k).2 r * N₀) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
      (sinrLaplaceArg_nonneg hγ hPm hBm hGm hAk hr.le)) hN0)
  have hLap0 : 0 ≤ printedNegExpBackhaulLaplace lam_m β θ M m A_L α_L A_NL α_NL
      P_m_tr B_m G_m γ k r := by
    rw [printedNegExpBackhaulLaplace_def]
    exact (tierExteriorShotNoiseLaplace_pos _ _ _ _ _ _ _ _ _ _ _ _ _).le
  have hLap1 : printedNegExpBackhaulLaplace lam_m β θ M m A_L α_L A_NL α_NL
      P_m_tr B_m G_m γ k r ≤ 1 := by
    rw [printedNegExpBackhaulLaplace_def]
    exact tierExteriorShotNoiseLaplace_le_one hlamm hβ hθ0 hθ2π hM hm hAL.le hANL.le
      (associationExclusionRadius_nonneg zero_le_one hAk.le zero_le_one hAL.le hr.le)
      (associationExclusionRadius_nonneg zero_le_one hAk.le zero_le_one hANL.le hr.le)
      (mul_nonneg hPm.le hBm.le) (sinrLaplaceArg_nonneg hγ hPm hBm hGm hAk hr.le)
  have hdens0 : 0 ≤ backhaulAssocSubDensity lam_m β A_L α_L A_NL α_NL k r := by
    rw [backhaulAssocSubDensity_eq_tierAssocSubDensity]
    exact tierAssocSubDensity_nonneg .mbs k (by simpa) hβ hr.le
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hexp0 hLap0) hdens0)]
  exact (mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right hexp0 hLap1).trans hexp1)
    hdens0).trans_eq (one_mul _)

private theorem tableII_RNL_bounds {r : ℝ} (hr50 : 50 ≤ r) (hr120 : r ≤ 120) :
    let R_NL := associationExclusionRadius 1 1e-10 2 1 1e-14 4 r
    R_NL = (1 / 10 : ℝ) * r ^ (1 / 2 : ℝ) ∧ (7 / 10 : ℝ) ≤ R_NL ∧ R_NL ≤ 11 / 10 := by
  have hr0 : 0 < r := by linarith
  have hRNL_eq : associationExclusionRadius 1 1e-10 2 1 1e-14 4 r =
      (1 / 10 : ℝ) * r ^ (1 / 2 : ℝ) := by
    rw [associationExclusionRadius_def]
    have hbase : (1 * 1e-14 / (1 * 1e-10) : ℝ) ^ (1 / (4 : ℝ)) = 1 / 10 := by
      rw [show (1 * 1e-14 / (1 * 1e-10) : ℝ) = (1 / 10 : ℝ) ^ (4 : ℕ) by norm_num,
        ← Real.rpow_natCast (1 / 10 : ℝ) 4, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [hbase, show (2 : ℝ) / 4 = 1 / 2 by norm_num]
  refine ⟨hRNL_eq, ?_, ?_⟩
  · rw [hRNL_eq]
    have hr_half : (7 : ℝ) ≤ r ^ (1 / 2 : ℝ) := by
      rw [show (7 : ℝ) = (49 : ℝ) ^ (1 / 2 : ℝ) by
        rw [show (49 : ℝ) = (7 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num]
      exact Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
    linarith
  · rw [hRNL_eq]
    have hr_half : r ^ (1 / 2 : ℝ) ≤ 11 := by
      rw [show (11 : ℝ) = (121 : ℝ) ^ (1 / 2 : ℝ) by
        rw [show (121 : ℝ) = (11 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num]
      exact Real.rpow_le_rpow hr0.le (by linarith) (by norm_num)
    linarith

private theorem printedNegExp_tableII_lower {P_m_tr r : ℝ}
    (hPm : 0 < P_m_tr) (hr50 : 50 ≤ r) (hr120 : r ≤ 120) :
    (0.9999 : ℝ) ≤ printedNegExpBackhaulLaplace 4e-5 2e-3 (π / 6) 10 (1 / 10)
      1e-10 2 1e-14 4 P_m_tr 5 100 10 .los r := by
  have hr0 : 0 < r := by linarith
  have hθ2π : π / 6 ≤ 2 * π := by linarith [Real.pi_pos]
  have hRL_eq : associationExclusionRadius 1 1e-10 2 1 1e-10 2 r = r :=
    associationExclusionRadius_self zero_lt_one (by norm_num) two_ne_zero r
  obtain ⟨_, hRNL_ge, _⟩ := tableII_RNL_bounds hr50 hr120
  let R_NL := associationExclusionRadius 1 1e-10 2 1 1e-14 4 r
  have hRNL_ge' : (7 / 10 : ℝ) ≤ R_NL := hRNL_ge
  have hRNL0 : 0 < R_NL := by linarith
  have hG_le (g : BeamGainPair) : beamGainValue 10 (1 / 10) g ≤ 100 := by
    cases g <;> simp only [beamGainValue_mainMain, beamGainValue_mainSide,
      beamGainValue_sideSide] <;> norm_num
  have hG_nn (g : BeamGainPair) : 0 ≤ beamGainValue 10 (1 / 10) g := by
    cases g <;> simp only [beamGainValue_mainMain, beamGainValue_mainSide,
      beamGainValue_sideSide] <;> norm_num
  have hs_nn := sinrLaplaceArg_nonneg (γ := 10) (P_serv := P_m_tr) (B_serv := 5)
    (G_serv := 100) (A_k := 1e-10) (α_k := -2) (r := r) (by norm_num) hPm
    (by norm_num) (by norm_num) (by norm_num) hr0.le
  have hI_bound (g : BeamGainPair) :
      (∫ u in Ioi r, exteriorLaplaceIntegrand
          (sinrLaplaceArg 10 P_m_tr 5 100 1e-10 (-2) r)
          (P_m_tr * 5) (beamGainValue 10 (1 / 10) g) 1e-10 2 2e-3 .los u) +
        (∫ u in Ioi R_NL, exteriorLaplaceIntegrand
          (sinrLaplaceArg 10 P_m_tr 5 100 1e-10 (-2) r)
          (P_m_tr * 5) (beamGainValue 10 (1 / 10) g) 1e-14 4 2e-3 .nlos u) ≤ 0.05 := by
    have hr_inv : r ^ (-2 : ℝ) ≤ (1 / 2500 : ℝ) := by
      rw [Real.rpow_neg hr0.le, show r ^ (2 : ℝ) = r ^ (2 : ℕ) by norm_cast,
        inv_le_iff_one_le_mul₀ (by positivity)]
      nlinarith
    have hL_ub : (∫ u in Ioi r, exteriorLaplaceIntegrand
        (sinrLaplaceArg 10 P_m_tr 5 100 1e-10 (-2) r)
        (P_m_tr * 5) (beamGainValue 10 (1 / 10) g) 1e-10 2 2e-3 .los u) ≤ 0.04 := by
      have hIntL : IntegrableOn (exteriorLaplaceIntegrand
          (sinrLaplaceArg 10 P_m_tr 5 100 1e-10 (-2) r)
          (P_m_tr * 5) (beamGainValue 10 (1 / 10) g) 1e-10 2 2e-3 .los) (Ioi r) :=
        integrableOn_exteriorLaplaceIntegrand hs_nn (mul_nonneg hPm.le (by norm_num))
          (hG_nn g) (by norm_num) (by norm_num) hr0 .los (Or.inl (by norm_num))
      have hmaj : IntegrableOn (fun u : ℝ ↦ (1 / 12500 : ℝ) * Real.exp (-2e-3 * u)) (Ioi 0) :=
        (integrableOn_exp_mul_Ioi (by norm_num : (-2e-3 : ℝ) < 0) 0).const_mul (1 / 12500 : ℝ)
      have hpt (u : ℝ) (hu : u ∈ Ioi r) : exteriorLaplaceIntegrand
          (sinrLaplaceArg 10 P_m_tr 5 100 1e-10 (-2) r)
          (P_m_tr * 5) (beamGainValue 10 (1 / 10) g) 1e-10 2 2e-3 .los u ≤
          (1 / 12500 : ℝ) * Real.exp (-2e-3 * u) := by
        have hu0 : 0 < u := hr0.trans hu
        have hu50 : 50 ≤ u := hr50.trans hu.out.le
        rw [exteriorLaplaceIntegrand_def, linkStateProb_los, sinrLaplaceArg_def]
        have hx_eq : ((10 : ℝ) * r ^ (-2 : ℝ)) / (P_m_tr * 5 * 100 * 1e-10) *
            (P_m_tr * 5) * beamGainValue 10 (1 / 10) g * 1e-10 * u ^ (-2 : ℝ) =
            ((beamGainValue 10 (1 / 10) g / 10 : ℝ) * r ^ (-2 : ℝ)) * u ^ (-2 : ℝ) := by
          field_simp [hPm.ne']; ring
        have hx_le : ((10 : ℝ) * r ^ (-2 : ℝ)) / (P_m_tr * 5 * 100 * 1e-10) *
            (P_m_tr * 5) * beamGainValue 10 (1 / 10) g * 1e-10 * u ^ (-2 : ℝ) ≤
            (1 / 250 : ℝ) * u ^ (-2 : ℝ) := by
          rw [hx_eq]
          have hg10 : beamGainValue 10 (1 / 10) g / 10 ≤ 10 := by linarith [hG_le g]
          have hcoeff : (beamGainValue 10 (1 / 10) g / 10 : ℝ) * r ^ (-2 : ℝ) ≤ 1 / 250 :=
            (mul_le_mul hg10 hr_inv (Real.rpow_nonneg hr0.le _) (by norm_num)).trans (by norm_num)
          exact mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hu0.le _)
        have hg_nn : 0 ≤ beamGainValue 10 (1 / 10) g := hG_nn g
        have hx_nn : 0 ≤ ((10 : ℝ) * r ^ (-2 : ℝ)) / (P_m_tr * 5 * 100 * 1e-10) *
            (P_m_tr * 5) * beamGainValue 10 (1 / 10) g * 1e-10 * u ^ (-2 : ℝ) := by positivity
        have hdiv_le :
            (((10 : ℝ) * r ^ (-2 : ℝ)) / (P_m_tr * 5 * 100 * 1e-10) *
              (P_m_tr * 5) * beamGainValue 10 (1 / 10) g * 1e-10 * u ^ (-2 : ℝ)) /
            (1 + ((10 : ℝ) * r ^ (-2 : ℝ)) / (P_m_tr * 5 * 100 * 1e-10) *
              (P_m_tr * 5) * beamGainValue 10 (1 / 10) g * 1e-10 * u ^ (-2 : ℝ)) ≤
            (1 / 250 : ℝ) * u ^ (-2 : ℝ) :=
          (div_le_self hx_nn (by linarith)).trans hx_le
        have hu_inv : u ^ (-2 : ℝ) * u ≤ 1 / 50 := by
          rw [Real.rpow_neg hu0.le, show u ^ (2 : ℝ) = u * u by norm_cast; ring,
            mul_inv, mul_assoc, inv_mul_cancel₀ hu0.ne', mul_one, inv_le_iff_one_le_mul₀ hu0]
          linarith
        calc _ ≤ ((1 / 250 : ℝ) * u ^ (-2 : ℝ)) * Real.exp (-2e-3 * u) * u :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdiv_le (Real.exp_pos _).le)
                hu0.le
          _ = (1 / 250 : ℝ) * (u ^ (-2 : ℝ) * u) * Real.exp (-2e-3 * u) := by ring
          _ ≤ (1 / 250 : ℝ) * (1 / 50 : ℝ) * Real.exp (-2e-3 * u) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu_inv (by norm_num))
                (Real.exp_pos _).le
          _ = (1 / 12500 : ℝ) * Real.exp (-2e-3 * u) := by norm_num
      have h1 := setIntegral_mono_on hIntL (hmaj.mono_set (Ioi_subset_Ioi hr0.le))
        measurableSet_Ioi hpt
      have h2 := setIntegral_mono_set hmaj ((ae_restrict_mem measurableSet_Ioi).mono
        fun u _ ↦ mul_nonneg (by norm_num) (Real.exp_pos _).le)
        (Filter.Eventually.of_forall (Ioi_subset_Ioi hr0.le))
      have h3 : (∫ u in Ioi (0 : ℝ), (1 / 12500 : ℝ) * Real.exp (-2e-3 * u)) = 0.04 := by
        rw [integral_const_mul]
        have hint_exp : (∫ u in Ioi (0 : ℝ), Real.exp (-2e-3 * u)) = 500 := by
          have hg := integral_exp_neg_mul_rpow (p := 1) (b := 2e-3) one_pos (by norm_num)
          norm_num [Real.Gamma_two] at hg
          rw [show (fun u : ℝ ↦ Real.exp (-2e-3 * u)) = fun x : ℝ ↦ Real.exp (-(1 / 500 * x)) by
            ext x; congr 1; ring]
          exact hg
        rw [hint_exp]; norm_num
      linarith
    have hNL_ub : (∫ u in Ioi R_NL, exteriorLaplaceIntegrand
        (sinrLaplaceArg 10 P_m_tr 5 100 1e-10 (-2) r)
        (P_m_tr * 5) (beamGainValue 10 (1 / 10) g) 1e-14 4 2e-3 .nlos u) ≤ 0.01 := by
      have hIntNL : IntegrableOn (exteriorLaplaceIntegrand
          (sinrLaplaceArg 10 P_m_tr 5 100 1e-10 (-2) r)
          (P_m_tr * 5) (beamGainValue 10 (1 / 10) g) 1e-14 4 2e-3 .nlos) (Ioi R_NL) :=
        integrableOn_exteriorLaplaceIntegrand hs_nn (mul_nonneg hPm.le (by norm_num))
          (hG_nn g) (by norm_num) (by norm_num) hRNL0 .nlos (by norm_num)
      have hmaj : IntegrableOn (fun u : ℝ ↦ (1 / 2.5e6 : ℝ) * u ^ (-3 : ℝ)) (Ioi R_NL) :=
        (integrableOn_Ioi_rpow_of_lt (by norm_num) hRNL0).const_mul _
      have hpt (u : ℝ) (hu : u ∈ Ioi R_NL) : exteriorLaplaceIntegrand
          (sinrLaplaceArg 10 P_m_tr 5 100 1e-10 (-2) r)
          (P_m_tr * 5) (beamGainValue 10 (1 / 10) g) 1e-14 4 2e-3 .nlos u ≤
          (1 / 2.5e6 : ℝ) * u ^ (-3 : ℝ) := by
        have hu0 : 0 < u := lt_trans hRNL0 hu
        rw [exteriorLaplaceIntegrand_def, sinrLaplaceArg_def]
        have hx_eq : ((10 : ℝ) * r ^ (-2 : ℝ)) / (P_m_tr * 5 * 100 * 1e-10) *
            (P_m_tr * 5) * beamGainValue 10 (1 / 10) g * 1e-14 * u ^ (-4 : ℝ) =
            ((beamGainValue 10 (1 / 10) g * 1e-5 : ℝ) * r ^ (-2 : ℝ)) * u ^ (-4 : ℝ) := by
          field_simp [hPm.ne']; ring
        have hx_le : ((10 : ℝ) * r ^ (-2 : ℝ)) / (P_m_tr * 5 * 100 * 1e-10) *
            (P_m_tr * 5) * beamGainValue 10 (1 / 10) g * 1e-14 * u ^ (-4 : ℝ) ≤
            (1 / 2.5e6 : ℝ) * u ^ (-4 : ℝ) := by
          rw [hx_eq]
          have h1e3 : beamGainValue 10 (1 / 10) g * 1e-5 ≤ (1e-3 : ℝ) := by linarith [hG_le g]
          have hcoeff : (beamGainValue 10 (1 / 10) g * 1e-5 : ℝ) * r ^ (-2 : ℝ) ≤ 1 / 2.5e6 :=
            (mul_le_mul h1e3 hr_inv (Real.rpow_nonneg hr0.le _) (by norm_num)).trans (by norm_num)
          exact mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hu0.le _)
        have hg_nn : 0 ≤ beamGainValue 10 (1 / 10) g := hG_nn g
        have hx_nn : 0 ≤ ((10 : ℝ) * r ^ (-2 : ℝ)) / (P_m_tr * 5 * 100 * 1e-10) *
            (P_m_tr * 5) * beamGainValue 10 (1 / 10) g * 1e-14 * u ^ (-4 : ℝ) := by positivity
        have hdiv_le :
            (((10 : ℝ) * r ^ (-2 : ℝ)) / (P_m_tr * 5 * 100 * 1e-10) *
              (P_m_tr * 5) * beamGainValue 10 (1 / 10) g * 1e-14 * u ^ (-4 : ℝ)) /
            (1 + ((10 : ℝ) * r ^ (-2 : ℝ)) / (P_m_tr * 5 * 100 * 1e-10) *
              (P_m_tr * 5) * beamGainValue 10 (1 / 10) g * 1e-14 * u ^ (-4 : ℝ)) ≤
            (1 / 2.5e6 : ℝ) * u ^ (-4 : ℝ) :=
          (div_le_self hx_nn (by linarith)).trans hx_le
        have hP1 := linkStateProb_le_one (by norm_num : (0 : ℝ) ≤ 2e-3) hu0.le .nlos
        have hu3 : u ^ (-4 : ℝ) * u = u ^ (-3 : ℝ) := by
          rw [show (-3 : ℝ) = -4 + 1 by norm_num, Real.rpow_add hu0, Real.rpow_one]
        calc _ ≤ ((1 / 2.5e6 : ℝ) * u ^ (-4 : ℝ)) * 1 * u :=
              mul_le_mul_of_nonneg_right (mul_le_mul hdiv_le hP1
                (linkStateProb_nonneg (by norm_num) hu0.le .nlos) (by positivity)) hu0.le
          _ = (1 / 2.5e6 : ℝ) * u ^ (-3 : ℝ) := by rw [mul_one, mul_assoc, hu3]
      have h1 := setIntegral_mono_on hIntNL hmaj measurableSet_Ioi hpt
      have h2 : (∫ u in Ioi R_NL, (1 / 2.5e6 : ℝ) * u ^ (-3 : ℝ)) ≤ 0.01 := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hRNL0]
        have hR2 : R_NL ^ (-3 + 1 : ℝ) ≤ (7 / 10 : ℝ) ^ (-2 : ℝ) := by
          rw [show (-3 + 1 : ℝ) = -2 by norm_num, Real.rpow_neg hRNL0.le,
            Real.rpow_neg (by norm_num)]
          exact inv_anti₀ (by norm_num) (Real.rpow_le_rpow (by norm_num) hRNL_ge' (by norm_num))
        have hR2_num : (7 / 10 : ℝ) ^ (-2 : ℝ) = 100 / 49 := by
          rw [Real.rpow_neg (by norm_num), show (7 / 10 : ℝ) ^ (2 : ℝ) = 49 / 100 by norm_num]
          norm_num
        rw [show -R_NL ^ (-3 + 1 : ℝ) / (-3 + 1) = R_NL ^ (-3 + 1 : ℝ) / 2 by ring]
        have hR2' : R_NL ^ (-3 + 1 : ℝ) ≤ 100 / 49 := hR2.trans_eq hR2_num
        linarith
      linarith
    linarith
  rw [printedNegExpBackhaulLaplace_def, tierExteriorShotNoiseLaplace_def]
  simp only [tierPathParams_los]
  rw [← Real.exp_sum]
  refine (show (0.9999 : ℝ) ≤ Real.exp (-1e-4 : ℝ) by
    linarith [Real.add_one_le_exp (-1e-4 : ℝ)]).trans (Real.exp_le_exp.mpr ?_)
  have hsum_bd :
      ∑ g : BeamGainPair, (-2 * π * 4e-5 * beamGainProb (π / 6) g * 0.05 : ℝ) ≤
      ∑ g : BeamGainPair, (-2 * π * 4e-5 * beamGainProb (π / 6) g *
        ((∫ u in Ioi r, exteriorLaplaceIntegrand
            (sinrLaplaceArg 10 P_m_tr 5 100 1e-10 (-2) r)
            (P_m_tr * 5) (beamGainValue 10 (1 / 10) g) 1e-10 2 2e-3 .los u) +
         ∫ u in Ioi R_NL, exteriorLaplaceIntegrand
            (sinrLaplaceArg 10 P_m_tr 5 100 1e-10 (-2) r)
            (P_m_tr * 5) (beamGainValue 10 (1 / 10) g) 1e-14 4 2e-3 .nlos u)) := by
    refine Finset.sum_le_sum fun g _ ↦ ?_
    have hc_nn : 0 ≤ 2 * π * 4e-5 * beamGainProb (π / 6) g :=
      mul_nonneg (by positivity) (beamGainProb_nonneg (by positivity) hθ2π g)
    nlinarith [hI_bound g]
  have hsum_eval :
      (∑ g : BeamGainPair, (-2 * π * 4e-5 * beamGainProb (π / 6) g * 0.05 : ℝ)) =
        -2 * π * 4e-5 * 0.05 := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, sum_beamGainProb, mul_one]
  have hpi_bd : (-1e-4 : ℝ) ≤ -2 * π * 4e-5 * 0.05 := by linarith [Real.pi_lt_d2]
  dsimp only [R_NL] at hsum_bd
  rw [hRL_eq]; linarith

private theorem backhaulLaplace_tableII_upper {P_m_tr r : ℝ}
    (hPm : 0 < P_m_tr) (hr50 : 50 ≤ r) (hr120 : r ≤ 120) :
    backhaulLaplace 4e-5 2e-3 (π / 6) 10 (1 / 10) 1e-10 2 1e-14 4 P_m_tr 5 100 10 .los r ≤
      0.9977 := by
  have hr0 : 0 < r := by linarith
  have hθ2π : π / 6 ≤ 2 * π := by linarith [Real.pi_pos]
  have hRL_eq : associationExclusionRadius 1 1e-10 2 1 1e-10 2 r = r :=
    associationExclusionRadius_self zero_lt_one (by norm_num) two_ne_zero r
  obtain ⟨_, hRNL_ge, _⟩ := tableII_RNL_bounds hr50 hr120
  let R_NL := associationExclusionRadius 1 1e-10 2 1 1e-14 4 r
  have hRNL0 : 0 < R_NL := by
    have : (7 / 10 : ℝ) ≤ R_NL := hRNL_ge
    linarith
  have hG_nn (g : BeamGainPair) : 0 ≤ beamGainValue 10 (1 / 10) g := by
    cases g <;> simp only [beamGainValue_mainMain, beamGainValue_mainSide,
      beamGainValue_sideSide] <;> norm_num
  have hs_nn := sinrLaplaceArg_nonneg (γ := 10) (P_serv := P_m_tr) (B_serv := 5)
    (G_serv := 100) (A_k := 1e-10) (α_k := 2) (r := r) (by norm_num) hPm
    (by norm_num) (by norm_num) (by norm_num) hr0.le
  let f : BeamGainPair → ℝ := fun g ↦ Real.exp (-2 * π * 4e-5 * beamGainProb (π / 6) g *
    ((∫ u in Ioi r, exteriorLaplaceIntegrand (sinrLaplaceArg 10 P_m_tr 5 100 1e-10 2 r)
        (P_m_tr * 5) (beamGainValue 10 (1 / 10) g) 1e-10 2 2e-3 .los u) +
     ∫ u in Ioi R_NL, exteriorLaplaceIntegrand (sinrLaplaceArg 10 P_m_tr 5 100 1e-10 2 r)
        (P_m_tr * 5) (beamGainValue 10 (1 / 10) g) 1e-14 4 2e-3 .nlos u))
  have hf_nonneg (g : BeamGainPair) : 0 ≤ f g := (Real.exp_pos _).le
  have hf_le1 (g : BeamGainPair) : f g ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hI1 : 0 ≤ ∫ u in Ioi r, exteriorLaplaceIntegrand
        (sinrLaplaceArg 10 P_m_tr 5 100 1e-10 2 r)
        (P_m_tr * 5) (beamGainValue 10 (1 / 10) g) 1e-10 2 2e-3 .los u :=
      setIntegral_nonneg measurableSet_Ioi fun u hu ↦
        exteriorLaplaceIntegrand_nonneg hs_nn (mul_nonneg hPm.le (by norm_num)) (hG_nn g)
          (by norm_num) (by norm_num) (hr0.trans hu).le .los
    have hI2 : 0 ≤ ∫ u in Ioi R_NL, exteriorLaplaceIntegrand
        (sinrLaplaceArg 10 P_m_tr 5 100 1e-10 2 r)
        (P_m_tr * 5) (beamGainValue 10 (1 / 10) g) 1e-14 4 2e-3 .nlos u :=
      setIntegral_nonneg measurableSet_Ioi fun u hu ↦
        exteriorLaplaceIntegrand_nonneg hs_nn (mul_nonneg hPm.le (by norm_num)) (hG_nn g)
          (by norm_num) (by norm_num) (hRNL0.le.trans hu.out.le) .nlos
    have hp_nn : 0 ≤ 2 * π * 4e-5 * beamGainProb (π / 6) g :=
      mul_nonneg (by positivity) (beamGainProb_nonneg (by positivity) hθ2π g)
    nlinarith
  have hdrop : (∏ g : BeamGainPair, f g) ≤ f .mainMain := by
    have hG : (Finset.univ : Finset BeamGainPair) = {.mainMain, .mainSide, .sideSide} := rfl
    rw [hG, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have h12 : f .mainSide * f .sideSide ≤ 1 :=
      (mul_le_of_le_one_right (hf_nonneg .mainSide) (hf_le1 .sideSide)).trans (hf_le1 .mainSide)
    exact mul_le_of_le_one_right (hf_nonneg .mainMain) h12
  have hI_mm_lb : (1392 : ℝ) ≤ ∫ u in Ioi r, exteriorLaplaceIntegrand
      (sinrLaplaceArg 10 P_m_tr 5 100 1e-10 2 r)
      (P_m_tr * 5) (beamGainValue 10 (1 / 10) .mainMain) 1e-10 2 2e-3 .los u := by
    have hIntL : IntegrableOn (exteriorLaplaceIntegrand
        (sinrLaplaceArg 10 P_m_tr 5 100 1e-10 2 r)
        (P_m_tr * 5) (beamGainValue 10 (1 / 10) .mainMain) 1e-10 2 2e-3 .los) (Ioi r) :=
      integrableOn_exteriorLaplaceIntegrand hs_nn (mul_nonneg hPm.le (by norm_num))
        (hG_nn .mainMain) (by norm_num) (by norm_num) hr0 .los (Or.inl (by norm_num))
    have hsub_set : Ioc r (2 * r) ⊆ Ioi r := fun _ hu ↦ hu.1
    have hmono_set := setIntegral_mono_set hIntL
      ((ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦
        exteriorLaplaceIntegrand_nonneg hs_nn (mul_nonneg hPm.le (by norm_num))
          (hG_nn .mainMain) (by norm_num) (by norm_num) (hr0.trans hu).le .los)
      (Filter.Eventually.of_forall hsub_set)
    have hlow_pt (u : ℝ) (hu : u ∈ Ioc r (2 * r)) :
        (13 / 35 : ℝ) * u ≤ exteriorLaplaceIntegrand
          (sinrLaplaceArg 10 P_m_tr 5 100 1e-10 2 r)
          (P_m_tr * 5) (beamGainValue 10 (1 / 10) .mainMain) 1e-10 2 2e-3 .los u := by
      have hu0 : 0 < u := hr0.trans hu.1
      rw [exteriorLaplaceIntegrand_def, linkStateProb_los, sinrLaplaceArg_def,
        beamGainValue_mainMain]
      have hx_eq : ((10 : ℝ) * r ^ (2 : ℝ)) / (P_m_tr * 5 * 100 * 1e-10) *
          (P_m_tr * 5) * (10 * 10) * 1e-10 * u ^ (-2 : ℝ) = 10 * (r ^ 2 / u ^ 2) := by
        rw [Real.rpow_neg hu0.le]; norm_cast; field_simp [hPm.ne', hu0.ne']; ring
      have hu_sq_le : u ^ 2 ≤ 4 * r ^ 2 := by nlinarith [hu.1, hu.2]
      have hdiv : (1 : ℝ) / 4 ≤ r ^ 2 / u ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hu0)]; nlinarith
      have hx_val_ge : (5 / 2 : ℝ) ≤ ((10 : ℝ) * r ^ (2 : ℝ)) / (P_m_tr * 5 * 100 * 1e-10) *
          (P_m_tr * 5) * (10 * 10) * 1e-10 * u ^ (-2 : ℝ) := by
        rw [hx_eq]; linarith
      have hfrac_ge : (5 / 7 : ℝ) ≤
          (((10 : ℝ) * r ^ (2 : ℝ)) / (P_m_tr * 5 * 100 * 1e-10) *
            (P_m_tr * 5) * (10 * 10) * 1e-10 * u ^ (-2 : ℝ)) /
          (1 + ((10 : ℝ) * r ^ (2 : ℝ)) / (P_m_tr * 5 * 100 * 1e-10) *
            (P_m_tr * 5) * (10 * 10) * 1e-10 * u ^ (-2 : ℝ)) := by
        rw [le_div_iff₀ (by linarith)]; nlinarith
      have hexp_ge : (13 / 25 : ℝ) ≤ Real.exp (-2e-3 * u) :=
        (show (13 / 25 : ℝ) ≤ (-2e-3 * u) + 1 by linarith [hu.2]).trans (Real.add_one_le_exp _)
      have hmul := mul_le_mul hfrac_ge hexp_ge (by norm_num) (by linarith)
      have heq_1335 : (5 / 7 : ℝ) * (13 / 25) = 13 / 35 := by norm_num
      rw [heq_1335] at hmul
      nlinarith
    have hlin : IntegrableOn (fun u : ℝ ↦ (13 / 35 : ℝ) * u) (Ioc r (2 * r)) :=
      (continuous_const.mul continuous_id).continuousOn.integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    have h35 := setIntegral_mono_on hlin (hIntL.mono_set hsub_set) measurableSet_Ioc hlow_pt
    have hid_val : (∫ u in Ioc r (2 * r), (13 / 35 : ℝ) * u) = (39 / 70 : ℝ) * r ^ 2 := by
      rw [← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_const_mul,
        integral_id]
      ring
    have hr2_ge : (2500 : ℝ) ≤ r ^ 2 := by nlinarith
    linarith
  have hI_mm_nl : 0 ≤ ∫ u in Ioi R_NL, exteriorLaplaceIntegrand
      (sinrLaplaceArg 10 P_m_tr 5 100 1e-10 2 r)
      (P_m_tr * 5) (beamGainValue 10 (1 / 10) .mainMain) 1e-14 4 2e-3 .nlos u :=
    setIntegral_nonneg measurableSet_Ioi fun u hu ↦ exteriorLaplaceIntegrand_nonneg hs_nn
      (mul_nonneg hPm.le (by norm_num)) (hG_nn .mainMain) (by norm_num) (by norm_num)
      (hRNL0.le.trans hu.out.le) .nlos
  have hprob_mm : beamGainProb (π / 6) .mainMain = 1 / 144 := by
    simp only [beamGainProb_mainMain]; field_simp [Real.pi_ne_zero]; ring
  have hexp_mm : f .mainMain ≤ Real.exp (-0.00232 : ℝ) := by
    refine Real.exp_le_exp.mpr ?_
    rw [hprob_mm]
    have hpi3 : (3 : ℝ) ≤ π := Real.pi_gt_three.le
    have hsum_ge : (1392 : ℝ) ≤ (∫ u in Ioi r, exteriorLaplaceIntegrand
        (sinrLaplaceArg 10 P_m_tr 5 100 1e-10 2 r)
        (P_m_tr * 5) (beamGainValue 10 (1 / 10) .mainMain) 1e-10 2 2e-3 .los u) +
      ∫ u in Ioi R_NL, exteriorLaplaceIntegrand
        (sinrLaplaceArg 10 P_m_tr 5 100 1e-10 2 r)
        (P_m_tr * 5) (beamGainValue 10 (1 / 10) .mainMain) 1e-14 4 2e-3 .nlos u := by
      linarith
    have hcoef : (2 : ℝ) * 3 * 4e-5 * (1 / 144) ≤ 2 * π * 4e-5 * (1 / 144) := by nlinarith
    have hmul_ge := mul_le_mul hcoef hsum_ge (by norm_num) (by positivity)
    linarith
  have hexp_num : Real.exp (-0.00232 : ℝ) ≤ 0.9977 := by
    have h1 : (0.00232 : ℝ) + 1 ≤ Real.exp 0.00232 := Real.add_one_le_exp _
    rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
    nlinarith
  rw [backhaulLaplace_def, tierExteriorShotNoiseLaplace_def]
  simp only [tierPathParams_los, hRL_eq]
  exact hdrop.trans (hexp_mm.trans hexp_num)

private theorem backhaulAssocSubDensity_tableII_lower {P_m_tr r : ℝ}
    (hPm : 600 ≤ P_m_tr) (hr50 : 50 ≤ r) (hr120 : r ≤ 120) :
    (0.995 : ℝ) ≤ Real.exp (-sinrLaplaceArg 10 P_m_tr 5 100 1e-10 2 r * 1e-12) ∧
      (0.001 : ℝ) ≤ backhaulAssocSubDensity 4e-5 2e-3 1e-10 2 1e-14 4 .los r := by
  have hr0 : 0 < r := by linarith
  have hRL_eq : associationExclusionRadius 1 1e-10 2 1 1e-10 2 r = r :=
    associationExclusionRadius_self zero_lt_one (by norm_num) two_ne_zero r
  obtain ⟨_, hRNL_ge, hRNL_le⟩ := tableII_RNL_bounds hr50 hr120
  let R_NL := associationExclusionRadius 1 1e-10 2 1 1e-14 4 r
  have hRNL_le' : R_NL ≤ 11 / 10 := hRNL_le
  have hRNL0 : 0 < R_NL := by
    have : (7 / 10 : ℝ) ≤ R_NL := hRNL_ge
    linarith
  refine ⟨?_, ?_⟩
  · simp only [sinrLaplaceArg_def]
    have hsN : (10 : ℝ) * r ^ (2 : ℝ) / (P_m_tr * 5 * 100 * 1e-10) * 1e-12 ≤ 0.005 := by
      have hr2 : r ^ (2 : ℝ) ≤ 14400 := by
        rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]; nlinarith
      have hden : (3e-5 : ℝ) ≤ P_m_tr * 5 * 100 * 1e-10 := by nlinarith
      rw [show (10 : ℝ) * r ^ (2 : ℝ) / (P_m_tr * 5 * 100 * 1e-10) * 1e-12 =
          (10 * r ^ (2 : ℝ) * 1e-12) / (P_m_tr * 5 * 100 * 1e-10) by ring,
        div_le_iff₀ (by linarith)]
      nlinarith
    exact (show (0.995 : ℝ) ≤ (-((10 : ℝ) * r ^ (2 : ℝ) / (P_m_tr * 5 * 100 * 1e-10)) *
      1e-12) + 1 by linarith).trans (Real.add_one_le_exp _)
  · rw [backhaulAssocSubDensity_def]
    have hK : (Finset.univ : Finset LinkState) = {.los, .nlos} := rfl
    rw [hK, Finset.prod_insert (by decide), Finset.prod_singleton,
      tierPathParams_los, tierPathParams_nlos, hRL_eq]
    have hpre : (0.012 : ℝ) ≤ 2 * π * 4e-5 * r := by nlinarith [Real.pi_gt_three]
    have hpl : (0.76 : ℝ) ≤ linkStateProb 2e-3 .los r := by
      rw [linkStateProb_los]
      exact (show (0.76 : ℝ) ≤ (-2e-3 * r) + 1 by linarith).trans (Real.add_one_le_exp _)
    have hVL : (1 / 8 : ℝ) ≤ thinnedStateVoidProb 4e-5 2e-3 .los r := by
      rw [thinnedStateVoidProb_def]
      have hInt_le : thinnedStateVoidIntegral 2e-3 .los r ≤ r ^ 2 / 2 := by
        linarith [thinnedStateVoidIntegral_los_add_nlos 2e-3 r,
          thinnedStateVoidIntegral_nonneg (by norm_num : (0 : ℝ) ≤ 2e-3) hr0.le .nlos]
      have harg : -2 ≤ -2 * π * 4e-5 * thinnedStateVoidIntegral 2e-3 .los r := by
        have hpi : π ≤ 3.15 := Real.pi_lt_d2.le
        have hr2 : r ^ 2 / 2 ≤ 7200 := by nlinarith
        have hmul : 2 * π * 4e-5 * thinnedStateVoidIntegral 2e-3 .los r ≤ 2 * 3.15 * 4e-5 * 7200 :=
          mul_le_mul (by linarith) (hInt_le.trans hr2)
            (thinnedStateVoidIntegral_nonneg (by norm_num) hr0.le .los) (by norm_num)
        linarith
      have hexp2 : (1 / 8 : ℝ) ≤ Real.exp (-2 : ℝ) := by
        rw [show (-2 : ℝ) = -((2 : ℕ) * (1 : ℝ)) by norm_num, Real.exp_neg, Real.exp_nat_mul,
          inv_eq_one_div, le_div_iff₀ (pow_pos (Real.exp_pos 1) 2)]
        have he : Real.exp 1 ≤ 2.8 := by linarith [Real.exp_one_lt_d9]
        nlinarith [Real.exp_pos 1]
      exact hexp2.trans (Real.exp_le_exp.mpr harg)
    have hVNL : (0.99 : ℝ) ≤ thinnedStateVoidProb 4e-5 2e-3 .nlos R_NL := by
      rw [thinnedStateVoidProb_def]
      have hInt_le : thinnedStateVoidIntegral 2e-3 .nlos R_NL ≤ R_NL ^ 2 / 2 := by
        linarith [thinnedStateVoidIntegral_los_add_nlos 2e-3 R_NL,
          thinnedStateVoidIntegral_nonneg (by norm_num : (0 : ℝ) ≤ 2e-3) hRNL0.le .los]
      have harg : -0.01 ≤ -2 * π * 4e-5 * thinnedStateVoidIntegral 2e-3 .nlos R_NL := by
        have hpi : π ≤ 3.15 := Real.pi_lt_d2.le
        have hr2 : R_NL ^ 2 / 2 ≤ 1 := by nlinarith
        have hmul : 2 * π * 4e-5 * thinnedStateVoidIntegral 2e-3 .nlos R_NL ≤ 2 * 3.15 * 4e-5 * 1 :=
          mul_le_mul (by linarith) (hInt_le.trans hr2)
            (thinnedStateVoidIntegral_nonneg (by norm_num) hRNL0.le .nlos) (by norm_num)
        linarith
      exact (show (0.99 : ℝ) ≤ (-0.01 : ℝ) + 1 by norm_num).trans
        ((Real.add_one_le_exp _).trans (Real.exp_le_exp.mpr harg))
    have h1 : (0.012 : ℝ) * 0.76 ≤ 2 * π * 4e-5 * r * linkStateProb 2e-3 .los r :=
      mul_le_mul hpre hpl (by norm_num) (by positivity)
    have h2 : (1 / 8 : ℝ) * 0.99 ≤
        thinnedStateVoidProb 4e-5 2e-3 .los r * thinnedStateVoidProb 4e-5 2e-3 .nlos R_NL :=
      mul_le_mul hVL hVNL (by norm_num) (thinnedStateVoidProb_pos _ _ _ _).le
    dsimp only [R_NL] at h2
    exact (show (0.001 : ℝ) ≤ (0.012 * 0.76) * ((1 / 8) * 0.99) by norm_num).trans
      (mul_le_mul h1 h2 (by norm_num) (mul_nonneg (by positivity) (linkStateProb_nonneg
        (by norm_num) hr0.le .los)))

private theorem backhaulCoverage_head_tableII_bound {P_m_tr : ℝ} (hPm : 0 < P_m_tr)
    (hintAct : ∀ k : LinkState, IntegrableOn (fun r ↦
      Real.exp (-sinrLaplaceArg 10 P_m_tr 5 100
        (tierPathParams 1e-10 2 1e-14 4 k).1 (tierPathParams 1e-10 2 1e-14 4 k).2 r * 1e-12) *
      backhaulLaplace 4e-5 2e-3 (π / 6) 10 (1 / 10) 1e-10 2 1e-14 4 P_m_tr 5 100 10 k r *
      backhaulAssocSubDensity 4e-5 2e-3 1e-10 2 1e-14 4 k r) (Ioi 0)) :
    (∑ k : LinkState, ∫ r in Ioc (0 : ℝ) 1,
      Real.exp (-sinrLaplaceArg 10 P_m_tr 5 100
        (tierPathParams 1e-10 2 1e-14 4 k).1 (tierPathParams 1e-10 2 1e-14 4 k).2 r * 1e-12) *
      backhaulLaplace 4e-5 2e-3 (π / 6) 10 (1 / 10) 1e-10 2 1e-14 4 P_m_tr 5 100 10 k r *
      backhaulAssocSubDensity 4e-5 2e-3 1e-10 2 1e-14 4 k r) ≤ 1.26e-4 := by
  have hθ2π : π / 6 ≤ 2 * π := by linarith [Real.pi_pos]
  have hpt_le (k : LinkState) (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) 1) :
      Real.exp (-sinrLaplaceArg 10 P_m_tr 5 100
        (tierPathParams 1e-10 2 1e-14 4 k).1 (tierPathParams 1e-10 2 1e-14 4 k).2 r * 1e-12) *
      backhaulLaplace 4e-5 2e-3 (π / 6) 10 (1 / 10) 1e-10 2 1e-14 4 P_m_tr 5 100 10 k r *
      backhaulAssocSubDensity 4e-5 2e-3 1e-10 2 1e-14 4 k r ≤
      2 * π * 4e-5 * r * linkStateProb 2e-3 k r := by
    have hAk : 0 < (tierPathParams 1e-10 2 1e-14 4 k).1 := by
      cases k <;> simp [tierPathParams_los, tierPathParams_nlos]; all_goals norm_num
    have hexp1 : Real.exp (-sinrLaplaceArg 10 P_m_tr 5 100
        (tierPathParams 1e-10 2 1e-14 4 k).1 (tierPathParams 1e-10 2 1e-14 4 k).2 r * 1e-12) ≤
        1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
        (sinrLaplaceArg_nonneg (by norm_num) hPm (by norm_num) (by norm_num) hAk hr.1.le))
        (by norm_num))
    have hLap1 := backhaulLaplace_le_one (lam_m := 4e-5) (β := 2e-3) (θ := π / 6)
      (M := 10) (m := 1 / 10) (A_L := 1e-10) (α_L := 2) (A_NL := 1e-14) (α_NL := 4)
      (P_m_tr := P_m_tr) (B_m := 5) (G_m := 100) (γ := 10) (by norm_num) (by norm_num)
      (by positivity) hθ2π (by norm_num) (by norm_num) (by norm_num) (by norm_num) hPm
      (by norm_num) (by norm_num) (by norm_num) hr.1.le k
    have hdens : backhaulAssocSubDensity 4e-5 2e-3 1e-10 2 1e-14 4 k r ≤
        2 * π * 4e-5 * r * linkStateProb 2e-3 k r := by
      rw [backhaulAssocSubDensity_def]
      have hP1 : (∏ k' : LinkState, thinnedStateVoidProb 4e-5 2e-3 k'
          (associationExclusionRadius 1 (tierPathParams 1e-10 2 1e-14 4 k).1
            (tierPathParams 1e-10 2 1e-14 4 k).2 1
            (tierPathParams 1e-10 2 1e-14 4 k').1
            (tierPathParams 1e-10 2 1e-14 4 k').2 r)) ≤ 1 :=
        Finset.prod_le_one₀ (fun _ _ ↦ (thinnedStateVoidProb_pos _ _ _ _).le) fun k' _ ↦
          thinnedStateVoidProb_le_one (by norm_num) (by norm_num)
            (associationExclusionRadius_nonneg zero_le_one hAk.le zero_le_one
              (by cases k' <;> simp [tierPathParams_los, tierPathParams_nlos]; all_goals norm_num)
              hr.1.le) k'
      exact mul_le_of_le_one_right
        (mul_nonneg (mul_nonneg (by positivity) hr.1.le)
          (linkStateProb_nonneg (by norm_num) hr.1.le k)) hP1
    have hdens0 : 0 ≤ backhaulAssocSubDensity 4e-5 2e-3 1e-10 2 1e-14 4 k r := by
      rw [backhaulAssocSubDensity_eq_tierAssocSubDensity]
      exact tierAssocSubDensity_nonneg .mbs k (by norm_num) (by norm_num) hr.1.le
    exact ((mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (Real.exp_pos _).le hLap1).trans
      hexp1) hdens0).trans_eq (one_mul _)).trans hdens
  have hc (k : LinkState) :
      IntegrableOn (fun r : ℝ ↦ 2 * π * 4e-5 * r * linkStateProb 2e-3 k r) (Ioc 0 1) :=
    ((continuous_const.mul (continuous_mul_linkStateProb_bh 2e-3 k)).continuousOn.congr
      (fun r _ ↦ (by ring : 2 * π * 4e-5 * r * linkStateProb 2e-3 k r =
        (2 * π * 4e-5) * (r * linkStateProb 2e-3 k r)))).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have h1 := setIntegral_mono_on ((hintAct .los).mono_set Ioc_subset_Ioi_self) (hc .los)
    measurableSet_Ioc (hpt_le .los)
  have h2 := setIntegral_mono_on ((hintAct .nlos).mono_set Ioc_subset_Ioi_self) (hc .nlos)
    measurableSet_Ioc (hpt_le .nlos)
  have hsum : (∫ r in Ioc (0 : ℝ) 1, 2 * π * 4e-5 * r * linkStateProb 2e-3 .los r) +
      (∫ r in Ioc (0 : ℝ) 1, 2 * π * 4e-5 * r * linkStateProb 2e-3 .nlos r) =
      ∫ r in Ioc (0 : ℝ) 1, 2 * π * 4e-5 * r := by
    rw [← integral_add (hc .los) (hc .nlos)]
    refine setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ ?_
    rw [← mul_add, linkStateProb_los_add_nlos, mul_one]
  have hid : (∫ r in Ioc (0 : ℝ) 1, (2 * π * 4e-5 : ℝ) * r) = π * 4e-5 := by
    rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
      integral_id]
    ring
  have hK : (Finset.univ : Finset LinkState) = {.los, .nlos} := rfl
  rw [hK, Finset.sum_insert (by decide), Finset.sum_singleton]
  have hpi : π * (4e-5 : ℝ) ≤ 1.26e-4 := by linarith [Real.pi_lt_d2]
  linarith

/-- Printed eq. (19) erratum counterexample on Table-II parameters (`600 ≤ P_m_tr`):
`backhaulCoverage < printedNegExpBackhaulCoverage`. -/
theorem backhaulCoverage_lt_printedNegExp_of_ge {P_m_tr : ℝ} (hPlo : 600 ≤ P_m_tr) :
    backhaulCoverage 4e-5 2e-3 (π / 6) 10 (1 / 10) 1e-10 2 1e-14 4 P_m_tr 5 100 1e-12 10 <
      printedNegExpBackhaulCoverage 4e-5 2e-3 (π / 6) 10 (1 / 10) 1e-10 2 1e-14 4
        P_m_tr 5 100 1e-12 10 := by
  have hPm : 0 < P_m_tr := by linarith
  have hθ2π : π / 6 ≤ 2 * π := by linarith [Real.pi_pos]
  let fAct (k : LinkState) (r : ℝ) : ℝ :=
    Real.exp (-sinrLaplaceArg 10 P_m_tr 5 100
      (tierPathParams 1e-10 2 1e-14 4 k).1 (tierPathParams 1e-10 2 1e-14 4 k).2 r * 1e-12) *
    backhaulLaplace 4e-5 2e-3 (π / 6) 10 (1 / 10) 1e-10 2 1e-14 4 P_m_tr 5 100 10 k r *
    backhaulAssocSubDensity 4e-5 2e-3 1e-10 2 1e-14 4 k r
  let fPrt (k : LinkState) (r : ℝ) : ℝ :=
    Real.exp (-sinrLaplaceArg 10 P_m_tr 5 100
      (tierPathParams 1e-10 2 1e-14 4 k).1 (tierPathParams 1e-10 2 1e-14 4 k).2 r * 1e-12) *
    printedNegExpBackhaulLaplace 4e-5 2e-3 (π / 6) 10 (1 / 10) 1e-10 2 1e-14 4
      P_m_tr 5 100 10 k r *
    backhaulAssocSubDensity 4e-5 2e-3 1e-10 2 1e-14 4 k r
  have hintAct (k : LinkState) : IntegrableOn (fAct k) (Ioi 0) :=
    integrableOn_backhaulSubCoverageIntegrand (by norm_num) (by norm_num) (by positivity) hθ2π
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hPm (by norm_num) (by norm_num) (by norm_num) (by norm_num) k
  have hintPrt (k : LinkState) : IntegrableOn (fPrt k) (Ioi 0) :=
    integrableOn_printedBackhaulIntegrand (by norm_num) (by norm_num) (by positivity) hθ2π
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hPm (by norm_num) (by norm_num) (by norm_num) (by norm_num) k
  have hUnion : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 := by
    ext u; simp only [mem_union, mem_Ioc, mem_Ioi]
    exact ⟨fun h ↦ h.elim And.left fun h2 ↦ by linarith,
      fun h ↦ (le_or_gt u 1).imp (fun h1 ↦ ⟨h, h1⟩) id⟩
  have hDisj : Disjoint (Ioc (0 : ℝ) 1) (Ioi 1) :=
    Set.disjoint_left.mpr fun _ h₁ h₂ ↦ absurd h₂ (not_lt.mpr h₁.2)
  have hSplit (g : ℝ → ℝ) (hg : IntegrableOn g (Ioi 0)) :
      (∫ r in Ioi (0 : ℝ), g r) = (∫ r in Ioc (0 : ℝ) 1, g r) + ∫ r in Ioi (1 : ℝ), g r := by
    rw [← hUnion, setIntegral_union hDisj measurableSet_Ioi (hg.mono_set Ioc_subset_Ioi_self)
      (hg.mono_set (Ioi_subset_Ioi zero_le_one))]
  have hTail_le (k : LinkState) (r : ℝ) (hr : 1 < r) : fAct k r ≤ fPrt k r := by
    have hLap := backhaulLaplace_lt_printedNegExp (lam_m := 4e-5) (β := 2e-3) (θ := π / 6)
      (M := 10) (m := 1 / 10) (A_L := 1e-10) (α_L := 2) (A_NL := 1e-14) (α_NL := 4)
      (P_m_tr := P_m_tr) (B_m := 5) (G_m := 100) (γ := 10) (by norm_num) (by norm_num)
      (by positivity) hθ2π (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (Or.inl (by norm_num)) (by norm_num) (Or.inl (by norm_num))
      hPm (by norm_num) (by norm_num) (by norm_num) hr k
    have hdens : 0 ≤ backhaulAssocSubDensity 4e-5 2e-3 1e-10 2 1e-14 4 k r := by
      rw [backhaulAssocSubDensity_eq_tierAssocSubDensity]
      exact tierAssocSubDensity_nonneg .mbs k (by norm_num) (by norm_num) (zero_le_one.trans hr.le)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLap.le (Real.exp_pos _).le) hdens
  have hnlos_tail : (∫ r in Ioi (1 : ℝ), fAct .nlos r) ≤ ∫ r in Ioi (1 : ℝ), fPrt .nlos r :=
    setIntegral_mono_on ((hintAct .nlos).mono_set (Ioi_subset_Ioi zero_le_one))
      ((hintPrt .nlos).mono_set (Ioi_subset_Ioi zero_le_one)) measurableSet_Ioi
      fun r hr ↦ hTail_le .nlos r hr
  have hPrt_nn (k : LinkState) : 0 ≤ ∫ r in Ioc (0 : ℝ) 1, fPrt k r :=
    setIntegral_nonneg measurableSet_Ioc fun r hr ↦ by
      refine mul_nonneg (mul_nonneg (Real.exp_pos _).le ?_) ?_
      · rw [printedNegExpBackhaulLaplace_def]
        exact (tierExteriorShotNoiseLaplace_pos _ _ _ _ _ _ _ _ _ _ _ _ _).le
      · rw [backhaulAssocSubDensity_eq_tierAssocSubDensity]
        exact tierAssocSubDensity_nonneg .mbs k (by norm_num) (by norm_num) hr.1.le
  have hhead_act := backhaulCoverage_head_tableII_bound hPm hintAct
  have hK : (Finset.univ : Finset LinkState) = {.los, .nlos} := rfl
  rw [hK, Finset.sum_insert (by decide), Finset.sum_singleton] at hhead_act
  have htail_gap : (1.5e-4 : ℝ) ≤ ∫ r in Ioi (1 : ℝ), (fPrt .los r - fAct .los r) := by
    have hI50 : Icc (50 : ℝ) 120 ⊆ Ioi (1 : ℝ) := fun r hr ↦ lt_of_lt_of_le (by norm_num) hr.1
    have hmono_set : (∫ r in Icc (50 : ℝ) 120, (fPrt .los r - fAct .los r)) ≤
        ∫ r in Ioi (1 : ℝ), (fPrt .los r - fAct .los r) :=
      setIntegral_mono_set ((hintPrt .los).sub (hintAct .los) |>.mono_set
        (Ioi_subset_Ioi zero_le_one))
        ((ae_restrict_mem measurableSet_Ioi).mono fun r hr ↦ sub_nonneg.mpr (hTail_le .los r hr))
        (Filter.Eventually.of_forall hI50)
    have hpt_gap (r : ℝ) (hr : r ∈ Icc (50 : ℝ) 120) :
        (2.15e-6 : ℝ) ≤ fPrt .los r - fAct .los r := by
      have hPrt_ge := printedNegExp_tableII_lower hPm hr.1 hr.2
      have hAct_le := backhaulLaplace_tableII_upper hPm hr.1 hr.2
      obtain ⟨hNoise_ge, hDens_ge⟩ := backhaulAssocSubDensity_tableII_lower hPlo hr.1 hr.2
      have hfactor : (0.0022 : ℝ) ≤
          printedNegExpBackhaulLaplace 4e-5 2e-3 (π / 6) 10 (1 / 10) 1e-10 2 1e-14 4
            P_m_tr 5 100 10 .los r -
          backhaulLaplace 4e-5 2e-3 (π / 6) 10 (1 / 10) 1e-10 2 1e-14 4
            P_m_tr 5 100 10 .los r := by linarith
      have hrew_diff : fPrt .los r - fAct .los r =
          (Real.exp (-sinrLaplaceArg 10 P_m_tr 5 100
            (tierPathParams 1e-10 2 1e-14 4 .los).1
            (tierPathParams 1e-10 2 1e-14 4 .los).2 r * 1e-12) *
            backhaulAssocSubDensity 4e-5 2e-3 1e-10 2 1e-14 4 .los r) *
          (printedNegExpBackhaulLaplace 4e-5 2e-3 (π / 6) 10 (1 / 10) 1e-10 2 1e-14 4
            P_m_tr 5 100 10 .los r -
           backhaulLaplace 4e-5 2e-3 (π / 6) 10 (1 / 10) 1e-10 2 1e-14 4
            P_m_tr 5 100 10 .los r) := by dsimp only [fPrt, fAct]; ring
      rw [hrew_diff]
      have hnd : (0.995 : ℝ) * 0.001 ≤
          Real.exp (-sinrLaplaceArg 10 P_m_tr 5 100
            (tierPathParams 1e-10 2 1e-14 4 .los).1
            (tierPathParams 1e-10 2 1e-14 4 .los).2 r * 1e-12) *
          backhaulAssocSubDensity 4e-5 2e-3 1e-10 2 1e-14 4 .los r := by
        simp only [tierPathParams_los]
        exact mul_le_mul hNoise_ge hDens_ge (by norm_num) (Real.exp_pos _).le
      exact (show (2.15e-6 : ℝ) ≤ (0.995 * 0.001) * 0.0022 by norm_num).trans
        (mul_le_mul hnd hfactor (by norm_num) (by positivity))
    have hconst_int : (∫ _r in Icc (50 : ℝ) 120, (2.15e-6 : ℝ)) ≤
        ∫ r in Icc (50 : ℝ) 120, (fPrt .los r - fAct .los r) :=
      setIntegral_mono_on (integrableOn_const (hs := by simp))
        (((hintPrt .los).sub (hintAct .los)).mono_set fun r hr ↦ lt_of_lt_of_le (by norm_num) hr.1)
        measurableSet_Icc hpt_gap
    have hconst_val : (∫ _r in Icc (50 : ℝ) 120, (2.15e-6 : ℝ)) = (70 : ℝ) * 2.15e-6 := by
      simp; norm_num
    linarith
  have hact_eq (k : LinkState) :
      backhaulSubCoverage 4e-5 2e-3 (π / 6) 10 (1 / 10) 1e-10 2 1e-14 4
        P_m_tr 5 100 1e-12 10 k = ∫ r in Ioi (0 : ℝ), fAct k r := by
    rw [backhaulSubCoverage_def]
    split_ifs with h
    · exfalso; rcases h with h | h | h | h | h | h | h | h <;> linarith
    · rfl
  have hprt_eq (k : LinkState) :
      printedNegExpBackhaulSubCoverage 4e-5 2e-3 (π / 6) 10 (1 / 10) 1e-10 2 1e-14 4
        P_m_tr 5 100 1e-12 10 k = ∫ r in Ioi (0 : ℝ), fPrt k r := by
    rw [printedNegExpBackhaulSubCoverage_def]
    split_ifs with h
    · exfalso; linarith
    · rfl
  rw [backhaulCoverage_def, printedNegExpBackhaulCoverage_def, hK,
    Finset.sum_insert (by decide), Finset.sum_singleton,
    Finset.sum_insert (by decide), Finset.sum_singleton,
    hact_eq .los, hact_eq .nlos, hprt_eq .los, hprt_eq .nlos]
  change (∫ r in Ioi (0 : ℝ), fAct .los r) + ∫ r in Ioi (0 : ℝ), fAct .nlos r <
    (∫ r in Ioi (0 : ℝ), fPrt .los r) + ∫ r in Ioi (0 : ℝ), fPrt .nlos r
  rw [integral_sub ((hintPrt .los).mono_set (Ioi_subset_Ioi zero_le_one))
      ((hintAct .los).mono_set (Ioi_subset_Ioi zero_le_one))] at htail_gap
  rw [hSplit (fAct .los) (hintAct .los), hSplit (fAct .nlos) (hintAct .nlos),
    hSplit (fPrt .los) (hintPrt .los), hSplit (fPrt .nlos) (hintPrt .nlos)]
  have hhead_act' :
      (∫ r in Ioc (0 : ℝ) 1, fAct .los r) + ∫ r in Ioc (0 : ℝ) 1, fAct .nlos r ≤ 1.26e-4 :=
    hhead_act
  have hPrt_los := hPrt_nn .los
  have hPrt_nlos := hPrt_nn .nlos
  linarith

end Papers.arxiv_2201_01037
