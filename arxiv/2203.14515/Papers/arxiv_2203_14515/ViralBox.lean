module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoqian Gong, Benedetto Piccoli, "A
   measure model for the spread of viral infections with mutations", arXiv:2203.14515 (v1),
   https://arxiv.org/abs/2203.14515. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2203_14515.Defs
public import Papers.arxiv_2203_14515.LatticeApprox
public import Papers.arxiv_2203_14515.BarycenterExample
public import Papers.arxiv_2203_14515.QuantileExample
public import Papers.arxiv_2203_14515.QuantileLipschitz
public import Papers.arxiv_2203_14515.GWassCompactness
public import Papers.arxiv_2203_14515.ViralExamples
public import Papers.arxiv_2203_14515.ViralRescaled

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Topology.ContinuousMap.Weierstrass
import Papers.arxiv_2203_14515.CoupledBounds
import TauCeti.MeasureTheory.Measure.Support
import TauCeti.MeasureTheory.OptimalTransport.Coupling
import TauCeti.Probability.Density

/-!
# Physical-Box Invariance and Un-Rescaling for the Viral Mutation Model

Formalizes physical-box invariance along Euler-LAS approximations, cutoff independence for large
box radii `K`, preservation of box bounds under `stateDist` limits, and un-rescaling of weak
solutions back to the original viral mutation ODE-MDE system (`eq:ODE-MDE_exmp`) of
Xiaoqian Gong and Benedetto Piccoli (`arXiv:2203.14515v1`), under standard Lean axioms.
-/

namespace Papers.arxiv_2203_14515

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal Topology

public section

noncomputable section

private theorem isFiniteMeasure_ofReal_smul_vb {X : Type*} [MeasurableSpace X] (c : ℝ)
    (μ : Measure X) [IsFiniteMeasure μ] : IsFiniteMeasure (ENNReal.ofReal c • μ) :=
  ⟨by rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ univ)⟩

/-! ### 3. Physical-Box Invariance Along Euler-LAS and Cutoff Independence -/

/-- Radius `K` exceeding the a priori physical-box state, support, and mass bounds on `[0, T]`. -/
def viralBoxRadius (Npop Mφ Mβ Mν T R_init S₀ M_init : ℝ) : ℝ :=
  max (max S₀ (R_init + (Mφ + 1) * T + 3))
    (M_init * Real.exp (((S₀ / Npop) * Mβ + Mν) * T) + 2)

theorem viralBoxRadius_def (Npop Mφ Mβ Mν T R_init S₀ M_init : ℝ) :
    viralBoxRadius Npop Mφ Mβ Mν T R_init S₀ M_init =
      max (max S₀ (R_init + (Mφ + 1) * T + 3))
        (M_init * Real.exp (((S₀ / Npop) * Mβ + Mν) * T) + 2) := by rfl

private lemma viralBox_unclamp {Npop Mφ Mβ Mν T R_init S₀ M_init K : ℝ}
    (hMinit : 0 ≤ M_init) (hRate : 0 ≤ (S₀ / Npop) * Mβ + Mν)
    (hK : viralBoxRadius Npop Mφ Mβ Mν T R_init S₀ M_init ≤ K)
    {t : ℝ} (ht : t ≤ T) {s : ℝ} (hs0 : 0 ≤ s) (hsS : s ≤ S₀)
    {J : Measure (Euc 1)} [IsFiniteMeasure J]
    (hJm : J.real univ ≤ M_init * Real.exp (((S₀ / Npop) * Mβ + Mν) * t)) :
    clamp0 K s = s ∧ massClamp K J = J := by
  rw [viralBoxRadius_def] at hK
  have hSK : S₀ ≤ K := (le_max_left _ _).trans ((le_max_left _ _).trans hK)
  have hMK : M_init * Real.exp (((S₀ / Npop) * Mβ + Mν) * T) ≤ K := by
    linarith [le_max_right (max S₀ (R_init + (Mφ + 1) * T + 3))
      (M_init * Real.exp (((S₀ / Npop) * Mβ + Mν) * T) + 2)]
  have hJT := hJm.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht hRate)) hMinit)
  exact ⟨clamp0_eq_self hs0 (hsS.trans hSK), massClamp_eq_self (hJT.trans hMK)⟩

private theorem support_finset_sum_dirac_subset_vr {ι X : Type*} [TopologicalSpace X] [T1Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (s : Finset ι) (w : ι → ℝ≥0∞) (p : ι → X)
    {A : Set X} (hA : ∀ i ∈ s, w i ≠ 0 → p i ∈ A) :
    (∑ i ∈ s, w i • Measure.dirac (p i)).support ⊆ A := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Measure.support_add]
    refine union_subset ?_ (ih fun i hi hw ↦ hA i (Finset.mem_insert_of_mem hi) hw)
    by_cases hw : w a = 0
    · simp [hw]
    · rw [Measure.support_smul_measure _ _ hw]; intro y hy
      have hy' : y = p a := by
        by_contra hne
        exact ((Measure.mem_support_iff_forall y).mp hy _
          (isClosed_singleton.isOpen_compl.mem_nhds hne)).ne'
          (by rw [Measure.dirac_apply' _ isClosed_singleton.isOpen_compl.measurableSet]; simp)
      exact hy' ▸ hA a (Finset.mem_insert_self a s) hw

private theorem norm_snd_le_of_mem_support_quantilePVF {φ : ℝ → ℝ} (hφ : Measurable φ)
    {Mφ : ℝ} (hφ_bdd : ∀ u ∈ Ioo (0 : ℝ) 1, |φ u| ≤ Mφ) {μ : Measure (Euc 1)} {p : TangentEuc 1}
    (hp : p ∈ (liftPVF1D (quantilePVF φ) μ).support) : ‖p.2‖ ≤ Mφ := by
  let e : (ℝ × ℝ) ≃ₜ TangentEuc 1 :=
    euc1ToReal.symm.toHomeomorph.prodCongr euc1ToReal.symm.toHomeomorph
  rw [liftPVF1D_def, show Prod.map (⇑euc1ToReal.symm) (⇑euc1ToReal.symm) = ⇑e by rfl,
    Measure.support_map_homeomorph _ e] at hp
  obtain ⟨⟨x, v⟩, hxv, rfl⟩ := hp
  have hvM : |v| ≤ Mφ := by
    by_contra hlt; push Not at hlt
    have ho : IsOpen {q : ℝ × ℝ | Mφ < |q.2|} :=
      isOpen_lt continuous_const (continuous_abs.comp continuous_snd)
    refine ((Measure.mem_support_iff_forall (x, v)).mp hxv _ (ho.mem_nhds hlt)).ne' ?_
    rw [quantilePVF_def]; split_ifs with h0
    · simp
    · rw [smul_apply, smul_eq_mul, Measure.map_apply ((Measure.measurable_quantile _).prodMk hφ)
        ho.measurableSet, Measure.restrict_apply' measurableSet_Ioo,
        show ((fun u ↦ ((((μ.map euc1ToReal) univ)⁻¹ • μ.map euc1ToReal).quantile u, φ u)) ⁻¹'
          {q : ℝ × ℝ | Mφ < |q.2|}) ∩ Ioo (0 : ℝ) 1 = ∅ by
            ext u; simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_empty_iff_false,
              iff_false, not_and]; exact fun hgt hu ↦ (not_le_of_gt hgt) (hφ_bdd u hu),
        measure_empty, mul_zero]
  change ‖euc1ToReal.symm v‖ ≤ Mφ; rwa [euc1ToReal.symm.norm_map, Real.norm_eq_abs]

private theorem measure_finset_sum_apply_vr {ι X : Type*} [MeasurableSpace X] (s : Finset ι)
    (μ : ι → Measure X) (A : Set X) : (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem spaceStep_mul_le_two {N : ℕ} (hN1 : 1 ≤ N) {k : ℕ} {T : ℝ}
    (hk : (k : ℝ) * timeStep N ≤ T) (hNT : T + 2 ≤ (N : ℝ)) (c : ℕ) (hc : c ≤ 2) :
    ((k + c : ℕ) : ℝ) * spaceStep N ≤ 2 := by
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  rw [spaceStep_def, mul_one_div, show ((k + c : ℕ) : ℝ) / ((N : ℝ) ^ 2) =
      ((k : ℝ) * timeStep N + (c : ℝ) * (1 / (N : ℝ))) / (N : ℝ) by
        rw [timeStep_def]; push_cast; field_simp, div_le_iff₀ hNr]
  have hN1r : (1 : ℝ) / (N : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hN1) (by positivity)
  have hcr : (c : ℝ) ≤ 2 := by exact_mod_cast hc
  nlinarith

private theorem viralRescaled_ode_step_in_box {Npop Mβ Mν T R_init Mφ S₀ M_init K : ℝ}
    {β ν : ℝ → ℝ} (hNpop : 0 < Npop) (hMβ : 0 ≤ Mβ) (hMν : 0 ≤ Mν)
    (hβ_nn : ∀ α, 0 ≤ β α) (hβ_bdd : ∀ α, β α ≤ Mβ) (hν_nn : ∀ α, 0 ≤ ν α)
    (hS₀ : 0 ≤ S₀) (hMinit : 0 ≤ M_init)
    (hK : viralBoxRadius Npop Mφ Mβ Mν T R_init S₀ M_init ≤ K) {N : ℕ} (hN1 : 1 ≤ N)
    (hN_β : Mβ * (M_init * Real.exp (((S₀ / Npop) * Mβ + Mν) * T)) / Npop ≤ (N : ℝ))
    (hN_ν : Mν ≤ (N : ℝ)) {x : Euc 3} {J : Measure (Euc 1)} [IsFiniteMeasure J]
    {t_ℓ τ : ℝ} (ht_ℓ : t_ℓ ≤ T) (hτ0 : 0 ≤ τ) (hτ_step : τ ≤ timeStep N)
    (hx0 : 0 ≤ x 0 ∧ x 0 ≤ S₀) (hx1 : 0 ≤ x 1) (hx2 : 0 ≤ x 2 ∧ x 2 ≤ 1)
    (hJ_mass : J.real univ ≤ M_init * Real.exp (((S₀ / Npop) * Mβ + Mν) * t_ℓ)) :
    let xNext := x + τ • viralRescaledG Npop β ν Mν K x J
    0 ≤ xNext 0 ∧ xNext 0 ≤ S₀ ∧ 0 ≤ xNext 1 ∧ 0 ≤ xNext 2 ∧ xNext 2 ≤ 1 := by
  intro xNext
  obtain ⟨hx0_clamp, hJ_clamp⟩ :=
    viralBox_unclamp hMinit (by positivity) hK ht_ℓ hx0.1 hx0.2 hJ_mass
  have hx2_clamp : clamp0 1 (x 2) = x 2 := clamp0_eq_self hx2.1 hx2.2
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hβ_abs : ∀ α, |β α| ≤ Mβ := fun α ↦ abs_le.mpr ⟨by linarith [hβ_nn α], hβ_bdd α⟩
  have hIβ_nn : 0 ≤ ∫ y, β (euc1ToReal y) ∂J := integral_nonneg (fun y ↦ hβ_nn _)
  have hIβ_le := (le_abs_self _).trans (abs_integral_rate_le hMβ hβ_abs J)
  have hIν_nn : 0 ≤ ∫ y, ν (euc1ToReal y) ∂J := integral_nonneg (fun y ↦ hν_nn _)
  have hJ_le_max : J.real univ ≤ M_init * Real.exp (((S₀ / Npop) * Mβ + Mν) * T) :=
    hJ_mass.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht_ℓ (by positivity))) hMinit)
  have hxNext0 : xNext 0 = x 0 - τ * (x 0 / Npop) * x 2 * ∫ y, β (euc1ToReal y) ∂J := by
    simp [xNext, viralRescaledG_def, hx0_clamp, hx2_clamp, hJ_clamp]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hxNext0, show x 0 - τ * (x 0 / Npop) * x 2 * ∫ y, β (euc1ToReal y) ∂J =
        x 0 * (1 - τ * (x 2 / Npop) * ∫ y, β (euc1ToReal y) ∂J) by ring]
    refine mul_nonneg hx0.1 (sub_nonneg.mpr ?_)
    have h1 : τ * (x 2 / Npop) * ∫ y, β (euc1ToReal y) ∂J ≤
        timeStep N * (1 / Npop) * (Mβ * (M_init * Real.exp (((S₀ / Npop) * Mβ + Mν) * T))) :=
      mul_le_mul (mul_le_mul hτ_step (div_le_div_of_nonneg_right hx2.2 hNpop.le)
        (div_nonneg hx2.1 hNpop.le) (by rw [timeStep_def]; positivity))
        (hIβ_le.trans (mul_le_mul_of_nonneg_left hJ_le_max hMβ)) hIβ_nn
        (by rw [timeStep_def]; positivity)
    rw [timeStep_def] at h1
    have h2 : (1 : ℝ) / (N : ℝ) * (1 / Npop) *
        (Mβ * (M_init * Real.exp (((S₀ / Npop) * Mβ + Mν) * T))) =
        (Mβ * (M_init * Real.exp (((S₀ / Npop) * Mβ + Mν) * T)) / Npop) / (N : ℝ) := by ring
    exact h1.trans (h2 ▸ (div_le_one hNr).mpr hN_β)
  · rw [hxNext0]
    linarith [mul_nonneg (mul_nonneg (mul_nonneg hτ0 (div_nonneg hx0.1 hNpop.le)) hx2.1) hIβ_nn]
  · simp only [xNext, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, viralRescaledG_def,
      mkState3_1, hx2_clamp, hJ_clamp]
    exact add_nonneg hx1 (mul_nonneg hτ0 (mul_nonneg hx2.1 hIν_nn))
  · rw [show xNext 2 = x 2 * (1 - τ * Mν) by simp [xNext, viralRescaledG_def, hx2_clamp]; ring]
    exact mul_nonneg hx2.1 (sub_nonneg.mpr (((mul_le_mul_of_nonneg_right hτ_step hMν).trans_eq
      (by rw [timeStep_def]; ring)).trans ((div_le_one hNr).mpr hN_ν)))
  · rw [show xNext 2 = x 2 * (1 - τ * Mν) by simp [xNext, viralRescaledG_def, hx2_clamp]; ring]
    exact (mul_le_of_le_one_right hx2.1 (sub_le_self 1 (mul_nonneg hτ0 hMν))).trans hx2.2

private theorem eulerLAS_transport_bounds {N : ℕ} (hN1 : 1 ≤ N) {Mφ R τ : ℝ} (hτ : 0 ≤ τ)
    {J : Measure (Euc 1)} (hJ_supp : J.support ⊆ Metric.ball 0 R)
    {V : Measure (TangentEuc 1)} [IsFiniteMeasure V] (hV_fst : V.fst = J)
    (hV_vel : ∀ p ∈ V.support, ‖p.2‖ ≤ Mφ) :
    let tr := ∑ i ∈ spaceGridIndices 1 N, ∑ j ∈ velGridIndices 1 N,
      V ({spaceGridPoint N i} ×ˢ velCell N j) •
        Measure.dirac (spaceGridPoint N i + τ • velGridPoint N j)
    IsCompactFiniteMeasure tr ∧
    tr.support ⊆ Metric.ball 0 (R + (Mφ + 1) * τ + spaceStep N) ∧ tr univ ≤ J univ := by
  intro tr
  refine ⟨isCompactFiniteMeasure_finset_sum _ fun _ _ ↦ isCompactFiniteMeasure_finset_sum _
      fun _ _ ↦ isCompactFiniteMeasure_smul (isCompactFiniteMeasure_dirac _) (measure_ne_top _ _),
    ?_, ?_⟩
  · dsimp only [tr]; rw [← Finset.sum_product']
    refine support_finset_sum_dirac_subset_vr _ _ _ fun ij _ hne ↦ ?_
    have ⟨⟨y, v⟩, ⟨hy, hv⟩, hp⟩ :
        (({spaceGridPoint N ij.1} ×ˢ velCell N ij.2) ∩ V.support).Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
      exact hne (measure_mono_null (Set.subset_compl_iff_disjoint_right.mpr
        (Set.disjoint_iff_inter_eq_empty.mpr hemp)) V.measure_compl_support)
    rw [mem_singleton_iff] at hy
    have hy_norm : ‖y‖ < R := by
      simpa [Metric.mem_ball, dist_zero_right] using hJ_supp (hV_fst ▸
        Measure.mem_support_map_of_continuousAt measurable_fst.aemeasurable
          continuous_fst.continuousAt hp)
    have hv_norm : ‖v‖ ≤ Mφ := hV_vel (y, v) hp
    have hvj_d : ‖velGridPoint N ij.2 - v‖ ≤ 1 / (N : ℝ) := by
      rw [norm_sub_rev]; simpa [velStep_def] using norm_sub_velGridPoint_le hN1 hv
    have hvj_n : ‖velGridPoint N ij.2‖ ≤ Mφ + 1 := by
      have h1 : ‖velGridPoint N ij.2‖ ≤ ‖v‖ + ‖velGridPoint N ij.2 - v‖ := by
        simpa using norm_add_le v (velGridPoint N ij.2 - v)
      have h2 : (1 : ℝ) / (N : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hN1) (by positivity)
      linarith
    rw [Metric.mem_ball, dist_zero_right, ← hy]
    have htri : ‖y + τ • velGridPoint N ij.2‖ ≤ ‖y‖ + τ * ‖velGridPoint N ij.2‖ := by
      simpa [norm_smul, Real.norm_of_nonneg hτ] using norm_add_le y (τ • velGridPoint N ij.2)
    have hmul : τ * ‖velGridPoint N ij.2‖ ≤ (Mφ + 1) * τ := by
      rw [mul_comm (Mφ + 1) τ]; exact mul_le_mul_of_nonneg_left hvj_n hτ
    have hsp_nn : 0 ≤ spaceStep N := by rw [spaceStep_def]; positivity
    linarith
  · dsimp only [tr]; rw [← Finset.sum_product', measure_finset_sum_apply_vr]
    have hsum_eq : (∑ ij ∈ spaceGridIndices 1 N ×ˢ velGridIndices 1 N,
        (V ({spaceGridPoint N ij.1} ×ˢ velCell N ij.2) •
          Measure.dirac (spaceGridPoint N ij.1 + τ • velGridPoint N ij.2)) univ) =
        ∑ ij ∈ spaceGridIndices 1 N ×ˢ velGridIndices 1 N,
          V ({spaceGridPoint N ij.1} ×ˢ velCell N ij.2) :=
      Finset.sum_congr rfl fun _ _ ↦ by simp
    rw [hsum_eq, ← measure_biUnion_finset
      (f := fun ij : (Fin 1 → ℤ) × (Fin 1 → ℤ) ↦ {spaceGridPoint N ij.1} ×ˢ velCell N ij.2)
      (fun ij₁ _ ij₂ _ hne ↦ Set.disjoint_left.mpr fun p hp₁ hp₂ ↦ by
        by_cases h1 : ij₁.1 = ij₂.1
        · exact Set.disjoint_left.mp (disjoint_velCell fun h2 ↦ hne (Prod.ext h1 h2)) hp₁.2 hp₂.2
        · exact h1 (spaceGridPoint_injective hN1 (hp₁.1.symm.trans hp₂.1)))
      (fun ij _ ↦ (measurableSet_singleton _).prod (measurableSet_velCell N ij.2))]
    exact (measure_mono (subset_univ _)).trans
      (le_of_eq ((Measure.fst_univ (ρ := V)).symm.trans (congrArg (· univ) hV_fst)))

private theorem spaceApprox_univ_le {N : ℕ} (S : Measure (Euc 1)) :
    (spaceApprox N S) univ ≤ S univ := by
  rw [spaceApprox_def, measure_finset_sum_apply_vr]
  have hsum_eq : (∑ i ∈ spaceGridIndices 1 N,
      (S (spaceCell N i) • Measure.dirac (spaceGridPoint N i)) univ) =
      ∑ i ∈ spaceGridIndices 1 N, S (spaceCell N i) := Finset.sum_congr rfl fun _ _ ↦ by simp
  rw [hsum_eq, ← measure_biUnion_finset (fun _ _ _ _ hne ↦ disjoint_spaceCell hne)
    (fun _ _ ↦ measurableSet_spaceCell N _)]
  exact measure_mono (subset_univ _)

private theorem viralRescaled_meas_step_in_box {Npop Mφ Mβ Mν T R_init S₀ M_init K : ℝ}
    {φ β ν : ℝ → ℝ} (hNpop : 0 < Npop) (hMφ : 0 ≤ Mφ)
    (hφ_meas : Measurable φ) (hφ_bdd : ∀ u ∈ Ioo (0 : ℝ) 1, |φ u| ≤ Mφ)
    (hβ_nn : ∀ α, 0 ≤ β α) (hβ_bdd : ∀ α, β α ≤ Mβ)
    (hν_nn : ∀ α, 0 ≤ ν α) (hν_bdd : ∀ α, ν α ≤ Mν)
    (hS₀ : 0 ≤ S₀) (hMinit : 0 ≤ M_init)
    (hK : viralBoxRadius Npop Mφ Mβ Mν T R_init S₀ M_init ≤ K) {N : ℕ} (hN1 : 1 ≤ N)
    {x : Euc 3} {J : Measure (Euc 1)} (hJ_cf : IsCompactFiniteMeasure J)
    {ℓ : ℕ} {τ : ℝ} (ht_ℓ : (ℓ : ℝ) * timeStep N ≤ T) (hτ0 : 0 ≤ τ)
    (hx0 : 0 ≤ x 0 ∧ x 0 ≤ S₀)
    (hJ_supp : J.support ⊆
      Metric.ball 0 (R_init + (Mφ + 1) * ((ℓ : ℝ) * timeStep N) + ((ℓ + 1 : ℕ) : ℝ) * spaceStep N))
    (hJ_mass : J.real univ ≤ M_init * Real.exp (((S₀ / Npop) * Mβ + Mν) * ((ℓ : ℝ) * timeStep N))) :
    let V := liftPVF1D (quantilePVF φ); let s := viralRescaledS Npop β ν Mν K
    let JNext := (∑ i ∈ spaceGridIndices 1 N, ∑ j ∈ velGridIndices 1 N,
      (V J) ({spaceGridPoint N i} ×ˢ velCell N j) •
        Measure.dirac (spaceGridPoint N i + τ • velGridPoint N j)) +
      ENNReal.ofReal τ • spaceApprox N (s J x)
    IsCompactFiniteMeasure JNext ∧
    JNext.support ⊆
      Metric.ball 0 (R_init + (Mφ + 1) * ((ℓ : ℝ) * timeStep N + τ) + ((ℓ +
        2 : ℕ) : ℝ) * spaceStep N) ∧
    JNext.real univ ≤ M_init * Real.exp (((S₀ / Npop) * Mβ + Mν) * ((ℓ : ℝ) * timeStep N + τ)) := by
  intro V s JNext
  have := hJ_cf.isFiniteMeasure
  have hRate_nn : 0 ≤ (S₀ / Npop) * Mβ + Mν :=
    add_nonneg (mul_nonneg (div_nonneg hS₀ hNpop.le) (by linarith [hβ_nn 0, hβ_bdd 0]))
      (by linarith [hν_nn 0, hν_bdd 0])
  obtain ⟨hx0_clamp, hJ_clamp⟩ := viralBox_unclamp hMinit hRate_nn hK ht_ℓ hx0.1 hx0.2 hJ_mass
  obtain ⟨hVJ_cf, hVJ_fst⟩ := isPVF_iff.mp (isPVF_quantilePVF hφ_meas hφ_bdd) J hJ_cf
  have := hVJ_cf.isFiniteMeasure
  have hs_le : s J x ≤ ENNReal.ofReal ((S₀ / Npop) * Mβ + Mν) • J := by
    rw [show s = viralRescaledS Npop β ν Mν K from rfl, viralRescaledS_def, hJ_clamp, hx0_clamp]
    refine Measure.le_iff.mpr fun A hA ↦ ?_; rw [withDensity_apply _ hA, smul_apply, smul_eq_mul]
    refine (setLIntegral_mono' hA fun y _ ↦ ENNReal.ofReal_le_ofReal ?_).trans_eq
      (by rw [setLIntegral_const, mul_comm])
    have hb := viralRate_bdd hNpop hS₀ hβ_nn hβ_bdd hν_nn hν_bdd (x 0) (euc1ToReal y)
    rw [clamp0_eq_self hx0.1 hx0.2] at hb
    exact (mul_le_of_le_one_left hb.1 (spatialCutoff_le_one _ _)).trans hb.2
  have hs_cf := isCompactFiniteMeasure_of_le
    (isCompactFiniteMeasure_smul hJ_cf ENNReal.ofReal_ne_top) hs_le
  have := hs_cf.isFiniteMeasure
  obtain ⟨htr_cf, htr_supp, htr_mass⟩ := eulerLAS_transport_bounds hN1 hτ0 hJ_supp hVJ_fst
    (fun _ hp ↦ norm_snd_le_of_mem_support_quantilePVF hφ_meas hφ_bdd hp)
  have hJNext_cf : IsCompactFiniteMeasure JNext := isCompactFiniteMeasure_add htr_cf
    (isCompactFiniteMeasure_smul isCompactFiniteMeasure_spaceApprox ENNReal.ofReal_ne_top)
  have hJNext_supp : JNext.support ⊆
      Metric.ball 0 (R_init + (Mφ + 1) * ((ℓ : ℝ) * timeStep N + τ) + ((ℓ +
        2 : ℕ) : ℝ) * spaceStep N) := by
    dsimp only [JNext]; rw [Measure.support_add]
    have htr_rad : R_init + (Mφ + 1) * ((ℓ : ℝ) * timeStep N) + ((ℓ + 1 : ℕ) : ℝ) * spaceStep N +
        (Mφ + 1) * τ + spaceStep N ≤
        R_init + (Mφ + 1) * ((ℓ : ℝ) * timeStep N + τ) + ((ℓ + 2 : ℕ) : ℝ) * spaceStep N := by
      push_cast; linarith
    refine union_subset (htr_supp.trans (Metric.ball_subset_ball htr_rad)) ?_
    by_cases hτ_zero : τ = 0
    · simp [hτ_zero]
    · have hs_supp : (s J x).support ⊆
          Metric.ball 0 (R_init + (Mφ + 1) * ((ℓ : ℝ) * timeStep N) + ((ℓ +
            1 : ℕ) : ℝ) * spaceStep N) := by
        rw [show s = viralRescaledS Npop β ν Mν K from rfl, viralRescaledS_def, hJ_clamp]
        intro y hy; refine hJ_supp ?_; by_contra hnot
        exact ((Measure.mem_support_iff_forall y).mp hy _
          (Measure.isClosed_support.isOpen_compl.mem_nhds hnot)).ne'
          (by rw [withDensity_apply _ Measure.isClosed_support.isOpen_compl.measurableSet,
            Measure.restrict_eq_zero.mpr J.measure_compl_support, lintegral_zero_measure])
      have hsp := (Measure.support_smul_measure (ENNReal.ofReal τ) (spaceApprox N (s J x))
          (ENNReal.ofReal_pos.mpr (lt_of_le_of_ne hτ0 (Ne.symm hτ_zero))).ne').le.trans
        (spaceApprox_support_subset_ball hN1 hs_supp)
      rw [Nat.cast_one, Real.sqrt_one, one_mul] at hsp
      have hmul_nn : 0 ≤ (Mφ + 1) * τ := mul_nonneg (by linarith) hτ0
      have hrad : R_init + (Mφ + 1) * ((ℓ : ℝ) * timeStep N) + ((ℓ + 1 : ℕ) : ℝ) * spaceStep N +
          spaceStep N ≤
          R_init + (Mφ + 1) * ((ℓ : ℝ) * timeStep N + τ) + ((ℓ + 2 : ℕ) : ℝ) * spaceStep N := by
        push_cast; linarith
      exact hsp.trans (Metric.ball_subset_ball hrad)
  have hJNext_mass : JNext.real univ ≤
      M_init * Real.exp (((S₀ / Npop) * Mβ + Mν) * ((ℓ : ℝ) * timeStep N + τ)) := by
    have hsp_le : (ENNReal.ofReal τ • spaceApprox N (s J x)) univ ≤
      ENNReal.ofReal τ * (s J x) univ := by
      rw [smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (spaceApprox_univ_le (s J x)) zero_le
    have hJNext_u : JNext univ ≤ J univ + ENNReal.ofReal τ * (s J x) univ := by
      dsimp only [JNext]; rw [add_apply]; exact add_le_add htr_mass hsp_le
    have hreal : JNext.real univ ≤ J.real univ + τ * (s J x).real univ := by
      have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top J univ,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (s J x) univ)⟩) hJNext_u
      rw [ENNReal.toReal_add (measure_ne_top J univ)
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (s J x) univ)),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal hτ0] at h1
      exact h1
    have hs_real : (s J x).real univ ≤ ((S₀ / Npop) * Mβ + Mν) * J.real univ := by
      have := isFiniteMeasure_ofReal_smul_vb ((S₀ / Npop) * Mβ + Mν) J
      have h1 := ENNReal.toReal_mono (measure_ne_top _ _) (hs_le univ)
      rw [smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hRate_nn] at h1
      exact h1
    have hstep1 : JNext.real univ ≤ (1 + ((S₀ / Npop) * Mβ + Mν) * τ) * J.real univ := by
      have hmul := mul_le_mul_of_nonneg_left hs_real hτ0; linarith
    have hexp_step : 1 + ((S₀ / Npop) * Mβ + Mν) * τ ≤
        Real.exp (((S₀ / Npop) * Mβ + Mν) * τ) := by
      linarith [Real.add_one_le_exp (((S₀ / Npop) * Mβ + Mν) * τ)]
    calc JNext.real univ
        ≤ (1 + ((S₀ / Npop) * Mβ + Mν) * τ) * J.real univ := hstep1
      _ ≤ Real.exp (((S₀ / Npop) * Mβ + Mν) * τ) *
            (M_init * Real.exp (((S₀ / Npop) * Mβ + Mν) * ((ℓ : ℝ) * timeStep N))) :=
          mul_le_mul hexp_step hJ_mass measureReal_nonneg (Real.exp_pos _).le
      _ = M_init * Real.exp (((S₀ / Npop) * Mβ + Mν) * ((ℓ : ℝ) * timeStep N + τ)) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  exact ⟨hJNext_cf, hJNext_supp, hJNext_mass⟩

private noncomputable def viralCFLThreshold (Npop Mβ Mν T S₀ M_init : ℝ) : ℕ :=
  Nat.ceil (max (max (Mβ * (M_init * Real.exp (((S₀ / Npop) * Mβ + Mν) * T)) / Npop) Mν) (T + 2)) +
    2

private theorem viralCFLThreshold_props {Npop Mβ Mν T S₀ M_init : ℝ}
    {N : ℕ} (hN : viralCFLThreshold Npop Mβ Mν T S₀ M_init ≤ N) :
    1 ≤ N ∧ Mβ * (M_init * Real.exp (((S₀ / Npop) * Mβ + Mν) * T)) / Npop ≤ (N : ℝ) ∧
    Mν ≤ (N : ℝ) ∧ T + 2 ≤ (N : ℝ) := by
  have h1 : 1 ≤ N := le_trans (by dsimp [viralCFLThreshold]; omega) hN
  have hceil : max (max (Mβ * (M_init * Real.exp (((S₀ / Npop) * Mβ + Mν) * T)) / Npop) Mν)
      (T + 2) ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (by dsimp [viralCFLThreshold]; omega) hN)
  exact ⟨h1, (le_max_left _ _).trans ((le_max_left _ _).trans hceil),
    (le_max_right _ _).trans ((le_max_left _ _).trans hceil), (le_max_right _ _).trans hceil⟩

private theorem viralRescaled_step_ind {Npop Mφ Mβ Mν T R_init S₀ R₀ M_init K : ℝ}
    {φ β ν : ℝ → ℝ} (hNpop : 0 < Npop) (hMφ : 0 ≤ Mφ) (hMβ : 0 ≤ Mβ) (hMν : 0 ≤ Mν)
    (hφ_meas : Measurable φ) (hφ_bdd : ∀ u ∈ Ioo (0 : ℝ) 1, |φ u| ≤ Mφ)
    (hβ_nn : ∀ α, 0 ≤ β α) (hβ_bdd : ∀ α, β α ≤ Mβ)
    (hν_nn : ∀ α, 0 ≤ ν α) (hν_bdd : ∀ α, ν α ≤ Mν)
    (hS₀ : 0 ≤ S₀) (hR₀ : 0 ≤ R₀) (hMinit : 0 ≤ M_init)
    {I₀ : Measure (Euc 1)} (hI₀ : IsCompactFiniteMeasure I₀)
    (hI₀_supp : I₀.support ⊆ Metric.ball 0 R_init) (hI₀_mass : I₀.real univ ≤ M_init)
    (hK : viralBoxRadius Npop Mφ Mβ Mν T R_init S₀ M_init ≤ K)
    {N : ℕ} (hN : viralCFLThreshold Npop Mβ Mν T S₀ M_init ≤ N) (ℓ : ℕ) (hℓ : (ℓ : ℝ) * timeStep N ≤
      T) :
    let p := eulerLASStep N (viralRescaledG Npop β ν Mν K) (liftPVF1D (quantilePVF φ))
      (viralRescaledS Npop β ν Mν K) (mkState3 S₀ R₀ 1) I₀ ℓ
    0 ≤ p.1 0 ∧ p.1 0 ≤ S₀ ∧ 0 ≤ p.1 1 ∧ 0 ≤ p.1 2 ∧ p.1 2 ≤ 1 ∧ IsCompactFiniteMeasure p.2 ∧
    p.2.support ⊆ Metric.ball 0 (R_init + (Mφ + 1) * ((ℓ : ℝ) * timeStep N) + ((ℓ +
      1 : ℕ) : ℝ) * spaceStep N) ∧
    p.2.real univ ≤ M_init * Real.exp (((S₀ / Npop) * Mβ + Mν) * ((ℓ : ℝ) * timeStep N)) := by
  obtain ⟨hN1, hN_β, hN_ν, _⟩ := viralCFLThreshold_props hN
  have := hI₀.isFiniteMeasure
  induction ℓ with
  | zero =>
    rw [eulerLASStep_zero]; simp only [mkState3_0, mkState3_1, mkState3_2]
    refine ⟨hS₀, le_rfl, hR₀, zero_le_one, le_rfl, isCompactFiniteMeasure_spaceApprox, ?_, ?_⟩
    · simpa [Nat.cast_one, Real.sqrt_one,
      one_mul] using spaceApprox_support_subset_ball hN1 hI₀_supp
    · simp only [Nat.cast_zero, zero_mul, mul_zero, Real.exp_zero, mul_one]
      have : IsFiniteMeasure (spaceApprox N I₀) :=
        isCompactFiniteMeasure_spaceApprox.isFiniteMeasure
      dsimp only [Measure.real]
      exact (ENNReal.toReal_mono (measure_ne_top I₀ univ) (spaceApprox_univ_le I₀)).trans hI₀_mass
  | succ k ih =>
    have hstep_nn : 0 ≤ timeStep N := by rw [timeStep_def]; positivity
    have hk : (k : ℝ) * timeStep N ≤ T :=
      (by push_cast; nlinarith : (k : ℝ) * timeStep N ≤ ((k + 1 : ℕ) : ℝ) * timeStep N).trans hℓ
    obtain ⟨hx0, hx0_le, hx1, hx2, hx2_le, hcf, hsupp, hmass⟩ := ih hk
    have := hcf.isFiniteMeasure
    have hode := viralRescaled_ode_step_in_box hNpop hMβ hMν hβ_nn hβ_bdd hν_nn hS₀ hMinit hK
      hN1 hN_β hN_ν hk hstep_nn le_rfl ⟨hx0, hx0_le⟩ hx1 ⟨hx2, hx2_le⟩ hmass
    have hmeas := viralRescaled_meas_step_in_box hNpop hMφ hφ_meas hφ_bdd hβ_nn hβ_bdd hν_nn hν_bdd
      hS₀ hMinit hK hN1 hcf hk hstep_nn ⟨hx0, hx0_le⟩ hsupp hmass
    rw [eulerLASStep_succ]
    refine ⟨hode.1, hode.2.1, hode.2.2.1, hode.2.2.2.1, hode.2.2.2.2, hmeas.1, ?_, ?_⟩
    · convert hmeas.2.1 using 2; push_cast; ring
    · convert hmeas.2.2 using 3; push_cast; ring

/-- Physical-box invariance along discrete Euler-LAS steps `(x_ℓ^N, J_ℓ^N)`. -/
theorem viralRescaled_eulerLAS_in_box {Npop Mφ Mβ Mν T R_init S₀ R₀ M_init K : ℝ}
    {φ β ν : ℝ → ℝ} (hNpop : 0 < Npop) (hMφ : 0 ≤ Mφ) (hMβ : 0 ≤ Mβ) (hMν : 0 ≤ Mν)
    (hφ_meas : Measurable φ) (hφ_bdd : ∀ u ∈ Ioo (0 : ℝ) 1, |φ u| ≤ Mφ)
    (hβ_nn : ∀ α, 0 ≤ β α) (hβ_bdd : ∀ α, β α ≤ Mβ)
    (hν_nn : ∀ α, 0 ≤ ν α) (hν_bdd : ∀ α, ν α ≤ Mν)
    (_hT : 0 < T) (_hR : 0 < R_init) (hS₀ : 0 ≤ S₀) (hR₀ : 0 ≤ R₀) (hMinit : 0 ≤ M_init)
    {I₀ : Measure (Euc 1)} (hI₀ : IsCompactFiniteMeasure I₀)
    (hI₀_supp : I₀.support ⊆ Metric.ball 0 R_init) (hI₀_mass : I₀.real univ ≤ M_init)
    (hK : viralBoxRadius Npop Mφ Mβ Mν T R_init S₀ M_init ≤ K) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N ≥ N₀, ∀ ℓ : ℕ, (ℓ : ℝ) * timeStep N ≤ T →
      let p := eulerLASStep N (viralRescaledG Npop β ν Mν K) (liftPVF1D (quantilePVF φ))
        (viralRescaledS Npop β ν Mν K) (mkState3 S₀ R₀ 1) I₀ ℓ
      0 ≤ p.1 0 ∧ p.1 0 ≤ S₀ ∧ 0 ≤ p.1 1 ∧ 0 ≤ p.1 2 ∧ p.1 2 ≤ 1 ∧
      p.2.support ⊆ Metric.ball 0 (R_init + (Mφ + 1) * T + 2) ∧
      p.2.real univ ≤ M_init * Real.exp (((S₀ / Npop) * Mβ + Mν) * T) + 1 := by
  refine ⟨viralCFLThreshold Npop Mβ Mν T S₀ M_init, (viralCFLThreshold_props le_rfl).1,
    fun N hN ℓ hℓ ↦ ?_⟩
  obtain ⟨hN1, _, _, hNT⟩ := viralCFLThreshold_props hN
  have hst := viralRescaled_step_ind hNpop hMφ hMβ hMν hφ_meas hφ_bdd hβ_nn hβ_bdd hν_nn hν_bdd
    hS₀ hR₀ hMinit hI₀ hI₀_supp hI₀_mass hK hN ℓ hℓ
  have hsp := spaceStep_mul_le_two hN1 hℓ hNT 1 (by norm_num)
  have hmul := mul_le_mul_of_nonneg_left hℓ (by linarith : 0 ≤ Mφ + 1)
  refine ⟨hst.1, hst.2.1, hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2.1,
    hst.2.2.2.2.2.2.1.trans (Metric.ball_subset_ball (by linarith)), ?_⟩
  have hle := hst.2.2.2.2.2.2.2.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hℓ (by positivity))) hMinit)
  linarith

/-- Uniform continuous-time physical-box bounds along `eulerLASCurve` on `[0, T]`. -/
theorem viralRescaled_eulerLAS_traj_bounds {Npop Mφ Mβ Mν T R_init S₀ R₀ M_init K : ℝ}
    {φ β ν : ℝ → ℝ} (hNpop : 0 < Npop) (hMφ : 0 ≤ Mφ) (hMβ : 0 ≤ Mβ) (hMν : 0 ≤ Mν)
    (hφ_meas : Measurable φ) (hφ_bdd : ∀ u ∈ Ioo (0 : ℝ) 1, |φ u| ≤ Mφ)
    (hβ_nn : ∀ α, 0 ≤ β α) (hβ_bdd : ∀ α, β α ≤ Mβ)
    (hν_nn : ∀ α, 0 ≤ ν α) (hν_bdd : ∀ α, ν α ≤ Mν)
    (_hT : 0 < T) (_hR : 0 < R_init) (hS₀ : 0 ≤ S₀) (hR₀ : 0 ≤ R₀) (hMinit : 0 ≤ M_init)
    {I₀ : Measure (Euc 1)} (hI₀ : IsCompactFiniteMeasure I₀)
    (hI₀_supp : I₀.support ⊆ Metric.ball 0 R_init) (hI₀_mass : I₀.real univ ≤ M_init)
    (hK : viralBoxRadius Npop Mφ Mβ Mν T R_init S₀ M_init ≤ K) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N ≥ N₀, ∀ t ∈ Icc 0 T,
      let p := eulerLASCurve N (viralRescaledG Npop β ν Mν K) (liftPVF1D (quantilePVF φ))
        (viralRescaledS Npop β ν Mν K) (mkState3 S₀ R₀ 1) I₀ t
      0 ≤ p.1 0 ∧ p.1 0 ≤ S₀ ∧ 0 ≤ p.1 1 ∧ 0 ≤ p.1 2 ∧ p.1 2 ≤ 1 ∧ IsCompactFiniteMeasure p.2 ∧
      p.2.support ⊆ Metric.ball 0 (R_init + (Mφ + 1) * T + 2) ∧
      p.2.real univ ≤ M_init * Real.exp (((S₀ / Npop) * Mβ + Mν) * T) + 1 := by
  refine ⟨viralCFLThreshold Npop Mβ Mν T S₀ M_init, (viralCFLThreshold_props le_rfl).1,
    fun N hN t ht ↦ ?_⟩
  obtain ⟨hN1, hN_β, hN_ν, hNT⟩ := viralCFLThreshold_props hN
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  let ℓ := Nat.floor (t * (N : ℝ)); let τ := t - (ℓ : ℝ) * timeStep N
  have hℓ : (ℓ : ℝ) * timeStep N ≤ t := by
    rw [timeStep_def, mul_one_div, div_le_iff₀ hNr]; exact Nat.floor_le (mul_nonneg ht.1 hNr.le)
  have hℓT : (ℓ : ℝ) * timeStep N ≤ T := hℓ.trans ht.2
  have hτ0 : 0 ≤ τ := sub_nonneg.mpr hℓ
  have hτ_step : τ ≤ timeStep N := by
    have hlt : t < ((ℓ : ℝ) + 1) * timeStep N := by
      rw [timeStep_def, mul_one_div, lt_div_iff₀ hNr]; exact Nat.lt_floor_add_one (t * (N : ℝ))
    dsimp only [τ]; linarith
  have hsum : (ℓ : ℝ) * timeStep N + τ = t := by dsimp only [τ]; ring
  obtain ⟨hx0, hx0_le, hx1, hx2, hx2_le, hcf, hsupp, hmass⟩ :=
    viralRescaled_step_ind hNpop hMφ hMβ hMν hφ_meas hφ_bdd hβ_nn hβ_bdd hν_nn hν_bdd
      hS₀ hR₀ hMinit hI₀ hI₀_supp hI₀_mass hK hN ℓ hℓT
  have := hcf.isFiniteMeasure
  have hode := viralRescaled_ode_step_in_box hNpop hMβ hMν hβ_nn hβ_bdd hν_nn hS₀ hMinit hK
    hN1 hN_β hN_ν hℓT hτ0 hτ_step ⟨hx0, hx0_le⟩ hx1 ⟨hx2, hx2_le⟩ hmass
  have hmeas := viralRescaled_meas_step_in_box hNpop hMφ hφ_meas hφ_bdd hβ_nn hβ_bdd hν_nn hν_bdd
    hS₀ hMinit hK hN1 hcf hℓT hτ0 ⟨hx0, hx0_le⟩ hsupp hmass
  rw [eulerLASCurve_def, eulerLASInterp_def]
  have hsp := spaceStep_mul_le_two hN1 hℓT hNT 2 le_rfl
  have hmul := mul_le_mul_of_nonneg_left (hsum ▸ ht.2) (by linarith : 0 ≤ Mφ + 1)
  refine ⟨hode.1, hode.2.1, hode.2.2.1, hode.2.2.2.1, hode.2.2.2.2, hmeas.1,
    hmeas.2.1.trans (Metric.ball_subset_ball (by linarith)), ?_⟩
  have hle := hmeas.2.2.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hsum ▸ ht.2) (by positivity))) hMinit)
  linarith

private theorem viralRescaled_eulerLAS_traj_support_t {Npop Mφ Mβ Mν T R_init S₀ R₀ M_init K : ℝ}
    {φ β ν : ℝ → ℝ} (hNpop : 0 < Npop) (hMφ : 0 ≤ Mφ) (hMβ : 0 ≤ Mβ) (hMν : 0 ≤ Mν)
    (hφ_meas : Measurable φ) (hφ_bdd : ∀ u ∈ Ioo (0 : ℝ) 1, |φ u| ≤ Mφ)
    (hβ_nn : ∀ α, 0 ≤ β α) (hβ_bdd : ∀ α, β α ≤ Mβ)
    (hν_nn : ∀ α, 0 ≤ ν α) (hν_bdd : ∀ α, ν α ≤ Mν)
    (_hT : 0 < T) (_hR : 0 < R_init) (hS₀ : 0 ≤ S₀) (hR₀ : 0 ≤ R₀) (hMinit : 0 ≤ M_init)
    {I₀ : Measure (Euc 1)} (hI₀ : IsCompactFiniteMeasure I₀)
    (hI₀_supp : I₀.support ⊆ Metric.ball 0 R_init) (hI₀_mass : I₀.real univ ≤ M_init)
    (hK : viralBoxRadius Npop Mφ Mβ Mν T R_init S₀ M_init ≤ K)
    {N : ℕ} (hN : viralCFLThreshold Npop Mβ Mν T S₀ M_init ≤ N) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (eulerLASCurve N (viralRescaledG Npop β ν Mν K) (liftPVF1D (quantilePVF φ))
      (viralRescaledS Npop β ν Mν K) (mkState3 S₀ R₀ 1) I₀ t).2.support ⊆
      Metric.ball 0 (R_init + (Mφ + 1) * t + (T + 2) / (N : ℝ)) := by
  obtain ⟨hN1, _, _, _⟩ := viralCFLThreshold_props hN
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  let ℓ := Nat.floor (t * (N : ℝ)); let τ := t - (ℓ : ℝ) * timeStep N
  have hℓ : (ℓ : ℝ) * timeStep N ≤ t := by
    rw [timeStep_def, mul_one_div, div_le_iff₀ hNr]; exact Nat.floor_le (mul_nonneg ht.1 hNr.le)
  have hℓT : (ℓ : ℝ) * timeStep N ≤ T := hℓ.trans ht.2
  have hτ0 : 0 ≤ τ := sub_nonneg.mpr hℓ
  have hsum : (ℓ : ℝ) * timeStep N + τ = t := by dsimp only [τ]; ring
  obtain ⟨hx0, hx0_le, _, _, _, hcf, hsupp, hmass⟩ :=
    viralRescaled_step_ind hNpop hMφ hMβ hMν hφ_meas hφ_bdd hβ_nn hβ_bdd hν_nn hν_bdd
      hS₀ hR₀ hMinit hI₀ hI₀_supp hI₀_mass hK hN ℓ hℓT
  have hmeas := viralRescaled_meas_step_in_box hNpop hMφ hφ_meas hφ_bdd hβ_nn hβ_bdd hν_nn hν_bdd
    hS₀ hMinit hK hN1 hcf hℓT hτ0 ⟨hx0, hx0_le⟩ hsupp hmass
  have hsp : ((ℓ + 2 : ℕ) : ℝ) * spaceStep N ≤ (T + 2) / (N : ℝ) := by
    rw [spaceStep_def, mul_one_div, show ((ℓ + 2 : ℕ) : ℝ) / ((N : ℝ) ^ 2) =
        ((ℓ : ℝ) * timeStep N + 2 * (1 / (N : ℝ))) / (N : ℝ) by
          rw [timeStep_def]; push_cast; field_simp]
    have hN1r : (1 : ℝ) / (N : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hN1) (by positivity)
    exact div_le_div_of_nonneg_right (by linarith) hNr.le
  rw [eulerLASCurve_def, eulerLASInterp_def]
  exact hmeas.2.1.trans (Metric.ball_subset_ball (by rw [hsum]; linarith))

private def viralUnclampedG (Npop : ℝ) (β ν : ℝ → ℝ) (Mν : ℝ) (x : Euc 3)
    (J : Measure (Euc 1)) : Euc 3 :=
  mkState3 (-(x 0 / Npop) * clamp0 1 (x 2) * ∫ y, β (euc1ToReal y) ∂J)
    (clamp0 1 (x 2) * ∫ y, ν (euc1ToReal y) ∂J) (-Mν * clamp0 1 (x 2))

private def viralUnclampedS (Npop : ℝ) (β ν : ℝ → ℝ) (Mν : ℝ) (J : Measure (Euc 1))
    (x : Euc 3) : Measure (Euc 1) :=
  J.withDensity (fun y ↦ ENNReal.ofReal ((x 0 / Npop) * β (euc1ToReal y) + (Mν - ν (euc1ToReal y))))

private theorem viralRescaled_eq_unclamped_in_box {Npop : ℝ} {β ν : ℝ → ℝ} {Mν K : ℝ}
    {x : Euc 3} {J : Measure (Euc 1)} [IsFiniteMeasure J]
    (hx0 : 0 ≤ x 0 ∧ x 0 ≤ K) (hJ_supp : J.support ⊆ Metric.ball 0 K) (hJ_mass : J.real univ ≤ K) :
    viralRescaledG Npop β ν Mν K x J = viralUnclampedG Npop β ν Mν x J ∧
    viralRescaledS Npop β ν Mν K J x = viralUnclampedS Npop β ν Mν J x := by
  have hx0_c : clamp0 K (x 0) = x 0 := clamp0_eq_self hx0.1 hx0.2
  have hJ_c : massClamp K J = J := massClamp_eq_self hJ_mass
  refine ⟨by rw [viralRescaledG_def, viralUnclampedG, hx0_c, hJ_c], ?_⟩
  rw [viralRescaledS_def, viralUnclampedS, hJ_c, hx0_c]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_iff.mpr J.measure_compl_support] with y hy
  have hyK : |euc1ToReal y| ≤ K := by
    rw [← Real.norm_eq_abs, euc1ToReal.norm_map]
    have hyb := hJ_supp hy; rw [Metric.mem_ball, dist_zero_right] at hyb; exact hyb.le
  rw [spatialCutoff_eq_one hyK, one_mul]

/-- Cutoff independence of `eulerLASCurve` for all `K₁, K₂ ≥ viralBoxRadius` and `N ≥ N₀`. -/
theorem viralRescaled_eulerLAS_cutoff_indep {Npop Mφ Mβ Mν T R_init S₀ R₀ M_init K₁ K₂ : ℝ}
    {φ β ν : ℝ → ℝ} (hNpop : 0 < Npop) (hMφ : 0 ≤ Mφ) (hMβ : 0 ≤ Mβ) (hMν : 0 ≤ Mν)
    (hφ_meas : Measurable φ) (hφ_bdd : ∀ u ∈ Ioo (0 : ℝ) 1, |φ u| ≤ Mφ)
    (hβ_nn : ∀ α, 0 ≤ β α) (hβ_bdd : ∀ α, β α ≤ Mβ)
    (hν_nn : ∀ α, 0 ≤ ν α) (hν_bdd : ∀ α, ν α ≤ Mν)
    (_hT : 0 < T) (_hR : 0 < R_init) (hS₀ : 0 ≤ S₀) (hR₀ : 0 ≤ R₀) (hMinit : 0 ≤ M_init)
    {I₀ : Measure (Euc 1)} (hI₀ : IsCompactFiniteMeasure I₀)
    (hI₀_supp : I₀.support ⊆ Metric.ball 0 R_init) (hI₀_mass : I₀.real univ ≤ M_init)
    (hK₁ : viralBoxRadius Npop Mφ Mβ Mν T R_init S₀ M_init ≤ K₁)
    (hK₂ : viralBoxRadius Npop Mφ Mβ Mν T R_init S₀ M_init ≤ K₂) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N ≥ N₀, ∀ t ∈ Icc 0 T,
      eulerLASCurve N (viralRescaledG Npop β ν Mν K₁) (liftPVF1D (quantilePVF φ))
        (viralRescaledS Npop β ν Mν K₁) (mkState3 S₀ R₀ 1) I₀ t =
      eulerLASCurve N (viralRescaledG Npop β ν Mν K₂) (liftPVF1D (quantilePVF φ))
        (viralRescaledS Npop β ν Mν K₂) (mkState3 S₀ R₀ 1) I₀ t := by
  refine ⟨viralCFLThreshold Npop Mβ Mν T S₀ M_init, (viralCFLThreshold_props le_rfl).1,
    fun N hN t ht ↦ ?_⟩
  obtain ⟨hN1, _, _, hNT⟩ := viralCFLThreshold_props hN
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hbox_K : ∀ K : ℝ, viralBoxRadius Npop Mφ Mβ Mν T R_init S₀ M_init ≤ K →
      S₀ ≤ K ∧ R_init + (Mφ + 1) * T + 2 ≤ K ∧
        M_init * Real.exp (((S₀ / Npop) * Mβ + Mν) * T) ≤ K := fun K hK ↦ by
    rw [viralBoxRadius_def] at hK
    refine ⟨(le_max_left _ _).trans ((le_max_left _ _).trans hK), ?_, ?_⟩
    · linarith [le_max_right S₀ (R_init + (Mφ + 1) * T + 3),
        le_max_left (max S₀ (R_init + (Mφ + 1) * T + 3))
          (M_init * Real.exp (((S₀ / Npop) * Mβ + Mν) * T) + 2)]
    · linarith [le_max_right (max S₀ (R_init + (Mφ + 1) * T + 3))
        (M_init * Real.exp (((S₀ / Npop) * Mβ + Mν) * T) + 2)]
  have h_eq_unclamped : ∀ K : ℝ, viralBoxRadius Npop Mφ Mβ Mν T R_init S₀ M_init ≤ K →
      ∀ ℓ : ℕ, (ℓ : ℝ) * timeStep N ≤ T →
      eulerLASStep N (viralRescaledG Npop β ν Mν K) (liftPVF1D (quantilePVF φ))
        (viralRescaledS Npop β ν Mν K) (mkState3 S₀ R₀ 1) I₀ ℓ =
      eulerLASStep N (viralUnclampedG Npop β ν Mν) (liftPVF1D (quantilePVF φ))
        (viralUnclampedS Npop β ν Mν) (mkState3 S₀ R₀ 1) I₀ ℓ := by
    intro K hK ℓ hℓ; obtain ⟨hS_K, hR_K, hM_K⟩ := hbox_K K hK
    induction ℓ with
    | zero => rw [eulerLASStep_zero, eulerLASStep_zero]
    | succ k ih =>
      have hts_nn : 0 ≤ timeStep N := by rw [timeStep_def]; positivity
      have hk : (k : ℝ) * timeStep N ≤ T :=
        (by push_cast; nlinarith : (k : ℝ) * timeStep N ≤ ((k + 1 : ℕ) : ℝ) * timeStep N).trans hℓ
      obtain ⟨hx0, hx0_le, _, _, _, hcf, hsupp, hmass⟩ :=
        viralRescaled_step_ind hNpop hMφ hMβ hMν hφ_meas hφ_bdd hβ_nn hβ_bdd hν_nn hν_bdd
          hS₀ hR₀ hMinit hI₀ hI₀_supp hI₀_mass hK hN k hk
      have := hcf.isFiniteMeasure
      have hsp := spaceStep_mul_le_two hN1 hk hNT 1 (by norm_num)
      have hmul := mul_le_mul_of_nonneg_left hk (by linarith : 0 ≤ Mφ + 1)
      obtain ⟨hg_eq, hs_eq⟩ := viralRescaled_eq_unclamped_in_box ⟨hx0, hx0_le.trans hS_K⟩
        (hsupp.trans (Metric.ball_subset_ball (by linarith)))
        (hmass.trans ((mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hk (by positivity))) hMinit).trans hM_K))
      rw [eulerLASStep_succ, eulerLASStep_succ, hg_eq, hs_eq, ih hk]
  let ℓ := Nat.floor (t * (N : ℝ))
  have hℓT : (ℓ : ℝ) * timeStep N ≤ T := by
    calc (ℓ : ℝ) * timeStep N = (ℓ : ℝ) / (N : ℝ) := by rw [timeStep_def, mul_one_div]
      _ ≤ (t * (N : ℝ)) / (N : ℝ) :=
          div_le_div_of_nonneg_right (Nat.floor_le (mul_nonneg ht.1 hNr.le)) hNr.le
      _ = t := mul_div_cancel_right₀ t hNr.ne'
      _ ≤ T := ht.2
  set p₁ := eulerLASStep N (viralRescaledG Npop β ν Mν K₁) (liftPVF1D (quantilePVF φ))
    (viralRescaledS Npop β ν Mν K₁) (mkState3 S₀ R₀ 1) I₀ ℓ
  set p₂ := eulerLASStep N (viralRescaledG Npop β ν Mν K₂) (liftPVF1D (quantilePVF φ))
    (viralRescaledS Npop β ν Mν K₂) (mkState3 S₀ R₀ 1) I₀ ℓ
  have hp12 : p₁ = p₂ := (h_eq_unclamped K₁ hK₁ ℓ hℓT).trans (h_eq_unclamped K₂ hK₂ ℓ hℓT).symm
  obtain ⟨hx0, hx0_le, _, _, _, hcf, hsupp, hmass⟩ :=
    viralRescaled_step_ind hNpop hMφ hMβ hMν hφ_meas hφ_bdd hβ_nn hβ_bdd hν_nn hν_bdd
      hS₀ hR₀ hMinit hI₀ hI₀_supp hI₀_mass hK₁ hN ℓ hℓT
  have := hcf.isFiniteMeasure
  have hsp := spaceStep_mul_le_two hN1 hℓT hNT 1 (by norm_num)
  have hmul := mul_le_mul_of_nonneg_left hℓT (by linarith : 0 ≤ Mφ + 1)
  have hsupp_box := hsupp.trans (Metric.ball_subset_ball (by linarith :
    R_init + (Mφ + 1) * ((ℓ : ℝ) * timeStep N) + ((ℓ + 1 : ℕ) : ℝ) * spaceStep N ≤
      R_init + (Mφ + 1) * T + 2))
  have hmass_box := hmass.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hℓT (by positivity))) hMinit)
  obtain ⟨hS1, hR1, hM1⟩ := hbox_K K₁ hK₁; obtain ⟨hS2, hR2, hM2⟩ := hbox_K K₂ hK₂
  obtain ⟨hg1, hs1⟩ := viralRescaled_eq_unclamped_in_box (Npop := Npop) (β := β) (ν := ν) (Mν := Mν)
    ⟨hx0, hx0_le.trans hS1⟩ (hsupp_box.trans (Metric.ball_subset_ball hR1)) (hmass_box.trans hM1)
  obtain ⟨hg2, hs2⟩ := viralRescaled_eq_unclamped_in_box (Npop := Npop) (β := β) (ν := ν) (Mν := Mν)
    ⟨hx0, hx0_le.trans hS2⟩ (hsupp_box.trans (Metric.ball_subset_ball hR2)) (hmass_box.trans hM2)
  dsimp only [p₁, p₂, ℓ] at hp12 hg1 hs1 hg2 hs2
  rw [eulerLASCurve_def, eulerLASInterp_def, eulerLASCurve_def, eulerLASInterp_def, ← hp12,
    hg1, hs1, hg2, hs2]

private lemma gWassDist_le_stateDist {m : ℕ} (p q : Euc m × Measure (Euc 1)) :
    gWassDist p.2 q.2 ≤ stateDist p q := by rw [stateDist_def]; linarith [norm_nonneg (p.1 - q.1)]

private lemma norm_sub_le_stateDist {m : ℕ} (p q : Euc m × Measure (Euc 1)) :
    ‖p.1 - q.1‖ ≤ stateDist p q := by rw [stateDist_def]; linarith [gWassDist_nonneg p.2 q.2]

/-- Preservation of physical-box bounds under uniform `stateDist` convergence of
Euler-LAS curves. -/
theorem viralRescaled_limit_in_box {Npop Mφ Mβ Mν T R_init S₀ R₀ M_init K : ℝ}
    {φ β ν : ℝ → ℝ} (hNpop : 0 < Npop) (hMφ : 0 ≤ Mφ) (hMβ : 0 ≤ Mβ) (hMν : 0 ≤ Mν)
    (hφ_meas : Measurable φ) (hφ_bdd : ∀ u ∈ Ioo (0 : ℝ) 1, |φ u| ≤ Mφ)
    (hβ_nn : ∀ α, 0 ≤ β α) (hβ_bdd : ∀ α, β α ≤ Mβ)
    (hν_nn : ∀ α, 0 ≤ ν α) (hν_bdd : ∀ α, ν α ≤ Mν)
    (hT : 0 < T) (hR : 0 < R_init) (hS₀ : 0 ≤ S₀) (hR₀ : 0 ≤ R₀) (hMinit : 0 ≤ M_init)
    {I₀ : Measure (Euc 1)} (hI₀ : IsCompactFiniteMeasure I₀)
    (hI₀_supp : I₀.support ⊆ Metric.ball 0 R_init) (hI₀_mass : I₀.real univ ≤ M_init)
    (hK : viralBoxRadius Npop Mφ Mβ Mν T R_init S₀ M_init ≤ K)
    {sub : ℕ → ℕ} (hsub : StrictMono sub) {x : ℝ → Euc 3} {J : ℝ → Measure (Euc 1)}
    (hJ_cf : ∀ t ∈ Icc 0 T, IsCompactFiniteMeasure (J t))
    (htend : ∀ t ∈ Icc 0 T, Tendsto (fun k ↦ stateDist
      (eulerLASCurve (sub k) (viralRescaledG Npop β ν Mν K) (liftPVF1D (quantilePVF φ))
        (viralRescaledS Npop β ν Mν K) (mkState3 S₀ R₀ 1) I₀ t) (x t, J t)) atTop (𝓝 0)) :
    ∀ t ∈ Icc 0 T,
      0 ≤ x t 0 ∧ x t 0 ≤ S₀ ∧ 0 ≤ x t 1 ∧ 0 ≤ x t 2 ∧ x t 2 ≤ 1 ∧
      (J t).support ⊆ Metric.closedBall 0 (R_init + (Mφ + 1) * t) ∧
      (J t).real univ ≤ M_init * Real.exp (((S₀ / Npop) * Mβ + Mν) * T) + 1 := by
  obtain ⟨N₀_bd, _, hbd⟩ := viralRescaled_eulerLAS_traj_bounds hNpop hMφ hMβ hMν hφ_meas hφ_bdd
    hβ_nn hβ_bdd hν_nn hν_bdd hT hR hS₀ hR₀ hMinit hI₀ hI₀_supp hI₀_mass hK
  let N_cfl : ℕ := viralCFLThreshold Npop Mβ Mν T S₀ M_init
  let N₀ : ℕ := max N₀_bd N_cfl
  intro t ht
  have := (hJ_cf t ht).isFiniteMeasure
  let c := fun k ↦ eulerLASCurve (sub (k + N₀)) (viralRescaledG Npop β ν Mν K)
    (liftPVF1D (quantilePVF φ)) (viralRescaledS Npop β ν Mν K) (mkState3 S₀ R₀ 1) I₀ t
  have hk_bd : ∀ k, 0 ≤ (c k).1 0 ∧ (c k).1 0 ≤ S₀ ∧ 0 ≤ (c k).1 1 ∧ 0 ≤ (c k).1 2 ∧
      (c k).1 2 ≤ 1 ∧ IsCompactFiniteMeasure (c k).2 ∧
      (c k).2.support ⊆ Metric.ball 0 (R_init + (Mφ + 1) * T + 2) ∧
      (c k).2.real univ ≤ M_init * Real.exp (((S₀ / Npop) * Mβ + Mν) * T) + 1 :=
    fun k ↦ hbd (sub (k + N₀))
      (le_trans (le_max_left _ _) (le_trans (Nat.le_add_left N₀ k) (hsub.id_le _))) t ht
  have hfin_k : ∀ k, IsFiniteMeasure (c k).2 := fun k ↦ (hk_bd k).2.2.2.2.2.1.isFiniteMeasure
  have hWg : Tendsto (fun k ↦ gWassDist (c k).2 (J t)) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ gWassDist_nonneg _ _) (fun k ↦ gWassDist_le_stateDist (c k) (x t, J t))
      ((htend t ht).comp (tendsto_add_atTop_nat N₀))
  have hx_tend : Tendsto (fun k ↦ (c k).1) atTop (𝓝 (x t)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ norm_sub_le_stateDist (c k) (x t, J t))
      ((htend t ht).comp (tendsto_add_atTop_nat N₀))
  have hcoord : ∀ i : Fin 3, Tendsto (fun k ↦ (c k).1 i) atTop (𝓝 (x t i)) := fun i ↦
    ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i).tendsto (x t)).comp hx_tend
  have hJ_supp : (J t).support ⊆ Metric.closedBall 0 (R_init + (Mφ + 1) * t) := by
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let k₀ : ℕ := Nat.ceil ((T + 2) / ε) + 1
    have hWg_shift : Tendsto (fun k ↦ gWassDist (c (k + k₀)).2 (J t)) atTop (𝓝 0) :=
      hWg.comp (tendsto_add_atTop_nat k₀)
    have hfin_shift : ∀ k, IsFiniteMeasure (c (k + k₀)).2 := fun k ↦ hfin_k (k + k₀)
    have hsupp_shift : ∀ k, (c (k + k₀)).2.support ⊆
        Metric.closedBall 0 (R_init + (Mφ + 1) * t + ε) := fun k ↦ by
      have hN_ge : N_cfl ≤ sub (k + k₀ + N₀) :=
        le_trans (le_max_right _ _) (le_trans (Nat.le_add_left N₀ (k + k₀)) (hsub.id_le _))
      have hsub_ge : (T + 2) / ε ≤ (sub (k + k₀ + N₀) : ℝ) := by
        have hk0 : (T + 2) / ε ≤ (k₀ : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
        exact hk0.trans (by exact_mod_cast le_trans (Nat.le_add_left k₀ k |>.trans
          (Nat.le_add_right (k + k₀) N₀)) (hsub.id_le _))
      have hsub_pos : (0 : ℝ) < (sub (k + k₀ + N₀) : ℝ) :=
        lt_of_lt_of_le (by positivity) hsub_ge
      have hdiv_le : (T + 2) / (sub (k + k₀ + N₀) : ℝ) ≤ ε :=
        (div_le_iff₀ hsub_pos).mpr (by
          calc T + 2 = ε * ((T + 2) / ε) := by field_simp [hε.ne']
            _ ≤ ε * (sub (k + k₀ + N₀) : ℝ) := mul_le_mul_of_nonneg_left hsub_ge hε.le)
      have hs := viralRescaled_eulerLAS_traj_support_t hNpop hMφ hMβ hMν hφ_meas hφ_bdd
        hβ_nn hβ_bdd hν_nn hν_bdd hT hR hS₀ hR₀ hMinit hI₀ hI₀_supp hI₀_mass hK hN_ge ht
      exact hs.trans ((Metric.ball_subset_ball (by linarith)).trans Metric.ball_subset_closedBall)
    have hy_eps := (support_subset_closedBall_of_tendsto_gWassDist hsupp_shift hWg_shift).1 hy
    simpa [Metric.mem_closedBall, dist_zero_right] using hy_eps
  refine ⟨ge_of_tendsto (hcoord 0) (Eventually.of_forall fun k ↦ (hk_bd k).1),
    le_of_tendsto (hcoord 0) (Eventually.of_forall fun k ↦ (hk_bd k).2.1),
    ge_of_tendsto (hcoord 1) (Eventually.of_forall fun k ↦ (hk_bd k).2.2.1),
    ge_of_tendsto (hcoord 2) (Eventually.of_forall fun k ↦ (hk_bd k).2.2.2.1),
    le_of_tendsto (hcoord 2) (Eventually.of_forall fun k ↦ (hk_bd k).2.2.2.2.1),
    hJ_supp, ?_⟩
  have hmass_lim : Tendsto (fun k ↦ (c k).2.real univ) atTop (𝓝 ((J t).real univ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ by
      rw [Real.norm_eq_abs]; exact abs_measureReal_sub_le_gWassDist _ _) hWg
  exact le_of_tendsto hmass_lim (Eventually.of_forall fun k ↦ (hk_bd k).2.2.2.2.2.2.2)

/-! ### 4. Un-Rescaling to `IsViralModelSolution` -/

private lemma ac_of_eq_add_integral_vr {h g : ℝ → ℝ} {T c : ℝ} (hT : 0 ≤ T)
    (hg : IntervalIntegrable g volume 0 T) (heq : ∀ t ∈ Icc 0 T, h t = c + ∫ τ in (0 : ℝ)..t, g τ) :
    AbsolutelyContinuousOnInterval h 0 T := by
  have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ c) 0 T :=
    (LipschitzOnWith.of_dist_le_mul (K := 0) fun _ _ _ _ ↦ by simp).absolutelyContinuousOnInterval
  have hAC := hg.absolutelyContinuousOnInterval_intervalIntegral
    (c := 0) (by rw [uIcc_of_le hT]; exact ⟨le_rfl, hT⟩)
  refine (hc.add hAC).congr fun t ht ↦ ?_; rw [uIcc_of_le hT] at ht; exact (heq t ht).symm

private lemma ac_exp_mul_vr (c T : ℝ) (hT : 0 ≤ T) :
    AbsolutelyContinuousOnInterval (fun t : ℝ ↦ Real.exp (c * t)) 0 T := by
  have hcont : Continuous (fun t : ℝ ↦ c * Real.exp (c * t)) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  refine ac_of_eq_add_integral_vr (c := 1) hT (hcont.intervalIntegrable 0 T) fun t _ ↦ ?_
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun τ ↦ Real.exp (c * τ)) (f' := fun τ ↦ c * Real.exp (c * τ)) (a := 0) (b := t)
    (fun τ _ ↦ by simpa [mul_comm] using ((hasDerivAt_id τ).const_mul c).exp)
    (hcont.intervalIntegrable 0 t)
  rw [mul_zero, Real.exp_zero] at hftc; linarith

private lemma ac_const_of_ae_hasDerivAt_zero_vr {h : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hAC : AbsolutelyContinuousOnInterval h 0 T)
    (hd : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), HasDerivAt h 0 t) :
    ∀ t ∈ Icc 0 T, h t = h 0 := by
  intro t ht
  have hACt := hAC.mono (by rw [uIcc_of_le ht.1, uIcc_of_le hT.le]; exact Icc_subset_Icc_right ht.2)
  have hdt : ∀ᵐ s, s ∈ uIcc 0 t → HasDerivAt h 0 s := by
    rw [ae_restrict_iff' measurableSet_Icc] at hd
    filter_upwards [hd] with s hs hsI; rw [uIcc_of_le ht.1] at hsI; exact hs ⟨hsI.1,
      hsI.2.trans ht.2⟩
  obtain ⟨C, hC⟩ := hACt.const_of_ae_hasDerivAt_zero hdt
  have h0 := hC 0 (by rw [uIcc_of_le ht.1]; exact ⟨le_rfl, ht.1⟩)
  have ht' := hC t (by rw [uIcc_of_le ht.1]; exact ⟨ht.1, le_rfl⟩)
  linarith

private lemma ae_hasDerivAt_of_eq_add_integral_vr {h g : ℝ → ℝ} {T c : ℝ} (hT : 0 ≤ T)
    (hg : IntervalIntegrable g volume 0 T) (heq : ∀ t ∈ Icc 0 T, h t = c + ∫ τ in (0 : ℝ)..t, g τ) :
    ∀ᵐ t ∂(volume.restrict (Icc 0 T)), HasDerivAt h (g t) t := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral hg] with t ht_ae ht_oo
  have htu : t ∈ uIcc 0 T := by rw [uIcc_of_le hT]; exact Ioo_subset_Icc_self ht_oo
  have hc0 : (0 : ℝ) ∈ uIcc 0 T := by rw [uIcc_of_le hT]; exact ⟨le_rfl, hT⟩
  refine ((ht_ae htu 0 hc0).const_add c).congr_of_eventuallyEq
    (Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Ioo 0 T, isOpen_Ioo.mem_nhds ht_oo, fun s hs ↦ heq s (Ioo_subset_Icc_self hs)⟩)

private lemma continuousOn_integral_of_odemde {m : ℕ}
    {g : Euc m → Measure (Euc 1) → Euc m} {V : Measure (Euc 1) → Measure (TangentEuc 1)}
    {s : Measure (Euc 1) → Euc m → Measure (Euc 1)} {T : ℝ} (hT : 0 < T) {x₀ : Euc m}
    {I₀ : Measure (Euc 1)} {x : ℝ → Euc m} {J : ℝ → Measure (Euc 1)}
    (hsol : IsODEMDESolution g V s T x₀ I₀ x J)
    {K : ℝ} (hsupp : ∀ t ∈ Icc 0 T, (J t).support ⊆ Metric.ball 0 K)
    {h : ℝ → ℝ} (hh_cont : Continuous h) :
    ContinuousOn (fun t ↦ ∫ y, h (euc1ToReal y) ∂(J t)) (Icc 0 T) := by
  obtain ⟨_, _, _, ⟨C, hC_pos, hJ_bd⟩, hweak⟩ := isODEMDESolution_iff.mp hsol
  let R_supp : ℝ := max K 1
  have hR_pos : 0 < R_supp := lt_of_lt_of_le zero_lt_one (le_max_right K 1)
  have hsupp' : ∀ t ∈ Icc 0 T, (J t).support ⊆ Metric.ball 0 R_supp := fun t ht ↦
    (hsupp t ht).trans (Metric.ball_subset_ball (le_max_left K 1))
  let b : ContDiffBump (0 : Euc 1) := ⟨R_supp, R_supp + 1, hR_pos, by linarith⟩
  have hh_int : ∀ t ∈ Icc 0 T, Integrable (fun y ↦ h (euc1ToReal y)) (J t) := fun t ht ↦ by
    have := (hJ_bd t ht).1.isFiniteMeasure
    have hbh := (b.continuous.mul
      (hh_cont.comp euc1ToReal.continuous)).integrable_of_hasCompactSupport
      b.hasCompactSupport.mul_right (μ := J t)
    refine hbh.congr ((ae_iff.mpr (J t).measure_compl_support).mono fun y hy ↦ ?_)
    change ⇑b y * h (euc1ToReal y) = h (euc1ToReal y)
    rw [b.one_of_mem_closedBall (Metric.ball_subset_closedBall (hsupp' t ht hy)), one_mul]
  rw [Metric.continuousOn_iff]; intro t₀ ht₀ ε hε
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn (-R_supp) R_supp h hh_cont.continuousOn
    (ε / (3 * C)) (by positivity)
  let φ : Euc 1 → ℝ := fun y ↦ ⇑b y * P.eval (euc1ToReal y)
  have hPcd : ContDiff ℝ (⊤ : ℕ∞) (fun α : ℝ ↦ P.eval α) := by
    simpa [Polynomial.coe_aeval_eq_eval] using P.contDiff_aeval (R := ℝ) (𝕜 := ℝ) (⊤ : ℕ∞)
  let e1 : Euc 1 →L[ℝ] ℝ := euc1ToReal.toLinearIsometry.toContinuousLinearMap
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ :=
    b.contDiff.mul (hPcd.comp (e1.contDiff : ContDiff ℝ (⊤ : ℕ∞) e1))
  have hφ_supp : HasCompactSupport φ := b.hasCompactSupport.mul_right
  obtain ⟨_, _, hφ_AC, _⟩ := hweak φ hφ_cd hφ_supp
  have hφ_cont : ContinuousOn (fun t ↦ ∫ y, φ y ∂(J t)) (Icc 0 T) := by
    simpa [uIcc_of_le hT.le] using hφ_AC.continuousOn
  obtain ⟨δ, hδ_pos, hδ⟩ := (Metric.continuousOn_iff.mp hφ_cont) t₀ ht₀ (ε / 3) (by positivity)
  have herr : ∀ t ∈ Icc 0 T, |∫ y, φ y ∂(J t) - ∫ y, h (euc1ToReal y) ∂(J t)| ≤ ε / 3 :=
    fun t ht ↦ by
    have := (hJ_bd t ht).1.isFiniteMeasure
    have hdiff_ae : (fun y ↦ |φ y - h (euc1ToReal y)|) ≤ᵐ[J t] fun _ ↦ ε / (3 * C) := by
      refine (ae_iff.mpr (J t).measure_compl_support).mono fun y hy ↦ ?_
      have hb1 : ⇑b y = 1 := b.one_of_mem_closedBall
        (Metric.ball_subset_closedBall (hsupp' t ht hy) : y ∈ Metric.closedBall (0 : Euc 1) b.rIn)
      have hy_abs : |euc1ToReal y| ≤ R_supp := by
        rw [← Real.norm_eq_abs, euc1ToReal.norm_map]
        have hyb := hsupp' t ht hy; rw [Metric.mem_ball, dist_zero_right] at hyb; exact hyb.le
      simpa [φ, hb1] using (hP (euc1ToReal y) (abs_le.mp hy_abs)).le
    calc |∫ y, φ y ∂(J t) - ∫ y, h (euc1ToReal y) ∂(J t)|
        = |∫ y, (φ y - h (euc1ToReal y)) ∂(J t)| := by
          rw [integral_sub (hφ_cd.continuous.integrable_of_hasCompactSupport hφ_supp) (hh_int t ht)]
      _ ≤ ∫ y, |φ y - h (euc1ToReal y)| ∂(J t) :=
          (Real.norm_eq_abs _).symm ▸ norm_integral_le_integral_norm _
      _ ≤ ∫ _, ε / (3 * C) ∂(J t) :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
            (integrable_const _) hdiff_ae
      _ = (ε / (3 * C)) * (J t).real univ := by rw [integral_const, smul_eq_mul, mul_comm]
      _ ≤ (ε / (3 * C)) * C := by gcongr; exact (hJ_bd t ht).2
      _ = ε / 3 := by field_simp [hC_pos.ne']
  refine ⟨δ, hδ_pos, fun t ht hdist ↦ ?_⟩
  have h1 := herr t ht; have h2 := hδ t ht hdist; have h3 := herr t₀ ht₀
  rw [Real.dist_eq, abs_sub_lt_iff] at h2 ⊢; rw [abs_le] at h1 h3; constructor <;> linarith

/-- Un-rescaling theorem: any weak ODE-MDE solution `(x, J)` to the rescaled cutoff system on
`[0, T]` remaining inside the un-clamped physical box satisfies `x(t)_2 = e^{-M_ν t}` and yields
a weak solution `(S, R, I)` to the original viral mutation ODE-MDE system
`IsViralModelSolution`. -/
theorem unrescale_isViralModelSolution {Npop : ℝ} {φ β ν : ℝ → ℝ} {Mν K T S₀ R₀ : ℝ}
    (hT : 0 < T) (hN : 0 < Npop) (hβ_cont : Continuous β) (hν_cont : Continuous ν)
    (hβ_nn : ∀ α, 0 ≤ β α) (hν_bdd : ∀ α, ν α ≤ Mν)
    {I₀ : Measure (Euc 1)} {x : ℝ → Euc 3} {J : ℝ → Measure (Euc 1)}
    (hsol : IsODEMDESolution (viralRescaledG Npop β ν Mν K) (liftPVF1D (quantilePVF φ))
      (viralRescaledS Npop β ν Mν K) T (mkState3 S₀ R₀ 1) I₀ x J)
    (hbox : ∀ t ∈ Icc 0 T, 0 ≤ x t 0 ∧ x t 0 ≤ K ∧ 0 ≤ x t 2 ∧ x t 2 ≤ 1 ∧
      (J t).support ⊆ Metric.ball 0 K ∧ (J t).real univ ≤ K) :
    (∀ t ∈ Icc 0 T, x t 2 = Real.exp (-Mν * t)) ∧
    IsViralModelSolution Npop (liftPVF1D (quantilePVF φ)) β ν T S₀ R₀ I₀
      (fun t ↦ x t 0) (fun t ↦ x t 1) (fun t ↦ ENNReal.ofReal (Real.exp (-Mν * t)) • J t) := by
  obtain ⟨hxAC, hxEq, hJ0, ⟨C_J, hCJ_pos, hJ_cf⟩, hJweak⟩ := isODEMDESolution_iff.mp hsol
  have hIβ_cont :=
    continuousOn_integral_of_odemde hT hsol (fun t ht ↦ (hbox t ht).2.2.2.2.1) hβ_cont
  have hIν_cont :=
    continuousOn_integral_of_odemde hT hsol (fun t ht ↦ (hbox t ht).2.2.2.2.1) hν_cont
  have hx_cont : ContinuousOn x (Icc 0 T) := by simpa [uIcc_of_le hT.le] using hxAC.continuousOn
  have hx_coord_cont : ∀ i : Fin 3, ContinuousOn (fun t ↦ x t i) (Icc 0 T) := fun i ↦
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i).comp_continuousOn hx_cont
  have hunclamp : ∀ t ∈ Icc 0 T,
      clamp0 K (x t 0) = x t 0 ∧ clamp0 1 (x t 2) = x t 2 ∧ massClamp K (J t) = J t := by
    intro t ht; have := (hJ_cf t ht).1.isFiniteMeasure; obtain ⟨h1, h2, h3, h4, _, h6⟩ := hbox t ht
    exact ⟨clamp0_eq_self h1 h2, clamp0_eq_self h3 h4, massClamp_eq_self h6⟩
  have hg_cont : ContinuousOn (fun τ ↦ viralRescaledG Npop β ν Mν K (x τ) (J τ)) (Icc 0 T) := by
    have hsm : ContinuousOn (fun τ ↦
        (-(x τ 0 / Npop) * x τ 2 * ∫ y, β (euc1ToReal y) ∂(J τ)) • mkState3 1 0 0 +
        (x τ 2 * ∫ y, ν (euc1ToReal y) ∂(J τ)) • mkState3 0 1 0 +
        (-Mν * x τ 2) • mkState3 0 0 1) (Icc 0 T) :=
      (((((hx_coord_cont 0).div_const Npop).neg.mul (hx_coord_cont 2)).mul hIβ_cont).smul
          continuousOn_const).add
        (((hx_coord_cont 2).mul hIν_cont).smul continuousOn_const) |>.add
        ((continuousOn_const.mul (hx_coord_cont 2)).smul continuousOn_const)
    refine hsm.congr fun τ hτ ↦ ?_; obtain ⟨hc0, hc2, hcJ⟩ := hunclamp τ hτ
    ext i; fin_cases i <;> simp [viralRescaledG_def, hc0, hc2, hcJ]
  have hx_unclamped : ∀ i : Fin 3, ∀ t ∈ Icc 0 T,
      x t i = mkState3 S₀ R₀ 1 i +
        ∫ τ in (0 : ℝ)..t, (viralUnclampedG Npop β ν Mν (x τ) (J τ)) i := by
    intro i t ht; let proj : Euc 3 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i
    have hint := (hg_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc (μ :=
      volume) ht.1
    have h1 := congrArg proj (hxEq t ht)
    rw [map_add, ← proj.intervalIntegral_comp_comm hint] at h1
    change proj (x t) = proj (mkState3 S₀ R₀ 1) +
      ∫ τ in (0 : ℝ)..t, proj (viralUnclampedG Npop β ν Mν (x τ) (J τ))
    rw [h1]; congr 1; refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le ht.1] at hτ
    obtain ⟨hc0, hc2, hcJ⟩ := hunclamp τ ⟨hτ.1, hτ.2.trans ht.2⟩
    change (viralRescaledG Npop β ν Mν K (x τ) (J τ)) i =
      (viralUnclampedG Npop β ν Mν (x τ) (J τ)) i
    rw [viralRescaledG_def, viralUnclampedG, hc0, hc2, hcJ]
  have hx2_eq : ∀ t ∈ Icc 0 T, x t 2 = 1 + ∫ τ in (0 : ℝ)..t, -Mν * x τ 2 := fun t ht ↦ by
    have h2 := hx_unclamped 2 t ht; simp only [mkState3_2, viralUnclampedG] at h2
    rw [h2]; congr 1; refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le ht.1] at hτ
    rw [(hunclamp τ ⟨hτ.1, hτ.2.trans ht.2⟩).2.1]
  have hz_intg : IntervalIntegrable (fun τ ↦ -Mν * x τ 2) volume 0 T :=
    (continuousOn_const.mul (hx_coord_cont 2)).intervalIntegrable_of_Icc hT.le
  have hw_deriv : ∀ᵐ t ∂(volume.restrict (Icc 0 T)),
      HasDerivAt (fun τ ↦ Real.exp (Mν * τ) * x τ 2) 0 t := by
    filter_upwards [ae_hasDerivAt_of_eq_add_integral_vr hT.le hz_intg hx2_eq] with t hzt
    have hed : HasDerivAt (fun τ ↦ Real.exp (Mν * τ)) (Mν * Real.exp (Mν * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul Mν).exp
    convert hed.mul hzt using 1; ring
  have hw_const := ac_const_of_ae_hasDerivAt_zero_vr hT
    ((ac_exp_mul_vr Mν T hT.le).mul (ac_of_eq_add_integral_vr hT.le hz_intg hx2_eq)) hw_deriv
  have hz0 : x 0 2 = 1 := by simpa using hx2_eq 0 ⟨le_rfl, hT.le⟩
  have hz_exp : ∀ t ∈ Icc 0 T, x t 2 = Real.exp (-Mν * t) := fun t ht ↦ by
    have h1 := hw_const t ht; change Real.exp (Mν * t) * x t 2 = Real.exp (Mν * 0) * x 0 2 at h1
    rw [mul_zero, Real.exp_zero, hz0, mul_one] at h1
    calc x t 2 = Real.exp (-Mν * t) * (Real.exp (Mν * t) * x t 2) := by
          rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
      _ = Real.exp (-Mν * t) := by rw [h1, mul_one]
  refine ⟨hz_exp, ?_⟩
  let S : ℝ → ℝ := fun t ↦ x t 0; let R : ℝ → ℝ := fun t ↦ x t 1
  let e : ℝ → ℝ := fun t ↦ Real.exp (-Mν * t)
  let I : ℝ → Measure (Euc 1) := fun t ↦ ENNReal.ofReal (e t) • J t
  have he_cont : Continuous e := Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hI_smul : ∀ (h : ℝ → ℝ) (τ : ℝ),
      ∫ y, h (euc1ToReal y) ∂(I τ) = e τ * ∫ y, h (euc1ToReal y) ∂(J τ) := fun h τ ↦ by
    dsimp only [I]; rw [integral_smul_measure, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      smul_eq_mul]
  have hS_intg : IntervalIntegrable (fun τ ↦ -(S τ / Npop) * ∫ y, β (euc1ToReal y) ∂(I τ))
      volume 0 T :=
    ((((hx_coord_cont 0).div_const Npop).neg.mul
      ((he_cont.continuousOn.mul hIβ_cont).congr fun τ _ ↦ hI_smul β τ))).intervalIntegrable_of_Icc
      hT.le
  have hR_intg : IntervalIntegrable (fun τ ↦ ∫ y, ν (euc1ToReal y) ∂(I τ)) volume 0 T :=
    ((he_cont.continuousOn.mul hIν_cont).congr fun τ _ ↦ hI_smul ν τ).intervalIntegrable_of_Icc
      hT.le
  have hS_eq : ∀ t ∈ Icc 0 T,
      S t = S₀ + ∫ τ in (0 : ℝ)..t, -(S τ / Npop) * ∫ y, β (euc1ToReal y) ∂(I τ) := fun t ht ↦ by
    have h0 := hx_unclamped 0 t ht; simp only [mkState3_0, viralUnclampedG] at h0
    rw [show S t =
      x t 0 from rfl, h0]; congr 1; refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le ht.1] at hτ; have hτm : τ ∈ Icc 0 T := ⟨hτ.1, hτ.2.trans ht.2⟩
    rw [clamp0_eq_self (hbox τ hτm).2.2.1 (hbox τ hτm).2.2.2.1, hz_exp τ hτm, hI_smul β τ]
    dsimp only [S, e]; ring
  have hR_eq : ∀ t ∈ Icc 0 T,
      R t = R₀ + ∫ τ in (0 : ℝ)..t, ∫ y, ν (euc1ToReal y) ∂(I τ) := fun t ht ↦ by
    have h1 := hx_unclamped 1 t ht; simp only [mkState3_1, viralUnclampedG] at h1
    rw [show R t =
      x t 1 from rfl, h1]; congr 1; refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le ht.1] at hτ; have hτm : τ ∈ Icc 0 T := ⟨hτ.1, hτ.2.trans ht.2⟩
    rw [clamp0_eq_self (hbox τ hτm).2.2.1 (hbox τ hτm).2.2.2.1, hz_exp τ hτm, hI_smul ν τ]
  have hK_nn : 0 ≤ K := by have hb0 := hbox 0 ⟨le_rfl, hT.le⟩; linarith
  have hC_I : ∃ C > (0 : ℝ), ∀ t ∈ Icc 0 T,
      IsCompactFiniteMeasure (I t) ∧ (I t).real univ ≤ C := by
    let Me := max 1 (Real.exp (-Mν * T))
    have hMe_pos : 0 < Me := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine ⟨Me * (K + 1), by positivity, fun t ht ↦ ?_⟩
    have := (hJ_cf t ht).1.isFiniteMeasure
    refine ⟨isCompactFiniteMeasure_smul (hJ_cf t ht).1 ENNReal.ofReal_ne_top, ?_⟩
    have he_le : e t ≤ Me := by
      dsimp only [e, Me]; rcases le_total Mν 0 with hMν_le | hMν_ge
      · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (by linarith))).trans
          (le_max_right _ _)
      · exact (Real.exp_le_one_iff.mpr (by nlinarith [ht.1])).trans (le_max_left _ _)
    rw [Measure.real, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.exp_pos _).le, ← Measure.real]
    exact mul_le_mul he_le ((hbox t ht).2.2.2.2.2.trans (by linarith)) measureReal_nonneg hMe_pos.le
  refine isViralModelSolution_iff.mpr ⟨ac_of_eq_add_integral_vr hT.le hS_intg hS_eq, hS_eq,
    ac_of_eq_add_integral_vr hT.le hR_intg hR_eq, hR_eq, by simp [hJ0], hC_I, ?_⟩
  intro f hf hf_supp
  obtain ⟨hJV_int, hJs_intOn, hJAC, hJ_deriv⟩ := hJweak f hf hf_supp
  have he_AC := ac_exp_mul_vr (-Mν) T hT.le
  have he_deriv : ∀ t : ℝ, HasDerivAt e (-Mν * e t) t := fun t ↦ by
    simpa [e, mul_comm] using ((hasDerivAt_id t).const_mul (-Mν)).exp
  have hF_eq : ∀ t : ℝ, ∫ y, f y ∂(I t) = e t * ∫ y, f y ∂(J t) := fun t ↦ by
    dsimp only [I]; rw [integral_smul_measure, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      smul_eq_mul]
  have hs_rel : ∀ t ∈ Icc 0 T,
      ∫ y, f y * ((S t / Npop) * β (euc1ToReal y) - ν (euc1ToReal y)) ∂(I t) =
        e t * (∫ y, f y ∂(viralRescaledS Npop β ν Mν K (J t) (x t)) -
          Mν * ∫ y, f y ∂(J t)) := by
    intro t ht; have := (hJ_cf t ht).1.isFiniteMeasure; obtain ⟨hc0, _, hcJ⟩ := hunclamp t ht
    let gs : Euc 1 → ℝ := fun y ↦
      spatialCutoff K (euc1ToReal y) * ((clamp0 K (x t 0) / Npop) * β (euc1ToReal y) +
        (Mν - ν (euc1ToReal y)))
    have hgs_meas : Measurable gs := (((continuous_spatialCutoff K).comp euc1ToReal.continuous).mul
      ((continuous_const.mul (hβ_cont.comp euc1ToReal.continuous)).add
        (continuous_const.sub (hν_cont.comp euc1ToReal.continuous)))).measurable
    have hgs_nn : 0 ≤ᵐ[J t] gs := Eventually.of_forall fun y ↦ mul_nonneg (spatialCutoff_nonneg _ _)
      (add_nonneg (mul_nonneg (div_nonneg (clamp0_nonneg _ _) hN.le) (hβ_nn _))
        (sub_nonneg.mpr (hν_bdd _)))
    have hs_wd : ∫ y, f y ∂(viralRescaledS Npop β ν Mν K (J t) (x t)) = ∫ y, gs y * f y ∂(J t) := by
      rw [viralRescaledS_def, hcJ]
      exact TauCeti.Probability.integral_withDensity_ofReal hgs_meas.aemeasurable hgs_nn f
    have hae_gs : (fun y ↦ gs y * f y) =ᵐ[J t]
        fun y ↦ f y * ((S t / Npop) * β (euc1ToReal y) - ν (euc1ToReal y)) + Mν * f y := by
      filter_upwards [ae_iff.mpr (J t).measure_compl_support] with y hy
      have hyK : |euc1ToReal y| ≤ K := by
        rw [← Real.norm_eq_abs, euc1ToReal.norm_map]
        have hyb := (hbox t ht).2.2.2.2.1 hy; rw [Metric.mem_ball,
          dist_zero_right] at hyb; exact hyb.le
      dsimp only [gs, S]; rw [spatialCutoff_eq_one hyK, hc0, one_mul]; ring
    have hf_int := hf.continuous.integrable_of_hasCompactSupport hf_supp (μ := J t)
    have hterm_int : Integrable
        (fun y ↦ f y * ((S t / Npop) * β (euc1ToReal y) - ν (euc1ToReal y))) (J t) :=
      (hf.continuous.mul ((continuous_const.mul (hβ_cont.comp euc1ToReal.continuous)).sub
        (hν_cont.comp euc1ToReal.continuous))).integrable_of_hasCompactSupport hf_supp.mul_right
    rw [hs_wd, integral_congr_ae hae_gs, integral_add hterm_int (hf_int.const_mul Mν),
      integral_const_mul, add_sub_cancel_right]
    dsimp only [I]; rw [integral_smul_measure, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      smul_eq_mul]
  refine ⟨?_, ?_, (he_AC.mul hJAC).congr fun t _ ↦ (hF_eq t).symm, ?_⟩
  · rw [ae_restrict_iff' measurableSet_Icc] at hJV_int ⊢
    filter_upwards [hJV_int] with t ht htm; have := (hJ_cf t htm).1.isFiniteMeasure
    rw [liftPVF1D_quantilePVF_smul_ofReal (Real.exp_pos (-Mν * t))]
    exact (ht htm).smul_measure ENNReal.ofReal_ne_top
  · obtain ⟨Me, hMe⟩ := isCompact_Icc.exists_bound_of_continuousOn (s :=
    Icc 0 T) he_cont.continuousOn
    have hJ_contOn : ContinuousOn (fun t ↦ ∫ y, f y ∂(J t)) (Icc 0 T) := by
      simpa [uIcc_of_le hT.le] using hJAC.continuousOn
    have hsub_int : IntegrableOn
        (fun t ↦ ∫ y, f y ∂(viralRescaledS Npop β ν Mν K (J t) (x t)) - Mν * ∫ y, f y ∂(J t))
        (Icc 0 T) volume :=
      hJs_intOn.sub ((continuousOn_const.mul hJ_contOn).integrableOn_Icc)
    have hprod_int : IntegrableOn
        (fun t ↦ e t * (∫ y, f y ∂(viralRescaledS Npop β ν Mν K (J t) (x t)) -
          Mν * ∫ y, f y ∂(J t))) (Icc 0 T) volume :=
      hsub_int.bdd_mul he_cont.aestronglyMeasurable
        ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun t ht ↦ hMe t ht))
    exact hprod_int.congr_fun (fun t ht ↦ (hs_rel t ht).symm) measurableSet_Icc
  · rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm, ae_restrict_iff' measurableSet_Ioo]
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm,
      ae_restrict_iff' measurableSet_Ioo] at hJ_deriv
    filter_upwards [hJ_deriv] with t hJt ht_oo
    have htm : t ∈ Icc 0 T := Ioo_subset_Icc_self ht_oo; have := (hJ_cf t htm).1.isFiniteMeasure
    have hV_eq : ∫ p, fderiv ℝ f p.1 p.2 ∂(liftPVF1D (quantilePVF φ) (I t)) =
        e t * ∫ p, fderiv ℝ f p.1 p.2 ∂(liftPVF1D (quantilePVF φ) (J t)) := by
      rw [show I t = ENNReal.ofReal (e t) • J t from rfl,
        liftPVF1D_quantilePVF_smul_ofReal (Real.exp_pos (-Mν * t)),
        integral_smul_measure, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
    rw [hV_eq, hs_rel t htm]
    have hprod := (he_deriv t).mul (hJt ht_oo)
    have hder_eq : (-Mν * e t) * ∫ y, f y ∂(J t) +
        e t * (∫ p, fderiv ℝ f p.1 p.2 ∂(liftPVF1D (quantilePVF φ) (J t)) +
          ∫ y, f y ∂(viralRescaledS Npop β ν Mν K (J t) (x t))) =
        e t * ∫ p, fderiv ℝ f p.1 p.2 ∂(liftPVF1D (quantilePVF φ) (J t)) +
          e t * (∫ y, f y ∂(viralRescaledS Npop β ν Mν K (J t) (x t)) -
            Mν * ∫ y, f y ∂(J t)) := by ring
    rw [hder_eq] at hprod
    have hF_fun : (fun τ ↦ ∫ y, f y ∂(I τ)) = e * fun τ ↦ ∫ y, f y ∂(J τ) := funext hF_eq
    rwa [hF_fun]

end

end

end Papers.arxiv_2203_14515
