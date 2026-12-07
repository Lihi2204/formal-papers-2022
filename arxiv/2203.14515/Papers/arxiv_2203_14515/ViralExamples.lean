module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoqian Gong, Benedetto Piccoli, "A
   measure model for the spread of viral infections with mutations", arXiv:2203.14515,
   https://arxiv.org/abs/2203.14515. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2203_14515.Defs
public import Papers.arxiv_2203_14515.BarycenterExample
public import Papers.arxiv_2203_14515.QuantileExample
public import Papers.arxiv_2203_14515.GWassCompactness

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.MeasureTheory.Measure.Support

/-!
# Viral Infection Model: Section 4 Errata, Mass Conservation, and SIR Reductions

Formalization of the viral infection ODE-MDE system (`eq:ODE-MDE_exmp`) in Section 4 of
Xiaoqian Gong and Benedetto Piccoli, *A measure model for the spread of viral infections with
mutations* (`arXiv:2203.14515`), using standard Lean axioms.

## Main declarations

- `Papers.arxiv_2203_14515.IsViralModelSolution`,
  `Papers.arxiv_2203_14515.isViralModelSolution_iff`:
  Weak solution predicate for the viral mutation ODE-MDE system.
- `Papers.arxiv_2203_14515.section_4_beta_bound_typo_counterexample`,
  `Papers.arxiv_2203_14515.section_4_beta_bound_repaired`:
  Counterexample to the printed `W^g` integral estimate and its sharp `max L M * W^g` repair.
- `Papers.arxiv_2203_14515.prop_4_1_unrestricted_sign_blowup`:
  Finite-time blow-up at `t = 1` when physical sign assumptions (`S₀ ≥ 0`, `β ≥ 0`, `ν ≥ 0`)
  are omitted.
- `Papers.arxiv_2203_14515.lemma_4_2_mass_conservation`:
  Total population conservation `S(t) + |I(t)| + R(t) = S₀ + |I₀| + R₀` (Lemma 4.2).
- `Papers.arxiv_2203_14515.example_4_3_classical_sir`:
  Reduction to the classical constant-rate SIR model (Example 4.3).
- `Papers.arxiv_2203_14515.example_4_4_barycenter_typo_counterexample`,
  `Papers.arxiv_2203_14515.example_4_4_barycenter_sir`:
  Counterexample to the unscaled `∫ β dI = β(t)` typo and exact reduction of the barycenter
  splitting model to the time-dependent SIR equations (Example 4.4).

## Source correspondence

Corresponds to system `eq:ODE-MDE_exmp`, Proposition 4.1 (`beta` bound & physical sign scope),
Lemma 4.2, Example 4.3, and Example 4.4 in
`7_MDECOV_final_version.tex`.
-/

namespace Papers.arxiv_2203_14515

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal Topology

public section

noncomputable section

/-! ### 1. Viral Infection Model Definition (`eq:ODE-MDE_exmp`) -/

/-- Weak solution `(S, R, I)` on `[0, T]` to the viral infection ODE-MDE system
`Ṡ = -(S/N) ∫ β dI`, `İ = V[I] + ((S/N)β - ν)I`, `Ṙ = ∫ ν dI` (`eq:ODE-MDE_exmp`). -/
def IsViralModelSolution (Npop : ℝ)
    (V : Measure (Euc 1) → Measure (TangentEuc 1))
    (β ν : ℝ → ℝ) (T S₀ R₀ : ℝ) (I₀ : Measure (Euc 1))
    (S R : ℝ → ℝ) (I : ℝ → Measure (Euc 1)) : Prop :=
  AbsolutelyContinuousOnInterval S 0 T ∧
  (∀ t ∈ Icc 0 T,
    S t = S₀ + ∫ τ in (0 : ℝ)..t, -(S τ / Npop) * ∫ y, β (euc1ToReal y) ∂(I τ)) ∧
  AbsolutelyContinuousOnInterval R 0 T ∧
  (∀ t ∈ Icc 0 T, R t = R₀ + ∫ τ in (0 : ℝ)..t, ∫ y, ν (euc1ToReal y) ∂(I τ)) ∧
  I 0 = I₀ ∧
  (∃ C > (0 : ℝ), ∀ t ∈ Icc 0 T, IsCompactFiniteMeasure (I t) ∧ (I t).real univ ≤ C) ∧
  ∀ f : Euc 1 → ℝ, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
    (∀ᵐ t ∂(volume.restrict (Icc 0 T)),
      Integrable (fun p : TangentEuc 1 ↦ fderiv ℝ f p.1 p.2) (V (I t))) ∧
    IntegrableOn
      (fun t ↦ ∫ y, f y * ((S t / Npop) * β (euc1ToReal y) - ν (euc1ToReal y)) ∂(I t))
      (Icc 0 T) volume ∧
    AbsolutelyContinuousOnInterval (fun t ↦ ∫ y, f y ∂(I t)) 0 T ∧
    (∀ᵐ t ∂(volume.restrict (Icc 0 T)),
      HasDerivAt (fun τ ↦ ∫ y, f y ∂(I τ))
        (∫ p, fderiv ℝ f p.1 p.2 ∂(V (I t)) +
          ∫ y, f y * ((S t / Npop) * β (euc1ToReal y) - ν (euc1ToReal y)) ∂(I t)) t)

theorem isViralModelSolution_iff {Npop : ℝ}
    {V : Measure (Euc 1) → Measure (TangentEuc 1)}
    {β ν : ℝ → ℝ} {T S₀ R₀ : ℝ} {I₀ : Measure (Euc 1)}
    {S R : ℝ → ℝ} {I : ℝ → Measure (Euc 1)} :
    IsViralModelSolution Npop V β ν T S₀ R₀ I₀ S R I ↔
      AbsolutelyContinuousOnInterval S 0 T ∧
      (∀ t ∈ Icc 0 T,
        S t = S₀ + ∫ τ in (0 : ℝ)..t, -(S τ / Npop) * ∫ y, β (euc1ToReal y) ∂(I τ)) ∧
      AbsolutelyContinuousOnInterval R 0 T ∧
      (∀ t ∈ Icc 0 T, R t = R₀ + ∫ τ in (0 : ℝ)..t, ∫ y, ν (euc1ToReal y) ∂(I τ)) ∧
      I 0 = I₀ ∧
      (∃ C > (0 : ℝ), ∀ t ∈ Icc 0 T, IsCompactFiniteMeasure (I t) ∧ (I t).real univ ≤ C) ∧
      ∀ f : Euc 1 → ℝ, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
        (∀ᵐ t ∂(volume.restrict (Icc 0 T)),
          Integrable (fun p : TangentEuc 1 ↦ fderiv ℝ f p.1 p.2) (V (I t))) ∧
        IntegrableOn
          (fun t ↦ ∫ y, f y * ((S t / Npop) * β (euc1ToReal y) - ν (euc1ToReal y)) ∂(I t))
          (Icc 0 T) volume ∧
        AbsolutelyContinuousOnInterval (fun t ↦ ∫ y, f y ∂(I t)) 0 T ∧
        (∀ᵐ t ∂(volume.restrict (Icc 0 T)),
          HasDerivAt (fun τ ↦ ∫ y, f y ∂(I τ))
            (∫ p, fderiv ℝ f p.1 p.2 ∂(V (I t)) +
              ∫ y, f y * ((S t / Npop) * β (euc1ToReal y) - ν (euc1ToReal y)) ∂(I t)) t) := by
  rfl

/-! ### 2. Private Helpers -/

private lemma ac_const (c a b : ℝ) : AbsolutelyContinuousOnInterval (fun _ ↦ c) a b :=
  (LipschitzOnWith.of_dist_le_mul (K := 0) fun _ _ _ _ ↦ by simp).absolutelyContinuousOnInterval

private lemma ac_of_eq_add_integral {h g : ℝ → ℝ} {T c : ℝ} (hT : 0 ≤ T)
    (hg : IntervalIntegrable g volume 0 T)
    (heq : ∀ t ∈ Icc 0 T, h t = c + ∫ τ in (0 : ℝ)..t, g τ) :
    AbsolutelyContinuousOnInterval h 0 T := by
  have hAC := hg.absolutelyContinuousOnInterval_intervalIntegral
    (c := 0) (by rw [uIcc_of_le hT]; exact ⟨le_rfl, hT⟩)
  refine ((ac_const c 0 T).add hAC).congr fun t ht ↦ ?_
  rw [uIcc_of_le hT] at ht
  exact (heq t ht).symm

private lemma integrable_of_continuous_bdd {g : ℝ → ℝ} (hg : Continuous g) {M : ℝ}
    (hg_bdd : ∀ x, |g x| ≤ M) (μ : Measure (Euc 1)) [IsFiniteMeasure μ] :
    Integrable (fun y ↦ g (euc1ToReal y)) μ :=
  Integrable.of_bound (hg.comp euc1ToReal.continuous).aestronglyMeasurable M
    (Eventually.of_forall fun y ↦ by simpa [Real.norm_eq_abs] using hg_bdd (euc1ToReal y))

private lemma ae_mem_ball_of_support {μ : Measure (Euc 1)} {R : ℝ}
    (hsupp : μ.support ⊆ Metric.ball 0 R) : ∀ᵐ y ∂μ, y ∈ Metric.ball (0 : Euc 1) R :=
  (ae_iff.mpr μ.measure_compl_support).mono fun _ hy ↦ hsupp hy

private lemma integral_bump_eq_measureReal {b : ContDiffBump (0 : Euc 1)}
    {μ : Measure (Euc 1)} {R : ℝ}
    (hsupp : μ.support ⊆ Metric.ball 0 R) (hrIn : R ≤ b.rIn) :
    ∫ y, ⇑b y ∂μ = μ.real univ := by
  have hae : (fun y ↦ ⇑b y) =ᵐ[μ] fun _ ↦ (1 : ℝ) :=
    (ae_mem_ball_of_support hsupp).mono fun y hy ↦
      b.one_of_mem_closedBall (Metric.ball_subset_closedBall (Metric.ball_subset_ball hrIn hy))
  rw [integral_congr_ae hae, integral_const, smul_eq_mul, mul_one]

private lemma integral_fderiv_V_zero_of_ball
    {V : Measure (Euc 1) → Measure (TangentEuc 1)} (hPVF : IsPVF V)
    {μ : Measure (Euc 1)} (hμ : IsCompactFiniteMeasure μ) {R : ℝ}
    (hsupp : μ.support ⊆ Metric.ball 0 R) {b : ContDiffBump (0 : Euc 1)} (hrIn : R ≤ b.rIn) :
    ∫ p, fderiv ℝ ⇑b p.1 p.2 ∂(V μ) = 0 := by
  obtain ⟨_, hVfst⟩ := isPVF_iff.mp hPVF μ hμ
  have hzero : ∀ᵐ p ∂(V μ), fderiv ℝ ⇑b p.1 p.2 = 0 := by
    have hball : ∀ᵐ p ∂(V μ), p.1 ∈ Metric.ball (0 : Euc 1) b.rIn := by
      have hae : ∀ᵐ y ∂μ, y ∈ Metric.ball (0 : Euc 1) b.rIn :=
        (ae_mem_ball_of_support hsupp).mono fun y hy ↦ Metric.ball_subset_ball hrIn hy
      rw [← hVfst, Measure.fst] at hae
      exact ae_of_ae_map measurable_fst.aemeasurable hae
    filter_upwards [hball] with p hp
    rw [(b.eventuallyEq_one_of_mem_ball hp).fderiv_eq]
    simp
  simpa using integral_congr_ae hzero

private lemma ac_const_of_ae_hasDerivAt_zero {h : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hAC : AbsolutelyContinuousOnInterval h 0 T)
    (hd : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), HasDerivAt h 0 t) :
    ∀ t ∈ Icc 0 T, h t = h 0 := by
  intro t ht
  have hACt : AbsolutelyContinuousOnInterval h 0 t :=
    hAC.mono (by rw [uIcc_of_le ht.1, uIcc_of_le hT.le]; exact Icc_subset_Icc_right ht.2)
  have hdt : ∀ᵐ s, s ∈ uIcc 0 t → HasDerivAt h 0 s := by
    rw [ae_restrict_iff' measurableSet_Icc] at hd
    filter_upwards [hd] with s hs hsI
    rw [uIcc_of_le ht.1] at hsI
    exact hs ⟨hsI.1, hsI.2.trans ht.2⟩
  obtain ⟨C, hC⟩ := hACt.const_of_ae_hasDerivAt_zero hdt
  have h0 : h 0 = C := hC 0 (by rw [uIcc_of_le ht.1]; exact ⟨le_rfl, ht.1⟩)
  have ht' : h t = C := hC t (by rw [uIcc_of_le ht.1]; exact ⟨ht.1, le_rfl⟩)
  linarith

private lemma ae_hasDerivAt_of_eq_add_integral {h g : ℝ → ℝ} {T c : ℝ} (hT : 0 ≤ T)
    (hg : IntervalIntegrable g volume 0 T)
    (heq : ∀ t ∈ Icc 0 T, h t = c + ∫ τ in (0 : ℝ)..t, g τ) :
    ∀ᵐ t ∂(volume.restrict (Icc 0 T)), HasDerivAt h (g t) t := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral hg] with t ht_ae ht_oo
  have htu : t ∈ uIcc 0 T := by rw [uIcc_of_le hT]; exact Ioo_subset_Icc_self ht_oo
  have hc0 : (0 : ℝ) ∈ uIcc 0 T := by rw [uIcc_of_le hT]; exact ⟨le_rfl, hT⟩
  refine ((ht_ae htu 0 hc0).const_add c).congr_of_eventuallyEq
    (Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Ioo 0 T, isOpen_Ioo.mem_nhds ht_oo, fun s hs ↦ heq s (Ioo_subset_Icc_self hs)⟩)

private lemma mass_ac_and_hasDerivAt_of_viralSol {Npop : ℝ}
    {V : Measure (Euc 1) → Measure (TangentEuc 1)} (hPVF : IsPVF V)
    {β ν : ℝ → ℝ} (hβ_cont : Continuous β) (hν_cont : Continuous ν)
    {Mβ Mν : ℝ} (hβ_bdd : ∀ x, |β x| ≤ Mβ) (hν_bdd : ∀ x, |ν x| ≤ Mν)
    {T S₀ R₀ : ℝ} (hT : 0 < T) {I₀ : Measure (Euc 1)}
    {S R : ℝ → ℝ} {I : ℝ → Measure (Euc 1)}
    (hsol : IsViralModelSolution Npop V β ν T S₀ R₀ I₀ S R I)
    {R_supp : ℝ} (hR_pos : 0 < R_supp)
    (hsupp : ∀ t ∈ Icc 0 T, (I t).support ⊆ Metric.ball 0 R_supp) :
    AbsolutelyContinuousOnInterval (fun t ↦ (I t).real univ) 0 T ∧
    ∀ᵐ t ∂(volume.restrict (Icc 0 T)), HasDerivAt (fun τ ↦ (I τ).real univ)
      ((S t / Npop) * ∫ y, β (euc1ToReal y) ∂(I t) - ∫ y, ν (euc1ToReal y) ∂(I t)) t := by
  obtain ⟨_, _, _, _, _, ⟨C, _, hI_bd⟩, hweak⟩ := isViralModelSolution_iff.mp hsol
  let b : ContDiffBump (0 : Euc 1) := ⟨R_supp + 1, R_supp + 2, by linarith, by linarith⟩
  obtain ⟨_, _, hmAC, hm_deriv⟩ := hweak ⇑b b.contDiff b.hasCompactSupport
  have hm_eq : ∀ t ∈ Icc 0 T, ∫ y, ⇑b y ∂(I t) = (I t).real univ := fun t ht ↦ by
    have := (hI_bd t ht).1.isFiniteMeasure
    exact integral_bump_eq_measureReal (hsupp t ht) (by linarith)
  refine ⟨hmAC.congr fun t ht ↦ by rw [uIcc_of_le hT.le] at ht; exact hm_eq t ht, ?_⟩
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm, ae_restrict_iff' measurableSet_Ioo]
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm,
    ae_restrict_iff' measurableSet_Ioo] at hm_deriv
  filter_upwards [hm_deriv] with t ht ht_oo
  have htm : t ∈ Icc 0 T := Ioo_subset_Icc_self ht_oo
  have := (hI_bd t htm).1.isFiniteMeasure
  have hV0 := integral_fderiv_V_zero_of_ball hPVF (hI_bd t htm).1 (hsupp t htm) (b := b)
    (show R_supp ≤ b.rIn by dsimp [b]; linarith)
  have hae : (fun y ↦ ⇑b y * ((S t / Npop) * β (euc1ToReal y) - ν (euc1ToReal y))) =ᵐ[I t]
      fun y ↦ (S t / Npop) * β (euc1ToReal y) - ν (euc1ToReal y) :=
    (ae_mem_ball_of_support (hsupp t htm)).mono fun y hy ↦ by
      dsimp only
      rw [b.one_of_mem_closedBall (Metric.ball_subset_closedBall
        (Metric.ball_subset_ball (by linarith : R_supp ≤ b.rIn) hy)), one_mul]
  have h1 := ht ht_oo
  rw [hV0, zero_add, integral_congr_ae hae,
    integral_sub ((integrable_of_continuous_bdd hβ_cont hβ_bdd (I t)).const_mul _)
      (integrable_of_continuous_bdd hν_cont hν_bdd (I t)),
    integral_const_mul] at h1
  exact h1.congr_of_eventuallyEq (Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨Ioo 0 T, isOpen_Ioo.mem_nhds ht_oo, fun τ hτ ↦ (hm_eq τ (Ioo_subset_Icc_self hτ)).symm⟩)

private lemma norm_snd_le_of_mem_support_quantilePVF_ve {φ : ℝ → ℝ} (hφ : Measurable φ)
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

private lemma integrableOn_integral_of_viralSol {Npop : ℝ}
    {V : Measure (Euc 1) → Measure (TangentEuc 1)}
    {β ν : ℝ → ℝ} {T S₀ R₀ : ℝ} (hT : 0 < T) {I₀ : Measure (Euc 1)}
    {S R : ℝ → ℝ} {I : ℝ → Measure (Euc 1)}
    (hsol : IsViralModelSolution Npop V β ν T S₀ R₀ I₀ S R I)
    {g : ℝ → ℝ} (hg_cont : Continuous g) {Mg : ℝ} (hg_bdd : ∀ x, |g x| ≤ Mg) :
    IntegrableOn (fun t ↦ ∫ y, g (euc1ToReal y) ∂(I t)) (Icc 0 T) volume := by
  obtain ⟨_, _, _, _, _, ⟨C, hC_pos, hI_bd⟩, hweak⟩ := isViralModelSolution_iff.mp hsol
  have hMg_nn : 0 ≤ Mg := (abs_nonneg (g 0)).trans (hg_bdd 0)
  have happrox : ∀ k : ℕ, ∃ φ : Euc 1 → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧
      AEStronglyMeasurable (fun t ↦ ∫ y, φ y ∂(I t)) (volume.restrict (Icc 0 T)) ∧
      ∀ y : Euc 1, ‖y‖ < (k : ℝ) + 1 → |φ y - g (euc1ToReal y)| ≤ 1 / ((k : ℝ) + 1) := by
    intro k
    let r : ℝ := (k : ℝ) + 1
    have hr_pos : 0 < r := by positivity
    let b : ContDiffBump (0 : Euc 1) := ⟨r, r + 1, hr_pos, by linarith⟩
    obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn (-r) r g hg_cont.continuousOn
      (1 / r) (one_div_pos.mpr hr_pos)
    let φ : Euc 1 → ℝ := fun y ↦ ⇑b y * P.eval (euc1ToReal y)
    have hPcd : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ P.eval x) := by
      have h1 := P.contDiff_aeval (R := ℝ) (𝕜 := ℝ) (⊤ : ℕ∞)
      simpa [Polynomial.coe_aeval_eq_eval] using h1
    let e1 : Euc 1 →L[ℝ] ℝ := euc1ToReal.toLinearIsometry.toContinuousLinearMap
    have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ :=
      b.contDiff.mul (hPcd.comp (e1.contDiff : ContDiff ℝ (⊤ : ℕ∞) e1))
    have hφ_supp : HasCompactSupport φ := b.hasCompactSupport.mul_right
    obtain ⟨_, _, hφ_AC, _⟩ := hweak φ hφ_cd hφ_supp
    have hφ_cont : ContinuousOn (fun t ↦ ∫ y, φ y ∂(I t)) (Icc 0 T) := by
      simpa [uIcc_of_le hT.le] using hφ_AC.continuousOn
    refine ⟨φ, hφ_cd, hφ_supp, hφ_cont.aestronglyMeasurable measurableSet_Icc, fun y hy ↦ ?_⟩
    have hy_ball : y ∈ Metric.ball (0 : Euc 1) r := by
      simpa [Metric.mem_ball, dist_zero_right] using hy
    have hb1 : ⇑b y = 1 := b.one_of_mem_closedBall (Metric.ball_subset_closedBall hy_ball)
    have hy_abs : |euc1ToReal y| ≤ r := by
      rw [← Real.norm_eq_abs, euc1ToReal.norm_map]; exact hy.le
    simpa [φ, hb1] using (hP (euc1ToReal y) (abs_le.mp hy_abs)).le
  choose φ hφ_cd hφ_supp hφ_meas hφ_err using happrox
  have hae_lim : ∀ᵐ t ∂(volume.restrict (Icc 0 T)),
      Tendsto (fun k ↦ ∫ y, φ k y ∂(I t)) atTop (𝓝 (∫ y, g (euc1ToReal y) ∂(I t))) := by
    rw [ae_restrict_iff' measurableSet_Icc]
    refine Eventually.of_forall fun t ht ↦ ?_
    obtain ⟨hIt_cf, hIt_m⟩ := hI_bd t ht
    have := hIt_cf.isFiniteMeasure
    obtain ⟨R_t, _, hR_t⟩ := hIt_cf.exists_support_subset_ball
    rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨Nat.ceil (max R_t (C / ε)) + 1, fun k hk ↦ ?_⟩
    have hk_r : max R_t (C / ε) ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_trans (Nat.le_succ _) hk)
    have hR_le : R_t ≤ (k : ℝ) + 1 := (le_max_left R_t (C / ε)).trans (by linarith)
    have hC_le : C / ε < (k : ℝ) + 1 := (le_max_right R_t (C / ε)).trans_lt (by linarith)
    have hdiff_ae : (fun y ↦ |φ k y - g (euc1ToReal y)|) ≤ᵐ[I t] fun _ ↦ 1 / ((k : ℝ) + 1) := by
      refine (ae_mem_ball_of_support hR_t).mono fun y hy ↦ hφ_err k y ?_
      rw [Metric.mem_ball, dist_zero_right] at hy; exact hy.trans_le hR_le
    have herr : |∫ y, φ k y ∂(I t) - ∫ y, g (euc1ToReal y) ∂(I t)| ≤
        (1 / ((k : ℝ) + 1)) * (I t).real univ := by
      calc |∫ y, φ k y ∂(I t) - ∫ y, g (euc1ToReal y) ∂(I t)|
          = |∫ y, (φ k y - g (euc1ToReal y)) ∂(I t)| := by
            rw [integral_sub ((hφ_cd k).continuous.integrable_of_hasCompactSupport (hφ_supp k))
              (integrable_of_continuous_bdd hg_cont hg_bdd (I t))]
        _ ≤ ∫ y, |φ k y - g (euc1ToReal y)| ∂(I t) := by
            simpa [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun y ↦ φ k y - g (euc1ToReal y))
        _ ≤ ∫ _, (1 / ((k : ℝ) + 1)) ∂(I t) :=
            integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
              (integrable_const _) hdiff_ae
        _ = (1 / ((k : ℝ) + 1)) * (I t).real univ := by rw [integral_const, smul_eq_mul, mul_comm]
    have hmul_lt : (1 / ((k : ℝ) + 1)) * C < ε := by
      rw [one_div, inv_mul_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
      exact (div_lt_iff₀ hε).mp hC_le
    have hmul_le : (1 / ((k : ℝ) + 1)) * (I t).real univ ≤ (1 / ((k : ℝ) + 1)) * C := by
      gcongr
    rw [Real.dist_eq]; exact herr.trans_lt (hmul_le.trans_lt hmul_lt)
  have hmeas : AEStronglyMeasurable (fun t ↦ ∫ y, g (euc1ToReal y) ∂(I t))
      (volume.restrict (Icc 0 T)) :=
    aestronglyMeasurable_of_tendsto_ae atTop hφ_meas hae_lim
  have hbd_ae : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), ‖∫ y, g (euc1ToReal y) ∂(I t)‖ ≤ Mg * C := by
    rw [ae_restrict_iff' measurableSet_Icc]
    refine Eventually.of_forall fun t ht ↦ ?_
    have := (hI_bd t ht).1.isFiniteMeasure
    calc ‖∫ y, g (euc1ToReal y) ∂(I t)‖
        ≤ ∫ y, ‖g (euc1ToReal y)‖ ∂(I t) := norm_integral_le_integral_norm _
      _ ≤ ∫ _, Mg ∂(I t) := integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (integrable_const _) (Eventually.of_forall fun y ↦ by
            simpa [Real.norm_eq_abs] using hg_bdd (euc1ToReal y))
      _ = Mg * (I t).real univ := by rw [integral_const, smul_eq_mul, mul_comm]
      _ ≤ Mg * C := mul_le_mul_of_nonneg_left (hI_bd t ht).2 hMg_nn
  have : IsFiniteMeasure (volume.restrict (Icc 0 T)) := ⟨by simp⟩
  exact Integrable.of_bound hmeas (Mg * C) hbd_ae

private lemma mass_eq_add_integral_of_vel_bdd {Npop : ℝ}
    {V : Measure (Euc 1) → Measure (TangentEuc 1)} (hPVF : IsPVF V)
    {M_V : ℝ} (hM_V : 0 ≤ M_V)
    (hV_vel : ∀ μ, IsCompactFiniteMeasure μ → ∀ p ∈ (V μ).support, ‖p.2‖ ≤ M_V)
    {β ν : ℝ → ℝ} (hβ_cont : Continuous β) (hν_cont : Continuous ν)
    {Mβ Mν : ℝ} (hβ_bdd : ∀ x, |β x| ≤ Mβ) (hν_bdd : ∀ x, |ν x| ≤ Mν)
    {T S₀ R₀ : ℝ} (hT : 0 < T) {I₀ : Measure (Euc 1)}
    {S R : ℝ → ℝ} {I : ℝ → Measure (Euc 1)}
    (hsol : IsViralModelSolution Npop V β ν T S₀ R₀ I₀ S R I) :
    ∀ t ∈ Icc 0 T, (I t).real univ = I₀.real univ +
      ∫ τ in (0 : ℝ)..t, ((S τ / Npop) * ∫ y, β (euc1ToReal y) ∂(I τ) -
        ∫ y, ν (euc1ToReal y) ∂(I τ)) := by
  obtain ⟨hSAC, _, _, _, hI0, ⟨C, hC_pos, hI_bd⟩, hweak⟩ := isViralModelSolution_iff.mp hsol
  have hMβ_nn : 0 ≤ Mβ := (abs_nonneg (β 0)).trans (hβ_bdd 0)
  have hMν_nn : 0 ≤ Mν := (abs_nonneg (ν 0)).trans (hν_bdd 0)
  have hS_cont : ContinuousOn S (Icc 0 T) := by simpa [uIcc_of_le hT.le] using hSAC.continuousOn
  obtain ⟨C_S, hCS_bd⟩ := isCompact_Icc.bddAbove_image hS_cont.norm
  let M_S : ℝ := max C_S 0
  have hMS_nn : 0 ≤ M_S := le_max_right _ _
  have hS_bd : ∀ τ ∈ Icc 0 T, |S τ| ≤ M_S := fun τ hτ ↦ by
    rw [← Real.norm_eq_abs]; exact (hCS_bd ⟨τ, hτ, rfl⟩).trans (le_max_left _ _)
  let b : ContDiffBump (0 : Euc 1) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hdf_cont : Continuous (fderiv ℝ (⇑b)) :=
    (b.contDiff (n := (1 : ℕ∞))).continuous_fderiv one_ne_zero
  obtain ⟨M_b, hMb_bd⟩ := hdf_cont.bounded_above_of_compact_support (b.hasCompactSupport.fderiv ℝ)
  let C_b : ℝ := max M_b 0
  have hCb_nn : 0 ≤ C_b := le_max_right _ _
  have hCb_bd : ∀ z : Euc 1, ‖fderiv ℝ (⇑b) z‖ ≤ C_b := fun z ↦ (hMb_bd z).trans (le_max_left _ _)
  let L : ℕ → Euc 1 →L[ℝ] Euc 1 :=
    fun k ↦ (((k : ℝ) + 1)⁻¹) • ContinuousLinearMap.id ℝ (Euc 1)
  let ψ : ℕ → Euc 1 → ℝ := fun k y ↦ ⇑b (L k y)
  have hψ_cd : ∀ k : ℕ, ContDiff ℝ (⊤ : ℕ∞) (ψ k) := fun k ↦
    b.contDiff.comp (L k).contDiff
  have hψ_supp : ∀ k : ℕ, HasCompactSupport (ψ k) := fun k ↦ by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : Euc 1) (2 * ((k : ℝ) + 1))) fun y hy ↦ ?_
    by_contra hnot
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hLy : ‖L k y‖ = ((k : ℝ) + 1)⁻¹ * ‖y‖ := by
      simp [L, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hk_pos.le)]
    have hgt2 : 2 ≤ ‖L k y‖ := by
      rw [hLy, inv_mul_eq_div, le_div_iff₀ hk_pos]; linarith
    have hb0 : ⇑b (L k y) = 0 := b.zero_of_le_dist (by simpa [dist_zero_right] using hgt2)
    exact hy hb0
  have hψ_fderiv_le : ∀ k : ℕ, ∀ y v : Euc 1,
      |fderiv ℝ (ψ k) y v| ≤ C_b / ((k : ℝ) + 1) * ‖v‖ := fun k y v ↦ by
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hfd : HasFDerivAt (ψ k) ((fderiv ℝ (⇑b) (L k y)).comp (L k)) y :=
      (b.contDiff (n := (1 : ℕ∞)).differentiable one_ne_zero (L k y)).hasFDerivAt.comp y
        (L k).hasFDerivAt
    rw [hfd.fderiv, ContinuousLinearMap.comp_apply]
    have hL_apply : L k v = ((k : ℝ) + 1)⁻¹ • v := rfl
    calc ‖fderiv ℝ (⇑b) (L k y) (L k v)‖
        ≤ ‖fderiv ℝ (⇑b) (L k y)‖ * ‖L k v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ C_b * (((k : ℝ) + 1)⁻¹ * ‖v‖) := by
          gcongr
          · exact hCb_bd (L k y)
          · rw [hL_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hk_pos.le)]
      _ = C_b / ((k : ℝ) + 1) * ‖v‖ := by ring
  let F : ℕ → ℝ → ℝ := fun k t ↦ ∫ y, ψ k y ∂(I t)
  have hF_prop : ∀ k : ℕ, AbsolutelyContinuousOnInterval (F k) 0 T ∧
      ∀ᵐ τ ∂(volume.restrict (Icc 0 T)), HasDerivAt (F k)
        (∫ p, fderiv ℝ (ψ k) p.1 p.2 ∂(V (I τ)) +
          ∫ y, ψ k y * ((S τ / Npop) * β (euc1ToReal y) - ν (euc1ToReal y)) ∂(I τ)) τ :=
    fun k ↦ let ⟨_, _, hAC, hder⟩ := hweak (ψ k) (hψ_cd k) (hψ_supp k); ⟨hAC, hder⟩
  have h_ae_all : ∀ᵐ τ ∂(volume.restrict (Icc 0 T)), ∀ k : ℕ,
      HasDerivAt (F k) (∫ p, fderiv ℝ (ψ k) p.1 p.2 ∂(V (I τ)) +
        ∫ y, ψ k y * ((S τ / Npop) * β (euc1ToReal y) - ν (euc1ToReal y)) ∂(I τ)) τ :=
    ae_all_iff.mpr fun k ↦ (hF_prop k).2
  have h_ae_Ioo : ∀ᵐ τ ∂(volume.restrict (Icc 0 T)), τ ∈ Icc 0 T ∧
      ∀ k : ℕ, deriv (F k) τ = ∫ p, fderiv ℝ (ψ k) p.1 p.2 ∂(V (I τ)) +
        ∫ y, ψ k y * ((S τ / Npop) * β (euc1ToReal y) - ν (euc1ToReal y)) ∂(I τ) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, h_ae_all] with τ hτ hk
    exact ⟨hτ, fun k ↦ (hk k).deriv⟩
  let B : ℝ := C_b * M_V * C + ((M_S / |Npop|) * Mβ + Mν) * C
  have hB_nn : 0 ≤ B := by positivity
  have h_int_bd : ∀ k : ℕ, ∀ τ ∈ Icc 0 T,
      |∫ p, fderiv ℝ (ψ k) p.1 p.2 ∂(V (I τ)) +
        ∫ y, ψ k y * ((S τ / Npop) * β (euc1ToReal y) - ν (euc1ToReal y)) ∂(I τ)| ≤ B :=
    fun k τ hτ ↦ by
      obtain ⟨hIt_cf, hIt_m⟩ := hI_bd τ hτ
      have := hIt_cf.isFiniteMeasure
      obtain ⟨hV_cf, hV_fst⟩ := isPVF_iff.mp hPVF (I τ) hIt_cf
      have := hV_cf.isFiniteMeasure
      have hV_mass : (V (I τ)).real univ = (I τ).real univ := by
        dsimp only [Measure.real]; rw [← Measure.fst_univ (ρ := V (I τ)), hV_fst]
      have hV_int_le : |∫ p, fderiv ℝ (ψ k) p.1 p.2 ∂(V (I τ))| ≤ C_b * M_V * C := by
        have hae_V : (fun p : TangentEuc 1 ↦ ‖fderiv ℝ (ψ k) p.1 p.2‖) ≤ᵐ[V (I τ)]
            fun _ ↦ C_b * M_V := by
          refine (ae_iff.mpr (V (I τ)).measure_compl_support).mono fun p hp ↦ ?_
          have h1 := hψ_fderiv_le k p.1 p.2
          have h2 : C_b / ((k : ℝ) + 1) ≤ C_b :=
            div_le_self hCb_nn (by linarith : (1 : ℝ) ≤ (k : ℝ) + 1)
          have h3 : ‖p.2‖ ≤ M_V := hV_vel (I τ) hIt_cf p hp
          calc ‖fderiv ℝ (ψ k) p.1 p.2‖
              = |fderiv ℝ (ψ k) p.1 p.2| := Real.norm_eq_abs _
            _ ≤ C_b / ((k : ℝ) + 1) * ‖p.2‖ := h1
            _ ≤ C_b * M_V := mul_le_mul h2 h3 (norm_nonneg _) hCb_nn
        calc |∫ p, fderiv ℝ (ψ k) p.1 p.2 ∂(V (I τ))|
            ≤ ∫ p, ‖fderiv ℝ (ψ k) p.1 p.2‖ ∂(V (I τ)) := by
              simpa [Real.norm_eq_abs] using
                norm_integral_le_integral_norm (fun p : TangentEuc 1 ↦ fderiv ℝ (ψ k) p.1 p.2)
          _ ≤ ∫ _, C_b * M_V ∂(V (I τ)) :=
              integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
                (integrable_const _) hae_V
          _ = C_b * M_V * (V (I τ)).real univ := by rw [integral_const, smul_eq_mul, mul_comm]
          _ ≤ C_b * M_V * C := by rw [hV_mass]; gcongr
      have hR_int_le : |∫ y, ψ k y * ((S τ / Npop) * β (euc1ToReal y) - ν (euc1ToReal y)) ∂(I τ)| ≤
          ((M_S / |Npop|) * Mβ + Mν) * C := by
        have hψ_bd : ∀ y, |ψ k y| ≤ 1 := fun y ↦ by
          dsimp only [ψ]; rw [abs_of_nonneg b.nonneg]; exact b.le_one
        have hrate_bd : ∀ y, |ψ k y * ((S τ / Npop) * β (euc1ToReal y) - ν (euc1ToReal y))| ≤
            (M_S / |Npop|) * Mβ + Mν := fun y ↦ by
          rw [abs_mul]
          have h1 : |(S τ / Npop) * β (euc1ToReal y) - ν (euc1ToReal y)| ≤
              (M_S / |Npop|) * Mβ + Mν := by
            refine (abs_sub _ _).trans (add_le_add ?_ (hν_bdd _))
            rw [abs_mul, abs_div]
            exact mul_le_mul (div_le_div_of_nonneg_right (hS_bd τ hτ) (abs_nonneg Npop))
              (hβ_bdd _) (abs_nonneg _) (by positivity)
          exact (mul_le_of_le_one_left (abs_nonneg _) (hψ_bd y)).trans h1
        calc |∫ y, ψ k y * ((S τ / Npop) * β (euc1ToReal y) - ν (euc1ToReal y)) ∂(I τ)|
            ≤ ∫ y, ‖ψ k y * ((S τ / Npop) * β (euc1ToReal y) - ν (euc1ToReal y))‖ ∂(I τ) :=
              norm_integral_le_integral_norm
                (fun y ↦ ψ k y * ((S τ / Npop) * β (euc1ToReal y) - ν (euc1ToReal y)))
          _ ≤ ∫ _, ((M_S / |Npop|) * Mβ + Mν) ∂(I τ) :=
              integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
                (integrable_const _) (Eventually.of_forall fun y ↦ by
                  simpa [Real.norm_eq_abs] using hrate_bd y)
          _ = ((M_S / |Npop|) * Mβ + Mν) * (I τ).real univ := by
              rw [integral_const, smul_eq_mul, mul_comm]
          _ ≤ ((M_S / |Npop|) * Mβ + Mν) * C := by gcongr
      exact (abs_add_le _ _).trans (add_le_add hV_int_le hR_int_le)
  have hψ_large : ∀ {μ : Measure (Euc 1)}, IsCompactFiniteMeasure μ →
      ∃ K₀ : ℕ, ∀ k ≥ K₀, ∀ y ∈ μ.support, ψ k y = 1 := fun {μ} hμ ↦ by
    obtain ⟨Rμ, _, hRμ⟩ := hμ.exists_support_subset_ball
    refine ⟨Nat.ceil Rμ + 1, fun k hk y hy ↦ ?_⟩
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hRμ_le : Rμ ≤ (k : ℝ) + 1 :=
      (Nat.le_ceil Rμ).trans (by exact_mod_cast (by omega : Nat.ceil Rμ ≤ k + 1))
    have hy_ball : ‖y‖ < Rμ := by simpa [Metric.mem_ball, dist_zero_right] using hRμ hy
    have hLy : L k y ∈ Metric.closedBall (0 : Euc 1) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      change ‖((k : ℝ) + 1)⁻¹ • y‖ ≤ 1
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hk_pos.le), inv_mul_le_iff₀ hk_pos]
      linarith
    exact b.one_of_mem_closedBall hLy
  have hF_lim_pt : ∀ t ∈ Icc 0 T, Tendsto (fun k ↦ F k t) atTop (𝓝 ((I t).real univ)) := by
    intro t ht
    obtain ⟨K₀, hK₀⟩ := hψ_large (hI_bd t ht).1
    have h_ev : ∀ᶠ k in atTop, F k t = (I t).real univ := by
      rw [eventually_atTop]
      refine ⟨K₀, fun k hk ↦ ?_⟩
      have hae1 : ψ k =ᵐ[I t] fun _ ↦ (1 : ℝ) :=
        (ae_iff.mpr (I t).measure_compl_support).mono fun y hy ↦ hK₀ k hk y hy
      dsimp only [F]; rw [integral_congr_ae hae1, integral_const, smul_eq_mul, mul_one]
    exact tendsto_const_nhds.congr' (h_ev.mono fun _ h ↦ h.symm)
  intro t ht
  have hF_diff_tend :
      Tendsto (fun k ↦ F k t - F k 0) atTop (𝓝 ((I t).real univ - (I 0).real univ)) :=
    (hF_lim_pt t ht).sub (hF_lim_pt 0 ⟨le_rfl, hT.le⟩)
  have hF_int_eq : ∀ k : ℕ, ∫ τ in (0 : ℝ)..t, deriv (F k) τ = F k t - F k 0 := fun k ↦
    AbsolutelyContinuousOnInterval.integral_deriv_eq_sub <| (hF_prop k).1.mono <| by
      rw [uIcc_of_le ht.1, uIcc_of_le hT.le]; exact Icc_subset_Icc_right ht.2
  have hsub_ae : volume.restrict (uIoc 0 t) ≤ volume.restrict (Icc 0 T) :=
    Measure.restrict_mono (by
      rw [uIoc_of_le ht.1]; exact Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)) le_rfl
  have h_ae_Ioc : ∀ᵐ τ ∂volume, τ ∈ uIoc 0 t → τ ∈ Icc 0 T ∧
      ∀ k : ℕ, deriv (F k) τ = ∫ p, fderiv ℝ (ψ k) p.1 p.2 ∂(V (I τ)) +
        ∫ y, ψ k y * ((S τ / Npop) * β (euc1ToReal y) - ν (euc1ToReal y)) ∂(I τ) := by
    rw [← ae_restrict_iff' measurableSet_uIoc]
    exact ae_mono hsub_ae h_ae_Ioo
  have hF_int_tend : Tendsto (fun k ↦ ∫ τ in (0 : ℝ)..t, deriv (F k) τ) atTop
      (𝓝 (∫ τ in (0 : ℝ)..t, ((S τ / Npop) * ∫ y, β (euc1ToReal y) ∂(I τ) -
        ∫ y, ν (euc1ToReal y) ∂(I τ)))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (bound := fun _ ↦ B)
      (Eventually.of_forall fun k ↦ ?_) (Eventually.of_forall fun k ↦ ?_)
      intervalIntegrable_const ?_
    · have hsub : uIcc 0 t ⊆ uIcc 0 T := by
        rw [uIcc_of_le ht.1, uIcc_of_le hT.le]; exact Icc_subset_Icc_right ht.2
      rw [uIoc_of_le ht.1]
      exact ((hF_prop k).1.mono hsub).intervalIntegrable_deriv.1.1
    · filter_upwards [h_ae_Ioc] with τ hτ hτI
      obtain ⟨hτ_cc, hder⟩ := hτ hτI
      rw [hder k, Real.norm_eq_abs]
      exact h_int_bd k τ hτ_cc
    · filter_upwards [h_ae_Ioc] with τ hτ hτI
      obtain ⟨hτ_cc, hder⟩ := hτ hτI
      have hV_tend : Tendsto (fun k ↦ ∫ p, fderiv ℝ (ψ k) p.1 p.2 ∂(V (I τ))) atTop (𝓝 0) := by
        obtain ⟨hIt_cf, _⟩ := hI_bd τ hτ_cc
        have := hIt_cf.isFiniteMeasure
        obtain ⟨hV_cf, hV_fst⟩ := isPVF_iff.mp hPVF (I τ) hIt_cf
        have := hV_cf.isFiniteMeasure
        have hV_mass : (V (I τ)).real univ = (I τ).real univ := by
          dsimp only [Measure.real]; rw [← Measure.fst_univ (ρ := V (I τ)), hV_fst]
        have hbd_k : ∀ k : ℕ, |∫ p, fderiv ℝ (ψ k) p.1 p.2 ∂(V (I τ))| ≤
            (C_b * M_V * C) / ((k : ℝ) + 1) := fun k ↦ by
          have hae_V : (fun p : TangentEuc 1 ↦ ‖fderiv ℝ (ψ k) p.1 p.2‖) ≤ᵐ[V (I τ)]
              fun _ ↦ C_b / ((k : ℝ) + 1) * M_V := by
            refine (ae_iff.mpr (V (I τ)).measure_compl_support).mono fun p hp ↦ ?_
            dsimp only; rw [Real.norm_eq_abs]
            exact (hψ_fderiv_le k p.1 p.2).trans
              (mul_le_mul_of_nonneg_left (hV_vel (I τ) hIt_cf p hp) (by positivity))
          calc |∫ p, fderiv ℝ (ψ k) p.1 p.2 ∂(V (I τ))|
              ≤ ∫ p, ‖fderiv ℝ (ψ k) p.1 p.2‖ ∂(V (I τ)) := by
                simpa [Real.norm_eq_abs] using
                  norm_integral_le_integral_norm (fun p : TangentEuc 1 ↦ fderiv ℝ (ψ k) p.1 p.2)
            _ ≤ ∫ _, (C_b / ((k : ℝ) + 1) * M_V) ∂(V (I τ)) :=
                integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
                  (integrable_const _) hae_V
            _ = (C_b / ((k : ℝ) + 1) * M_V) * (V (I τ)).real univ := by
                rw [integral_const, smul_eq_mul, mul_comm]
            _ ≤ (C_b / ((k : ℝ) + 1) * M_V) * C := by rw [hV_mass]; gcongr
            _ = (C_b * M_V * C) / ((k : ℝ) + 1) := by ring
        refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
          squeeze_zero (fun _ ↦ norm_nonneg _)
            (fun k ↦ by rw [Real.norm_eq_abs]; exact hbd_k k) <|
            tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hR_tend : Tendsto
          (fun k ↦ ∫ y, ψ k y * ((S τ / Npop) * β (euc1ToReal y) - ν (euc1ToReal y)) ∂(I τ))
          atTop (𝓝 ((S τ / Npop) * ∫ y, β (euc1ToReal y) ∂(I τ) -
            ∫ y, ν (euc1ToReal y) ∂(I τ))) := by
        obtain ⟨K₀, hK₀⟩ := hψ_large (hI_bd τ hτ_cc).1
        have := (hI_bd τ hτ_cc).1.isFiniteMeasure
        have hev : ∀ᶠ k in atTop,
            ∫ y, ψ k y * ((S τ / Npop) * β (euc1ToReal y) - ν (euc1ToReal y)) ∂(I τ) =
              (S τ / Npop) * ∫ y, β (euc1ToReal y) ∂(I τ) -
                ∫ y, ν (euc1ToReal y) ∂(I τ) := by
          rw [eventually_atTop]
          refine ⟨K₀, fun k hk ↦ ?_⟩
          have hae : (fun y ↦ ψ k y * ((S τ / Npop) * β (euc1ToReal y) - ν (euc1ToReal y))) =ᵐ[I τ]
              fun y ↦ (S τ / Npop) * β (euc1ToReal y) - ν (euc1ToReal y) :=
            (ae_iff.mpr (I τ).measure_compl_support).mono fun y hy ↦ by
              dsimp only; rw [hK₀ k hk y hy, one_mul]
          rw [integral_congr_ae hae,
            integral_sub ((integrable_of_continuous_bdd hβ_cont hβ_bdd (I τ)).const_mul _)
              (integrable_of_continuous_bdd hν_cont hν_bdd (I τ)),
            integral_const_mul]
        exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
      have hadd := hV_tend.add hR_tend; rw [zero_add] at hadd
      refine hadd.congr' ?_
      filter_upwards with k; rw [hder k]
  have heq_lim : (I t).real univ - (I 0).real univ =
      ∫ τ in (0 : ℝ)..t, ((S τ / Npop) * ∫ y, β (euc1ToReal y) ∂(I τ) -
        ∫ y, ν (euc1ToReal y) ∂(I τ)) :=
    tendsto_nhds_unique (hF_diff_tend.congr' (Eventually.of_forall fun k ↦ (hF_int_eq k).symm))
      hF_int_tend
  rw [hI0] at heq_lim
  linarith

private lemma integral_split_dirac_of_cont {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {φ : Euc 1 → ℝ} (t : ℝ) :
    ∫ y, φ y ∂(ENNReal.ofReal a • Measure.dirac (euc1ToReal.symm (-t)) +
      ENNReal.ofReal b • Measure.dirac (euc1ToReal.symm t)) =
      a * φ (euc1ToReal.symm (-t)) + b * φ (euc1ToReal.symm t) := by
  have hi : ∀ x, Integrable φ (Measure.dirac x) := fun _ ↦ integrable_dirac (by simp)
  rw [integral_add_measure ((hi _).smul_measure ENNReal.ofReal_ne_top)
      ((hi _).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]
  simp [smul_eq_mul]

private lemma barycenterPVF_smul_prob {ν : Measure ℝ} [IsProbabilityMeasure ν] {c : ℝ}
    (hc : 0 < c) :
    barycenterPVF (ENNReal.ofReal c • ν) = ENNReal.ofReal c • barycenterPVF ν := by
  have hne : (ENNReal.ofReal c • ν) univ ≠ 0 := by simp [hc]
  have huniv : (ENNReal.ofReal c • ν) univ = ENNReal.ofReal c := by simp
  have hnorm : (ENNReal.ofReal c)⁻¹ • (ENNReal.ofReal c • ν) = ν := by
    rw [smul_smul, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hc).ne'
      ENNReal.ofReal_ne_top, one_smul]
  rw [barycenterPVF_def, ite_eq_right_iff.mpr fun h ↦ absurd h hne, huniv, hnorm,
    barycenterPVF_of_prob]

private lemma barycenterPVF_split_symm {t c : ℝ} (ht : 0 ≤ t) (hc : 0 < c) :
    barycenterPVF (ENNReal.ofReal (c / 2) • Measure.dirac (-t) +
        ENNReal.ofReal (c / 2) • Measure.dirac t) =
      ENNReal.ofReal (c / 2) • Measure.dirac (-t, (-1 : ℝ)) +
      ENNReal.ofReal (c / 2) • Measure.dirac (t, (1 : ℝ)) := by
  have hhalf_ofReal : ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞) := by
    rw [one_div, one_div, ← ENNReal.ofReal_ofNat 2, ENNReal.ofReal_inv_of_pos (by norm_num)]
  have hhalfR : (1 / 2 : ℝ≥0∞).toReal = 1 / 2 := by
    rw [← hhalf_ofReal, ENNReal.toReal_ofReal (by norm_num)]
  have htwo_halves : (1 / 2 : ℝ≥0∞) + (1 / 2 : ℝ≥0∞) = 1 := by
    rw [← hhalf_ofReal, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have hhalf_eq : ENNReal.ofReal c * (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (c / 2) := by
    rw [one_div, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos (by norm_num),
      ← ENNReal.ofReal_mul hc.le, div_eq_mul_inv]
  have hsm : ENNReal.ofReal (c / 2) • Measure.dirac (-t) +
      ENNReal.ofReal (c / 2) • Measure.dirac t = ENNReal.ofReal c •
        ((1 / 2 : ℝ≥0∞) • Measure.dirac (-t) + (1 / 2 : ℝ≥0∞) • Measure.dirac t) := by
    simp only [smul_add, smul_smul, hhalf_eq]
  rw [hsm]
  rcases ht.eq_or_lt with rfl | htpos
  · have h0dir : (1 / 2 : ℝ≥0∞) • Measure.dirac (-0 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac 0 =
        Measure.dirac 0 := by rw [neg_zero, ← add_smul, htwo_halves, one_smul]
    rw [h0dir, barycenterPVF_smul_prob hc, barycenterPVF_of_prob]
    have hbar0 : barycenter (Measure.dirac (0 : ℝ)) = 0 := by
      rw [barycenter_def, show {x : ℝ | (Measure.dirac (0 : ℝ)).real (Iic x) ≤ 1 / 2} = Iio 0 by
        ext x; rw [mem_ofPred_eq, mem_Iio, Measure.real, Measure.dirac_apply' _ measurableSet_Iic]
        by_cases hx : x < 0
        · simp [not_le_of_gt hx, hx]
        · have hle : (0 : ℝ) ∈ Iic x := not_lt.mp hx
          simp [Set.indicator_of_mem hle, hx]; norm_num, csSup_Iio]
    have hres1 : (Measure.dirac (0 : ℝ)).restrict (Iio 0) = 0 := by simp [restrict_dirac]
    have hres2 : (Measure.dirac (0 : ℝ)).restrict (Ioi 0) = 0 := by simp [restrict_dirac]
    rw [hbar0, hres1, hres2,
      show (Measure.dirac (0 : ℝ)).real (Iic 0) = 1 by
        rw [Measure.real, Measure.dirac_apply' _ measurableSet_Iic]; simp,
      show (Measure.dirac (0 : ℝ)).real (Iio 0) = 0 by
        rw [Measure.real, Measure.dirac_apply' _ measurableSet_Iio]; simp]
    simp only [Measure.map_zero, zero_add, sub_zero]
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, hhalf_ofReal, smul_add, smul_smul, smul_smul,
      hhalf_eq, add_comm, neg_zero]
  · let νm : Measure ℝ :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac (-t) + (1 / 2 : ℝ≥0∞) • Measure.dirac t
    have hνm_prob : IsProbabilityMeasure νm := ⟨by
      simpa [νm, one_div] using htwo_halves⟩
    have hIic : ∀ x : ℝ, νm.real (Iic x) =
        (if -t ≤ x then 1 / 2 else 0) + (if t ≤ x then 1 / 2 else 0) := fun x ↦ by
      simp only [νm, Measure.real, add_apply, smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ measurableSet_Iic, Set.indicator_apply, mem_Iic, Pi.one_apply]
      rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) (by aesop))
        (ENNReal.mul_ne_top (by simp) (by aesop))]
      by_cases h1 : -t ≤ x <;> by_cases h2 : t ≤ x <;> simp [h1, h2]
    have hbar_t : barycenter νm = t := by
      rw [barycenter_def, show {x : ℝ | νm.real (Iic x) ≤ 1 / 2} = Iio t by
        ext x; simp only [mem_ofPred_eq, mem_Iio, hIic]
        split_ifs <;> constructor <;> intro h <;> linarith, csSup_Iio]
    have hres_io : νm.restrict (Iio t) = (1 / 2 : ℝ≥0∞) • Measure.dirac (-t) := by
      rw [Measure.restrict_add, Measure.restrict_smul, Measure.restrict_smul,
        restrict_dirac, restrict_dirac]
      have h1 : (-t) ∈ Iio t := show -t < t by linarith
      have h2 : t ∉ Iio t := lt_irrefl t
      simp [h1, h2]
    have hres_oi : νm.restrict (Ioi t) = 0 := by
      rw [Measure.restrict_add, Measure.restrict_smul, Measure.restrict_smul,
        restrict_dirac, restrict_dirac]
      have h1 : (-t) ∉ Ioi t := by simp only [mem_Ioi, not_lt]; linarith
      have h2 : t ∉ Ioi t := lt_irrefl t
      simp [h1, h2]
    rw [barycenterPVF_smul_prob hc, barycenterPVF_of_prob, hbar_t, hres_io, hres_oi,
      show νm.real (Iic t) = 1 by
        rw [hIic, ite_eq_left_iff.mpr (fun h ↦ absurd (by linarith : -t ≤ t) h),
          ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h)]; norm_num,
      show νm.real (Iio t) = 1 / 2 by
        rw [Measure.real, show νm (Iio t) = 1 / 2 by
          simp [νm, Measure.dirac_apply' _ measurableSet_Iio, show -t < t by linarith]]
        exact hhalfR]
    simp only [Measure.map_zero, add_zero, sub_self, ENNReal.ofReal_zero, zero_smul,
      Measure.map_smul _ (by fun_prop : Measurable fun x : ℝ ↦ (x, (-1 : ℝ))).aemeasurable,
      Measure.map_dirac' (by fun_prop : Measurable fun x : ℝ ↦ (x, (-1 : ℝ))),
      show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, hhalf_ofReal, smul_add, smul_smul, hhalf_eq]

/-! ### 3. Section 4 Errata Counterexamples and Sharp Repairs -/

/-- Counterexample to the printed Section 4 inequality
`|∫ β dI₁ - ∫ β dI₂| ≤ L(β) W^g(I₁, I₂) + M(β)` (p. 19):
for `β ≡ 1`, `L = 0`, `M = 1`, `I₁ = 2 δ₀`, `I₂ = 0`, the LHS is `2 > 1`. -/
theorem section_4_beta_bound_typo_counterexample :
    let β : ℝ → ℝ := fun _ ↦ 1
    let L : ℝ := 0
    let M : ℝ := 1
    let I₁ : Measure (Euc 1) := ENNReal.ofReal 2 • Measure.dirac 0
    let I₂ : Measure (Euc 1) := 0
    (∀ x, |β x| ≤ M) ∧
    (∀ x y, |β x - β y| ≤ L * |x - y|) ∧
    IsCompactFiniteMeasure I₁ ∧ IsCompactFiniteMeasure I₂ ∧
    L * gWassDist I₁ I₂ + M < |∫ y, β (euc1ToReal y) ∂I₁ - ∫ y, β (euc1ToReal y) ∂I₂| := by
  intro β L M I₁ I₂
  refine ⟨fun _ ↦ by norm_num [β, M], fun _ _ ↦ by norm_num [β, L],
    isCompactFiniteMeasure_smul (isCompactFiniteMeasure_dirac 0) ENNReal.ofReal_ne_top,
    isCompactFiniteMeasure_zero, ?_⟩
  have h1 : ∫ y, β (euc1ToReal y) ∂I₁ = 2 := by simp [β, I₁]
  have h2 : ∫ y, β (euc1ToReal y) ∂I₂ = 0 := by simp [I₂]
  rw [h1, h2]
  norm_num [L, M]

/-- Sharp repaired Section 4 integral Lipschitz bound with respect to `W^g`:
for bounded `L`-Lipschitz `β` with `|β| ≤ M` and finite measures `I₁, I₂`,
`|∫ β dI₁ - ∫ β dI₂| ≤ max L M * W^g(I₁, I₂)`. -/
theorem section_4_beta_bound_repaired {β : ℝ → ℝ} {L M : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hβ_bdd : ∀ x, |β x| ≤ M) (hβ_lip : ∀ x y, |β x - β y| ≤ L * |x - y|)
    (I₁ I₂ : Measure (Euc 1)) [IsFiniteMeasure I₁] [IsFiniteMeasure I₂] :
    |∫ y, β (euc1ToReal y) ∂I₁ - ∫ y, β (euc1ToReal y) ∂I₂| ≤ max L M * gWassDist I₁ I₂ := by
  refine abs_integral_sub_le_gWassDist I₁ I₂ hL hM (fun x ↦ hβ_bdd (euc1ToReal x))
    fun x y ↦ ?_
  rw [show dist x y = |euc1ToReal x - euc1ToReal y| by
    rw [← Real.norm_eq_abs, ← map_sub, euc1ToReal.norm_map, dist_eq_norm]]
  exact hβ_lip (euc1ToReal x) (euc1ToReal y)

/-- Finite-time blow-up counterexample showing Proposition 4.1 requires physical sign hypotheses
(`S₀ ≥ 0`, `β ≥ 0`, `ν ≥ 0`, `N > 0`): for `N = 1`, `φ ≡ 0`, `β ≡ -1`, `ν ≡ 0`, `S₀ = -1`,
`R₀ = 0`, `I₀ = δ₀`, an explicit solution exists on `[0, T]` for every `T ∈ (0, 1)` with
`|S(t)| → ∞` and `|I(t)| → ∞` as `t → 1⁻`, while no uniformly compactly supported solution exists
on `[0, 1]`. -/
theorem prop_4_1_unrestricted_sign_blowup :
    let V : Measure (Euc 1) → Measure (TangentEuc 1) := liftPVF1D (quantilePVF (fun _ ↦ 0))
    let β : ℝ → ℝ := fun _ ↦ -1
    let ν : ℝ → ℝ := fun _ ↦ 0
    let S₀ : ℝ := -1
    let R₀ : ℝ := 0
    let I₀ : Measure (Euc 1) := Measure.dirac 0
    let S_ex : ℝ → ℝ := fun t ↦ -(1 - t)⁻¹
    let R_ex : ℝ → ℝ := fun _ ↦ 0
    let I_ex : ℝ → Measure (Euc 1) := fun t ↦ ENNReal.ofReal (1 - t)⁻¹ • Measure.dirac 0
    (∀ T ∈ Ioo (0 : ℝ) 1, IsViralModelSolution 1 V β ν T S₀ R₀ I₀ S_ex R_ex I_ex) ∧
    Tendsto (fun t ↦ |S_ex t|) (𝓝[<] 1) atTop ∧
    Tendsto (fun t ↦ (I_ex t).real univ) (𝓝[<] 1) atTop ∧
    ¬ ∃ (S R : ℝ → ℝ) (I : ℝ → Measure (Euc 1)),
      IsViralModelSolution 1 V β ν 1 S₀ R₀ I₀ S R I ∧
      (∃ R_supp > (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, (I t).support ⊆ Metric.ball 0 R_supp) := by
  intro V β ν S₀ R₀ I₀ S_ex R_ex I_ex
  have hV_zero : ∀ c : ℝ, V (ENNReal.ofReal c • Measure.dirac 0) =
      ENNReal.ofReal c • Measure.dirac (0, 0) := fun c ↦ by
    by_cases hc : c ≤ 0
    · simp [ENNReal.ofReal_of_nonpos hc, V, liftPVF1D_def, quantilePVF_def]
    · push Not at hc
      have hmap0 : (ENNReal.ofReal c • Measure.dirac (0 : Euc 1)).map euc1ToReal =
          ENNReal.ofReal c • Measure.dirac 0 := by
        rw [Measure.map_smul _ euc1ToReal.continuous.measurable.aemeasurable,
          Measure.map_dirac' euc1ToReal.continuous.measurable, map_zero]
      have hcne : (ENNReal.ofReal c • Measure.dirac (0 : ℝ)) univ ≠ 0 := by simp [hc]
      have hnorm : (ENNReal.ofReal c)⁻¹ • (ENNReal.ofReal c • Measure.dirac (0 : ℝ)) =
          Measure.dirac 0 := by
        rw [smul_smul, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hc).ne'
          ENNReal.ofReal_ne_top, one_smul]
      have hq : ∀ u ∈ Ioo (0 : ℝ) 1, (Measure.dirac (0 : ℝ)).quantile u = 0 := fun u hu ↦ by
        have hcdf0 : cdf (Measure.dirac (0 : ℝ)) 0 = 1 := by
          rw [cdf_eq_real, Measure.real, Measure.dirac_apply' _ measurableSet_Iic]; simp
        have h1 : (Measure.dirac (0 : ℝ)).quantile u ≤ 0 :=
          (Measure.quantile_le_iff _ hu.1 hu.2).mpr (hcdf0 ▸ hu.2.le)
        have h2 : 0 ≤ (Measure.dirac (0 : ℝ)).quantile u := by
          by_contra hlt; push Not at hlt
          have hcdf : cdf (Measure.dirac (0 : ℝ)) ((Measure.dirac (0 : ℝ)).quantile u) = 0 := by
            rw [cdf_eq_real, Measure.real, Measure.dirac_apply' _ measurableSet_Iic,
              Set.indicator_of_notMem (not_le_of_gt hlt)]; simp
          linarith [Measure.le_cdf_quantile (Measure.dirac (0 : ℝ)) hu.2, hu.1]
        linarith
      dsimp only [V]
      rw [liftPVF1D_def, hmap0, quantilePVF_def, ite_eq_right_iff.mpr fun h ↦ absurd h hcne,
        show (ENNReal.ofReal c • Measure.dirac (0 : ℝ)) univ = ENNReal.ofReal c by simp,
        hnorm, Measure.map_smul _ (by fun_prop)]
      have hmapq : ((volume.restrict (Ioo (0 : ℝ) 1)).map
          (fun u ↦ ((Measure.dirac (0 : ℝ)).quantile u, (0 : ℝ)))).map
            (Prod.map euc1ToReal.symm euc1ToReal.symm) =
            Measure.dirac ((0, 0) : TangentEuc 1) := by
        rw [Measure.map_map (by fun_prop) ((Measure.measurable_quantile _).prodMk measurable_const)]
        have hcongr : (volume.restrict (Ioo (0 : ℝ) 1)).map
            (Prod.map euc1ToReal.symm euc1ToReal.symm ∘
              fun u ↦ ((Measure.dirac (0 : ℝ)).quantile u, (0 : ℝ))) =
            (volume.restrict (Ioo (0 : ℝ) 1)).map (fun _ ↦ ((0, 0) : TangentEuc 1)) := by
          refine Measure.map_congr ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
          simp [hq u hu, Prod.map]
        rw [hcongr, Measure.map_const, Measure.restrict_apply_univ, Real.volume_Ioo]
        simp
      rw [hmapq]
  constructor
  · intro T ⟨hT0, hT1⟩
    have h1sub_pos : ∀ t ∈ Icc (0 : ℝ) T, 0 < 1 - t := fun _ ht ↦ by linarith [ht.2, hT1]
    have hcont_inv : ContinuousOn (fun t : ℝ ↦ (1 - t)⁻¹) (Icc 0 T) :=
      (continuous_const.sub continuous_id).continuousOn.inv₀ fun t ht ↦ (h1sub_pos t ht).ne'
    have hd_inv : ∀ t ∈ Icc (0 : ℝ) T, HasDerivAt (fun τ ↦ (1 - τ)⁻¹) ((1 - t)⁻¹ ^ 2) t :=
      fun t ht ↦ by
        have h1 : HasDerivAt (fun τ : ℝ ↦ (1 - τ)⁻¹) (-(-1) / (1 - t) ^ 2) t :=
          ((hasDerivAt_id t).const_sub (1 : ℝ)).inv (h1sub_pos t ht).ne'
        convert h1 using 1
        field_simp [(h1sub_pos t ht).ne']
    have hAC_inv : AbsolutelyContinuousOnInterval (fun t : ℝ ↦ (1 - t)⁻¹) 0 T := by
      refine ContDiffOn.absolutelyContinuousOnInterval ?_
      rw [uIcc_of_le hT0.le]
      exact (contDiffOn_const.sub contDiffOn_id).inv fun t ht ↦ (h1sub_pos t ht).ne'
    have hS_int : ∀ t ∈ Icc 0 T,
        S_ex t = S₀ + ∫ τ in (0 : ℝ)..t, -(S_ex τ / 1) * ∫ y, β (euc1ToReal y) ∂(I_ex τ) :=
      fun t ht ↦ by
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
          (fun τ hτ ↦ (hd_inv τ (by rw [uIcc_of_le ht.1] at hτ; exact ⟨hτ.1, hτ.2.trans ht.2⟩)).neg)
          (by
            rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
            exact (((hcont_inv.pow 2).neg).mono (Icc_subset_Icc_right ht.2)).integrableOn_Icc)
        have heq_int : ∀ τ ∈ uIcc 0 t,
            -(S_ex τ / 1) * ∫ y, β (euc1ToReal y) ∂(I_ex τ) = -((1 - τ)⁻¹ ^ 2) := fun τ hτ ↦ by
          rw [uIcc_of_le ht.1] at hτ
          have hinv_nn : 0 ≤ (1 - τ)⁻¹ := inv_nonneg.mpr (h1sub_pos τ ⟨hτ.1, hτ.2.trans ht.2⟩).le
          have hint : ∫ y, β (euc1ToReal y) ∂(I_ex τ) = -(1 - τ)⁻¹ := by
            simp [I_ex, β, ENNReal.toReal_ofReal hinv_nn]
          rw [hint]; dsimp [S_ex]; ring
        rw [intervalIntegral.integral_congr heq_int, hftc]; dsimp [S_ex, S₀]; ring
    have hC : ∃ C > (0 : ℝ), ∀ t ∈ Icc 0 T,
        IsCompactFiniteMeasure (I_ex t) ∧ (I_ex t).real univ ≤ C := by
      refine ⟨(1 - T)⁻¹ + 1,
        by linarith [inv_pos.mpr (h1sub_pos T ⟨hT0.le, le_rfl⟩)], fun t ht ↦ ?_⟩
      refine ⟨isCompactFiniteMeasure_smul
        (isCompactFiniteMeasure_dirac 0) ENNReal.ofReal_ne_top, ?_⟩
      have hinv_nn : 0 ≤ (1 - t)⁻¹ := inv_nonneg.mpr (h1sub_pos t ht).le
      simp only [I_ex, Measure.real, smul_apply, smul_eq_mul, measure_univ, mul_one,
        ENNReal.toReal_ofReal hinv_nn]
      linarith [show (1 - t)⁻¹ ≤ (1 - T)⁻¹ by gcongr; linarith [ht.2]]
    refine isViralModelSolution_iff.mpr ⟨hAC_inv.neg, hS_int, ac_const 0 0 T,
      fun _ _ ↦ by simp [R_ex, R₀, ν], by simp [I_ex, I₀], hC, fun f _ _ ↦ ?_⟩
    have hV_int : ∀ t ∈ Icc 0 T,
        Integrable (fun p : TangentEuc 1 ↦ fderiv ℝ f p.1 p.2) (V (I_ex t)) ∧
        ∫ p, fderiv ℝ f p.1 p.2 ∂(V (I_ex t)) = 0 := fun t _ ↦ by
      rw [hV_zero]
      exact ⟨(integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top, by simp⟩
    have hsrc_eq : ∀ t ∈ Icc 0 T,
        ∫ y, f y * ((S_ex t / 1) * β (euc1ToReal y) - ν (euc1ToReal y)) ∂(I_ex t) =
          (1 - t)⁻¹ ^ 2 * f 0 := fun t ht ↦ by
      have hinv_nn : 0 ≤ (1 - t)⁻¹ := inv_nonneg.mpr (h1sub_pos t ht).le
      simp only [I_ex, integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hinv_nn,
        smul_eq_mul, S_ex, β, ν, div_one, sub_zero]
      ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [ae_restrict_iff' measurableSet_Icc]
      exact Eventually.of_forall fun t ht ↦ (hV_int t ht).1
    · exact ((hcont_inv.pow 2).mul continuousOn_const).integrableOn_Icc.congr_fun
        (fun t ht ↦ (hsrc_eq t ht).symm) measurableSet_Icc
    · exact (hAC_inv.const_mul (f 0)).congr fun t ht ↦ by
        rw [uIcc_of_le hT0.le] at ht
        simp [I_ex, ENNReal.toReal_ofReal (inv_nonneg.mpr (h1sub_pos t ht).le), mul_comm]
    · rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm, ae_restrict_iff' measurableSet_Ioo]
      refine Eventually.of_forall fun t ht ↦ ?_
      have htm : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
      rw [(hV_int t htm).2, zero_add, hsrc_eq t htm]
      refine ((hd_inv t htm).mul_const (f 0)).congr_of_eventuallyEq
        (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioo 0 T, isOpen_Ioo.mem_nhds ht, fun τ hτ ↦ ?_⟩)
      have hinv_nn : 0 ≤ (1 - τ)⁻¹ := inv_nonneg.mpr (h1sub_pos τ (Ioo_subset_Icc_self hτ)).le
      simp [I_ex, ENNReal.toReal_ofReal hinv_nn]
  have hlim : Tendsto (fun t : ℝ ↦ (1 - t)⁻¹) (𝓝[<] 1) atTop := by
    refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
    · have hsub : Tendsto (fun t : ℝ ↦ 1 - t) (𝓝 1) (𝓝 (1 - 1)) :=
        tendsto_const_nhds.sub tendsto_id
      rw [sub_self] at hsub
      exact tendsto_nhdsWithin_of_tendsto_nhds hsub
    · filter_upwards [self_mem_nhdsWithin] with t (ht : t < 1); exact sub_pos.mpr ht
  refine ⟨hlim.congr' ?_, hlim.congr' ?_, ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with t (ht : t < 1)
    dsimp only [S_ex]; rw [abs_neg, abs_of_nonneg (inv_nonneg.mpr (sub_pos.mpr ht).le)]
  · filter_upwards [self_mem_nhdsWithin] with t (ht : t < 1)
    simp [I_ex, Measure.real, ENNReal.toReal_ofReal (inv_nonneg.mpr (sub_pos.mpr ht).le)]
  · rintro ⟨S, R, I, hsol, R_supp, hR_pos, hsupp⟩
    obtain ⟨hSAC, hSeq, _, _, hI0, ⟨C, _, hI_bd⟩, _⟩ := isViralModelSolution_iff.mp hsol
    let m : ℝ → ℝ := fun t ↦ (I t).real univ
    obtain ⟨hmAC', hm_deriv⟩ := mass_ac_and_hasDerivAt_of_viralSol
      (isPVF_quantilePVF measurable_const (M := 0) fun _ _ ↦ by norm_num)
      continuous_const continuous_const (Mβ := 1) (Mν := 0) (fun _ ↦ by norm_num)
      (fun _ ↦ by norm_num) zero_lt_one hsol hR_pos hsupp
    have hS_cont : ContinuousOn S (Icc 0 1) := by
      simpa [uIcc_of_le zero_le_one] using hSAC.continuousOn
    have hm_cont : ContinuousOn m (Icc 0 1) := by
      simpa [uIcc_of_le zero_le_one] using hmAC'.continuousOn
    have hSeq' : ∀ t ∈ Icc (0 : ℝ) 1, S t = -1 + ∫ τ in (0 : ℝ)..t, S τ * m τ := fun t ht ↦ by
      have h := hSeq t ht
      have heq : ∀ τ ∈ uIcc 0 t, -(S τ / 1) * ∫ y, β (euc1ToReal y) ∂(I τ) = S τ * m τ :=
        fun τ _ ↦ by simp [β, m, integral_const, smul_eq_mul]
      rwa [intervalIntegral.integral_congr heq] at h
    have hm_deriv' : ∀ᵐ t ∂(volume.restrict (Icc 0 1)), HasDerivAt m (-S t * m t) t := by
      rw [ae_restrict_iff' measurableSet_Icc] at hm_deriv ⊢
      filter_upwards [hm_deriv] with t ht htm
      have := (hI_bd t htm).1.isFiniteMeasure
      simpa [m, β, ν, integral_const, smul_eq_mul, neg_mul] using ht htm
    have h0S : S 0 = -1 := by simpa using hSeq' 0 ⟨le_rfl, zero_le_one⟩
    have h0m : m 0 = 1 := by simp [m, hI0, I₀, Measure.real]
    have hsum_deriv : ∀ᵐ t ∂(volume.restrict (Icc 0 1)), HasDerivAt (fun τ ↦ S τ + m τ) 0 t := by
      have hSm_intg : IntervalIntegrable (fun τ ↦ S τ * m τ) volume 0 1 := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
        exact (hS_cont.mul hm_cont).integrableOn_Icc
      filter_upwards [ae_hasDerivAt_of_eq_add_integral zero_le_one hSm_intg hSeq', hm_deriv'] with
        t hSdt hmdt
      convert hSdt.fun_add hmdt using 1
      ring
    have hsum_zero : ∀ t ∈ Icc (0 : ℝ) 1, S t + m t = 0 := fun t ht ↦ by
      have hcon := ac_const_of_ae_hasDerivAt_zero zero_lt_one
        ((hSAC.add hmAC').congr fun _ _ ↦ rfl) hsum_deriv t ht
      change S t + m t = S 0 + m 0 at hcon
      linarith
    have hm_int_eq : ∀ t ∈ Icc (0 : ℝ) 1, m t = 1 + ∫ τ in (0 : ℝ)..t, (m τ) ^ 2 := fun t ht ↦ by
      have hACt : AbsolutelyContinuousOnInterval m 0 t :=
        hmAC'.mono (by
          rw [uIcc_of_le ht.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right ht.2)
      have hftc := hACt.integral_deriv_eq_sub
      have hae_m : ∀ᵐ τ ∂(volume.restrict (Ioc 0 t)), deriv m τ = (m τ) ^ 2 := by
        rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm, ae_restrict_iff' measurableSet_Ioo]
        rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm,
          ae_restrict_iff' measurableSet_Ioo] at hm_deriv'
        filter_upwards [hm_deriv'] with τ hτ hτ_oo
        have hτm : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ_oo.1.le, hτ_oo.2.le.trans ht.2⟩
        rw [(hτ ⟨hτ_oo.1, lt_of_lt_of_le hτ_oo.2 ht.2⟩).deriv,
          show S τ = -m τ by linarith [hsum_zero τ hτm]]
        ring
      have hint_eq : ∫ τ in (0 : ℝ)..t, deriv m τ = ∫ τ in (0 : ℝ)..t, (m τ) ^ 2 := by
        rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
        exact integral_congr_ae hae_m
      rw [hint_eq] at hftc
      linarith
    have hm_ge1 : ∀ t ∈ Icc (0 : ℝ) 1, 1 ≤ m t := fun t ht ↦ by
      linarith [hm_int_eq t ht,
        intervalIntegral.integral_nonneg (μ := volume) ht.1 (fun τ _ ↦ sq_nonneg (m τ))]
    have hinv_deriv : ∀ τ ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun s ↦ (m s)⁻¹) (-1) τ := fun τ hτ ↦ by
      have hcont_m2 : ContinuousOn (fun s ↦ (m s) ^ 2) (Icc 0 1) := hm_cont.pow 2
      have hint_m2 : IntervalIntegrable (fun s ↦ (m s) ^ 2) volume 0 τ :=
        (hcont_m2.mono
          (by rw [uIcc_of_le hτ.1.le]; exact Icc_subset_Icc_right hτ.2.le)).intervalIntegrable
      have hmeas : StronglyMeasurableAtFilter (fun s ↦ (m s) ^ 2) (𝓝 τ) volume :=
        ((hcont_m2.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo) τ hτ
      have hder_m : HasDerivAt m ((m τ) ^ 2) τ :=
        ((intervalIntegral.integral_hasDerivAt_right hint_m2 hmeas
          (hcont_m2.continuousAt (Icc_mem_nhds hτ.1 hτ.2))).const_add 1).congr_of_eventuallyEq
            (Filter.eventuallyEq_iff_exists_mem.mpr
              ⟨Ioo 0 1, isOpen_Ioo.mem_nhds hτ, fun s hs ↦ hm_int_eq s (Ioo_subset_Icc_self hs)⟩)
      have hne : m τ ≠ 0 := by linarith [hm_ge1 τ (Ioo_subset_Icc_self hτ)]
      convert hder_m.inv hne using 1
      field_simp [hne]
    have hftc_inv := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      (hm_cont.inv₀ fun s hs ↦ by linarith [hm_ge1 s hs]) hinv_deriv
      continuousOn_const.intervalIntegrable
    have hm1 := hm_ge1 1 ⟨zero_le_one, le_rfl⟩
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hftc_inv
    change -1 = (m 1)⁻¹ - (m 0)⁻¹ at hftc_inv
    rw [h0m, inv_one] at hftc_inv
    have hbot : (m 1)⁻¹ = 0 := by linarith
    linarith [inv_pos.mpr (by linarith : 0 < m 1)]

/-! ### 4. Lemma 4.2, Example 4.3, and Example 4.4 -/

/-- Lemma 4.2: Along any weak solution `(S, R, I)` on `[0, T]` to the viral infection model
(`eq:ODE-MDE_exmp`) with quantile PVF `V_φ` and bounded measurable `φ` and continuous bounded
`β, ν`, the total population `S(t) + |I(t)| + R(t)` is conserved on `[0, T]`. -/
theorem lemma_4_2_mass_conservation {Npop : ℝ}
    {φ β ν : ℝ → ℝ} (hφ_meas : Measurable φ) (hβ_cont : Continuous β) (hν_cont : Continuous ν)
    {Mφ Mβ Mν : ℝ} (hφ_bdd : ∀ u ∈ Ioo (0 : ℝ) 1, |φ u| ≤ Mφ)
    (hβ_bdd : ∀ x, |β x| ≤ Mβ) (hν_bdd : ∀ x, |ν x| ≤ Mν)
    {T S₀ R₀ : ℝ} (hT : 0 < T) {I₀ : Measure (Euc 1)}
    {S R : ℝ → ℝ} {I : ℝ → Measure (Euc 1)}
    (hsol : IsViralModelSolution Npop (liftPVF1D (quantilePVF φ)) β ν T S₀ R₀ I₀ S R I) :
    ∀ t ∈ Icc 0 T, S t + (I t).real univ + R t = S₀ + I₀.real univ + R₀ := by
  have hMφ_nn : 0 ≤ Mφ := (abs_nonneg (φ (1 / 2))).trans (hφ_bdd (1 / 2) (by norm_num))
  have hI_eq := mass_eq_add_integral_of_vel_bdd (isPVF_quantilePVF hφ_meas hφ_bdd) hMφ_nn
    (fun _ _ _ hp ↦ norm_snd_le_of_mem_support_quantilePVF_ve hφ_meas hφ_bdd hp)
    hβ_cont hν_cont hβ_bdd hν_bdd hT hsol
  obtain ⟨hSAC, hSeq, _, hReq, _, _, _⟩ := isViralModelSolution_iff.mp hsol
  have hS_cont : ContinuousOn S (Icc 0 T) := by simpa [uIcc_of_le hT.le] using hSAC.continuousOn
  obtain ⟨C_S, hCS_bd⟩ := isCompact_Icc.bddAbove_image hS_cont.norm
  let M_S : ℝ := max C_S 0
  have hβ_intg_on := integrableOn_integral_of_viralSol hT hsol hβ_cont hβ_bdd
  have hν_intg_on := integrableOn_integral_of_viralSol hT hsol hν_cont hν_bdd
  have hS_intg_on : IntegrableOn (fun τ ↦ -(S τ / Npop) * ∫ y, β (euc1ToReal y) ∂(I τ))
      (Icc 0 T) volume := by
    refine Integrable.bdd_mul (c := M_S / |Npop|) hβ_intg_on
      ((hS_cont.div_const Npop).neg.aestronglyMeasurable measurableSet_Icc) ?_
    rw [ae_restrict_iff' measurableSet_Icc]
    refine Eventually.of_forall fun τ hτ ↦ ?_
    rw [Real.norm_eq_abs, abs_neg, abs_div]
    exact div_le_div_of_nonneg_right ((hCS_bd ⟨τ, hτ, rfl⟩).trans (le_max_left _ _))
      (abs_nonneg Npop)
  have hS_intg : IntervalIntegrable (fun τ ↦ -(S τ / Npop) * ∫ y, β (euc1ToReal y) ∂(I τ))
      volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hS_intg_on
  have hν_intg : IntervalIntegrable (fun τ ↦ ∫ y, ν (euc1ToReal y) ∂(I τ)) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hν_intg_on
  have hI_intg : IntervalIntegrable (fun τ ↦
      (S τ / Npop) * ∫ y, β (euc1ToReal y) ∂(I τ) - ∫ y, ν (euc1ToReal y) ∂(I τ))
      volume 0 T :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr
      (hS_intg_on.neg.congr_fun (fun _ _ ↦ by simp) measurableSet_Icc)).sub hν_intg
  intro t ht
  have hS_it := hS_intg.mono_set (by
    rw [uIcc_of_le ht.1, uIcc_of_le hT.le]; exact Icc_subset_Icc_right ht.2)
  have hI_it := hI_intg.mono_set (by
    rw [uIcc_of_le ht.1, uIcc_of_le hT.le]; exact Icc_subset_Icc_right ht.2)
  have hν_it := hν_intg.mono_set (by
    rw [uIcc_of_le ht.1, uIcc_of_le hT.le]; exact Icc_subset_Icc_right ht.2)
  have hsum := congrArg₂ (· + ·) (congrArg₂ (· + ·) (hSeq t ht) (hI_eq t ht)) (hReq t ht)
  have hadd1 := intervalIntegral.integral_add hS_it hI_it
  have hadd2 := intervalIntegral.integral_add (hS_it.add hI_it) hν_it
  have hzero : (∫ τ in (0 : ℝ)..t,
      (-(S τ / Npop) * ∫ y, β (euc1ToReal y) ∂(I τ) +
        ((S τ / Npop) * ∫ y, β (euc1ToReal y) ∂(I τ) - ∫ y, ν (euc1ToReal y) ∂(I τ))) +
        ∫ y, ν (euc1ToReal y) ∂(I τ)) = 0 := by
    have : (fun τ ↦
        (-(S τ / Npop) * ∫ y, β (euc1ToReal y) ∂(I τ) +
          ((S τ / Npop) * ∫ y, β (euc1ToReal y) ∂(I τ) - ∫ y, ν (euc1ToReal y) ∂(I τ))) +
          ∫ y, ν (euc1ToReal y) ∂(I τ)) = fun _ ↦ 0 := by ext τ; ring
    rw [this, intervalIntegral.integral_zero]
  linarith [hadd1, hadd2, hzero, hsum]

/-- Example 4.3: When infectivity `β₀` and recovery rate `ν₀` are constants independent of the
mutation parameter `α`, any weak solution `(S, R, I)` to `eq:ODE-MDE_exmp` with quantile PVF
`V_φ` yields a solution `(S, |I|, R)` to the classical SIR integral equations on `[0, T]`. -/
theorem example_4_3_classical_sir {Npop : ℝ}
    {φ : ℝ → ℝ} (hφ_meas : Measurable φ) {Mφ : ℝ}
    (hφ_bdd : ∀ u ∈ Ioo (0 : ℝ) 1, |φ u| ≤ Mφ)
    (β₀ ν₀ : ℝ) {T S₀ R₀ : ℝ} (hT : 0 < T) {I₀ : Measure (Euc 1)}
    {S R : ℝ → ℝ} {I : ℝ → Measure (Euc 1)}
    (hsol : IsViralModelSolution Npop (liftPVF1D (quantilePVF φ))
      (fun _ ↦ β₀) (fun _ ↦ ν₀) T S₀ R₀ I₀ S R I) :
    let m : ℝ → ℝ := fun t ↦ (I t).real univ
    ∀ t ∈ Icc 0 T,
      S t = S₀ + ∫ τ in (0 : ℝ)..t, -(S τ / Npop) * β₀ * m τ ∧
      m t = I₀.real univ + ∫ τ in (0 : ℝ)..t, ((S τ / Npop) * β₀ * m τ - ν₀ * m τ) ∧
      R t = R₀ + ∫ τ in (0 : ℝ)..t, ν₀ * m τ := by
  intro m
  have hMφ_nn : 0 ≤ Mφ := (abs_nonneg (φ (1 / 2))).trans (hφ_bdd (1 / 2) (by norm_num))
  have hI_eq := mass_eq_add_integral_of_vel_bdd (isPVF_quantilePVF hφ_meas hφ_bdd) hMφ_nn
    (fun _ _ _ hp ↦ norm_snd_le_of_mem_support_quantilePVF_ve hφ_meas hφ_bdd hp)
    continuous_const continuous_const (Mβ := |β₀|) (Mν := |ν₀|)
    (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) hT hsol
  obtain ⟨_, hSeq, _, hReq, _, _, _⟩ := isViralModelSolution_iff.mp hsol
  intro t ht
  refine ⟨?_, ?_, ?_⟩
  · have h := hSeq t ht
    have heq : ∀ τ ∈ uIcc 0 t, -(S τ / Npop) * ∫ y, β₀ ∂(I τ) = -(S τ / Npop) * β₀ * m τ :=
      fun τ _ ↦ by simp [m, integral_const, smul_eq_mul]; ring
    rwa [intervalIntegral.integral_congr heq] at h
  · have h := hI_eq t ht
    have heq : ∀ τ ∈ uIcc 0 t,
        (S τ / Npop) * ∫ y, β₀ ∂(I τ) - ∫ y, ν₀ ∂(I τ) =
          (S τ / Npop) * β₀ * m τ - ν₀ * m τ :=
      fun τ _ ↦ by simp [m, integral_const, smul_eq_mul]; ring
    rwa [intervalIntegral.integral_congr heq] at h
  · have h := hReq t ht
    have heq : ∀ τ ∈ uIcc 0 t, ∫ y, ν₀ ∂(I τ) = ν₀ * m τ := fun τ _ ↦ by
      simp [m, integral_const, smul_eq_mul, mul_comm]
    rwa [intervalIntegral.integral_congr heq] at h

/-- Counterexample to the printed Example 4.4 identity `∫ β dI(t) = β(t)` when `|I(t)| ≠ 1`:
for `β ≡ 1`, `m = 2`, `t = 1`, `∫ β dI_split = 2 ≠ 1 = β(t)`, while for any even `β` and `m ≥ 0`,
`∫ β dI_split = β(t) * m`. -/
theorem example_4_4_barycenter_typo_counterexample :
    (let β : ℝ → ℝ := fun _ ↦ 1
     let m : ℝ := 2
     let t : ℝ := 1
     let I_split : Measure (Euc 1) :=
       ENNReal.ofReal (m / 2) • Measure.dirac (euc1ToReal.symm (-t)) +
       ENNReal.ofReal (m / 2) • Measure.dirac (euc1ToReal.symm t)
     ∫ y, β (euc1ToReal y) ∂I_split = 2 ∧
       ∫ y, β (euc1ToReal y) ∂I_split ≠ β t) ∧
    (∀ (β : ℝ → ℝ), (∀ α, β (-α) = β α) → Continuous β →
      ∀ {m : ℝ}, 0 ≤ m → ∀ t : ℝ,
      let I_split : Measure (Euc 1) :=
        ENNReal.ofReal (m / 2) • Measure.dirac (euc1ToReal.symm (-t)) +
        ENNReal.ofReal (m / 2) • Measure.dirac (euc1ToReal.symm t)
      ∫ y, β (euc1ToReal y) ∂I_split = β t * m) := by
  constructor
  · dsimp only
    have h1 : ∫ y, (1 : ℝ) ∂(ENNReal.ofReal (2 / 2 : ℝ) • Measure.dirac (euc1ToReal.symm (-1)) +
        ENNReal.ofReal (2 / 2 : ℝ) • Measure.dirac (euc1ToReal.symm 1)) = 2 := by
      have hpos : (0 : ℝ) ≤ 2 / 2 := by norm_num
      rw [integral_split_dirac_of_cont hpos hpos]; norm_num
    exact ⟨h1, by rw [h1]; norm_num⟩
  · intro β hβ_even _ m hm t
    dsimp only
    have hm2 : 0 ≤ m / 2 := by linarith
    rw [integral_split_dirac_of_cont hm2 hm2 (φ := fun y ↦ β (euc1ToReal y))]
    simp only [LinearIsometryEquiv.apply_symm_apply, hβ_even]
    ring

/-- Example 4.4: With the barycenter splitting PVF (`barycenterPVF`), even continuous
rates `β, ν`, and any solution `(S, m, R)` to the time-dependent SIR integral equations with
nonnegative initial infected mass `m₀ ≥ 0`, the split Dirac measure
`I(t) = (m(t)/2) (δ_{-t} + δ_t)` gives `I(0) = m₀ δ₀`, `|I(t)| = m(t)`, and solves the viral
infection ODE-MDE system `IsViralModelSolution`. -/
theorem example_4_4_barycenter_sir {Npop T S₀ m₀ R₀ : ℝ} (hT : 0 < T)
    {β ν : ℝ → ℝ} (hβ_even : ∀ α, β (-α) = β α) (hν_even : ∀ α, ν (-α) = ν α)
    (hβ_cont : Continuous β) (hν_cont : Continuous ν)
    {S m R : ℝ → ℝ} (hm₀ : 0 ≤ m₀)
    (hm_cont : ContinuousOn m (Icc 0 T)) (hS_cont : ContinuousOn S (Icc 0 T))
    (hS_eq : ∀ t ∈ Icc 0 T, S t = S₀ + ∫ τ in (0 : ℝ)..t, -(S τ / Npop) * β τ * m τ)
    (hm_eq : ∀ t ∈ Icc 0 T, m t = m₀ + ∫ τ in (0 : ℝ)..t, ((S τ / Npop) * β τ - ν τ) * m τ)
    (hR_eq : ∀ t ∈ Icc 0 T, R t = R₀ + ∫ τ in (0 : ℝ)..t, ν τ * m τ) :
    let I : ℝ → Measure (Euc 1) := fun t ↦
      ENNReal.ofReal (m t / 2) • Measure.dirac (euc1ToReal.symm (-t)) +
      ENNReal.ofReal (m t / 2) • Measure.dirac (euc1ToReal.symm t)
    I 0 = ENNReal.ofReal m₀ • Measure.dirac 0 ∧
    (∀ t ∈ Icc 0 T, (I t).real univ = m t) ∧
    IsViralModelSolution Npop (liftPVF1D barycenterPVF) β ν T S₀ R₀ (I 0) S R I := by
  intro I
  have hS_intg_fn : ContinuousOn (fun τ ↦ -(S τ / Npop) * β τ * m τ) (Icc 0 T) :=
    (((hS_cont.div_const Npop).neg).mul hβ_cont.continuousOn).mul hm_cont
  have hm_intg_fn : ContinuousOn (fun τ ↦ ((S τ / Npop) * β τ - ν τ) * m τ) (Icc 0 T) :=
    (((hS_cont.div_const Npop).mul hβ_cont.continuousOn).sub hν_cont.continuousOn).mul hm_cont
  have hR_intg_fn : ContinuousOn (fun τ ↦ ν τ * m τ) (Icc 0 T) :=
    hν_cont.continuousOn.mul hm_cont
  have hS_AC := ac_of_eq_add_integral hT.le (hS_intg_fn.intervalIntegrable_of_Icc hT.le) hS_eq
  have hm_AC := ac_of_eq_add_integral hT.le (hm_intg_fn.intervalIntegrable_of_Icc hT.le) hm_eq
  have hR_AC := ac_of_eq_add_integral hT.le (hR_intg_fn.intervalIntegrable_of_Icc hT.le) hR_eq
  have hm_nn : ∀ t ∈ Icc 0 T, 0 ≤ m t := by
    let r : ℝ → ℝ := fun τ ↦ (S τ / Npop) * β τ - ν τ
    have hr_cont : ContinuousOn r (Icc 0 T) :=
      ((hS_cont.div_const Npop).mul hβ_cont.continuousOn).sub hν_cont.continuousOn
    obtain ⟨C_r, hCr_bd⟩ := isCompact_Icc.bddAbove_image hr_cont.norm
    let M_r : ℝ := max C_r 0
    have hMr_nn : 0 ≤ M_r := le_max_right _ _
    have hr_bd : ∀ τ ∈ Icc 0 T, |r τ| ≤ M_r := fun τ hτ ↦ by
      rw [← Real.norm_eq_abs]; exact (hCr_bd ⟨τ, hτ, rfl⟩).trans (le_max_left _ _)
    let P : ℝ → ℝ := fun t ↦ ∫ τ in (0 : ℝ)..t, r τ
    let E : ℝ → ℝ := fun t ↦ Real.exp (-P t)
    have hint : IntervalIntegrable r volume 0 T := hr_cont.intervalIntegrable_of_Icc hT.le
    have hP_lip : ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, |P t₁ - P t₂| ≤ M_r * |t₁ - t₂| := by
      intro t₁ ht₁ t₂ ht₂
      wlog h21 : t₂ ≤ t₁ generalizing t₁ t₂
      · simpa [abs_sub_comm] using this t₂ ht₂ t₁ ht₁ (le_of_not_ge h21)
      have hi2 : IntervalIntegrable r volume 0 t₂ :=
        hint.mono_set (by rw [uIcc_of_le ht₂.1, uIcc_of_le hT.le]; exact Icc_subset_Icc_right ht₂.2)
      have hi12 : IntervalIntegrable r volume t₂ t₁ :=
        hint.mono_set (by rw [uIcc_of_le h21, uIcc_of_le hT.le]; exact Icc_subset_Icc ht₂.1 ht₁.2)
      have hsub : P t₁ - P t₂ = ∫ τ in t₂..t₁, r τ := by
        dsimp only [P]
        linarith [intervalIntegral.integral_add_adjacent_intervals hi2 hi12]
      rw [hsub]
      refine (intervalIntegral.abs_integral_le_integral_abs h21).trans ?_
      have hconst : ∫ τ in t₂..t₁, |r τ| ≤ ∫ _ in t₂..t₁, M_r :=
        intervalIntegral.integral_mono_on h21 hi12.abs intervalIntegrable_const fun τ hτ ↦
          hr_bd τ ⟨ht₂.1.trans hτ.1, hτ.2.trans ht₁.2⟩
      rw [intervalIntegral.integral_const, smul_eq_mul] at hconst
      rw [abs_of_nonneg (sub_nonneg.mpr h21)]
      linarith
    have hP_bd : ∀ t ∈ Icc 0 T, |P t| ≤ M_r * T := fun t ht ↦ by
      have h := hP_lip t ht 0 ⟨le_rfl, hT.le⟩
      have hP0 : P 0 = 0 := by simp [P]
      rw [hP0, sub_zero, sub_zero, abs_of_nonneg ht.1] at h
      exact h.trans (mul_le_mul_of_nonneg_left ht.2 hMr_nn)
    have hE_lip : LipschitzOnWith ⟨Real.exp (M_r * T) * M_r, by positivity⟩ E (uIcc 0 T) := by
      rw [uIcc_of_le hT.le]
      refine LipschitzOnWith.of_dist_le_mul fun t₁ ht₁ t₂ ht₂ ↦ ?_
      have hexp_lip : ∀ x y : ℝ, x ≤ M_r * T → y ≤ M_r * T →
          |Real.exp x - Real.exp y| ≤ Real.exp (M_r * T) * |x - y| := fun x y hx hy ↦ by
        wlog hyx : y ≤ x generalizing x y
        · simpa [abs_sub_comm] using this y x hy hx (le_of_not_ge hyx)
        have h1 : Real.exp x * (1 - (x - y)) ≤ Real.exp y := by
          calc Real.exp x * (1 - (x - y))
              ≤ Real.exp x * Real.exp (-(x - y)) :=
                mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-(x - y))])
                  (Real.exp_pos x).le
            _ = Real.exp y := by rw [← Real.exp_add]; ring_nf
        have hle : Real.exp x - Real.exp y ≤ Real.exp x * (x - y) := by linarith
        rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hyx)),
          abs_of_nonneg (sub_nonneg.mpr hyx)]
        exact hle.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hx) (sub_nonneg.mpr hyx))
      rw [Real.dist_eq, Real.dist_eq]
      change |E t₁ - E t₂| ≤ (Real.exp (M_r * T) * M_r) * |t₁ - t₂|
      refine (hexp_lip (-P t₁) (-P t₂) (by linarith [(abs_le.mp (hP_bd t₁ ht₁)).1])
        (by linarith [(abs_le.mp (hP_bd t₂ ht₂)).1])).trans ?_
      rw [show -P t₁ - -P t₂ = -(P t₁ - P t₂) by ring, abs_neg]
      calc Real.exp (M_r * T) * |P t₁ - P t₂|
          ≤ Real.exp (M_r * T) * (M_r * |t₁ - t₂|) :=
            mul_le_mul_of_nonneg_left (hP_lip t₁ ht₁ t₂ ht₂) (Real.exp_pos _).le
        _ = Real.exp (M_r * T) * M_r * |t₁ - t₂| := by ring
    have hE_AC : AbsolutelyContinuousOnInterval E 0 T := hE_lip.absolutelyContinuousOnInterval
    have hmE_deriv : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), HasDerivAt (fun τ ↦ m τ * E τ) 0 t := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm, ae_restrict_iff' measurableSet_Ioo]
      refine Eventually.of_forall fun t ht ↦ ?_
      have htm : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
      have hder_m : HasDerivAt m (r t * m t) t := by
        have hint_m : IntervalIntegrable (fun τ ↦ ((S τ / Npop) * β τ - ν τ) * m τ) volume 0 t :=
          (hm_intg_fn.mono (by
            rw [uIcc_of_le ht.1.le]; exact Icc_subset_Icc_right ht.2.le)).intervalIntegrable
        have hmeas : StronglyMeasurableAtFilter
            (fun τ ↦ ((S τ / Npop) * β τ - ν τ) * m τ) (𝓝 t) volume :=
          ((hm_intg_fn.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo) t ht
        have hcat : ContinuousAt (fun τ ↦ ((S τ / Npop) * β τ - ν τ) * m τ) t :=
          hm_intg_fn.continuousAt (Icc_mem_nhds ht.1 ht.2)
        exact ((intervalIntegral.integral_hasDerivAt_right hint_m hmeas hcat).const_add
          m₀).congr_of_eventuallyEq (Filter.eventuallyEq_iff_exists_mem.mpr
            ⟨Ioo 0 T, isOpen_Ioo.mem_nhds ht, fun τ hτ ↦ hm_eq τ (Ioo_subset_Icc_self hτ)⟩)
      have hder_P : HasDerivAt P (r t) t := by
        have hint_r : IntervalIntegrable r volume 0 t :=
          (hr_cont.mono (by
            rw [uIcc_of_le ht.1.le]; exact Icc_subset_Icc_right ht.2.le)).intervalIntegrable
        have hmeas : StronglyMeasurableAtFilter r (𝓝 t) volume :=
          ((hr_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo) t ht
        have hcat : ContinuousAt r t := hr_cont.continuousAt (Icc_mem_nhds ht.1 ht.2)
        exact intervalIntegral.integral_hasDerivAt_right hint_r hmeas hcat
      have hder_E : HasDerivAt E (-r t * E t) t := by
        convert (hder_P.neg).exp using 1
        dsimp only [E, Pi.neg_apply]; ring
      convert hder_m.fun_mul hder_E using 1
      ring
    have hcons := ac_const_of_ae_hasDerivAt_zero hT ((hm_AC.mul hE_AC).congr fun _ _ ↦ rfl)
      hmE_deriv
    intro t ht
    have h0 : m 0 = m₀ := by simpa using hm_eq 0 ⟨le_rfl, hT.le⟩
    have hE0 : E 0 = 1 := by simp [E, P]
    have hmt : m t * E t = m₀ := by simpa [h0, hE0] using hcons t ht
    have hm_eq_exp : m t = m₀ * Real.exp (P t) := by
      calc m t = (m t * E t) * Real.exp (P t) := by
            dsimp only [E]; rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        _ = m₀ * Real.exp (P t) := by rw [hmt]
    rw [hm_eq_exp]
    exact mul_nonneg hm₀ (Real.exp_pos _).le
  have hm0 : m 0 = m₀ := by simpa using hm_eq 0 ⟨le_rfl, hT.le⟩
  have hI0 : I 0 = ENNReal.ofReal m₀ • Measure.dirac 0 := by
    dsimp [I]
    have hm0_nn : 0 ≤ m₀ / 2 := by linarith
    rw [hm0, neg_zero, map_zero, ← add_smul, ← ENNReal.ofReal_add hm0_nn hm0_nn]
    ring_nf
  have hmass : ∀ t ∈ Icc 0 T, (I t).real univ = m t := fun t ht ↦ by
    have hnn := hm_nn t ht
    simp only [I, Measure.real, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by linarith)]
    ring
  have hS_int : ∀ τ ∈ Icc 0 T,
      -(S τ / Npop) * ∫ y, β (euc1ToReal y) ∂(I τ) = -(S τ / Npop) * β τ * m τ := fun τ hτ ↦ by
    have hpos : 0 ≤ m τ / 2 := by linarith [hm_nn τ hτ]
    dsimp only [I]
    rw [integral_split_dirac_of_cont hpos hpos (φ := fun y ↦ β (euc1ToReal y))]
    simp only [LinearIsometryEquiv.apply_symm_apply, hβ_even]
    ring
  have hR_int : ∀ τ ∈ Icc 0 T, ∫ y, ν (euc1ToReal y) ∂(I τ) = ν τ * m τ := fun τ hτ ↦ by
    have hpos : 0 ≤ m τ / 2 := by linarith [hm_nn τ hτ]
    dsimp only [I]
    rw [integral_split_dirac_of_cont hpos hpos (φ := fun y ↦ ν (euc1ToReal y))]
    simp only [LinearIsometryEquiv.apply_symm_apply, hν_even]
    ring
  have hS_eq' : ∀ t ∈ Icc 0 T,
      S t = S₀ + ∫ τ in (0 : ℝ)..t, -(S τ / Npop) * ∫ y, β (euc1ToReal y) ∂(I τ) := fun t ht ↦ by
    rw [hS_eq t ht]; congr 1
    exact intervalIntegral.integral_congr fun τ hτ ↦ by
      rw [uIcc_of_le ht.1] at hτ; exact (hS_int τ ⟨hτ.1, hτ.2.trans ht.2⟩).symm
  have hR_eq' : ∀ t ∈ Icc 0 T, R t = R₀ + ∫ τ in (0 : ℝ)..t, ∫ y, ν (euc1ToReal y) ∂(I τ) :=
    fun t ht ↦ by
      rw [hR_eq t ht]; congr 1
      exact intervalIntegral.integral_congr fun τ hτ ↦ by
        rw [uIcc_of_le ht.1] at hτ; exact (hR_int τ ⟨hτ.1, hτ.2.trans ht.2⟩).symm
  obtain ⟨Cm, hCm⟩ := hm_AC.exists_bound
  rw [uIcc_of_le hT.le] at hCm
  have hC : ∃ C > (0 : ℝ), ∀ t ∈ Icc 0 T,
      IsCompactFiniteMeasure (I t) ∧ (I t).real univ ≤ C := by
    refine ⟨max Cm 1, by positivity, fun t ht ↦ ?_⟩
    refine ⟨isCompactFiniteMeasure_add
      (isCompactFiniteMeasure_smul (isCompactFiniteMeasure_dirac _) ENNReal.ofReal_ne_top)
      (isCompactFiniteMeasure_smul (isCompactFiniteMeasure_dirac _) ENNReal.ofReal_ne_top), ?_⟩
    rw [hmass t ht]
    have hbd := hCm t ht; rw [Real.norm_eq_abs] at hbd
    exact (le_abs_self (m t)).trans (hbd.trans (le_max_left _ _))
  refine ⟨hI0, hmass, isViralModelSolution_iff.mpr ⟨hS_AC, hS_eq', hR_AC, hR_eq', rfl, hC, ?_⟩⟩
  intro f hf _
  let eL : ℝ →L[ℝ] Euc 1 := euc1ToReal.symm.toLinearIsometry.toContinuousLinearMap
  let f₁ : ℝ → ℝ := fun x ↦ f (eL x)
  have hf₁_cd : ContDiff ℝ (⊤ : ℕ∞) f₁ := hf.comp (eL.contDiff : ContDiff ℝ (⊤ : ℕ∞) eL)
  have hf₁_diff : ∀ x : ℝ, HasDerivAt f₁ (fderiv ℝ f (euc1ToReal.symm x) (euc1ToReal.symm 1)) x :=
    fun x ↦ by
      have hfd := ((hf.differentiable (by simp)).differentiableAt (x := eL x)).hasFDerivAt
      have hd_eL : HasDerivAt (⇑eL) (eL (1 : ℝ)) x := eL.hasFDerivAt.hasDerivAt
      change HasDerivAt (fun τ ↦ f (eL τ)) (fderiv ℝ f (euc1ToReal.symm x) (euc1ToReal.symm 1)) x
      exact hfd.comp_hasDerivAt x hd_eL
  have hI_int : ∀ t ∈ Icc 0 T, ∫ y, f y ∂(I t) = (m t / 2) * (f₁ (-t) + f₁ t) := fun t ht ↦ by
    have hpos : 0 ≤ m t / 2 := by linarith [hm_nn t ht]
    dsimp only [I]
    rw [integral_split_dirac_of_cont hpos hpos (φ := f)]
    change (m t / 2) * f₁ (-t) + (m t / 2) * f₁ t = (m t / 2) * (f₁ (-t) + f₁ t)
    ring
  have hsrc_int : ∀ t ∈ Icc 0 T,
      ∫ y, f y * ((S t / Npop) * β (euc1ToReal y) - ν (euc1ToReal y)) ∂(I t) =
        (((S t / Npop) * β t - ν t) * (m t / 2)) * (f₁ (-t) + f₁ t) := fun t ht ↦ by
    have hpos : 0 ≤ m t / 2 := by linarith [hm_nn t ht]
    dsimp only [I]
    rw [integral_split_dirac_of_cont hpos hpos]
    simp only [LinearIsometryEquiv.apply_symm_apply, hβ_even, hν_even]
    change (m t / 2) * (f₁ (-t) * ((S t / Npop) * β t - ν t)) +
        (m t / 2) * (f₁ t * ((S t / Npop) * β t - ν t)) =
      (((S t / Npop) * β t - ν t) * (m t / 2)) * (f₁ (-t) + f₁ t)
    ring
  have hV_eq : ∀ t ∈ Icc 0 T,
      liftPVF1D barycenterPVF (I t) =
        ENNReal.ofReal (m t / 2) • Measure.dirac (euc1ToReal.symm (-t), euc1ToReal.symm (-1)) +
        ENNReal.ofReal (m t / 2) • Measure.dirac (euc1ToReal.symm t, euc1ToReal.symm 1) :=
    fun t ht ↦ by
      by_cases hm_zero : m t = 0
      · have hIt : I t = 0 := by simp [I, hm_zero]
        simp [hm_zero, hIt, liftPVF1D_def, barycenterPVF_def]
      · have hm_pos : 0 < m t := lt_of_le_of_ne (hm_nn t ht) (Ne.symm hm_zero)
        have hm1 := isCompactFiniteMeasure_smul
          (isCompactFiniteMeasure_dirac (euc1ToReal.symm (-t)))
          (ENNReal.ofReal_ne_top (r := m t / 2))
        have hm2 := isCompactFiniteMeasure_smul
          (isCompactFiniteMeasure_dirac (euc1ToReal.symm t)) (ENNReal.ofReal_ne_top (r := m t / 2))
        have := hm1.isFiniteMeasure; have := hm2.isFiniteMeasure
        have hmap_I : (I t).map euc1ToReal =
            ENNReal.ofReal (m t / 2) • Measure.dirac (-t) +
            ENNReal.ofReal (m t / 2) • Measure.dirac t := by
          dsimp only [I]
          rw [Measure.map_add _ _ euc1ToReal.continuous.measurable,
            Measure.map_smul _ euc1ToReal.continuous.measurable.aemeasurable,
            Measure.map_smul _ euc1ToReal.continuous.measurable.aemeasurable,
            Measure.map_dirac' euc1ToReal.continuous.measurable,
            Measure.map_dirac' euc1ToReal.continuous.measurable,
            LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
        have hV1 := isCompactFiniteMeasure_smul (isCompactFiniteMeasure_dirac (-t, (-1 : ℝ)))
          (ENNReal.ofReal_ne_top (r := m t / 2))
        have hV2 := isCompactFiniteMeasure_smul (isCompactFiniteMeasure_dirac (t, (1 : ℝ)))
          (ENNReal.ofReal_ne_top (r := m t / 2))
        have := hV1.isFiniteMeasure; have := hV2.isFiniteMeasure
        have hprod : Measurable (Prod.map (⇑euc1ToReal.symm) (⇑euc1ToReal.symm)) := by fun_prop
        rw [liftPVF1D_def, hmap_I, barycenterPVF_split_symm ht.1 hm_pos,
          Measure.map_add _ _ hprod, Measure.map_smul _ hprod.aemeasurable,
          Measure.map_smul _ hprod.aemeasurable, Measure.map_dirac' hprod, Measure.map_dirac' hprod]
        rfl
  have hV_int : ∀ t ∈ Icc 0 T,
      Integrable (fun p : TangentEuc 1 ↦ fderiv ℝ f p.1 p.2) (liftPVF1D barycenterPVF (I t)) ∧
      ∫ p, fderiv ℝ f p.1 p.2 ∂(liftPVF1D barycenterPVF (I t)) =
        (m t / 2) * (-fderiv ℝ f (euc1ToReal.symm (-t)) (euc1ToReal.symm 1) +
          fderiv ℝ f (euc1ToReal.symm t) (euc1ToReal.symm 1)) := fun t ht ↦ by
    rw [hV_eq t ht]
    have hpos : 0 ≤ m t / 2 := by linarith [hm_nn t ht]
    have hi : ∀ q, Integrable (fun p : TangentEuc 1 ↦ fderiv ℝ f p.1 p.2) (Measure.dirac q) :=
      fun _ ↦ integrable_dirac (by simp)
    refine ⟨((hi _).smul_measure ENNReal.ofReal_ne_top).add_measure
        ((hi _).smul_measure ENNReal.ofReal_ne_top), ?_⟩
    rw [integral_add_measure ((hi _).smul_measure ENNReal.ofReal_ne_top)
        ((hi _).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      ENNReal.toReal_ofReal hpos, smul_eq_mul, smul_eq_mul,
      show euc1ToReal.symm (-1 : ℝ) = -euc1ToReal.symm (1 : ℝ) from map_neg _ _, map_neg]
    ring
  have hsrc_cont : ContinuousOn
      (fun t ↦ (((S t / Npop) * β t - ν t) * (m t / 2)) * (f₁ (-t) + f₁ t)) (Icc 0 T) :=
    (((hS_cont.div_const Npop).mul hβ_cont.continuousOn).sub hν_cont.continuousOn).mul
      (hm_cont.div_const 2) |>.mul ((hf₁_cd.continuous.comp continuous_neg).continuousOn.add
        hf₁_cd.continuous.continuousOn)
  have hAC_I : AbsolutelyContinuousOnInterval (fun t ↦ ∫ y, f y ∂(I t)) 0 T := by
    have hf₁_AC : AbsolutelyContinuousOnInterval (fun t ↦ f₁ (-t) + f₁ t) 0 T :=
      ((hf₁_cd.comp contDiff_neg).add hf₁_cd).of_le (by simp) |>.contDiffOn
          |>.absolutelyContinuousOnInterval
    exact ((hm_AC.const_mul (1 / 2)).mul hf₁_AC).congr fun t ht ↦ by
      rw [uIcc_of_le hT.le] at ht
      change (1 / 2 * m t) * (f₁ (-t) + f₁ t) = ∫ y, f y ∂(I t)
      rw [hI_int t ht]
      ring
  refine ⟨?_, ?_, hAC_I, ?_⟩
  · rw [ae_restrict_iff' measurableSet_Icc]
    exact Eventually.of_forall fun t ht ↦ (hV_int t ht).1
  · exact hsrc_cont.integrableOn_Icc.congr_fun
      (fun t ht ↦ (hsrc_int t ht).symm) measurableSet_Icc
  · rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm, ae_restrict_iff' measurableSet_Ioo]
    refine Eventually.of_forall fun t ht ↦ ?_
    have htm : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
    have hderiv_m : HasDerivAt m (((S t / Npop) * β t - ν t) * m t) t := by
      have hint_m : IntervalIntegrable (fun τ ↦ ((S τ / Npop) * β τ - ν τ) * m τ) volume 0 t :=
        (hm_intg_fn.mono (by
          rw [uIcc_of_le ht.1.le]; exact Icc_subset_Icc_right ht.2.le)).intervalIntegrable
      have hmeas : StronglyMeasurableAtFilter
          (fun τ ↦ ((S τ / Npop) * β τ - ν τ) * m τ) (𝓝 t) volume :=
        ((hm_intg_fn.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo) t ht
      have hcat : ContinuousAt (fun τ ↦ ((S τ / Npop) * β τ - ν τ) * m τ) t :=
        hm_intg_fn.continuousAt (Icc_mem_nhds ht.1 ht.2)
      exact ((intervalIntegral.integral_hasDerivAt_right hint_m hmeas hcat).const_add
        m₀).congr_of_eventuallyEq (Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨Ioo 0 T, isOpen_Ioo.mem_nhds ht, fun τ hτ ↦ hm_eq τ (Ioo_subset_Icc_self hτ)⟩)
    have hderiv_sum : HasDerivAt (fun τ ↦ f₁ (-τ) + f₁ τ)
        (-fderiv ℝ f (euc1ToReal.symm (-t)) (euc1ToReal.symm 1) +
          fderiv ℝ f (euc1ToReal.symm t) (euc1ToReal.symm 1)) t := by
      have hneg : HasDerivAt (fun τ ↦ f₁ (-τ))
          (-fderiv ℝ f (euc1ToReal.symm (-t)) (euc1ToReal.symm 1)) t := by
        simpa [Function.comp_def] using (hf₁_diff (-t)).comp t (hasDerivAt_neg t)
      exact hneg.fun_add (hf₁_diff t)
    have hgoal_eq :
        (((S t / Npop) * β t - ν t) * m t / 2) * (f₁ (-t) + f₁ t) +
          (m t / 2) * (-fderiv ℝ f (euc1ToReal.symm (-t)) (euc1ToReal.symm 1) +
            fderiv ℝ f (euc1ToReal.symm t) (euc1ToReal.symm 1)) =
        ∫ p, fderiv ℝ f p.1 p.2 ∂(liftPVF1D barycenterPVF (I t)) +
          ∫ y, f y * ((S t / Npop) * β (euc1ToReal y) - ν (euc1ToReal y)) ∂(I t) := by
      rw [(hV_int t htm).2, hsrc_int t htm]; ring
    rw [← hgoal_eq]
    have hprod_der : HasDerivAt (fun τ ↦ (m τ / 2) * (f₁ (-τ) + f₁ τ))
        ((((S t / Npop) * β t - ν t) * m t / 2) * (f₁ (-t) + f₁ t) +
          (m t / 2) * (-fderiv ℝ f (euc1ToReal.symm (-t)) (euc1ToReal.symm 1) +
            fderiv ℝ f (euc1ToReal.symm t) (euc1ToReal.symm 1))) t :=
      (hderiv_m.div_const 2).fun_mul hderiv_sum
    exact hprod_der.congr_of_eventuallyEq (Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Ioo 0 T, isOpen_Ioo.mem_nhds ht, fun τ hτ ↦ hI_int τ (Ioo_subset_Icc_self hτ)⟩)

end

end

end Papers.arxiv_2203_14515

