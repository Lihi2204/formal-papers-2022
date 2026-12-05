module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonid Berezansky, Elena Braverman,
   "Exponential stability for a system of second and first order delay differential equations",
   arXiv:2206.05792, https://arxiv.org/abs/2206.05792, DOI:
   https://doi.org/10.1016/j.aml.2022.108127. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_05792.Defs

import Papers.arxiv_2206_05792.WellPosedness
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Closed-Graph and Step-Average Velocity Bounds (`arXiv:2206.05792`)

Lipschitz/Grönwall helper bounds, closed-graph `L^∞[t₀, ∞) → C_b[t₀, ∞)` boundedness
(`bp_bounded_of_t₀`), and the elementary step-average velocity bound (`bp_xu_vel_bound`) used
in the proof of Lemma 1.1 (`\label{lemma2.2}`, `main.tex:216–225`).

## Main declarations & source correspondence
* `sysLipConstBP`, `gronwallFactorBP`, `gronwall_zero_sol_bound`: system Lipschitz bound and
  homogeneous Grönwall growth factor.
* `ae_abs_le_essSupOn_Ici_sub`, `aestronglyMeasurable_Ici_sub`: restriction lemmas for `L^∞`
  coefficients on `[t₀, ∞)`.
* `bp_bounded_of_t₀`, `bp_xu_vel_bound`: uniform operator-norm bounds on `(x, u, \dot{x})` for
  zero-initial-data solutions under `L^∞[t₀, ∞)` forcing (`main.tex:216–225`).
-/

public section

namespace Papers.arxiv_2206_05792

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction

/-! ### 1. Lipschitz, Grönwall, and `L^∞` Restriction Bounds -/

section SharedBounds

/-- Uniform `L^∞` Lipschitz bound on `[0, ∞)` for the coupled delay differential system. -/
noncomputable def sysLipConstBP (eq : CoupledDelayEq) : ℝ :=
  1 + essSupOn (Ici 0) eq.a₁ + essSupOn (Ici 0) eq.a₂ + essSupOn (Ici 0) eq.a₃ +
    essSupOn (Ici 0) eq.b₁ + essSupOn (Ici 0) eq.b₂

/-- Definitional unfolding of `sysLipConstBP`. -/
theorem sysLipConstBP_def (eq : CoupledDelayEq) :
    sysLipConstBP eq =
      1 + essSupOn (Ici 0) eq.a₁ + essSupOn (Ici 0) eq.a₂ + essSupOn (Ici 0) eq.a₃ +
        essSupOn (Ici 0) eq.b₁ + essSupOn (Ici 0) eq.b₂ := by rfl

/-- `sysLipConstBP eq` is always nonnegative. -/
theorem sysLipConstBP_nonneg (eq : CoupledDelayEq) : 0 ≤ sysLipConstBP eq := by
  rw [sysLipConstBP_def]
  linarith [essSupOn_nonneg (Ici 0) eq.a₁, essSupOn_nonneg (Ici 0) eq.a₂,
    essSupOn_nonneg (Ici 0) eq.a₃, essSupOn_nonneg (Ici 0) eq.b₁,
    essSupOn_nonneg (Ici 0) eq.b₂]

/-- Grönwall growth factor over a time interval of length `len`. -/
noncomputable def gronwallFactorBP (eq : CoupledDelayEq) (len : ℝ) : ℝ :=
  (1 + sysLipConstBP eq * len) * Real.exp (sysLipConstBP eq * len)

/-- Definitional unfolding of `gronwallFactorBP`. -/
theorem gronwallFactorBP_def (eq : CoupledDelayEq) (len : ℝ) :
    gronwallFactorBP eq len =
      (1 + sysLipConstBP eq * len) * Real.exp (sysLipConstBP eq * len) := by rfl

/-- `gronwallFactorBP eq len` is nonnegative whenever `0 ≤ len`. -/
theorem gronwallFactorBP_nonneg (eq : CoupledDelayEq) {len : ℝ} (hlen : 0 ≤ len) :
    0 ≤ gronwallFactorBP eq len := by
  rw [gronwallFactorBP_def]
  exact mul_nonneg (by nlinarith [sysLipConstBP_nonneg eq]) (Real.exp_nonneg _)

/-- `gronwallFactorBP eq len` is at least `1` whenever `0 ≤ len`. -/
theorem gronwallFactorBP_ge_one (eq : CoupledDelayEq) {len : ℝ} (hlen : 0 ≤ len) :
    1 ≤ gronwallFactorBP eq len := by
  have hL := sysLipConstBP_nonneg eq
  have h1 : 1 ≤ Real.exp (sysLipConstBP eq * len) := Real.one_le_exp (mul_nonneg hL hlen)
  have h2 : 1 ≤ 1 + sysLipConstBP eq * len := by nlinarith
  rw [gronwallFactorBP_def]
  nlinarith

/-- Monotonicity of `gronwallFactorBP eq` on `[0, ∞)`. -/
theorem gronwallFactorBP_mono (eq : CoupledDelayEq) {len₁ len₂ : ℝ}
    (hlen₁ : 0 ≤ len₁) (hle : len₁ ≤ len₂) :
    gronwallFactorBP eq len₁ ≤ gronwallFactorBP eq len₂ := by
  have hL := sysLipConstBP_nonneg eq
  rw [gronwallFactorBP_def, gronwallFactorBP_def]
  exact mul_le_mul (by gcongr)
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle hL))
    (Real.exp_nonneg _) (by nlinarith)

/-- Homogeneous Grönwall estimate for `(x, vel φ₂ t₁ x, u)` on `[t₁, b]`. -/
theorem gronwall_zero_sol_bound {eq : CoupledDelayEq} (heq : eq.IsAdmissible)
    {t₁ b : ℝ} (ht₁ : 0 ≤ t₁) (hb : t₁ ≤ b) {φ₁ φ₂ ψ x u : ℝ → ℝ}
    (hinit : IsAdmissibleInitial t₁ eq.maxDelay φ₁ φ₂ ψ)
    (hsol : IsCoupledDelaySol eq t₁ φ₁ φ₂ ψ 0 0 x u) :
    ∀ s ∈ Icc t₁ b, |x s| + |vel φ₂ t₁ x s| + |u s| ≤
      gronwallFactorBP eq (b - t₁) * initSupNorm t₁ eq.maxDelay φ₁ φ₂ ψ := fun s hs ↦ by
  have hgr := norm_sub_le_gronwall heq ht₁ hb hinit (isAdmissibleInitial_zero t₁ eq.maxDelay)
    (isAdmissibleForcing_zero t₁) (isAdmissibleForcing_zero t₁) hsol
    (isCoupledDelaySol_zero eq t₁) s hs
  simp only [sub_zero, vel_zero, Pi.zero_apply, abs_zero, add_zero,
    intervalIntegral.integral_zero] at hgr
  have hexp : Real.exp (sysLipConstBP eq * (s - t₁)) ≤
      Real.exp (sysLipConstBP eq * (b - t₁)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hs.2]) (sysLipConstBP_nonneg eq))
  have hgr' : |x s| + |vel φ₂ t₁ x s| + |u s| ≤ (1 + sysLipConstBP eq * (b - t₁)) *
      initSupNorm t₁ eq.maxDelay φ₁ φ₂ ψ * Real.exp (sysLipConstBP eq * (s - t₁)) := by
    simpa [sysLipConstBP] using hgr
  refine hgr'.trans ((mul_le_mul_of_nonneg_left hexp (mul_nonneg
    (by nlinarith [sysLipConstBP_nonneg eq, sub_nonneg.mpr hb])
    (initSupNorm_nonneg t₁ eq.maxDelay φ₁ φ₂ ψ))).trans_eq
    (by rw [gronwallFactorBP_def]; ring))

private lemma memLp_top_intervalIntegrable {t₀ b : ℝ} (hb : t₀ ≤ b) {f : ℝ → ℝ}
    (hf : MemLp f ∞ (volume.restrict (Ici t₀))) : IntervalIntegrable f volume t₀ b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hb]
  have _ : IsFiniteMeasure (volume.restrict (Icc t₀ b)) := ⟨by simp⟩
  exact memLp_one_iff_integrable.mp
    ((hf.mono_measure (Measure.restrict_mono (fun _ (hs : _ ∈ Icc t₀ b) ↦ hs.1)
      le_rfl)).mono_exponent le_top)

/-- Pointwise a.e. bound on `[t₀, ∞)` for a function in `L^∞[0, ∞)` when `0 ≤ t₀`. -/
theorem ae_abs_le_essSupOn_Ici_sub {f : ℝ → ℝ} {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hf : MemLp f ∞ (volume.restrict (Ici 0))) :
    ∀ᵐ s ∂volume.restrict (Ici t₀), |f s| ≤ essSupOn (Ici 0) f :=
  (ae_abs_le_essSupOn_of_memLp hf).filter_mono
    (ae_mono (Measure.restrict_mono (Ici_subset_Ici.mpr ht₀) le_rfl))

/-- Restriction of a.e. strong measurability from `[0, ∞)` to `[t₀, ∞)` for `0 ≤ t₀`. -/
theorem aestronglyMeasurable_Ici_sub {f : ℝ → ℝ} {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hf : MemLp f ∞ (volume.restrict (Ici 0))) :
    AEStronglyMeasurable f (volume.restrict (Ici t₀)) :=
  hf.aestronglyMeasurable.mono_measure (Measure.restrict_mono (Ici_subset_Ici.mpr ht₀) le_rfl)

private lemma abs_rhs₁_le (a₁ v a₂ x a₃ u f : ℝ) :
    |-a₁ * v - a₂ * x - a₃ * u + f| ≤ |a₁| * |v| + |a₂| * |x| + |a₃| * |u| + |f| := by
  have h1 := abs_add_le (-a₁ * v - a₂ * x - a₃ * u) f
  have h2 := abs_sub (-a₁ * v - a₂ * x) (a₃ * u); have h3 := abs_sub (-a₁ * v) (a₂ * x)
  simp only [abs_neg, abs_mul] at h1 h2 h3 ⊢; linarith

end SharedBounds

/-! ### 2. Closed Graph Boundedness at `t₀` -/

section ClosedGraphBound

private abbrev bpDomain (t₀ : ℝ) : Type :=
  Lp ℝ ∞ (volume.restrict (Ici t₀)) × Lp ℝ ∞ (volume.restrict (Ici t₀))

private abbrev bpCodomain (t₀ : ℝ) : Type := (Ici t₀ →ᵇ ℝ) × (Ici t₀ →ᵇ ℝ)

private lemma bpForcing_isAdmissible {t₀ : ℝ} (p : bpDomain t₀) :
    IsAdmissibleForcing t₀ (p.1 : ℝ → ℝ) (p.2 : ℝ → ℝ) :=
  (isAdmissibleForcing_iff t₀ (p.1 : ℝ → ℝ) (p.2 : ℝ → ℝ)).mpr ⟨Lp.memLp p.1, Lp.memLp p.2⟩

private noncomputable def bpSol {eq : CoupledDelayEq} {t₀ : ℝ} (heq : eq.IsAdmissible)
    (ht₀ : 0 ≤ t₀) (p : bpDomain t₀) : (ℝ → ℝ) × (ℝ → ℝ) :=
  coupledSol heq ht₀ (isAdmissibleInitial_zero t₀ eq.maxDelay) (bpForcing_isAdmissible p)

private lemma isCoupledDelaySol_bpSol {eq : CoupledDelayEq} {t₀ : ℝ} (heq : eq.IsAdmissible)
    (ht₀ : 0 ≤ t₀) (p : bpDomain t₀) : IsCoupledDelaySol eq t₀ 0 0 0 (p.1 : ℝ → ℝ)
      (p.2 : ℝ → ℝ) (bpSol heq ht₀ p).1 (bpSol heq ht₀ p).2 :=
  isCoupledDelaySol_coupledSol heq ht₀ _ _

private lemma bpSol_add {eq : CoupledDelayEq} {t₀ : ℝ} (heq : eq.IsAdmissible)
    (ht₀ : 0 ≤ t₀) (p q : bpDomain t₀) :
    (bpSol heq ht₀ (p + q)).1 = (bpSol heq ht₀ p).1 + (bpSol heq ht₀ q).1 ∧
    (bpSol heq ht₀ (p + q)).2 = (bpSol heq ht₀ p).2 + (bpSol heq ht₀ q).2 := by
  have hsum := ((isCoupledDelaySol_bpSol heq ht₀ p).add
    (isCoupledDelaySol_bpSol heq ht₀ q)).congr_forcing
    (Lp.coeFn_add p.1 q.1).symm (Lp.coeFn_add p.2 q.2).symm
  simp only [add_zero] at hsum
  exact eq_of_isCoupledDelaySol heq ht₀ (isAdmissibleInitial_zero t₀ eq.maxDelay)
    (bpForcing_isAdmissible (p + q)) (isCoupledDelaySol_bpSol heq ht₀ (p + q)) hsum

private lemma bpSol_smul {eq : CoupledDelayEq} {t₀ : ℝ} (heq : eq.IsAdmissible)
    (ht₀ : 0 ≤ t₀) (c : ℝ) (p : bpDomain t₀) :
    (bpSol heq ht₀ (c • p)).1 = c • (bpSol heq ht₀ p).1 ∧
    (bpSol heq ht₀ (c • p)).2 = c • (bpSol heq ht₀ p).2 := by
  have hsm := ((isCoupledDelaySol_bpSol heq ht₀ p).smul c).congr_forcing
    (Lp.coeFn_smul c p.1).symm (Lp.coeFn_smul c p.2).symm
  simp only [smul_zero] at hsm
  exact eq_of_isCoupledDelaySol heq ht₀ (isAdmissibleInitial_zero t₀ eq.maxDelay)
    (bpForcing_isAdmissible (c • p)) (isCoupledDelaySol_bpSol heq ht₀ (c • p)) hsm

private noncomputable def bpLinMap {eq : CoupledDelayEq} {t₀ : ℝ} (heq : eq.IsAdmissible)
    (ht₀ : 0 ≤ t₀)
    (hbp : ∀ f₁ f₂ : ℝ → ℝ, IsAdmissibleForcing t₀ f₁ f₂ →
      ∀ x u : ℝ → ℝ, IsCoupledDelaySol eq t₀ 0 0 0 f₁ f₂ x u →
      (∃ C₁ : ℝ, ∀ t ≥ t₀, |x t| ≤ C₁) ∧ (∃ C₂ : ℝ, ∀ t ≥ t₀, |u t| ≤ C₂)) :
    bpDomain t₀ →ₗ[ℝ] bpCodomain t₀ where
  toFun p :=
    let sol := bpSol heq ht₀ p; let hsol := isCoupledDelaySol_bpSol heq ht₀ p
    let hbdd := hbp (p.1 : ℝ → ℝ) (p.2 : ℝ → ℝ) (bpForcing_isAdmissible p) sol.1 sol.2 hsol
    (BoundedContinuousFunction.ofNormedAddCommGroup (fun t : Ici t₀ ↦ sol.1 t)
        (continuousOn_iff_continuous_domRestrict.mp hsol.continuousOn_x)
        hbdd.1.choose (fun t ↦ by simpa [Real.norm_eq_abs] using hbdd.1.choose_spec t t.2),
     BoundedContinuousFunction.ofNormedAddCommGroup (fun t : Ici t₀ ↦ sol.2 t)
        (continuousOn_iff_continuous_domRestrict.mp hsol.continuousOn_u)
        hbdd.2.choose (fun t ↦ by simpa [Real.norm_eq_abs] using hbdd.2.choose_spec t t.2))
  map_add' p q := by
    obtain ⟨h1, h2⟩ := bpSol_add heq ht₀ p q
    exact Prod.ext (BoundedContinuousFunction.ext fun t ↦ congrFun h1 t.1)
      (BoundedContinuousFunction.ext fun t ↦ congrFun h2 t.1)
  map_smul' c p := by
    obtain ⟨h1, h2⟩ := bpSol_smul heq ht₀ c p
    exact Prod.ext (BoundedContinuousFunction.ext fun t ↦ congrFun h1 t.1)
      (BoundedContinuousFunction.ext fun t ↦ congrFun h2 t.1)

private lemma intervalIntegrable_abs_lp_sub {t₀ b : ℝ} (hb : t₀ ≤ b)
    (f g : Lp ℝ ∞ (volume.restrict (Ici t₀))) :
    IntervalIntegrable (fun s ↦ |(f : ℝ → ℝ) s - (g : ℝ → ℝ) s|) volume t₀ b :=
  memLp_top_intervalIntegrable hb
    (by simpa only [Real.norm_eq_abs, Pi.sub_apply] using ((Lp.memLp f).sub (Lp.memLp g)).norm)

private lemma integral_lp_sub_le {t₀ b : ℝ} (hb : t₀ ≤ b)
    (f g : Lp ℝ ∞ (volume.restrict (Ici t₀))) :
    ∫ s in t₀..b, |(f : ℝ → ℝ) s - (g : ℝ → ℝ) s| ≤ (b - t₀) * ‖f - g‖ := by
  have hae : ∀ᵐ s ∂volume.restrict (Ici t₀), |(f : ℝ → ℝ) s - (g : ℝ → ℝ) s| ≤ ‖f - g‖ := by
    filter_upwards [Lp.coeFn_sub f g, ae_abs_le_essSupOn_of_memLp (Lp.memLp (f - g))] with
      s hs_sub hle
    rw [← Pi.sub_apply, ← hs_sub]; exact hle.trans_eq (by rw [essSupOn_def, Lp.norm_def])
  have hae_icc : (fun s ↦ |(f : ℝ → ℝ) s - (g : ℝ → ℝ) s|) ≤ᵐ[volume.restrict (Icc t₀ b)]
      fun _ ↦ ‖f - g‖ :=
    hae.filter_mono (ae_mono (Measure.restrict_mono (fun _ (hs : _ ∈ Icc t₀ b) ↦ hs.1) le_rfl))
  exact (intervalIntegral.integral_mono_ae_restrict hb (intervalIntegrable_abs_lp_sub hb f g)
    intervalIntegrable_const hae_icc).trans_eq
    (by rw [intervalIntegral.integral_const, smul_eq_mul])

private lemma bpLinMap_seqClosed {eq : CoupledDelayEq} {t₀ : ℝ} (heq : eq.IsAdmissible)
    (ht₀ : 0 ≤ t₀)
    (hbp : ∀ f₁ f₂ : ℝ → ℝ, IsAdmissibleForcing t₀ f₁ f₂ →
      ∀ x u : ℝ → ℝ, IsCoupledDelaySol eq t₀ 0 0 0 f₁ f₂ x u →
      (∃ C₁ : ℝ, ∀ t ≥ t₀, |x t| ≤ C₁) ∧ (∃ C₂ : ℝ, ∀ t ≥ t₀, |u t| ≤ C₂)) :
    ∀ (s : ℕ → bpDomain t₀) (p : bpDomain t₀) (y : bpCodomain t₀),
      Tendsto s atTop (𝓝 p) → Tendsto (bpLinMap heq ht₀ hbp ∘ s) atTop (𝓝 y) →
      y = bpLinMap heq ht₀ hbp p := by
  intro s p y hs hy; let T := bpLinMap heq ht₀ hbp
  have hext : ∀ t : Ici t₀, y.1 t = (T p).1 t ∧ y.2 t = (T p).2 t := fun t ↦ by
    let C : ℝ := ((t : ℝ) - t₀) * Real.exp (sysLipConstBP eq * ((t : ℝ) - t₀))
    have hbound : ∀ n : ℕ, |(T (s n)).1 t - (T p).1 t| + |(T (s n)).2 t - (T p).2 t| ≤
        C * (‖(s n).1 - p.1‖ + ‖(s n).2 - p.2‖) := fun n ↦ by
      have hgr := norm_sub_le_gronwall heq ht₀ t.2
        (isAdmissibleInitial_zero t₀ eq.maxDelay) (isAdmissibleInitial_zero t₀ eq.maxDelay)
        (bpForcing_isAdmissible (s n)) (bpForcing_isAdmissible p)
        (isCoupledDelaySol_bpSol heq ht₀ (s n)) (isCoupledDelaySol_bpSol heq ht₀ p)
        (t : ℝ) ⟨t.2, le_rfl⟩
      simp only [sub_self, initSupNorm_zero, mul_zero, zero_add] at hgr
      rw [intervalIntegral.integral_add (intervalIntegrable_abs_lp_sub t.2 (s n).1 p.1)
        (intervalIntegrable_abs_lp_sub t.2 (s n).2 p.2)] at hgr
      have hC_eq : C * (‖(s n).1 - p.1‖ + ‖(s n).2 - p.2‖) = (((t : ℝ) - t₀) *
          ‖(s n).1 - p.1‖ + ((t : ℝ) - t₀) * ‖(s n).2 - p.2‖) *
            Real.exp (sysLipConstBP eq * ((t : ℝ) - t₀)) := by dsimp [C]; ring
      change |(bpSol heq ht₀ (s n)).1 t - (bpSol heq ht₀ p).1 t| +
          |(bpSol heq ht₀ (s n)).2 t - (bpSol heq ht₀ p).2 t| ≤ _
      rw [hC_eq]
      have hgr' := hgr.trans (mul_le_mul_of_nonneg_right
        (add_le_add (integral_lp_sub_le t.2 (s n).1 p.1) (integral_lp_sub_le t.2 (s n).2 p.2))
        (Real.exp_nonneg _))
      dsimp [sysLipConstBP] at hgr' ⊢
      linarith [abs_nonneg (vel 0 t₀ (bpSol heq ht₀ (s n)).1 t - vel 0 t₀ (bpSol heq ht₀ p).1 t)]
    have hnorm_t : Tendsto (fun n ↦ C * (‖(s n).1 - p.1‖ + ‖(s n).2 - p.2‖)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul
        ((tendsto_iff_norm_sub_tendsto_zero.mp ((continuous_fst.tendsto p).comp hs)).add
         (tendsto_iff_norm_sub_tendsto_zero.mp ((continuous_snd.tendsto p).comp hs)))
    have hlim : ∀ {g : bpCodomain t₀ → (Ici t₀ →ᵇ ℝ)} (hg : Continuous g),
        (∀ n, |(g (T (s n))) t - (g (T p)) t| ≤ C * (‖(s n).1 - p.1‖ + ‖(s n).2 - p.2‖)) →
        (g y) t = (g (T p)) t := fun {g} hg hbd ↦
      tendsto_nhds_unique (((BoundedContinuousFunction.evalCLM ℝ t).continuous.comp hg |>.tendsto
        y).comp hy) (tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun n ↦ by simpa [Real.norm_eq_abs] using hbd n) hnorm_t))
    exact ⟨hlim continuous_fst fun n ↦ (le_add_of_nonneg_right (abs_nonneg _)).trans (hbound n),
      hlim continuous_snd fun n ↦ (le_add_of_nonneg_left (abs_nonneg _)).trans (hbound n)⟩
  exact Prod.ext (BoundedContinuousFunction.ext fun t ↦ (hext t).1)
    (BoundedContinuousFunction.ext fun t ↦ (hext t).2)

/-- Closed-graph uniform `L^∞` operator-norm bound for zero-initial-data solutions at `t₀`. -/
theorem bp_bounded_of_t₀ {eq : CoupledDelayEq} {t₀ : ℝ} (heq : eq.IsAdmissible)
    (ht₀ : 0 ≤ t₀)
    (hbp : ∀ f₁ f₂ : ℝ → ℝ, IsAdmissibleForcing t₀ f₁ f₂ →
      ∀ x u : ℝ → ℝ, IsCoupledDelaySol eq t₀ 0 0 0 f₁ f₂ x u →
      (∃ C₁ : ℝ, ∀ t ≥ t₀, |x t| ≤ C₁) ∧ (∃ C₂ : ℝ, ∀ t ≥ t₀, |u t| ≤ C₂)) :
    ∃ K_bp > (0 : ℝ), ∀ f₁ f₂ : ℝ → ℝ, IsAdmissibleForcing t₀ f₁ f₂ →
      ∀ x u : ℝ → ℝ, IsCoupledDelaySol eq t₀ 0 0 0 f₁ f₂ x u → ∀ t ≥ t₀,
        |x t| ≤ K_bp * (essSupOn (Ici t₀) f₁ + essSupOn (Ici t₀) f₂) ∧
        |u t| ≤ K_bp * (essSupOn (Ici t₀) f₁ + essSupOn (Ici t₀) f₂) := by
  let T_clm : bpDomain t₀ →L[ℝ] bpCodomain t₀ :=
    ContinuousLinearMap.ofSeqClosedGraph (bpLinMap_seqClosed heq ht₀ hbp)
  refine ⟨‖T_clm‖ + 1, by positivity, fun f₁ f₂ hf x u hsol t ht ↦ ?_⟩
  let p₁ : Lp ℝ ∞ (volume.restrict (Ici t₀)) := hf.memLp_f₁.toLp f₁
  let p₂ : Lp ℝ ∞ (volume.restrict (Ici t₀)) := hf.memLp_f₂.toLp f₂
  let p : bpDomain t₀ := (p₁, p₂)
  obtain ⟨hx_eq, hu_eq⟩ := eq_of_isCoupledDelaySol heq ht₀
    (isAdmissibleInitial_zero t₀ eq.maxDelay) hf hsol
    ((isCoupledDelaySol_bpSol heq ht₀ p).congr_forcing
      (MemLp.coeFn_toLp hf.memLp_f₁) (MemLp.coeFn_toLp hf.memLp_f₂))
  have hp_norm : ‖p‖ ≤ essSupOn (Ici t₀) f₁ + essSupOn (Ici t₀) f₂ := by
    have hp1 : ‖p₁‖ = essSupOn (Ici t₀) f₁ := by rw [Lp.norm_toLp f₁ hf.memLp_f₁, essSupOn_def]
    have hp2 : ‖p₂‖ = essSupOn (Ici t₀) f₂ := by rw [Lp.norm_toLp f₂ hf.memLp_f₂, essSupOn_def]
    rw [Prod.norm_def, hp1, hp2]
    exact max_le (le_add_of_nonneg_right (essSupOn_nonneg _ _))
      (le_add_of_nonneg_left (essSupOn_nonneg _ _))
  have hTp : ‖T_clm p‖ ≤ (‖T_clm‖ + 1) * (essSupOn (Ici t₀) f₁ + essSupOn (Ici t₀) f₂) :=
    (T_clm.le_opNorm p).trans (mul_le_mul (by linarith) hp_norm (norm_nonneg p) (by positivity))
  have ht_x : |x t| ≤ ‖T_clm p‖ := by
    rw [show x t = (T_clm p).1 ⟨t, ht⟩ from hx_eq ▸ rfl, ← Real.norm_eq_abs]
    exact ((T_clm p).1.norm_coe_le_norm ⟨t, ht⟩).trans
      (by rw [Prod.norm_def]; exact le_max_left _ _)
  have ht_u : |u t| ≤ ‖T_clm p‖ := by
    rw [show u t = (T_clm p).2 ⟨t, ht⟩ from hu_eq ▸ rfl, ← Real.norm_eq_abs]
    exact ((T_clm p).2.norm_coe_le_norm ⟨t, ht⟩).trans
      (by rw [Prod.norm_def]; exact le_max_right _ _)
  exact ⟨ht_x.trans hTp, ht_u.trans hTp⟩

end ClosedGraphBound

/-! ### 3. Elementary Step-Average Velocity Bound -/

section StepAverageVelocity

private lemma stepAvg_vel_bound {eq : CoupledDelayEq} {t₀ : ℝ} (heq : eq.IsAdmissible)
    (ht₀ : 0 ≤ t₀) {f₁ f₂ x u : ℝ → ℝ} (hf : IsAdmissibleForcing t₀ f₁ f₂)
    (hsol : IsCoupledDelaySol eq t₀ 0 0 0 f₁ f₂ x u) {M_x M_u : ℝ} (hMx : 0 ≤ M_x)
    (hMu : 0 ≤ M_u) (hx_bdd : ∀ t ≥ t₀, |x t| ≤ M_x) (hu_bdd : ∀ t ≥ t₀, |u t| ≤ M_u) :
    let A₁_s := essSupOn (Ici 0) eq.a₁; let δ := 1 / (2 * (A₁_s + 1))
    ∀ t ≥ t₀, |vel 0 t₀ x t| ≤ 4 * M_x / δ +
      2 * δ * (essSupOn (Ici 0) eq.a₂ * M_x + essSupOn (Ici 0) eq.a₃ * M_u +
        essSupOn (Ici t₀) f₁) := by
  intro A₁_s δ T hT
  have hA₁ := essSupOn_nonneg (Ici 0) eq.a₁; have hA₂ := essSupOn_nonneg (Ici 0) eq.a₂
  have hA₃ := essSupOn_nonneg (Ici 0) eq.a₃; have hF₁ := essSupOn_nonneg (Ici t₀) f₁
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδA₁ : δ * A₁_s ≤ 1 / 2 := by
    dsimp [δ]; rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) two_pos]; linarith
  let v := vel 0 t₀ x
  let G : ℝ := essSupOn (Ici 0) eq.a₂ * M_x + essSupOn (Ici 0) eq.a₃ * M_u + essSupOn (Ici t₀) f₁
  have hG_nn : 0 ≤ G := by positivity
  have hv_bdd : BddAbove ((fun r ↦ |v r|) '' Icc t₀ T) :=
    isCompact_Icc.bddAbove_image
      (hsol.continuousOn_vel.mono (fun _ (hr : _ ∈ Icc t₀ T) ↦ hr.1)).abs
  let S : ℝ := sSup ((fun r ↦ |v r|) '' Icc t₀ T)
  have hS_nn : 0 ≤ S := Real.sSup_nonneg (by rintro _ ⟨r, _, rfl⟩; exact abs_nonneg _)
  have hv_le_S : ∀ r ∈ Icc t₀ T, |v r| ≤ S := fun r hr ↦ le_csSup hv_bdd ⟨r, hr, rfl⟩
  let rhs : ℝ → ℝ := fun s ↦
    -eq.a₁ s * v (eq.h₁ s) - eq.a₂ s * x (eq.h₂ s) - eq.a₃ s * u (eq.h₃ s) + f₁ s
  have hae_rhs : ∀ᵐ s ∂volume.restrict (Icc t₀ T),
      HasDerivAt v (rhs s) s ∧ |rhs s| ≤ A₁_s * S + G := by
    have hmeas : volume.restrict (Icc t₀ T) ≤ volume.restrict (Ici t₀) :=
      Measure.restrict_mono (fun _ (hs : _ ∈ Icc t₀ T) ↦ hs.1) le_rfl
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      hsol.ae_hasDerivAt_vel_Ici.filter_mono (ae_mono hmeas),
      (ae_abs_le_essSupOn_Ici_sub ht₀ heq.memLp_a₁).filter_mono (ae_mono hmeas),
      (ae_abs_le_essSupOn_Ici_sub ht₀ heq.memLp_a₂).filter_mono (ae_mono hmeas),
      (ae_abs_le_essSupOn_Ici_sub ht₀ heq.memLp_a₃).filter_mono (ae_mono hmeas),
      (ae_abs_le_essSupOn_of_memLp hf.memLp_f₁).filter_mono (ae_mono hmeas)]
      with s hs hds ha1 ha2 ha3 hf1
    refine ⟨hds, (abs_rhs₁_le ..).trans ?_⟩
    have hs0 := ht₀.trans hs.1
    have hv1 : |v (eq.h₁ s)| ≤ S := by
      rcases le_or_gt (eq.h₁ s) t₀ with hle | hlt
      · simpa [v, vel_apply_of_le _ _ hle] using hS_nn
      · exact hv_le_S _ ⟨hlt.le, (heq.h₁_le_self hs0).trans hs.2⟩
    have hx2 : |x (eq.h₂ s)| ≤ M_x := by
      rcases le_or_gt (eq.h₂ s) t₀ with hle | hlt
      · simpa [hsol.x_eq_initial hle] using hMx
      · exact hx_bdd _ hlt.le
    have hu3 : |u (eq.h₃ s)| ≤ M_u := by
      rcases le_or_gt (eq.h₃ s) t₀ with hle | hlt
      · simpa [hsol.u_eq_initial hle] using hMu
      · exact hu_bdd _ hlt.le
    dsimp [G]; nlinarith [abs_nonneg (eq.a₁ s), abs_nonneg (eq.a₂ s), abs_nonneg (eq.a₃ s),
      abs_nonneg (v (eq.h₁ s)), abs_nonneg (x (eq.h₂ s)), abs_nonneg (u (eq.h₃ s))]
  have hv_diff_le : ∀ p q : ℝ, p ∈ Icc t₀ T → q ∈ Icc t₀ T → p ≤ q →
      |v q - v p| ≤ (q - p) * (A₁_s * S + G) := fun p q hp hq hpq ↦ by
    rw [← hsol.locallyAC_vel.integral_deriv_eq_sub hp.1 hq.1]
    have hcongr : (fun s ↦ |deriv v s|) ≤ᵐ[volume.restrict (Icc p q)] fun _ ↦ A₁_s * S + G := by
      filter_upwards [hae_rhs.filter_mono
        (ae_mono (Measure.restrict_mono (Icc_subset_Icc hp.1 hq.2) le_rfl))] with s hs
      rw [hs.1.deriv]; exact hs.2
    calc |∫ s in p..q, deriv v s|
      _ ≤ ∫ s in p..q, |deriv v s| :=
          Real.norm_eq_abs _ ▸ intervalIntegral.norm_integral_le_integral_norm hpq
      _ ≤ ∫ _ in p..q, (A₁_s * S + G) := intervalIntegral.integral_mono_ae_restrict hpq
          (hsol.locallyAC_vel.intervalIntegrable_deriv hp.1 hq.1).norm intervalIntegrable_const
          hcongr
      _ = (q - p) * (A₁_s * S + G) := by rw [intervalIntegral.integral_const, smul_eq_mul]
  have hpoint : ∀ r ∈ Icc t₀ T, |v r| ≤ 2 * M_x / δ + (1 / 2) * S + δ * G := fun r hr ↦ by
    by_cases hshort : T - t₀ ≤ δ
    · have h1 := hv_diff_le t₀ r ⟨le_rfl, hT⟩ hr hr.1
      dsimp only [v] at h1
      rw [vel_apply_of_le 0 x le_rfl, Pi.zero_apply, sub_zero] at h1
      have h2 : |v r| ≤ δ * (A₁_s * S + G) :=
        h1.trans (mul_le_mul_of_nonneg_right (by linarith [hr.2, hshort]) (by positivity))
      nlinarith [mul_le_mul_of_nonneg_right hδA₁ hS_nn, show 0 ≤ 2 * M_x / δ by positivity]
    · push Not at hshort
      let a : ℝ := min r (T - δ); have ha_t₀ : t₀ ≤ a := le_min hr.1 (by linarith)
      have ha_T : a + δ ≤ T := by linarith [min_le_right r (T - δ)]
      have har : a ≤ r := min_le_left _ _
      have hr_aδ : r ≤ a + δ := by
        rcases min_cases r (T - δ) with _ | _ <;> linarith [hδ_pos, hr.2]
      have hx_int : x (a + δ) - x a = ∫ s in a..(a + δ), v s := by
        rw [← hsol.locallyAC_x.integral_deriv_eq_sub ha_t₀ (by linarith)]
        refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
        rw [uIoc_of_le (by linarith : a ≤ a + δ)] at hs
        exact (hsol.hasDerivAt_x_of_gt (lt_of_le_of_lt ha_t₀ hs.1)).deriv
      have hv_int_s : IntervalIntegrable v volume a (a + δ) :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : a ≤ a + δ)).mpr
          ((hsol.continuousOn_vel.mono fun _ (hs : _ ∈ Icc a (a + δ)) ↦
            ha_t₀.trans hs.1).integrableOn_Icc)
      have hdiff_eq : δ * v r = (x (a + δ) - x a) + ∫ s in a..(a + δ), (v r - v s) := by
        have hv_c : δ * v r = ∫ _ in a..(a + δ), v r := by
          rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left]
        rw [hx_int, hv_c, intervalIntegral.integral_sub intervalIntegrable_const hv_int_s]; ring
      have hint_diff : |∫ s in a..(a + δ), (v r - v s)| ≤ δ ^ 2 * (A₁_s * S + G) := by
        have h1 : |∫ s in a..(a + δ), (v r - v s)| ≤
            ∫ _ in a..(a + δ), (δ * (A₁_s * S + G)) := by
          refine Real.norm_eq_abs _ ▸ intervalIntegral.norm_integral_le_of_norm_le
            (by linarith) (Eventually.of_forall fun s hs ↦ ?_) intervalIntegrable_const
          have hsm := Ioc_subset_Icc_self hs
          have hs_mem : s ∈ Icc t₀ T := ⟨ha_t₀.trans hsm.1, hsm.2.trans ha_T⟩
          rw [Real.norm_eq_abs]
          rcases le_total s r with hsr | hrs
          · exact (hv_diff_le s r hs_mem hr hsr).trans
              (mul_le_mul_of_nonneg_right (by linarith [hsm.1]) (by positivity))
          · exact (abs_sub_comm (v r) (v s) ▸ hv_diff_le r s hr hs_mem hrs).trans
              (mul_le_mul_of_nonneg_right (by linarith [hsm.2]) (by positivity))
        rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at h1
        linarith [show δ * (δ * (A₁_s * S + G)) = δ ^ 2 * (A₁_s * S + G) by ring]
      have hx_diff : |x (a + δ) - x a| ≤ 2 * M_x := by
        linarith [abs_sub (x (a + δ)) (x a), hx_bdd (a + δ) (by linarith), hx_bdd a ha_t₀]
      have hδ_mul : |v r| * δ ≤ (2 * M_x / δ + δ * (A₁_s * S + G)) * δ := by
        have h := calc |v r| * δ = |δ * v r| := by rw [mul_comm, abs_mul, abs_of_pos hδ_pos]
          _ ≤ |x (a + δ) - x a| + |∫ s in a..(a + δ), (v r - v s)| := hdiff_eq ▸ abs_add_le _ _
          _ ≤ 2 * M_x + δ ^ 2 * (A₁_s * S + G) := add_le_add hx_diff hint_diff
        exact h.trans_eq (by field_simp [hδ_pos.ne'])
      have hdiv := le_of_mul_le_mul_right hδ_mul hδ_pos
      nlinarith [mul_le_mul_of_nonneg_right hδA₁ hS_nn]
  have hS_le : S ≤ 2 * M_x / δ + (1 / 2) * S + δ * G :=
    Real.sSup_le (by rintro _ ⟨r, hr, rfl⟩; exact hpoint r hr) (by positivity)
  have hS_bound : S ≤ 4 * M_x / δ + 2 * δ * G := by
    have h4 : 4 * M_x / δ = 2 * (2 * M_x / δ) := by ring
    linarith [show 2 * (δ * G) = 2 * δ * G by ring]
  exact (hv_le_S T ⟨hT, le_rfl⟩).trans hS_bound

/-- Combined uniform `L^∞` bound on `(x, u, vel 0 t₀ x)` from the closed-graph hypothesis. -/
theorem bp_xu_vel_bound {eq : CoupledDelayEq} {t₀ : ℝ} (heq : eq.IsAdmissible)
    (ht₀ : 0 ≤ t₀)
    (hbp : ∀ f₁ f₂ : ℝ → ℝ, IsAdmissibleForcing t₀ f₁ f₂ →
      ∀ x u : ℝ → ℝ, IsCoupledDelaySol eq t₀ 0 0 0 f₁ f₂ x u →
      (∃ C₁ : ℝ, ∀ t ≥ t₀, |x t| ≤ C₁) ∧ (∃ C₂ : ℝ, ∀ t ≥ t₀, |u t| ≤ C₂)) :
    ∃ K_bp > (0 : ℝ), ∃ K_v > (0 : ℝ),
      ∀ f₁ f₂ : ℝ → ℝ, IsAdmissibleForcing t₀ f₁ f₂ →
      ∀ x u : ℝ → ℝ, IsCoupledDelaySol eq t₀ 0 0 0 f₁ f₂ x u → ∀ t ≥ t₀,
        |x t| ≤ K_bp * (essSupOn (Ici t₀) f₁ + essSupOn (Ici t₀) f₂) ∧
        |u t| ≤ K_bp * (essSupOn (Ici t₀) f₁ + essSupOn (Ici t₀) f₂) ∧
        |vel 0 t₀ x t| ≤ K_v * (essSupOn (Ici t₀) f₁ + essSupOn (Ici t₀) f₂) := by
  obtain ⟨K_bp, hKbp, hbound⟩ := bp_bounded_of_t₀ heq ht₀ hbp
  let A₁_s := essSupOn (Ici 0) eq.a₁; let A₂_s := essSupOn (Ici 0) eq.a₂
  let A₃_s := essSupOn (Ici 0) eq.a₃; let δ := 1 / (2 * (A₁_s + 1))
  have hA₁ := essSupOn_nonneg (Ici 0) eq.a₁; have hA₂ := essSupOn_nonneg (Ici 0) eq.a₂
  have hA₃ := essSupOn_nonneg (Ici 0) eq.a₃; have hδ : 0 < δ := by dsimp [δ]; positivity
  let K_v := 4 * K_bp / δ + 2 * δ * (A₂_s * K_bp + A₃_s * K_bp + 1)
  refine ⟨K_bp, hKbp, K_v, by dsimp [K_v]; positivity, fun f₁ f₂ hf x u hsol t ht ↦ ?_⟩
  let F₁ := essSupOn (Ici t₀) f₁; let F₂ := essSupOn (Ici t₀) f₂
  have hF₁ := essSupOn_nonneg (Ici t₀) f₁; have hF₂ := essSupOn_nonneg (Ici t₀) f₂
  have hv_bnd := stepAvg_vel_bound heq ht₀ hf hsol (by positivity) (by positivity)
    (fun s hs ↦ (hbound f₁ f₂ hf x u hsol s hs).1)
    (fun s hs ↦ (hbound f₁ f₂ hf x u hsol s hs).2) t ht
  refine ⟨(hbound f₁ f₂ hf x u hsol t ht).1, (hbound f₁ f₂ hf x u hsol t ht).2, hv_bnd.trans ?_⟩
  have hG : A₂_s * (K_bp * (F₁ + F₂)) + A₃_s * (K_bp * (F₁ + F₂)) + F₁ ≤
      (A₂_s * K_bp + A₃_s * K_bp + 1) * (F₁ + F₂) := by nlinarith
  calc 4 * (K_bp * (F₁ + F₂)) / δ +
        2 * δ * (A₂_s * (K_bp * (F₁ + F₂)) + A₃_s * (K_bp * (F₁ + F₂)) + F₁)
    _ ≤ 4 * (K_bp * (F₁ + F₂)) / δ +
          2 * δ * ((A₂_s * K_bp + A₃_s * K_bp + 1) * (F₁ + F₂)) := by gcongr
    _ = K_v * (F₁ + F₂) := by dsimp [K_v]; ring

end StepAverageVelocity

end Papers.arxiv_2206_05792
