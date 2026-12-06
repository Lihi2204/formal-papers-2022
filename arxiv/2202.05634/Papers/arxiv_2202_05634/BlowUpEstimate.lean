module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Bärlin, "Blow-up of solutions to
   relaxed compressible Navier-Stokes equations in divergence form", arXiv:2202.05634,
   https://arxiv.org/abs/2202.05634. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PseudodifferentialHyperbolic.SymmetricHyperbolic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2202_05634.FiniteSpeed
public import Papers.arxiv_2202_05634.System

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.Order.Compact

/-!
# Averaged Functionals and Riccati Blow-Up Estimates

Formalizes the averaged functionals and intermediate differential/integral inequalities in the
proof of Theorem 2.4 of Johannes Bärlin, *Blow-up of solutions to relaxed compressible
Navier–Stokes equations in divergence form* (`arXiv:2202.05634v1`), for any `C¹_b` classical
solution (`IsC1BoundedSolOn`).

## Main declarations

* Averaged functionals: `totalExcessMass`, `weightedMomentum`, `initialRelativeEntropy`,
  `totalEntropy` (with `_def` and `@[simp, grind =]` `_apply` lemmas).
* Continuity and conservation: `totalExcessMass_eq_zero`, `integral_pressure_sub_one_nonneg`,
  `continuousOn_weightedMomentum`.
* Differential and Cauchy–Schwarz estimates: `hasDerivAt_weightedMomentum`,
  `deriv_weightedMomentum_ge`, `weightedMomentum_sq_le`.
* Time-integrated entropy dissipation and integrated Riccati comparison:
  `integral_S_sq_time_le`, `riccati_integrated_bound`.

## Source correspondence

* `main.tex` (`arXiv:2202.05634v1`, lines 267–374):
  * Eqs. `(2.7)`, `(2.10)`, `(2.11)`: `initialRelativeEntropy`,
    `totalExcessMass`, `weightedMomentum`, `totalEntropy`.
  * Eqs. `(2.12)`–`(2.15)`:
    `totalExcessMass_eq_zero`, `integral_pressure_sub_one_nonneg`,
    `continuousOn_weightedMomentum`, `hasDerivAt_weightedMomentum`,
    `deriv_weightedMomentum_ge`, `weightedMomentum_sq_le`.
  * Eqs. `(2.18)`–`(2.20)`: `integral_S_sq_time_le`,
    `riccati_integrated_bound`.

## Formalization Notes

* In `arXiv:2202.05634v1` (`main.tex`, lines 348–352), the
  intermediate inequality `(2.19)` prints a pointwise-in-time bound
  `\int_{\mathbb{R}} S^2(t, x)\,dx \le H_0 + \frac{\max \rho_0}{2} \|u_{L,M}\|_{L^2}^2` rather
  than the time-integrated entropy dissipation bound
  `\int_0^t \int_{\mathbb{R}} S^2(s, x)\,dx\,ds \le H_0 + \frac{\max \rho_0}{2} \|u_{L,M}\|_{L^2}^2`
  proved in `integral_S_sq_time_le` (disproved at `t = 0` in `BlowUp.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2202_05634

open Filter MeasureTheory Set TopologicalSpace
open scoped Interval Topology

/-! ### Averaged quantities -/

/-- Total excess mass $m(t) = \int_{\mathbb{R}} (\rho(t, x) - 1)\,dx$. -/
@[expose, nolint defsWithUnderscore]
def totalExcessMass (ρ : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x : ℝ, (ρ t x - 1)

/-- Definitional equality for `totalExcessMass`. -/
theorem totalExcessMass_def (ρ : ℝ → ℝ → ℝ) :
    totalExcessMass ρ = fun t ↦ ∫ x : ℝ, (ρ t x - 1) := rfl

/-- Pointwise evaluation of `totalExcessMass`. -/
@[simp, grind =]
theorem totalExcessMass_apply (ρ : ℝ → ℝ → ℝ) (t : ℝ) :
    totalExcessMass ρ t = ∫ x : ℝ, (ρ t x - 1) := rfl

/-- First spatial momentum $F(t) = \int_{\mathbb{R}} x \rho(t, x) u(t, x)\,dx$. -/
@[expose, nolint defsWithUnderscore]
def weightedMomentum (ρ u : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x : ℝ, x * ρ t x * u t x

/-- Definitional equality for `weightedMomentum`. -/
theorem weightedMomentum_def (ρ u : ℝ → ℝ → ℝ) :
    weightedMomentum ρ u = fun t ↦ ∫ x : ℝ, x * ρ t x * u t x := rfl

/-- Pointwise evaluation of `weightedMomentum`. -/
@[simp, grind =]
theorem weightedMomentum_apply (ρ u : ℝ → ℝ → ℝ) (t : ℝ) :
    weightedMomentum ρ u t = ∫ x : ℝ, x * ρ t x * u t x := rfl

/-- Initial relative potential and stress entropy
$H_0 = \int_{\mathbb{R}} \left(\frac{p(\rho_0) - 1 - \gamma(\rho_0 - 1)}{\gamma - 1} +
\frac{\tau \rho_0 S_0^2}{2}\right)\,dx$. -/
@[expose, nolint defsWithUnderscore]
def initialRelativeEntropy (γ τ : ℝ) (ρ₀ S₀ : ℝ → ℝ) : ℝ :=
  ∫ x : ℝ, ((pressure γ (ρ₀ x) - 1 - γ * (ρ₀ x - 1)) / (γ - 1) + τ * ρ₀ x * S₀ x ^ 2 / 2)

/-- Definitional equality for `initialRelativeEntropy`. -/
theorem initialRelativeEntropy_def (γ τ : ℝ) :
    initialRelativeEntropy γ τ = fun ρ₀ S₀ ↦
      ∫ x : ℝ, ((pressure γ (ρ₀ x) - 1 - γ * (ρ₀ x - 1)) / (γ - 1) + τ * ρ₀ x * S₀ x ^ 2 / 2) :=
  rfl

/-- Pointwise evaluation of `initialRelativeEntropy`. -/
@[simp, grind =]
theorem initialRelativeEntropy_apply (γ τ : ℝ) (ρ₀ S₀ : ℝ → ℝ) :
    initialRelativeEntropy γ τ ρ₀ S₀ =
      ∫ x : ℝ, ((pressure γ (ρ₀ x) - 1 - γ * (ρ₀ x - 1)) / (γ - 1) + τ * ρ₀ x * S₀ x ^ 2 / 2) :=
  rfl

/-- Total mathematical entropy relative to unit reference density $\bar{\rho} = 1$. -/
@[expose, nolint defsWithUnderscore]
def totalEntropy (γ τ : ℝ) (ρ u S : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x : ℝ, entropyDensity γ τ 1 (ρ t x) (u t x) (S t x)

/-- Definitional equality for `totalEntropy`. -/
theorem totalEntropy_def (γ τ : ℝ) (ρ u S : ℝ → ℝ → ℝ) :
    totalEntropy γ τ ρ u S = fun t ↦ ∫ x : ℝ, entropyDensity γ τ 1 (ρ t x) (u t x) (S t x) := rfl

/-- Pointwise evaluation of `totalEntropy`. -/
@[simp, grind =]
theorem totalEntropy_apply (γ τ : ℝ) (ρ u S : ℝ → ℝ → ℝ) (t : ℝ) :
    totalEntropy γ τ ρ u S t = ∫ x : ℝ, entropyDensity γ τ 1 (ρ t x) (u t x) (S t x) := rfl

/-! ### Private calculus, support, and fixed-box helpers -/

private lemma mem_dom_of_le {T : WithTop ℝ} {t₀ s : ℝ}
    (ht₀ : t₀ ∈ TauCeti.quasilinearTimeDom T) (hs : s ∈ Icc 0 t₀) :
    s ∈ {r : ℝ | 0 ≤ r ∧ (r : WithTop ℝ) < T} :=
  ⟨hs.1, (WithTop.coe_le_coe.mpr hs.2).trans_lt (TauCeti.mem_quasilinearTimeDom_iff.mp ht₀).2⟩

private lemma mem_dom_of_Ioo {T : WithTop ℝ} {t₀ s : ℝ}
    (ht₀ : t₀ ∈ TauCeti.quasilinearTimeDom T) (hs : s ∈ Ioo 0 t₀) :
    s ∈ {r : ℝ | 0 ≤ r ∧ (r : WithTop ℝ) < T} :=
  mem_dom_of_le ht₀ ⟨hs.1.le, hs.2.le⟩

private lemma exists_gt_mem_dom {T : WithTop ℝ} {t : ℝ}
    (ht : t ∈ TauCeti.quasilinearTimeDom T) :
    ∃ t₀ ∈ TauCeti.quasilinearTimeDom T, t < t₀ := by
  have ht' := TauCeti.mem_quasilinearTimeDom_iff.mp ht
  cases T with
  | top => exact ⟨t + 1, TauCeti.mem_quasilinearTimeDom_iff.mpr ⟨by linarith [ht'.1],
      WithTop.coe_lt_top _⟩, by linarith⟩
  | coe T₀ =>
    have hlt : t < T₀ := WithTop.coe_lt_coe.mp ht'.2
    exact ⟨(t + T₀) / 2, TauCeti.mem_quasilinearTimeDom_iff.mpr
      ⟨by linarith [ht'.1], WithTop.coe_lt_coe.mpr (by linarith)⟩, by linarith⟩

private lemma continuous_slice {T : WithTop ℝ} {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 (Function.uncurry f) ({r : ℝ | 0 ≤ r ∧ (r : WithTop ℝ) < T} ×ˢ univ))
    {t : ℝ} (ht : t ∈ TauCeti.quasilinearTimeDom T) : Continuous (fun x ↦ f t x) :=
  hf.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
    fun _ ↦ ⟨TauCeti.mem_quasilinearTimeDom_iff.mp ht, trivial⟩

private lemma integral_eq_intervalIntegral_of_zero_outside {A : ℝ} (hA : 0 ≤ A) {f : ℝ → ℝ}
    (h0 : ∀ x, A ≤ |x| → f x = 0) : ∫ x : ℝ, f x = ∫ x in (-A)..A, f x := by
  rw [intervalIntegral.integral_of_le (by linarith)]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ h0 x ?_).symm
  simp only [mem_Ioc, not_and_or, not_lt, not_le] at hx
  rcases hx with h | h
  · exact le_abs.mpr (Or.inr (by linarith))
  · exact le_abs.mpr (Or.inl h.le)

private lemma integrable_of_continuous_zero_outside {A : ℝ} {f : ℝ → ℝ}
    (hf : Continuous f) (h0 : ∀ x, A ≤ |x| → f x = 0) : Integrable f :=
  hf.integrable_of_hasCompactSupport <|
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -A) (b := A)) fun x hx ↦
      by_contra fun hm ↦ hx (h0 x (lt_of_not_ge (mt abs_le.mp hm)).le)

private lemma nonneg_of_mem_dom {T : WithTop ℝ} {t : ℝ}
    (ht : t ∈ TauCeti.quasilinearTimeDom T) : 0 ≤ t :=
  (TauCeti.mem_quasilinearTimeDom_iff.mp ht).1

private lemma support_at_time {γ τ M σ_tilde : ℝ} {T : WithTop ℝ} {ρ u S : ℝ → ℝ → ℝ}
    (hγ : 1 < γ) (hτ : 0 < τ) (hM : 0 < M) (hσt : charSpeed γ τ 1 ≤ σ_tilde)
    (hsol : IsC1BoundedSolOn γ τ T ρ u S)
    (hinit : ∀ x : ℝ, M ≤ |x| → ρ 0 x = 1 ∧ u 0 x = 0 ∧ S 0 x = 0)
    {t : ℝ} (ht : t ∈ TauCeti.quasilinearTimeDom T) {x : ℝ} (hx : M + σ_tilde * t ≤ |x|) :
    ρ t x = 1 ∧ u t x = 0 ∧ S t x = 0 :=
  finite_speed_of_propagation hγ hτ hM one_pos hsol hinit t
    (TauCeti.mem_quasilinearTimeDom_iff.mp ht) x (by nlinarith [nonneg_of_mem_dom ht, hσt])

private lemma support_on_box {γ τ M : ℝ} {T : WithTop ℝ} {ρ u S : ℝ → ℝ → ℝ}
    (hγ : 1 < γ) (hτ : 0 < τ) (hM : 0 < M) (hsol : IsC1BoundedSolOn γ τ T ρ u S)
    (hinit : ∀ x : ℝ, M ≤ |x| → ρ 0 x = 1 ∧ u 0 x = 0 ∧ S 0 x = 0)
    {t₀ : ℝ} (ht₀ : t₀ ∈ TauCeti.quasilinearTimeDom T)
    {s : ℝ} (hs : s ∈ Icc 0 t₀) {x : ℝ} (hx : M + charSpeed γ τ 1 * t₀ + 1 ≤ |x|) :
    ρ s x = 1 ∧ u s x = 0 ∧ S s x = 0 :=
  finite_speed_of_propagation hγ hτ hM one_pos hsol hinit s (mem_dom_of_le ht₀ hs) x <| by
    have hσ := charSpeed_pos (by linarith : 0 < γ) hτ one_pos
    nlinarith [hs.2, hσ]

private lemma bddAbove_and_one_le_sSup {R : ℝ} (hR : 0 < R) {ρ₀ : ℝ → ℝ}
    (hcont : Continuous ρ₀) (hsupp : ∀ x, R ≤ |x| → ρ₀ x = 1) :
    1 ≤ sSup (Set.range ρ₀) ∧ ∀ x, ρ₀ x ≤ sSup (Set.range ρ₀) := by
  obtain ⟨x_max, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by linarith : -R ≤ R)) hcont.continuousOn
  have hbd : BddAbove (Set.range ρ₀) := ⟨max 1 (ρ₀ x_max), by
    rintro _ ⟨x, rfl⟩
    by_cases hx : R ≤ |x|
    · rw [hsupp x hx]; exact le_max_left _ _
    · exact (hmax (abs_le.mp (not_le.mp hx).le)).trans (le_max_right _ _)⟩
  have h1 : (1 : ℝ) ∈ Set.range ρ₀ := ⟨R, hsupp R (by rw [abs_of_pos hR])⟩
  exact ⟨le_csSup hbd h1, fun x ↦ le_csSup hbd ⟨x, rfl⟩⟩

private lemma continuousOn_box_integral {t₀ A : ℝ} {F : ℝ × ℝ → ℝ} (hA : 0 ≤ A)
    (hF : ContinuousOn F (Icc 0 t₀ ×ˢ Icc (-A) A)) :
    ContinuousOn (fun s ↦ ∫ x in (-A)..A, F (s, x)) (Icc 0 t₀) := by
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF
  intro s₀ hs₀
  refine intervalIntegral.continuousWithinAt_of_dominated_interval (bound := fun _ ↦ B) ?_ ?_
    intervalIntegrable_const ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs
    rw [uIoc_of_le (by linarith)]
    exact ((hF.comp (continuous_const.prodMk continuous_id).continuousOn
      fun x hx ↦ ⟨hs, hx⟩).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [self_mem_nhdsWithin] with s hs
    refine Eventually.of_forall fun x hx ↦ ?_
    rw [uIoc_of_le (by linarith)] at hx
    exact hB (s, x) ⟨hs, Ioc_subset_Icc_self hx⟩
  · exact Eventually.of_forall fun x hx ↦ by
      rw [uIoc_of_le (by linarith)] at hx
      exact (hF.comp (continuous_id.prodMk continuous_const).continuousOn
        fun s hs ↦ ⟨hs, Ioc_subset_Icc_self hx⟩) s₀ hs₀

private lemma hasDerivAt_box_integral {t₀ A s : ℝ} {Φ : ℝ → ℝ → ℝ} {Φt : ℝ → ℝ}
    (hs : s ∈ Ioo 0 t₀) (hΦ : ContDiffOn ℝ 1 (Function.uncurry Φ) (Ioo 0 t₀ ×ˢ [[-A, A]]))
    (hΦt : ∀ x ∈ [[-A, A]], HasDerivAt (fun r ↦ Φ r x) (Φt x) s)
    (hΦt_cont : ContinuousOn Φt [[-A, A]]) :
    HasDerivAt (fun r ↦ ∫ x in (-A)..A, Φ r x) (∫ x in (-A)..A, Φt x) s := by
  have hfd := (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (isOpen_Ioo.mem_nhds hs) hΦ).hasDerivAt
  have hclm_cont : ContinuousOn (fun x ↦ fderiv ℝ (fun r ↦ Φ r x) s) [[-A, A]] :=
    ((ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).continuous.comp_continuousOn hΦt_cont).congr
      fun x hx ↦ by rw [(hΦt x hx).hasFDerivAt.fderiv]; rfl
  have heq : (∫ x in (-A)..A, fderiv ℝ (fun r ↦ Φ r x) s) 1 = ∫ x in (-A)..A, Φt x := by
    rw [ContinuousLinearMap.intervalIntegral_apply hclm_cont.intervalIntegrable 1]
    exact intervalIntegral.integral_congr fun x hx ↦ by
      rw [(hΦt x hx).hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply,
        smul_eq_mul, one_mul]
  rwa [heq] at hfd

private lemma isNonDivFormSol_of_isC1BoundedSolOn {γ τ t₀ : ℝ} {T : WithTop ℝ}
    {ρ u S : ℝ → ℝ → ℝ} (ht₀ : t₀ ∈ TauCeti.quasilinearTimeDom T)
    (hsol : IsC1BoundedSolOn γ τ T ρ u S) :
    IsNonDivFormSol γ τ (Ioo 0 t₀ ×ˢ univ) ρ u S := by
  have hsub : Ioo 0 t₀ ×ˢ (univ : Set ℝ) ⊆ {r : ℝ | 0 ≤ r ∧ (r : WithTop ℝ) < T} ×ˢ univ :=
    Set.prod_mono (fun _ hs ↦ mem_dom_of_Ioo ht₀ hs) Subset.rfl
  have hdt : ∀ (f : ℝ → ℝ → ℝ) (p : ℝ × ℝ), p ∈ Ioo 0 t₀ ×ˢ (univ : Set ℝ) →
      timeDerivWithin {r : ℝ | 0 ≤ r ∧ (r : WithTop ℝ) < T} f p.1 p.2 =
        deriv (fun s ↦ f s p.2) p.1 := fun f p hp ↦ by
    rw [timeDerivWithin_def]
    exact derivWithin_of_mem_nhds
      (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hp.1) fun _ hr ↦ mem_dom_of_Ioo ht₀ hr)
  refine ⟨hsol.rho_c1.mono hsub, hsol.u_c1.mono hsub, hsol.S_c1.mono hsub,
    fun p hp ↦ hsol.rho_pos p.1 (mem_dom_of_Ioo ht₀ hp.1) p.2, fun p hp ↦ ?_,
    fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · have hm := hsol.mass_eq p.1 (mem_dom_of_Ioo ht₀ hp.1) p.2
    rwa [hdt ρ p hp, spaceDeriv_def] at hm
  · have hm := hsol.momentum_eq p.1 (mem_dom_of_Ioo ht₀ hp.1) p.2
    rw [hdt u p hp, spaceDeriv_def, spaceDeriv_def, spaceDeriv_def] at hm
    simpa only [pressure_apply] using hm
  · have hr := hsol.relax_eq p.1 (mem_dom_of_Ioo ht₀ hp.1) p.2
    rwa [hdt S p hp, spaceDeriv_def, spaceDeriv_def] at hr

private lemma hasDerivAt_fst_open {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 (Function.uncurry f) Ω) {t x : ℝ} (hp : (t, x) ∈ Ω) :
    HasDerivAt (fun s ↦ f s x) (deriv (fun s ↦ f s x) t) t := by
  have hd :=
    ((hf.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
  exact hd.differentiableAt.hasDerivAt

private lemma hasDerivAt_snd_open {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 (Function.uncurry f) Ω) {t x : ℝ} (hp : (t, x) ∈ Ω) :
    HasDerivAt (fun y ↦ f t y) (deriv (fun y ↦ f t y) x) x :=
  (((hf.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_const x t).prodMk (hasDerivAt_id' x))).differentiableAt.hasDerivAt

private lemma continuous_deriv_fst_open {t₀ s : ℝ} {f : ℝ → ℝ → ℝ} (hs : s ∈ Ioo 0 t₀)
    (hf : ContDiffOn ℝ 1 (Function.uncurry f) (Ioo 0 t₀ ×ˢ univ)) :
    Continuous (fun x ↦ deriv (fun r ↦ f r x) s) := by
  have hΩ : IsOpen (Ioo 0 t₀ ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
  have hfd := hf.continuousOn_fderiv_of_isOpen hΩ le_rfl
  refine ((hfd.clm_apply (continuousOn_const (c := ((1 : ℝ), (0 : ℝ))))).comp_continuous
    (continuous_const.prodMk continuous_id) fun _ ↦ ⟨hs, trivial⟩).congr fun x ↦ ?_
  have hd : HasDerivAt (fun r ↦ f r x) (fderiv ℝ (Function.uncurry f) (s, x) (1, 0)) s := by
    simpa [Function.comp_def] using
      (((hf.contDiffAt (hΩ.mem_nhds ⟨hs, trivial⟩)).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id' s).prodMk (hasDerivAt_const s x)))
  exact hd.deriv.symm

private lemma continuous_deriv_snd_open {t₀ s : ℝ} {f : ℝ → ℝ → ℝ} (hs : s ∈ Ioo 0 t₀)
    (hf : ContDiffOn ℝ 1 (Function.uncurry f) (Ioo 0 t₀ ×ˢ univ)) :
    Continuous (fun x ↦ deriv (fun y ↦ f s y) x) := by
  have hΩ : IsOpen (Ioo 0 t₀ ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
  have hfd := hf.continuousOn_fderiv_of_isOpen hΩ le_rfl
  refine ((hfd.clm_apply (continuousOn_const (c := ((0 : ℝ), (1 : ℝ))))).comp_continuous
    (continuous_const.prodMk continuous_id) fun _ ↦ ⟨hs, trivial⟩).congr fun x ↦ ?_
  have hd : HasDerivAt (fun y ↦ f s y) (fderiv ℝ (Function.uncurry f) (s, x) (0, 1)) x := by
    simpa [Function.comp_def] using
      (((hf.contDiffAt (hΩ.mem_nhds ⟨hs, trivial⟩)).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_const x s).prodMk (hasDerivAt_id' x)))
  exact hd.deriv.symm

private lemma sq_intervalIntegral_mul_le {a b : ℝ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (ha : ContinuousOn a (Icc (-r) r)) (hb : ContinuousOn b (Icc (-r) r)) :
    (∫ x in (-r)..r, a x * b x) ^ 2 ≤
      (∫ x in (-r)..r, a x ^ 2) * (∫ x in (-r)..r, b x ^ 2) := by
  set A := ∫ x in (-r)..r, a x ^ 2
  set B := ∫ x in (-r)..r, a x * b x
  set C := ∫ x in (-r)..r, b x ^ 2
  have ha2 : IntervalIntegrable (fun x ↦ a x ^ 2) volume (-r) r :=
    (ha.pow 2).intervalIntegrable_of_Icc (by linarith)
  have hab : IntervalIntegrable (fun x ↦ a x * b x) volume (-r) r :=
    (ha.mul hb).intervalIntegrable_of_Icc (by linarith)
  have hb2 : IntervalIntegrable (fun x ↦ b x ^ 2) volume (-r) r :=
    (hb.pow 2).intervalIntegrable_of_Icc (by linarith)
  have hquad : ∀ l : ℝ, 0 ≤ l ^ 2 * A - 2 * l * B + C := fun l ↦ by
    have hnn : 0 ≤ ∫ x in (-r)..r, (l * a x - b x) ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _
    have hexp : ∫ x in (-r)..r, (l * a x - b x) ^ 2 = l ^ 2 * A - 2 * l * B + C := by
      have hcongr : ∫ x in (-r)..r, (l * a x - b x) ^ 2 =
          ∫ x in (-r)..r, (l ^ 2 * a x ^ 2 - 2 * l * (a x * b x) + b x ^ 2) :=
        intervalIntegral.integral_congr fun _ _ ↦ by ring
      rw [hcongr, intervalIntegral.integral_add ((ha2.const_mul _).sub (hab.const_mul _)) hb2,
        intervalIntegral.integral_sub (ha2.const_mul _) (hab.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    linarith
  have hA_nn : 0 ≤ A := intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
  · have hB0 : B = 0 := by
      by_contra hB
      have hq := hquad ((C + 1) / (2 * B))
      rw [← hA0, mul_zero, zero_sub] at hq
      have hmul : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by field_simp [hB]
      linarith
    rw [hB0, ← hA0]; simp
  · have hq := hquad (B / A)
    have hsimp : (B / A) ^ 2 * A - 2 * (B / A) * B + C = C - B ^ 2 / A := by
      field_simp [hA_pos.ne']; ring
    rw [hsimp] at hq
    have hle : B ^ 2 / A ≤ C := by linarith
    rwa [div_le_iff₀ hA_pos, mul_comm] at hle

/-! ### Intermediate estimates for the blow-up argument -/

/-- Conservation of total excess mass $m(t) = m(0)$ for classical $C^1_b$ solutions whose initial
perturbation is supported in $(-M, M)$. -/
theorem totalExcessMass_eq_zero {γ τ M : ℝ} {T : WithTop ℝ} {ρ u S : ℝ → ℝ → ℝ}
    (hγ : 1 < γ) (hτ : 0 < τ) (hM : 0 < M)
    (hsol : IsC1BoundedSolOn γ τ T ρ u S)
    (hinit : ∀ x : ℝ, M ≤ |x| → ρ 0 x = 1 ∧ u 0 x = 0 ∧ S 0 x = 0)
    {t : ℝ} (ht : t ∈ TauCeti.quasilinearTimeDom T) :
    totalExcessMass ρ t = totalExcessMass ρ 0 := by
  let A : ℝ := M + charSpeed γ τ 1 * t + 1
  have hσ := charSpeed_pos (by linarith : 0 < γ) hτ one_pos
  have hA : 0 ≤ A := by dsimp [A]; nlinarith [nonneg_of_mem_dom ht, hσ]
  have hbox : ∀ s ∈ Icc 0 t, totalExcessMass ρ s = ∫ x in (-A)..A, (ρ s x - 1) := fun s hs ↦ by
    rw [totalExcessMass_apply]
    exact integral_eq_intervalIntegral_of_zero_outside hA fun x hx ↦ by
      rw [(support_on_box hγ hτ hM hsol hinit ht hs hx).1, sub_self]
  have hcont : ContinuousOn (totalExcessMass ρ) (Icc 0 t) := by
    have hsub : Icc 0 t ×ˢ Icc (-A) A ⊆ {r : ℝ | 0 ≤ r ∧ (r : WithTop ℝ) < T} ×ˢ univ :=
      Set.prod_mono (fun _ hs ↦ mem_dom_of_le ht hs) (subset_univ _)
    exact (continuousOn_box_integral hA
      ((hsol.rho_c1.continuousOn.mono hsub).sub (continuousOn_const (c := (1 : ℝ))))).congr
        fun s hs ↦ hbox s hs
  have hderiv : ∀ s ∈ Ioo 0 t, HasDerivAt (totalExcessMass ρ) 0 s := fun s hs ↦ by
    have hΩ : IsOpen (Ioo 0 t ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
    have hnd := isNonDivFormSol_of_isC1BoundedSolOn ht hsol
    have hΦ : ContDiffOn ℝ 1 (Function.uncurry fun r x ↦ ρ r x - 1) (Ioo 0 t ×ˢ [[-A, A]]) :=
      (hnd.contDiff_ρ.sub contDiffOn_const).mono (Set.prod_mono Subset.rfl (subset_univ _))
    have hbd := hasDerivAt_box_integral hs hΦ
      (fun x _ ↦ (hasDerivAt_fst_open hΩ hnd.contDiff_ρ ⟨hs, trivial⟩).sub_const 1)
      (continuous_deriv_fst_open hs hnd.contDiff_ρ).continuousOn
    have hEq : (fun r ↦ totalExcessMass ρ r) =ᶠ[𝓝 s] fun r ↦ ∫ x in (-A)..A, (ρ r x - 1) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs) fun r hr ↦ hbox r ⟨hr.1.le, hr.2.le⟩
    have hzero : ∫ x in (-A)..A, deriv (fun r ↦ ρ r x) s = 0 := by
      have hcongr : ∫ x in (-A)..A, deriv (fun r ↦ ρ r x) s =
          ∫ x in (-A)..A, (-deriv (fun y ↦ ρ s y * u s y) x) :=
        intervalIntegral.integral_congr fun x _ ↦ by linarith [hnd.mass_eq (s, x) ⟨hs, trivial⟩]
      rw [hcongr, intervalIntegral.integral_neg]
      have hprod_c1 : ContDiffOn ℝ 1 (Function.uncurry fun r y ↦ ρ r y * u r y)
          (Ioo 0 t ×ˢ univ) := hnd.contDiff_ρ.mul hnd.contDiff_u
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -A) (b := A)
        (f := fun y ↦ ρ s y * u s y) (f' := fun y ↦ deriv (fun z ↦ ρ s z * u s z) y)
        (fun x _ ↦ hasDerivAt_snd_open hΩ hprod_c1 (x := x) ⟨hs, trivial⟩)
        (continuous_deriv_snd_open hs hprod_c1).continuousOn.intervalIntegrable
      have hA_u : u s A = 0 := (support_on_box hγ hτ hM hsol hinit ht ⟨hs.1.le, hs.2.le⟩
        (by rw [abs_of_nonneg hA])).2.1
      have hnA_u : u s (-A) = 0 := (support_on_box hγ hτ hM hsol hinit ht ⟨hs.1.le, hs.2.le⟩
        (by rw [abs_neg, abs_of_nonneg hA])).2.1
      rw [hftc, hA_u, hnA_u]; ring
    rw [hzero] at hbd
    exact hbd.congr_of_eventuallyEq hEq
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (nonneg_of_mem_dom ht) hcont
    hderiv intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hftc
  linarith

/-- Nonnegativity of the integrated pressure excess $\int_{\mathbb{R}} (p(\rho(t, x)) - 1)\,dx$
when $m(0) \ge 0$ and $\gamma > 1$. -/
theorem integral_pressure_sub_one_nonneg {γ τ M : ℝ} {T : WithTop ℝ} {ρ u S : ℝ → ℝ → ℝ}
    (hγ : 1 < γ) (hτ : 0 < τ) (hM : 0 < M)
    (hsol : IsC1BoundedSolOn γ τ T ρ u S)
    (hinit : ∀ x : ℝ, M ≤ |x| → ρ 0 x = 1 ∧ u 0 x = 0 ∧ S 0 x = 0)
    (hmass : 0 ≤ totalExcessMass ρ 0)
    {t : ℝ} (ht : t ∈ TauCeti.quasilinearTimeDom T) :
    0 ≤ ∫ x : ℝ, (pressure γ (ρ t x) - 1) := by
  have hm_t : 0 ≤ totalExcessMass ρ t := by
    rw [totalExcessMass_eq_zero hγ hτ hM hsol hinit ht]; exact hmass
  have hρ_cont : Continuous (fun x ↦ ρ t x) := continuous_slice hsol.rho_c1 ht
  have hsupp : ∀ x, M + charSpeed γ τ 1 * t ≤ |x| → ρ t x = 1 := fun x hx ↦
    (support_at_time hγ hτ hM le_rfl hsol hinit ht hx).1
  have hint_m : Integrable (fun x ↦ γ * (ρ t x - 1)) :=
    integrable_of_continuous_zero_outside (continuous_const.mul (hρ_cont.sub continuous_const))
      fun x hx ↦ by rw [hsupp x hx, sub_self, mul_zero]
  have hp_cont : Continuous (fun x ↦ pressure γ (ρ t x) - 1) := by
    have hpc : Continuous (fun x ↦ ρ t x ^ γ) :=
      hρ_cont.rpow_const fun x ↦ Or.inl (hsol.rho_pos t (TauCeti.mem_quasilinearTimeDom_iff.mp ht)
        x).ne'
    simp only [pressure_apply]
    exact hpc.sub continuous_const
  have hint_p : Integrable (fun x ↦ pressure γ (ρ t x) - 1) :=
    integrable_of_continuous_zero_outside hp_cont fun x hx ↦ by
      rw [hsupp x hx, pressure_apply, Real.one_rpow, sub_self]
  have hle : ∫ x : ℝ, γ * (ρ t x - 1) ≤ ∫ x : ℝ, (pressure γ (ρ t x) - 1) :=
    integral_mono hint_m hint_p fun x ↦ by
      have hconv := pressure_sub_linear_one_nonneg hγ
        (hsol.rho_pos t (TauCeti.mem_quasilinearTimeDom_iff.mp ht) x)
      linarith
  rw [integral_const_mul] at hle
  rw [totalExcessMass_apply] at hm_t
  exact le_trans (mul_nonneg (by linarith) hm_t) hle

/-- Continuity of the weighted momentum $F(t) = \int_{\mathbb{R}} x \rho(t, x) u(t, x)\,dx$ on
every compact subinterval $[0, t_0] \subset [0, T)$. -/
theorem continuousOn_weightedMomentum {γ τ M : ℝ} {T : WithTop ℝ} {ρ u S : ℝ → ℝ → ℝ}
    (hγ : 1 < γ) (hτ : 0 < τ) (hM : 0 < M)
    (hsol : IsC1BoundedSolOn γ τ T ρ u S)
    (hinit : ∀ x : ℝ, M ≤ |x| → ρ 0 x = 1 ∧ u 0 x = 0 ∧ S 0 x = 0)
    {t₀ : ℝ} (ht₀ : t₀ ∈ TauCeti.quasilinearTimeDom T) :
    ContinuousOn (weightedMomentum ρ u) (Icc 0 t₀) := by
  let A : ℝ := M + charSpeed γ τ 1 * t₀ + 1
  have hA : 0 ≤ A := by
    have hσ := charSpeed_pos (by linarith : 0 < γ) hτ one_pos
    dsimp [A]; nlinarith [nonneg_of_mem_dom ht₀, hσ]
  have hsub : Icc 0 t₀ ×ˢ Icc (-A) A ⊆ {r : ℝ | 0 ≤ r ∧ (r : WithTop ℝ) < T} ×ˢ univ :=
    Set.prod_mono (fun _ hs ↦ mem_dom_of_le ht₀ hs) (subset_univ _)
  have hcont_fn : ContinuousOn (Function.uncurry fun s x ↦ x * ρ s x * u s x)
      (Icc 0 t₀ ×ˢ Icc (-A) A) :=
    (continuousOn_snd.mul (hsol.rho_c1.continuousOn.mono hsub)).mul
      (hsol.u_c1.continuousOn.mono hsub)
  refine (continuousOn_box_integral hA hcont_fn).congr fun s hs ↦ ?_
  rw [weightedMomentum_apply]
  exact integral_eq_intervalIntegral_of_zero_outside hA fun x hx ↦ by
    rw [(support_on_box hγ hτ hM hsol hinit ht₀ hs hx).2.1, mul_zero]

/-- Exact time derivative of `weightedMomentum ρ u` on `(0, t₀)`. -/
theorem hasDerivAt_weightedMomentum {γ τ M : ℝ} {T : WithTop ℝ} {ρ u S : ℝ → ℝ → ℝ}
    (hγ : 1 < γ) (hτ : 0 < τ) (hM : 0 < M)
    (hsol : IsC1BoundedSolOn γ τ T ρ u S)
    (hinit : ∀ x : ℝ, M ≤ |x| → ρ 0 x = 1 ∧ u 0 x = 0 ∧ S 0 x = 0)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ TauCeti.quasilinearTimeDom T) (ht : t ∈ Ioo 0 t₀) :
    HasDerivAt (weightedMomentum ρ u)
      ((∫ x : ℝ, ρ t x * u t x ^ 2) + (∫ x : ℝ, (pressure γ (ρ t x) - 1)) - ∫ x : ℝ, S t x) t := by
  let A : ℝ := M + charSpeed γ τ 1 * t₀ + 1
  have hσ := charSpeed_pos (by linarith : 0 < γ) hτ one_pos
  have hA : 0 ≤ A := by dsimp [A]; nlinarith [nonneg_of_mem_dom ht₀, hσ]
  have hΩ : IsOpen (Ioo 0 t₀ ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
  have hnd := isNonDivFormSol_of_isC1BoundedSolOn ht₀ hsol
  have hdiv := (isDivFormSol_iff_isNonDivFormSol hΩ).mpr hnd
  have hbox : ∀ s ∈ Icc 0 t₀, weightedMomentum ρ u s = ∫ x in (-A)..A, x * ρ s x * u s x :=
    fun s hs ↦ by
      rw [weightedMomentum_apply]
      exact integral_eq_intervalIntegral_of_zero_outside hA fun x hx ↦ by
        rw [(support_on_box hγ hτ hM hsol hinit ht₀ hs hx).2.1, mul_zero]
  have hprod_c1 : ContDiffOn ℝ 1 (Function.uncurry fun s x ↦ ρ s x * u s x) (Ioo 0 t₀ ×ˢ univ) :=
    hnd.contDiff_ρ.mul hnd.contDiff_u
  have hΦ : ContDiffOn ℝ 1 (Function.uncurry fun s x ↦ x * ρ s x * u s x) (Ioo 0 t₀ ×ˢ [[-A, A]]) :=
    ((contDiffOn_snd.mul hnd.contDiff_ρ).mul hnd.contDiff_u).mono
      (Set.prod_mono Subset.rfl (subset_univ _))
  have hbd : HasDerivAt (fun r ↦ ∫ x in (-A)..A, x * ρ r x * u r x)
      (∫ x in (-A)..A, x * deriv (fun r ↦ ρ r x * u r x) t) t :=
    hasDerivAt_box_integral (Φt := fun x ↦ x * deriv (fun r ↦ ρ r x * u r x) t) ht hΦ
      (fun x _ ↦ by
        have hd := (hasDerivAt_fst_open hΩ hprod_c1 (x := x) ⟨ht, trivial⟩).const_mul x
        exact hd.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ by ring))
      (continuous_id.mul (continuous_deriv_fst_open ht hprod_c1)).continuousOn
  have hEq : weightedMomentum ρ u =ᶠ[𝓝 t] fun r ↦ ∫ x in (-A)..A, x * ρ r x * u r x :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) fun r hr ↦ hbox r ⟨hr.1.le, hr.2.le⟩
  have hp_c1 : ContDiffOn ℝ 1 (Function.uncurry fun s x ↦ pressure γ (ρ s x))
      (Ioo 0 t₀ ×ˢ univ) := by
    simpa only [Function.uncurry_def, pressure_apply] using
      hnd.contDiff_ρ.rpow_const_of_ne (p := γ) fun p hp ↦ (hnd.ρ_pos p hp).ne'
  have hQ_c1 : ContDiffOn ℝ 1 (Function.uncurry fun s x ↦
      ρ s x * u s x ^ 2 + (pressure γ (ρ s x) - 1) - S s x) (Ioo 0 t₀ ×ˢ univ) :=
    ((hnd.contDiff_ρ.mul (hnd.contDiff_u.pow 2)).add (hp_c1.sub contDiffOn_const)).sub
      hnd.contDiff_S
  have hQ_eq : ∀ x, x * deriv (fun r ↦ ρ r x * u r x) t =
      (ρ t x * u t x ^ 2 + (pressure γ (ρ t x) - 1) - S t x) -
        deriv (fun y ↦ y * (ρ t y * u t y ^ 2 + (pressure γ (ρ t y) - 1) - S t y)) x := fun x ↦ by
    have h1_c1 : ContDiffOn ℝ 1 (Function.uncurry fun s y ↦ ρ s y * u s y ^ 2 + pressure γ (ρ s y))
        (Ioo 0 t₀ ×ˢ univ) :=
      (hnd.contDiff_ρ.mul (hnd.contDiff_u.pow 2)).add hp_c1
    have h1 := hasDerivAt_snd_open hΩ h1_c1 (x := x) ⟨ht, trivial⟩
    have h2 := hasDerivAt_snd_open hΩ hnd.contDiff_S (x := x) ⟨ht, trivial⟩
    have hQ_hd : HasDerivAt (fun y ↦ ρ t y * u t y ^ 2 + (pressure γ (ρ t y) - 1) - S t y)
        (deriv (fun y ↦ ρ t y * u t y ^ 2 + pressure γ (ρ t y)) x - deriv (fun y ↦ S t y) x) x :=
      ((h1.sub_const 1).sub h2).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by simp only [Pi.sub_apply]; ring)
    have hxQ_hd : HasDerivAt (fun y ↦ y * (ρ t y * u t y ^ 2 + (pressure γ (ρ t y) - 1) - S t y))
        (1 * (ρ t x * u t x ^ 2 + (pressure γ (ρ t x) - 1) - S t x) +
          x * (deriv (fun y ↦ ρ t y * u t y ^ 2 + pressure γ (ρ t y)) x -
            deriv (fun y ↦ S t y) x)) x :=
      (hasDerivAt_id' x).mul hQ_hd
    rw [hxQ_hd.deriv, one_mul]
    have hmom := hdiv.momentum_eq (t, x) ⟨ht, trivial⟩
    dsimp only at hmom
    linear_combination x * hmom
  have hxQ_c1 : ContDiffOn ℝ 1 (Function.uncurry fun s x ↦
      x * (ρ s x * u s x ^ 2 + (pressure γ (ρ s x) - 1) - S s x)) (Ioo 0 t₀ ×ˢ univ) :=
    contDiffOn_snd.mul hQ_c1
  have hftc : ∫ x in (-A)..A,
      deriv (fun y ↦ y * (ρ t y * u t y ^ 2 + (pressure γ (ρ t y) - 1) - S t y)) x = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y ↦ y * (ρ t y * u t y ^ 2 + (pressure γ (ρ t y) - 1) - S t y))
      (fun x _ ↦ hasDerivAt_snd_open hΩ hxQ_c1 (x := x) ⟨ht, trivial⟩)
      (continuous_deriv_snd_open ht hxQ_c1).continuousOn.intervalIntegrable]
    have hAp := support_on_box hγ hτ hM hsol hinit ht₀ ⟨ht.1.le, ht.2.le⟩ (by rw [abs_of_nonneg hA])
    have hnAp := support_on_box hγ hτ hM hsol hinit ht₀ ⟨ht.1.le, ht.2.le⟩
      (by rw [abs_neg, abs_of_nonneg hA])
    rw [hAp.1, hAp.2.1, hAp.2.2, hnAp.1, hnAp.2.1, hnAp.2.2, pressure_apply, Real.one_rpow]; ring
  have hQ_int1 : IntervalIntegrable (fun x ↦ ρ t x * u t x ^ 2) volume (-A) A :=
    ((hnd.contDiff_ρ.mul (hnd.contDiff_u.pow 2)).continuousOn.comp_continuous
      (continuous_const.prodMk continuous_id) fun _ ↦ ⟨ht, trivial⟩).continuousOn.intervalIntegrable
  have hQ_int2 : IntervalIntegrable (fun x ↦ pressure γ (ρ t x) - 1) volume (-A) A :=
    ((hp_c1.sub contDiffOn_const).continuousOn.comp_continuous
      (continuous_const.prodMk continuous_id) fun _ ↦ ⟨ht, trivial⟩).continuousOn.intervalIntegrable
  have hQ_int3 : IntervalIntegrable (fun x ↦ S t x) volume (-A) A :=
    (hnd.contDiff_S.continuousOn.comp_continuous
      (continuous_const.prodMk continuous_id) fun _ ↦ ⟨ht, trivial⟩).continuousOn.intervalIntegrable
  have hval : ∫ x in (-A)..A, x * deriv (fun r ↦ ρ r x * u r x) t =
      (∫ x : ℝ, ρ t x * u t x ^ 2) + (∫ x : ℝ, (pressure γ (ρ t x) - 1)) - ∫ x : ℝ, S t x := by
    rw [intervalIntegral.integral_congr fun x _ ↦ hQ_eq x,
      intervalIntegral.integral_sub ((hQ_int1.add hQ_int2).sub hQ_int3)
        (continuous_deriv_snd_open ht hxQ_c1).continuousOn.intervalIntegrable,
      hftc, sub_zero, intervalIntegral.integral_sub (hQ_int1.add hQ_int2) hQ_int3,
      intervalIntegral.integral_add hQ_int1 hQ_int2]
    have h1 : (∫ x : ℝ, ρ t x * u t x ^ 2) = ∫ x in (-A)..A, ρ t x * u t x ^ 2 :=
      integral_eq_intervalIntegral_of_zero_outside hA fun x hx ↦ by
        rw [(support_on_box hγ hτ hM hsol hinit ht₀ ⟨ht.1.le, ht.2.le⟩ hx).2.1]; ring
    have h2 : (∫ x : ℝ, (pressure γ (ρ t x) - 1)) = ∫ x in (-A)..A, (pressure γ (ρ t x) - 1) :=
      integral_eq_intervalIntegral_of_zero_outside hA fun x hx ↦ by
        rw [(support_on_box hγ hτ hM hsol hinit ht₀ ⟨ht.1.le, ht.2.le⟩ hx).1, pressure_apply,
          Real.one_rpow, sub_self]
    have h3 : (∫ x : ℝ, S t x) = ∫ x in (-A)..A, S t x :=
      integral_eq_intervalIntegral_of_zero_outside hA fun x hx ↦
        (support_on_box hγ hτ hM hsol hinit ht₀ ⟨ht.1.le, ht.2.le⟩ hx).2.2
    rw [← h1, ← h2, ← h3]
  rw [hval] at hbd
  exact hbd.congr_of_eventuallyEq hEq

private lemma rhs_weightedMomentum_ge {γ τ M σ_tilde : ℝ} {T : WithTop ℝ} {ρ u S : ℝ → ℝ → ℝ}
    (hγ : 1 < γ) (hτ : 0 < τ) (hM : 0 < M) (hσt : charSpeed γ τ 1 ≤ σ_tilde)
    (hsol : IsC1BoundedSolOn γ τ T ρ u S)
    (hinit : ∀ x : ℝ, M ≤ |x| → ρ 0 x = 1 ∧ u 0 x = 0 ∧ S 0 x = 0)
    (hmass : 0 ≤ totalExcessMass ρ 0)
    {t : ℝ} (ht : t ∈ TauCeti.quasilinearTimeDom T) :
    (∫ x : ℝ, ρ t x * u t x ^ 2) - (1 / 2) * (∫ x : ℝ, S t x ^ 2) - (M + σ_tilde * t) ≤
      (∫ x : ℝ, ρ t x * u t x ^ 2) + (∫ x : ℝ, (pressure γ (ρ t x) - 1)) - ∫ x : ℝ, S t x := by
  have hp_nn := integral_pressure_sub_one_nonneg hγ hτ hM hsol hinit hmass ht
  have hσ_pos := charSpeed_pos (by linarith : 0 < γ) hτ one_pos
  set r : ℝ := M + σ_tilde * t
  have hr : 0 ≤ r := by dsimp [r]; nlinarith [nonneg_of_mem_dom ht, hσ_pos, hσt]
  have hS_supp : ∀ x, r ≤ |x| → S t x = 0 := fun x hx ↦
    (support_at_time hγ hτ hM hσt hsol hinit ht hx).2.2
  have hS_cont : Continuous (fun x ↦ S t x) := continuous_slice hsol.S_c1 ht
  have hS_int : ∫ x : ℝ, S t x = ∫ x in (-r)..r, S t x :=
    integral_eq_intervalIntegral_of_zero_outside hr hS_supp
  have hS2_int : ∫ x : ℝ, S t x ^ 2 = ∫ x in (-r)..r, S t x ^ 2 :=
    integral_eq_intervalIntegral_of_zero_outside hr fun x hx ↦ by rw [hS_supp x hx]; ring
  have hS2_ii : IntervalIntegrable (fun x ↦ S t x ^ 2) volume (-r) r :=
    (hS_cont.pow 2).continuousOn.intervalIntegrable
  have hyoung : ∫ x in (-r)..r, S t x ≤ ∫ x in (-r)..r, ((1 / 2 : ℝ) * S t x ^ 2 + 1 / 2) :=
    intervalIntegral.integral_mono_on (by linarith) hS_cont.continuousOn.intervalIntegrable
      ((hS2_ii.const_mul (1 / 2 : ℝ)).add intervalIntegrable_const)
      fun x _ ↦ by nlinarith [sq_nonneg (S t x - 1)]
  rw [intervalIntegral.integral_add (hS2_ii.const_mul (1 / 2 : ℝ)) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hyoung
  have hlen : (r - -r) * (1 / 2 : ℝ) = r := by ring
  rw [hlen, ← hS_int, ← hS2_int] at hyoung
  linarith

/-- Lower bound on the time derivative of `weightedMomentum ρ u` via pressure convexity and
Young's inequality on the stress term. -/
theorem deriv_weightedMomentum_ge {γ τ M σ_tilde : ℝ} {T : WithTop ℝ} {ρ u S : ℝ → ℝ → ℝ}
    (hγ : 1 < γ) (hτ : 0 < τ) (hM : 0 < M) (hσt : charSpeed γ τ 1 ≤ σ_tilde)
    (hsol : IsC1BoundedSolOn γ τ T ρ u S)
    (hinit : ∀ x : ℝ, M ≤ |x| → ρ 0 x = 1 ∧ u 0 x = 0 ∧ S 0 x = 0)
    (hmass : 0 ≤ totalExcessMass ρ 0)
    {t : ℝ} (ht_pos : 0 < t) (ht : t ∈ TauCeti.quasilinearTimeDom T) :
    (∫ x : ℝ, ρ t x * u t x ^ 2) - (1 / 2) * (∫ x : ℝ, S t x ^ 2) - (M + σ_tilde * t) ≤
      deriv (weightedMomentum ρ u) t := by
  obtain ⟨t₀, ht₀, htt₀⟩ := exists_gt_mem_dom ht
  rw [(hasDerivAt_weightedMomentum hγ hτ hM hsol hinit ht₀ ⟨ht_pos, htt₀⟩).deriv]
  exact rhs_weightedMomentum_ge hγ hτ hM hσt hsol hinit hmass ht

/-- Cauchy–Schwarz and mass-conservation upper bound on `(weightedMomentum ρ u t) ^ 2`. -/
theorem weightedMomentum_sq_le {γ τ M σ_tilde : ℝ} {T : WithTop ℝ}
    {ρ₀ : ℝ → ℝ} {ρ u S : ℝ → ℝ → ℝ}
    (hγ : 1 < γ) (hτ : 0 < τ) (hM : 0 < M) (hσt : charSpeed γ τ 1 ≤ σ_tilde)
    (hsol : IsC1BoundedSolOn γ τ T ρ u S)
    (hρ₀ : ∀ x : ℝ, ρ 0 x = ρ₀ x)
    (hinit : ∀ x : ℝ, M ≤ |x| → ρ 0 x = 1 ∧ u 0 x = 0 ∧ S 0 x = 0)
    {t : ℝ} (ht : t ∈ TauCeti.quasilinearTimeDom T) :
    (weightedMomentum ρ u t) ^ 2 ≤
      2 * (M + σ_tilde * t) ^ 3 * sSup (Set.range ρ₀) * (∫ x : ℝ, ρ t x * u t x ^ 2) := by
  have hσ_pos := charSpeed_pos (by linarith : 0 < γ) hτ one_pos
  set r : ℝ := M + σ_tilde * t
  have hr : 0 ≤ r := by dsimp [r]; nlinarith [nonneg_of_mem_dom ht, hσ_pos, hσt]
  have h0_dom : (0 : ℝ) ∈ TauCeti.quasilinearTimeDom T :=
    TauCeti.mem_quasilinearTimeDom_iff.mpr ⟨le_rfl, hsol.pos_T⟩
  have hρ_cont : Continuous (fun x ↦ ρ t x) := continuous_slice hsol.rho_c1 ht
  have hu_cont : Continuous (fun x ↦ u t x) := continuous_slice hsol.u_c1 ht
  have hρ₀_cont : Continuous ρ₀ := by
    rw [show ρ₀ = fun x ↦ ρ 0 x from funext fun x ↦ (hρ₀ x).symm]
    exact continuous_slice hsol.rho_c1 h0_dom
  have hF_box : weightedMomentum ρ u t =
      ∫ x in (-r)..r, (x * Real.sqrt (ρ t x)) * (Real.sqrt (ρ t x) * u t x) := by
    rw [weightedMomentum_apply, integral_eq_intervalIntegral_of_zero_outside hr fun x hx ↦ by
      rw [(support_at_time hγ hτ hM hσt hsol hinit ht hx).2.1, mul_zero] ]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have hnn := (hsol.rho_pos t (TauCeti.mem_quasilinearTimeDom_iff.mp ht) x).le
    rw [show x * Real.sqrt (ρ t x) * (Real.sqrt (ρ t x) * u t x) =
      x * (Real.sqrt (ρ t x) * Real.sqrt (ρ t x)) * u t x by ring, Real.mul_self_sqrt hnn]
  have hcs := sq_intervalIntegral_mul_le (a := fun x ↦ x * Real.sqrt (ρ t x))
    (b := fun x ↦ Real.sqrt (ρ t x) * u t x) hr
    (continuous_id.mul (Real.continuous_sqrt.comp hρ_cont)).continuousOn
    ((Real.continuous_sqrt.comp hρ_cont).mul hu_cont).continuousOn
  rw [← hF_box] at hcs
  have h1 : ∫ x in (-r)..r, (x * Real.sqrt (ρ t x)) ^ 2 = ∫ x in (-r)..r, x ^ 2 * ρ t x :=
    intervalIntegral.integral_congr fun x _ ↦ by
      rw [mul_pow, Real.sq_sqrt (hsol.rho_pos t (TauCeti.mem_quasilinearTimeDom_iff.mp ht) x).le]
  have h2 : ∫ x in (-r)..r, (Real.sqrt (ρ t x) * u t x) ^ 2 = ∫ x : ℝ, ρ t x * u t x ^ 2 := by
    rw [integral_eq_intervalIntegral_of_zero_outside hr fun x hx ↦ by
      rw [(support_at_time hγ hτ hM hσt hsol hinit ht hx).2.1]; ring]
    exact intervalIntegral.integral_congr fun x _ ↦ by
      rw [mul_pow, Real.sq_sqrt (hsol.rho_pos t (TauCeti.mem_quasilinearTimeDom_iff.mp ht) x).le]
  rw [h1, h2] at hcs
  have hmass_eq : ∫ x in (-r)..r, ρ t x = ∫ x in (-r)..r, ρ₀ x := by
    have hm := totalExcessMass_eq_zero hγ hτ hM hsol hinit ht
    rw [totalExcessMass_apply, totalExcessMass_apply,
      integral_eq_intervalIntegral_of_zero_outside hr fun x hx ↦ by
        rw [(support_at_time hγ hτ hM hσt hsol hinit ht hx).1, sub_self],
      integral_eq_intervalIntegral_of_zero_outside hr fun x hx ↦ by
        rw [(hinit x (by dsimp [r] at hx; nlinarith [nonneg_of_mem_dom ht, hσ_pos, hσt])).1,
          sub_self],
      intervalIntegral.integral_sub hρ_cont.continuousOn.intervalIntegrable
        intervalIntegrable_const,
      intervalIntegral.integral_sub
        (continuous_slice hsol.rho_c1 h0_dom).continuousOn.intervalIntegrable
        intervalIntegrable_const] at hm
    have heq0 : ∫ x in (-r)..r, ρ 0 x = ∫ x in (-r)..r, ρ₀ x :=
      intervalIntegral.integral_congr fun x _ ↦ hρ₀ x
    linarith
  have hsup := bddAbove_and_one_le_sSup hM hρ₀_cont fun x hx ↦ by rw [← hρ₀ x]; exact (hinit x hx).1
  have hρ_le : ∫ x in (-r)..r, x ^ 2 * ρ t x ≤ 2 * r ^ 3 * sSup (Set.range ρ₀) := by
    have hstep1 : ∫ x in (-r)..r, x ^ 2 * ρ t x ≤ ∫ x in (-r)..r, r ^ 2 * ρ t x :=
      intervalIntegral.integral_mono_on (by linarith)
        ((continuous_pow 2).mul hρ_cont).continuousOn.intervalIntegrable
        (continuous_const.mul hρ_cont).continuousOn.intervalIntegrable fun x hx ↦ by
          have hnn := (hsol.rho_pos t (TauCeti.mem_quasilinearTimeDom_iff.mp ht) x).le
          have hx2 : x ^ 2 ≤ r ^ 2 := by nlinarith [hx.1, hx.2]
          exact mul_le_mul_of_nonneg_right hx2 hnn
    have hstep2 : ∫ x in (-r)..r, ρ₀ x ≤ ∫ _ in (-r)..r, sSup (Set.range ρ₀) :=
      intervalIntegral.integral_mono_on (by linarith) hρ₀_cont.continuousOn.intervalIntegrable
        intervalIntegrable_const fun x _ ↦ hsup.2 x
    rw [intervalIntegral.integral_const_mul, hmass_eq] at hstep1
    rw [intervalIntegral.integral_const, smul_eq_mul] at hstep2
    calc ∫ x in (-r)..r, x ^ 2 * ρ t x
        ≤ r ^ 2 * ∫ x in (-r)..r, ρ₀ x := hstep1
      _ ≤ r ^ 2 * ((r - -r) * sSup (Set.range ρ₀)) :=
          mul_le_mul_of_nonneg_left hstep2 (sq_nonneg r)
      _ = 2 * r ^ 3 * sSup (Set.range ρ₀) := by ring
  have hkin_nn : 0 ≤ ∫ x : ℝ, ρ t x * u t x ^ 2 :=
    integral_nonneg fun x ↦ mul_nonneg
      (hsol.rho_pos t (TauCeti.mem_quasilinearTimeDom_iff.mp ht) x).le (sq_nonneg _)
  exact hcs.trans (mul_le_mul_of_nonneg_right hρ_le hkin_nn)

private lemma integral_S_sq_time_le_of_cont {γ τ M : ℝ} {T : WithTop ℝ}
    {ρ₀ S₀ : ℝ → ℝ} {ρ u S : ℝ → ℝ → ℝ}
    (hγ : 1 < γ) (hτ : 0 < τ) (hM : 0 < M)
    (hsol : IsC1BoundedSolOn γ τ T ρ u S)
    (hρ₀_cont : Continuous ρ₀) (hS₀_cont : Continuous S₀)
    (hinit : ∀ x : ℝ, ρ 0 x = ρ₀ x ∧ S 0 x = S₀ x)
    (hsupp : ∀ x : ℝ, M ≤ |x| → ρ 0 x = 1 ∧ u 0 x = 0 ∧ S 0 x = 0)
    {t : ℝ} (ht : t ∈ TauCeti.quasilinearTimeDom T) :
    ∫ s in (0 : ℝ)..t, (∫ x : ℝ, S s x ^ 2) ≤
      initialRelativeEntropy γ τ ρ₀ S₀ + (sSup (Set.range ρ₀) / 2) * (∫ x : ℝ, u 0 x ^ 2) := by
  let A : ℝ := M + charSpeed γ τ 1 * t + 1
  have hσ := charSpeed_pos (by linarith : 0 < γ) hτ one_pos
  have hA : 0 ≤ A := by dsimp [A]; nlinarith [nonneg_of_mem_dom ht, hσ]
  have h0_dom : (0 : ℝ) ∈ TauCeti.quasilinearTimeDom T :=
    TauCeti.mem_quasilinearTimeDom_iff.mpr ⟨le_rfl, hsol.pos_T⟩
  have hent_box : ∀ s ∈ Icc 0 t,
      totalEntropy γ τ ρ u S s = ∫ x in (-A)..A, entropyDensity γ τ 1 (ρ s x) (u s x) (S s x) :=
    fun s hs ↦ by
      rw [totalEntropy_apply]
      exact integral_eq_intervalIntegral_of_zero_outside hA fun x hx ↦ by
        obtain ⟨h1, h2, h3⟩ := support_on_box hγ hτ hM hsol hsupp ht hs hx
        rw [h1, h2, h3, entropyDensity_apply, pressure_apply, Real.one_rpow]; ring
  have hS2_box : ∀ s ∈ Icc 0 t, (∫ x : ℝ, S s x ^ 2) = ∫ x in (-A)..A, S s x ^ 2 := fun s hs ↦
    integral_eq_intervalIntegral_of_zero_outside hA fun x hx ↦ by
      rw [(support_on_box hγ hτ hM hsol hsupp ht hs hx).2.2]; ring
  have hp_dom_c1 : ContDiffOn ℝ 1 (Function.uncurry fun s x ↦ pressure γ (ρ s x))
      ({r : ℝ | 0 ≤ r ∧ (r : WithTop ℝ) < T} ×ˢ univ) := by
    simpa only [Function.uncurry_def, pressure_apply] using
      hsol.rho_c1.rpow_const_of_ne (p := γ) fun p hp ↦ (hsol.rho_pos p.1 hp.1 p.2).ne'
  have hent_c1 : ContDiffOn ℝ 1
      (Function.uncurry fun s x ↦ entropyDensity γ τ 1 (ρ s x) (u s x) (S s x))
      ({r : ℝ | 0 ≤ r ∧ (r : WithTop ℝ) < T} ×ˢ univ) := by
    have heq : (Function.uncurry fun s x ↦ entropyDensity γ τ 1 (ρ s x) (u s x) (S s x)) =
        fun p : ℝ × ℝ ↦ (pressure γ (ρ p.1 p.2) - pressure γ 1 - γ * (ρ p.1 p.2 - 1)) / (γ - 1) +
          τ * ρ p.1 p.2 * S p.1 p.2 ^ 2 / 2 + ρ p.1 p.2 * u p.1 p.2 ^ 2 / 2 := by
      ext ⟨s, x⟩; simp [entropyDensity_apply]
    rw [heq]
    have hρ1 := hsol.rho_c1.sub (contDiffOn_const (c := (1 : ℝ)))
    exact ((((hp_dom_c1.sub (contDiffOn_const (c := pressure γ 1))).sub
      ((contDiffOn_const (c := γ)).mul hρ1)).div_const (γ - 1)).add
      ((((contDiffOn_const (c := τ)).mul hsol.rho_c1).mul (hsol.S_c1.pow 2)).div_const 2)).add
      ((hsol.rho_c1.mul (hsol.u_c1.pow 2)).div_const 2)
  have hsub : Icc 0 t ×ˢ Icc (-A) A ⊆ {r : ℝ | 0 ≤ r ∧ (r : WithTop ℝ) < T} ×ˢ univ :=
    Set.prod_mono (fun _ hs ↦ mem_dom_of_le ht hs) (subset_univ _)
  have hent_cont : ContinuousOn (totalEntropy γ τ ρ u S) (Icc 0 t) :=
    (continuousOn_box_integral hA (hent_c1.continuousOn.mono hsub)).congr fun s hs ↦ hent_box s hs
  have hS2_cont : ContinuousOn (fun s ↦ ∫ x : ℝ, S s x ^ 2) (Icc 0 t) :=
    (continuousOn_box_integral hA ((hsol.S_c1.continuousOn.mono hsub).pow 2)).congr
      fun s hs ↦ hS2_box s hs
  have hderiv : ∀ s ∈ Ioo 0 t,
      HasDerivAt (totalEntropy γ τ ρ u S) (-(∫ x : ℝ, S s x ^ 2)) s := fun s hs ↦ by
    have hΩ : IsOpen (Ioo 0 t ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
    have hnd := isNonDivFormSol_of_isC1BoundedSolOn ht hsol
    have hsub_oo : Ioo 0 t ×ˢ (univ : Set ℝ) ⊆ {r : ℝ | 0 ≤ r ∧ (r : WithTop ℝ) < T} ×ˢ univ :=
      Set.prod_mono (fun _ hr ↦ mem_dom_of_Ioo ht hr) Subset.rfl
    have hent_oo := hent_c1.mono hsub_oo
    have hbd := hasDerivAt_box_integral (A := A) hs
      (hent_oo.mono (Set.prod_mono Subset.rfl (subset_univ [[-A, A]])))
      (fun x _ ↦ hasDerivAt_fst_open hΩ hent_oo ⟨hs, trivial⟩)
      (continuous_deriv_fst_open hs hent_oo).continuousOn
    have hEq : totalEntropy γ τ ρ u S =ᶠ[𝓝 s]
        fun r ↦ ∫ x in (-A)..A, entropyDensity γ τ 1 (ρ r x) (u r x) (S r x) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs) fun r hr ↦ hent_box r ⟨hr.1.le, hr.2.le⟩
    have hflux_c1 : ContDiffOn ℝ 1
        (Function.uncurry fun r x ↦ entropyFlux γ τ (ρ r x) (u r x) (S r x)) (Ioo 0 t ×ˢ univ) := by
      have heq : (Function.uncurry fun r x ↦ entropyFlux γ τ (ρ r x) (u r x) (S r x)) =
          fun p : ℝ × ℝ ↦ γ / (γ - 1) * u p.1 p.2 * pressure γ (ρ p.1 p.2) -
            γ / (γ - 1) * ρ p.1 p.2 * u p.1 p.2 + ρ p.1 p.2 * u p.1 p.2 ^ 3 / 2 +
            τ * ρ p.1 p.2 * u p.1 p.2 * S p.1 p.2 ^ 2 / 2 - u p.1 p.2 * S p.1 p.2 := by
        ext ⟨r, x⟩; simp [entropyFlux_apply]
      rw [heq]
      exact ((((((contDiffOn_const (c := γ / (γ - 1))).mul hnd.contDiff_u).mul
        (hp_dom_c1.mono hsub_oo)).sub
        (((contDiffOn_const (c := γ / (γ - 1))).mul hnd.contDiff_ρ).mul hnd.contDiff_u)).add
        ((hnd.contDiff_ρ.mul (hnd.contDiff_u.pow 3)).div_const 2)).add
        (((((contDiffOn_const (c := τ)).mul hnd.contDiff_ρ).mul hnd.contDiff_u).mul
          (hnd.contDiff_S.pow 2)).div_const 2)).sub (hnd.contDiff_u.mul hnd.contDiff_S)
    have hflux_int : ∫ x in (-A)..A,
        deriv (fun y ↦ entropyFlux γ τ (ρ s y) (u s y) (S s y)) x = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun y ↦ entropyFlux γ τ (ρ s y) (u s y) (S s y))
        (fun x _ ↦ hasDerivAt_snd_open hΩ hflux_c1 ⟨hs, trivial⟩)
        (continuous_deriv_snd_open hs hflux_c1).continuousOn.intervalIntegrable]
      have hAp := support_on_box hγ hτ hM hsol hsupp ht ⟨hs.1.le, hs.2.le⟩
        (by rw [abs_of_nonneg hA])
      have hnAp := support_on_box hγ hτ hM hsol hsupp ht ⟨hs.1.le, hs.2.le⟩
        (by rw [abs_neg, abs_of_nonneg hA])
      rw [hAp.1, hAp.2.1, hAp.2.2, hnAp.1, hnAp.2.1, hnAp.2.2, entropyFlux_apply]; ring
    have hval : ∫ x in (-A)..A,
        deriv (fun r ↦ entropyDensity γ τ 1 (ρ r x) (u r x) (S r x)) s = -(∫ x : ℝ, S s x ^ 2) := by
      have hcongr : ∫ x in (-A)..A,
          deriv (fun r ↦ entropyDensity γ τ 1 (ρ r x) (u r x) (S r x)) s =
          ∫ x in (-A)..A,
            (-deriv (fun y ↦ entropyFlux γ τ (ρ s y) (u s y) (S s y)) x - S s x ^ 2) :=
        intervalIntegral.integral_congr fun x _ ↦ by
          have hdiss := entropyDissipation_eq_zero (ρ_bar := 1) hγ hΩ hnd (p := (s, x))
            ⟨hs, trivial⟩
          linarith
      have hflux_neg_ii : IntervalIntegrable
          (fun x ↦ -deriv (fun y ↦ entropyFlux γ τ (ρ s y) (u s y) (S s y)) x) volume (-A) A :=
        (continuous_deriv_snd_open hs hflux_c1).continuousOn.intervalIntegrable.neg
      have hs_dom : s ∈ TauCeti.quasilinearTimeDom T :=
        TauCeti.mem_quasilinearTimeDom_iff.mpr (mem_dom_of_Ioo ht hs)
      have hS2_s_ii : IntervalIntegrable (fun x ↦ S s x ^ 2) volume (-A) A :=
        ((continuous_slice hsol.S_c1 hs_dom).pow 2).continuousOn.intervalIntegrable
      rw [hcongr, intervalIntegral.integral_sub hflux_neg_ii hS2_s_ii,
        intervalIntegral.integral_neg, hflux_int, neg_zero, zero_sub,
        ← hS2_box s ⟨hs.1.le, hs.2.le⟩]
    rw [hval] at hbd
    exact hbd.congr_of_eventuallyEq hEq
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (nonneg_of_mem_dom ht) hent_cont
    hderiv (hS2_cont.neg.intervalIntegrable_of_Icc (nonneg_of_mem_dom ht))
  rw [intervalIntegral.integral_neg] at hftc
  have hent_t_nn : 0 ≤ totalEntropy γ τ ρ u S t := by
    rw [totalEntropy_apply]
    refine integral_nonneg fun x ↦ ?_
    change 0 ≤ entropyDensity γ τ 1 (ρ t x) (u t x) (S t x)
    rw [entropyDensity_apply, pressure_apply, pressure_apply, Real.one_rpow]
    have hρp := hsol.rho_pos t (TauCeti.mem_quasilinearTimeDom_iff.mp ht) x
    have hconv := pressure_sub_linear_one_nonneg hγ hρp
    rw [pressure_apply] at hconv
    have h1 : 0 ≤ (ρ t x ^ γ - 1 - γ * (ρ t x - 1)) / (γ - 1) :=
      div_nonneg hconv (by linarith)
    have h2 : 0 ≤ τ * ρ t x * S t x ^ 2 / 2 := by positivity
    have h3 : 0 ≤ ρ t x * u t x ^ 2 / 2 := by positivity
    linarith
  have hS_le_0 : ∫ s in (0 : ℝ)..t, (∫ x : ℝ, S s x ^ 2) ≤ totalEntropy γ τ ρ u S 0 := by linarith
  have hρ₀_pos : ∀ x, 0 < ρ₀ x := fun x ↦ by
    rw [← (hinit x).1]; exact hsol.rho_pos 0 (TauCeti.mem_quasilinearTimeDom_iff.mp h0_dom) x
  have hrel_cont : Continuous (fun x ↦
      (pressure γ (ρ₀ x) - 1 - γ * (ρ₀ x - 1)) / (γ - 1) + τ * ρ₀ x * S₀ x ^ 2 / 2) := by
    have hpc : Continuous (fun x ↦ ρ₀ x ^ γ) :=
      hρ₀_cont.rpow_const fun x ↦ Or.inl (hρ₀_pos x).ne'
    have h1 : Continuous (fun x ↦ (pressure γ (ρ₀ x) - 1 - γ * (ρ₀ x - 1)) / (γ - 1)) := by
      simp only [pressure_apply]
      exact ((hpc.sub continuous_const).sub
        (continuous_const.mul (hρ₀_cont.sub continuous_const))).div_const (γ - 1)
    exact h1.add (((continuous_const.mul hρ₀_cont).mul (hS₀_cont.pow 2)).div_const 2)
  have hrel_int : Integrable (fun x ↦
      (pressure γ (ρ₀ x) - 1 - γ * (ρ₀ x - 1)) / (γ - 1) + τ * ρ₀ x * S₀ x ^ 2 / 2) :=
    integrable_of_continuous_zero_outside hrel_cont fun x hx ↦ by
      have hs := hsupp x hx
      rw [← (hinit x).1, ← (hinit x).2, hs.1, hs.2.2, pressure_apply, Real.one_rpow]; ring
  have hu0_cont : Continuous (fun x ↦ u 0 x) := continuous_slice hsol.u_c1 h0_dom
  have hkin0_int : Integrable (fun x ↦ ρ₀ x * u 0 x ^ 2 / 2) :=
    integrable_of_continuous_zero_outside ((hρ₀_cont.mul (hu0_cont.pow 2)).div_const 2)
      fun x hx ↦ by rw [(hsupp x hx).2.1]; ring
  have hu02_int : Integrable (fun x ↦ u 0 x ^ 2) :=
    integrable_of_continuous_zero_outside (hu0_cont.pow 2) fun x hx ↦ by
      rw [(hsupp x hx).2.1]; ring
  have hent0_eq : totalEntropy γ τ ρ u S 0 =
      initialRelativeEntropy γ τ ρ₀ S₀ + ∫ x : ℝ, ρ₀ x * u 0 x ^ 2 / 2 := by
    rw [totalEntropy_apply, initialRelativeEntropy_apply, ← integral_add hrel_int hkin0_int]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [(hinit x).1, (hinit x).2, entropyDensity_apply, pressure_apply, pressure_apply,
      Real.one_rpow]
  have hsup := bddAbove_and_one_le_sSup hM hρ₀_cont fun x hx ↦ by
    rw [← (hinit x).1]; exact (hsupp x hx).1
  have hkin0_le : ∫ x : ℝ, ρ₀ x * u 0 x ^ 2 / 2 ≤
      (sSup (Set.range ρ₀) / 2) * (∫ x : ℝ, u 0 x ^ 2) := by
    rw [← integral_const_mul]
    refine integral_mono hkin0_int (hu02_int.const_mul _) fun x ↦ ?_
    rw [show ρ₀ x * u 0 x ^ 2 / 2 = (ρ₀ x / 2) * u 0 x ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hsup.2 x) (by norm_num))
      (sq_nonneg _)
  linarith

/-- Time-integrated entropy dissipation bound controlling $\int_0^t \int_{\mathbb{R}} S^2\,dx\,ds$
by the initial relative entropy and kinetic energy. -/
theorem integral_S_sq_time_le {γ τ M : ℝ} {T : WithTop ℝ}
    {ρ₀ S₀ : ℝ → ℝ} {ρ u S : ℝ → ℝ → ℝ}
    (hγ : 1 < γ) (hτ : 0 < τ) (hM : 0 < M)
    (hsol : IsC1BoundedSolOn γ τ T ρ u S)
    (hinit : ∀ x : ℝ, ρ 0 x = ρ₀ x ∧ S 0 x = S₀ x)
    (hsupp : ∀ x : ℝ, M ≤ |x| → ρ 0 x = 1 ∧ u 0 x = 0 ∧ S 0 x = 0)
    {t : ℝ} (ht : t ∈ TauCeti.quasilinearTimeDom T) :
    ∫ s in (0 : ℝ)..t, (∫ x : ℝ, S s x ^ 2) ≤
      initialRelativeEntropy γ τ ρ₀ S₀ + (sSup (Set.range ρ₀) / 2) * (∫ x : ℝ, u 0 x ^ 2) := by
  have h0_dom : (0 : ℝ) ∈ TauCeti.quasilinearTimeDom T :=
    TauCeti.mem_quasilinearTimeDom_iff.mpr ⟨le_rfl, hsol.pos_T⟩
  have hρ₀_cont : Continuous ρ₀ := by
    rw [show ρ₀ = fun x ↦ ρ 0 x from funext fun x ↦ (hinit x).1.symm]
    exact continuous_slice hsol.rho_c1 h0_dom
  have hS₀_cont : Continuous S₀ := by
    rw [show S₀ = fun x ↦ S 0 x from funext fun x ↦ (hinit x).2.symm]
    exact continuous_slice hsol.S_c1 h0_dom
  exact integral_S_sq_time_le_of_cont hγ hτ hM hsol hρ₀_cont hS₀_cont hinit hsupp ht

private lemma riccati_integrated_bound_of_cont {γ τ M σ_tilde c₁ c₂ c₃ : ℝ} {T : WithTop ℝ}
    {ρ₀ S₀ : ℝ → ℝ} {ρ u S : ℝ → ℝ → ℝ}
    (hγ : 1 < γ) (hτ : 0 < τ) (hM : 0 < M) (hσt : 0 < σ_tilde)
    (hσt_ge : charSpeed γ τ 1 ≤ σ_tilde)
    (hsol : IsC1BoundedSolOn γ τ T ρ u S)
    (hρ₀_cont : Continuous ρ₀) (hS₀_cont : Continuous S₀)
    (hinit : ∀ x : ℝ, ρ 0 x = ρ₀ x ∧ S 0 x = S₀ x)
    (hsupp : ∀ x : ℝ, M ≤ |x| → ρ 0 x = 1 ∧ u 0 x = 0 ∧ S 0 x = 0)
    (hmass : 0 ≤ totalExcessMass ρ 0)
    (hc₂ : c₂ = σ_tilde / M)
    (hc₃ : c₃ = (2 * sSup (Set.range ρ₀) * M ^ 3)⁻¹)
    (hc₁ : c₁ = 2 * c₂ / c₃)
    (hentropy : initialRelativeEntropy γ τ ρ₀ S₀ +
      (sSup (Set.range ρ₀) / 2) * (∫ x : ℝ, u 0 x ^ 2) ≤
      2 * σ_tilde * M ^ 2 * sSup (Set.range ρ₀))
    {t : ℝ} (ht : t ∈ TauCeti.quasilinearTimeDom T)
    (hF_ge : ∀ s ∈ Icc 0 t, c₁ ≤ weightedMomentum ρ u s)
    (hF_sq : ∀ s ∈ Icc 0 t,
      M * (1 + c₂ * s) ≤ c₃ / (2 * (1 + c₂ * s) ^ 3) * (weightedMomentum ρ u s) ^ 2) :
    -(c₃ / (4 * c₂ * (1 + c₂ * t) ^ 2)) + c₃ / (8 * c₂) ≤
      (weightedMomentum ρ u 0)⁻¹ - (weightedMomentum ρ u t)⁻¹ := by
  have ht_nn : 0 ≤ t := nonneg_of_mem_dom ht
  have hsup := bddAbove_and_one_le_sSup hM hρ₀_cont fun x hx ↦ by
    rw [← (hinit x).1]; exact (hsupp x hx).1
  have hsup_pos : 0 < sSup (Set.range ρ₀) := lt_of_lt_of_le one_pos hsup.1
  have hc₂_pos : 0 < c₂ := by rw [hc₂]; positivity
  have hc₃_pos : 0 < c₃ := by rw [hc₃]; positivity
  have hc₁_pos : 0 < c₁ := by rw [hc₁]; positivity
  let A : ℝ := M + charSpeed γ τ 1 * t + 1
  have hσ := charSpeed_pos (by linarith : 0 < γ) hτ one_pos
  have hA : 0 ≤ A := by dsimp [A]; nlinarith [ht_nn, hσ]
  let rhs : ℝ → ℝ := fun s ↦
    (∫ x : ℝ, ρ s x * u s x ^ 2) + (∫ x : ℝ, (pressure γ (ρ s x) - 1)) - ∫ x : ℝ, S s x
  have hsub : Icc 0 t ×ˢ Icc (-A) A ⊆ {r : ℝ | 0 ≤ r ∧ (r : WithTop ℝ) < T} ×ˢ univ :=
    Set.prod_mono (fun _ hs ↦ mem_dom_of_le ht hs) (subset_univ _)
  have hp_dom_cont : ContinuousOn (Function.uncurry fun s x ↦ pressure γ (ρ s x) - 1)
      (Icc 0 t ×ˢ Icc (-A) A) := by
    have hpc : ContDiffOn ℝ 1 (Function.uncurry fun s x ↦ pressure γ (ρ s x))
        ({r : ℝ | 0 ≤ r ∧ (r : WithTop ℝ) < T} ×ˢ univ) := by
      simpa only [Function.uncurry_def, pressure_apply] using
        hsol.rho_c1.rpow_const_of_ne (p := γ) fun p hp ↦ (hsol.rho_pos p.1 hp.1 p.2).ne'
    exact (hpc.continuousOn.mono hsub).sub continuousOn_const
  have hrhs_cont : ContinuousOn rhs (Icc 0 t) := by
    have h1 : ContinuousOn (fun s ↦ ∫ x : ℝ, ρ s x * u s x ^ 2) (Icc 0 t) :=
      (continuousOn_box_integral hA ((hsol.rho_c1.continuousOn.mono hsub).mul
        ((hsol.u_c1.continuousOn.mono hsub).pow 2))).congr fun s hs ↦
          integral_eq_intervalIntegral_of_zero_outside hA fun x hx ↦ by
            rw [(support_on_box hγ hτ hM hsol hsupp ht hs hx).2.1]; ring
    have h2 : ContinuousOn (fun s ↦ ∫ x : ℝ, (pressure γ (ρ s x) - 1)) (Icc 0 t) :=
      (continuousOn_box_integral hA hp_dom_cont).congr fun s hs ↦
        integral_eq_intervalIntegral_of_zero_outside hA fun x hx ↦ by
          rw [(support_on_box hγ hτ hM hsol hsupp ht hs hx).1, pressure_apply,
            Real.one_rpow, sub_self]
    have h3 : ContinuousOn (fun s ↦ ∫ x : ℝ, S s x) (Icc 0 t) :=
      (continuousOn_box_integral hA (hsol.S_c1.continuousOn.mono hsub)).congr fun s hs ↦
        integral_eq_intervalIntegral_of_zero_outside hA fun x hx ↦
          (support_on_box hγ hτ hM hsol hsupp ht hs hx).2.2
    exact (h1.add h2).sub h3
  have hF_cont := continuousOn_weightedMomentum hγ hτ hM hsol hsupp ht
  have hF_pos : ∀ s ∈ Icc 0 t, 0 < weightedMomentum ρ u s := fun s hs ↦
    hc₁_pos.trans_le (hF_ge s hs)
  have hinv_cont : ContinuousOn (fun s ↦ -(weightedMomentum ρ u s)⁻¹) (Icc 0 t) :=
    (hF_cont.inv₀ fun s hs ↦ (hF_pos s hs).ne').neg
  have hinv_deriv : ∀ s ∈ Ioo 0 t,
      HasDerivAt (fun r ↦ -(weightedMomentum ρ u r)⁻¹)
        (rhs s / (weightedMomentum ρ u s) ^ 2) s := fun s hs ↦ by
    have hdF := hasDerivAt_weightedMomentum hγ hτ hM hsol hsupp ht hs
    have hne : weightedMomentum ρ u s ≠ 0 := (hF_pos s ⟨hs.1.le, hs.2.le⟩).ne'
    exact ((hdF.inv hne).neg.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by dsimp only [rhs]; ring)
  have hquot_int : IntervalIntegrable (fun s ↦ rhs s / (weightedMomentum ρ u s) ^ 2) volume 0 t :=
    (hrhs_cont.div (hF_cont.pow 2) fun s hs ↦
      pow_ne_zero 2 (hF_pos s hs).ne').intervalIntegrable_of_Icc ht_nn
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht_nn hinv_cont hinv_deriv
    hquot_int
  have hS2_cont : ContinuousOn (fun s ↦ ∫ x : ℝ, S s x ^ 2) (Icc 0 t) :=
    (continuousOn_box_integral hA ((hsol.S_c1.continuousOn.mono hsub).pow 2)).congr fun s hs ↦
      integral_eq_intervalIntegral_of_zero_outside hA fun x hx ↦ by
        rw [(support_on_box hγ hτ hM hsol hsupp ht hs hx).2.2]; ring
  have hriccati_pt : ∀ s ∈ Icc 0 t,
      c₃ / (2 * (1 + c₂ * s) ^ 3) - (1 / (2 * c₁ ^ 2)) * (∫ x : ℝ, S s x ^ 2) ≤
        rhs s / (weightedMomentum ρ u s) ^ 2 := fun s hs ↦ by
    have hs_dom : s ∈ TauCeti.quasilinearTimeDom T :=
      TauCeti.mem_quasilinearTimeDom_iff.mpr (mem_dom_of_le ht hs)
    have hge1 := rhs_weightedMomentum_ge hγ hτ hM hσt_ge hsol hsupp hmass hs_dom
    have hsq := weightedMomentum_sq_le hγ hτ hM hσt_ge hsol (fun x ↦ (hinit x).1) hsupp hs_dom
    have hlin : M + σ_tilde * s = M * (1 + c₂ * s) := by rw [hc₂]; field_simp [hM.ne']
    have h1cs_pos : 0 < 1 + c₂ * s := by nlinarith [hs.1, hc₂_pos]
    have hcoeff : 2 * (M + σ_tilde * s) ^ 3 * sSup (Set.range ρ₀) = (1 + c₂ * s) ^ 3 / c₃ := by
      rw [hlin, hc₃]; field_simp [hM.ne', hsup_pos.ne']
    rw [hcoeff] at hsq
    have hkin_ge : c₃ / (1 + c₂ * s) ^ 3 * (weightedMomentum ρ u s) ^ 2 ≤
        ∫ x : ℝ, ρ s x * u s x ^ 2 := by
      have hpos : 0 < (1 + c₂ * s) ^ 3 / c₃ := by positivity
      have hdiv : (weightedMomentum ρ u s) ^ 2 / ((1 + c₂ * s) ^ 3 / c₃) ≤
          ∫ x : ℝ, ρ s x * u s x ^ 2 := by
        rw [div_le_iff₀ hpos, mul_comm]; exact hsq
      calc c₃ / (1 + c₂ * s) ^ 3 * (weightedMomentum ρ u s) ^ 2
          = (weightedMomentum ρ u s) ^ 2 / ((1 + c₂ * s) ^ 3 / c₃) := by
            field_simp [h1cs_pos.ne', hc₃_pos.ne']
        _ ≤ ∫ x : ℝ, ρ s x * u s x ^ 2 := hdiv
    have hFs_ge := hF_ge s hs
    have hFs_pos := hF_pos s hs
    have hFs_sq_ge : c₁ ^ 2 ≤ (weightedMomentum ρ u s) ^ 2 := by nlinarith
    have hS2_nn : 0 ≤ ∫ x : ℝ, S s x ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
    have hF_ap := hF_sq s hs
    have hrhs_lb : c₃ / (2 * (1 + c₂ * s) ^ 3) * (weightedMomentum ρ u s) ^ 2 -
        (1 / 2) * (∫ x : ℝ, S s x ^ 2) ≤ rhs s := by
      have hhalf : c₃ / (1 + c₂ * s) ^ 3 * (weightedMomentum ρ u s) ^ 2 =
          2 * (c₃ / (2 * (1 + c₂ * s) ^ 3) * (weightedMomentum ρ u s) ^ 2) := by
        field_simp [h1cs_pos.ne']
      dsimp only [rhs]; rw [hlin] at hge1; linarith
    have hinv_le : (1 / 2) * (∫ x : ℝ, S s x ^ 2) / (weightedMomentum ρ u s) ^ 2 ≤
        (1 / (2 * c₁ ^ 2)) * (∫ x : ℝ, S s x ^ 2) := by
      rw [show (1 / (2 * c₁ ^ 2)) * (∫ x : ℝ, S s x ^ 2) =
        (1 / 2) * (∫ x : ℝ, S s x ^ 2) / c₁ ^ 2 by ring]
      exact div_le_div_of_nonneg_left (by linarith) (sq_pos_of_pos hc₁_pos) hFs_sq_ge
    have hdiv_lb : (c₃ / (2 * (1 + c₂ * s) ^ 3) * (weightedMomentum ρ u s) ^ 2 -
        (1 / 2) * (∫ x : ℝ, S s x ^ 2)) / (weightedMomentum ρ u s) ^ 2 ≤
        rhs s / (weightedMomentum ρ u s) ^ 2 :=
      div_le_div_of_nonneg_right hrhs_lb (sq_nonneg _)
    rw [sub_div, mul_div_cancel_right₀ _ (pow_ne_zero 2 hFs_pos.ne')] at hdiv_lb
    linarith
  have hrat_cont : ContinuousOn (fun s ↦ c₃ / (2 * (1 + c₂ * s) ^ 3)) (Icc 0 t) :=
    continuousOn_const.div (continuousOn_const.mul
      ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).pow 3))
      fun s hs ↦ by
        have hpos : 0 < 1 + c₂ * s := by nlinarith [hs.1, hc₂_pos]
        positivity
  have hrat_int : IntervalIntegrable (fun s ↦ c₃ / (2 * (1 + c₂ * s) ^ 3)) volume 0 t :=
    hrat_cont.intervalIntegrable_of_Icc ht_nn
  have hS2_int : IntervalIntegrable (fun s ↦ ∫ x : ℝ, S s x ^ 2) volume 0 t :=
    hS2_cont.intervalIntegrable_of_Icc ht_nn
  have hmono := intervalIntegral.integral_mono_on ht_nn
    (hrat_int.sub (hS2_int.const_mul (1 / (2 * c₁ ^ 2)))) hquot_int hriccati_pt
  rw [intervalIntegral.integral_sub hrat_int (hS2_int.const_mul (1 / (2 * c₁ ^ 2))),
    intervalIntegral.integral_const_mul, hftc] at hmono
  have hprim : ∫ s in (0 : ℝ)..t, c₃ / (2 * (1 + c₂ * s) ^ 3) =
      -(c₃ / (4 * c₂ * (1 + c₂ * t) ^ 2)) + c₃ / (4 * c₂) := by
    have hd : ∀ s ∈ [[(0 : ℝ), t]],
        HasDerivAt (fun r ↦ -(c₃ / (4 * c₂ * (1 + c₂ * r) ^ 2)))
          (c₃ / (2 * (1 + c₂ * s) ^ 3)) s := fun s hs ↦ by
      rw [uIcc_of_le ht_nn] at hs
      have hpos : 0 < 1 + c₂ * s := by nlinarith [hs.1, hc₂_pos]
      have h1 : HasDerivAt (fun r ↦ 1 + c₂ * r) c₂ s := by
        simpa using ((hasDerivAt_id' s).const_mul c₂).const_add 1
      have h2 : HasDerivAt (fun r ↦ 4 * c₂ * (1 + c₂ * r) ^ 2)
          (4 * c₂ * (2 * (1 + c₂ * s) ^ 1 * c₂)) s := by
        simpa using (h1.pow 2).const_mul (4 * c₂)
      have hne : 4 * c₂ * (1 + c₂ * s) ^ 2 ≠ 0 := by positivity
      have h3 := ((h2.inv hne).const_mul c₃).neg
      refine (h3.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ by
        simp [div_eq_mul_inv])).congr_deriv ?_
      field_simp [hc₂_pos.ne', hpos.ne']; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (hrat_cont.intervalIntegrable_of_Icc ht_nn)]
    ring
  have hS_bound := integral_S_sq_time_le_of_cont hγ hτ hM hsol hρ₀_cont hS₀_cont hinit hsupp ht
  have hS_coeff : (1 / (2 * c₁ ^ 2)) * (2 * σ_tilde * M ^ 2 * sSup (Set.range ρ₀)) =
      c₃ / (8 * c₂) := by
    rw [hc₁, hc₂, hc₃]; field_simp [hM.ne', hσt.ne', hsup_pos.ne']; ring
  have hS_term : (1 / (2 * c₁ ^ 2)) * (∫ s in (0 : ℝ)..t, (∫ x : ℝ, S s x ^ 2)) ≤
      c₃ / (8 * c₂) := by
    calc (1 / (2 * c₁ ^ 2)) * (∫ s in (0 : ℝ)..t, (∫ x : ℝ, S s x ^ 2))
        ≤ (1 / (2 * c₁ ^ 2)) * (2 * σ_tilde * M ^ 2 * sSup (Set.range ρ₀)) :=
          mul_le_mul_of_nonneg_left (hS_bound.trans hentropy) (by positivity)
      _ = c₃ / (8 * c₂) := hS_coeff
  have hquarter : c₃ / (4 * c₂) = 2 * (c₃ / (8 * c₂)) := by field_simp [hc₂_pos.ne']; ring
  rw [hprim] at hmono
  linarith

/-- Integrated Riccati comparison inequality for `weightedMomentum ρ u` on `[0, t]` under the
bootstrap lower bounds. -/
theorem riccati_integrated_bound {γ τ M σ_tilde c₁ c₂ c₃ : ℝ} {T : WithTop ℝ}
    {ρ₀ S₀ : ℝ → ℝ} {ρ u S : ℝ → ℝ → ℝ}
    (hγ : 1 < γ) (hτ : 0 < τ) (hM : 0 < M) (hσt : 0 < σ_tilde)
    (hσt_ge : charSpeed γ τ 1 ≤ σ_tilde)
    (hsol : IsC1BoundedSolOn γ τ T ρ u S)
    (hinit : ∀ x : ℝ, ρ 0 x = ρ₀ x ∧ S 0 x = S₀ x)
    (hsupp : ∀ x : ℝ, M ≤ |x| → ρ 0 x = 1 ∧ u 0 x = 0 ∧ S 0 x = 0)
    (hmass : 0 ≤ totalExcessMass ρ 0)
    (hc₂ : c₂ = σ_tilde / M)
    (hc₃ : c₃ = (2 * sSup (Set.range ρ₀) * M ^ 3)⁻¹)
    (hc₁ : c₁ = 2 * c₂ / c₃)
    (hentropy : initialRelativeEntropy γ τ ρ₀ S₀ +
      (sSup (Set.range ρ₀) / 2) * (∫ x : ℝ, u 0 x ^ 2) ≤
      2 * σ_tilde * M ^ 2 * sSup (Set.range ρ₀))
    {t : ℝ} (ht : t ∈ TauCeti.quasilinearTimeDom T)
    (hF_ge : ∀ s ∈ Icc 0 t, c₁ ≤ weightedMomentum ρ u s)
    (hF_sq : ∀ s ∈ Icc 0 t,
      M * (1 + c₂ * s) ≤ c₃ / (2 * (1 + c₂ * s) ^ 3) * (weightedMomentum ρ u s) ^ 2) :
    -(c₃ / (4 * c₂ * (1 + c₂ * t) ^ 2)) + c₃ / (8 * c₂) ≤
      (weightedMomentum ρ u 0)⁻¹ - (weightedMomentum ρ u t)⁻¹ := by
  have h0_dom : (0 : ℝ) ∈ TauCeti.quasilinearTimeDom T :=
    TauCeti.mem_quasilinearTimeDom_iff.mpr ⟨le_rfl, hsol.pos_T⟩
  have hρ₀_cont : Continuous ρ₀ := by
    rw [show ρ₀ = fun x ↦ ρ 0 x from funext fun x ↦ (hinit x).1.symm]
    exact continuous_slice hsol.rho_c1 h0_dom
  have hS₀_cont : Continuous S₀ := by
    rw [show S₀ = fun x ↦ S 0 x from funext fun x ↦ (hinit x).2.symm]
    exact continuous_slice hsol.S_c1 h0_dom
  exact riccati_integrated_bound_of_cont hγ hτ hM hσt hσt_ge hsol hρ₀_cont hS₀_cont hinit hsupp
    hmass hc₂ hc₃ hc₁ hentropy ht hF_ge hF_sq

end Papers.arxiv_2202_05634
