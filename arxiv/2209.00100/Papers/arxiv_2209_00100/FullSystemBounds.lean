module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre-Emmanuel Jabin and Benoît Perthame,
   "Collective motion driven by nutrient consumption", arXiv:2209.00100 (staged 2022-08-31),
   https://arxiv.org/abs/2209.00100. Original paper copyright (c) 2022 the authors, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Papers.arxiv_2209_00100.ClassicalRegularity
public import Papers.arxiv_2209_00100.ClassicalUniqueness

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic.WholeLine

/-!
# A Priori Estimates for the Full Reaction-Diffusion System

Initial-data assumptions, classical $C^{1,2}$ solution regularity and existence bridges
(`exists_isClassicalFullSol`), heterogeneous Fisher--KPP logarithmic reformulation
(`\eqref{full:fund2}`), and uniform branch bounds (`\label{lm:wbd}`, `\eqref{boundweps0}`) for the
full coupled parabolic-ODE system of Jabin and Perthame (`arXiv:2209.00100`, Section 3). See
`FullSystemMassBounds.lean` for `\eqref{boundweps1}`, `\eqref{est:utimeint}`, and
`\eqref{bd:epsu}`, and `HopfColeBounds.lean` for `\eqref{eq:phieps}` and `\label{lm:bdphieps}`.

## Main declarations

- `IsFullInitAssump`, `IsBranchC2Assump`, `IsAssumption4`, `IsClassicalFullSol`: initial-data
  and classical $C^{1,2}((0, \infty) \times \mathbb{R})$ solution predicates with integrable
  $t^{-1/2}$ interior derivative bounds.
- `initAssump_lipschitz`, `IsDiffSol.shift_le_of_initAssump`,
  `IsDiffSol.abs_deriv_x_le_of_initAssump`, `IsDiffSol.abs_deriv_hopfCole_le_of_initAssump`,
  `IsDiffSol.isClassicalFullSol_of_initAssump`, `exists_isClassicalFullSol`: global classical
  existence, shift/gradient bounds, and Hopf--Cole growth bridge from `IsFullInitAssump`.
- `fullLogV`, `fullHopfCole`: logarithmic nutrient $w_\varepsilon = \ln v_\varepsilon$ and
  Hopf--Cole phase $\varphi_\varepsilon = \varepsilon \ln u_\varepsilon$.
- `IsClassicalFullSol.contDiff_fullLogV_x`, `IsClassicalFullSol.fullLogV_fisherKPP_pde`: spatial
  $C^2$ regularity and heterogeneous monostable Fisher--KPP identity (`\eqref{full:fund2}`).
- `IsDiffSol.fullLogV_le_branchPosOf`, `IsClassicalFullSol.fullLogV_lower_bound`,
  `IsClassicalFullSol.fullLogV_ge_branchNegOf_sub_sqrt`: uniform upper, lower, and
  $\sqrt{\varepsilon}$ nutrient bounds.

## Source correspondence

Reference: `NutrientConsume_dim1_29_8.tex` (`arXiv:2209.00100`),
Section 3 (`\label{sec:full}`, lines 269--386).

- `\eqref{assumption2}`, `\eqref{assumption3}`, `\eqref{assumption1}` — `IsFullInitAssump`.
- `\eqref{assumptionweps}`, `\eqref{assumption4}` — `IsBranchC2Assump`, `IsAssumption4`.
- `\eqref{full:fund2}` — `IsClassicalFullSol.fullLogV_fisherKPP_pde`.
- `\label{lm:wbd}` (`\eqref{boundweps0}`, `\eqref{assumption4}` bound) —
  `IsDiffSol.fullLogV_le_branchPosOf`, `IsClassicalFullSol.fullLogV_lower_bound`,
  `IsClassicalFullSol.fullLogV_ge_branchNegOf_sub_sqrt` (for `\eqref{boundweps1}`,
  `\eqref{est:utimeint}`, and `\eqref{bd:epsu}`, see `FullSystemMassBounds.lean` and
  `EntropyDissipationExplicit.lean`; for `\eqref{eq:phieps}` and `\label{lm:bdphieps}`, see
  `HopfColeBounds.lean`).

## Formalization notes

In Lemma 3 (`\label{lm:wbd}`, line 341), the lower bound on $w_\varepsilon = \ln v_\varepsilon$ is
printed as $0 < C \le w_\varepsilon(t, x)$; when $v_\varepsilon^0 < 1$, $w_\varepsilon < 0$, so the
uniform lower bound is $-C \le w_\varepsilon(t, x)$ (equivalently $0 < e^{-C} \le v_\varepsilon$).
Case-1 counterexamples for Lemma 3, `\eqref{assumptionweps}`, and global `\eqref{bd:epsu}` are
formalized in `FullSystemWitnesses.lean`.
-/

public section


namespace Papers.arxiv_2209_00100

open Filter Function MeasureTheory Metric Set TauCeti TauCeti.PDE
open scoped ENNReal Interval NNReal Topology

noncomputable section

/-! ### Initial data assumptions and classical $C^{1,2}((0,\infty)\times\mathbb{R})$ solutions -/

/-- Uniform initial-data assumptions `\eqref{assumption2}`, `\eqref{assumption3}`, and
`\eqref{assumption1}` for the full reaction-diffusion system (`arXiv:2209.00100`, Section 3). -/
@[expose]
def IsFullInitAssump (ε μ C₀ : ℝ) (u₀ v₀ : ℝ → ℝ) : Prop :=
  0 < ε ∧ 0 < μ ∧ 0 < C₀ ∧
  ContDiff ℝ 2 u₀ ∧ ContDiff ℝ 2 v₀ ∧
  (∀ x, 0 < u₀ x ∧ ε * u₀ x ≤ C₀) ∧
  Integrable u₀ ∧ ∫ x, u₀ x ≤ C₀ ∧
  (∀ x, 0 < v₀ x) ∧
  (∀ x, ε * deriv (deriv (fun y ↦ ε * Real.log (u₀ y))) x ≤ C₀) ∧
  (∀ x, |deriv (fun y ↦ ε * Real.log (u₀ y)) x| ≤ C₀) ∧
  (∀ x, -C₀ * (1 + |x|) ≤ ε * Real.log (u₀ x)) ∧
  (∀ x, ε * |deriv (deriv (fun y ↦ Real.log (v₀ y))) x| ≤ C₀) ∧
  (∀ x, |deriv (fun y ↦ Real.log (v₀ y)) x| + |Real.log (v₀ x)| ≤ C₀)

/-- Smooth branch regularity `\eqref{assumptionweps}` for $w^0_{\pm,\varepsilon}$. -/
@[expose]
def IsBranchC2Assump (ε μ C₀ : ℝ) (v₀ : ℝ → ℝ) : Prop :=
  let w₀ := fun x ↦ Real.log (v₀ x)
  let wn := fun x ↦ branchNegOf μ (w₀ x)
  let wp := fun x ↦ branchPosOf μ (w₀ x)
  ContDiff ℝ 2 wn ∧ ContDiff ℝ 2 wp ∧
  (∀ x, |wn x| ≤ C₀ ∧ |wp x| ≤ C₀) ∧
  (∀ x, |deriv wn x| ≤ C₀ ∧ |deriv wp x| ≤ C₀) ∧
  (∀ x, ε * |deriv (deriv wn) x| ≤ C₀ ∧ ε * |deriv (deriv wp) x| ≤ C₀)

/-- Definitional unfolding of `Papers.arxiv_2209_00100.IsBranchC2Assump`. -/
lemma isBranchC2Assump_iff (ε μ C₀ : ℝ) (v₀ : ℝ → ℝ) :
    IsBranchC2Assump ε μ C₀ v₀ ↔
      let w₀ := fun x ↦ Real.log (v₀ x)
      let wn := fun x ↦ branchNegOf μ (w₀ x)
      let wp := fun x ↦ branchPosOf μ (w₀ x)
      ContDiff ℝ 2 wn ∧ ContDiff ℝ 2 wp ∧
      (∀ x, |wn x| ≤ C₀ ∧ |wp x| ≤ C₀) ∧
      (∀ x, |deriv wn x| ≤ C₀ ∧ |deriv wp x| ≤ C₀) ∧
      (∀ x, ε * |deriv (deriv wn) x| ≤ C₀ ∧ ε * |deriv (deriv wp) x| ≤ C₀) :=
  Iff.rfl

/-- Additional barrier assumption `\eqref{assumption4}`:
$\varepsilon \partial_{xx}^2 (w_\varepsilon^0 - w_{-,\varepsilon}^0) + u_\varepsilon^0 \le C_4$. -/
@[expose]
def IsAssumption4 (ε μ C₄ : ℝ) (u₀ v₀ : ℝ → ℝ) : Prop :=
  ∀ x, ε * deriv (deriv (fun y ↦ Real.log (v₀ y) - branchNegOf μ (Real.log (v₀ y)))) x +
    u₀ x ≤ C₄

/-- Classical solution of `\eqref{eq:full}` on $[0, \infty) \times \mathbb{R}$ with spatial $C^2$
regularity for all $t \ge 0$, jointly continuous space-time derivatives on $(0, \infty) \times
\mathbb{R}$ (and $[0, \infty) \times \mathbb{R}$ for $\partial_x u_\varepsilon$), integrable
$t^{-1/2}$ derivative bounds on finite slabs $(0, T] \times \mathbb{R}$, and at-most-linear growth
of $\partial_x (\varepsilon \ln u_\varepsilon)$ in $x$. -/
@[expose]
def IsClassicalFullSol (ε μ : ℝ) (u₀ v₀ : ℝ → ℝ) (u v : ℝ → ℝ → ℝ) : Prop :=
  IsDiffSol ε μ u₀ v₀ u v ∧
  (∀ t ≥ 0, ContDiff ℝ 2 (u t)) ∧
  ContinuousOn (Function.uncurry fun t x ↦ deriv (fun s ↦ u s x) t) (Ioi 0 ×ˢ univ) ∧
  ContinuousOn (Function.uncurry fun t x ↦ deriv (u t) x) (Ici 0 ×ˢ univ) ∧
  ContinuousOn (Function.uncurry fun t x ↦ deriv (deriv (u t)) x) (Ioi 0 ×ˢ univ) ∧
  (∀ T > 0, ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Ioc 0 T, ∀ x,
    |deriv (u t) x| ≤ M ∧
    |deriv (deriv (u t)) x| ≤ M * (t ^ (-1 / 2 : ℝ) + 1) ∧
    |deriv (fun s ↦ u s x) t| ≤ M * (t ^ (-1 / 2 : ℝ) + 1)) ∧
  (∀ T > 0, ∃ β : ℝ, ∀ t ∈ Icc 0 T, ∀ x,
    |deriv (fun y ↦ ε * Real.log (u t y)) x| ≤ β * (1 + |x|))

/-- Logarithmic nutrient variable $w_\varepsilon(t, x) = \ln v_\varepsilon(t, x)$. -/
@[expose]
def fullLogV (v : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ := Real.log (v t x)

/-- Definitional unfolding of `Papers.arxiv_2209_00100.fullLogV`. -/
lemma fullLogV_def (v : ℝ → ℝ → ℝ) (t x : ℝ) : fullLogV v t x = Real.log (v t x) := rfl

/-- Hopf--Cole transform $\varphi_\varepsilon(t, x) = \varepsilon \ln u_\varepsilon(t, x)$. -/
@[expose]
def fullHopfCole (ε : ℝ) (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ := ε * Real.log (u t x)

/-- Definitional unfolding of `Papers.arxiv_2209_00100.fullHopfCole`. -/
lemma fullHopfCole_def (ε : ℝ) (u : ℝ → ℝ → ℝ) (t x : ℝ) :
    fullHopfCole ε u t x = ε * Real.log (u t x) := rfl

private lemma contDiff_two_deriv_one {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (deriv f) := by
  have hf' : ContDiff ℝ (1 + 1) f := hf
  exact (contDiff_succ_iff_deriv.mp hf').2.2

private lemma contDiff_two_deriv_two_cont {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (deriv (deriv f)) := by
  have h1 : ContDiff ℝ (0 + 1) (deriv f) := contDiff_two_deriv_one hf
  exact contDiff_zero.mp (contDiff_succ_iff_deriv.mp h1).2.2

/-- Fundamental theorem of calculus on $[0, T]$ for functions continuous on $[0, T]$ and
differentiable on $(0, T)$ whose derivative is continuous on $(0, \infty)$ and interval integrable
on $[0, T]$. -/
lemma intervalIntegral_deriv_eq_sub_of_continuousOn_Ioi {f : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hf_cont : ContinuousOn f (Icc 0 T))
    (hf_diff : ∀ s ∈ Ioo 0 T, DifferentiableAt ℝ f s)
    (hdf_cont : ContinuousOn (deriv f) (Ioi 0))
    (hdf_int : IntervalIntegrable (deriv f) volume 0 T) :
    (∫ s in (0 : ℝ)..T, deriv f s) = f T - f 0 := by
  let δ : ℕ → ℝ := fun n ↦ T / ((n : ℝ) + 2)
  have hδ_pos : ∀ n, 0 < δ n := fun n ↦ div_pos hT (by positivity)
  have hδ_lt : ∀ n, δ n < T := fun n ↦
    div_lt_self hT (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])
  have hftc_n : ∀ n : ℕ, (∫ s in δ n..T, deriv f s) = f T - f (δ n) := fun n ↦
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (hδ_lt n).le
      (hf_cont.mono (Icc_subset_Icc_left (hδ_pos n).le))
      (fun s hs ↦ (hf_diff s ⟨(hδ_pos n).trans hs.1, hs.2⟩).hasDerivAt)
      (hdf_int.mono_set (by rw [uIcc_of_le (hδ_lt n).le, uIcc_of_le hT.le]
                            exact Icc_subset_Icc_left (hδ_pos n).le))
  have hδ_lim : Tendsto δ atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hrhs_lim : Tendsto (fun n : ℕ ↦ f T - f (δ n)) atTop (𝓝 (f T - f 0)) := by
    have hδ_within : Tendsto δ atTop (𝓝[Icc 0 T] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hδ_lim
        (Eventually.of_forall fun n ↦ ⟨(hδ_pos n).le, (hδ_lt n).le⟩)
    exact tendsto_const_nhds.sub ((hf_cont 0 ⟨le_rfl, hT.le⟩).tendsto.comp hδ_within)
  have hdf_meas : AEStronglyMeasurable (deriv f) (volume.restrict (Ioc 0 T)) := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact (hdf_cont.mono Ioo_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioo
  have hdf_int_on : IntegrableOn (deriv f) (Ioc 0 T) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp hdf_int
  have hlhs_eq : ∀ n : ℕ,
      (∫ s in δ n..T, deriv f s) = ∫ s in Ioc 0 T, Set.indicator (Ioc (δ n) T) (deriv f) s := by
    intro n
    rw [intervalIntegral.integral_of_le (hδ_lt n).le, setIntegral_indicator measurableSet_Ioc]
    have hinter : Ioc (0 : ℝ) T ∩ Ioc (δ n) T = Ioc (δ n) T := by
      ext s
      simp only [mem_inter_iff, mem_Ioc]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨⟨(hδ_pos n).trans h.1, h.2⟩, h⟩⟩
    rw [hinter]
  have hlhs_lim : Tendsto (fun n ↦ ∫ s in δ n..T, deriv f s) atTop
      (𝓝 (∫ s in (0 : ℝ)..T, deriv f s)) := by
    simp_rw [hlhs_eq]
    rw [intervalIntegral.integral_of_le hT.le]
    refine tendsto_integral_of_dominated_convergence (fun s ↦ ‖deriv f s‖)
      (fun n ↦ hdf_meas.indicator measurableSet_Ioc) hdf_int_on.norm
      (fun n ↦ ae_of_all _ fun s ↦ norm_indicator_le_norm_self (deriv f) s) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hev : ∀ᶠ n in atTop, s ∈ Ioc (δ n) T := by
      filter_upwards [hδ_lim.eventually (gt_mem_nhds hs.1)] with n hn
      exact ⟨hn, hs.2⟩
    exact tendsto_const_nhds.congr' (hev.mono fun n hn ↦ (Set.indicator_of_mem hn _).symm)
  exact tendsto_nhds_unique (hlhs_lim.congr' (Eventually.of_forall hftc_n)) hrhs_lim

/-! ### Logarithmic representation and heterogeneous Fisher--KPP identity (`\eqref{full:fund2}`) -/

/-- Exact integral formula $w_\varepsilon(t, x) = \ln v_0(x) - \int_0^t u_\varepsilon(s, x)\,ds$. -/
lemma IsDiffSol.fullLogV_eq_sub_integral {ε μ : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (h : IsDiffSol ε μ u₀ v₀ u v) (hv₀ : ∀ x, 0 < v₀ x) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    fullLogV v t x = Real.log (v₀ x) - ∫ s in (0 : ℝ)..t, u s x := by
  rw [fullLogV_def, h.v_eq_mul_exp_neg_integral ht x,
    Real.log_mul (hv₀ x).ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

/-- Time derivative $\partial_t w_\varepsilon(t, x) = -u_\varepsilon(t, x)$ for $t > 0$. -/
lemma IsDiffSol.hasDerivAt_fullLogV_t {ε μ : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (h : IsDiffSol ε μ u₀ v₀ u v) (hv₀ : ∀ x, 0 < v₀ x) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s ↦ fullLogV v s x) (-u t x) t := by
  have hd : HasDerivAt (fun s ↦ Real.log (v₀ x) - ∫ r in (0 : ℝ)..s, u r x) (-u t x) t := by
    have huc : ContinuousOn (fun s ↦ u s x) (Icc 0 (t + 1)) :=
      h.continuousOn_u.comp (continuous_id.prodMk continuous_const).continuousOn
        (s := Icc 0 (t + 1)) fun s hs ↦ ⟨hs.1, mem_univ x⟩
    have hui : IntervalIntegrable (fun s ↦ u s x) volume 0 (t + 1) :=
      huc.intervalIntegrable_of_Icc (by linarith)
    have hI := intervalIntegral.integral_hasDerivAt_right
      (hui.mono_set (by rw [uIcc_of_le ht.le, uIcc_of_le (by linarith)]
                        exact Icc_subset_Icc_right (by linarith)))
      (AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
        ((huc.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
        (Ioo_mem_nhds ht (by linarith)))
      (huc.continuousAt (Icc_mem_nhds ht (by linarith)))
    have hsub := ((hasDerivAt_const t (Real.log (v₀ x))).sub hI).congr_deriv (zero_sub _)
    refine hsub.congr_of_eventuallyEq (f := fun s ↦ Real.log (v₀ x) - ∫ r in (0 : ℝ)..s, u r x)
      (Eventually.of_forall fun _ ↦ rfl)
  refine hd.congr_of_eventuallyEq (Eventually.mono (Ioi_mem_nhds ht) fun s hs ↦ ?_)
  exact h.fullLogV_eq_sub_integral hv₀ hs.le x

private lemma hasDerivAt_integral_param_real {f : ℝ → ℝ → ℝ} {df : ℝ → ℝ → ℝ}
    {t x : ℝ} {bound : ℝ → ℝ}
    (hf_meas : ∀ y, AEStronglyMeasurable (fun s ↦ f s y) (volume.restrict (uIoc 0 t)))
    (hf_int : IntervalIntegrable (fun s ↦ f s x) volume 0 t)
    (hdf_meas : AEStronglyMeasurable (fun s ↦ df s x) (volume.restrict (uIoc 0 t)))
    (hdf_bd : ∀ s ∈ uIoc 0 t, ∀ y ∈ ball x 1, ‖df s y‖ ≤ bound s)
    (hbound_int : IntervalIntegrable bound volume 0 t)
    (hderiv : ∀ s ∈ uIoc 0 t, ∀ y ∈ ball x 1, HasDerivAt (f s) (df s y) y) :
    HasDerivAt (fun y ↦ ∫ s in (0 : ℝ)..t, f s y) (∫ s in (0 : ℝ)..t, df s x) x :=
  (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun y s ↦ f s y)
    (F' := fun y s ↦ df s y)
    (Metric.ball_mem_nhds x zero_lt_one)
    (Eventually.of_forall hf_meas)
    hf_int hdf_meas (ae_of_all _ hdf_bd) hbound_int (ae_of_all _ hderiv)).2

/-- First spatial derivative $\partial_x w_\varepsilon(t, x) = \partial_x w_\varepsilon^0(x) -
\int_0^t \partial_x u_\varepsilon(s, x)\,ds$. -/
lemma IsClassicalFullSol.hasDerivAt_fullLogV_x {ε μ : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (h : IsClassicalFullSol ε μ u₀ v₀ u v) (hv₀ : ∀ x, 0 < v₀ x) (hv₀_c2 : ContDiff ℝ 2 v₀)
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    HasDerivAt (fullLogV v t)
      (deriv (fun y ↦ Real.log (v₀ y)) x - ∫ s in (0 : ℝ)..t, deriv (u s) x) x := by
  obtain ⟨M, _, hM⟩ := h.2.2.2.2.2.1 (t + 1) (by linarith)
  have hw₀_diff : DifferentiableAt ℝ (fun y ↦ Real.log (v₀ y)) x :=
    ((hv₀_c2.differentiable (by norm_num)).differentiableAt).log (hv₀ x).ne'
  have hduc : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (u p.1) p.2) (Icc 0 (t + 1) ×ˢ univ) :=
    h.2.2.2.1.mono (prod_mono Icc_subset_Ici_self Subset.rfl)
  have hdf_m : AEStronglyMeasurable (fun s ↦ deriv (u s) x) (volume.restrict (uIoc 0 t)) := by
    rw [Set.uIoc_of_le ht]
    exact ((hduc.comp (continuous_id.prodMk continuous_const).continuousOn
      (s := Icc 0 t) fun s hs ↦ ⟨⟨hs.1, hs.2.trans (by linarith)⟩, mem_univ x⟩).aestronglyMeasurable
        measurableSet_Icc).mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  have hI_deriv := hasDerivAt_integral_param_real (f := u) (df := fun s y ↦ deriv (u s) y)
    (bound := fun _ ↦ M)
    (fun y ↦ by
      rw [Set.uIoc_of_le ht]
      exact ((h.1.continuousOn_u.comp (continuous_id.prodMk continuous_const).continuousOn
        (s := Icc 0 t) fun s hs ↦ ⟨hs.1, mem_univ y⟩).aestronglyMeasurable
          measurableSet_Icc).mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
    ((h.1.continuousOn_u.comp (continuous_id.prodMk continuous_const).continuousOn
      (s := Icc 0 t) fun s hs ↦ ⟨hs.1, mem_univ x⟩).intervalIntegrable_of_Icc ht)
    hdf_m
    (fun s hs y _ ↦ by
      rw [Set.uIoc_of_le ht] at hs
      exact (hM s ⟨hs.1, hs.2.trans (by linarith)⟩ y).1)
    intervalIntegrable_const
    (fun s hs y _ ↦ by
      rw [Set.uIoc_of_le ht] at hs
      exact ((h.2.1 s hs.1.le).differentiable (by norm_num)).differentiableAt.hasDerivAt)
  refine (hw₀_diff.hasDerivAt.fun_sub hI_deriv).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ ?_)
  exact h.1.fullLogV_eq_sub_integral hv₀ ht y

/-- Second spatial derivative
$\partial_{xx}^2 w_\varepsilon(t, x) = \partial_{xx}^2 w_\varepsilon^0(x) -
\int_0^t \partial_{xx}^2 u_\varepsilon(s, x)\,ds$. -/
lemma IsClassicalFullSol.hasDerivAt_deriv_fullLogV_x {ε μ : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (h : IsClassicalFullSol ε μ u₀ v₀ u v) (hv₀ : ∀ x, 0 < v₀ x) (hv₀_c2 : ContDiff ℝ 2 v₀)
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    HasDerivAt (deriv (fullLogV v t))
      (deriv (deriv (fun y ↦ Real.log (v₀ y))) x -
        ∫ s in (0 : ℝ)..t, deriv (deriv (u s)) x) x := by
  obtain ⟨M, _, hM⟩ := h.2.2.2.2.2.1 (t + 1) (by linarith)
  have hw₀_c2 : ContDiff ℝ 2 (fun y ↦ Real.log (v₀ y)) :=
    hv₀_c2.log fun y ↦ (hv₀ y).ne'
  have hdw₀_diff : DifferentiableAt ℝ (deriv (fun y ↦ Real.log (v₀ y))) x :=
    ((contDiff_two_deriv_one hw₀_c2).differentiable one_ne_zero).differentiableAt
  have hduc : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (u p.1) p.2) (Icc 0 (t + 1) ×ˢ univ) :=
    h.2.2.2.1.mono (prod_mono Icc_subset_Ici_self Subset.rfl)
  have hd2f_m : AEStronglyMeasurable (fun s ↦ deriv (deriv (u s)) x)
      (volume.restrict (uIoc 0 t)) := by
    rw [Set.uIoc_of_le ht, ← restrict_Ioo_eq_restrict_Ioc]
    exact (h.2.2.2.2.1.comp (continuous_id.prodMk continuous_const).continuousOn
      (s := Ioo 0 t) fun s hs ↦ ⟨hs.1, mem_univ x⟩).aestronglyMeasurable measurableSet_Ioo
  have hI_deriv := hasDerivAt_integral_param_real
    (f := fun s y ↦ deriv (u s) y) (df := fun s y ↦ deriv (deriv (u s)) y)
    (bound := fun s ↦ M * (s ^ (-1 / 2 : ℝ) + 1))
    (fun y ↦ by
      rw [Set.uIoc_of_le ht]
      exact ((hduc.comp (continuous_id.prodMk continuous_const).continuousOn
        (s := Icc 0 t) fun s hs ↦ ⟨⟨hs.1, hs.2.trans (by linarith)⟩, mem_univ y⟩
          ).aestronglyMeasurable
          measurableSet_Icc).mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
    ((hduc.comp (continuous_id.prodMk continuous_const).continuousOn
      (s := Icc 0 t) fun s hs ↦ ⟨⟨hs.1, hs.2.trans (by linarith)⟩, mem_univ x⟩
        ).intervalIntegrable_of_Icc ht)
    hd2f_m
    (fun s hs y _ ↦ by
      rw [Set.uIoc_of_le ht] at hs
      exact (hM s ⟨hs.1, hs.2.trans (by linarith)⟩ y).2.1)
    (((intervalIntegral.intervalIntegrable_rpow' (r := -1 / 2)
      (by norm_num)).add intervalIntegrable_const).const_mul M)
    (fun s hs y _ ↦ by
      rw [Set.uIoc_of_le ht] at hs
      exact ((contDiff_two_deriv_one (h.2.1 s hs.1.le)).differentiable
        one_ne_zero).differentiableAt.hasDerivAt)
  refine (hdw₀_diff.hasDerivAt.fun_sub hI_deriv).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ ?_)
  exact (h.hasDerivAt_fullLogV_x hv₀ hv₀_c2 ht y).deriv

/-- Spatial $C^2$ regularity of $w_\varepsilon(t, \cdot)$ for all $t \ge 0$. -/
lemma IsClassicalFullSol.contDiff_fullLogV_x {ε μ : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (h : IsClassicalFullSol ε μ u₀ v₀ u v) (hv₀ : ∀ x, 0 < v₀ x) (hv₀_c2 : ContDiff ℝ 2 v₀)
    {t : ℝ} (ht : 0 ≤ t) : ContDiff ℝ 2 (fullLogV v t) := by
  change ContDiff ℝ (1 + 1) (fullLogV v t)
  rw [contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (h.hasDerivAt_fullLogV_x hv₀ hv₀_c2 ht x).differentiableAt, ?_⟩
  rw [contDiff_one_iff_deriv]
  refine ⟨fun h1 ↦ absurd h1 (by decide),
    fun x ↦ (h.hasDerivAt_deriv_fullLogV_x hv₀ hv₀_c2 ht x).differentiableAt, ?_⟩
  have h1 : deriv (deriv (fullLogV v t)) = fun x ↦
      deriv (deriv (fun y ↦ Real.log (v₀ y))) x -
        ∫ s in (0 : ℝ)..t, deriv (deriv (u s)) x :=
    funext fun x ↦ (h.hasDerivAt_deriv_fullLogV_x hv₀ hv₀_c2 ht x).deriv
  rw [h1]
  have hw₀_c2 : ContDiff ℝ 2 (fun y ↦ Real.log (v₀ y)) := hv₀_c2.log fun y ↦ (hv₀ y).ne'
  refine (contDiff_two_deriv_two_cont hw₀_c2).sub ?_
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  obtain ⟨M, _, hM⟩ := h.2.2.2.2.2.1 (t + 1) (by linarith)
  exact intervalIntegral.continuousAt_of_dominated_interval
    (F := fun y s ↦ deriv (deriv (u s)) y)
    (Eventually.of_forall fun y ↦ by
      rw [Set.uIoc_of_le ht, ← restrict_Ioo_eq_restrict_Ioc]
      exact (h.2.2.2.2.1.comp (continuous_id.prodMk continuous_const).continuousOn
        (s := Ioo 0 t) fun s hs ↦ ⟨hs.1, mem_univ y⟩).aestronglyMeasurable measurableSet_Ioo)
    (Eventually.of_forall fun y ↦ ae_of_all _ fun s hs ↦ by
      rw [Set.uIoc_of_le ht] at hs
      rw [Real.norm_eq_abs]
      exact (hM s ⟨hs.1, hs.2.trans (by linarith)⟩ y).2.1)
    (((intervalIntegral.intervalIntegrable_rpow' (r := -1 / 2)
      (by norm_num)).add intervalIntegrable_const).const_mul M)
    (ae_of_all _ fun s hs ↦ by
      rw [Set.uIoc_of_le ht] at hs
      exact (contDiff_two_deriv_two_cont (h.2.1 s hs.1.le)).continuousAt)

/-- Heterogeneous monostable Fisher--KPP identity (`\eqref{full:fund2}`):
$\varepsilon \partial_t w_\varepsilon - \varepsilon^2 \partial_{xx}^2 w_\varepsilon -
\widetilde{Q}_\mu(w_\varepsilon) = -\widetilde{Q}_\mu(w_\varepsilon^0) - \varepsilon u_\varepsilon^0
- \varepsilon^2 \partial_{xx}^2 w_\varepsilon^0$. -/
theorem IsClassicalFullSol.fullLogV_fisherKPP_pde {ε μ : ℝ} (hε : ε ≠ 0)
    {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} (h : IsClassicalFullSol ε μ u₀ v₀ u v)
    (hv₀ : ∀ x, 0 < v₀ x) (hv₀_c2 : ContDiff ℝ 2 v₀) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    ε * deriv (fun s ↦ fullLogV v s x) t -
      ε ^ 2 * deriv (deriv (fullLogV v t)) x -
      entropyQTilde μ (fullLogV v t x) =
    -entropyQTilde μ (Real.log (v₀ x)) - ε * u₀ x -
      ε ^ 2 * deriv (deriv (fun y ↦ Real.log (v₀ y))) x := by
  obtain ⟨M, hM0, hM⟩ := h.2.2.2.2.2.1 t ht
  have hdt : deriv (fun s ↦ fullLogV v s x) t = -u t x :=
    (h.1.hasDerivAt_fullLogV_t hv₀ ht x).deriv
  have hdx2 : deriv (deriv (fullLogV v t)) x =
      deriv (deriv (fun y ↦ Real.log (v₀ y))) x -
        ∫ s in (0 : ℝ)..t, deriv (deriv (u s)) x :=
    (h.hasDerivAt_deriv_fullLogV_x hv₀ hv₀_c2 ht.le x).deriv
  have huc : ContinuousOn (fun s ↦ u s x) (Icc 0 t) :=
    h.1.continuousOn_u.comp (continuous_id.prodMk continuous_const).continuousOn
      (s := Icc 0 t) fun s hs ↦ ⟨hs.1, mem_univ x⟩
  have hvc : ContinuousOn (fun s ↦ v s x) (Icc 0 t) :=
    h.1.continuousOn_v.comp (continuous_id.prodMk continuous_const).continuousOn
      (s := Icc 0 t) fun s hs ↦ ⟨hs.1, mem_univ x⟩
  have hdt_ioi : ContinuousOn (fun s ↦ deriv (fun r ↦ u r x) s) (Ioi 0) :=
    h.2.2.1.comp (continuous_id.prodMk continuous_const).continuousOn
      (s := Ioi 0) fun s hs ↦ ⟨hs, mem_univ x⟩
  have hbound_int : IntervalIntegrable (fun s ↦ M * (s ^ (-1 / 2 : ℝ) + 1)) volume 0 t :=
    ((intervalIntegral.intervalIntegrable_rpow' (r := -1 / 2)
      (by norm_num)).add intervalIntegrable_const).const_mul M
  have hdt_int : IntervalIntegrable (fun s ↦ deriv (fun r ↦ u r x) s) volume 0 t := by
    have hdt_meas : AEStronglyMeasurable (fun s ↦ deriv (fun r ↦ u r x) s)
        (volume.restrict (uIoc 0 t)) := by
      rw [Set.uIoc_of_le ht.le, ← restrict_Ioo_eq_restrict_Ioc]
      exact (hdt_ioi.mono Ioo_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioo
    refine hbound_int.mono_fun hdt_meas ?_
    rw [Set.uIoc_of_le ht.le]
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ ?_
    dsimp only
    rw [Real.norm_eq_abs, Real.norm_of_nonneg
      (mul_nonneg hM0 (add_nonneg (Real.rpow_nonneg hs.1.le _) zero_le_one))]
    exact (hM s hs x).2.2
  have hftc_u : (∫ s in (0 : ℝ)..t, deriv (fun r ↦ u r x) s) = u t x - u₀ x := by
    have h1 := intervalIntegral_deriv_eq_sub_of_continuousOn_Ioi ht huc
      (fun s hs ↦ h.1.differentiableAt_u_t hs.1 x) hdt_ioi hdt_int
    rwa [h.1.u_zero x] at h1
  have hftc_v : (∫ s in (0 : ℝ)..t, -(u s x * v s x)) = v t x - v₀ x := by
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.le hvc
      (fun s hs ↦ by
        have hd := (h.1.differentiableAt_v_t hs.1 x).hasDerivAt
        rwa [h.1.v_ode hs.1 x] at hd)
      ((huc.mul hvc).neg.intervalIntegrable_of_Icc ht.le)
    rwa [h.1.v_zero x] at h1
  have hpde_int : ε ^ 2 * (∫ s in (0 : ℝ)..t, deriv (deriv (u s)) x) =
      ε * (u t x - u₀ x) + (v t x - v₀ x) + μ * (∫ s in (0 : ℝ)..t, u s x) := by
    have heq_ae : ∀ᵐ r ∂volume, r ∈ Ι (0 : ℝ) t →
        ε ^ 2 * deriv (deriv (u r)) x =
          ε * deriv (fun r' ↦ u r' x) r + -(u r x * v r x) + μ * u r x :=
      ae_of_all _ fun r hr ↦ by
        rw [Set.uIoc_of_le ht.le] at hr
        have hp : deriv (fun r' ↦ u r' x) r - ε * deriv (deriv (u r)) x =
            ε⁻¹ * u r x * (v r x - μ) := h.1.u_pde hr.1 x
        have hmul : ε ^ 2 * deriv (deriv (u r)) x = ε * (ε * deriv (deriv (u r)) x) := by ring
        have h1 : ε * (ε⁻¹ * u r x * (v r x - μ)) = u r x * v r x - μ * u r x := by
          field_simp [hε]
        have hp' : ε * (deriv (fun r' ↦ u r' x) r - ε * deriv (deriv (u r)) x) =
            ε * (ε⁻¹ * u r x * (v r x - μ)) := congr_arg (fun z ↦ ε * z) hp
        linear_combination hmul - hp' - h1
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_congr_ae heq_ae]
    have hi1 : IntervalIntegrable (fun s ↦ ε * deriv (fun r ↦ u r x) s) volume 0 t :=
      hdt_int.const_mul ε
    have hi2 : IntervalIntegrable (fun s ↦ -(u s x * v s x)) volume 0 t :=
      (huc.mul hvc).neg.intervalIntegrable_of_Icc ht.le
    have hi3 : IntervalIntegrable (fun s ↦ μ * u s x) volume 0 t :=
      (continuousOn_const.mul huc).intervalIntegrable_of_Icc ht.le
    rw [intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hftc_u, hftc_v]
  have hw_eq := h.1.fullLogV_eq_sub_integral hv₀ ht.le x
  have hv_pos := h.1.v_pos hv₀ t ht.le x
  have hQ_w : entropyQTilde μ (fullLogV v t x) = v t x - μ * fullLogV v t x := by
    rw [entropyQTilde_def, fullLogV_def, Real.exp_log hv_pos]
  have hQ_w0 : entropyQTilde μ (Real.log (v₀ x)) = v₀ x - μ * Real.log (v₀ x) := by
    rw [entropyQTilde_def, Real.exp_log (hv₀ x)]
  rw [hdt, hdx2, hQ_w, hQ_w0, hw_eq]
  linear_combination hpde_int

/-! ### Lemma 3: Upper, lower, local $L^1$, and $\sqrt{\varepsilon}$ bounds -/

/-- Upper bound (`\eqref{boundweps0}`): $w_\varepsilon(t, x) \le w_\varepsilon^0(x) \le
w_{+,\varepsilon}^0(x)$ for all $t \ge 0, x \in \mathbb{R}$. -/
theorem IsDiffSol.fullLogV_le_branchPosOf {ε μ : ℝ} (hε : 0 < ε) (hμ : 0 < μ)
    {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} (h : IsDiffSol ε μ u₀ v₀ u v)
    (hu₀ : ∀ x, 0 ≤ u₀ x) (hv₀ : ∀ x, 0 < v₀ x) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    fullLogV v t x ≤ Real.log (v₀ x) ∧
      Real.log (v₀ x) ≤ branchPosOf μ (Real.log (v₀ x)) := by
  refine ⟨?_, ?_⟩
  · rw [fullLogV_def]
    exact Real.log_le_log (h.v_pos hv₀ t ht x)
      (h.v_le_v_zero hε hu₀ (fun y ↦ (hv₀ y).le) t ht x)
  · rcases le_total (Real.log (v₀ x)) (Real.log μ) with hle | hge
    · exact hle.trans (log_le_branchPosOf μ _)
    · rw [branchPosOf_eq_self hμ hge]

/-- Uniform lower bound (`\eqref{boundweps0}`): for $0 < \varepsilon \le 1$,
$w_\varepsilon(t, x) \ge -M_1$ and $v_\varepsilon(t, x) \ge e^{-M_1} > 0$
for all $t \ge 0, x \in \mathbb{R}$. -/
theorem IsClassicalFullSol.fullLogV_lower_bound {ε μ C₀ : ℝ} (hε1 : ε ≤ 1)
    {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} (h : IsClassicalFullSol ε μ u₀ v₀ u v)
    (hAssump : IsFullInitAssump ε μ C₀ u₀ v₀) :
    let B₀ : ℝ := Real.exp C₀ + μ * C₀ + 2 * C₀
    let M₁ : ℝ := max C₀ ((B₀ + 1) / μ)
    ∀ t ≥ 0, ∀ x, -M₁ ≤ fullLogV v t x ∧ Real.exp (-M₁) ≤ v t x := by
  intro B₀ M₁ t ht x
  obtain ⟨hε, hμ, hC₀, _, hv₀_c2, hu₀_bd, _, _, hv₀_pos, _, _, _, hdw₀_bd, hw₀_bd⟩ := hAssump
  have hM₁_ge_C₀ : C₀ ≤ M₁ := le_max_left _ _
  have hM₁_ge_B : (B₀ + 1) / μ ≤ M₁ := le_max_right _ _
  have hw₀_abs : ∀ y, |Real.log (v₀ y)| ≤ C₀ := fun y ↦ by
    linarith [hw₀_bd y, abs_nonneg (deriv (fun z ↦ Real.log (v₀ z)) y)]
  have hT : 0 < t + 1 := by linarith
  have hw_cont : ContinuousOn (Function.uncurry (fullLogV v)) (Icc 0 (t + 1) ×ˢ univ) :=
    (h.1.continuousOn_v.mono (prod_mono Icc_subset_Ici_self Subset.rfl)).log fun p hp ↦
      (h.1.v_pos hv₀_pos p.1 hp.1.1 p.2).ne'
  obtain ⟨Mu, hMu⟩ := h.1.exists_bound hT
  have hw_bdd : BddAbove (Function.uncurry ((fun _ _ ↦ -M₁) - fullLogV v) ''
      (Icc 0 (t + 1) ×ˢ univ)) := by
    have hMu0 : 0 ≤ Mu := (abs_nonneg (u 0 0)).trans (hMu 0 ⟨le_rfl, hT.le⟩ 0).1
    refine ⟨C₀ + Mu * (t + 1), ?_⟩
    rintro _ ⟨⟨s, y⟩, ⟨hs, _⟩, rfl⟩
    simp only [Function.uncurry_apply_pair, Pi.sub_apply]
    have hw_eq := h.1.fullLogV_eq_sub_integral hv₀_pos hs.1 y
    have hI_le : ∫ r in (0 : ℝ)..s, u r y ≤ Mu * (t + 1) := by
      have h1 : ‖∫ r in (0 : ℝ)..s, u r y‖ ≤ Mu * |s - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun r hr ↦ by
          rw [uIoc_of_le hs.1] at hr
          exact (hMu r ⟨hr.1.le, hr.2.trans hs.2⟩ y).1
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hs.1] at h1
      exact (le_abs_self _).trans (h1.trans (mul_le_mul_of_nonneg_left hs.2 hMu0))
    linarith [(abs_le.mp (hw₀_abs y)).1, show 0 ≤ M₁ from hC₀.le.trans hM₁_ge_C₀]
  have hcmp : ∀ ⦃s⦄, s ∈ Icc 0 (t + 1) → ∀ y, -M₁ ≤ fullLogV v s y := by
    refine le_of_deriv_sub_mul_deriv_deriv_add_mul_deriv_add_mul_le_of_le_initial
      (a := fun _ _ ↦ ε) (b := fun _ _ ↦ 0) (c := fun _ _ ↦ -(μ / ε))
      (u := fun _ _ ↦ -M₁) (v := fullLogV v) (T := t + 1)
      (Lam := ε) (β := 0) (γ := 0)
      (fun _ _ _ ↦ hε.le)
      (fun _ _ y ↦ le_mul_of_one_le_right hε.le (by linarith [sq_nonneg y]))
      (fun _ _ _ ↦ by simp)
      (fun _ _ _ ↦ neg_nonpos.mpr (div_nonneg hμ.le hε.le))
      continuousOn_const hw_cont hw_bdd
      (fun _ _ _ ↦ contDiffAt_const)
      (fun s hs y ↦ (h.contDiff_fullLogV_x hv₀_pos hv₀_c2 hs.1.le).contDiffAt)
      (fun _ _ _ ↦ differentiableAt_const _)
      (fun s hs y ↦ (h.1.hasDerivAt_fullLogV_t hv₀_pos hs.1 y).differentiableAt)
      (fun s hs y ↦ ?_)
      (fun y ↦ by
        rw [fullLogV_def, h.1.v_zero y]
        linarith [(abs_le.mp (hw₀_abs y)).1, hM₁_ge_C₀])
    simp only [deriv_const', deriv_const, mul_zero, add_zero, zero_sub]
    have hpde := h.fullLogV_fisherKPP_pde hε.ne' hv₀_pos hv₀_c2 hs.1 y
    have hQ_w0 : entropyQTilde μ (Real.log (v₀ y)) ≤ Real.exp C₀ + μ * C₀ := by
      rw [entropyQTilde_def, Real.exp_log (hv₀_pos y)]
      have hv0_le : v₀ y ≤ Real.exp C₀ := by
        rw [← Real.exp_log (hv₀_pos y)]
        exact Real.exp_le_exp.mpr (abs_le.mp (hw₀_abs y)).2
      nlinarith [(abs_le.mp (hw₀_abs y)).1]
    have hrhs_le : -entropyQTilde μ (Real.log (v₀ y)) - ε * u₀ y -
        ε ^ 2 * deriv (deriv (fun z ↦ Real.log (v₀ z))) y ≥ -B₀ := by
      have hd2 : ε ^ 2 * deriv (deriv (fun z ↦ Real.log (v₀ z))) y ≤ C₀ := by
        rcases le_or_gt 0 (deriv (deriv (fun z ↦ Real.log (v₀ z))) y) with hnn | hneg
        · have h1 : ε * deriv (deriv (fun z ↦ Real.log (v₀ z))) y ≤ C₀ := by
            have habs : ε * |deriv (deriv (fun z ↦ Real.log (v₀ z))) y| ≤ C₀ := hdw₀_bd y
            rwa [abs_of_nonneg hnn] at habs
          calc ε ^ 2 * deriv (deriv (fun z ↦ Real.log (v₀ z))) y
              = ε * (ε * deriv (deriv (fun z ↦ Real.log (v₀ z))) y) := by ring
            _ ≤ 1 * C₀ := mul_le_mul hε1 h1 (mul_nonneg hε.le hnn) zero_le_one
            _ = C₀ := one_mul C₀
        · have hneg2 : ε ^ 2 * deriv (deriv (fun z ↦ Real.log (v₀ z))) y ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ε) hneg.le
          linarith
      have hu0_nn : 0 ≤ ε * u₀ y := mul_nonneg hε.le (hu₀_bd y).1.le
      dsimp only [B₀]
      linarith [(hu₀_bd y).2]
    have hQ_w : entropyQTilde μ (fullLogV v s y) =
        Real.exp (fullLogV v s y) - μ * fullLogV v s y := by
      rw [entropyQTilde_def]
    have hμM₁ : B₀ + 1 ≤ μ * M₁ := (div_le_iff₀' hμ).mp hM₁_ge_B
    have heps_mul : ε * deriv (fun r ↦ fullLogV v r y) s -
        ε ^ 2 * deriv (deriv (fullLogV v s)) y -
        μ * (-M₁ - fullLogV v s y) ≥ 0 := by
      linarith [Real.exp_pos (fullLogV v s y)]
    have hdiv : -(-(μ / ε) * -M₁) ≤
        deriv (fun r ↦ fullLogV v r y) s -
          (ε * deriv (deriv (fullLogV v s)) y + -(μ / ε) * fullLogV v s y) := by
      have hid : deriv (fun r ↦ fullLogV v r y) s -
          (ε * deriv (deriv (fullLogV v s)) y + -(μ / ε) * fullLogV v s y) + -(μ / ε) * -M₁ =
          ε⁻¹ * (ε * deriv (fun r ↦ fullLogV v r y) s -
            ε ^ 2 * deriv (deriv (fullLogV v s)) y -
            μ * (-M₁ - fullLogV v s y)) := by
        field_simp [hε.ne']
        ring_nf
      have hnn := mul_nonneg (inv_nonneg.mpr hε.le) heps_mul
      linarith
    simp only [zero_add, zero_mul, add_zero]
    exact hdiv
  have hw_lo : -M₁ ≤ fullLogV v t x := hcmp ⟨ht, by linarith⟩ x
  refine ⟨hw_lo, ?_⟩
  rw [← Real.exp_log (h.1.v_pos hv₀_pos t ht x)]
  exact Real.exp_le_exp.mpr hw_lo

private lemma hasDerivAt_quad_half (c x₀ s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ c * (t - x₀) ^ 2 / 2) (c * (s - x₀)) s := by
  refine (((((hasDerivAt_id s).sub_const x₀).pow 2).const_mul c).div_const 2).congr_deriv ?_
  simp only [id_eq, Nat.cast_ofNat]
  ring

/-- Penalized global minimum lemma on $\mathbb{R}$: for any bounded $C^2$ function
$z : \mathbb{R} \to \mathbb{R}$ and any $\alpha > 0$, $z(x) + \alpha \sqrt{1 + x^2}$
attains its global minimum at some $x_\alpha \in \mathbb{R}$,
where $z''(x_\alpha) \ge -\alpha$. -/
private lemma exists_penalized_min_second_deriv {z : ℝ → ℝ} (hz_c2 : ContDiff ℝ 2 z)
    {B α : ℝ} (hz_bd : ∀ x, |z x| ≤ B) (hα : 0 < α) :
    ∃ x₀ : ℝ, z x₀ ≤ z x₀ ∧ -α ≤ deriv (deriv z) x₀ ∧
      ∀ y : ℝ, z x₀ ≤ z y + α * Real.sqrt (1 + y ^ 2) := by
  let g : ℝ → ℝ := fun y ↦ z y + α * Real.sqrt (1 + y ^ 2)
  have hg_cont : Continuous g := by
    dsimp [g]; exact hz_c2.continuous.add (continuous_const.mul (by fun_prop))
  let R : ℝ := (2 * |B| + |z 0| + α) / α + 1
  have hR_pos : 0 < R := by
    dsimp [R]; positivity
  obtain ⟨x₀, _, hx₀_min⟩ := isCompact_Icc (a := -R) (b := R) |>.exists_isMinOn
    (nonempty_Icc.mpr (by linarith)) hg_cont.continuousOn
  have hg_ge : ∀ y : ℝ, g x₀ ≤ g y := fun y ↦ by
    by_cases hy : y ∈ Icc (-R) R
    · exact hx₀_min hy
    · have h0 : g x₀ ≤ g 0 := hx₀_min ⟨by linarith, by linarith⟩
      have h0_le : z 0 + α * 1 ≤ |z 0| + α := by
        linarith [le_abs_self (z 0)]
      have hy_gt : R < |y| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hy
        rcases hy with h1 | h2
        · exact lt_abs.mpr (Or.inr (by linarith))
        · exact lt_abs.mpr (Or.inl h2)
      have hsq : |y| ≤ Real.sqrt (1 + y ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs y]
        exact Real.sqrt_le_sqrt (by linarith)
      have hαR : 2 * |B| + |z 0| + α < α * R := by
        dsimp [R]
        calc 2 * |B| + |z 0| + α
            < 2 * |B| + |z 0| + α + α := by linarith
          _ = α * ((2 * |B| + |z 0| + α) / α + 1) := by field_simp [hα.ne']
      have hgy : g 0 ≤ g y := by
        dsimp [g] at h0 ⊢
        have hzy : -B ≤ z y := (abs_le.mp (hz_bd y)).1
        have hB : -|B| ≤ -B := neg_le_neg (le_abs_self B)
        have hz0 : z 0 ≤ |z 0| := le_abs_self (z 0)
        have hαy : α * R ≤ α * Real.sqrt (1 + y ^ 2) :=
          mul_le_mul_of_nonneg_left (hy_gt.le.trans hsq) hα.le
        have hsq0 : Real.sqrt (1 + 0 ^ 2) = 1 := by norm_num
        rw [hsq0] at h0 ⊢
        linarith [abs_nonneg B]
      exact h0.trans hgy
  have hg_c2 : ContDiff ℝ 2 g := by
    dsimp [g]
    exact hz_c2.add (contDiff_const.mul ((contDiff_const.add (contDiff_id.pow 2)).sqrt
      fun y ↦ by positivity))
  have hd1 : deriv g x₀ = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
        (contDiff_two_deriv_one hg_c2).continuous.continuousAt (-deriv g x₀ / 2) (by linarith)
      have hanti : AntitoneOn g (Icc x₀ (x₀ + δ / 2)) :=
        antitoneOn_of_deriv_nonpos (convex_Icc x₀ (x₀ + δ / 2)) hg_c2.continuous.continuousOn
          (fun y _ ↦ (hg_c2.differentiable (by norm_num)).differentiableAt.differentiableWithinAt)
          fun y hy ↦ by
            rw [interior_Icc] at hy
            have hb : dist y x₀ < δ := by
              rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy.1.le)]; linarith [hy.2]
            linarith [(abs_lt.mp (by simpa [Real.dist_eq] using hδ hb)).2]
      have h0 : ∀ y ∈ Icc x₀ (x₀ + δ / 2), g y = g x₀ := fun y hy ↦
        le_antisymm (hanti ⟨le_rfl, by linarith⟩ hy hy.1) (hg_ge y)
      have hd0 : deriv g (x₀ + δ / 4) = 0 := by
        have h_ev : g =ᶠ[𝓝 (x₀ + δ / 4)] fun _ ↦ g x₀ :=
          Filter.eventually_of_mem (Ioo_mem_nhds (by linarith) (by linarith))
            fun y hy ↦ h0 y (Ioo_subset_Icc_self hy)
        rw [h_ev.deriv_eq, deriv_const]
      have hb4 : dist (x₀ + δ / 4) x₀ < δ := by
        rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
      linarith [(abs_lt.mp (by simpa [Real.dist_eq] using hδ hb4)).2]
    · obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
        (contDiff_two_deriv_one hg_c2).continuous.continuousAt (deriv g x₀ / 2) (by linarith)
      have hmono : MonotoneOn g (Icc (x₀ - δ / 2) x₀) :=
        monotoneOn_of_deriv_nonneg (convex_Icc (x₀ - δ / 2) x₀) hg_c2.continuous.continuousOn
          (fun y _ ↦ (hg_c2.differentiable (by norm_num)).differentiableAt.differentiableWithinAt)
          fun y hy ↦ by
            rw [interior_Icc] at hy
            have hb : dist y x₀ < δ := by
              rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hy.2.le)]; linarith [hy.1]
            linarith [(abs_lt.mp (by simpa [Real.dist_eq] using hδ hb)).1]
      have h0 : ∀ y ∈ Icc (x₀ - δ / 2) x₀, g y = g x₀ := fun y hy ↦
        le_antisymm (hmono hy ⟨by linarith, le_rfl⟩ hy.2) (hg_ge y)
      have hd0 : deriv g (x₀ - δ / 4) = 0 := by
        have h_ev : g =ᶠ[𝓝 (x₀ - δ / 4)] fun _ ↦ g x₀ :=
          Filter.eventually_of_mem (Ioo_mem_nhds (by linarith) (by linarith))
            fun y hy ↦ h0 y (Ioo_subset_Icc_self hy)
        rw [h_ev.deriv_eq, deriv_const]
      have hb4 : dist (x₀ - δ / 4) x₀ < δ := by
        rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith
      linarith [(abs_lt.mp (by simpa [Real.dist_eq] using hδ hb4)).1]
  have hd2 : 0 ≤ deriv (deriv g) x₀ := by
    by_contra hneg
    push Not at hneg
    have hcont2 : Continuous (deriv (deriv g)) := contDiff_two_deriv_two_cont hg_c2
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont2.continuousAt
      (-deriv (deriv g) x₀ / 2) (by linarith)
    have htaylor : ∀ t ∈ Icc x₀ (x₀ + δ / 2),
        g t - g x₀ ≤ (deriv (deriv g) x₀ / 2) * (t - x₀) ^ 2 / 2 := by
      let q : ℝ → ℝ := fun t ↦ g t - g x₀ - (deriv (deriv g) x₀ / 2) * (t - x₀) ^ 2 / 2
      have hq_c2 : ContDiff ℝ 2 q :=
        (hg_c2.sub contDiff_const).sub
          ((contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 2)).div_const 2)
      have hq0 : q x₀ = 0 := by simp [q]
      have hdq0 : deriv q x₀ = 0 := by
        have h1 : HasDerivAt q (deriv g x₀ - (deriv (deriv g) x₀ / 2) * (x₀ - x₀)) x₀ :=
          (((hg_c2.differentiable (by norm_num)).differentiableAt.hasDerivAt).sub_const
            (g x₀)).sub (hasDerivAt_quad_half _ x₀ x₀)
        rw [h1.deriv, hd1]; ring
      have hd2q_le : ∀ t ∈ Icc x₀ (x₀ + δ / 2), deriv (deriv q) t ≤ 0 := fun t ht ↦ by
        have ht_ball : dist t x₀ < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
          linarith [ht.2]
        have hd2g_lt : deriv (deriv g) t < deriv (deriv g) x₀ / 2 := by
          have h1 := abs_lt.mp (by simpa [Real.dist_eq] using hδ ht_ball)
          linarith
        have h2 : deriv (deriv q) t = deriv (deriv g) t - deriv (deriv g) x₀ / 2 := by
          have hfn : deriv q = fun y ↦ deriv g y - (deriv (deriv g) x₀ / 2) * (y - x₀) :=
            funext fun y ↦
              ((((hg_c2.differentiable (by norm_num)).differentiableAt.hasDerivAt).sub_const
                (g x₀)).sub (hasDerivAt_quad_half _ x₀ y)).deriv
          rw [hfn]
          have hd' : HasDerivAt (fun y ↦ deriv g y - (deriv (deriv g) x₀ / 2) * (y - x₀))
              (deriv (deriv g) t - deriv (deriv g) x₀ / 2) t := by
            have hl : HasDerivAt (fun y ↦ (deriv (deriv g) x₀ / 2) * (y - x₀))
                (deriv (deriv g) x₀ / 2) t := by
              simpa using ((hasDerivAt_id t).sub_const x₀).const_mul (deriv (deriv g) x₀ / 2)
            exact ((contDiff_two_deriv_one hg_c2).differentiable
              one_ne_zero).differentiableAt.hasDerivAt.sub hl
          exact hd'.deriv
        linarith
      have hdq_le : ∀ t ∈ Icc x₀ (x₀ + δ / 2), deriv q t ≤ 0 := fun t ht ↦ by
        have hanti := antitoneOn_of_deriv_nonpos (convex_Icc x₀ (x₀ + δ / 2))
          ((contDiff_two_deriv_one hq_c2).continuous.continuousOn)
          (fun y _ ↦ ((contDiff_two_deriv_one hq_c2).differentiable
            one_ne_zero).differentiableAt.differentiableWithinAt)
          (fun y hy ↦ hd2q_le y (interior_subset hy))
        rw [← hdq0]
        exact hanti ⟨le_rfl, by linarith⟩ ht ht.1
      have hq_le : ∀ t ∈ Icc x₀ (x₀ + δ / 2), q t ≤ 0 := fun t ht ↦ by
        have hanti := antitoneOn_of_deriv_nonpos (convex_Icc x₀ (x₀ + δ / 2))
          hq_c2.continuous.continuousOn
          (fun y _ ↦ (hq_c2.differentiable (by norm_num)).differentiableAt.differentiableWithinAt)
          (fun y hy ↦ hdq_le y (interior_subset hy))
        rw [← hq0]
        exact hanti ⟨le_rfl, by linarith⟩ ht ht.1
      intro t ht
      have h1 := hq_le t ht
      dsimp [q] at h1
      linarith
    have hpt := htaylor (x₀ + δ / 2) ⟨by linarith, le_rfl⟩
    have hge := hg_ge (x₀ + δ / 2)
    have hpos_sq : 0 < (x₀ + δ / 2 - x₀) ^ 2 := by
      have : x₀ + δ / 2 - x₀ = δ / 2 := by ring
      rw [this]; positivity
    nlinarith
  have hd2_g : deriv (deriv g) x₀ =
      deriv (deriv z) x₀ + α * (1 / Real.sqrt (1 + x₀ ^ 2) ^ 3) := by
    have h1 : deriv g = fun y ↦ deriv z y + α * (y / Real.sqrt (1 + y ^ 2)) := funext fun y ↦ by
      have hd_s : HasDerivAt (fun r : ℝ ↦ Real.sqrt (1 + r ^ 2))
          (y / Real.sqrt (1 + y ^ 2)) y := by
        have h0 : HasDerivAt (fun r : ℝ ↦ 1 + r ^ 2) (2 * y) y := by
          simpa using (hasDerivAt_pow 2 y).const_add 1
        refine (h0.sqrt (by positivity)).congr_deriv ?_
        have hp : 0 < Real.sqrt (1 + y ^ 2) := Real.sqrt_pos.mpr (by positivity)
        field_simp
      exact ((hz_c2.differentiable (by norm_num)).differentiableAt.hasDerivAt.add
        (hd_s.const_mul α)).deriv
    rw [h1]
    have hd_s2 : HasDerivAt (fun y : ℝ ↦ y / Real.sqrt (1 + y ^ 2))
        (1 / Real.sqrt (1 + x₀ ^ 2) ^ 3) x₀ := by
      have hq_pos : 0 < Real.sqrt (1 + x₀ ^ 2) := Real.sqrt_pos.mpr (by positivity)
      have hd_s : HasDerivAt (fun r : ℝ ↦ Real.sqrt (1 + r ^ 2))
          (x₀ / Real.sqrt (1 + x₀ ^ 2)) x₀ := by
        have h0 : HasDerivAt (fun r : ℝ ↦ 1 + r ^ 2) (2 * x₀) x₀ := by
          simpa using (hasDerivAt_pow 2 x₀).const_add 1
        refine (h0.sqrt (by positivity)).congr_deriv ?_
        field_simp
      refine ((hasDerivAt_id x₀).div hd_s hq_pos.ne').congr_deriv ?_
      have hsq : Real.sqrt (1 + x₀ ^ 2) ^ 2 = 1 + x₀ ^ 2 := Real.sq_sqrt (by positivity)
      simp only [id_eq]
      field_simp [hq_pos.ne']
      nlinarith [hsq]
    exact (((contDiff_two_deriv_one hz_c2).differentiable
      one_ne_zero).differentiableAt.hasDerivAt.add (hd_s2.const_mul α)).deriv
  have hcurv_le : 1 / Real.sqrt (1 + x₀ ^ 2) ^ 3 ≤ 1 := by
    have hq1 : 1 ≤ Real.sqrt (1 + x₀ ^ 2) := by
      simpa using Real.sqrt_le_sqrt (by linarith [sq_nonneg x₀] : 1 ≤ 1 + x₀ ^ 2)
    exact div_le_one_of_le₀ (one_le_pow₀ hq1) (by positivity)
  refine ⟨x₀, le_rfl, ?_, fun y ↦ ?_⟩
  · nlinarith
  · have h1 := hg_ge y
    dsimp [g] at h1
    linarith [Real.sqrt_pos.mpr (by positivity : 0 < 1 + x₀ ^ 2),
      mul_pos hα (Real.sqrt_pos.mpr (by positivity : 0 < 1 + x₀ ^ 2))]

/-- Uniform $\sqrt{\varepsilon}$ lower barrier (`\label{lm:wbd}` third claim): under
`\eqref{assumption4}`, $w_{-,\varepsilon}^0(x) - C\sqrt{\varepsilon} \le w_\varepsilon(t, x)$
for all $t \ge 0, x \in \mathbb{R}$. -/
theorem IsClassicalFullSol.fullLogV_ge_branchNegOf_sub_sqrt {ε μ C₀ C₄ : ℝ} (hε1 : ε ≤ 1)
    {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} (h : IsClassicalFullSol ε μ u₀ v₀ u v)
    (hAssump : IsFullInitAssump ε μ C₀ u₀ v₀)
    (hBr : IsBranchC2Assump ε μ C₀ v₀)
    (hA4 : IsAssumption4 ε μ C₄ u₀ v₀) (hC₄ : 0 < C₄) :
    let B₀ : ℝ := Real.exp C₀ + μ * C₀ + 2 * C₀
    let M₁ : ℝ := max C₀ ((B₀ + 1) / μ)
    ∀ t ≥ 0, ∀ x,
      branchNegOf μ (Real.log (v₀ x)) - Real.sqrt (2 * Real.exp M₁ * C₄) * Real.sqrt ε ≤
        fullLogV v t x := by
  intro B₀ M₁ t ht x
  have ⟨hε, hμ, hC₀, _, hv₀_c2, hu₀_bd, _, _, hv₀_pos, _, _, _, _, hw₀_bd⟩ := hAssump
  rcases eq_or_lt_of_le ht with rfl | ht
  · rw [fullLogV_def, h.1.v_zero x]
    have hwn_le : branchNegOf μ (Real.log (v₀ x)) ≤ Real.log (v₀ x) := by
      rcases le_total (Real.log (v₀ x)) (Real.log μ) with hle | hle
      · rw [branchNegOf_eq_self hμ hle]
      · exact (branchNegOf_le_log μ _).trans hle
    have hsqrt_nn : 0 ≤ Real.sqrt (2 * Real.exp M₁ * C₄) * Real.sqrt ε :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    linarith
  have hM₁_nn : 0 ≤ M₁ := hC₀.le.trans (le_max_left _ _)
  have hw_lo := (h.fullLogV_lower_bound hε1 hAssump t ht.le x).1
  have hw_hi := (h.1.fullLogV_le_branchPosOf hε hμ (fun y ↦ (hu₀_bd y).1.le) hv₀_pos ht.le x).1
  have hw₀_abs : ∀ y, |Real.log (v₀ y)| ≤ C₀ := fun y ↦ by
    linarith [hw₀_bd y, abs_nonneg (deriv (fun z ↦ Real.log (v₀ z)) y)]
  let wn : ℝ → ℝ := fun y ↦ branchNegOf μ (Real.log (v₀ y))
  let z : ℝ → ℝ := fun y ↦ fullLogV v t y - wn y
  have hz_c2 : ContDiff ℝ 2 z := (h.contDiff_fullLogV_x hv₀_pos hv₀_c2 ht.le).sub hBr.1
  have hz_bd : ∀ y, |z y| ≤ M₁ + 2 * C₀ := fun y ↦ by
    have hylo := (h.fullLogV_lower_bound hε1 hAssump t ht.le y).1
    have hyhi := (h.1.fullLogV_le_branchPosOf hε hμ (fun r ↦ (hu₀_bd r).1.le) hv₀_pos ht.le y).1
    have hwn : |wn y| ≤ C₀ := (hBr.2.2.1 y).1
    dsimp only [z]
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp (hw₀_abs y)).2, (abs_le.mp hwn).1, (abs_le.mp hwn).2]
  have h_bound : ∀ α > 0,
      branchNegOf μ (Real.log (v₀ x)) -
        Real.sqrt (2 * Real.exp M₁ * (ε ^ 2 * α + C₄ * ε)) -
        α * Real.sqrt (1 + x ^ 2) ≤ fullLogV v t x := by
    intro α hα
    obtain ⟨x₀, _, hd2z, hx₀_min_x⟩ := exists_penalized_min_second_deriv hz_c2 hz_bd hα
    have hpde := h.fullLogV_fisherKPP_pde hε.ne' hv₀_pos hv₀_c2 ht x₀
    have hdt_le : deriv (fun s ↦ fullLogV v s x₀) t ≤ 0 := by
      rw [(h.1.hasDerivAt_fullLogV_t hv₀_pos ht x₀).deriv]
      exact neg_nonpos.mpr (h.1.nonneg_u hε (fun y ↦ (hu₀_bd y).1.le) t ht.le x₀)
    have hd2_split : deriv (deriv (fun y ↦ Real.log (v₀ y) - wn y)) x₀ =
        deriv (deriv (fun y ↦ Real.log (v₀ y))) x₀ - deriv (deriv wn) x₀ := by
      have hw₀_c2 : ContDiff ℝ 2 (fun y ↦ Real.log (v₀ y)) :=
        hv₀_c2.log fun y ↦ (hv₀_pos y).ne'
      have hfn : deriv (fun y ↦ Real.log (v₀ y) - wn y) =
          fun y ↦ deriv (fun r ↦ Real.log (v₀ r)) y - deriv wn y := funext fun y ↦
        (((hw₀_c2.differentiable (by norm_num)).differentiableAt.hasDerivAt).sub
          ((hBr.1.differentiable (by norm_num)).differentiableAt.hasDerivAt)).deriv
      rw [hfn]
      exact (((contDiff_two_deriv_one hw₀_c2).differentiable
        one_ne_zero).differentiableAt.hasDerivAt.sub
        ((contDiff_two_deriv_one hBr.1).differentiable
          one_ne_zero).differentiableAt.hasDerivAt).deriv
    have hd2z_eq : deriv (deriv z) x₀ =
        deriv (deriv (fullLogV v t)) x₀ - deriv (deriv wn) x₀ := by
      have hfn : deriv z = fun y ↦ deriv (fullLogV v t) y - deriv wn y := funext fun y ↦
        ((((h.contDiff_fullLogV_x hv₀_pos hv₀_c2 ht.le).differentiable
          (by norm_num)).differentiableAt.hasDerivAt).sub
          ((hBr.1.differentiable (by norm_num)).differentiableAt.hasDerivAt)).deriv
      rw [hfn]
      exact (((contDiff_two_deriv_one
        (h.contDiff_fullLogV_x hv₀_pos hv₀_c2 ht.le)).differentiable
        one_ne_zero).differentiableAt.hasDerivAt.sub
        ((contDiff_two_deriv_one hBr.1).differentiable
          one_ne_zero).differentiableAt.hasDerivAt).deriv
    have ha4 := hA4 x₀
    rw [hd2_split] at ha4
    have hQ_eq : entropyQTilde μ (wn x₀) = entropyQTilde μ (Real.log (v₀ x₀)) :=
      entropyQTilde_branchNegOf hμ _
    have hQ_x₀ : entropyQTilde μ (fullLogV v t x₀) - entropyQTilde μ (wn x₀) ≤
        ε ^ 2 * α + C₄ * ε := by
      have heps_dt : ε * deriv (fun s ↦ fullLogV v s x₀) t ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hε.le hdt_le
      nlinarith [sq_nonneg ε]
    have hz_x₀ := hx₀_min_x x
    rcases le_or_gt 0 (z x₀) with hz0_nn | hz0_neg
    · dsimp only [z] at hz0_nn hz_x₀
      have h0 : 0 ≤ Real.sqrt (2 * Real.exp M₁ * (ε ^ 2 * α + C₄ * ε)) := by positivity
      linarith
    · have hw_x₀_lt : fullLogV v t x₀ < wn x₀ := sub_neg.mp hz0_neg
      have hw_x₀_lo : -M₁ ≤ fullLogV v t x₀ := (h.fullLogV_lower_bound hε1 hAssump t ht.le x₀).1
      have hwn_le_log : wn x₀ ≤ Real.log μ := branchNegOf_le_log μ _
      have hquad : Real.exp (-M₁) * (z x₀) ^ 2 / 2 ≤
          entropyQTilde μ (fullLogV v t x₀) - entropyQTilde μ (wn x₀) := by
        let g : ℝ → ℝ := fun s ↦ entropyQTilde μ s - entropyQTilde μ (wn x₀) -
          (Real.exp (wn x₀) - μ) * (s - wn x₀) - Real.exp (-M₁) * (s - wn x₀) ^ 2 / 2
        have hg_deriv : ∀ s, HasDerivAt g
            ((Real.exp s - Real.exp (wn x₀)) - Real.exp (-M₁) * (s - wn x₀)) s := fun s ↦ by
          have hl : HasDerivAt (fun r : ℝ ↦ (Real.exp (wn x₀) - μ) * (r - wn x₀))
              (Real.exp (wn x₀) - μ) s := by
            simpa using ((hasDerivAt_id s).sub_const (wn x₀)).const_mul (Real.exp (wn x₀) - μ)
          refine ((((hasDerivAt_entropyQTilde μ s).sub_const _).sub hl).sub
            (hasDerivAt_quad_half _ (wn x₀) s)).congr_deriv ?_
          ring
        have hg_anti : AntitoneOn g (Icc (-M₁) (wn x₀)) := by
          refine antitoneOn_of_deriv_nonpos (convex_Icc (-M₁) (wn x₀))
            (fun s _ ↦ (hg_deriv s).continuousAt.continuousWithinAt)
            (fun s _ ↦ (hg_deriv s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
          rw [interior_Icc] at hs
          rw [(hg_deriv s).deriv, sub_nonpos]
          have hmono_exp : MonotoneOn (fun r : ℝ ↦ Real.exp r - Real.exp (-M₁) * r)
              (Ici (-M₁)) :=
            monotoneOn_of_deriv_nonneg (convex_Ici (-M₁))
              (Real.continuous_exp.sub (continuous_const.mul continuous_id)).continuousOn
              (fun r _ ↦ (Real.differentiableAt_exp.sub
                ((differentiableAt_id).const_mul _)).differentiableWithinAt)
              fun r hr ↦ by
                rw [interior_Ici] at hr
                have hd : HasDerivAt (fun u : ℝ ↦ Real.exp u - Real.exp (-M₁) * u)
                    (Real.exp r - Real.exp (-M₁)) r := by
                  have hl : HasDerivAt (fun u : ℝ ↦ Real.exp (-M₁) * u) (Real.exp (-M₁)) r := by
                    simpa using (hasDerivAt_id r).const_mul (Real.exp (-M₁))
                  refine ((Real.hasDerivAt_exp r).sub hl).congr_of_eventuallyEq
                    (f := fun u : ℝ ↦ Real.exp u - Real.exp (-M₁) * u)
                    (Eventually.of_forall fun _ ↦ rfl)
                rw [hd.deriv, sub_nonneg]
                exact Real.exp_le_exp.mpr hr.le
          have hle_exp := hmono_exp hs.1.le (hs.1.trans hs.2).le hs.2.le
          dsimp only at hle_exp
          linarith
        have hg_ge : g (wn x₀) ≤ g (fullLogV v t x₀) :=
          hg_anti ⟨hw_x₀_lo, hw_x₀_lt.le⟩ ⟨hw_x₀_lo.trans hw_x₀_lt.le, le_rfl⟩ hw_x₀_lt.le
        have hg0 : g (wn x₀) = 0 := by simp [g]
        rw [hg0] at hg_ge
        have hlin_nn : 0 ≤ (Real.exp (wn x₀) - μ) * (fullLogV v t x₀ - wn x₀) := by
          refine mul_nonneg_of_nonpos_of_nonpos ?_ (sub_nonpos.mpr hw_x₀_lt.le)
          rw [sub_nonpos, ← Real.exp_log hμ]
          exact Real.exp_le_exp.mpr hwn_le_log
        dsimp [g] at hg_ge
        linarith
      have hsq_le : (-z x₀) ^ 2 ≤ 2 * Real.exp M₁ * (ε ^ 2 * α + C₄ * ε) := by
        have hexp_pos : 0 < Real.exp M₁ := Real.exp_pos M₁
        have h1 : (-z x₀) ^ 2 / 2 ≤ Real.exp M₁ * (ε ^ 2 * α + C₄ * ε) := by
          calc (-z x₀) ^ 2 / 2 = Real.exp M₁ * (Real.exp (-M₁) * (z x₀) ^ 2 / 2) := by
                rw [Real.exp_neg]; field_simp
            _ ≤ Real.exp M₁ * (entropyQTilde μ (fullLogV v t x₀) - entropyQTilde μ (wn x₀)) :=
                mul_le_mul_of_nonneg_left hquad hexp_pos.le
            _ ≤ Real.exp M₁ * (ε ^ 2 * α + C₄ * ε) :=
                mul_le_mul_of_nonneg_left hQ_x₀ hexp_pos.le
        linarith
      have hneg_le : -z x₀ ≤ Real.sqrt (2 * Real.exp M₁ * (ε ^ 2 * α + C₄ * ε)) := by
        rw [← Real.sqrt_sq (neg_nonneg.mpr hz0_neg.le)]
        exact Real.sqrt_le_sqrt hsq_le
      dsimp only [z, wn] at hz_x₀ hneg_le
      linarith
  refine le_of_tendsto_of_tendsto
    (f := fun α : ℝ ↦ branchNegOf μ (Real.log (v₀ x)) -
      Real.sqrt (2 * Real.exp M₁ * (ε ^ 2 * α + C₄ * ε)) - α * Real.sqrt (1 + x ^ 2))
    (g := fun _ ↦ fullLogV v t x) (b := 𝓝[>] (0 : ℝ))
    ?_ tendsto_const_nhds (Eventually.mono self_mem_nhdsWithin fun α hα ↦ h_bound α hα)
  have hlim : Tendsto (fun α : ℝ ↦ branchNegOf μ (Real.log (v₀ x)) -
      Real.sqrt (2 * Real.exp M₁ * (ε ^ 2 * α + C₄ * ε)) - α * Real.sqrt (1 + x ^ 2))
      (𝓝 (0 : ℝ))
      (𝓝 (branchNegOf μ (Real.log (v₀ x)) -
        Real.sqrt (2 * Real.exp M₁ * (ε ^ 2 * 0 + C₄ * ε)) - 0 * Real.sqrt (1 + x ^ 2))) :=
    Continuous.continuousAt (by fun_prop)
  have heq : branchNegOf μ (Real.log (v₀ x)) -
      Real.sqrt (2 * Real.exp M₁ * (ε ^ 2 * 0 + C₄ * ε)) - 0 * Real.sqrt (1 + x ^ 2) =
      branchNegOf μ (Real.log (v₀ x)) - Real.sqrt (2 * Real.exp M₁ * C₄) * Real.sqrt ε := by
    rw [mul_zero, zero_add, zero_mul, sub_zero, ← mul_assoc,
      Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.exp M₁ * C₄)]
  rw [heq] at hlim
  exact hlim.mono_left nhdsWithin_le_nhds

/-! ### Global classical existence bridge from `IsFullInitAssump` -/

/-- Initial data satisfying `IsFullInitAssump` is globally Lipschitz. -/
lemma initAssump_lipschitz {ε μ C₀ : ℝ} {u₀ v₀ : ℝ → ℝ}
    (hAssump : IsFullInitAssump ε μ C₀ u₀ v₀) :
    (∃ Lu : ℝ≥0, LipschitzWith Lu u₀) ∧ (∃ Lv : ℝ≥0, LipschitzWith Lv v₀) := by
  obtain ⟨hε, _, hC₀, hu₀_cd, hv₀_cd, hu₀_bd, _, _, hv₀_pos, _, hdu₀_bd, _, _, hw₀_bd⟩ := hAssump
  have hu₀_diff : Differentiable ℝ u₀ := hu₀_cd.differentiable (by norm_num)
  have hv₀_diff : Differentiable ℝ v₀ := hv₀_cd.differentiable (by norm_num)
  refine ⟨⟨⟨C₀ ^ 2 / ε ^ 2, by positivity⟩, ?_⟩,
      ⟨⟨Real.exp C₀ * C₀, by positivity⟩, ?_⟩⟩
  · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.dist_eq, Real.dist_eq, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
    refine convex_univ.norm_image_sub_le_of_norm_deriv_le (fun z _ ↦ hu₀_diff.differentiableAt)
      (fun z _ ↦ ?_) (mem_univ x) (mem_univ y)
    have hlog : HasDerivAt (fun r ↦ ε * Real.log (u₀ r)) (ε * (deriv u₀ z / u₀ z)) z :=
      ((hu₀_diff z).hasDerivAt.log (hu₀_bd z).1.ne').const_mul ε
    have hdu : deriv u₀ z = u₀ z * (ε⁻¹ * deriv (fun r ↦ ε * Real.log (u₀ r)) z) := by
      rw [hlog.deriv]
      field_simp [hε.ne', (hu₀_bd z).1.ne']
    rw [Real.norm_eq_abs, hdu, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hε),
      abs_of_pos (hu₀_bd z).1]
    have hu_le : u₀ z ≤ C₀ / ε := (le_div_iff₀' hε).mpr (hu₀_bd z).2
    calc u₀ z * (ε⁻¹ * |deriv (fun r ↦ ε * Real.log (u₀ r)) z|)
        ≤ (C₀ / ε) * (ε⁻¹ * C₀) :=
          mul_le_mul hu_le (mul_le_mul_of_nonneg_left (hdu₀_bd z) (inv_nonneg.mpr hε.le))
            (by positivity) (by positivity)
      _ = C₀ ^ 2 / ε ^ 2 := by ring
  · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.dist_eq, Real.dist_eq, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
    refine convex_univ.norm_image_sub_le_of_norm_deriv_le (fun z _ ↦ hv₀_diff.differentiableAt)
      (fun z _ ↦ ?_) (mem_univ x) (mem_univ y)
    have hlog : HasDerivAt (fun r ↦ Real.log (v₀ r)) (deriv v₀ z / v₀ z) z :=
      (hv₀_diff z).hasDerivAt.log (hv₀_pos z).ne'
    have hdv : deriv v₀ z = v₀ z * deriv (fun r ↦ Real.log (v₀ r)) z := by
      rw [hlog.deriv]
      field_simp [(hv₀_pos z).ne']
    have hw₀_abs : |Real.log (v₀ z)| ≤ C₀ := by
      linarith [hw₀_bd z, abs_nonneg (deriv (fun r ↦ Real.log (v₀ r)) z)]
    have hdw₀_abs : |deriv (fun r ↦ Real.log (v₀ r)) z| ≤ C₀ := by
      linarith [hw₀_bd z, abs_nonneg (Real.log (v₀ z))]
    have hv_le : v₀ z ≤ Real.exp C₀ := by
      rw [← Real.exp_log (hv₀_pos z)]
      exact Real.exp_le_exp.mpr (abs_le.mp hw₀_abs).2
    rw [Real.norm_eq_abs, hdv, abs_mul, abs_of_pos (hv₀_pos z)]
    exact mul_le_mul hv_le hdw₀_abs (abs_nonneg _) (Real.exp_pos _).le

private lemma initAssump_bounds {ε μ C₀ : ℝ} {u₀ v₀ : ℝ → ℝ}
    (hAssump : IsFullInitAssump ε μ C₀ u₀ v₀) :
    (∀ x, 0 ≤ u₀ x) ∧ (∀ x, u₀ x ≤ C₀ / ε) ∧ (∀ x, 0 ≤ v₀ x) ∧ (∀ x, v₀ x ≤ Real.exp C₀) := by
  have ⟨hε, _, _, _, _, hu₀_bd, _, _, hv₀_pos, _, _, _, _, hw₀_bd⟩ := hAssump
  refine ⟨fun x ↦ (hu₀_bd x).1.le, fun x ↦ (le_div_iff₀' hε).mpr (hu₀_bd x).2,
    fun x ↦ (hv₀_pos x).le, fun x ↦ ?_⟩
  have hw₀_abs : |Real.log (v₀ x)| ≤ C₀ := by
    linarith [hw₀_bd x, abs_nonneg (deriv (fun y ↦ Real.log (v₀ y)) x)]
  rw [← Real.exp_log (hv₀_pos x)]
  exact Real.exp_le_exp.mpr (abs_le.mp hw₀_abs).2

/-- Uniform spatial shift exponential bound on finite slabs $[0, T] \times \mathbb{R}$: any global
classical solution `IsDiffSol` arising from `IsFullInitAssump` satisfies
$u_\varepsilon(t, x + h) \le \exp(M_{\mathrm{shift}} |h|) u_\varepsilon(t, x)$. -/
lemma IsDiffSol.shift_le_of_initAssump {ε μ C₀ : ℝ}
    {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} (h : IsDiffSol ε μ u₀ v₀ u v)
    (hAssump : IsFullInitAssump ε μ C₀ u₀ v₀) {T : ℝ} (hT : 0 < T) :
    ∃ M_shift : ℝ, 0 ≤ M_shift ∧ ∀ h_step : ℝ, ∀ t ∈ Icc 0 T, ∀ x : ℝ,
      u t (x + h_step) ≤ Real.exp (M_shift * |h_step|) * u t x := by
  obtain ⟨hu₀_lip, hv₀_lip⟩ := initAssump_lipschitz hAssump
  obtain ⟨hu₀_nn, hu₀_le, hv₀_nn, hv₀_le⟩ := initAssump_bounds hAssump
  obtain ⟨hε, hμ, hC₀, hu₀_cd, hv₀_cd, hu₀_bd, _, _, hv₀_pos, _, hdu₀_bd, _, _, hw₀_bd⟩ := hAssump
  have hdw₀_abs : ∀ x, |deriv (fun y ↦ Real.log (v₀ y)) x| ≤ C₀ := fun x ↦ by
    linarith [hw₀_bd x, abs_nonneg (Real.log (v₀ x))]
  obtain ⟨hu_cd, _, hdx_cont, _, h_slab⟩ := h.interior_regular hε hu₀_cd hu₀_nn hu₀_le hu₀_lip
    hv₀_cd hv₀_nn hv₀_le hv₀_lip
  obtain ⟨M, hM0, hM⟩ := h_slab T hT
  obtain ⟨Mu, hMu⟩ := h.exists_bound hT
  let Mv' : ℝ := Real.exp C₀ * (C₀ + M * T)
  have hv_lip : ∀ t ∈ Icc 0 T, ∀ x z : ℝ, |v t z - v t x| ≤ Mv' * |z - x| := by
    intro t ht x z
    have hduc : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (u p.1) p.2) (Icc 0 T ×ˢ univ) :=
      hdx_cont.mono (prod_mono Icc_subset_Ici_self Subset.rfl)
    have hv_deriv : ∀ y : ℝ, HasDerivAt (v t)
        (deriv v₀ y * Real.exp (-∫ s in (0 : ℝ)..t, u s y) +
          v₀ y * (-(∫ s in (0 : ℝ)..t, deriv (u s) y) *
            Real.exp (-∫ s in (0 : ℝ)..t, u s y))) y := fun y ↦ by
      have hdf_m : AEStronglyMeasurable (fun s ↦ deriv (u s) y)
          (volume.restrict (uIoc 0 t)) := by
        rw [Set.uIoc_of_le ht.1]
        exact ((hduc.comp (continuous_id.prodMk continuous_const).continuousOn
          (s := Icc 0 t) fun s hs ↦ ⟨⟨hs.1, hs.2.trans ht.2⟩, mem_univ y⟩
            ).aestronglyMeasurable
            measurableSet_Icc).mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
      have hI_deriv := hasDerivAt_integral_param_real (f := u) (df := fun s r ↦ deriv (u s) r)
        (bound := fun _ ↦ M)
        (fun r ↦ by
          rw [Set.uIoc_of_le ht.1]
          exact ((h.continuousOn_u.comp (continuous_id.prodMk continuous_const).continuousOn
            (s := Icc 0 t) fun s hs ↦ ⟨hs.1, mem_univ r⟩).aestronglyMeasurable
              measurableSet_Icc).mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
        ((h.continuousOn_u.comp (continuous_id.prodMk continuous_const).continuousOn
          (s := Icc 0 t) fun s hs ↦ ⟨hs.1, mem_univ y⟩).intervalIntegrable_of_Icc ht.1)
        hdf_m
        (fun s hs r _ ↦ by
          rw [Set.uIoc_of_le ht.1] at hs
          exact (hM s ⟨hs.1, hs.2.trans ht.2⟩ r).1)
        intervalIntegrable_const
        (fun s hs r _ ↦ by
          rw [Set.uIoc_of_le ht.1] at hs
          exact ((hu_cd s hs.1.le).differentiable (by norm_num)).differentiableAt.hasDerivAt)
      have hv₀_da : DifferentiableAt ℝ v₀ y :=
        (hv₀_cd.differentiable (by norm_num)).differentiableAt
      have hprod := hv₀_da.hasDerivAt.mul hI_deriv.neg.exp
      refine (hprod.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)).congr_deriv ?_
      · simp only [Pi.mul_apply, Pi.neg_apply]
        exact h.v_eq_mul_exp_neg_integral ht.1 r
      · simp only [Pi.neg_apply]
        ring
    have hv_diff : Differentiable ℝ (v t) := fun y ↦ (hv_deriv y).differentiableAt
    have hv_bd : ∀ y : ℝ, ‖deriv (v t) y‖ ≤ Mv' := fun y ↦ by
      rw [Real.norm_eq_abs, (hv_deriv y).deriv]
      have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t, u s y :=
        intervalIntegral.integral_nonneg ht.1 fun s hs ↦ h.nonneg_u hε hu₀_nn s hs.1 y
      have hexp_le : Real.exp (-∫ s in (0 : ℝ)..t, u s y) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr hint_nn)
      have hexp_nn : 0 ≤ Real.exp (-∫ s in (0 : ℝ)..t, u s y) := (Real.exp_pos _).le
      have hdv₀_bd : |deriv v₀ y| ≤ Real.exp C₀ * C₀ := by
        have hlog : HasDerivAt (fun r ↦ Real.log (v₀ r)) (deriv v₀ y / v₀ y) y :=
          ((hv₀_cd.differentiable (by norm_num)).differentiableAt.hasDerivAt).log
            (hv₀_pos y).ne'
        have hdv : deriv v₀ y = v₀ y * deriv (fun r ↦ Real.log (v₀ r)) y := by
          rw [hlog.deriv]; field_simp [(hv₀_pos y).ne']
        rw [hdv, abs_mul, abs_of_pos (hv₀_pos y)]
        exact mul_le_mul (hv₀_le y) (hdw₀_abs y) (abs_nonneg _) (Real.exp_pos _).le
      have hI_bd : |∫ s in (0 : ℝ)..t, deriv (u s) y| ≤ M * T := by
        have h1 : ‖∫ s in (0 : ℝ)..t, deriv (u s) y‖ ≤ M * |t - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
            rw [uIoc_of_le ht.1] at hs
            exact (hM s ⟨hs.1, hs.2.trans ht.2⟩ y).1
        rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left ht.2 hM0)
      calc |deriv v₀ y * Real.exp (-∫ s in (0 : ℝ)..t, u s y) +
              v₀ y * (-(∫ s in (0 : ℝ)..t, deriv (u s) y) *
                Real.exp (-∫ s in (0 : ℝ)..t, u s y))|
          ≤ |deriv v₀ y * Real.exp (-∫ s in (0 : ℝ)..t, u s y)| +
              |v₀ y * (-(∫ s in (0 : ℝ)..t, deriv (u s) y) *
                Real.exp (-∫ s in (0 : ℝ)..t, u s y))| := abs_add_le _ _
        _ = |deriv v₀ y| * Real.exp (-∫ s in (0 : ℝ)..t, u s y) +
              v₀ y * |∫ s in (0 : ℝ)..t, deriv (u s) y| *
                Real.exp (-∫ s in (0 : ℝ)..t, u s y) := by
              rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg hexp_nn,
                abs_of_pos (hv₀_pos y)]
              ring
        _ ≤ (Real.exp C₀ * C₀) * 1 + Real.exp C₀ * (M * T) * 1 := by
              have hv_y := hv₀_le y
              gcongr
        _ = Mv' := by dsimp only [Mv']; ring
    rw [← Real.norm_eq_abs, ← Real.norm_eq_abs]
    exact convex_univ.norm_image_sub_le_of_norm_deriv_le (fun y _ ↦ hv_diff.differentiableAt)
      (fun y _ ↦ hv_bd y) (mem_univ x) (mem_univ z)
  set A : ℝ := C₀ / ε
  set B : ℝ := Mv' / ε
  set γ : ℝ := Real.exp C₀ / ε
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  have hγ0 : 0 ≤ γ := by positivity
  have hMu0 : 0 ≤ Mu := (abs_nonneg (u 0 0)).trans (hMu 0 ⟨le_rfl, hT.le⟩ 0).1
  have hu_shift : ∀ h_step : ℝ, ∀ t ∈ Icc 0 T, ∀ x : ℝ,
      u t (x + h_step) ≤ Real.exp ((A + B * t) * |h_step|) * u t x := by
    intro h_step
    let E : ℝ → ℝ := fun t ↦ Real.exp (A * |h_step| + B * t * |h_step|)
    let w : ℝ → ℝ → ℝ := fun t x ↦ Real.exp (-γ * t) * (u t (x + h_step) - E t * u t x)
    have hw_cont : ContinuousOn (Function.uncurry w) (Icc 0 T ×ˢ univ) := by
      have hu_shift_cont : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 (p.2 + h_step))
          (Icc 0 T ×ˢ univ) :=
        h.continuousOn_u.comp
          (continuous_fst.prodMk (continuous_snd.add continuous_const)).continuousOn
          fun p hp ↦ ⟨hp.1.1, mem_univ _⟩
      have hu_cc : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ) :=
        h.continuousOn_u.mono (prod_mono Icc_subset_Ici_self Subset.rfl)
      have hexp1 : Continuous (fun p : ℝ × ℝ ↦ Real.exp (-γ * p.1)) := by fun_prop
      have hexp2 : Continuous (fun p : ℝ × ℝ ↦ E p.1) := by dsimp only [E]; fun_prop
      exact hexp1.continuousOn.mul (hu_shift_cont.sub (hexp2.continuousOn.mul hu_cc))
    have hw_bdd : BddAbove (Function.uncurry (w - (0 : ℝ → ℝ → ℝ)) '' (Icc 0 T ×ˢ univ)) := by
      refine ⟨Mu, ?_⟩
      rintro _ ⟨⟨t, x⟩, ⟨ht, _⟩, rfl⟩
      simp only [Function.uncurry_apply_pair, sub_zero, w]
      have hexp_le1 : Real.exp (-γ * t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ0) ht.1)
      have hexp_nn : 0 ≤ Real.exp (-γ * t) := (Real.exp_pos _).le
      have hu1 : u t (x + h_step) ≤ Mu := (abs_le.mp (hMu t ht (x + h_step)).1).2
      have hu2 : 0 ≤ u t x := h.nonneg_u hε hu₀_nn t ht.1 x
      have hE_nn : 0 ≤ E t := (Real.exp_pos _).le
      by_cases hpos : 0 ≤ u t (x + h_step) - E t * u t x
      · calc Real.exp (-γ * t) * (u t (x + h_step) - E t * u t x)
            ≤ 1 * (u t (x + h_step) - E t * u t x) := mul_le_mul_of_nonneg_right hexp_le1 hpos
          _ ≤ Mu := by nlinarith
      · push Not at hpos
        have hle0 : Real.exp (-γ * t) * (u t (x + h_step) - E t * u t x) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hexp_nn hpos.le
        exact hle0.trans hMu0
    have hw_cd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ContDiffAt ℝ 2 (w t) x := fun t ht x ↦ by
      have h1 : ContDiff ℝ 2 (fun y ↦ u t (y + h_step)) :=
        (hu_cd t ht.1.le).comp (contDiff_id.add contDiff_const)
      exact (contDiff_const.mul (h1.sub (contDiff_const.mul (hu_cd t ht.1.le)))).contDiffAt
    have hw_deriv_t : ∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun s ↦ w s x)
        (-γ * w t x + Real.exp (-γ * t) * (deriv (fun s ↦ u s (x + h_step)) t -
          (B * |h_step| * E t * u t x + E t * deriv (fun s ↦ u s x) t))) t := fun t ht x ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-γ * s)) (-γ * Real.exp (-γ * t)) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-γ)).exp
      have h2 : HasDerivAt (fun s ↦ u s (x + h_step)) (deriv (fun s ↦ u s (x + h_step)) t) t :=
        (h.differentiableAt_u_t ht.1 (x + h_step)).hasDerivAt
      have h3 : HasDerivAt E (B * |h_step| * E t) t := by
        have ha : HasDerivAt (fun s : ℝ ↦ A * |h_step| + B * s * |h_step|)
            (B * |h_step|) t := by
          have := ((hasDerivAt_id t).const_mul B).mul_const |h_step|
          simpa using this.const_add (A * |h_step|)
        simpa [E, mul_comm] using ha.exp
      have h4 : HasDerivAt (fun s ↦ u s x) (deriv (fun s ↦ u s x) t) t :=
        (h.differentiableAt_u_t ht.1 x).hasDerivAt
      refine (h1.mul (h2.sub (h3.mul h4))).congr_deriv ?_
      simp only [Pi.sub_apply, Pi.mul_apply, w]
      ring
    have hw_deriv_xx : ∀ t ∈ Ioo 0 T, ∀ x, deriv (deriv (w t)) x =
        Real.exp (-γ * t) * (deriv (deriv (u t)) (x + h_step) - E t * deriv (deriv (u t)) x) :=
      fun t ht x ↦ by
        have hu_cd2 := hu_cd t ht.1.le
        have hu_d1 : Differentiable ℝ (u t) := hu_cd2.differentiable (by norm_num)
        have hu_d2 : Differentiable ℝ (deriv (u t)) :=
          (contDiff_two_deriv_one hu_cd2).differentiable one_ne_zero
        have hdw : deriv (w t) = fun y ↦
            Real.exp (-γ * t) * (deriv (u t) (y + h_step) - E t * deriv (u t) y) :=
          funext fun y ↦ by
            have hs : HasDerivAt (fun r ↦ u t (r + h_step)) (deriv (u t) (y + h_step)) y := by
              convert (hu_d1 (y + h_step)).hasDerivAt.comp y
                ((hasDerivAt_id y).add_const h_step) using 1
              · rfl
              · ring
            exact ((hs.sub ((hu_d1 y).hasDerivAt.const_mul (E t))).const_mul
              (Real.exp (-γ * t))).deriv
        rw [hdw]
        have hs2 : HasDerivAt (fun r ↦ deriv (u t) (r + h_step))
            (deriv (deriv (u t)) (x + h_step)) x := by
          convert (hu_d2 (x + h_step)).hasDerivAt.comp x
            ((hasDerivAt_id x).add_const h_step) using 1
          · rfl
          · ring
        exact ((hs2.sub ((hu_d2 x).hasDerivAt.const_mul (E t))).const_mul
          (Real.exp (-γ * t))).deriv
    have hcmp : ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ x, w t x ≤ (0 : ℝ → ℝ → ℝ) t x := by
      refine le_of_deriv_sub_mul_deriv_deriv_add_mul_deriv_add_mul_le_of_le_initial
        (a := fun _ _ ↦ ε) (b := fun _ _ ↦ 0)
        (c := fun t x ↦ ε⁻¹ * (v t (x + h_step) - μ) - γ)
        (u := w) (v := fun _ _ ↦ 0) (T := T) (Lam := ε) (β := 0) (γ := 0)
        (fun _ _ _ ↦ hε.le)
        (fun _ _ x ↦ le_mul_of_one_le_right hε.le (by linarith [sq_nonneg x]))
        (fun _ _ _ ↦ by simp)
        (fun t ht x ↦ ?_)
        hw_cont continuousOn_const hw_bdd hw_cd (fun _ _ _ ↦ contDiffAt_const)
        (fun t ht x ↦ (hw_deriv_t t ht x).differentiableAt)
        (fun _ _ _ ↦ differentiableAt_const _)
        (fun t ht x ↦ ?_)
        (fun x ↦ ?_)
      · have hv_le : v t (x + h_step) ≤ Real.exp C₀ :=
          (h.v_le_v_zero hε hu₀_nn hv₀_nn t ht.1.le (x + h_step)).trans (hv₀_le (x + h_step))
        have h1 : ε⁻¹ * (v t (x + h_step) - μ) ≤ γ := by
          calc ε⁻¹ * (v t (x + h_step) - μ) ≤ ε⁻¹ * Real.exp C₀ :=
                mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hε.le)
            _ = γ := by dsimp only [γ]; ring
        linarith
      · simp only [deriv_const', deriv_const, mul_zero, add_zero, sub_self]
        rw [(hw_deriv_t t ht x).deriv, hw_deriv_xx t ht x]
        have hpde1 := h.u_pde ht.1 (x + h_step)
        have hpde2 := h.u_pde ht.1 x
        have hdiff_v : v t (x + h_step) - v t x ≤ Mv' * |h_step| := by
          have h1 := hv_lip t (Ioo_subset_Icc_self ht) x (x + h_step)
          have h2 : |x + h_step - x| = |h_step| := by ring_nf
          rw [h2] at h1
          exact (le_abs_self _).trans h1
        have hexp_nn : 0 ≤ Real.exp (-γ * t) := (Real.exp_pos _).le
        have hE_nn : 0 ≤ E t := (Real.exp_pos _).le
        have hu_nn : 0 ≤ u t x := h.nonneg_u hε hu₀_nn t ht.1.le x
        have hcoeff : ε⁻¹ * (v t (x + h_step) - v t x) - B * |h_step| ≤ 0 := by
          have h1 : ε⁻¹ * (v t (x + h_step) - v t x) ≤ ε⁻¹ * (Mv' * |h_step|) :=
            mul_le_mul_of_nonneg_left hdiff_v (inv_nonneg.mpr hε.le)
          have h2 : ε⁻¹ * (Mv' * |h_step|) = B * |h_step| := by dsimp only [B]; ring
          linarith
        have hid : -γ * w t x + Real.exp (-γ * t) * (deriv (fun s ↦ u s (x + h_step)) t -
              (B * |h_step| * E t * u t x + E t * deriv (fun s ↦ u s x) t)) -
            (ε * (Real.exp (-γ * t) *
              (deriv (deriv (u t)) (x + h_step) - E t * deriv (deriv (u t)) x)) +
              0 * deriv (w t) x + (ε⁻¹ * (v t (x + h_step) - μ) - γ) * w t x) =
            Real.exp (-γ * t) * E t * u t x *
              (ε⁻¹ * (v t (x + h_step) - v t x) - B * |h_step|) := by
          have hu_sh : deriv (fun s ↦ u s (x + h_step)) t =
              ε * deriv (deriv (u t)) (x + h_step) +
                ε⁻¹ * u t (x + h_step) * (v t (x + h_step) - μ) := by linarith [hpde1]
          have hu_unsh : deriv (fun s ↦ u s x) t =
              ε * deriv (deriv (u t)) x + ε⁻¹ * u t x * (v t x - μ) := by linarith [hpde2]
          dsimp only [w]
          rw [hu_sh, hu_unsh]
          ring
        rw [hid]
        exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_nonneg hexp_nn hE_nn) hu_nn) hcoeff
      · dsimp only [w, E]
        simp only [mul_zero, zero_mul, add_zero, Real.exp_zero, one_mul, h.u_zero]
        have hφ_diff : Differentiable ℝ (fun y ↦ ε * Real.log (u₀ y)) := fun y ↦
          ((hu₀_cd.differentiable (by norm_num) y).hasDerivAt.log
            (hu₀_bd y).1.ne').const_mul ε |>.differentiableAt
        have hφ_lip : |ε * Real.log (u₀ (x + h_step)) - ε * Real.log (u₀ x)| ≤ C₀ * |h_step| := by
          have hmvt := convex_univ.norm_image_sub_le_of_norm_deriv_le
            (fun y _ ↦ hφ_diff.differentiableAt)
            (fun y _ ↦ by rw [Real.norm_eq_abs]; exact hdu₀_bd y)
            (mem_univ x) (mem_univ (x + h_step))
          have h2 : ‖(x + h_step) - x‖ = |h_step| := by
            rw [Real.norm_eq_abs]; ring_nf
          simpa [Real.norm_eq_abs, h2] using hmvt
        have hlog_le : Real.log (u₀ (x + h_step)) ≤ Real.log (u₀ x) + A * |h_step| := by
          have h1 : ε * Real.log (u₀ (x + h_step)) ≤ ε * Real.log (u₀ x) + C₀ * |h_step| := by
            linarith [(abs_le.mp hφ_lip).2]
          have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hε.le)
          have ha : ε⁻¹ * (ε * Real.log (u₀ (x + h_step))) = Real.log (u₀ (x + h_step)) := by
            field_simp [hε.ne']
          have hb : ε⁻¹ * (ε * Real.log (u₀ x) + C₀ * |h_step|) =
              Real.log (u₀ x) + A * |h_step| := by
            dsimp only [A]
            field_simp [hε.ne']
          linarith
        have hu_le : u₀ (x + h_step) ≤ Real.exp (A * |h_step|) * u₀ x := by
          rw [← Real.exp_log (hu₀_bd (x + h_step)).1, ← Real.exp_log (hu₀_bd x).1,
            mul_comm, ← Real.exp_add]
          exact Real.exp_le_exp.mpr hlog_le
        linarith
    intro t ht x
    have h1 : w t x ≤ 0 := hcmp ht x
    dsimp only [w, E] at h1
    have h2 : u t (x + h_step) - Real.exp (A * |h_step| + B * t * |h_step|) * u t x ≤ 0 := by
      by_contra hpos
      push Not at hpos
      have : 0 < Real.exp (-γ * t) *
          (u t (x + h_step) - Real.exp (A * |h_step| + B * t * |h_step|) * u t x) :=
        mul_pos (Real.exp_pos _) hpos
      linarith
    have hmul : A * |h_step| + B * t * |h_step| = (A + B * t) * |h_step| := by ring
    rw [hmul] at h2
    linarith
  refine ⟨A + B * T, add_nonneg hA0 (mul_nonneg hB0 hT.le), fun h_step t ht x ↦ ?_⟩
  have h1 := hu_shift h_step t ht x
  have h2 : Real.exp ((A + B * t) * |h_step|) ≤ Real.exp ((A + B * T) * |h_step|) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht.2 hB0)) (abs_nonneg _))
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (h.nonneg_u hε hu₀_nn t ht.1 x))

/-- Uniform relative spatial gradient bound on finite slabs $[0, T] \times \mathbb{R}$: any global
classical solution `IsDiffSol` arising from `IsFullInitAssump` satisfies
$|\partial_x u_\varepsilon(t, x)| \le M_{\mathrm{dx}} u_\varepsilon(t, x)$. -/
lemma IsDiffSol.abs_deriv_x_le_of_initAssump {ε μ C₀ : ℝ}
    {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} (h : IsDiffSol ε μ u₀ v₀ u v)
    (hAssump : IsFullInitAssump ε μ C₀ u₀ v₀) {T : ℝ} (hT : 0 < T) :
    ∃ M_dx : ℝ, 0 ≤ M_dx ∧ ∀ t ∈ Icc 0 T, ∀ x : ℝ, |deriv (u t) x| ≤ M_dx * u t x := by
  obtain ⟨M_dx, hM_dx0, hu_shift⟩ := h.shift_le_of_initAssump hAssump hT
  obtain ⟨hu₀_lip, hv₀_lip⟩ := initAssump_lipschitz hAssump
  obtain ⟨hu₀_nn, hu₀_le, hv₀_nn, hv₀_le⟩ := initAssump_bounds hAssump
  have ⟨hε, _, _, hu₀_cd, hv₀_cd, _, _, _, _, _, _, _, _, _⟩ := hAssump
  obtain ⟨hu_cd, -, -, -, -⟩ := h.interior_regular hε hu₀_cd hu₀_nn hu₀_le hu₀_lip
    hv₀_cd hv₀_nn hv₀_le hv₀_lip
  refine ⟨M_dx, hM_dx0, fun t ht x ↦ ?_⟩
  have hslope_exp : Tendsto (fun r : ℝ ↦ (Real.exp (M_dx * r) - 1) / r)
      (𝓝[>] 0) (𝓝 M_dx) := by
    have hd : HasDerivAt (fun r : ℝ ↦ Real.exp (M_dx * r)) M_dx 0 := by
      refine (((hasDerivAt_id (0 : ℝ)).const_mul M_dx).exp).congr_deriv ?_
      simp
    have hsl := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsGT_le_nhdsNE (0 : ℝ))
    refine hsl.congr' (Eventually.of_forall fun r ↦ ?_)
    rw [slope_def_field, mul_zero, Real.exp_zero, sub_zero]
  have hdu_le : deriv (u t) x ≤ M_dx * u t x := by
    have hsl_u : Tendsto (fun r : ℝ ↦ (u t (x + r) - u t x) / r)
        (𝓝[>] 0) (𝓝 (deriv (u t) x)) := by
      have hd : HasDerivAt (fun r : ℝ ↦ u t (x + r)) (deriv (u t) x) 0 := by
        convert (hu_cd t ht.1).differentiable (by norm_num) (x + 0) |>.hasDerivAt.comp 0
          ((hasDerivAt_id (0 : ℝ)).const_add x) using 1
        · rfl
        · rw [add_zero, mul_one]
      have hsl := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsGT_le_nhdsNE (0 : ℝ))
      refine hsl.congr' (Eventually.of_forall fun r ↦ ?_)
      rw [slope_def_field, add_zero, sub_zero]
    refine le_of_tendsto_of_tendsto hsl_u (hslope_exp.mul_const (u t x))
      (eventually_of_mem self_mem_nhdsWithin fun r (hr : 0 < r) ↦ ?_)
    have h1 := hu_shift r t ht x
    rw [abs_of_pos hr] at h1
    have h3 : u t (x + r) - u t x ≤ (Real.exp (M_dx * r) - 1) * u t x := by nlinarith
    dsimp only
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hr]
    exact h3
  have hdu_ge : -(M_dx * u t x) ≤ deriv (u t) x := by
    have hsl_u_neg : Tendsto (fun r : ℝ ↦ (u t (x + (-r)) - u t x) / (-r))
        (𝓝[>] 0) (𝓝 (deriv (u t) x)) := by
      have hd : HasDerivAt (fun r : ℝ ↦ u t (x + r)) (deriv (u t) x) 0 := by
        convert (hu_cd t ht.1).differentiable (by norm_num) (x + 0) |>.hasDerivAt.comp 0
          ((hasDerivAt_id (0 : ℝ)).const_add x) using 1
        · rfl
        · rw [add_zero, mul_one]
      have hneg : Tendsto (fun r : ℝ ↦ -r) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (continuous_neg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds |>.trans (by simp))
          (eventually_of_mem self_mem_nhdsWithin fun r (hr : 0 < r) ↦ neg_ne_zero.mpr hr.ne')
      have hsl := (hasDerivAt_iff_tendsto_slope.mp hd).comp hneg
      refine hsl.congr' (Eventually.of_forall fun r ↦ ?_)
      simp only [Function.comp_def, slope_def_field, add_zero, sub_zero]
    refine le_of_tendsto_of_tendsto (hslope_exp.mul_const (u t x)).neg hsl_u_neg
      (eventually_of_mem self_mem_nhdsWithin fun r (hr : 0 < r) ↦ ?_)
    have h1 := hu_shift (-r) t ht x
    rw [abs_neg, abs_of_pos hr] at h1
    have h3 : u t (x + (-r)) - u t x ≤ (Real.exp (M_dx * r) - 1) * u t x := by nlinarith
    have hneg_eq : (u t (x + (-r)) - u t x) / (-r) = -(u t (x + (-r)) - u t x) / r := by ring
    dsimp only
    rw [hneg_eq, div_mul_eq_mul_div, ← neg_div, div_le_div_iff_of_pos_right hr, neg_le_neg_iff]
    exact h3
  exact abs_le.mpr ⟨hdu_ge, hdu_le⟩

/-- Uniform spatial Lipschitz growth bound on the Hopf--Cole phase: any global classical solution
`IsDiffSol` arising from `IsFullInitAssump` satisfies
$|\partial_x (\varepsilon \ln u_\varepsilon(t, x))| \le \beta(T) (1 + |x|)$ on every finite slab
$[0, T] \times \mathbb{R}$. -/
theorem IsDiffSol.abs_deriv_hopfCole_le_of_initAssump {ε μ C₀ : ℝ}
    {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} (h : IsDiffSol ε μ u₀ v₀ u v)
    (hAssump : IsFullInitAssump ε μ C₀ u₀ v₀) :
    ∀ T > 0, ∃ β : ℝ, ∀ t ∈ Icc 0 T, ∀ x,
      |deriv (fun y ↦ ε * Real.log (u t y)) x| ≤ β * (1 + |x|) := by
  obtain ⟨hu₀_lip, hv₀_lip⟩ := initAssump_lipschitz hAssump
  obtain ⟨hu₀_nn, hu₀_le, hv₀_nn, hv₀_le⟩ := initAssump_bounds hAssump
  have ⟨hε, _, _, hu₀_cd, hv₀_cd, hu₀_bd, _, _, _, _, _, _, _, _⟩ := hAssump
  obtain ⟨hu_cd, -, -, -, -⟩ := h.interior_regular hε hu₀_cd hu₀_nn hu₀_le hu₀_lip
    hv₀_cd hv₀_nn hv₀_le hv₀_lip
  intro T hT
  obtain ⟨M_dx, hM_dx0, hdu_abs⟩ := h.abs_deriv_x_le_of_initAssump hAssump hT
  refine ⟨ε * M_dx, fun t ht x ↦ ?_⟩
  have hu_pos : 0 < u t x := h.pos_u hε (fun y ↦ (hu₀_bd y).1) t ht.1 x
  have hu_da : DifferentiableAt ℝ (u t) x :=
    ((hu_cd t ht.1).differentiable (by norm_num)).differentiableAt
  have hlog_deriv : HasDerivAt (fun y ↦ ε * Real.log (u t y))
      (ε * (deriv (u t) x / u t x)) x :=
    (hu_da.hasDerivAt.log hu_pos.ne').const_mul ε
  rw [hlog_deriv.deriv, abs_mul, abs_div, abs_of_pos hε, abs_of_pos hu_pos]
  have hdiv_le : |deriv (u t) x| / u t x ≤ M_dx := (div_le_iff₀ hu_pos).mpr (hdu_abs t ht x)
  have heps_le : ε * (|deriv (u t) x| / u t x) ≤ ε * M_dx :=
    mul_le_mul_of_nonneg_left hdiv_le hε.le
  have h1x : (1 : ℝ) ≤ 1 + |x| := le_add_of_nonneg_right (abs_nonneg x)
  calc ε * (|deriv (u t) x| / u t x)
      ≤ ε * M_dx := heps_le
    _ = ε * M_dx * 1 := (mul_one _).symm
    _ ≤ ε * M_dx * (1 + |x|) :=
        mul_le_mul_of_nonneg_left h1x (mul_nonneg hε.le hM_dx0)

/-- Every global classical solution `IsDiffSol` arising from `IsFullInitAssump` satisfies the
full interior regularity and Hopf--Cole gradient growth predicate `IsClassicalFullSol`. -/
theorem IsDiffSol.isClassicalFullSol_of_initAssump {ε μ C₀ : ℝ}
    {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} (h : IsDiffSol ε μ u₀ v₀ u v)
    (hAssump : IsFullInitAssump ε μ C₀ u₀ v₀) :
    IsClassicalFullSol ε μ u₀ v₀ u v := by
  have ⟨hε, _, _, hu₀_cd, hv₀_cd, _, _, _, _, _, _, _, _, _⟩ := hAssump
  obtain ⟨hu₀_lip, hv₀_lip⟩ := initAssump_lipschitz hAssump
  obtain ⟨hu₀_nn, hu₀_le, hv₀_nn, hv₀_le⟩ := initAssump_bounds hAssump
  obtain ⟨h1, h2, h3, h4, h5⟩ := h.interior_regular hε hu₀_cd hu₀_nn hu₀_le hu₀_lip
    hv₀_cd hv₀_nn hv₀_le hv₀_lip
  exact ⟨h, h1, h2, h3, h4, h5, h.abs_deriv_hopfCole_le_of_initAssump hAssump⟩

/-- Global existence of a classical solution `IsClassicalFullSol` for any initial data satisfying
`IsFullInitAssump`. -/
theorem exists_isClassicalFullSol {ε μ C₀ : ℝ} {u₀ v₀ : ℝ → ℝ}
    (hAssump : IsFullInitAssump ε μ C₀ u₀ v₀) :
    ∃ u v : ℝ → ℝ → ℝ, IsClassicalFullSol ε μ u₀ v₀ u v := by
  have ⟨hε, μ, _, hu₀_cd, hv₀_cd, _, _, _, _, _, _, _, _, _⟩ := hAssump
  obtain ⟨hu₀_lip, hv₀_lip⟩ := initAssump_lipschitz hAssump
  obtain ⟨hu₀_nn, hu₀_le, hv₀_nn, hv₀_le⟩ := initAssump_bounds hAssump
  obtain ⟨u, v, hsol, -, -, -⟩ := exists_isDiffSol hε _ hu₀_cd.continuous hu₀_nn hu₀_le hu₀_lip
    hv₀_cd hv₀_nn hv₀_le hv₀_lip
  exact ⟨u, v, hsol.isClassicalFullSol_of_initAssump hAssump⟩

end

end Papers.arxiv_2209_00100
