module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niko Sauer, "Epidemics: towards
   understanding undulation and decay", arXiv:2206.03133 (v1), https://arxiv.org/abs/2206.03133.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Set.Function
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.Defs.Filter

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# Positivity, Well-Posedness, and Upper Bounds for the Logistic-Recovery Delay Equation

This module formalizes Section 4 of Niko Sauer, *"Epidemics: towards
understanding undulation and decay"*, `arXiv:2206.03133v1` (under standard Lean axioms).

## Main declarations

- `delayHistoryIntegral`, `integratingFactor`, `exp_integratingFactor_mul_eq`: the delay history
  integral `\psi(t)`, integrating factor `i(t)`, and integration-by-parts representation
  `\eqref{rep1}`.
- `bernoulliInvSol`, `logisticRecoverySol`: step-by-step inductive solutions on `[n, n + 1]`
  for the Bernoulli reciprocal equation `\eqref{Bernoulli}` and the dimensionless logistic-recovery
  delay equation `\eqref{expr1}` with initial history `\eqref{init-cond}`.
- `bernoulliInvSol_pos`, `bernoulliInvSol_continuousOn`, `bernoulliInvSol_eqOn_Icc`,
  `bernoulliInvSol_rep`, `bernoulliInvSol_hasDerivAt`, `logisticRecoverySol_pos`,
  `logisticRecoverySol_continuousOn`, `logisticRecoverySol_eqOn_Icc`,
  `logisticRecoverySol_hasDerivAt`, `logisticRecoverySol_unique`: global positivity, continuity,
  differential-equation satisfaction, and uniqueness.
- `logisticRecovery_upper_bound`, `logisticRecovery_lt_max`, `logisticRecovery_tendsto_one`:
  pointwise upper bound, global bound `M = \max\{f_0, 1/\beta^*\}`, and asymptotic convergence to
  `1`.
- `erratum_upper_bd_proof_step_counterexample`: constructive counterexample to the intermediate
  inequality in the proof of `\label{Upper-bd}`(a) when `g_0 < \beta^*`.

## Source correspondence

- `\label{general}` (`\eqref{Bernoulli}`–`\eqref{rep1}`): `delayHistoryIntegral`,
  `integratingFactor`, `exp_integratingFactor_mul_eq`.
- `\label{positivity}` (parts (a) and (b), plus uniqueness): `bernoulliInvSol_*` and
  `logisticRecoverySol_*`.
- `\label{Upper-bd}` (parts (a) and (b), plus line 524 bound): `logisticRecovery_upper_bound`,
  `logisticRecovery_lt_max`, `logisticRecovery_tendsto_one`.

## Formalization Notes

In the proof of `\label{Upper-bd}`(a) (line 502 of `undulation.tex`), the bound
`i(t) < \tilde{\beta} t` gives `\exp(-i(t)) > \exp(-\tilde{\beta} t)` for `t > 0`, so the
second inequality
`\beta^* + (g_0 - \beta^*)\exp(-i(t)) > \beta^* + (g_0 - \beta^*)\exp(-\tilde{\beta} t)`
requires `g_0 > \beta^*` (i.e. `\phi(0) < (\beta^*)^{-1}`), reduces to equality when
`g_0 = \beta^*`, and reverses when `g_0 < \beta^*` (witnessed by
`erratum_upper_bd_proof_step_counterexample` at `\tilde{\beta} = 1`, `\beta^* = 1/2`,
`\gamma^* = 1/2`, `\phi \equiv 4`, `t = 1`). The conclusion of `\label{Upper-bd}`(a)
nonetheless holds for all `\phi(0) > 0`, proved here directly via
`\frac{d}{dt}[\exp(\tilde{\beta} t)(g(t) - z(t))] =`
`\exp(\tilde{\beta} t)\tilde{\beta}\gamma^* f(t-1)g(t) > 0`
for `z(t) = \beta^* + (g_0 - \beta^*)\exp(-\tilde{\beta} t)`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2206_03133

/-! ### Private Calculus and Algebraic Helpers -/

private lemma Icc_nonneg_subset_Ici {a b : ℝ} (ha : 0 ≤ a) :
    Icc a b ⊆ Ici (-1 : ℝ) :=
  fun _ hx ↦ (by linarith [ha, hx.1] : (-1 : ℝ) ≤ _)

private lemma continuousOn_primitive_Icc {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) :
    ContinuousOn (fun t ↦ ∫ s in a..t, g s) (Icc a b) := by
  have hint : IntegrableOn g (uIcc a b) volume := by
    rw [uIcc_of_le hab]
    exact hg.integrableOn_Icc
  have hprim := intervalIntegral.continuousOn_primitive_interval (μ := volume) hint
  rwa [uIcc_of_le hab] at hprim

private lemma continuousOn_primitive_Ici {g : ℝ → ℝ} {a : ℝ}
    (hg : ContinuousOn g (Ici a)) :
    ContinuousOn (fun t ↦ ∫ s in a..t, g s) (Ici a) := by
  intro t ht
  have ha : a ≤ t := ht
  have hcc := continuousOn_primitive_Icc (by linarith : a ≤ t + 1)
    (hg.mono Icc_subset_Ici_self)
  have hmem : Ici a ∩ Iio (t + 1) ∈ 𝓝[Ici a] t :=
    inter_mem_nhdsWithin _ (Iio_mem_nhds (lt_add_one t))
  have hsub : Ici a ∩ Iio (t + 1) ⊆ Icc a (t + 1) := fun _ hx ↦ ⟨hx.1, hx.2.le⟩
  exact (hcc t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin (Filter.mem_of_superset hmem hsub)

private lemma hasDerivAt_primitive_Ici {g : ℝ → ℝ} {a t : ℝ}
    (hg : ContinuousOn g (Ici a)) (ht : a < t) :
    HasDerivAt (fun u ↦ ∫ s in a..u, g s) (g t) t := by
  have hint : IntervalIntegrable g volume a t := by
    refine (hg.mono ?_).intervalIntegrable
    rw [uIcc_of_le ht.le]
    exact Icc_subset_Ici_self
  have hmeas : StronglyMeasurableAtFilter g (𝓝 t) volume :=
    (hg.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht
  have hcont : ContinuousAt g t := hg.continuousAt (Ici_mem_nhds ht)
  exact intervalIntegral.integral_hasDerivAt_right hint hmeas hcont

private lemma continuousOn_shift_sub_one_Icc {f : ℝ → ℝ} {b : ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) b)) :
    ContinuousOn (fun s ↦ f (s - 1)) (Icc 0 (b + 1)) := by
  refine hf.comp (continuous_id.sub continuous_const).continuousOn ?_
  intro s hs
  exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

private lemma continuousOn_shift_sub_one_Ici {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ici (-1 : ℝ))) :
    ContinuousOn (fun s ↦ f (s - 1)) (Ici 0) := by
  refine hf.comp (continuous_id.sub continuous_const).continuousOn ?_
  intro s hs
  have hs0 : 0 ≤ s := hs
  exact (by linarith : (-1 : ℝ) ≤ s - 1)

private lemma bernoulli_ode_algebra (βtilde βstar γstar f_prev g_val : ℝ)
    (hg_ne : g_val ≠ 0) :
    -(βtilde * g_val⁻¹ * ((1 - βstar * g_val⁻¹) - γstar * f_prev)) / (g_val⁻¹) ^ 2 =
      βstar * βtilde - βtilde * (1 - γstar * f_prev) * g_val := by
  field_simp
  ring

/-! ### Integrating Factor and Integration-by-Parts Identity -/

/-- The delay history integral `\psi(t) = \int_0^t f(s - 1)\,ds`. -/
@[expose] noncomputable def delayHistoryIntegral (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, f (s - 1)

/-- Definition unfolding lemma for `delayHistoryIntegral`. -/
theorem delayHistoryIntegral_def (f : ℝ → ℝ) (t : ℝ) :
    delayHistoryIntegral f t = ∫ s in (0 : ℝ)..t, f (s - 1) :=
  rfl

@[simp]
theorem delayHistoryIntegral_zero (f : ℝ → ℝ) :
    delayHistoryIntegral f 0 = 0 := by
  simp [delayHistoryIntegral]

/-- Change of variables `\int_0^t f(s - 1)\,ds = \int_{-1}^{t - 1} f(s)\,ds`. -/
theorem delayHistoryIntegral_eq_sub_one (f : ℝ → ℝ) (t : ℝ) :
    delayHistoryIntegral f t = ∫ s in (-1 : ℝ)..(t - 1), f s := by
  rw [delayHistoryIntegral, intervalIntegral.integral_comp_sub_right f 1]
  norm_num

/-- Continuity of `delayHistoryIntegral f` on `[0, \infty)` when `f` is continuous on
`[-1, \infty)`. -/
theorem continuousOn_delayHistoryIntegral {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ici (-1 : ℝ))) :
    ContinuousOn (delayHistoryIntegral f) (Ici 0) :=
  continuousOn_primitive_Ici (continuousOn_shift_sub_one_Ici hf)

/-- Differentiability of `delayHistoryIntegral f` at `t > 0` when `f` is continuous on
`[-1, \infty)`. -/
theorem hasDerivAt_delayHistoryIntegral {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ici (-1 : ℝ))) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (delayHistoryIntegral f) (f (t - 1)) t :=
  hasDerivAt_primitive_Ici (continuousOn_shift_sub_one_Ici hf) ht

/-- The integrating factor `i(t) = \tilde{\beta}[t - \gamma^* \int_0^t f(s - 1)\,ds]`. -/
@[expose] noncomputable def integratingFactor (βtilde γstar : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  βtilde * (t - γstar * delayHistoryIntegral f t)

/-- Definition unfolding lemma for `integratingFactor`. -/
theorem integratingFactor_def (βtilde γstar : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    integratingFactor βtilde γstar f t = βtilde * (t - γstar * delayHistoryIntegral f t) :=
  rfl

@[simp]
theorem integratingFactor_zero (βtilde γstar : ℝ) (f : ℝ → ℝ) :
    integratingFactor βtilde γstar f 0 = 0 := by
  simp [integratingFactor]

/-- Continuity of `integratingFactor \tilde{\beta} \gamma^* f` on `[0, \infty)` when `f` is
continuous on `[-1, \infty)`. -/
theorem continuousOn_integratingFactor (βtilde γstar : ℝ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ici (-1 : ℝ))) :
    ContinuousOn (integratingFactor βtilde γstar f) (Ici 0) :=
  continuousOn_const.mul
    (continuousOn_id.sub (continuousOn_const.mul (continuousOn_delayHistoryIntegral hf)))

/-- Differentiability of `integratingFactor \tilde{\beta} \gamma^* f` at `t > 0` when `f` is
continuous on `[-1, \infty)`. -/
theorem hasDerivAt_integratingFactor (βtilde γstar : ℝ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ici (-1 : ℝ))) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (integratingFactor βtilde γstar f) (βtilde * (1 - γstar * f (t - 1))) t :=
  ((hasDerivAt_id t).sub ((hasDerivAt_delayHistoryIntegral hf ht).const_mul γstar)).const_mul
    βtilde

/-- Integration-by-parts representation identity for the Bernoulli integrating factor equation
`\frac{d}{dt}[\exp(i(t)) g(t)] = \beta^* \tilde{\beta} \exp(i(t))`. -/
theorem exp_integratingFactor_mul_eq (βtilde βstar γstar : ℝ) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Ici (-1 : ℝ)))
    (hg : ContinuousOn g (Ici (0 : ℝ)))
    (hderiv : ∀ s : ℝ, 0 < s →
      HasDerivAt (fun s ↦ Real.exp (integratingFactor βtilde γstar f s) * g s)
        (βstar * βtilde * Real.exp (integratingFactor βtilde γstar f s)) s)
    {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (integratingFactor βtilde γstar f t) * g t =
      g 0 - βstar + βstar * Real.exp (integratingFactor βtilde γstar f t) +
        βtilde * βstar * γstar *
          ∫ s in (0 : ℝ)..t, Real.exp (integratingFactor βtilde γstar f s) * f (s - 1) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  let i := integratingFactor βtilde γstar f
  have hi_cont : ContinuousOn i (Icc 0 t) :=
    (continuousOn_integratingFactor βtilde γstar hf).mono Icc_subset_Ici_self
  have hexp_cont : ContinuousOn (fun s ↦ Real.exp (i s)) (Icc 0 t) :=
    Real.continuous_exp.comp_continuousOn hi_cont
  have hf_shift_cont : ContinuousOn (fun s ↦ f (s - 1)) (Icc 0 t) :=
    (continuousOn_shift_sub_one_Ici hf).mono Icc_subset_Ici_self
  have hH_cont : ContinuousOn (fun s ↦ Real.exp (i s) * g s) (Icc 0 t) :=
    hexp_cont.mul (hg.mono Icc_subset_Ici_self)
  have hint_exp : IntervalIntegrable (fun s ↦ Real.exp (i s)) volume 0 t :=
    (hexp_cont.mono (by rw [uIcc_of_le ht])).intervalIntegrable
  have hint_prod : IntervalIntegrable (fun s ↦ Real.exp (i s) * f (s - 1)) volume 0 t :=
    ((hexp_cont.mul hf_shift_cont).mono (by rw [uIcc_of_le ht])).intervalIntegrable
  have hftc1 :
      ∫ s in (0 : ℝ)..t, βstar * βtilde * Real.exp (i s) =
        Real.exp (i t) * g t - Real.exp (i 0) * g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hH_cont
      (fun s hs ↦ hderiv s hs.1) (hint_exp.const_mul (βstar * βtilde))
  have hexp_deriv : ∀ s ∈ Ioo (0 : ℝ) t,
      HasDerivAt (fun u ↦ Real.exp (i u))
        (βtilde * Real.exp (i s) - βtilde * γstar * (Real.exp (i s) * f (s - 1))) s := by
    intro s hs
    refine (hasDerivAt_integratingFactor βtilde γstar hf hs.1).exp.congr_deriv ?_
    dsimp only [i]
    ring
  have hexp_deriv_int :
      IntervalIntegrable
        (fun s ↦ βtilde * Real.exp (i s) - βtilde * γstar * (Real.exp (i s) * f (s - 1)))
        volume 0 t :=
    (hint_exp.const_mul βtilde).sub (hint_prod.const_mul (βtilde * γstar))
  have hftc2 :
      ∫ s in (0 : ℝ)..t,
          (βtilde * Real.exp (i s) - βtilde * γstar * (Real.exp (i s) * f (s - 1))) =
        Real.exp (i t) - Real.exp (i 0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hexp_cont hexp_deriv hexp_deriv_int
  rw [intervalIntegral.integral_sub (hint_exp.const_mul βtilde)
      (hint_prod.const_mul (βtilde * γstar)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hftc2
  rw [intervalIntegral.integral_const_mul] at hftc1
  dsimp only [i] at hftc1 hftc2 ⊢
  simp only [integratingFactor_zero, Real.exp_zero, one_mul] at hftc1 hftc2
  linear_combination -hftc1 + βstar * hftc2

/-! ### Step-by-Step Inductive Construction and Well-Posedness -/

private noncomputable def bernoulliStep (βtilde βstar γstar : ℝ) (φ : ℝ → ℝ) :
    ℕ → ℝ → ℝ
  | 0, t => (φ (min t 0))⁻¹
  | n + 1, t =>
    if t ≤ 0 then (φ t)⁻¹
    else
      let i :=
        integratingFactor βtilde γstar (fun u ↦ (bernoulliStep βtilde βstar γstar φ n u)⁻¹)
      Real.exp (-i t) * ((φ 0)⁻¹ + ∫ s in (0 : ℝ)..t, βstar * βtilde * Real.exp (i s))

private lemma bernoulliStep_of_nonpos {βtilde βstar γstar : ℝ} {φ : ℝ → ℝ}
    (n : ℕ) {t : ℝ} (ht : t ≤ 0) :
    bernoulliStep βtilde βstar γstar φ n t = (φ t)⁻¹ := by
  cases n with
  | zero => simp [bernoulliStep, min_eq_left ht]
  | succ n => simp [bernoulliStep, ht]

private lemma bernoulliStep_succ_of_le {βtilde βstar γstar : ℝ} {φ : ℝ → ℝ} :
    ∀ (n : ℕ) {t : ℝ}, t ≤ (n : ℝ) →
      bernoulliStep βtilde βstar γstar φ (n + 1) t = bernoulliStep βtilde βstar γstar φ n t
  | 0, t, ht => by
      have ht0 : t ≤ 0 := by simpa using ht
      rw [bernoulliStep_of_nonpos 1 ht0, bernoulliStep_of_nonpos 0 ht0]
  | n + 1, t, ht => by
      rcases le_or_gt t 0 with ht0 | ht0
      · rw [bernoulliStep_of_nonpos (n + 2) ht0, bernoulliStep_of_nonpos (n + 1) ht0]
      · have ih := @bernoulliStep_succ_of_le βtilde βstar γstar φ n
        have hi_eq : ∀ u : ℝ, u ≤ t →
            integratingFactor βtilde γstar
              (fun v ↦ (bernoulliStep βtilde βstar γstar φ (n + 1) v)⁻¹) u =
            integratingFactor βtilde γstar
              (fun v ↦ (bernoulliStep βtilde βstar γstar φ n v)⁻¹) u := by
          intro u hut
          simp only [integratingFactor, delayHistoryIntegral]
          congr 3
          refine intervalIntegral.integral_congr fun s hs ↦ ?_
          have hst : s ≤ t := by
            rcases mem_uIcc.1 hs with ⟨_, hrs⟩ | ⟨_, hr0⟩
            · exact hrs.trans hut
            · exact hr0.trans ht0.le
          have hs1 : s - 1 ≤ (n : ℝ) := by
            have ht' : t ≤ (n : ℝ) + 1 := by simpa [Nat.cast_add, Nat.cast_one] using ht
            linarith
          rw [ih hs1]
        have hint_eq :
            ∫ s in (0 : ℝ)..t, βstar * βtilde *
              Real.exp (integratingFactor βtilde γstar
                (fun v ↦ (bernoulliStep βtilde βstar γstar φ (n + 1) v)⁻¹) s) =
            ∫ s in (0 : ℝ)..t, βstar * βtilde *
              Real.exp (integratingFactor βtilde γstar
                (fun v ↦ (bernoulliStep βtilde βstar γstar φ n v)⁻¹) s) := by
          refine intervalIntegral.integral_congr fun s hs ↦ ?_
          rw [uIcc_of_le ht0.le] at hs
          rw [hi_eq s hs.2]
        have hnot : ¬ t ≤ 0 := not_le.mpr ht0
        change (if t ≤ 0 then (φ t)⁻¹ else _) = _
        simp only [hnot, ↓reduceIte]
        rw [hi_eq t le_rfl, hint_eq, bernoulliStep]
        split_ifs
        rfl

private lemma bernoulliStep_eq_of_le {βtilde βstar γstar : ℝ} {φ : ℝ → ℝ}
    {m n : ℕ} (hmn : m ≤ n) {t : ℝ} (ht : t ≤ (m : ℝ)) :
    bernoulliStep βtilde βstar γstar φ n t = bernoulliStep βtilde βstar γstar φ m t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction k with
  | zero => simp
  | succ k ih =>
      have htm : t ≤ ((m + k : ℕ) : ℝ) := by
        have hle : (m : ℝ) ≤ (m + k : ℕ) := Nat.cast_le.mpr (Nat.le_add_right m k)
        exact ht.trans hle
      rw [← add_assoc, bernoulliStep_succ_of_le (m + k) htm, ih (Nat.le_add_right m k)]

private lemma bernoulliStep_pos_and_continuousOn {βtilde βstar : ℝ} (γstar : ℝ) {φ : ℝ → ℝ}
    (hβt : 0 < βtilde) (hβs : 0 < βstar)
    (hφ1 : ContinuousOn φ (Icc (-1 : ℝ) 0))
    (hφ2 : ∀ t ∈ Icc (-1 : ℝ) 0, 0 < φ t) :
    ∀ n : ℕ, (∀ t ∈ Icc (-1 : ℝ) n, 0 < bernoulliStep βtilde βstar γstar φ n t) ∧
      ContinuousOn (bernoulliStep βtilde βstar γstar φ n) (Icc (-1 : ℝ) n)
  | 0 => by
      have heq : EqOn (bernoulliStep βtilde βstar γstar φ 0) (fun t ↦ (φ t)⁻¹)
          (Icc (-1 : ℝ) 0) :=
        fun t ht ↦ bernoulliStep_of_nonpos 0 ht.2
      refine ⟨fun t ht ↦ ?_, ?_⟩
      · have ht' : t ∈ Icc (-1 : ℝ) 0 := by simpa using ht
        rw [heq ht']
        exact inv_pos.2 (hφ2 t ht')
      · simpa using (hφ1.inv₀ fun t ht ↦ (hφ2 t ht).ne').congr heq
  | n + 1 => by
      obtain ⟨ih_pos, ih_cont⟩ :=
        bernoulliStep_pos_and_continuousOn γstar hβt hβs hφ1 hφ2 n
      set gₙ := bernoulliStep βtilde βstar γstar φ n
      set fₙ : ℝ → ℝ := fun u ↦ (gₙ u)⁻¹
      set iₙ := integratingFactor βtilde γstar fₙ
      set Gₙ : ℝ → ℝ := fun t ↦
        Real.exp (-iₙ t) * ((φ 0)⁻¹ + ∫ s in (0 : ℝ)..t, βstar * βtilde * Real.exp (iₙ s))
      have hfₙ_cont : ContinuousOn fₙ (Icc (-1 : ℝ) n) :=
        ih_cont.inv₀ fun t ht ↦ (ih_pos t ht).ne'
      have hψ_cont : ContinuousOn (delayHistoryIntegral fₙ) (Icc 0 ((n : ℝ) + 1)) :=
        continuousOn_primitive_Icc (by positivity) (continuousOn_shift_sub_one_Icc hfₙ_cont)
      have hi_cont : ContinuousOn iₙ (Icc 0 ((n : ℝ) + 1)) :=
        continuousOn_const.mul (continuousOn_id.sub (continuousOn_const.mul hψ_cont))
      have hint_cont :
          ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, βstar * βtilde * Real.exp (iₙ s))
            (Icc 0 ((n : ℝ) + 1)) :=
        continuousOn_primitive_Icc (by positivity)
          (continuousOn_const.mul (Real.continuous_exp.comp_continuousOn hi_cont))
      have hG_cont : ContinuousOn Gₙ (Icc 0 ((n : ℝ) + 1)) :=
        (Real.continuous_exp.comp_continuousOn hi_cont.neg).mul
          (continuousOn_const.add hint_cont)
      have hφ0_pos : 0 < φ 0 := hφ2 0 ⟨by norm_num, le_rfl⟩
      have hG_pos : ∀ t ∈ Icc (0 : ℝ) ((n : ℝ) + 1), 0 < Gₙ t := by
        intro t ht
        have hint_nonneg : 0 ≤ ∫ s in (0 : ℝ)..t, βstar * βtilde * Real.exp (iₙ s) :=
          intervalIntegral.integral_nonneg ht.1 fun s _ ↦ by positivity
        have hsum_pos : 0 < (φ 0)⁻¹ + ∫ s in (0 : ℝ)..t, βstar * βtilde * Real.exp (iₙ s) :=
          add_pos_of_pos_of_nonneg (inv_pos.2 hφ0_pos) hint_nonneg
        exact mul_pos (Real.exp_pos _) hsum_pos
      have heq_pos :
          EqOn (bernoulliStep βtilde βstar γstar φ (n + 1)) Gₙ (Icc 0 ((n : ℝ) + 1)) := by
        intro t ht
        rcases eq_or_lt_of_le ht.1 with rfl | ht0
        · dsimp only [Gₙ, iₙ]
          simp [integratingFactor_zero, bernoulliStep_of_nonpos (n + 1) le_rfl]
        · have hnot : ¬ t ≤ 0 := not_le.mpr ht0
          simp only [bernoulliStep, hnot, ↓reduceIte, Gₙ, iₙ, fₙ, gₙ]
      have heq_neg :
          EqOn (bernoulliStep βtilde βstar γstar φ (n + 1)) (fun t ↦ (φ t)⁻¹) (Icc (-1 : ℝ) 0) :=
        fun t ht ↦ bernoulliStep_of_nonpos (n + 1) ht.2
      have h_union :
          Icc (-1 : ℝ) ((n + 1 : ℕ) : ℝ) = Icc (-1 : ℝ) 0 ∪ Icc (0 : ℝ) ((n : ℝ) + 1) := by
        simpa [Nat.cast_add, Nat.cast_one] using
          (Icc_union_Icc_eq_Icc (by norm_num : (-1 : ℝ) ≤ 0)
            (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)).symm
      refine ⟨fun t ht ↦ ?_, ?_⟩
      · rw [h_union] at ht
        rcases ht with ht | ht
        · rw [heq_neg ht]
          exact inv_pos.2 (hφ2 t ht)
        · rw [heq_pos ht]
          exact hG_pos t ht
      · rw [h_union, continuousOn_union_iff_of_isClosed isClosed_Icc isClosed_Icc]
        exact ⟨(hφ1.inv₀ fun t ht ↦ (hφ2 t ht).ne').congr heq_neg, hG_cont.congr heq_pos⟩

/-- Global solution `g` of the Bernoulli reciprocal delay equation `\eqref{Bernoulli}`
constructed inductively over `[n, n + 1]`. -/
noncomputable def bernoulliInvSol (βtilde βstar γstar : ℝ) (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  bernoulliStep βtilde βstar γstar φ (Nat.floor (max t 0) + 1) t

/-- Global solution `f(t) = 1 / g(t)` of the dimensionless logistic-recovery delay equation
`\eqref{expr1}` with initial history `\eqref{init-cond}`. -/
@[expose] noncomputable def logisticRecoverySol
    (βtilde βstar γstar : ℝ) (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  (bernoulliInvSol βtilde βstar γstar φ t)⁻¹

/-- Definition unfolding lemma for `logisticRecoverySol`. -/
theorem logisticRecoverySol_def (βtilde βstar γstar : ℝ) (φ : ℝ → ℝ) (t : ℝ) :
    logisticRecoverySol βtilde βstar γstar φ t = (bernoulliInvSol βtilde βstar γstar φ t)⁻¹ :=
  rfl

private lemma bernoulliInvSol_eq_bernoulliStep {βtilde βstar γstar : ℝ} {φ : ℝ → ℝ}
    (n : ℕ) {t : ℝ} (ht : t ≤ (n : ℝ)) :
    bernoulliInvSol βtilde βstar γstar φ t = bernoulliStep βtilde βstar γstar φ n t := by
  set N := Nat.floor (max t 0) + 1
  have htN : t ≤ (N : ℝ) :=
    (le_max_left t 0).trans (by exact_mod_cast (Nat.lt_floor_add_one (max t 0)).le)
  rw [bernoulliInvSol,
    ← bernoulliStep_eq_of_le (le_max_right n N) htN,
    bernoulliStep_eq_of_le (le_max_left n N) ht]

/-- On `[-1, 0]`, `bernoulliInvSol` agrees with `\phi⁻¹` (`\eqref{initg}`). -/
theorem bernoulliInvSol_eqOn_Icc {βtilde βstar γstar : ℝ} {φ : ℝ → ℝ} :
    EqOn (bernoulliInvSol βtilde βstar γstar φ) (fun t ↦ (φ t)⁻¹) (Icc (-1 : ℝ) 0) := by
  intro t ht
  rw [bernoulliInvSol_eq_bernoulliStep 0 (by simpa using ht.2)]
  exact bernoulliStep_of_nonpos 0 ht.2

@[simp]
theorem bernoulliInvSol_zero (βtilde βstar γstar : ℝ) (φ : ℝ → ℝ) :
    bernoulliInvSol βtilde βstar γstar φ 0 = (φ 0)⁻¹ :=
  bernoulliInvSol_eqOn_Icc ⟨by norm_num, le_rfl⟩

/-- Strict positivity of `bernoulliInvSol` on `[-1, \infty)` under H1 and H2. -/
theorem bernoulliInvSol_pos {βtilde βstar γstar : ℝ} {φ : ℝ → ℝ}
    (hβt : 0 < βtilde) (hβs : 0 < βstar)
    (hφ1 : ContinuousOn φ (Icc (-1 : ℝ) 0))
    (hφ2 : ∀ t ∈ Icc (-1 : ℝ) 0, 0 < φ t)
    {t : ℝ} (ht : -1 ≤ t) :
    0 < bernoulliInvSol βtilde βstar γstar φ t := by
  set n := Nat.floor (max t 0) + 1
  have htn : t ≤ (n : ℝ) :=
    (le_max_left t 0).trans (by exact_mod_cast (Nat.lt_floor_add_one (max t 0)).le)
  rw [bernoulliInvSol_eq_bernoulliStep n htn]
  exact (bernoulliStep_pos_and_continuousOn γstar hβt hβs hφ1 hφ2 n).1 t ⟨ht, htn⟩

/-- Continuity of `bernoulliInvSol` on `[-1, \infty)` under H1 and H2. -/
theorem bernoulliInvSol_continuousOn {βtilde βstar γstar : ℝ} {φ : ℝ → ℝ}
    (hβt : 0 < βtilde) (hβs : 0 < βstar)
    (hφ1 : ContinuousOn φ (Icc (-1 : ℝ) 0))
    (hφ2 : ∀ t ∈ Icc (-1 : ℝ) 0, 0 < φ t) :
    ContinuousOn (bernoulliInvSol βtilde βstar γstar φ) (Ici (-1 : ℝ)) := by
  intro t ht
  set n := Nat.floor (max t 0) + 1
  have htn_lt : t < (n : ℝ) :=
    (le_max_left t 0).trans_lt (by exact_mod_cast Nat.lt_floor_add_one (max t 0))
  have hcont_n := (bernoulliStep_pos_and_continuousOn γstar hβt hβs hφ1 hφ2 n).2
  have hmem : Ico (-1 : ℝ) n ∈ 𝓝[Ici (-1 : ℝ)] t :=
    inter_mem_nhdsWithin _ (Iio_mem_nhds htn_lt)
  have heq : EqOn (bernoulliInvSol βtilde βstar γstar φ) (bernoulliStep βtilde βstar γstar φ n)
      (Ico (-1 : ℝ) n) :=
    fun _ hu ↦ bernoulliInvSol_eq_bernoulliStep n hu.2.le
  have hwithin : ContinuousWithinAt (bernoulliInvSol βtilde βstar γstar φ) (Ico (-1 : ℝ) n) t :=
    ((hcont_n t ⟨ht, htn_lt.le⟩).mono Ico_subset_Icc_self).congr_of_eventuallyEq
      (eventuallyEq_of_mem self_mem_nhdsWithin heq) (heq ⟨ht, htn_lt⟩)
  exact hwithin.mono_of_mem_nhdsWithin hmem

private lemma bernoulliInvSol_mul_exp_eq {βtilde βstar γstar : ℝ} {φ : ℝ → ℝ}
    {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (integratingFactor βtilde γstar (logisticRecoverySol βtilde βstar γstar φ) t) *
        bernoulliInvSol βtilde βstar γstar φ t =
      (φ 0)⁻¹ + ∫ s in (0 : ℝ)..t, βstar * βtilde *
        Real.exp (integratingFactor βtilde γstar (logisticRecoverySol βtilde βstar γstar φ) s) := by
  rcases eq_or_lt_of_le ht with rfl | ht0
  · simp
  set n := Nat.floor t
  have htn1 : t < ((n + 1 : ℕ) : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one t
  have hg_step :
      bernoulliInvSol βtilde βstar γstar φ t = bernoulliStep βtilde βstar γstar φ (n + 1) t :=
    bernoulliInvSol_eq_bernoulliStep (n + 1) htn1.le
  set f := logisticRecoverySol βtilde βstar γstar φ
  set fₙ : ℝ → ℝ := fun u ↦ (bernoulliStep βtilde βstar γstar φ n u)⁻¹
  have hi_eq : ∀ s : ℝ, s ≤ t →
      integratingFactor βtilde γstar fₙ s = integratingFactor βtilde γstar f s := by
    intro s hst
    simp only [integratingFactor, delayHistoryIntegral]
    congr 3
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    have hr_le : r ≤ t := by
      rcases mem_uIcc.1 hr with ⟨_, hrs⟩ | ⟨_, hr0⟩
      · exact hrs.trans hst
      · exact hr0.trans ht
    have hr1 : r - 1 ≤ (n : ℝ) := by
      have ht' : t < (n : ℝ) + 1 := by simpa [Nat.cast_add, Nat.cast_one] using htn1
      linarith
    simp only [fₙ, f, logisticRecoverySol, bernoulliInvSol_eq_bernoulliStep n hr1]
  have hint_eq :
      ∫ s in (0 : ℝ)..t, βstar * βtilde * Real.exp (integratingFactor βtilde γstar fₙ s) =
        ∫ s in (0 : ℝ)..t, βstar * βtilde * Real.exp (integratingFactor βtilde γstar f s) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht] at hs
    rw [hi_eq s hs.2]
  have hnot : ¬ t ≤ 0 := not_le.mpr ht0
  rw [hg_step]
  simp only [bernoulliStep, hnot, ↓reduceIte]
  change Real.exp (integratingFactor βtilde γstar f t) *
      (Real.exp (-integratingFactor βtilde γstar fₙ t) *
        ((φ 0)⁻¹ + ∫ s in (0 : ℝ)..t,
          βstar * βtilde * Real.exp (integratingFactor βtilde γstar fₙ s))) = _
  rw [hi_eq t le_rfl, hint_eq, ← mul_assoc, Real.exp_neg,
    mul_inv_cancel₀ (Real.exp_pos _).ne', one_mul]

/-- Continuity of `logisticRecoverySol` on `[-1, \infty)` under H1 and H2. -/
theorem logisticRecoverySol_continuousOn {βtilde βstar γstar : ℝ} {φ : ℝ → ℝ}
    (hβt : 0 < βtilde) (hβs : 0 < βstar)
    (hφ1 : ContinuousOn φ (Icc (-1 : ℝ) 0))
    (hφ2 : ∀ t ∈ Icc (-1 : ℝ) 0, 0 < φ t) :
    ContinuousOn (logisticRecoverySol βtilde βstar γstar φ) (Ici (-1 : ℝ)) :=
  (bernoulliInvSol_continuousOn hβt hβs hφ1 hφ2).inv₀
    fun _ ht ↦ (bernoulliInvSol_pos hβt hβs hφ1 hφ2 ht).ne'

private lemma bernoulliInvSol_exp_hasDerivAt {βtilde βstar γstar : ℝ} {φ : ℝ → ℝ}
    (hβt : 0 < βtilde) (hβs : 0 < βstar)
    (hφ1 : ContinuousOn φ (Icc (-1 : ℝ) 0))
    (hφ2 : ∀ t ∈ Icc (-1 : ℝ) 0, 0 < φ t)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt
      (fun s ↦
        Real.exp (integratingFactor βtilde γstar (logisticRecoverySol βtilde βstar γstar φ) s) *
          bernoulliInvSol βtilde βstar γstar φ s)
      (βstar * βtilde *
        Real.exp (integratingFactor βtilde γstar (logisticRecoverySol βtilde βstar γstar φ) t))
      t := by
  set f := logisticRecoverySol βtilde βstar γstar φ
  set i := integratingFactor βtilde γstar f
  have hf_cont : ContinuousOn f (Ici (-1 : ℝ)) :=
    logisticRecoverySol_continuousOn hβt hβs hφ1 hφ2
  have hi_cont : ContinuousOn i (Ici 0) :=
    continuousOn_integratingFactor βtilde γstar hf_cont
  have hprim : HasDerivAt
      (fun s ↦ (φ 0)⁻¹ + ∫ r in (0 : ℝ)..s, βstar * βtilde * Real.exp (i r))
      (βstar * βtilde * Real.exp (i t)) t := by
    simpa using (hasDerivAt_primitive_Ici
      (continuousOn_const.mul (Real.continuous_exp.comp_continuousOn hi_cont)) ht).const_add
      (φ 0)⁻¹
  refine hprim.congr_of_eventuallyEq (eventuallyEq_of_mem (Ioi_mem_nhds ht) fun s hs ↦ ?_)
  exact bernoulliInvSol_mul_exp_eq (le_of_lt hs)

/-- Integral representation `\eqref{rep1}` for `bernoulliInvSol` on `[0, \infty)`. -/
theorem bernoulliInvSol_rep {βtilde βstar γstar : ℝ} {φ : ℝ → ℝ}
    (hβt : 0 < βtilde) (hβs : 0 < βstar)
    (hφ1 : ContinuousOn φ (Icc (-1 : ℝ) 0))
    (hφ2 : ∀ t ∈ Icc (-1 : ℝ) 0, 0 < φ t)
    {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (integratingFactor βtilde γstar (logisticRecoverySol βtilde βstar γstar φ) t) *
        bernoulliInvSol βtilde βstar γstar φ t =
      (φ 0)⁻¹ - βstar +
        βstar *
          Real.exp (integratingFactor βtilde γstar (logisticRecoverySol βtilde βstar γstar φ) t) +
        βtilde * βstar * γstar *
          ∫ s in (0 : ℝ)..t,
            Real.exp (integratingFactor βtilde γstar (logisticRecoverySol βtilde βstar γstar φ) s) *
              logisticRecoverySol βtilde βstar γstar φ (s - 1) := by
  have hrep := exp_integratingFactor_mul_eq βtilde βstar γstar
    (logisticRecoverySol_continuousOn hβt hβs hφ1 hφ2)
    ((bernoulliInvSol_continuousOn hβt hβs hφ1 hφ2).mono (Ici_subset_Ici.2 (by norm_num)))
    (fun s hs ↦ bernoulliInvSol_exp_hasDerivAt hβt hβs hφ1 hφ2 hs) ht
  simpa [bernoulliInvSol_zero] using hrep

/-- `bernoulliInvSol` satisfies the Bernoulli delay differential equation `\eqref{Bernoulli}`
for all `t > 0`. -/
theorem bernoulliInvSol_hasDerivAt {βtilde βstar γstar : ℝ} {φ : ℝ → ℝ}
    (hβt : 0 < βtilde) (hβs : 0 < βstar)
    (hφ1 : ContinuousOn φ (Icc (-1 : ℝ) 0))
    (hφ2 : ∀ t ∈ Icc (-1 : ℝ) 0, 0 < φ t)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (bernoulliInvSol βtilde βstar γstar φ)
      (βstar * βtilde -
        βtilde * (1 - γstar * (bernoulliInvSol βtilde βstar γstar φ (t - 1))⁻¹) *
          bernoulliInvSol βtilde βstar γstar φ t) t := by
  have hf_cont : ContinuousOn (logisticRecoverySol βtilde βstar γstar φ) (Ici (-1 : ℝ)) :=
    logisticRecoverySol_continuousOn hβt hβs hφ1 hφ2
  have hi_deriv := hasDerivAt_integratingFactor βtilde γstar hf_cont ht
  have hexp_neg := hi_deriv.neg.exp
  have hH_deriv := bernoulliInvSol_exp_hasDerivAt (γstar := γstar) hβt hβs hφ1 hφ2 ht
  have hprod :
      HasDerivAt (bernoulliInvSol βtilde βstar γstar φ)
        (Real.exp
            ((-integratingFactor βtilde γstar (logisticRecoverySol βtilde βstar γstar φ)) t) *
          -(βtilde * (1 - γstar * logisticRecoverySol βtilde βstar γstar φ (t - 1))) *
          (Real.exp (integratingFactor βtilde γstar (logisticRecoverySol βtilde βstar γstar φ) t) *
            bernoulliInvSol βtilde βstar γstar φ t) +
          Real.exp
              ((-integratingFactor βtilde γstar (logisticRecoverySol βtilde βstar γstar φ)) t) *
            (βstar * βtilde *
              Real.exp
                (integratingFactor βtilde γstar (logisticRecoverySol βtilde βstar γstar φ) t)))
        t :=
    (hexp_neg.mul hH_deriv).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by
        simp only [Pi.mul_apply, Pi.neg_apply, ← mul_assoc, Real.exp_neg]
        rw [inv_mul_cancel₀ (Real.exp_pos _).ne', one_mul])
  refine hprod.congr_deriv ?_
  set f := logisticRecoverySol βtilde βstar γstar φ
  set g := bernoulliInvSol βtilde βstar γstar φ
  set i := integratingFactor βtilde γstar f
  have h1 : Real.exp (-i t) * Real.exp (i t) = 1 := by
    rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos _).ne']
  calc
    Real.exp ((-i) t) * -(βtilde * (1 - γstar * f (t - 1))) * (Real.exp (i t) * g t) +
        Real.exp ((-i) t) * (βstar * βtilde * Real.exp (i t)) =
        (βstar * βtilde - βtilde * (1 - γstar * f (t - 1)) * g t) *
          (Real.exp (-i t) * Real.exp (i t)) := by
      simp only [Pi.neg_apply]
      ring
    _ = βstar * βtilde - βtilde * (1 - γstar * (g (t - 1))⁻¹) * g t := by
      rw [h1, mul_one]
      rfl

/-- On `[-1, 0]`, `logisticRecoverySol` agrees with `\phi` (`\eqref{init-cond}`). -/
theorem logisticRecoverySol_eqOn_Icc {βtilde βstar γstar : ℝ} {φ : ℝ → ℝ} :
    EqOn (logisticRecoverySol βtilde βstar γstar φ) φ (Icc (-1 : ℝ) 0) := by
  intro t ht
  rw [logisticRecoverySol, bernoulliInvSol_eqOn_Icc ht, inv_inv]

@[simp]
theorem logisticRecoverySol_zero (βtilde βstar γstar : ℝ) (φ : ℝ → ℝ) :
    logisticRecoverySol βtilde βstar γstar φ 0 = φ 0 :=
  logisticRecoverySol_eqOn_Icc ⟨by norm_num, le_rfl⟩

/-- Strict positivity of `logisticRecoverySol` on `[-1, \infty)` under H1 and H2. -/
theorem logisticRecoverySol_pos {βtilde βstar γstar : ℝ} {φ : ℝ → ℝ}
    (hβt : 0 < βtilde) (hβs : 0 < βstar)
    (hφ1 : ContinuousOn φ (Icc (-1 : ℝ) 0))
    (hφ2 : ∀ t ∈ Icc (-1 : ℝ) 0, 0 < φ t)
    {t : ℝ} (ht : -1 ≤ t) :
    0 < logisticRecoverySol βtilde βstar γstar φ t :=
  inv_pos.2 (bernoulliInvSol_pos hβt hβs hφ1 hφ2 ht)

/-- `logisticRecoverySol` satisfies the dimensionless logistic-recovery delay differential
equation `\eqref{expr1}` for all `t > 0`. -/
theorem logisticRecoverySol_hasDerivAt {βtilde βstar γstar : ℝ} {φ : ℝ → ℝ}
    (hβt : 0 < βtilde) (hβs : 0 < βstar)
    (hφ1 : ContinuousOn φ (Icc (-1 : ℝ) 0))
    (hφ2 : ∀ t ∈ Icc (-1 : ℝ) 0, 0 < φ t)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (logisticRecoverySol βtilde βstar γstar φ)
      (βtilde * logisticRecoverySol βtilde βstar γstar φ t *
        ((1 - βstar * logisticRecoverySol βtilde βstar γstar φ t) -
          γstar * logisticRecoverySol βtilde βstar γstar φ (t - 1))) t := by
  have hg_ne : bernoulliInvSol βtilde βstar γstar φ t ≠ 0 :=
    (bernoulliInvSol_pos hβt hβs hφ1 hφ2 (by linarith)).ne'
  refine ((bernoulliInvSol_hasDerivAt hβt hβs hφ1 hφ2 ht).inv hg_ne).congr_deriv ?_
  simp only [logisticRecoverySol]
  field_simp
  ring

/-! ### Uniqueness of Solutions -/

private lemma bernoulli_product_hasDerivAt_on_pos {βtilde βstar γstar : ℝ} {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ici (-1 : ℝ)))
    (hf_deriv : ∀ t : ℝ, 0 < t →
      HasDerivAt f (βtilde * f t * ((1 - βstar * f t) - γstar * f (t - 1))) t)
    {s : ℝ} (hs_pos : 0 < s) (hfs_ne : f s ≠ 0) :
    HasDerivAt (fun u ↦ Real.exp (integratingFactor βtilde γstar f u) * (f u)⁻¹)
      (βstar * βtilde * Real.exp (integratingFactor βtilde γstar f s)) s := by
  have hi_deriv := (hasDerivAt_integratingFactor βtilde γstar hf_cont hs_pos).exp
  have hinv_deriv := (hf_deriv s hs_pos).inv hfs_ne
  refine (hi_deriv.mul hinv_deriv).congr_deriv ?_
  simp only [Pi.inv_apply]
  field_simp
  ring

private lemma sol_pos_of_ivp {βtilde βstar γstar : ℝ} {φ f : ℝ → ℝ}
    (hβt : 0 < βtilde) (hβs : 0 < βstar)
    (hφ2 : ∀ t ∈ Icc (-1 : ℝ) 0, 0 < φ t)
    (hf_cont : ContinuousOn f (Ici (-1 : ℝ)))
    (hf_init : ∀ t ∈ Icc (-1 : ℝ) 0, f t = φ t)
    (hf_deriv : ∀ t : ℝ, 0 < t →
      HasDerivAt f (βtilde * f t * ((1 - βstar * f t) - γstar * f (t - 1))) t) :
    ∀ t : ℝ, -1 ≤ t → 0 < f t := by
  by_contra hnot
  push Not at hnot
  obtain ⟨t₀, ht₀_ge, ht₀_le⟩ := hnot
  have ht₀_pos : 0 < t₀ := by
    by_contra ht₀_nonpos
    have ht₀_mem : t₀ ∈ Icc (-1 : ℝ) 0 := ⟨ht₀_ge, not_lt.mp ht₀_nonpos⟩
    have : 0 < f t₀ := by
      rw [hf_init t₀ ht₀_mem]
      exact hφ2 t₀ ht₀_mem
    linarith
  have hf0_eq : f 0 = φ 0 := hf_init 0 ⟨by norm_num, le_rfl⟩
  have hφ0_pos : 0 < φ 0 := hφ2 0 ⟨by norm_num, le_rfl⟩
  have hf0_pos : 0 < f 0 := hf0_eq ▸ hφ0_pos
  set Z : Set ℝ := Icc 0 t₀ ∩ f ⁻¹' {0}
  have hZ_closed : IsClosed Z :=
    (hf_cont.mono (Icc_nonneg_subset_Ici le_rfl)).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_singleton
  have hZ_nonempty : Z.Nonempty := by
    have hivt := intermediate_value_Icc' ht₀_pos.le (hf_cont.mono (Icc_nonneg_subset_Ici le_rfl))
    obtain ⟨c, hc_mem, hc_eq⟩ := hivt ⟨ht₀_le, hf0_pos.le⟩
    exact ⟨c, hc_mem, hc_eq⟩
  set T := sInf Z
  have hT_mem : T ∈ Z := hZ_closed.csInf_mem hZ_nonempty ⟨0, fun _ hx ↦ hx.1.1⟩
  have hT_nonneg : 0 ≤ T := hT_mem.1.1
  have hT_le : T ≤ t₀ := hT_mem.1.2
  have hfT_zero : f T = 0 := hT_mem.2
  have hT_pos : 0 < T := by
    rcases eq_or_lt_of_le hT_nonneg with hT0 | hT_pos
    · rw [← hT0] at hfT_zero
      linarith
    · exact hT_pos
  have hf_pos_lt : ∀ t ∈ Ico 0 T, 0 < f t := by
    intro t ht
    by_contra hft_le
    push Not at hft_le
    have hivt := intermediate_value_Icc' ht.1 (hf_cont.mono (Icc_nonneg_subset_Ici le_rfl))
    obtain ⟨c, hc_mem, hc_eq⟩ := hivt ⟨hft_le, hf0_pos.le⟩
    have hcZ : c ∈ Z := ⟨⟨hc_mem.1, hc_mem.2.trans (ht.2.le.trans hT_le)⟩, hc_eq⟩
    have hTc : T ≤ c := csInf_le ⟨0, fun _ hx ↦ hx.1.1⟩ hcZ
    linarith [hc_mem.2, ht.2]
  set i := integratingFactor βtilde γstar f
  have hi_cont : ContinuousOn i (Icc 0 T) :=
    (continuousOn_integratingFactor βtilde γstar hf_cont).mono Icc_subset_Ici_self
  have hexp_cont : ContinuousOn (fun s ↦ Real.exp (i s)) (Icc 0 T) :=
    Real.continuous_exp.comp_continuousOn hi_cont
  obtain ⟨K, hK⟩ := (isCompact_Icc.image_of_continuousOn hexp_cont).bddAbove
  have hK_bound : ∀ s ∈ Icc 0 T, Real.exp (i s) ≤ K :=
    fun s hs ↦ hK ⟨s, hs, rfl⟩
  set C := (φ 0)⁻¹ + T * (βstar * βtilde * K)
  have hK_nonneg : 0 ≤ K := (Real.exp_pos (i 0)).le.trans (hK_bound 0 ⟨le_rfl, hT_nonneg⟩)
  have hC_pos : 0 < C :=
    add_pos_of_pos_of_nonneg (inv_pos.2 hφ0_pos) (by positivity)
  have h_upper : ∀ t ∈ Ico 0 T, Real.exp (i t) ≤ C * f t := by
    intro t ht
    have hft_pos := hf_pos_lt t ht
    have hH_cont : ContinuousOn (fun s ↦ Real.exp (i s) * (f s)⁻¹) (Icc 0 t) := by
      refine (hexp_cont.mono (Icc_subset_Icc_right ht.2.le)).mul ?_
      refine (hf_cont.mono (Icc_nonneg_subset_Ici le_rfl)).inv₀ ?_
      intro s hs
      exact (hf_pos_lt s ⟨hs.1, hs.2.trans_lt ht.2⟩).ne'
    have hH_deriv : ∀ s ∈ Ioo 0 t,
        HasDerivAt (fun u ↦ Real.exp (i u) * (f u)⁻¹) (βstar * βtilde * Real.exp (i s)) s := by
      intro s hs
      exact bernoulli_product_hasDerivAt_on_pos hf_cont hf_deriv hs.1
        (hf_pos_lt s ⟨hs.1.le, hs.2.trans ht.2⟩).ne'
    have hint_exp : IntervalIntegrable (fun s ↦ Real.exp (i s)) volume 0 t :=
      ((hexp_cont.mono (Icc_subset_Icc_right ht.2.le)).mono
        (by rw [uIcc_of_le ht.1])).intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hH_cont hH_deriv
      (hint_exp.const_mul (βstar * βtilde))
    simp only [i, integratingFactor_zero, Real.exp_zero, one_mul, hf0_eq] at hftc
    have hH_eq : Real.exp (i t) * (f t)⁻¹ =
        (φ 0)⁻¹ + ∫ s in (0 : ℝ)..t, βstar * βtilde * Real.exp (i s) := by
      linarith
    have hint_le :
        ∫ s in (0 : ℝ)..t, βstar * βtilde * Real.exp (i s) ≤ T * (βstar * βtilde * K) := by
      have hmono :
          ∫ s in (0 : ℝ)..t, βstar * βtilde * Real.exp (i s) ≤
            ∫ _ in (0 : ℝ)..t, βstar * βtilde * K := by
        refine intervalIntegral.integral_mono_on ht.1 (hint_exp.const_mul (βstar * βtilde))
          intervalIntegrable_const fun s hs ↦ ?_
        have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2.le⟩
        exact mul_le_mul_of_nonneg_left (hK_bound s hsT) (by positivity)
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
      have hle_T : t * (βstar * βtilde * K) ≤ T * (βstar * βtilde * K) :=
        mul_le_mul_of_nonneg_right ht.2.le (by positivity)
      exact hmono.trans hle_T
    have hdiv_le : Real.exp (i t) / f t ≤ C := by
      rw [div_eq_mul_inv, hH_eq]
      linarith [hint_le]
    exact (div_le_iff₀ hft_pos).1 hdiv_le
  have hmem_nhds : Ico 0 T ∈ 𝓝[<] T := Ico_mem_nhdsLT hT_pos
  have hf_tend : Tendsto f (𝓝[<] T) (𝓝 (f T)) :=
    (hf_cont.continuousAt (Ici_mem_nhds (by linarith : -1 < T))).continuousWithinAt
  have hexp_tend : Tendsto (fun t ↦ Real.exp (i t)) (𝓝[<] T) (𝓝 (Real.exp (i T))) :=
    ((Real.continuous_exp.comp_continuousOn
      (continuousOn_integratingFactor βtilde γstar hf_cont)).continuousAt
      (Ici_mem_nhds hT_pos)).continuousWithinAt
  have hle_lim : Real.exp (i T) ≤ C * f T :=
    le_of_tendsto_of_tendsto hexp_tend (hf_tend.const_mul C)
      (eventually_of_mem hmem_nhds h_upper)
  rw [hfT_zero, mul_zero] at hle_lim
  exact (Real.exp_pos (i T)).not_ge hle_lim

/-- Uniqueness of solutions to the dimensionless logistic-recovery delay initial value problem
`\eqref{expr1}`, `\eqref{init-cond}` on `[-1, \infty)`. -/
theorem logisticRecoverySol_unique {βtilde βstar γstar : ℝ} {φ f : ℝ → ℝ}
    (hβt : 0 < βtilde) (hβs : 0 < βstar)
    (hφ2 : ∀ t ∈ Icc (-1 : ℝ) 0, 0 < φ t)
    (hf_cont : ContinuousOn f (Ici (-1 : ℝ)))
    (hf_init : ∀ t ∈ Icc (-1 : ℝ) 0, f t = φ t)
    (hf_deriv : ∀ t : ℝ, 0 < t →
      HasDerivAt f (βtilde * f t * ((1 - βstar * f t) - γstar * f (t - 1))) t)
    {t : ℝ} (ht : -1 ≤ t) :
    f t = logisticRecoverySol βtilde βstar γstar φ t := by
  have hf_pos : ∀ s : ℝ, -1 ≤ s → 0 < f s :=
    sol_pos_of_ivp hβt hβs hφ2 hf_cont hf_init hf_deriv
  set f_sol := logisticRecoverySol βtilde βstar γstar φ
  set g_sol := bernoulliInvSol βtilde βstar γstar φ
  have hstep : ∀ n : ℕ, ∀ s : ℝ, -1 ≤ s → s ≤ (n : ℝ) → f s = f_sol s := by
    intro n
    induction n with
    | zero =>
        intro s hs1 hs2
        have hsmem : s ∈ Icc (-1 : ℝ) 0 := ⟨hs1, by simpa using hs2⟩
        rw [hf_init s hsmem]
        exact (logisticRecoverySol_eqOn_Icc hsmem).symm
    | succ n ih =>
        intro s hs1 hs2
        rcases le_or_gt s (n : ℝ) with hsn | hsn
        · exact ih s hs1 hsn
        · have hs_nonneg : 0 ≤ s := by
            have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
            linarith
          set i₁ := integratingFactor βtilde γstar f
          set i₂ := integratingFactor βtilde γstar f_sol
          have hi_eq : ∀ u ∈ Icc 0 s, i₁ u = i₂ u := by
            intro u hu
            simp only [i₁, i₂, integratingFactor, delayHistoryIntegral]
            congr 3
            refine intervalIntegral.integral_congr fun r hr ↦ ?_
            rw [uIcc_of_le hu.1] at hr
            have hr1_ge : -1 ≤ r - 1 := by linarith [hr.1]
            have hr1_le : r - 1 ≤ (n : ℝ) := by
              have hs' : s ≤ (n : ℝ) + 1 := by simpa [Nat.cast_add, Nat.cast_one] using hs2
              linarith [hr.2, hu.2]
            exact ih (r - 1) hr1_ge hr1_le
          have hH_cont : ContinuousOn (fun u ↦ Real.exp (i₁ u) * (f u)⁻¹) (Icc 0 s) := by
            have hi₁_cont : ContinuousOn i₁ (Icc 0 s) :=
              (continuousOn_integratingFactor βtilde γstar hf_cont).mono Icc_subset_Ici_self
            refine (Real.continuous_exp.comp_continuousOn hi₁_cont).mul ?_
            refine (hf_cont.mono (Icc_nonneg_subset_Ici le_rfl)).inv₀ ?_
            intro u hu
            exact (hf_pos u (by linarith [hu.1])).ne'
          have hH_deriv : ∀ u ∈ Ioo 0 s,
              HasDerivAt (fun v ↦ Real.exp (i₁ v) * (f v)⁻¹)
                (βstar * βtilde * Real.exp (i₁ u)) u := by
            intro u hu
            exact bernoulli_product_hasDerivAt_on_pos hf_cont hf_deriv hu.1
              (hf_pos u (by linarith [hu.1])).ne'
          have hint_exp : IntervalIntegrable (fun u ↦ Real.exp (i₁ u)) volume 0 s := by
            have hi₁_cont : ContinuousOn i₁ (Icc 0 s) :=
              (continuousOn_integratingFactor βtilde γstar hf_cont).mono Icc_subset_Ici_self
            exact ((Real.continuous_exp.comp_continuousOn hi₁_cont).mono
              (by rw [uIcc_of_le hs_nonneg])).intervalIntegrable
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs_nonneg hH_cont
            hH_deriv (hint_exp.const_mul (βstar * βtilde))
          have hf0_eq : f 0 = φ 0 := hf_init 0 ⟨by norm_num, le_rfl⟩
          simp only [i₁, integratingFactor_zero, Real.exp_zero, one_mul, hf0_eq] at hftc
          have hsol := bernoulliInvSol_mul_exp_eq (βtilde := βtilde) (βstar := βstar)
            (γstar := γstar) (φ := φ) hs_nonneg
          have hint_eq :
              ∫ u in (0 : ℝ)..s, βstar * βtilde * Real.exp (i₁ u) =
                ∫ u in (0 : ℝ)..s, βstar * βtilde * Real.exp (i₂ u) := by
            refine intervalIntegral.integral_congr fun u hu ↦ ?_
            rw [uIcc_of_le hs_nonneg] at hu
            rw [hi_eq u hu]
          have his_eq : i₁ s = i₂ s := hi_eq s ⟨hs_nonneg, le_rfl⟩
          have hprod_eq : Real.exp (i₁ s) * (f s)⁻¹ = Real.exp (i₁ s) * g_sol s := by
            calc
              Real.exp (i₁ s) * (f s)⁻¹ =
                  (φ 0)⁻¹ + ∫ u in (0 : ℝ)..s, βstar * βtilde * Real.exp (i₁ u) := by
                linarith
              _ = (φ 0)⁻¹ + ∫ u in (0 : ℝ)..s, βstar * βtilde * Real.exp (i₂ u) := by
                rw [hint_eq]
              _ = Real.exp (i₂ s) * g_sol s := hsol.symm
              _ = Real.exp (i₁ s) * g_sol s := by rw [his_eq]
          have hinv_eq : (f s)⁻¹ = g_sol s :=
            mul_left_cancel₀ (Real.exp_pos (i₁ s)).ne' hprod_eq
          calc
            f s = ((f s)⁻¹)⁻¹ := (inv_inv (f s)).symm
            _ = (g_sol s)⁻¹ := by rw [hinv_eq]
            _ = f_sol s := rfl
  exact hstep (Nat.floor (max t 0) + 1) t ht
    ((le_max_left t 0).trans (by exact_mod_cast (Nat.lt_floor_add_one (max t 0)).le))

/-! ### Upper Bounds and Asymptotic Limit -/

private lemma inv_sol_gt_lower {βtilde βstar γstar : ℝ} {φ f : ℝ → ℝ}
    (hβt : 0 < βtilde) (hβs : 0 < βstar) (hγs : 0 < γstar)
    (hφ2 : ∀ t ∈ Icc (-1 : ℝ) 0, 0 < φ t)
    (hf_cont : ContinuousOn f (Ici (-1 : ℝ)))
    (hf_init : ∀ t ∈ Icc (-1 : ℝ) 0, f t = φ t)
    (hf_deriv : ∀ t : ℝ, 0 < t →
      HasDerivAt f (βtilde * f t * ((1 - βstar * f t) - γstar * f (t - 1))) t)
    {t : ℝ} (ht : 0 < t) :
    0 < f t ∧
      0 < βstar + ((φ 0)⁻¹ - βstar) * Real.exp (-βtilde * t) ∧
      βstar + ((φ 0)⁻¹ - βstar) * Real.exp (-βtilde * t) < (f t)⁻¹ := by
  have hf_pos : ∀ s : ℝ, -1 ≤ s → 0 < f s :=
    sol_pos_of_ivp hβt hβs hφ2 hf_cont hf_init hf_deriv
  have hft_pos : 0 < f t := hf_pos t (by linarith)
  have hφ0_pos : 0 < φ 0 := hφ2 0 ⟨by norm_num, le_rfl⟩
  set g : ℝ → ℝ := fun s ↦ (f s)⁻¹
  set z : ℝ → ℝ := fun s ↦ βstar + ((φ 0)⁻¹ - βstar) * Real.exp (-βtilde * s)
  set w : ℝ → ℝ := fun s ↦ Real.exp (βtilde * s) * (g s - z s)
  have hw0 : w 0 = 0 := by
    have hf0 : f 0 = φ 0 := hf_init 0 ⟨by norm_num, le_rfl⟩
    simp [w, g, z, hf0]
  have hw_cont : ContinuousOn w (Icc 0 t) := by
    have hg_cont : ContinuousOn g (Icc 0 t) :=
      (hf_cont.mono (Icc_nonneg_subset_Ici le_rfl)).inv₀
        fun s hs ↦ (hf_pos s (by linarith [hs.1])).ne'
    have hz_cont : ContinuousOn z (Icc 0 t) := by fun_prop
    exact (by fun_prop : ContinuousOn (fun s ↦ Real.exp (βtilde * s)) (Icc 0 t)).mul
      (hg_cont.sub hz_cont)
  set w' : ℝ → ℝ := fun s ↦ Real.exp (βtilde * s) * βtilde * γstar * f (s - 1) * g s
  have hw_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt w (w' s) s := by
    intro s hs
    have hfs_ne : f s ≠ 0 := (hf_pos s (by linarith [hs.1])).ne'
    have hgs_ne : g s ≠ 0 := inv_ne_zero hfs_ne
    have hexp_d :
        HasDerivAt (fun u ↦ Real.exp (βtilde * u)) (Real.exp (βtilde * s) * βtilde) s := by
      simpa using ((hasDerivAt_id s).const_mul βtilde).exp
    have hg_d : HasDerivAt g
        (-(βtilde * f s * ((1 - βstar * f s) - γstar * f (s - 1))) / f s ^ 2) s :=
      (hf_deriv s hs.1).inv hfs_ne
    have hz_d : HasDerivAt z (((φ 0)⁻¹ - βstar) * (Real.exp (-βtilde * s) * -βtilde)) s := by
      simpa [z] using
        (((hasDerivAt_id s).const_mul (-βtilde)).exp.const_mul
          ((φ 0)⁻¹ - βstar)).const_add βstar
    refine (hexp_d.mul (hg_d.sub hz_d)).congr_deriv ?_
    have halg := bernoulli_ode_algebra βtilde βstar γstar (f (s - 1)) (g s) hgs_ne
    have hinv_inv : (g s)⁻¹ = f s := inv_inv (f s)
    rw [hinv_inv] at halg
    simp only [Pi.sub_apply]
    rw [halg]
    simp only [z]
    ring
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope w w' ht hw_cont hw_deriv
  have hwc_pos : 0 < w' c := by
    have hfc1_pos : 0 < f (c - 1) := hf_pos (c - 1) (by linarith [hc_mem.1])
    have hgc_pos : 0 < g c := inv_pos.2 (hf_pos c (by linarith [hc_mem.1]))
    exact by positivity
  have hwt_pos : 0 < w t := by
    rw [hw0, sub_zero, sub_zero] at hc_eq
    have hdiv : 0 < w t / t := hc_eq ▸ hwc_pos
    exact (div_pos_iff_of_pos_right ht).1 hdiv
  have hgz_pos : 0 < g t - z t := by
    by_contra hle
    have hwt_le : w t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (not_lt.mp hle)
    linarith
  have hz_pos : 0 < z t := by
    have hexp_lt : Real.exp (-βtilde * t) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
    have h1_sub : 0 < 1 - Real.exp (-βtilde * t) := sub_pos.2 hexp_lt
    have hdecomp : z t =
        βstar * (1 - Real.exp (-βtilde * t)) + (φ 0)⁻¹ * Real.exp (-βtilde * t) := by
      simp only [z]
      ring
    rw [hdecomp]
    positivity
  exact ⟨hft_pos, hz_pos, sub_pos.1 hgz_pos⟩

/-- Pointwise upper bound (`\label{Upper-bd}`(a)) for any solution of `\eqref{expr1}`,
`\eqref{init-cond}` under H1 and H2: for all `t > 0`,
`0 < f(t) < \phi(0) / (\beta^* \phi(0) + (1 - \beta^* \phi(0)) \exp(-\tilde{\beta} t))`. -/
theorem logisticRecovery_upper_bound {βtilde βstar γstar : ℝ} {φ f : ℝ → ℝ}
    (hβt : 0 < βtilde) (hβs : 0 < βstar) (hγs : 0 < γstar)
    (hφ2 : ∀ t ∈ Icc (-1 : ℝ) 0, 0 < φ t)
    (hf_cont : ContinuousOn f (Ici (-1 : ℝ)))
    (hf_init : ∀ t ∈ Icc (-1 : ℝ) 0, f t = φ t)
    (hf_deriv : ∀ t : ℝ, 0 < t →
      HasDerivAt f (βtilde * f t * ((1 - βstar * f t) - γstar * f (t - 1))) t)
    {t : ℝ} (ht : 0 < t) :
    0 < f t ∧ f t < φ 0 / (βstar * φ 0 + (1 - βstar * φ 0) * Real.exp (-βtilde * t)) := by
  obtain ⟨hft_pos, hz_pos, hgz⟩ :=
    inv_sol_gt_lower hβt hβs hγs hφ2 hf_cont hf_init hf_deriv ht
  refine ⟨hft_pos, ?_⟩
  have hinv_lt : f t < (βstar + ((φ 0)⁻¹ - βstar) * Real.exp (-βtilde * t))⁻¹ := by
    simpa [inv_inv] using inv_strictAnti₀ hz_pos hgz
  have hφ0_ne : φ 0 ≠ 0 := (hφ2 0 ⟨by norm_num, le_rfl⟩).ne'
  have heq :
      (βstar + ((φ 0)⁻¹ - βstar) * Real.exp (-βtilde * t))⁻¹ =
        φ 0 / (βstar * φ 0 + (1 - βstar * φ 0) * Real.exp (-βtilde * t)) := by
    field_simp
  rwa [heq] at hinv_lt

/-- Global upper bound `f(t) < \max\{\phi(0), (\beta^*)^{-1}\}` for all `t > 0` (line 524). -/
theorem logisticRecovery_lt_max {βtilde βstar γstar : ℝ} {φ f : ℝ → ℝ}
    (hβt : 0 < βtilde) (hβs : 0 < βstar) (hγs : 0 < γstar)
    (hφ2 : ∀ t ∈ Icc (-1 : ℝ) 0, 0 < φ t)
    (hf_cont : ContinuousOn f (Ici (-1 : ℝ)))
    (hf_init : ∀ t ∈ Icc (-1 : ℝ) 0, f t = φ t)
    (hf_deriv : ∀ t : ℝ, 0 < t →
      HasDerivAt f (βtilde * f t * ((1 - βstar * f t) - γstar * f (t - 1))) t)
    {t : ℝ} (ht : 0 < t) :
    f t < max (φ 0) βstar⁻¹ := by
  obtain ⟨_, _, hgz⟩ :=
    inv_sol_gt_lower hβt hβs hγs hφ2 hf_cont hf_init hf_deriv ht
  have hφ0_pos : 0 < φ 0 := hφ2 0 ⟨by norm_num, le_rfl⟩
  set M := max (φ 0) βstar⁻¹
  have hM_pos : 0 < M := lt_of_lt_of_le hφ0_pos (le_max_left _ _)
  have hMinv_pos : 0 < M⁻¹ := inv_pos.2 hM_pos
  have hMinv_le_φ : M⁻¹ ≤ (φ 0)⁻¹ := inv_anti₀ hφ0_pos (le_max_left _ _)
  have hMinv_le_β : M⁻¹ ≤ βstar := by
    have h := inv_anti₀ (inv_pos.2 hβs) (le_max_right (φ 0) βstar⁻¹)
    rwa [inv_inv] at h
  have hexp_nonneg : 0 ≤ Real.exp (-βtilde * t) := (Real.exp_pos _).le
  have h1_sub_nonneg : 0 ≤ 1 - Real.exp (-βtilde * t) :=
    sub_nonneg.2 (Real.exp_le_one_iff.2 (by nlinarith))
  have hMinv_le_z :
      M⁻¹ ≤ βstar + ((φ 0)⁻¹ - βstar) * Real.exp (-βtilde * t) := by
    calc
      M⁻¹ = M⁻¹ * (1 - Real.exp (-βtilde * t)) + M⁻¹ * Real.exp (-βtilde * t) := by
        ring
      _ ≤ βstar * (1 - Real.exp (-βtilde * t)) + (φ 0)⁻¹ * Real.exp (-βtilde * t) := by
        gcongr
      _ = βstar + ((φ 0)⁻¹ - βstar) * Real.exp (-βtilde * t) := by
        ring
  have hMinv_lt_inv : M⁻¹ < (f t)⁻¹ := lt_of_le_of_lt hMinv_le_z hgz
  simpa [inv_inv] using inv_strictAnti₀ hMinv_pos hMinv_lt_inv

/-- Asymptotic equilibrium uniqueness (`\label{Upper-bd}`(b)): if
`\lim_{t \to \infty} f(t) = f_\infty` exists under H1, H2 and `\beta^* + \gamma^* = 1`, then
`f_\infty = 1`. -/
theorem logisticRecovery_tendsto_one {βtilde βstar γstar : ℝ} {φ f : ℝ → ℝ} {f_inf : ℝ}
    (hβt : 0 < βtilde) (hβs : 0 < βstar) (hγs : 0 < γstar) (hsum : βstar + γstar = 1)
    (hφ2 : ∀ t ∈ Icc (-1 : ℝ) 0, 0 < φ t)
    (hf_cont : ContinuousOn f (Ici (-1 : ℝ)))
    (hf_init : ∀ t ∈ Icc (-1 : ℝ) 0, f t = φ t)
    (hf_deriv : ∀ t : ℝ, 0 < t →
      HasDerivAt f (βtilde * f t * ((1 - βstar * f t) - γstar * f (t - 1))) t)
    (htend : Tendsto f atTop (𝓝 f_inf)) :
    f_inf = 1 := by
  have hf_pos : ∀ s : ℝ, -1 ≤ s → 0 < f s :=
    sol_pos_of_ivp hβt hβs hφ2 hf_cont hf_init hf_deriv
  have htend_shift : Tendsto (fun t ↦ f (t - 1)) atTop (𝓝 f_inf) :=
    htend.comp (tendsto_atTop_add_const_right atTop (-1) tendsto_id)
  have hf_inf_ne : f_inf ≠ 0 := by
    intro h0
    rw [h0] at htend htend_shift
    obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 ((tendsto_order.1 htend).2 (1 / 2) (by norm_num))
    obtain ⟨T₂, hT₂⟩ :=
      eventually_atTop.1 ((tendsto_order.1 htend_shift).2 (1 / 2) (by norm_num))
    set t₀ := max (max T₁ T₂) 1
    have ht₀_pos : 0 < t₀ := by positivity
    have hft₀_pos : 0 < f t₀ := hf_pos t₀ (by linarith)
    have h_inc : ∀ t : ℝ, t₀ + 1 ≤ t → f t₀ ≤ f t := by
      intro t ht
      have hlt : t₀ < t := by linarith
      have hcont_seg : ContinuousOn f (Icc t₀ t) :=
        hf_cont.mono (Icc_nonneg_subset_Ici ht₀_pos.le)
      have hderiv_seg : ∀ s ∈ Ioo t₀ t,
          HasDerivAt f (βtilde * f s * ((1 - βstar * f s) - γstar * f (s - 1))) s :=
        fun s hs ↦ hf_deriv s (ht₀_pos.trans hs.1)
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope f _ hlt hcont_seg hderiv_seg
      have hc1 : f c < 1 / 2 :=
        hT₁ c (by linarith [hc_mem.1, le_max_left T₁ T₂, le_max_left (max T₁ T₂) 1])
      have hc2 : f (c - 1) < 1 / 2 :=
        hT₂ c (by linarith [hc_mem.1, le_max_right T₁ T₂, le_max_left (max T₁ T₂) 1])
      have hcomb : βstar * f c + γstar * f (c - 1) < 1 / 2 := by
        calc
          βstar * f c + γstar * f (c - 1) < βstar * (1 / 2) + γstar * (1 / 2) := by gcongr
          _ = (βstar + γstar) * (1 / 2) := by ring
          _ = 1 / 2 := by rw [hsum, one_mul]
      have hfc_pos : 0 < f c := hf_pos c (by linarith [hc_mem.1])
      have hslope_pos : 0 < (f t - f t₀) / (t - t₀) := by
        rw [← hc_eq]
        have hfac : 0 < (1 - βstar * f c) - γstar * f (c - 1) := by linarith
        positivity
      have hdiff_pos : 0 < f t - f t₀ := (div_pos_iff_of_pos_right (sub_pos.2 hlt)).1 hslope_pos
      linarith
    have hle0 : f t₀ ≤ 0 := ge_of_tendsto htend (eventually_atTop.2 ⟨t₀ + 1, h_inc⟩)
    linarith
  set f' : ℝ → ℝ := fun t ↦ βtilde * f t * ((1 - βstar * f t) - γstar * f (t - 1))
  have hf'_tend : Tendsto f' atTop (𝓝 (βtilde * f_inf * (1 - f_inf))) := by
    have hlim_eq :
        βtilde * f_inf * ((1 - βstar * f_inf) - γstar * f_inf) =
          βtilde * f_inf * (1 - f_inf) := by
      calc
        βtilde * f_inf * ((1 - βstar * f_inf) - γstar * f_inf) =
            βtilde * f_inf * (1 - (βstar + γstar) * f_inf) := by ring
        _ = βtilde * f_inf * (1 - f_inf) := by rw [hsum, one_mul]
    rw [← hlim_eq]
    exact (htend.const_mul βtilde).mul
      ((tendsto_const_nhds.sub (htend.const_mul βstar)).sub (htend_shift.const_mul γstar))
  have hmvt_seq : ∀ n : ℕ, 1 ≤ n → ∃ c ∈ Ioo (n : ℝ) (n + 1), f' c = f (n + 1) - f n := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hlt : (n : ℝ) < n + 1 := lt_add_one (n : ℝ)
    have hcont_seg : ContinuousOn f (Icc (n : ℝ) (n + 1)) :=
      hf_cont.mono (Icc_nonneg_subset_Ici hn_pos.le)
    have hderiv_seg : ∀ s ∈ Ioo (n : ℝ) (n + 1), HasDerivAt f (f' s) s :=
      fun s hs ↦ hf_deriv s (hn_pos.trans hs.1)
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope f f' hlt hcont_seg hderiv_seg
    refine ⟨c, hc_mem, ?_⟩
    rw [hc_eq]
    simp
  let c : ℕ → ℝ := fun n ↦ if hn : 1 ≤ n then (hmvt_seq n hn).choose else 0
  have hc_ge : ∀ᶠ n : ℕ in atTop, (n : ℝ) ≤ c n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    dsimp only [c]
    split_ifs
    · exact (hmvt_seq n hn).choose_spec.1.1.le
    · contradiction
  have hc_tend : Tendsto c atTop atTop :=
    tendsto_atTop_mono' atTop hc_ge tendsto_natCast_atTop_atTop
  have hfc_tend : Tendsto (fun n : ℕ ↦ f' (c n)) atTop (𝓝 (βtilde * f_inf * (1 - f_inf))) :=
    hf'_tend.comp hc_tend
  have hdiff_tend : Tendsto (fun n : ℕ ↦ f (n + 1) - f n) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ f ((n + 1 : ℕ) : ℝ)) atTop (𝓝 f_inf) :=
      htend.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have h2 : Tendsto (fun n : ℕ ↦ f (n : ℝ)) atTop (𝓝 f_inf) :=
      htend.comp tendsto_natCast_atTop_atTop
    simpa [Nat.cast_add, Nat.cast_one] using h1.sub h2
  have hev_eq : (fun n : ℕ ↦ f' (c n)) =ᶠ[atTop] (fun n : ℕ ↦ f (n + 1) - f n) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    dsimp only [c]
    split_ifs
    · exact (hmvt_seq n hn).choose_spec.2
    · contradiction
  have hprod_zero : βtilde * f_inf * (1 - f_inf) = 0 :=
    tendsto_nhds_unique (hfc_tend.congr' hev_eq) hdiff_tend
  have h1_sub : 1 - f_inf = 0 :=
    (mul_eq_zero.mp hprod_zero).resolve_left (mul_ne_zero hβt.ne' hf_inf_ne)
  linarith

/-! ### Counterexample to the Intermediate Proof Inequality When `g₀ < β*` -/

/-- Counterexample witnessing that when `g_0 = \phi(0)^{-1} < \beta^*`, the second inequality in
the proof of `\label{Upper-bd}`(a) reverses while the theorem's conclusion
`g(t) > \beta^* + (g_0 - \beta^*)\exp(-\tilde{\beta} t)` still holds: take `\tilde{\beta} = 1`,
`\beta^* = 1/2`, `\gamma^* = 1/2`, `\phi \equiv 4`, and `t = 1`. -/
theorem erratum_upper_bd_proof_step_counterexample :
    let φ : ℝ → ℝ := fun _ ↦ 4
    let g := bernoulliInvSol 1 (1 / 2) (1 / 2) φ
    let f := logisticRecoverySol 1 (1 / 2) (1 / 2) φ
    ContinuousOn φ (Icc (-1 : ℝ) 0) ∧
      (∀ t ∈ Icc (-1 : ℝ) 0, 0 < φ t) ∧
      integratingFactor 1 (1 / 2) f 1 < 1 * 1 ∧
      (1 / 2 : ℝ) + ((φ 0)⁻¹ - 1 / 2) * Real.exp (-integratingFactor 1 (1 / 2) f 1) <
        1 / 2 + ((φ 0)⁻¹ - 1 / 2) * Real.exp (-1 * 1) ∧
      1 / 2 + ((φ 0)⁻¹ - 1 / 2) * Real.exp (-1 * 1) < g 1 := by
  intro φ g f
  have hφ1 : ContinuousOn φ (Icc (-1 : ℝ) 0) := continuousOn_const
  have hφ2 : ∀ t ∈ Icc (-1 : ℝ) 0, 0 < φ t := fun _ _ ↦ by norm_num
  have hβt : (0 : ℝ) < 1 := by norm_num
  have hβs : (0 : ℝ) < 1 / 2 := by norm_num
  have hγs : (0 : ℝ) < 1 / 2 := by norm_num
  have hint_eq : delayHistoryIntegral f 1 = 4 := by
    rw [delayHistoryIntegral]
    have hcongr : ∫ s in (0 : ℝ)..1, f (s - 1) = ∫ _ in (0 : ℝ)..1, (4 : ℝ) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le (by norm_num)] at hs
      have hs1 : s - 1 ∈ Icc (-1 : ℝ) 0 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      exact logisticRecoverySol_eqOn_Icc hs1
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  have hi_val : integratingFactor 1 (1 / 2) f 1 = -1 := by
    rw [integratingFactor, hint_eq]
    norm_num
  have hi_lt : integratingFactor 1 (1 / 2) f 1 < 1 * 1 := by
    rw [hi_val]
    norm_num
  have hrev :
      (1 / 2 : ℝ) + ((φ 0)⁻¹ - 1 / 2) * Real.exp (-integratingFactor 1 (1 / 2) f 1) <
        1 / 2 + ((φ 0)⁻¹ - 1 / 2) * Real.exp (-1 * 1) := by
    rw [hi_val]
    have hexp : Real.exp (-1 : ℝ) < Real.exp 1 := Real.exp_strictMono (by norm_num)
    have hcoef : (φ 0)⁻¹ - (1 / 2 : ℝ) = -(1 / 4 : ℝ) := by
      simp [φ]
      norm_num
    have h1 : (-1 : ℝ) * 1 = -1 := by norm_num
    have h2 : -(-1 : ℝ) = 1 := by norm_num
    rw [hcoef, h1, h2]
    linarith
  have hlow :=
    (inv_sol_gt_lower hβt hβs hγs hφ2
      (logisticRecoverySol_continuousOn hβt hβs hφ1 hφ2)
      (fun s hs ↦ logisticRecoverySol_eqOn_Icc hs)
      (fun s hs ↦ logisticRecoverySol_hasDerivAt hβt hβs hφ1 hφ2 hs)
      (by norm_num : (0 : ℝ) < 1)).2.2
  have hg1 : (f 1)⁻¹ = g 1 := by
    simp [f, g, logisticRecoverySol, inv_inv]
  rw [hg1] at hlow
  exact ⟨hφ1, hφ2, hi_lt, hrev, hlow⟩

end Papers.arxiv_2206_03133
