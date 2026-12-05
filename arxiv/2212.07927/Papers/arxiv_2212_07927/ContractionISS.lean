/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengshuai Wu, Meng Zhang, Dimos V.
   Dimarogonas, "On Disturbance Propagation in Vehicular Platoons with Different Communication
   Ranges", arXiv:2212.07927 (v1), https://arxiv.org/abs/2212.07927. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Contraction

import PaperLib.Analysis.ODE.Caratheodory
import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Signal Truncations, Supremum Norms, and Contractive Input-to-State Stability

Formalizes Section 2 (Preliminaries) of Wu, Zhang, and Dimarogonas (`arXiv:2212.07927v1`):
signal truncations `truncUp`, `truncFrom`, and `truncIcc`, the signal supremum norm
`signalSupNorm` and essential supremum norm `signalEssSupNorm` on intervals `[0, T)` and `[0, ∞)`,
and input-to-state stability (ISS) estimates for nonlinear time-varying contractive systems with
additive inputs (both right-differentiable and Carathéodory integral solutions).

## Main declarations

* `truncUp`, `truncFrom`, `truncIcc`: left, right, and subinterval signal truncations.
* `signalSupNorm`, `signalSupNormOn`: supremum signal norms over `[0, ∞)` and subsets `S ⊆ ℝ`.
* `signalEssSupNorm`, `signalEssSupNormOn`: `L^∞` essential supremum signal norms over `[0, ∞)`
  and subsets `S ⊆ ℝ`, with monotonicity, a.e. bound, and norm-dominated composition estimates.
* `classKLExp`, `classKLinear`: exponential class-`KL` and linear class-`K` comparison
  functions.
* `norm_le_exp_add_integral_of_fderiv_logNorm_le`: integral ISS estimate for contractive systems
  with continuous additive inputs.
* `norm_le_iss_sharp_of_fderiv_logNorm_le`, `norm_le_iss_of_fderiv_logNorm_le`: explicit
  `((1 - exp (-η * t)) / η) * ‖u_t‖` and `(1 / η) * ‖u_t‖` ISS bounds.
* `norm_le_exp_add_split_integral_of_fderiv_logNorm_le`: two-interval split estimate used in
  singular perturbation overshoot analysis.
* `norm_le_iss_sharp_of_eq_add_intervalIntegral`, `norm_le_iss_of_eq_add_intervalIntegral`,
  `norm_le_exp_add_split_integral_of_eq_add_intervalIntegral`: Carathéodory `L^∞` ISS and
  two-interval split estimates for integral solutions with `L^∞`-bounded inputs.

## Source correspondence

* `platoon.tex`, Section 2:
  - Truncation definitions (`u_\tau`, `u^\tau`, `u_{\tau_2}^{\tau_1}`):
    `truncUp`, `truncFrom`, `truncIcc`; `L^∞` signal norms: `signalEssSupNorm`,
    `signalEssSupNormOn`.
  - :
    `norm_le_exp_add_integral_of_fderiv_logNorm_le`, `norm_le_iss_of_fderiv_logNorm_le`,
    `norm_le_iss_of_eq_add_intervalIntegral`.
  - : `norm_le_iss_sharp_of_fderiv_logNorm_le`,
    `norm_le_iss_sharp_of_eq_add_intervalIntegral`.
  - : `norm_le_exp_add_split_integral_of_fderiv_logNorm_le`,
    `norm_le_exp_add_split_integral_of_eq_add_intervalIntegral`.
-/

public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2212_07927

section SignalTruncations

variable {E : Type*} [Zero E]

/-- Left truncation `u_τ` of a signal `u : ℝ → E` at time `τ`: equals `u t` on `[0, τ]` and `0`
elsewhere. -/
@[expose] noncomputable def truncUp (u : ℝ → E) (τ : ℝ) (t : ℝ) : E :=
  if 0 ≤ t ∧ t ≤ τ then u t else 0

/-- Definitional unfolding of `truncUp`. -/
theorem truncUp_def (u : ℝ → E) (τ t : ℝ) :
    truncUp u τ t = if 0 ≤ t ∧ t ≤ τ then u t else 0 := rfl

@[simp, grind =]
theorem truncUp_apply_of_mem {u : ℝ → E} {τ t : ℝ} (ht : t ∈ Icc (0 : ℝ) τ) :
    truncUp u τ t = u t := by
  simp [truncUp_def, ht.1, ht.2]

@[simp, grind =]
theorem truncUp_apply_of_not_mem {u : ℝ → E} {τ t : ℝ} (ht : t ∉ Icc (0 : ℝ) τ) :
    truncUp u τ t = 0 := by
  simp only [truncUp_def, ite_eq_right_iff]
  exact fun h ↦ absurd h ht

/-- Right truncation `u^τ` of a signal `u : ℝ → E` from time `τ` on `[0, T)`: equals `u t` on
`[τ, T)` and `0` elsewhere. -/
@[expose] noncomputable def truncFrom (u : ℝ → E) (τ T : ℝ) (t : ℝ) : E :=
  if τ ≤ t ∧ t < T then u t else 0

/-- Definitional unfolding of `truncFrom`. -/
theorem truncFrom_def (u : ℝ → E) (τ T t : ℝ) :
    truncFrom u τ T t = if τ ≤ t ∧ t < T then u t else 0 := rfl

@[simp, grind =]
theorem truncFrom_apply_of_mem {u : ℝ → E} {τ T t : ℝ} (ht : t ∈ Ico τ T) :
    truncFrom u τ T t = u t := by
  simp [truncFrom_def, ht.1, ht.2]

@[simp, grind =]
theorem truncFrom_apply_of_not_mem {u : ℝ → E} {τ T t : ℝ} (ht : t ∉ Ico τ T) :
    truncFrom u τ T t = 0 := by
  simp only [truncFrom_def, ite_eq_right_iff]
  exact fun h ↦ absurd h ht

/-- Subinterval truncation `u_{τ₂}^{τ₁}` of a signal `u : ℝ → E` on `[τ₁, τ₂]`: equals `u t` on
`[τ₁, τ₂]` and `0` elsewhere. -/
@[expose] noncomputable def truncIcc (u : ℝ → E) (τ₁ τ₂ : ℝ) (t : ℝ) : E :=
  if τ₁ ≤ t ∧ t ≤ τ₂ then u t else 0

/-- Definitional unfolding of `truncIcc`. -/
theorem truncIcc_def (u : ℝ → E) (τ₁ τ₂ t : ℝ) :
    truncIcc u τ₁ τ₂ t = if τ₁ ≤ t ∧ t ≤ τ₂ then u t else 0 := rfl

@[simp, grind =]
theorem truncIcc_apply_of_mem {u : ℝ → E} {τ₁ τ₂ t : ℝ} (ht : t ∈ Icc τ₁ τ₂) :
    truncIcc u τ₁ τ₂ t = u t := by
  simp [truncIcc_def, ht.1, ht.2]

@[simp, grind =]
theorem truncIcc_apply_of_not_mem {u : ℝ → E} {τ₁ τ₂ t : ℝ} (ht : t ∉ Icc τ₁ τ₂) :
    truncIcc u τ₁ τ₂ t = 0 := by
  simp only [truncIcc_def, ite_eq_right_iff]
  exact fun h ↦ absurd h ht

end SignalTruncations

section SignalNorms

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Supremum signal norm `sup_{t ≥ 0} ‖u t‖` over `[0, ∞)`. -/
@[expose] noncomputable def signalSupNorm (u : ℝ → E) : ℝ :=
  sSup ((fun t : ℝ ↦ ‖u t‖) '' Ici (0 : ℝ))

/-- Definitional unfolding of `signalSupNorm`. -/
theorem signalSupNorm_def (u : ℝ → E) :
    signalSupNorm u = sSup ((fun t : ℝ ↦ ‖u t‖) '' Ici (0 : ℝ)) := rfl

/-- Supremum signal norm `sup_{t ∈ S} ‖u t‖` restricted to a subset `S ⊆ ℝ`. -/
@[expose] noncomputable def signalSupNormOn (S : Set ℝ) (u : ℝ → E) : ℝ :=
  sSup ((fun t : ℝ ↦ ‖u t‖) '' S)

/-- Definitional unfolding of `signalSupNormOn`. -/
theorem signalSupNormOn_def (S : Set ℝ) (u : ℝ → E) :
    signalSupNormOn S u = sSup ((fun t : ℝ ↦ ‖u t‖) '' S) := rfl

/-- Nonnegativity of `signalSupNorm`. -/
theorem signalSupNorm_nonneg (u : ℝ → E) : 0 ≤ signalSupNorm u :=
  Real.sSup_nonneg <| by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _

/-- Nonnegativity of `signalSupNormOn`. -/
theorem signalSupNormOn_nonneg (S : Set ℝ) (u : ℝ → E) : 0 ≤ signalSupNormOn S u :=
  Real.sSup_nonneg <| by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _

/-- Pointwise norm bound from `signalSupNorm` when `u` is bounded on `[0, ∞)`. -/
theorem norm_apply_le_signalSupNorm {u : ℝ → E} (hbdd : BddAbove ((fun t ↦ ‖u t‖) '' Ici 0))
    {t : ℝ} (ht : 0 ≤ t) : ‖u t‖ ≤ signalSupNorm u :=
  le_csSup hbdd ⟨t, ht, rfl⟩

/-- Pointwise norm bound from `signalSupNormOn`. -/
theorem norm_apply_le_signalSupNormOn {S : Set ℝ} {u : ℝ → E}
    (hbdd : BddAbove ((fun t ↦ ‖u t‖) '' S)) {t : ℝ} (ht : t ∈ S) :
    ‖u t‖ ≤ signalSupNormOn S u :=
  le_csSup hbdd ⟨t, ht, rfl⟩

/-- `signalSupNormOn S u ≤ M` when `S` is nonempty and `‖u t‖ ≤ M` on `S`. -/
theorem signalSupNormOn_le {S : Set ℝ} {u : ℝ → E} {M : ℝ} (hS : S.Nonempty)
    (hM : ∀ t ∈ S, ‖u t‖ ≤ M) : signalSupNormOn S u ≤ M := by
  obtain ⟨t₀, ht₀⟩ := hS
  refine csSup_le ⟨‖u t₀‖, t₀, ht₀, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  exact hM t ht

/-- Monotonicity of `signalSupNormOn` under subset inclusion `S₁ ⊆ S₂` when `S₁` is nonempty and
`u` is bounded on `S₂`. -/
theorem signalSupNormOn_mono {S₁ S₂ : Set ℝ} {u : ℝ → E} (hS₁ : S₁.Nonempty) (hsub : S₁ ⊆ S₂)
    (hbdd : BddAbove ((fun t ↦ ‖u t‖) '' S₂)) :
    signalSupNormOn S₁ u ≤ signalSupNormOn S₂ u :=
  signalSupNormOn_le hS₁ fun _ ht ↦ norm_apply_le_signalSupNormOn hbdd (hsub ht)

/-- Truncated supremum norm `signalSupNorm (truncUp u τ)` equals `signalSupNormOn (Icc 0 τ) u`
for `0 ≤ τ`. -/
theorem signalSupNorm_truncUp_eq {u : ℝ → E} {τ : ℝ} (hτ : 0 ≤ τ) :
    signalSupNorm (truncUp u τ) = signalSupNormOn (Icc 0 τ) u := by
  by_cases hbdd : BddAbove ((fun t ↦ ‖u t‖) '' Icc 0 τ)
  · obtain ⟨M, hM⟩ := hbdd
    have hM_nn : 0 ≤ M := (norm_nonneg (u 0)).trans (hM ⟨0, ⟨le_rfl, hτ⟩, rfl⟩)
    have hbdd₁ : BddAbove ((fun t ↦ ‖truncUp u τ t‖) '' Ici 0) := by
      refine ⟨M, ?_⟩
      rintro _ ⟨t, _, rfl⟩
      dsimp only
      by_cases ht : t ∈ Icc (0 : ℝ) τ
      · rw [truncUp_apply_of_mem ht]; exact hM ⟨t, ht, rfl⟩
      · rw [truncUp_apply_of_not_mem ht, norm_zero]; exact hM_nn
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨‖truncUp u τ 0‖, 0, le_rfl, rfl⟩ ?_
      rintro _ ⟨t, _, rfl⟩
      dsimp only
      by_cases ht : t ∈ Icc (0 : ℝ) τ
      · rw [truncUp_apply_of_mem ht]
        exact le_csSup ⟨M, hM⟩ ⟨t, ht, rfl⟩
      · rw [truncUp_apply_of_not_mem ht, norm_zero]
        exact signalSupNormOn_nonneg _ _
    · refine csSup_le ⟨‖u 0‖, 0, ⟨le_rfl, hτ⟩, rfl⟩ ?_
      rintro _ ⟨t, ht, rfl⟩
      dsimp only
      have h_eq : ‖u t‖ = ‖truncUp u τ t‖ := by rw [truncUp_apply_of_mem ht]
      rw [h_eq]
      exact le_csSup hbdd₁ ⟨t, ht.1, rfl⟩
  · have hnbdd₁ : ¬BddAbove ((fun t ↦ ‖truncUp u τ t‖) '' Ici 0) := by
      rintro ⟨M, hM⟩
      refine hbdd ⟨M, ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      dsimp only
      have h_eq : ‖u t‖ = ‖truncUp u τ t‖ := by rw [truncUp_apply_of_mem ht]
      rw [h_eq]
      exact hM ⟨t, ht.1, rfl⟩
    rw [signalSupNorm_def, Real.sSup_of_not_bddAbove hnbdd₁,
      signalSupNormOn_def, Real.sSup_of_not_bddAbove hbdd]

/-- Essential supremum signal norm `‖u‖_{L^∞(S)}` restricted to `S : Set ℝ`. -/
@[expose] noncomputable def signalEssSupNormOn (S : Set ℝ) (u : ℝ → E) : ℝ :=
  (eLpNorm u ⊤ (volume.restrict S)).toReal

/-- Essential supremum signal norm `‖u‖_{L^∞([0, ∞))}`. -/
@[expose] noncomputable def signalEssSupNorm (u : ℝ → E) : ℝ :=
  signalEssSupNormOn (Ici (0 : ℝ)) u

/-- Nonnegativity of `signalEssSupNormOn`. -/
theorem signalEssSupNormOn_nonneg (S : Set ℝ) (u : ℝ → E) : 0 ≤ signalEssSupNormOn S u :=
  ENNReal.toReal_nonneg

/-- Nonnegativity of `signalEssSupNorm`. -/
theorem signalEssSupNorm_nonneg (u : ℝ → E) : 0 ≤ signalEssSupNorm u :=
  signalEssSupNormOn_nonneg _ _

/-- Monotonicity of `signalEssSupNormOn` under subset inclusion `S₁ ⊆ S₂` when `u` is
essentially bounded on `S₂`. -/
theorem signalEssSupNormOn_mono {S₁ S₂ : Set ℝ} {u : ℝ → E} (hsub : S₁ ⊆ S₂)
    (hbdd : eLpNorm u ⊤ (volume.restrict S₂) < ⊤) :
    signalEssSupNormOn S₁ u ≤ signalEssSupNormOn S₂ u :=
  ENNReal.toReal_mono hbdd.ne (eLpNorm_mono_measure u (Measure.restrict_mono hsub le_rfl))

/-- Almost-everywhere norm bound from `signalEssSupNormOn` when `u` is essentially bounded on
`S`. -/
theorem ae_norm_le_signalEssSupNormOn {S : Set ℝ} {u : ℝ → E}
    (hbdd : eLpNorm u ⊤ (volume.restrict S) < ⊤) :
    ∀ᵐ t ∂volume.restrict S, ‖u t‖ ≤ signalEssSupNormOn S u := by
  filter_upwards [ae_le_eLpNormEssSup (f := u) (μ := volume.restrict S)] with t ht
  have hle : ENNReal.ofReal ‖u t‖ ≤ eLpNorm u ⊤ (volume.restrict S) := by
    simpa only [ofReal_norm] using ht.trans eLpNormEssSup_le_eLpNorm_top
  simpa only [signalEssSupNormOn, ENNReal.toReal_ofReal (norm_nonneg (u t))] using
    ENNReal.toReal_mono hbdd.ne hle

/-- `signalEssSupNormOn S u ≤ M` when `0 ≤ M` and `‖u t‖ ≤ M` a.e. on `S`. -/
theorem signalEssSupNormOn_le_of_ae_le {S : Set ℝ} {u : ℝ → E} {M : ℝ} (hM : 0 ≤ M)
    (hle : ∀ᵐ t ∂volume.restrict S, ‖u t‖ ≤ M) : signalEssSupNormOn S u ≤ M := by
  by_cases hmeas : AEStronglyMeasurable u (volume.restrict S)
  · rw [signalEssSupNormOn, eLpNorm_exponent_top hmeas, eLpNormEssSup_eq_essSup_eNorm]
    refine ENNReal.toReal_le_of_le_ofReal hM (essSup_le_of_ae_le _ ?_)
    filter_upwards [hle] with t ht
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ht
  · rw [signalEssSupNormOn, eLpNorm_of_not_aestronglyMeasurable hmeas, ENNReal.toReal_top]
    exact hM

/-- Essential boundedness of `t ↦ g (u t)` on `S` when `‖g x‖ ≤ C * ‖x‖` and `u` is
essentially bounded on `S`. -/
theorem eLpNorm_comp_lt_top_of_norm_le {F : Type*} [SeminormedAddCommGroup F] {S : Set ℝ}
    {u : ℝ → E} {g : E → F} {C : ℝ} (hC : 0 ≤ C)
    (hg_meas : AEStronglyMeasurable (fun t ↦ g (u t)) (volume.restrict S))
    (hg : ∀ x, ‖g x‖ ≤ C * ‖x‖) (hbdd : eLpNorm u ⊤ (volume.restrict S) < ⊤) :
    eLpNorm (fun t ↦ g (u t)) ⊤ (volume.restrict S) < ⊤ := by
  have hae : ∀ᵐ t ∂volume.restrict S, ‖g (u t)‖ₑ ≤ ENNReal.ofReal (C * signalEssSupNormOn S u) := by
    filter_upwards [ae_norm_le_signalEssSupNormOn hbdd] with t ht
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((hg (u t)).trans (mul_le_mul_of_nonneg_left ht hC))
  rw [eLpNorm_exponent_top hg_meas, eLpNormEssSup_eq_essSup_eNorm]
  exact (essSup_le_of_ae_le _ hae).trans_lt ENNReal.ofReal_lt_top

/-- `signalEssSupNormOn` bound for `t ↦ g (u t)` under linear norm growth `‖g x‖ ≤ C * ‖x‖`. -/
theorem signalEssSupNormOn_comp_le_of_norm_le {F : Type*} [SeminormedAddCommGroup F] {S : Set ℝ}
    {u : ℝ → E} {g : E → F} {C : ℝ} (hC : 0 ≤ C)
    (hg_meas : AEStronglyMeasurable (fun t ↦ g (u t)) (volume.restrict S))
    (hg : ∀ x, ‖g x‖ ≤ C * ‖x‖) (hbdd : eLpNorm u ⊤ (volume.restrict S) < ⊤) :
    signalEssSupNormOn S (fun t ↦ g (u t)) ≤ C * signalEssSupNormOn S u := by
  have hae : ∀ᵐ t ∂volume.restrict S,
      ‖g (u t)‖ₑ ≤ ENNReal.ofReal (C * signalEssSupNormOn S u) := by
    filter_upwards [ae_norm_le_signalEssSupNormOn hbdd] with t ht
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((hg (u t)).trans (mul_le_mul_of_nonneg_left ht hC))
  rw [signalEssSupNormOn, eLpNorm_exponent_top hg_meas, eLpNormEssSup_eq_essSup_eNorm]
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hC (signalEssSupNormOn_nonneg S u))
    (essSup_le_of_ae_le _ hae)

/-- Essential boundedness on `[a, b]` (`0 ≤ a`) inherited from `[0, ∞)`. -/
theorem eLpNorm_Icc_lt_top_of_eLpNorm_Ici_lt_top {u : ℝ → E} {a b : ℝ} (ha : 0 ≤ a)
    (hbdd : eLpNorm u ⊤ (volume.restrict (Ici 0)) < ⊤) :
    eLpNorm u ⊤ (volume.restrict (Icc a b)) < ⊤ := by
  have hsub : Icc a b ⊆ Ici (0 : ℝ) := fun _ ht ↦ ha.trans ht.1
  exact (eLpNorm_mono_measure u (Measure.restrict_mono hsub le_rfl)).trans_lt hbdd

end SignalNorms

section ContractiveISS

/-- Exponential class-`KL` comparison function `β(s, t) = exp (-η * t) * s`. -/
@[expose] noncomputable def classKLExp (η s t : ℝ) : ℝ :=
  Real.exp (-η * t) * s

/-- Definitional unfolding of `classKLExp`. -/
theorem classKLExp_def (η s t : ℝ) :
    classKLExp η s t = Real.exp (-η * t) * s := rfl

/-- Linear class-`K` comparison function `γ(s) = s / η`. -/
@[expose] noncomputable def classKLinear (η s : ℝ) : ℝ :=
  s / η

/-- Definitional unfolding of `classKLinear`. -/
theorem classKLinear_def (η s : ℝ) :
    classKLinear η s = s / η := rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma exp_mul_norm_le_of_fderiv_logNorm_le_Ioo {f : ℝ → E → E} {x u : ℝ → E}
    {η a b a' b' : ℝ}
    (haa' : a < a') (ha'b' : a' ≤ b') (hb'b : b' < b)
    (hf_diff : ∀ t ∈ Ico a b, Differentiable ℝ (f t))
    (hf_log : ∀ t ∈ Ico a b, ∀ z : E, (fderiv ℝ (f t) z).logNorm ≤ -η)
    (hf_zero : ∀ t ∈ Ico a b, f t 0 = 0)
    (hx_cont : ContinuousOn x (Icc a b))
    (hx_deriv : ∀ t ∈ Ico a b, HasDerivWithinAt x (f t (x t) + u t) (Ici t) t)
    (hu_cont : ContinuousOn u (Icc a b)) :
    Real.exp (η * b') * ‖x b'‖ ≤
      Real.exp (η * a') * ‖x a'‖ + ∫ s in a'..b', Real.exp (η * s) * ‖u s‖ := by
  let g : ℝ → ℝ := fun s ↦ Real.exp (η * s) * ‖u s‖
  have hg_cont : ContinuousOn g (Icc a b) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
      hu_cont.norm
  have hsub_ab : Icc a' b' ⊆ Icc a b := Icc_subset_Icc haa'.le hb'b.le
  let φ : ℝ → ℝ := fun s ↦ Real.exp (η * s) * ‖x s‖ - ∫ τ in a'..s, g τ
  have hφ_cont : ContinuousOn φ (Icc a' b') := by
    refine (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
      (hx_cont.mono hsub_ab).norm).sub ?_
    have hint : IntegrableOn g (uIcc a' b') volume := by
      rw [uIcc_of_le ha'b']
      exact (hg_cont.mono hsub_ab).integrableOn_Icc
    have hprim := intervalIntegral.continuousOn_primitive_interval hint
    rwa [uIcc_of_le ha'b'] at hprim
  have hφ_deriv : ∀ s ∈ Ico a' b', HasDerivWithinAt φ
      (η * Real.exp (η * s) * ‖x s‖ +
        Real.exp (η * s) * NormedSpace.normTangentPos (x s) (f s (x s) + u s) - g s)
      (Ici s) s := by
    intro s hs
    have hs_ioo : s ∈ Ioo a b := ⟨haa'.trans_le hs.1, hs.2.trans hb'b⟩
    have hexp_d : HasDerivWithinAt (fun r : ℝ ↦ Real.exp (η * r))
        (η * Real.exp (η * s)) (Ici s) s := by
      have h1 : HasDerivAt (fun r : ℝ ↦ Real.exp (η * r)) (Real.exp (η * s) * (η * 1)) s :=
        ((hasDerivAt_id s).const_mul η).exp
      exact h1.hasDerivWithinAt.congr_deriv (by ring)
    have hnorm_d : HasDerivWithinAt (fun r : ℝ ↦ ‖x r‖)
        (NormedSpace.normTangentPos (x s) (f s (x s) + u s)) (Ici s) s :=
      NormedSpace.hasDerivWithinAt_norm_of_hasDerivWithinAt
        (hx_deriv s ⟨haa'.le.trans hs.1, hs.2.trans hb'b⟩)
    have hcont_s : ContinuousAt g s := hg_cont.continuousAt (Icc_mem_nhds hs_ioo.1 hs_ioo.2)
    have hint_d : HasDerivWithinAt (fun r : ℝ ↦ ∫ τ in a'..r, g τ) (g s) (Ici s) s :=
      (intervalIntegral.integral_hasDerivAt_right
        ((hg_cont.mono (Icc_subset_Icc haa'.le (hs.2.trans hb'b).le)).intervalIntegrable_of_Icc
          hs.1)
        (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo
          (fun r hr ↦ hg_cont.continuousAt (Icc_mem_nhds hr.1 hr.2)) s hs_ioo)
        hcont_s).hasDerivWithinAt
    exact (hexp_d.mul hnorm_d).sub hint_d
  have hφ_nonpos : ∀ s ∈ Ico a' b',
      η * Real.exp (η * s) * ‖x s‖ +
        Real.exp (η * s) * NormedSpace.normTangentPos (x s) (f s (x s) + u s) - g s ≤
          -(0 : ℝ) * φ s := by
    intro s hs
    have hs_ico : s ∈ Ico a b := ⟨haa'.le.trans hs.1, hs.2.trans hb'b⟩
    simp only [neg_zero, zero_mul]
    have htan_f : NormedSpace.normTangentPos (x s) (f s (x s)) ≤ -η * ‖x s‖ := by
      have h := ODE.normTangentPos_sub_le_of_fderiv_logNorm_le convex_univ
        (fun z _ ↦ hf_diff s hs_ico z) (fun z _ ↦ hf_log s hs_ico z) (mem_univ (x s)) (mem_univ 0)
      simpa only [sub_zero, hf_zero s hs_ico] using h
    have htan_fu : NormedSpace.normTangentPos (x s) (f s (x s) + u s) ≤
        -η * ‖x s‖ + ‖u s‖ :=
      (NormedSpace.normTangentPos_add_le (x s) (f s (x s)) (u s)).trans
        (add_le_add htan_f (NormedSpace.normTangentPos_le_norm (x s) (u s)))
    have hexp_nn : 0 ≤ Real.exp (η * s) := Real.exp_nonneg _
    have hmul := mul_le_mul_of_nonneg_left htan_fu hexp_nn
    dsimp [g]
    linarith
  have hle := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0)
    hφ_cont hφ_deriv hφ_nonpos ⟨ha'b', le_rfl⟩
  simp only [φ, intervalIntegral.integral_same, sub_zero, zero_mul, neg_zero, Real.exp_zero,
    mul_one] at hle
  linarith

/-- Compact-interval exponential-weighted norm inequality for a contractive vector field with
continuous additive input `u` on `[a, b]`. -/
theorem exp_mul_norm_le_of_fderiv_logNorm_le_Icc {f : ℝ → E → E} {x u : ℝ → E} {η a b : ℝ}
    (hab : a ≤ b)
    (hf_diff : ∀ t ∈ Ico a b, Differentiable ℝ (f t))
    (hf_log : ∀ t ∈ Ico a b, ∀ z : E, (fderiv ℝ (f t) z).logNorm ≤ -η)
    (hf_zero : ∀ t ∈ Ico a b, f t 0 = 0)
    (hx_cont : ContinuousOn x (Icc a b))
    (hx_deriv : ∀ t ∈ Ico a b, HasDerivWithinAt x (f t (x t) + u t) (Ici t) t)
    (hu_cont : ContinuousOn u (Icc a b)) :
    Real.exp (η * b) * ‖x b‖ ≤
      Real.exp (η * a) * ‖x a‖ + ∫ s in a..b, Real.exp (η * s) * ‖u s‖ := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · let g : ℝ → ℝ := fun s ↦ Real.exp (η * s) * ‖u s‖
    have hg_cont : ContinuousOn g (Icc a b) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
        hu_cont.norm
    let m : ℝ := (a + b) / 2
    have ham : a < m := by dsimp [m]; linarith
    have hmb : m < b := by dsimp [m]; linarith
    have h_step1 : ∀ a' ∈ Ioo a m, Real.exp (η * m) * ‖x m‖ ≤
        Real.exp (η * a') * ‖x a'‖ + ∫ s in a'..m, g s := fun a' ha' ↦
      exp_mul_norm_le_of_fderiv_logNorm_le_Ioo ha'.1 ha'.2.le hmb
        hf_diff hf_log hf_zero hx_cont hx_deriv hu_cont
    have h_lhs1 : Tendsto (fun _ : ℝ ↦ Real.exp (η * m) * ‖x m‖) (𝓝[Ioo a m] a)
        (𝓝 (Real.exp (η * m) * ‖x m‖)) := tendsto_const_nhds
    have h_rhs1_a : Tendsto (fun a' : ℝ ↦ Real.exp (η * a') * ‖x a'‖) (𝓝[Ioo a m] a)
        (𝓝 (Real.exp (η * a) * ‖x a‖)) := by
      have hcont_at : ContinuousWithinAt (fun r : ℝ ↦ Real.exp (η * r) * ‖x r‖) (Icc a b) a :=
        (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
          hx_cont.norm) a ⟨le_rfl, hab⟩
      exact hcont_at.tendsto.mono_left
        (nhdsWithin_mono a fun r hr ↦ ⟨hr.1.le, hr.2.le.trans hmb.le⟩)
    have h_rhs1_int : Tendsto (fun a' : ℝ ↦ ∫ s in a'..m, g s) (𝓝[Ioo a m] a)
        (𝓝 (∫ s in a..m, g s)) := by
      have hint_am : IntegrableOn g (uIcc a m) volume := by
        rw [uIcc_of_le ham.le]
        exact (hg_cont.mono (Icc_subset_Icc_right hmb.le)).integrableOn_Icc
      have hprim := intervalIntegral.continuousOn_primitive_interval_left hint_am
      rw [uIcc_of_le ham.le] at hprim
      exact (hprim a ⟨le_rfl, ham.le⟩).tendsto.mono_left
        (nhdsWithin_mono a fun r hr ↦ ⟨hr.1.le, hr.2.le⟩)
    have hne1 : (𝓝[Ioo a m] a).NeBot := by
      rw [nhdsWithin_Ioo_eq_nhdsGT ham]
      infer_instance
    have h_half1 : Real.exp (η * m) * ‖x m‖ ≤ Real.exp (η * a) * ‖x a‖ + ∫ s in a..m, g s :=
      le_of_tendsto_of_tendsto h_lhs1 (h_rhs1_a.add h_rhs1_int)
        (eventually_nhdsWithin_of_forall h_step1)
    have h_step2 : ∀ b' ∈ Ioo m b, Real.exp (η * b') * ‖x b'‖ ≤
        Real.exp (η * m) * ‖x m‖ + ∫ s in m..b', g s := fun b' hb' ↦
      exp_mul_norm_le_of_fderiv_logNorm_le_Ioo ham hb'.1.le hb'.2
        hf_diff hf_log hf_zero hx_cont hx_deriv hu_cont
    have h_lhs2 : Tendsto (fun b' : ℝ ↦ Real.exp (η * b') * ‖x b'‖) (𝓝[Ioo m b] b)
        (𝓝 (Real.exp (η * b) * ‖x b‖)) := by
      have hcont_at : ContinuousWithinAt (fun r : ℝ ↦ Real.exp (η * r) * ‖x r‖) (Icc a b) b :=
        (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
          hx_cont.norm) b ⟨hab, le_rfl⟩
      exact hcont_at.tendsto.mono_left
        (nhdsWithin_mono b fun r hr ↦ ⟨ham.le.trans hr.1.le, hr.2.le⟩)
    have h_rhs2_int : Tendsto (fun b' : ℝ ↦ ∫ s in m..b', g s) (𝓝[Ioo m b] b)
        (𝓝 (∫ s in m..b, g s)) := by
      have hint_mb : IntegrableOn g (uIcc m b) volume := by
        rw [uIcc_of_le hmb.le]
        exact (hg_cont.mono (Icc_subset_Icc_left ham.le)).integrableOn_Icc
      have hprim := intervalIntegral.continuousOn_primitive_interval hint_mb
      rw [uIcc_of_le hmb.le] at hprim
      exact (hprim b ⟨hmb.le, le_rfl⟩).tendsto.mono_left
        (nhdsWithin_mono b fun r hr ↦ ⟨hr.1.le, hr.2.le⟩)
    have hne2 : (𝓝[Ioo m b] b).NeBot := by
      rw [nhdsWithin_Ioo_eq_nhdsLT hmb]
      infer_instance
    have h_half2 : Real.exp (η * b) * ‖x b‖ ≤ Real.exp (η * m) * ‖x m‖ + ∫ s in m..b, g s :=
      le_of_tendsto_of_tendsto h_lhs2 (tendsto_const_nhds.add h_rhs2_int)
        (eventually_nhdsWithin_of_forall h_step2)
    have hsplit : (∫ s in a..m, g s) + (∫ s in m..b, g s) = ∫ s in a..b, g s :=
      intervalIntegral.integral_add_adjacent_intervals
        ((hg_cont.mono (Icc_subset_Icc_right hmb.le)).intervalIntegrable_of_Icc ham.le)
        ((hg_cont.mono (Icc_subset_Icc_left ham.le)).intervalIntegrable_of_Icc hmb.le)
    linarith

/-- **Proposition 1 (, Eq. `\eqref{eq:isscon}`)** for continuous inputs on
`[0, t]`: for a contractive time-varying vector field `f` with `f s 0 = 0`, any continuous solution
of `x'(s) = f s (x s) + u s` satisfies
`‖x t‖ ≤ exp (-η * t) * ‖x 0‖ + ∫ s in 0..t, exp (-η * (t - s)) * ‖u s‖`. -/
theorem norm_le_exp_add_integral_of_fderiv_logNorm_le {f : ℝ → E → E} {x u : ℝ → E} {η t : ℝ}
    (ht : 0 ≤ t)
    (hf_diff : ∀ s ∈ Ico (0 : ℝ) t, Differentiable ℝ (f s))
    (hf_log : ∀ s ∈ Ico (0 : ℝ) t, ∀ z : E, (fderiv ℝ (f s) z).logNorm ≤ -η)
    (hf_zero : ∀ s ∈ Ico (0 : ℝ) t, f s 0 = 0)
    (hx_cont : ContinuousOn x (Icc 0 t))
    (hx_deriv : ∀ s ∈ Ico (0 : ℝ) t, HasDerivWithinAt x (f s (x s) + u s) (Ici s) s)
    (hu_cont : ContinuousOn u (Icc 0 t)) :
    ‖x t‖ ≤ Real.exp (-η * t) * ‖x 0‖ +
      ∫ s in (0 : ℝ)..t, Real.exp (-η * (t - s)) * ‖u s‖ := by
  have h := exp_mul_norm_le_of_fderiv_logNorm_le_Icc ht hf_diff hf_log hf_zero hx_cont hx_deriv
    hu_cont
  have hexp_pos : 0 < Real.exp (-η * t) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_left h hexp_pos.le
  have h1 : Real.exp (-η * t) * (Real.exp (η * t) * ‖x t‖) = ‖x t‖ := by
    rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
  have h2 : Real.exp (-η * t) * (Real.exp (η * 0) * ‖x 0‖) = Real.exp (-η * t) * ‖x 0‖ := by
    simp
  have h3 : Real.exp (-η * t) * (∫ s in (0 : ℝ)..t, Real.exp (η * s) * ‖u s‖) =
      ∫ s in (0 : ℝ)..t, Real.exp (-η * (t - s)) * ‖u s‖ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [← mul_assoc, ← Real.exp_add]
    congr 2; ring
  rw [h1, mul_add, h2, h3] at hmul
  exact hmul

private lemma norm_le_iss_sharp_Iab {f : ℝ → E → E} {x u : ℝ → E} {η M a b : ℝ}
    (hη : 0 < η) (hab : a ≤ b)
    (hf_diff : ∀ s ∈ Ico a b, Differentiable ℝ (f s))
    (hf_log : ∀ s ∈ Ico a b, ∀ z : E, (fderiv ℝ (f s) z).logNorm ≤ -η)
    (hf_zero : ∀ s ∈ Ico a b, f s 0 = 0)
    (hx_cont : ContinuousOn x (Icc a b))
    (hx_deriv : ∀ s ∈ Ico a b, HasDerivWithinAt x (f s (x s) + u s) (Ici s) s)
    (hu_bound : ∀ s ∈ Ico a b, ‖u s‖ ≤ M) :
    ‖x b‖ ≤ Real.exp (-η * (b - a)) * ‖x a‖ + ((1 - Real.exp (-η * (b - a))) / η) * M := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · have h_step : ∀ t' ∈ Ioo a b,
        ‖x t'‖ ≤ Real.exp (-η * (t' - a)) * ‖x a‖ + ((1 - Real.exp (-η * (t' - a))) / η) * M := by
      intro t' ht'
      have h := ODE.le_affine_exp_of_hasDerivWithinAt_le_Ico
        (V := fun s ↦ ‖x s‖)
        (V' := fun s ↦ NormedSpace.normTangentPos (x s) (f s (x s) + u s))
        (a := a) (T := b) (μ := η) (c := M) hη (hx_cont.norm.mono Ico_subset_Icc_self)
        (fun s hs ↦ NormedSpace.hasDerivWithinAt_norm_of_hasDerivWithinAt (hx_deriv s hs))
        (fun s hs ↦ by
          have htan_f : NormedSpace.normTangentPos (x s) (f s (x s)) ≤ -η * ‖x s‖ := by
            have h0 := ODE.normTangentPos_sub_le_of_fderiv_logNorm_le convex_univ
              (fun z _ ↦ hf_diff s hs z) (fun z _ ↦ hf_log s hs z) (mem_univ (x s)) (mem_univ 0)
            simpa only [sub_zero, hf_zero s hs] using h0
          have htan_fu := (NormedSpace.normTangentPos_add_le (x s) (f s (x s)) (u s)).trans
            (add_le_add htan_f (NormedSpace.normTangentPos_le_norm (x s) (u s)))
          linarith [hu_bound s hs]) ⟨ht'.1.le, ht'.2⟩
      simpa only [mul_comm ‖x a‖, mul_comm (M / η), div_mul_eq_mul_div, mul_div_assoc] using h
    have hne : (𝓝[Ioo a b] b).NeBot := by
      rw [nhdsWithin_Ioo_eq_nhdsLT hlt]
      infer_instance
    have hlhs : Tendsto (fun t' : ℝ ↦ ‖x t'‖) (𝓝[Ioo a b] b) (𝓝 ‖x b‖) :=
      (hx_cont.norm b ⟨hab, le_rfl⟩).tendsto.mono_left (nhdsWithin_mono b Ioo_subset_Icc_self)
    have hrhs_cont : Continuous fun t' : ℝ ↦
        Real.exp (-η * (t' - a)) * ‖x a‖ + ((1 - Real.exp (-η * (t' - a))) / η) * M := by
      fun_prop
    exact le_of_tendsto_of_tendsto hlhs
      (hrhs_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall h_step)

/-- **Remark 1** and **Proposition 1 (, Eq.
`\eqref{eq:iss}`)**: sharper bound with `((1 - exp (-η * t)) / η) * M` for any bounded input
`‖u s‖ ≤ M` on `[0, t]` (`0 < η`). -/
theorem norm_le_iss_sharp_of_fderiv_logNorm_le {f : ℝ → E → E} {x u : ℝ → E} {η M t : ℝ}
    (hη : 0 < η) (ht : 0 ≤ t)
    (hf_diff : ∀ s ∈ Ico (0 : ℝ) t, Differentiable ℝ (f s))
    (hf_log : ∀ s ∈ Ico (0 : ℝ) t, ∀ z : E, (fderiv ℝ (f s) z).logNorm ≤ -η)
    (hf_zero : ∀ s ∈ Ico (0 : ℝ) t, f s 0 = 0)
    (hx_cont : ContinuousOn x (Icc 0 t))
    (hx_deriv : ∀ s ∈ Ico (0 : ℝ) t, HasDerivWithinAt x (f s (x s) + u s) (Ici s) s)
    (hu_bound : ∀ s ∈ Ico (0 : ℝ) t, ‖u s‖ ≤ M) :
    ‖x t‖ ≤ Real.exp (-η * t) * ‖x 0‖ + ((1 - Real.exp (-η * t)) / η) * M := by
  simpa only [sub_zero] using
    norm_le_iss_sharp_Iab hη ht hf_diff hf_log hf_zero hx_cont hx_deriv hu_bound

/-- **Proposition 1 (, Eq. `\eqref{eq:iss}`)**: standard ISS bound
`‖x t‖ ≤ classKLExp η ‖x 0‖ t + classKLinear η M` for `0 < η` and `0 ≤ M`. -/
theorem norm_le_iss_of_fderiv_logNorm_le {f : ℝ → E → E} {x u : ℝ → E} {η M t : ℝ}
    (hη : 0 < η) (hM : 0 ≤ M) (ht : 0 ≤ t)
    (hf_diff : ∀ s ∈ Ico (0 : ℝ) t, Differentiable ℝ (f s))
    (hf_log : ∀ s ∈ Ico (0 : ℝ) t, ∀ z : E, (fderiv ℝ (f s) z).logNorm ≤ -η)
    (hf_zero : ∀ s ∈ Ico (0 : ℝ) t, f s 0 = 0)
    (hx_cont : ContinuousOn x (Icc 0 t))
    (hx_deriv : ∀ s ∈ Ico (0 : ℝ) t, HasDerivWithinAt x (f s (x s) + u s) (Ici s) s)
    (hu_bound : ∀ s ∈ Ico (0 : ℝ) t, ‖u s‖ ≤ M) :
    ‖x t‖ ≤ classKLExp η ‖x 0‖ t + classKLinear η M := by
  have h := norm_le_iss_sharp_of_fderiv_logNorm_le hη ht hf_diff hf_log hf_zero hx_cont hx_deriv
    hu_bound
  have hexp_le : 1 - Real.exp (-η * t) ≤ 1 := by linarith [Real.exp_nonneg (-η * t)]
  have hdiv : ((1 - Real.exp (-η * t)) / η) * M ≤ M / η := by
    calc ((1 - Real.exp (-η * t)) / η) * M
      _ ≤ (1 / η) * M := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hexp_le hη.le) hM
      _ = M / η := by ring
  rw [classKLExp_def, classKLinear_def]
  linarith

/-- Two-interval split ISS estimate (cf. `\eqref{eq:long}`): if `‖u s‖ ≤ M₁` on `[0, ρ]` and
`‖u s‖ ≤ M₂` on `[ρ, t]` (`0 ≤ ρ ≤ t`, `0 ≤ M₁`, `0 ≤ M₂`), then
`‖x t‖ ≤ exp (-η * t) * ‖x 0‖ + ρ * M₁ + M₂ / η`. -/
theorem norm_le_exp_add_split_integral_of_fderiv_logNorm_le {f : ℝ → E → E} {x u : ℝ → E}
    {η ρ M₁ M₂ t : ℝ} (hη : 0 < η) (hρ : 0 ≤ ρ) (hρt : ρ ≤ t) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hf_diff : ∀ s ∈ Ico (0 : ℝ) t, Differentiable ℝ (f s))
    (hf_log : ∀ s ∈ Ico (0 : ℝ) t, ∀ z : E, (fderiv ℝ (f s) z).logNorm ≤ -η)
    (hf_zero : ∀ s ∈ Ico (0 : ℝ) t, f s 0 = 0)
    (hx_cont : ContinuousOn x (Icc 0 t))
    (hx_deriv : ∀ s ∈ Ico (0 : ℝ) t, HasDerivWithinAt x (f s (x s) + u s) (Ici s) s)
    (hu_bound₁ : ∀ s ∈ Ico (0 : ℝ) ρ, ‖u s‖ ≤ M₁)
    (hu_bound₂ : ∀ s ∈ Ico ρ t, ‖u s‖ ≤ M₂) :
    ‖x t‖ ≤ Real.exp (-η * t) * ‖x 0‖ + ρ * M₁ + M₂ / η := by
  have h_part1 : ‖x ρ‖ ≤ Real.exp (-η * ρ) * ‖x 0‖ + ((1 - Real.exp (-η * ρ)) / η) * M₁ :=
    norm_le_iss_sharp_of_fderiv_logNorm_le hη hρ
      (fun s hs ↦ hf_diff s ⟨hs.1, hs.2.trans_le hρt⟩)
      (fun s hs ↦ hf_log s ⟨hs.1, hs.2.trans_le hρt⟩)
      (fun s hs ↦ hf_zero s ⟨hs.1, hs.2.trans_le hρt⟩)
      (hx_cont.mono (Icc_subset_Icc_right hρt))
      (fun s hs ↦ hx_deriv s ⟨hs.1, hs.2.trans_le hρt⟩)
      hu_bound₁
  have h1_minus_exp : 1 - Real.exp (-η * ρ) ≤ η * ρ := by
    have h := Real.add_one_le_exp (-η * ρ)
    linarith
  have h_term1 : ((1 - Real.exp (-η * ρ)) / η) * M₁ ≤ ρ * M₁ := by
    calc ((1 - Real.exp (-η * ρ)) / η) * M₁
      _ ≤ ((η * ρ) / η) * M₁ :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h1_minus_exp hη.le) hM₁
      _ = ρ * M₁ := by field_simp [hη.ne']
  have h_part2 := norm_le_iss_sharp_Iab hη hρt
    (fun s hs ↦ hf_diff s ⟨hρ.trans hs.1, hs.2⟩)
    (fun s hs ↦ hf_log s ⟨hρ.trans hs.1, hs.2⟩)
    (fun s hs ↦ hf_zero s ⟨hρ.trans hs.1, hs.2⟩)
    (hx_cont.mono (Icc_subset_Icc_left hρ))
    (fun s hs ↦ hx_deriv s ⟨hρ.trans hs.1, hs.2⟩)
    hu_bound₂
  have hexp_le1 : Real.exp (-η * (t - ρ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have h_exp_combine : Real.exp (-η * (t - ρ)) * (Real.exp (-η * ρ) * ‖x 0‖ + ρ * M₁) ≤
      Real.exp (-η * t) * ‖x 0‖ + ρ * M₁ := by
    rw [mul_add, ← mul_assoc, ← Real.exp_add]
    have hsum : -η * (t - ρ) + -η * ρ = -η * t := by ring
    rw [hsum]
    linarith [mul_le_of_le_one_left (mul_nonneg hρ hM₁) hexp_le1]
  have h_term2 : ((1 - Real.exp (-η * (t - ρ))) / η) * M₂ ≤ M₂ / η := by
    have hle : 1 - Real.exp (-η * (t - ρ)) ≤ 1 := by
      linarith [Real.exp_nonneg (-η * (t - ρ))]
    calc ((1 - Real.exp (-η * (t - ρ))) / η) * M₂
      _ ≤ (1 / η) * M₂ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hle hη.le) hM₂
      _ = M₂ / η := by ring
  calc ‖x t‖
    _ ≤ Real.exp (-η * (t - ρ)) * ‖x ρ‖ + ((1 - Real.exp (-η * (t - ρ))) / η) * M₂ := h_part2
    _ ≤ Real.exp (-η * (t - ρ)) * (Real.exp (-η * ρ) * ‖x 0‖ + ρ * M₁) +
          ((1 - Real.exp (-η * (t - ρ))) / η) * M₂ := by
        gcongr
        linarith
    _ ≤ Real.exp (-η * t) * ‖x 0‖ + ρ * M₁ + M₂ / η := by
        linarith

section CaratheodoryISS

variable [CompleteSpace E]

private lemma norm_le_iss_sharp_Iab_of_eq_add_intervalIntegral {f : ℝ → E → E} {x u : ℝ → E}
    {η M a b : ℝ} (hη : 0 < η) (hab : a ≤ b)
    (hf_diff : ∀ s ∈ Icc a b, Differentiable ℝ (f s))
    (hf_log : ∀ s ∈ Icc a b, ∀ z : E, (fderiv ℝ (f s) z).logNorm ≤ -η)
    (hf_zero : ∀ s ∈ Icc a b, f s 0 = 0)
    (hx_int : IntegrableOn (fun s ↦ f s (x s) + u s) (Icc a b))
    (hx_sol : ∀ s ∈ Icc a b, x s = x a + ∫ τ in a..s, (f τ (x τ) + u τ))
    (hu_bound : ∀ᵐ s ∂volume.restrict (Icc a b), ‖u s‖ ≤ M) :
    ‖x b‖ ≤ Real.exp (-η * (b - a)) * ‖x a‖ + ((1 - Real.exp (-η * (b - a))) / η) * M := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · have hx_ac_ae :=
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        hab hx_int).mpr hx_sol
    have hx_ac : AbsolutelyContinuousOnInterval x a b := hx_ac_ae.1
    have hx_ae : ∀ᵐ s ∂volume.restrict (Icc a b), HasDerivAt x (f s (x s) + u s) s :=
      hx_ac_ae.2
    have hnorm_lip : LipschitzWith 1 (norm : E → ℝ) :=
      LipschitzWith.of_dist_le_mul fun u v ↦ by
        simpa only [NNReal.coe_one, one_mul, Real.dist_eq, Real.norm_eq_abs, dist_eq_norm] using
          abs_norm_sub_norm_le u v
    have hnorm_ac : AbsolutelyContinuousOnInterval (fun s ↦ ‖x s‖) a b :=
      hnorm_lip.comp_absolutelyContinuousOnInterval hx_ac
    have hexp_ac : AbsolutelyContinuousOnInterval (fun s ↦ Real.exp (η * s)) a b :=
      (LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval).comp_of_contDiffAt
        fun _ _ ↦ (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffAt
    let V : ℝ → ℝ := fun s ↦ Real.exp (η * s) * ‖x s‖
    have hV_ac : AbsolutelyContinuousOnInterval V a b := hexp_ac.mul hnorm_ac
    have hV_deriv : ∀ᵐ s ∂volume.restrict (Icc a b), deriv V s ≤ Real.exp (η * s) * M := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hx_ae,
        hnorm_ac.ae_differentiableAt, (ae_restrict_iff' measurableSet_Icc).mp hu_bound]
        with s hs_dx hs_dn hs_u hs_Icc
      have hs_dx' : HasDerivAt x (f s (x s) + u s) s := hs_dx hs_Icc
      have hs_dn' : DifferentiableAt ℝ (fun r ↦ ‖x r‖) s := hs_dn (uIcc_of_le hab ▸ hs_Icc)
      have hs_u' : ‖u s‖ ≤ M := hs_u hs_Icc
      have hexp_d : HasDerivAt (fun r : ℝ ↦ Real.exp (η * r)) (η * Real.exp (η * s)) s :=
        (((hasDerivAt_id' s).const_mul η).exp).congr_deriv (by ring)
      have hV_d : HasDerivAt V
          (η * Real.exp (η * s) * ‖x s‖ + Real.exp (η * s) * deriv (fun r ↦ ‖x r‖) s) s :=
        hexp_d.mul hs_dn'.hasDerivAt
      rw [hV_d.deriv]
      have htan_f : NormedSpace.normTangentPos (x s) (f s (x s)) ≤ -η * ‖x s‖ := by
        have h := ODE.normTangentPos_sub_le_of_fderiv_logNorm_le convex_univ
          (fun z _ ↦ hf_diff s hs_Icc z) (fun z _ ↦ hf_log s hs_Icc z)
          (mem_univ (x s)) (mem_univ 0)
        simpa only [sub_zero, hf_zero s hs_Icc] using h
      have htan_fu : NormedSpace.normTangentPos (x s) (f s (x s) + u s) ≤
          -η * ‖x s‖ + ‖u s‖ :=
        (NormedSpace.normTangentPos_add_le (x s) (f s (x s)) (u s)).trans
          (add_le_add htan_f (NormedSpace.normTangentPos_le_norm (x s) (u s)))
      have hdn_le : deriv (fun r ↦ ‖x r‖) s ≤ -η * ‖x s‖ + M :=
        (ODE.deriv_norm_comp_bounds hs_dx' hs_dn').2.trans (htan_fu.trans (by linarith))
      have hexp_nn : 0 ≤ Real.exp (η * s) := Real.exp_nonneg _
      nlinarith [mul_le_mul_of_nonneg_left hdn_le hexp_nn]
    have hint_le : V b - V a ≤ ∫ s in a..b, Real.exp (η * s) * M := by
      rw [← hV_ac.integral_deriv_eq_sub]
      exact intervalIntegral.integral_mono_ae_restrict hab hV_ac.intervalIntegrable_deriv
        (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          continuous_const).intervalIntegrable a b) hV_deriv
    have hint_exp : (∫ s in a..b, Real.exp (η * s)) =
        (Real.exp (η * b) - Real.exp (η * a)) / η := by
      have hderiv : ∀ s ∈ uIcc a b,
          HasDerivAt (fun r : ℝ ↦ Real.exp (η * r) / η) (Real.exp (η * s)) s := fun s _ ↦ by
        have h1 : HasDerivAt (fun r : ℝ ↦ Real.exp (η * r)) (Real.exp (η * s) * (η * 1)) s :=
          ((hasDerivAt_id' s).const_mul η).exp
        exact (h1.div_const η).congr_deriv (by field_simp [hη.ne'])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable a b)]
      ring
    have hV_le : Real.exp (η * b) * ‖x b‖ ≤
        Real.exp (η * a) * ‖x a‖ + ((Real.exp (η * b) - Real.exp (η * a)) / η) * M := by
      have h1 : (∫ s in a..b, Real.exp (η * s) * M) =
          ((Real.exp (η * b) - Real.exp (η * a)) / η) * M := by
        rw [intervalIntegral.integral_mul_const, hint_exp]
      dsimp [V] at hint_le
      linarith
    have hmul := mul_le_mul_of_nonneg_left hV_le (Real.exp_pos (-η * b)).le
    have h_lhs : Real.exp (-η * b) * (Real.exp (η * b) * ‖x b‖) = ‖x b‖ := by
      rw [← mul_assoc, ← Real.exp_add, show -η * b + η * b = 0 by ring, Real.exp_zero, one_mul]
    have h_rhs1 : Real.exp (-η * b) * (Real.exp (η * a) * ‖x a‖) =
        Real.exp (-η * (b - a)) * ‖x a‖ := by
      rw [← mul_assoc, ← Real.exp_add]
      congr 2; ring
    have h_rhs2 : Real.exp (-η * b) * (((Real.exp (η * b) - Real.exp (η * a)) / η) * M) =
        ((1 - Real.exp (-η * (b - a))) / η) * M := by
      have hexp_bb : Real.exp (-η * b) * Real.exp (η * b) = 1 := by
        rw [← Real.exp_add, show -η * b + η * b = 0 by ring, Real.exp_zero]
      have hexp_ba : Real.exp (-η * b) * Real.exp (η * a) = Real.exp (-η * (b - a)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc Real.exp (-η * b) * (((Real.exp (η * b) - Real.exp (η * a)) / η) * M)
        _ = ((Real.exp (-η * b) * Real.exp (η * b) -
              Real.exp (-η * b) * Real.exp (η * a)) / η) * M := by ring
        _ = ((1 - Real.exp (-η * (b - a))) / η) * M := by rw [hexp_bb, hexp_ba]
    rw [h_lhs, mul_add, h_rhs1, h_rhs2] at hmul
    exact hmul

/-- Sharper Carathéodory `L^∞` ISS bound with `((1 - exp (-η * t)) / η) * M` for an integral
solution `x s = x 0 + ∫ τ in 0..s, (f τ (x τ) + u τ)` on `[0, t]` (`0 < η`, `0 ≤ t`) with
`‖u s‖ ≤ M` a.e. on `[0, t]`. -/
theorem norm_le_iss_sharp_of_eq_add_intervalIntegral {f : ℝ → E → E} {x u : ℝ → E} {η M t : ℝ}
    (hη : 0 < η) (ht : 0 ≤ t)
    (hf_diff : ∀ s ∈ Icc (0 : ℝ) t, Differentiable ℝ (f s))
    (hf_log : ∀ s ∈ Icc (0 : ℝ) t, ∀ z : E, (fderiv ℝ (f s) z).logNorm ≤ -η)
    (hf_zero : ∀ s ∈ Icc (0 : ℝ) t, f s 0 = 0)
    (hx_int : IntegrableOn (fun s ↦ f s (x s) + u s) (Icc 0 t))
    (hx_sol : ∀ s ∈ Icc (0 : ℝ) t, x s = x 0 + ∫ τ in (0 : ℝ)..s, (f τ (x τ) + u τ))
    (hu_bound : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) t), ‖u s‖ ≤ M) :
    ‖x t‖ ≤ Real.exp (-η * t) * ‖x 0‖ + ((1 - Real.exp (-η * t)) / η) * M := by
  simpa only [sub_zero] using norm_le_iss_sharp_Iab_of_eq_add_intervalIntegral hη ht
    hf_diff hf_log hf_zero hx_int hx_sol hu_bound

/-- Standard Carathéodory `L^∞` ISS bound
`‖x t‖ ≤ classKLExp η ‖x 0‖ t + classKLinear η M` for `0 < η`, `0 ≤ M`, `0 ≤ t`. -/
theorem norm_le_iss_of_eq_add_intervalIntegral {f : ℝ → E → E} {x u : ℝ → E} {η M t : ℝ}
    (hη : 0 < η) (hM : 0 ≤ M) (ht : 0 ≤ t)
    (hf_diff : ∀ s ∈ Icc (0 : ℝ) t, Differentiable ℝ (f s))
    (hf_log : ∀ s ∈ Icc (0 : ℝ) t, ∀ z : E, (fderiv ℝ (f s) z).logNorm ≤ -η)
    (hf_zero : ∀ s ∈ Icc (0 : ℝ) t, f s 0 = 0)
    (hx_int : IntegrableOn (fun s ↦ f s (x s) + u s) (Icc 0 t))
    (hx_sol : ∀ s ∈ Icc (0 : ℝ) t, x s = x 0 + ∫ τ in (0 : ℝ)..s, (f τ (x τ) + u τ))
    (hu_bound : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) t), ‖u s‖ ≤ M) :
    ‖x t‖ ≤ classKLExp η ‖x 0‖ t + classKLinear η M := by
  have h := norm_le_iss_sharp_of_eq_add_intervalIntegral hη ht hf_diff hf_log hf_zero
    hx_int hx_sol hu_bound
  have hexp_le : 1 - Real.exp (-η * t) ≤ 1 := by linarith [Real.exp_nonneg (-η * t)]
  have hdiv : ((1 - Real.exp (-η * t)) / η) * M ≤ M / η := by
    calc ((1 - Real.exp (-η * t)) / η) * M
      _ ≤ (1 / η) * M := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hexp_le hη.le) hM
      _ = M / η := by ring
  rw [classKLExp_def, classKLinear_def]
  linarith

/-- Two-interval split Carathéodory `L^∞` ISS estimate: if `‖u s‖ ≤ M₁` a.e. on `[0, ρ]` and
`‖u s‖ ≤ M₂` a.e. on `[ρ, t]` (`0 ≤ ρ ≤ t`, `0 ≤ M₁`, `0 ≤ M₂`), then
`‖x t‖ ≤ exp (-η * t) * ‖x 0‖ + ρ * M₁ + M₂ / η`. -/
theorem norm_le_exp_add_split_integral_of_eq_add_intervalIntegral {f : ℝ → E → E} {x u : ℝ → E}
    {η ρ M₁ M₂ t : ℝ} (hη : 0 < η) (hρ : 0 ≤ ρ) (hρt : ρ ≤ t) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hf_diff : ∀ s ∈ Icc (0 : ℝ) t, Differentiable ℝ (f s))
    (hf_log : ∀ s ∈ Icc (0 : ℝ) t, ∀ z : E, (fderiv ℝ (f s) z).logNorm ≤ -η)
    (hf_zero : ∀ s ∈ Icc (0 : ℝ) t, f s 0 = 0)
    (hx_int : IntegrableOn (fun s ↦ f s (x s) + u s) (Icc 0 t))
    (hx_sol : ∀ s ∈ Icc (0 : ℝ) t, x s = x 0 + ∫ τ in (0 : ℝ)..s, (f τ (x τ) + u τ))
    (hu_bound₁ : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) ρ), ‖u s‖ ≤ M₁)
    (hu_bound₂ : ∀ᵐ s ∂volume.restrict (Icc ρ t), ‖u s‖ ≤ M₂) :
    ‖x t‖ ≤ Real.exp (-η * t) * ‖x 0‖ + ρ * M₁ + M₂ / η := by
  have hsub₁ : Icc (0 : ℝ) ρ ⊆ Icc 0 t := Icc_subset_Icc_right hρt
  have hsub₂ : Icc ρ t ⊆ Icc (0 : ℝ) t := Icc_subset_Icc_left hρ
  have h_part1 : ‖x ρ‖ ≤ Real.exp (-η * ρ) * ‖x 0‖ + ((1 - Real.exp (-η * ρ)) / η) * M₁ :=
    norm_le_iss_sharp_of_eq_add_intervalIntegral hη hρ
      (fun s hs ↦ hf_diff s (hsub₁ hs))
      (fun s hs ↦ hf_log s (hsub₁ hs))
      (fun s hs ↦ hf_zero s (hsub₁ hs))
      (hx_int.mono_set hsub₁)
      (fun s hs ↦ hx_sol s (hsub₁ hs))
      hu_bound₁
  have h1_minus_exp : 1 - Real.exp (-η * ρ) ≤ η * ρ := by
    have h := Real.add_one_le_exp (-η * ρ)
    linarith
  have h_term1 : ((1 - Real.exp (-η * ρ)) / η) * M₁ ≤ ρ * M₁ := by
    calc ((1 - Real.exp (-η * ρ)) / η) * M₁
      _ ≤ ((η * ρ) / η) * M₁ :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h1_minus_exp hη.le) hM₁
      _ = ρ * M₁ := by field_simp [hη.ne']
  have hx_sol_split : ∀ s ∈ Icc ρ t,
      x s = x ρ + ∫ τ in ρ..s, (f τ (x τ) + u τ) := by
    intro s hs
    have h_int₁ : IntervalIntegrable (fun τ ↦ f τ (x τ) + u τ) volume 0 ρ :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hρ).mpr (hx_int.mono_set hsub₁)
    have h_int₂ : IntervalIntegrable (fun τ ↦ f τ (x τ) + u τ) volume ρ s :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
        (hx_int.mono_set (Icc_subset_Icc (hρ.trans le_rfl) hs.2))
    have hadj := intervalIntegral.integral_add_adjacent_intervals h_int₁ h_int₂
    rw [hx_sol s (hsub₂ hs), hx_sol ρ ⟨hρ, hρt⟩, ← hadj]
    abel
  have h_part2 := norm_le_iss_sharp_Iab_of_eq_add_intervalIntegral hη hρt
    (fun s hs ↦ hf_diff s (hsub₂ hs))
    (fun s hs ↦ hf_log s (hsub₂ hs))
    (fun s hs ↦ hf_zero s (hsub₂ hs))
    (hx_int.mono_set hsub₂)
    hx_sol_split
    hu_bound₂
  have hexp_le1 : Real.exp (-η * (t - ρ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have h_exp_combine : Real.exp (-η * (t - ρ)) * (Real.exp (-η * ρ) * ‖x 0‖ + ρ * M₁) ≤
      Real.exp (-η * t) * ‖x 0‖ + ρ * M₁ := by
    rw [mul_add, ← mul_assoc, ← Real.exp_add]
    have hsum : -η * (t - ρ) + -η * ρ = -η * t := by ring
    rw [hsum]
    linarith [mul_le_of_le_one_left (mul_nonneg hρ hM₁) hexp_le1]
  have h_term2 : ((1 - Real.exp (-η * (t - ρ))) / η) * M₂ ≤ M₂ / η := by
    have hle : 1 - Real.exp (-η * (t - ρ)) ≤ 1 := by
      linarith [Real.exp_nonneg (-η * (t - ρ))]
    calc ((1 - Real.exp (-η * (t - ρ))) / η) * M₂
      _ ≤ (1 / η) * M₂ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hle hη.le) hM₂
      _ = M₂ / η := by ring
  calc ‖x t‖
    _ ≤ Real.exp (-η * (t - ρ)) * ‖x ρ‖ + ((1 - Real.exp (-η * (t - ρ))) / η) * M₂ := h_part2
    _ ≤ Real.exp (-η * (t - ρ)) * (Real.exp (-η * ρ) * ‖x 0‖ + ρ * M₁) +
          ((1 - Real.exp (-η * (t - ρ))) / η) * M₂ := by
        gcongr
        linarith
    _ ≤ Real.exp (-η * t) * ‖x 0‖ + ρ * M₁ + M₂ / η := by
        linarith

end CaratheodoryISS

end ContractiveISS

end Papers.arxiv_2212_07927
