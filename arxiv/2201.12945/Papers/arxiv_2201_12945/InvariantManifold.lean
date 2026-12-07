/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weijie Lu, Manuel Pinto, Y-H Xia, "Higher
   regularity of homeomorphisms in the Hartman-Grobman theorem and a conjecture on its
   sharpness", arXiv:2201.12945, https://arxiv.org/abs/2201.12945. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_12945.Defs

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Invariant Manifolds, Half-Line Variation of Constants, and Manifold Regularity

Half-line variation-of-constants characterizations on `[t₀, ∞)` and `(-∞, t₀]`, existence,
uniqueness, and exponential decay along stable and unstable invariant manifolds via Banach
contraction and dichotomic integral inequalities, the planar diagonal specialization, and
Lipschitz continuity of the canonical linearization `H` along the invariant manifolds for Weijie
Lu, Manuel Pinto, and Y-H Xia, *"Higher regularity of homeomorphisms in the Hartman-Grobman
theorem and a conjecture on its sharpness"* (`arXiv:2201.12945`).

## Main declarations

* `Papers.arxiv_2201_12945.norm_prop_proj_op_le`,
  `Papers.arxiv_2201_12945.proj_mul_prop_proj_eq`: propagator-projection operator bounds and
  invariant projection identities used for half-line and manifold estimates.
* `Papers.arxiv_2201_12945.lemma_3_9_forward`,
  `Papers.arxiv_2201_12945.lemma_3_9_backward`: forward and backward half-line
  variation-of-constants characterizations (Lemma 3.8).
* `Papers.arxiv_2201_12945.lemma_3_10_stable_manifold`,
  `Papers.arxiv_2201_12945.lemma_3_10_stable_decay`,
  `Papers.arxiv_2201_12945.lemma_3_10_unstable_manifold`,
  `Papers.arxiv_2201_12945.lemma_3_10_unstable_decay`: existence, uniqueness, and exponential
  decay along the stable manifold `[t₀, ∞)` and unstable manifold `(-∞, t₀]` (Lemma 3.9).

## Source correspondence

* Source: `main.tex` (`arXiv:2201.12945v1`).
* Lemma 3.8 (half-line variation-of-constants): `lemma_3_9_forward`, `lemma_3_9_backward`.
* Lemma 3.9 (invariant manifolds and exponential decay): `lemma_3_10_stable_manifold`,
  `lemma_3_10_stable_decay`, `lemma_3_10_unstable_manifold`, `lemma_3_10_unstable_decay`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction Matrix.Norms.Operator Topology ENNReal NNReal

namespace Papers.arxiv_2201_12945

section HalfLineVariation

private lemma prop_comm_conj_left {n : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hA : Continuous A) (Q : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hQ : ∀ u v : ℝ, TauCeti.linearPropagator A u v * Q v = Q u * TauCeti.linearPropagator A u v)
    (t s : ℝ) :
    TauCeti.linearPropagator A t s * Q s =
      TauCeti.linearPropagator A t 0 * (Q 0 * TauCeti.linearPropagator A 0 s) := by
  rw [← TauCeti.linearPropagator_mul_linearPropagator hA t 0 s, mul_assoc, hQ 0 s]

private lemma continuous_prop_op {n : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hA : Continuous A) (Q : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hQ : ∀ u v : ℝ, TauCeti.linearPropagator A u v * Q v = Q u * TauCeti.linearPropagator A u v)
    (t : ℝ) :
    Continuous fun s : ℝ ↦ TauCeti.linearPropagator A t s * Q s := by
  have h1 : Continuous fun s : ℝ ↦
      TauCeti.linearPropagator A t 0 * (Q 0 * TauCeti.linearPropagator A 0 s) :=
    Continuous.mul continuous_const (Continuous.mul continuous_const
      ((TauCeti.continuous_linearPropagator hA).comp (continuous_const.prodMk continuous_id)))
  simpa only [prop_comm_conj_left hA Q hQ t] using h1

private lemma hasDerivAt_prop_proj_apply {n : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {g x : ℝ → EuclideanSpace ℝ (Fin n)} (hA : Continuous A)
    (Q : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hQ : ∀ u v : ℝ, TauCeti.linearPropagator A u v * Q v = Q u * TauCeti.linearPropagator A u v)
    {s : ℝ} (hx : HasDerivAt x (A s (x s) + g s) s) (t : ℝ) :
    HasDerivAt (fun σ ↦ (TauCeti.linearPropagator A t σ * Q σ) (x σ))
      ((TauCeti.linearPropagator A t s * Q s) (g s)) s := by
  have hrew : (fun σ ↦ (TauCeti.linearPropagator A t σ * Q σ) (x σ)) =
      fun σ ↦ (TauCeti.linearPropagator A t 0 * Q 0) (TauCeti.linearPropagator A 0 σ (x σ)) := by
    funext σ; rw [prop_comm_conj_left hA Q hQ t σ]; rfl
  rw [hrew]
  have hd_u := (TauCeti.hasDerivAt_linearPropagator_right hA 0 s).clm_apply hx
  refine ((TauCeti.linearPropagator A t 0 * Q 0).hasFDerivAt.comp_hasDerivAt s hd_u).congr_deriv ?_
  have hmid : (-(TauCeti.linearPropagator A 0 s * A s)) (x s) +
      TauCeti.linearPropagator A 0 s (A s (x s) + g s) =
      TauCeti.linearPropagator A 0 s (g s) := by
    rw [neg_apply, mul_apply_eq_comp, map_add]; abel
  change (TauCeti.linearPropagator A t 0 * Q 0) _ = _
  rw [hmid]
  change (TauCeti.linearPropagator A t 0 * (Q 0 * TauCeti.linearPropagator A 0 s)) (g s) = _
  rw [← hQ 0 s, ← mul_assoc, TauCeti.linearPropagator_mul_linearPropagator hA t 0 s]

/-- Forward operator norm bound for `linearPropagator A t s * P s`. -/
lemma norm_prop_proj_op_le {n : ℕ}
    {A P : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} {K α : ℝ}
    (hD : ODE.HasUniformExpDichotomy A P K α) {t s : ℝ} (hst : s ≤ t) :
    ‖TauCeti.linearPropagator A t s * P s‖ ≤ K * Real.exp (-α * |t - s|) := by
  simpa only [zero_mul, add_zero, abs_of_nonneg (sub_nonneg.mpr hst)] using hD.bound_forward hst

/-- Backward operator norm bound for `linearPropagator A t s * (1 - P s)`. -/
lemma norm_prop_one_sub_op_le {n : ℕ}
    {A P : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} {K α : ℝ}
    (hD : ODE.HasUniformExpDichotomy A P K α) {t s : ℝ} (hts : t ≤ s) :
    ‖TauCeti.linearPropagator A t s * (1 - P s)‖ ≤ K * Real.exp (-α * |t - s|) := by
  have h1 : α * (t - s) + 0 * |s| = -α * |t - s| := by
    rw [zero_mul, add_zero, abs_of_nonpos (sub_nonpos.mpr hts)]; ring
  simpa only [h1] using hD.bound_backward hts

private lemma integrableOn_clm_exp {n : ℕ}
    {L : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {g : ℝ → EuclideanSpace ℝ (Fin n)} {μ : ℝ → ℝ} {K α t : ℝ} {S : Set ℝ}
    (hS : MeasurableSet S) (hK : 0 ≤ K) (hcont : Continuous fun s ↦ L s (g s))
    (hL : ∀ s ∈ S, ‖L s‖ ≤ K * Real.exp (-α * |t - s|)) (hg_le : ∀ s : ℝ, ‖g s‖ ≤ μ s)
    (hμ_int : Integrable (fun s : ℝ ↦ Real.exp (-α * |t - s|) * μ s)) :
    IntegrableOn (fun s : ℝ ↦ L s (g s)) S := by
  refine (hμ_int.const_mul K).integrableOn.mono' hcont.aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem hS] with s hs
  exact ((L s).le_opNorm _).trans
    ((mul_le_mul (hL s hs) (hg_le s) (norm_nonneg _)
      (mul_nonneg hK (Real.exp_nonneg _))).trans_eq (mul_assoc _ _ _))

/-- Integrability of `(linearPropagator A t s * (1 - P s)) (g s)` on `(t, ∞)`. -/
lemma integrableOn_prop_one_sub_Ioi {n : ℕ}
    {A P : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {g : ℝ → EuclideanSpace ℝ (Fin n)} {μ : ℝ → ℝ} {K α : ℝ}
    (hA : Continuous A) (hD : ODE.HasUniformExpDichotomy A P K α)
    (hg : Continuous g) (hg_le : ∀ s : ℝ, ‖g s‖ ≤ μ s) (t : ℝ)
    (hμ_int : Integrable (fun s : ℝ ↦ Real.exp (-α * |t - s|) * μ s)) :
    IntegrableOn (fun s : ℝ ↦ (TauCeti.linearPropagator A t s * (1 - P s)) (g s)) (Ioi t) :=
  integrableOn_clm_exp measurableSet_Ioi hD.K_pos.le
    ((continuous_prop_op hA (fun u ↦ 1 - P u) hD.commute_one_sub_propagator t).clm_apply hg)
    (fun _ hs ↦ norm_prop_one_sub_op_le hD (le_of_lt hs)) hg_le hμ_int

/-- Integrability of `(linearPropagator A t s * P s) (g s)` on `(-∞, t]`. -/
lemma integrableOn_prop_proj_Iic {n : ℕ}
    {A P : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {g : ℝ → EuclideanSpace ℝ (Fin n)} {μ : ℝ → ℝ} {K α : ℝ}
    (hA : Continuous A) (hD : ODE.HasUniformExpDichotomy A P K α)
    (hg : Continuous g) (hg_le : ∀ s : ℝ, ‖g s‖ ≤ μ s) (t : ℝ)
    (hμ_int : Integrable (fun s : ℝ ↦ Real.exp (-α * |t - s|) * μ s)) :
    IntegrableOn (fun s : ℝ ↦ (TauCeti.linearPropagator A t s * P s) (g s)) (Iic t) :=
  integrableOn_clm_exp measurableSet_Iic hD.K_pos.le
    ((continuous_prop_op hA P hD.commute_propagator t).clm_apply hg)
    (fun _ hs ↦ norm_prop_proj_op_le hD hs) hg_le hμ_int

private lemma norm_setIntegral_clm_exp_le {n : ℕ}
    {L : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {φ : ℝ → EuclideanSpace ℝ (Fin n)} {b : ℝ → ℝ} {K α t : ℝ} {S : Set ℝ}
    (hS : MeasurableSet S) (hK : 0 ≤ K) (hint : IntegrableOn (fun s ↦ L s (φ s)) S)
    (hL : ∀ s ∈ S, ‖L s‖ ≤ K * Real.exp (-α * |t - s|)) (hφ_b : ∀ s ∈ S, ‖φ s‖ ≤ b s)
    (hb_int : IntegrableOn (fun s : ℝ ↦ K * (Real.exp (-α * |t - s|) * b s)) S) :
    ‖∫ s in S, L s (φ s)‖ ≤ ∫ s in S, K * (Real.exp (-α * |t - s|) * b s) := by
  refine (norm_integral_le_integral_norm _).trans
    (setIntegral_mono_ae_restrict hint.norm hb_int (ae_restrict_of_forall_mem hS fun s hs ↦ ?_))
  exact ((L s).le_opNorm _).trans
    ((mul_le_mul (hL s hs) (hφ_b s hs) (norm_nonneg _)
      (mul_nonneg hK (Real.exp_nonneg _))).trans_eq (mul_assoc _ _ _))

private lemma integral_prop_proj_sub_of_hasDerivAt {n : ℕ}
    {A Q : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {x g : ℝ → EuclideanSpace ℝ (Fin n)} (hA : Continuous A)
    (hQ : ∀ u v, TauCeti.linearPropagator A u v * Q v = Q u * TauCeti.linearPropagator A u v)
    (hg_cont : Continuous g) (t : ℝ) {a b : ℝ} (hab : a ≤ b)
    (hx_cont : ContinuousOn x (Icc a b))
    (hx_deriv : ∀ s ∈ Ioo a b, HasDerivAt x (A s (x s) + g s) s) :
    (∫ s in a..b, (TauCeti.linearPropagator A t s * Q s) (g s)) =
      (TauCeti.linearPropagator A t b * Q b) (x b) -
        (TauCeti.linearPropagator A t a * Q a) (x a) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    ((continuous_prop_op hA Q hQ t).continuousOn.clm_apply hx_cont)
    (fun s hs ↦ hasDerivAt_prop_proj_apply hA Q hQ (hx_deriv s hs) t)
    (((continuous_prop_op hA Q hQ t).clm_apply hg_cont).intervalIntegrable a b)

/-- **Forward half-line variation-of-constants characterization on `[t₀, ∞)`** (Lemma 3.8(1)):
under `IsGlobalPerturbation A P f r μ K α θ M_μ`, a curve `x : ℝ → EuclideanSpace ℝ (Fin n)` is
a differentiable solution of `x'(t) = A(t) x(t) + f(t, x(t))` on `[t₀, ∞)` bounded on `[t₀, ∞)`
if and only if `x` is continuous and bounded on `[t₀, ∞)` and satisfies the forward half-line
Green integral equation for all `t ∈ Ici t₀`. -/
theorem lemma_3_9_forward {n : ℕ}
    {A P : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {r μ : ℝ → ℝ} {K α θ M_μ : ℝ}
    (hP : IsGlobalPerturbation A P f r μ K α θ M_μ) (t₀ : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin n)) :
    ((∀ t ∈ Ioi t₀, HasDerivAt x (A t (x t) + f t (x t)) t) ∧
      HasDerivWithinAt x (A t₀ (x t₀) + f t₀ (x t₀)) (Ici t₀) t₀ ∧
      (∃ M : ℝ, ∀ t ∈ Ici t₀, ‖x t‖ ≤ M)) ↔
    (ContinuousOn x (Ici t₀) ∧
      (∃ M : ℝ, ∀ t ∈ Ici t₀, ‖x t‖ ≤ M) ∧
      ∀ t ∈ Ici t₀,
        x t = TauCeti.linearPropagator A t t₀ (P t₀ (x t₀)) +
          (∫ τ in t₀..t, TauCeti.linearPropagator A t τ (P τ (f τ (x τ)))) -
          ∫ τ in Ioi t, TauCeti.linearPropagator A t τ ((1 - P τ) (f τ (x τ)))) := by
  rcases hP with ⟨hA, hD, hf_cont, _, _, _, _, hf_bdd, hμ_int, _, _, _⟩
  let g : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ f s (x (max s t₀))
  have hg_eq : ∀ s ∈ Ici t₀, g s = f s (x s) := fun s hs ↦ by dsimp only [g]; rw [max_eq_left hs]
  have mk_hg_cont (hx_cont : ContinuousOn x (Ici t₀)) : Continuous g := hf_cont.comp
    (continuous_id.prodMk (hx_cont.comp_continuous (continuous_id.max continuous_const)
      fun _ ↦ le_max_right _ _))
  have hint1 {t : ℝ} (ht : t ∈ Ici t₀) :
      (∫ τ in t₀..t, TauCeti.linearPropagator A t τ (P τ (f τ (x τ)))) =
        ∫ s in t₀..t, (TauCeti.linearPropagator A t s * P s) (g s) :=
    intervalIntegral.integral_congr fun s hs ↦ by rw [uIcc_of_le ht] at hs; rw [hg_eq s hs.1]; rfl
  have hint2 {t : ℝ} (ht : t ∈ Ici t₀) :
      (∫ τ in Ioi t, TauCeti.linearPropagator A t τ ((1 - P τ) (f τ (x τ)))) =
        ∫ s in Ioi t, (TauCeti.linearPropagator A t s * (1 - P s)) (g s) :=
    setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by rw [hg_eq s (ht.trans (le_of_lt hs))]; rfl
  constructor
  · rintro ⟨hx_oi, hx_within, M, hx_bdd⟩
    have hx_cont : ContinuousOn x (Ici t₀) := fun t ht ↦ ht.eq_or_lt.elim
      (fun h ↦ h ▸ hx_within.continuousWithinAt) fun h ↦ (hx_oi t h).continuousAt.continuousWithinAt
    have hg_cont := mk_hg_cont hx_cont
    refine ⟨hx_cont, ⟨M, hx_bdd⟩, fun t ht ↦ ?_⟩
    have hp_left : (TauCeti.linearPropagator A t t₀ * P t₀) (x t₀) +
        ∫ s in t₀..t, (TauCeti.linearPropagator A t s * P s) (g s) = P t (x t) := by
      have heval := integral_prop_proj_sub_of_hasDerivAt hA hD.commute_propagator hg_cont t ht
        (hx_cont.mono Icc_subset_Ici_self) fun s hs ↦ by
          rw [hg_eq s (le_of_lt hs.1)]; exact hx_oi s hs.1
      rw [TauCeti.linearPropagator_self hA t, one_mul] at heval; rw [heval]; abel
    have hp_right : (1 - P t) (x t) =
        -∫ s in Ioi t, (TauCeti.linearPropagator A t s * (1 - P s)) (g s) := by
      have hzero : Tendsto (fun R : ℝ ↦ K * M * Real.exp (α * t) * Real.exp (-α * R))
          atTop (𝓝 0) := by
        simpa only [Function.comp_def, id_eq, mul_zero] using (Real.tendsto_exp_atBot.comp
          (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hD.alpha_pos))).const_mul
          (K * M * Real.exp (α * t))
      have hbound : ∀ᶠ R : ℝ in atTop,
          ‖(TauCeti.linearPropagator A t R * (1 - P R)) (x R)‖ ≤
            K * M * Real.exp (α * t) * Real.exp (-α * R) := by
        filter_upwards [eventually_ge_atTop t] with R hR
        refine (((TauCeti.linearPropagator A t R * (1 - P R)).le_opNorm _).trans
          (mul_le_mul (hD.bound_backward hR) (hx_bdd R (ht.trans hR)) (norm_nonneg _)
            (mul_nonneg hD.K_pos.le (Real.exp_nonneg _)))).trans_eq ?_
        rw [zero_mul, add_zero, mul_right_comm K _ M,
          show α * (t - R) = α * t + -α * R by ring, Real.exp_add, ← mul_assoc]
      have hcongr : Tendsto
          (fun R : ℝ ↦ ∫ s in t..R, (TauCeti.linearPropagator A t s * (1 - P s)) (g s))
          atTop (𝓝 (-(1 - P t) (x t))) := by
        refine (((squeeze_zero_norm' hbound hzero).sub
          (tendsto_const_nhds (x := (1 - P t) (x t)))).congr' ?_).mono_right (by rw [zero_sub])
        filter_upwards [eventually_ge_atTop t] with R hR
        have hi := integral_prop_proj_sub_of_hasDerivAt hA hD.commute_one_sub_propagator
          hg_cont t hR (hx_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht)))
          fun s hs ↦ by
            rw [hg_eq s (le_of_lt (lt_of_le_of_lt ht hs.1))]; exact hx_oi s (lt_of_le_of_lt ht hs.1)
        rw [TauCeti.linearPropagator_self hA t, one_mul] at hi; exact hi.symm
      rw [tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi t
        (integrableOn_prop_one_sub_Ioi hA hD hg_cont (fun s ↦ hf_bdd s _) t (hμ_int t)) tendsto_id)
        hcongr, neg_neg]
    have hsum : x t = P t (x t) + (1 - P t) (x t) := by
      simp only [sub_apply, one_apply_eq_self]; abel
    rw [hsum, ← hp_left, hp_right, hint1 ht, hint2 ht, ← sub_eq_add_neg]; rfl
  · rintro ⟨hx_cont, hx_bdd, hx_eq⟩
    obtain ⟨hd_oi, hd_within⟩ :=
      ODE.hasDerivAt_halfLine_green_Ici hA hD (mk_hg_cont hx_cont) (fun s ↦ hf_bdd s _)
        (fun u ↦ by simpa only [zero_mul, add_zero] using hμ_int u) (x t₀)
        (x := x) fun t ht ↦ by rw [hx_eq t ht, hint1 ht, hint2 ht]
    exact ⟨fun t ht ↦ by simpa only [hg_eq t (le_of_lt ht)] using hd_oi t ht,
      by simpa only [hg_eq t₀ self_mem_Ici] using hd_within, hx_bdd⟩

/-- **Backward half-line variation-of-constants characterization on `(-∞, t₀]`** (Lemma 3.8(2)):
under `IsGlobalPerturbation A P f r μ K α θ M_μ`, a curve `x : ℝ → EuclideanSpace ℝ (Fin n)` is
a differentiable solution of `x'(t) = A(t) x(t) + f(t, x(t))` on `(-∞, t₀]` bounded on `(-∞, t₀]`
if and only if `x` is continuous and bounded on `(-∞, t₀]` and satisfies the backward half-line
Green integral equation for all `t ∈ Iic t₀`. -/
theorem lemma_3_9_backward {n : ℕ}
    {A P : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {r μ : ℝ → ℝ} {K α θ M_μ : ℝ}
    (hP : IsGlobalPerturbation A P f r μ K α θ M_μ) (t₀ : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin n)) :
    ((∀ t ∈ Iio t₀, HasDerivAt x (A t (x t) + f t (x t)) t) ∧
      HasDerivWithinAt x (A t₀ (x t₀) + f t₀ (x t₀)) (Iic t₀) t₀ ∧
      (∃ M : ℝ, ∀ t ∈ Iic t₀, ‖x t‖ ≤ M)) ↔
    (ContinuousOn x (Iic t₀) ∧
      (∃ M : ℝ, ∀ t ∈ Iic t₀, ‖x t‖ ≤ M) ∧
      ∀ t ∈ Iic t₀,
        x t = TauCeti.linearPropagator A t t₀ ((1 - P t₀) (x t₀)) +
          (∫ τ in Iic t, TauCeti.linearPropagator A t τ (P τ (f τ (x τ)))) -
          ∫ τ in t..t₀, TauCeti.linearPropagator A t τ ((1 - P τ) (f τ (x τ)))) := by
  rcases hP with ⟨hA, hD, hf_cont, _, _, _, _, hf_bdd, hμ_int, _, _, _⟩
  let g : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ f s (x (min s t₀))
  have hg_eq : ∀ s ∈ Iic t₀, g s = f s (x s) := fun s hs ↦ by dsimp only [g]; rw [min_eq_left hs]
  have mk_hg_cont (hx_cont : ContinuousOn x (Iic t₀)) : Continuous g := hf_cont.comp
    (continuous_id.prodMk (hx_cont.comp_continuous (continuous_id.min continuous_const)
      fun _ ↦ min_le_right _ _))
  have hint1 {t : ℝ} (ht : t ∈ Iic t₀) :
      (∫ τ in Iic t, TauCeti.linearPropagator A t τ (P τ (f τ (x τ)))) =
        ∫ s in Iic t, (TauCeti.linearPropagator A t s * P s) (g s) :=
    setIntegral_congr_fun measurableSet_Iic fun s hs ↦ by rw [hg_eq s (hs.trans ht)]; rfl
  have hint2 {t : ℝ} (ht : t ∈ Iic t₀) :
      (∫ τ in t..t₀, TauCeti.linearPropagator A t τ ((1 - P τ) (f τ (x τ)))) =
        ∫ s in t..t₀, (TauCeti.linearPropagator A t s * (1 - P s)) (g s) :=
    intervalIntegral.integral_congr fun s hs ↦ by rw [uIcc_of_le ht] at hs; rw [hg_eq s hs.2]; rfl
  constructor
  · rintro ⟨hx_io, hx_within, M, hx_bdd⟩
    have hx_cont : ContinuousOn x (Iic t₀) := fun t ht ↦ ht.eq_or_lt.elim
      (fun h ↦ h ▸ hx_within.continuousWithinAt) fun h ↦ (hx_io t h).continuousAt.continuousWithinAt
    have hg_cont := mk_hg_cont hx_cont
    refine ⟨hx_cont, ⟨M, hx_bdd⟩, fun t ht ↦ ?_⟩
    have hp_right : (TauCeti.linearPropagator A t t₀ * (1 - P t₀)) (x t₀) -
        ∫ s in t..t₀, (TauCeti.linearPropagator A t s * (1 - P s)) (g s) = (1 - P t) (x t) := by
      have heval := integral_prop_proj_sub_of_hasDerivAt hA hD.commute_one_sub_propagator
        hg_cont t ht (hx_cont.mono Icc_subset_Iic_self) fun s hs ↦ by
          rw [hg_eq s (le_of_lt hs.2)]; exact hx_io s hs.2
      rw [TauCeti.linearPropagator_self hA t, one_mul] at heval; rw [heval]; abel
    have hp_left : P t (x t) = ∫ s in Iic t, (TauCeti.linearPropagator A t s * P s) (g s) := by
      have hzero : Tendsto (fun R : ℝ ↦ K * M * Real.exp (-α * t) * Real.exp (α * R))
          atBot (𝓝 0) := by
        simpa only [Function.comp_def, id_eq, mul_zero] using
          (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hD.alpha_pos)).const_mul
            (K * M * Real.exp (-α * t))
      have hbound : ∀ᶠ R : ℝ in atBot,
          ‖(TauCeti.linearPropagator A t R * P R) (x R)‖ ≤
            K * M * Real.exp (-α * t) * Real.exp (α * R) := by
        filter_upwards [eventually_le_atBot t] with R hR
        refine (((TauCeti.linearPropagator A t R * P R).le_opNorm _).trans
          (mul_le_mul (hD.bound_forward hR) (hx_bdd R (hR.trans ht)) (norm_nonneg _)
            (mul_nonneg hD.K_pos.le (Real.exp_nonneg _)))).trans_eq ?_
        rw [zero_mul, add_zero, mul_right_comm K _ M,
          show -α * (t - R) = -α * t + α * R by ring, Real.exp_add, ← mul_assoc]
      have hcongr : Tendsto (fun R : ℝ ↦ ∫ s in R..t, (TauCeti.linearPropagator A t s * P s) (g s))
          atBot (𝓝 (P t (x t))) := by
        refine (((tendsto_const_nhds (x := P t (x t))).sub
          (squeeze_zero_norm' hbound hzero)).congr' ?_).mono_right (by rw [sub_zero])
        filter_upwards [eventually_le_atBot t] with R hR
        have hi := integral_prop_proj_sub_of_hasDerivAt hA hD.commute_propagator hg_cont t hR
          (hx_cont.mono (Icc_subset_Iic_self.trans (Iic_subset_Iic.mpr ht))) fun s hs ↦ by
            rw [hg_eq s (le_of_lt (lt_of_lt_of_le hs.2 ht))]; exact hx_io s (lt_of_lt_of_le hs.2 ht)
        rw [TauCeti.linearPropagator_self hA t, one_mul] at hi; exact hi.symm
      exact (tendsto_nhds_unique (intervalIntegral_tendsto_integral_Iic t
        (integrableOn_prop_proj_Iic hA hD hg_cont (fun s ↦ hf_bdd s _) t (hμ_int t)) tendsto_id)
        hcongr).symm
    have hsum : x t = P t (x t) + (1 - P t) (x t) := by
      simp only [sub_apply, one_apply_eq_self]; abel
    rw [hsum, hp_left, ← hp_right, hint1 ht, hint2 ht]
    change _ = (TauCeti.linearPropagator A t t₀ * (1 - P t₀)) (x t₀) + _ - _; abel
  · rintro ⟨hx_cont, hx_bdd, hx_eq⟩
    obtain ⟨hd_io, hd_within⟩ :=
      ODE.hasDerivAt_halfLine_green_Iic hA hD (mk_hg_cont hx_cont) (fun s ↦ hf_bdd s _)
        (fun u ↦ by simpa only [zero_mul, add_zero] using hμ_int u) (x t₀)
        (x := x) fun t ht ↦ by rw [hx_eq t ht, hint1 ht, hint2 ht]
    exact ⟨fun t ht ↦ by simpa only [hg_eq t (le_of_lt ht)] using hd_io t ht,
      by simpa only [hg_eq t₀ self_mem_Iic] using hd_within, hx_bdd⟩

end HalfLineVariation

section InvariantManifolds

/-- Complementary dichotomy projections annihilate across `linearPropagator A t s`. -/
lemma proj_mul_prop_one_sub_eq_zero {n : ℕ}
    {A P : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} {K α : ℝ}
    (hD : ODE.HasUniformExpDichotomy A P K α) (t s : ℝ) :
    P t * (TauCeti.linearPropagator A t s * (1 - P s)) = 0 := by
  rw [← mul_assoc, ← hD.commute_propagator t s, mul_assoc, mul_sub, mul_one,
    hD.idempotent s, sub_self, mul_zero]

/-- Complementary dichotomy projections annihilate in reverse order across `linearPropagator`. -/
lemma one_sub_proj_mul_prop_proj_eq_zero {n : ℕ}
    {A P : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} {K α : ℝ}
    (hD : ODE.HasUniformExpDichotomy A P K α) (t s : ℝ) :
    (1 - P t) * (TauCeti.linearPropagator A t s * P s) = 0 := by
  rw [← mul_assoc, ← hD.commute_one_sub_propagator t s, mul_assoc, sub_mul, one_mul,
    hD.idempotent s, sub_self, mul_zero]

/-- Left multiplication by `P t` preserves `linearPropagator A t s * P s`. -/
lemma proj_mul_prop_proj_eq {n : ℕ}
    {A P : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} {K α : ℝ}
    (hD : ODE.HasUniformExpDichotomy A P K α) (t s : ℝ) :
    P t * (TauCeti.linearPropagator A t s * P s) = TauCeti.linearPropagator A t s * P s := by
  rw [← mul_assoc, ← hD.commute_propagator t s, mul_assoc, hD.idempotent s]

/-- Left multiplication by `1 - P t` preserves `linearPropagator A t s * (1 - P s)`. -/
lemma one_sub_proj_mul_prop_one_sub_eq {n : ℕ}
    {A P : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} {K α : ℝ}
    (hD : ODE.HasUniformExpDichotomy A P K α) (t s : ℝ) :
    (1 - P t) * (TauCeti.linearPropagator A t s * (1 - P s)) =
      TauCeti.linearPropagator A t s * (1 - P s) := by
  rw [← mul_assoc, ← hD.commute_one_sub_propagator t s, mul_assoc]
  congr 1; rw [sub_mul, one_mul, mul_sub, mul_one, hD.idempotent s]; abel

/-- Operator norm bound `‖P t‖ ≤ K` from uniform exponential dichotomy at `s = t`. -/
lemma proj_norm_le_K {n : ℕ}
    {A P : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} {K α : ℝ}
    (hA : Continuous A) (hD : ODE.HasUniformExpDichotomy A P K α) (t : ℝ) : ‖P t‖ ≤ K := by
  have h1 := hD.bound_forward (le_refl t)
  rwa [TauCeti.linearPropagator_self hA t, one_mul, sub_self, mul_zero, zero_mul, add_zero,
    Real.exp_zero, mul_one] at h1

/-- Operator norm bound `‖1 - P t‖ ≤ K` from uniform exponential dichotomy at `s = t`. -/
lemma one_sub_proj_norm_le_K {n : ℕ}
    {A P : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} {K α : ℝ}
    (hA : Continuous A) (hD : ODE.HasUniformExpDichotomy A P K α) (t : ℝ) :
    ‖1 - P t‖ ≤ K := by
  have h1 := hD.bound_backward (le_refl t)
  rwa [TauCeti.linearPropagator_self hA t, one_mul, sub_self, mul_zero, zero_mul, add_zero,
    Real.exp_zero, mul_one] at h1

private lemma norm_prop_proj_le {n : ℕ}
    {A P : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} {K α : ℝ}
    (hD : ODE.HasUniformExpDichotomy A P K α) {t s : ℝ} (hst : s ≤ t)
    (v : EuclideanSpace ℝ (Fin n)) :
    ‖TauCeti.linearPropagator A t s (P s v)‖ ≤ (K * ‖P s v‖) * Real.exp (-α * (t - s)) := by
  have hidem : P s v = P s (P s v) := by change P s v = (P s * P s) v; rw [hD.idempotent s]
  conv_lhs => rw [hidem, ← mul_apply_eq_comp]
  exact (((TauCeti.linearPropagator A t s * P s).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (hD.bound_forward hst) (norm_nonneg _))).trans_eq
    (by rw [zero_mul, add_zero]; ring)

private lemma norm_prop_one_sub_proj_le {n : ℕ}
    {A P : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} {K α : ℝ}
    (hD : ODE.HasUniformExpDichotomy A P K α) {t s : ℝ} (hts : t ≤ s)
    (v : EuclideanSpace ℝ (Fin n)) :
    ‖TauCeti.linearPropagator A t s ((1 - P s) v)‖ ≤
      (K * ‖(1 - P s) v‖) * Real.exp (-α * (s - t)) := by
  have hidem : (1 - P s) v = (1 - P s) ((1 - P s) v) := by
    change (1 - P s) v = ((1 - P s) * (1 - P s)) v
    rw [sub_mul, one_mul, mul_sub, mul_one, hD.idempotent s, sub_self, sub_zero]
  conv_lhs => rw [hidem, ← mul_apply_eq_comp]
  exact (((TauCeti.linearPropagator A t s * (1 - P s)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (hD.bound_backward hts) (norm_nonneg _))).trans_eq
    (by rw [zero_mul, add_zero, show α * (t - s) = -α * (s - t) by ring]; ring)

/-- Difference of Bochner set integrals of continuous linear operator applications. -/
lemma setIntegral_clm_sub {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set ℝ} (hS : MeasurableSet S) {L : ℝ → E →L[ℝ] F} {f₁ f₂ : ℝ → E}
    (h₁ : IntegrableOn (fun τ ↦ L τ (f₁ τ)) S) (h₂ : IntegrableOn (fun τ ↦ L τ (f₂ τ)) S) :
    (∫ τ in S, L τ (f₁ τ)) - (∫ τ in S, L τ (f₂ τ)) = ∫ τ in S, L τ (f₁ τ - f₂ τ) := by
  rw [← integral_sub h₁ h₂]
  exact setIntegral_congr_fun hS fun τ _ ↦ (map_sub (L τ) (f₁ τ) (f₂ τ)).symm

/-- Annihilation of a Bochner set integral under a left-annihilating operator `Q`. -/
lemma clm_integral_eq_zero_of_mul_eq_zero {n : ℕ}
    {Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {L : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {φ : ℝ → EuclideanSpace ℝ (Fin n)} {S : Set ℝ}
    (hint : IntegrableOn (fun s ↦ L s (φ s)) S) (hmul : ∀ s : ℝ, Q * L s = 0) :
    Q (∫ s in S, L s (φ s)) = 0 := by
  rw [← Q.integral_comp_comm hint]
  refine setIntegral_eq_zero_of_forall_eq_zero fun s _ ↦ ?_
  change (Q * L s) (φ s) = 0; rw [hmul s, zero_apply]

/-- Invariance of a Bochner set integral under a left-idempotent operator `Q`. -/
lemma clm_integral_eq_self_of_mul_eq {n : ℕ}
    {Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {L : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {φ : ℝ → EuclideanSpace ℝ (Fin n)} {S : Set ℝ} (hS : MeasurableSet S)
    (hint : IntegrableOn (fun s ↦ L s (φ s)) S) (hmul : ∀ s : ℝ, Q * L s = L s) :
    Q (∫ s in S, L s (φ s)) = ∫ s in S, L s (φ s) := by
  rw [← Q.integral_comp_comm hint]
  refine setIntegral_congr_fun hS fun s _ ↦ ?_
  change (Q * L s) (φ s) = L s (φ s); rw [hmul s]

private lemma norm_halfLine_green_sub_le {n : ℕ}
    {A P : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {d : ℝ → EuclideanSpace ℝ (Fin n)} {μ w : ℝ → ℝ} {K α C t c : ℝ}
    {S₁ S₂ : Set ℝ}
    (hA : Continuous A) (hD : ODE.HasUniformExpDichotomy A P K α)
    (hd_c : Continuous d) (hd_μ : ∀ s : ℝ, ‖d s‖ ≤ μ s)
    (hμ_int : Integrable (fun s : ℝ ↦ Real.exp (-α * |t - s|) * μ s))
    (hS₁_meas : MeasurableSet S₁) (hS₂_meas : MeasurableSet S₂)
    (hdisj : Disjoint S₁ S₂) (hS₁ : S₁ ⊆ Iic t) (hS₂ : S₂ ⊆ Ioi t)
    (hw₀ : ∀ s : ℝ, 0 ≤ w s) (hc₀ : 0 ≤ c)
    (hw_int : Integrable (fun s : ℝ ↦ Real.exp (-α * |t - s|) * w s))
    (hC : ODE.expKernelOp α w t ≤ C)
    (hd_w : ∀ s : ℝ, ‖d s‖ ≤ w s * c) :
    ‖(∫ τ in S₁, (TauCeti.linearPropagator A t τ * P τ) (d τ)) -
      ∫ τ in S₂, (TauCeti.linearPropagator A t τ * (1 - P τ)) (d τ)‖ ≤ K * (C * c) := by
  have hdom : IntegrableOn (fun s ↦ K * (Real.exp (-α * |t - s|) * (w s * c))) univ :=
    ((hw_int.const_mul (K * c)).congr (.of_forall fun s ↦ by dsimp only; ring)).integrableOn
  have hterm {L : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} {S : Set ℝ}
      (hS : MeasurableSet S) (hint : IntegrableOn (fun s ↦ L s (d s)) S)
      (hL : ∀ s ∈ S, ‖L s‖ ≤ K * Real.exp (-α * |t - s|)) :
      ‖∫ s in S, L s (d s)‖ ≤ K * c * ∫ s in S, Real.exp (-α * |t - s|) * w s := by
    refine (norm_setIntegral_clm_exp_le hS hD.K_pos.le hint hL (fun s _ ↦ hd_w s)
      (hdom.mono_set (subset_univ S))).trans_eq ?_
    rw [← integral_const_mul]
    exact setIntegral_congr_fun hS fun s _ ↦ by ring
  have hint1 := hterm hS₁_meas ((integrableOn_prop_proj_Iic hA hD hd_c hd_μ t hμ_int).mono_set hS₁)
    (fun s hs ↦ norm_prop_proj_op_le hD (hS₁ hs))
  have hint2 := hterm hS₂_meas
    ((integrableOn_prop_one_sub_Ioi hA hD hd_c hd_μ t hμ_int).mono_set hS₂)
    (fun s hs ↦ norm_prop_one_sub_op_le hD (le_of_lt (hS₂ hs)))
  have hunion :
      (∫ τ in S₁, Real.exp (-α * |t - τ|) * w τ) +
        (∫ τ in S₂, Real.exp (-α * |t - τ|) * w τ) ≤ C := by
    rw [← setIntegral_union hdisj hS₂_meas hw_int.integrableOn hw_int.integrableOn]
    exact (setIntegral_le_integral hw_int
      (.of_forall fun τ ↦ mul_nonneg (Real.exp_nonneg _) (hw₀ τ))).trans
      (by simpa only [ODE.expKernelOp_def] using hC)
  have hsum := add_le_add hint1 hint2
  rw [← mul_add] at hsum
  exact (norm_sub_le _ _).trans
    ((hsum.trans (mul_le_mul_of_nonneg_left hunion (mul_nonneg hD.K_pos.le hc₀))).trans_eq
      (by ring))

private lemma norm_halfLine_green_sub_op_diff_le {n : ℕ}
    {A P : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {r μ : ℝ → ℝ} {K α θ t : ℝ} {S₀ S₁ S₂ : Set ℝ}
    (hA : Continuous A) (hD : ODE.HasUniformExpDichotomy A P K α)
    (hf_cont : Continuous (Function.uncurry f))
    (hr₀ : ∀ s, 0 ≤ r s) (hf_lip : ∀ s x y, ‖f s x - f s y‖ ≤ r s * ‖x - y‖)
    (hf_bdd : ∀ s v, ‖f s v‖ ≤ μ s)
    (hμ_int : Integrable (fun s : ℝ ↦ Real.exp (-α * |t - s|) * μ s))
    (hr_int : Integrable (fun s : ℝ ↦ Real.exp (-α * |t - s|) * r s))
    (hθ : ODE.expKernelOp α r t ≤ θ)
    (hS₁_meas : MeasurableSet S₁) (hS₂_meas : MeasurableSet S₂)
    (hdisj : Disjoint S₁ S₂) (hS₁ : S₁ ⊆ Iic t) (hS₂ : S₂ ⊆ Ioi t)
    (ext : (S₀ →ᵇ EuclideanSpace ℝ (Fin n)) → ℝ → EuclideanSpace ℝ (Fin n))
    (hext_cont : ∀ w, Continuous (ext w))
    (hext_dist : ∀ u v (τ : ℝ), ‖ext u τ - ext v τ‖ ≤ dist u v)
    (u v : S₀ →ᵇ EuclideanSpace ℝ (Fin n)) :
    ‖((∫ τ in S₁, (TauCeti.linearPropagator A t τ * P τ) (f τ (ext u τ))) -
        ∫ τ in S₂, (TauCeti.linearPropagator A t τ * (1 - P τ)) (f τ (ext u τ))) -
      ((∫ τ in S₁, (TauCeti.linearPropagator A t τ * P τ) (f τ (ext v τ))) -
        ∫ τ in S₂, (TauCeti.linearPropagator A t τ * (1 - P τ)) (f τ (ext v τ)))‖ ≤
      (K * θ) * dist u v := by
  have hi (w : S₀ →ᵇ EuclideanSpace ℝ (Fin n)) := (integrableOn_prop_proj_Iic
    (g := fun s ↦ f s (ext w s)) hA hD
    (hf_cont.comp (continuous_id.prodMk (hext_cont w))) (fun s ↦ hf_bdd s _) t hμ_int).mono_set hS₁
  have ho (w : S₀ →ᵇ EuclideanSpace ℝ (Fin n)) := (integrableOn_prop_one_sub_Ioi
    (g := fun s ↦ f s (ext w s)) hA hD
    (hf_cont.comp (continuous_id.prodMk (hext_cont w))) (fun s ↦ hf_bdd s _) t hμ_int).mono_set hS₂
  have hrew :
      ((∫ τ in S₁, (TauCeti.linearPropagator A t τ * P τ) (f τ (ext u τ))) -
        ∫ τ in S₂, (TauCeti.linearPropagator A t τ * (1 - P τ)) (f τ (ext u τ))) -
      ((∫ τ in S₁, (TauCeti.linearPropagator A t τ * P τ) (f τ (ext v τ))) -
        ∫ τ in S₂, (TauCeti.linearPropagator A t τ * (1 - P τ)) (f τ (ext v τ))) =
      (∫ τ in S₁, (TauCeti.linearPropagator A t τ * P τ) (f τ (ext u τ) - f τ (ext v τ))) -
        ∫ τ in S₂,
          (TauCeti.linearPropagator A t τ * (1 - P τ)) (f τ (ext u τ) - f τ (ext v τ)) := by
    rw [← setIntegral_clm_sub hS₁_meas (hi u) (hi v), ← setIntegral_clm_sub hS₂_meas (ho u) (ho v)]
    abel
  rw [hrew]
  refine (norm_halfLine_green_sub_le (S₁ := S₁) (S₂ := S₂) (μ := fun s ↦ 2 * μ s) hA hD
    ((hf_cont.comp (continuous_id.prodMk (hext_cont u))).sub
      (hf_cont.comp (continuous_id.prodMk (hext_cont v))))
    (fun τ ↦ (norm_sub_le _ _).trans
      ((add_le_add (hf_bdd τ _) (hf_bdd τ _)).trans_eq (two_mul (μ τ)).symm))
    (by simpa only [mul_assoc, mul_left_comm] using hμ_int.const_mul 2)
    hS₁_meas hS₂_meas hdisj hS₁ hS₂ hr₀ dist_nonneg hr_int hθ
    (fun τ ↦ (hf_lip τ _ _).trans (mul_le_mul_of_nonneg_left (hext_dist u v τ) (hr₀ τ)))).trans_eq
    (by ring)

private lemma norm_integral_decay_le {n : ℕ}
    {L : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {r : ℝ → ℝ} {K α α₁ α₂ M₁ M₂ t sgn : ℝ} {S : Set ℝ}
    (hS_meas : MeasurableSet S) (hK : 0 ≤ K) (hα₂ : 0 ≤ α₂) (hα : α = α₁ + α₂)
    (hr_loc : LocallyIntegrable r) (hr₀ : ∀ s : ℝ, 0 ≤ r s)
    (hf_lip : ∀ s x y, ‖f s x - f s y‖ ≤ r s * ‖x - y‖)
    (hr_int_α₁ : Integrable (fun s : ℝ ↦ Real.exp (-α₁ * |t - s|) * r s))
    {d x x_bar : ℝ → EuclideanSpace ℝ (Fin n)}
    (hint : IntegrableOn (fun τ ↦ L τ (d τ)) S)
    (hL : ∀ τ ∈ S, ‖L τ‖ ≤ K * Real.exp (-α * |t - τ|))
    (hd_eq : ∀ τ ∈ S, d τ = f τ (x τ) - f τ (x_bar τ))
    (hx_c : ContinuousOn x S) (hxb_c : ContinuousOn x_bar S)
    (hM₁ : ∀ τ ∈ S, ‖x τ‖ ≤ M₁) (hM₂ : ∀ τ ∈ S, ‖x_bar τ‖ ≤ M₂)
    (hsgn : ∀ τ ∈ S, |t - τ| = sgn * (t - τ)) :
    ‖∫ τ in S, L τ (d τ)‖ ≤
      K * ∫ τ in S, Real.exp (-α * (sgn * (t - τ))) * (r τ * ‖x τ - x_bar τ‖) := by
  have hc_exp : Continuous fun τ : ℝ ↦ K * Real.exp (-α * |t - τ|) := by fun_prop
  have hmeas : AEStronglyMeasurable
      (fun τ : ℝ ↦ K * (Real.exp (-α * |t - τ|) * (r τ * ‖x τ - x_bar τ‖)))
      (volume.restrict S) :=
    (hc_exp.aestronglyMeasurable.restrict.mul (hr_loc.aestronglyMeasurable.restrict.mul
      ((hx_c.sub hxb_c).norm.aestronglyMeasurable hS_meas))).congr
      (.of_forall fun τ ↦ by simp only [Pi.mul_apply, Pi.sub_apply]; ring)
  have hdom : IntegrableOn
      (fun τ : ℝ ↦ K * (Real.exp (-α * |t - τ|) * (r τ * ‖x τ - x_bar τ‖))) S := by
    refine ((hr_int_α₁.integrableOn).const_mul (K * (M₁ + M₂))).mono' hmeas
      (ae_restrict_of_forall_mem hS_meas fun τ hτ ↦ ?_)
    have hexp_le : Real.exp (-α * |t - τ|) ≤ Real.exp (-α₁ * |t - τ|) :=
      Real.exp_le_exp.mpr (by nlinarith [abs_nonneg (t - τ)])
    have huM : ‖x τ - x_bar τ‖ ≤ M₁ + M₂ :=
      (norm_sub_le _ _).trans (add_le_add (hM₁ τ hτ) (hM₂ τ hτ))
    rw [Real.norm_of_nonneg (mul_nonneg hK
      (mul_nonneg (Real.exp_nonneg _) (mul_nonneg (hr₀ τ) (norm_nonneg _))))]
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul hexp_le (mul_le_mul_of_nonneg_left huM (hr₀ τ))
        (mul_nonneg (hr₀ τ) (norm_nonneg _)) (Real.exp_nonneg _)) hK).trans_eq (by ring)
  refine ((norm_setIntegral_clm_exp_le hS_meas hK hint hL
    (fun τ hτ ↦ by rw [hd_eq τ hτ]; exact hf_lip τ _ _) hdom).trans_eq
    (integral_const_mul K _)).trans_eq ?_
  exact congrArg (K * ·) (setIntegral_congr_fun hS_meas fun τ hτ ↦ by rw [hsgn τ hτ])

private lemma eq_solX_of_hasDerivAt_halfLine {n : ℕ}
    {A P : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {r μ : ℝ → ℝ} {K α θ M_μ : ℝ}
    (hP : IsGlobalPerturbation A P f r μ K α θ M_μ) {t₀ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {S : Set ℝ}
    (hx_cont : ContinuousOn x S)
    (hx_diff : ∀ τ ∈ interior S, HasDerivAt x (A τ (x τ) + f τ (x τ)) τ) :
    ∀ {a b : ℝ}, a ≤ b → Icc a b ⊆ S →
      (x a = solX A f r a t₀ (x t₀) ∨ x b = solX A f r b t₀ (x t₀)) →
      ∀ s ∈ Icc a b, x s = solX A f r s t₀ (x t₀) := by
  rcases hP with ⟨hA, _, hf_cont, hr_loc, hr₀, _, hf_lip, _, _, _, _, _⟩
  let y : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ solX A f r s t₀ (x t₀)
  have hy_cont := ODE.continuous_nonautSemilinearSol hA hf_cont hr_loc hr₀ hf_lip t₀ (x t₀)
  have hy_deriv : ∀ τ : ℝ, HasDerivAt y (A τ (y τ) + f τ (y τ)) τ :=
    ODE.hasDerivAt_nonautSemilinearSol hA hf_cont hr_loc hr₀ hf_lip t₀ (x t₀)
  intro a b hab hsub hinit
  have hc_x : ContinuousOn (fun τ ↦ A τ (x τ) + f τ (x τ)) (Icc a b) :=
    (hA.continuousOn.clm_apply (hx_cont.mono hsub)).add
      (hf_cont.comp_continuousOn (continuousOn_id.prodMk (hx_cont.mono hsub)))
  have hc_y : Continuous fun τ ↦ A τ (y τ) + f τ (y τ) :=
    (hA.clm_apply hy_cont).add (hf_cont.comp (continuous_id.prodMk hy_cont))
  have hu_cont : ContinuousOn (fun s ↦ ‖x s - y s‖) (Icc a b) :=
    ((hx_cont.mono hsub).sub hy_cont.continuousOn).norm
  have hk_int : IntegrableOn (fun τ ↦ ‖A τ‖ + r τ) (Icc a b) :=
    hA.norm.integrableOn_Icc.add (hr_loc.integrableOn_isCompact isCompact_Icc)
  obtain ⟨M_u, hMu⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_cont
  have hbound_uv : ∀ {u v : ℝ}, u ≤ v → Icc u v ⊆ Icc a b →
      ‖(x v - y v) - (x u - y u)‖ ≤ ∫ τ in u..v, (‖A τ‖ + r τ) * ‖x τ - y τ‖ := by
    intro u v huv hsub_uv
    have hx_uv := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv
      (hx_cont.mono (hsub_uv.trans hsub))
      (fun τ hτ ↦
        hx_diff τ (interior_mono (hsub_uv.trans hsub) (by simpa only [interior_Icc] using hτ)))
      ((hc_x.mono hsub_uv).intervalIntegrable_of_Icc huv)
    have hy_uv := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hy_deriv τ)
      (hc_y.intervalIntegrable u v)
    rw [← sub_sub_sub_comm, ← hx_uv, ← hy_uv, ← intervalIntegral.integral_sub
      ((hc_x.mono hsub_uv).intervalIntegrable_of_Icc huv) (hc_y.intervalIntegrable u v)]
    refine intervalIntegral.norm_integral_le_of_norm_le huv (.of_forall fun τ _ ↦ ?_)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le huv).mpr
        (((hk_int.mono_set hsub_uv).bdd_mul
          ((hu_cont.mono hsub_uv).aestronglyMeasurable measurableSet_Icc)
          (ae_restrict_of_forall_mem measurableSet_Icc fun τ hτ ↦
            hMu τ (hsub_uv hτ))).congr (.of_forall fun τ ↦ mul_comm _ _)))
    calc ‖(A τ (x τ) + f τ (x τ)) - (A τ (y τ) + f τ (y τ))‖
        = ‖A τ (x τ - y τ) + (f τ (x τ) - f τ (y τ))‖ := by rw [map_sub]; abel_nf
      _ ≤ ‖A τ‖ * ‖x τ - y τ‖ + r τ * ‖x τ - y τ‖ :=
            (norm_add_le _ _).trans (add_le_add ((A τ).le_opNorm _) (hf_lip τ (x τ) (y τ)))
      _ = (‖A τ‖ + r τ) * ‖x τ - y τ‖ := by ring
  rcases hinit with ha | hb
  · intro s hs
    have hgr := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hu_cont hk_int
      (.of_forall fun τ ↦ add_nonneg (norm_nonneg _) (hr₀ τ)) (fun s hs ↦ by
        have h := hbound_uv hs.1 (Icc_subset_Icc_right hs.2)
        rwa [ha, sub_self, sub_zero, ← zero_add (∫ _ in _.._, _)] at h) s hs
    rw [zero_mul] at hgr; exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hgr (norm_nonneg _)))
  · intro s hs
    have hgr := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1_right hu_cont hk_int
      (.of_forall fun τ ↦ add_nonneg (norm_nonneg _) (hr₀ τ)) (fun s hs ↦ by
        have h := hbound_uv hs.2 (Icc_subset_Icc_left hs.1)
        rwa [hb, sub_self, zero_sub, norm_neg, ← zero_add (∫ _ in _.._, _)] at h) s hs
    rw [zero_mul] at hgr; exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hgr (norm_nonneg _)))

private lemma exists_unique_fixedPoint_domRestrict {n : ℕ} {S : Set ℝ} (hS : Nonempty S)
    {K θ B : ℝ} (hK : 0 ≤ K) (hθ : 0 ≤ θ) (hKθ : K * θ < 1)
    (rawOp : (S →ᵇ EuclideanSpace ℝ (Fin n)) → ℝ → EuclideanSpace ℝ (Fin n))
    (ext : (S →ᵇ EuclideanSpace ℝ (Fin n)) → ℝ → EuclideanSpace ℝ (Fin n))
    (hext_eq : ∀ u {s : ℝ} (hs : s ∈ S), ext u s = u ⟨s, hs⟩)
    (hcont : ∀ u, Continuous (S.domRestrict (rawOp u)))
    (hbdd : ∀ u (t : S), ‖S.domRestrict (rawOp u) t‖ ≤ B)
    (hlip : ∀ u v (t : S), ‖rawOp u t.1 - rawOp v t.1‖ ≤ (K * θ) * dist u v) :
    ∃ u_star : S →ᵇ EuclideanSpace ℝ (Fin n),
      (∀ t ∈ S, ext u_star t = rawOp u_star t) ∧
      (∀ (y : ℝ → EuclideanSpace ℝ (Fin n)) (hy_cont : ContinuousOn y S)
        (M_y : ℝ) (hy_bdd : ∀ t ∈ S, ‖y t‖ ≤ M_y),
        (∀ t ∈ S, y t = rawOp (BoundedContinuousFunction.ofNormedAddCommGroup
          (S.domRestrict y) (continuousOn_iff_continuous_domRestrict.mp hy_cont)
          M_y (fun s ↦ hy_bdd s.1 s.2)) t) →
        ∀ t ∈ S, y t = ext u_star t) := by
  have : Nonempty (S →ᵇ EuclideanSpace ℝ (Fin n)) := let ⟨_⟩ := hS; ⟨0⟩
  let J : (S →ᵇ EuclideanSpace ℝ (Fin n)) → (S →ᵇ EuclideanSpace ℝ (Fin n)) :=
    fun u ↦ BoundedContinuousFunction.ofNormedAddCommGroup (S.domRestrict (rawOp u))
      (hcont u) B (hbdd u)
  have hJ_contr : ContractingWith ⟨K * θ, mul_nonneg hK hθ⟩ J := by
    refine ⟨hKθ, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
    change dist _ _ ≤ (K * θ) * dist u v
    rw [BoundedContinuousFunction.dist_le (mul_nonneg (mul_nonneg hK hθ) dist_nonneg)]
    intro t; rw [dist_eq_norm, BoundedContinuousFunction.coe_ofNormedAddCommGroup,
      BoundedContinuousFunction.coe_ofNormedAddCommGroup]; exact hlip u v t
  let u_star : S →ᵇ EuclideanSpace ℝ (Fin n) := hJ_contr.fixedPoint
  refine ⟨u_star, fun t ht ↦ ?_, fun y hy_cont M_y hy_bdd hy_raw t ht ↦ ?_⟩
  · have hpt := congrArg (fun w : S →ᵇ EuclideanSpace ℝ (Fin n) ↦ w ⟨t, ht⟩)
      hJ_contr.fixedPoint_isFixedPt
    change (J u_star) ⟨t, ht⟩ = u_star ⟨t, ht⟩ at hpt; dsimp only [J] at hpt
    rw [BoundedContinuousFunction.coe_ofNormedAddCommGroup, Set.domRestrict_apply] at hpt
    rw [hext_eq u_star ht, ← hpt]
  · have hy_bdd_dom : ∀ s : S, ‖S.domRestrict y s‖ ≤ M_y := fun s ↦ hy_bdd s.1 s.2
    let uy : S →ᵇ EuclideanSpace ℝ (Fin n) :=
      BoundedContinuousFunction.ofNormedAddCommGroup (S.domRestrict y)
        (continuousOn_iff_continuous_domRestrict.mp hy_cont) M_y hy_bdd_dom
    have huy_fix : J uy = uy := by
      refine BoundedContinuousFunction.ext fun s ↦ ?_; dsimp only [J, uy]
      rw [BoundedContinuousFunction.coe_ofNormedAddCommGroup,
        BoundedContinuousFunction.coe_ofNormedAddCommGroup, Set.domRestrict_apply,
        Set.domRestrict_apply]
      exact (hy_raw s.1 s.2).symm
    have h1 := congrArg (fun w : S →ᵇ EuclideanSpace ℝ (Fin n) ↦ w ⟨t, ht⟩)
      (hJ_contr.fixedPoint_unique huy_fix)
    change uy ⟨t, ht⟩ = u_star ⟨t, ht⟩ at h1; dsimp only [uy] at h1
    rw [BoundedContinuousFunction.coe_ofNormedAddCommGroup, Set.domRestrict_apply] at h1
    rw [hext_eq u_star ht, ← h1]

private lemma green_diff_halfLine {n : ℕ}
    {A P : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {μ : ℝ → ℝ} {K α t₀ t : ℝ} (hA : Continuous A)
    (hD : ODE.HasUniformExpDichotomy A P K α) (hf_cont : Continuous (Function.uncurry f))
    (hf_bdd : ∀ s v, ‖f s v‖ ≤ μ s) (hμ_int : Integrable (fun s ↦ Real.exp (-α * |t - s|) * μ s))
    {S S₁ S₂ : Set ℝ} {Q₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {extR : ℝ → ℝ} (hext_cont : Continuous extR) (hext_mem : ∀ s, extR s ∈ S)
    (hext_id : ∀ s ∈ S, extR s = s)
    (hS₁ : MeasurableSet S₁) (hS₂ : MeasurableSet S₂)
    (hS₁_ic : S₁ ⊆ Iic t) (hS₂_oi : S₂ ⊆ Ioi t)
    (hS₁_S : S₁ ⊆ S) (hS₂_S : S₂ ⊆ S)
    {x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx₁ : ContinuousOn x₁ S) (hx₂ : ContinuousOn x₂ S)
    (hx₁_eq : x₁ t = TauCeti.linearPropagator A t t₀ (Q₀ (x₁ t₀)) +
      (∫ τ in S₁, TauCeti.linearPropagator A t τ (P τ (f τ (x₁ τ)))) -
      ∫ τ in S₂, TauCeti.linearPropagator A t τ ((1 - P τ) (f τ (x₁ τ))))
    (hx₂_eq : x₂ t = TauCeti.linearPropagator A t t₀ (Q₀ (x₂ t₀)) +
      (∫ τ in S₁, TauCeti.linearPropagator A t τ (P τ (f τ (x₂ τ)))) -
      ∫ τ in S₂, TauCeti.linearPropagator A t τ ((1 - P τ) (f τ (x₂ τ)))) :
    ∃ d : ℝ → EuclideanSpace ℝ (Fin n),
      Continuous d ∧ (∀ τ, ‖d τ‖ ≤ 2 * μ τ) ∧
      (∀ τ ∈ S, d τ = f τ (x₁ τ) - f τ (x₂ τ)) ∧
      x₁ t - x₂ t = TauCeti.linearPropagator A t t₀ (Q₀ (x₁ t₀ - x₂ t₀)) +
        (∫ τ in S₁, (TauCeti.linearPropagator A t τ * P τ) (d τ)) -
        ∫ τ in S₂, (TauCeti.linearPropagator A t τ * (1 - P τ)) (d τ) := by
  let x₁e : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ x₁ (extR s)
  let x₂e : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ x₂ (extR s)
  have hx₁e_c : Continuous x₁e := hx₁.comp_continuous hext_cont hext_mem
  have hx₂e_c : Continuous x₂e := hx₂.comp_continuous hext_cont hext_mem
  refine ⟨fun τ ↦ f τ (x₁e τ) - f τ (x₂e τ),
    (hf_cont.comp (continuous_id.prodMk hx₁e_c)).sub
      (hf_cont.comp (continuous_id.prodMk hx₂e_c)),
    fun τ ↦ (norm_sub_le _ _).trans ((add_le_add (hf_bdd τ _) (hf_bdd τ _)).trans_eq (by ring)),
    fun τ hτ ↦ by simp only [x₁e, x₂e, hext_id τ hτ], ?_⟩
  have hi (y : ℝ → EuclideanSpace ℝ (Fin n)) (hy : Continuous y) := (integrableOn_prop_proj_Iic
    (g := fun s ↦ f s (y s)) hA hD (hf_cont.comp (continuous_id.prodMk hy))
    (fun s ↦ hf_bdd s _) t hμ_int).mono_set hS₁_ic
  have ho (y : ℝ → EuclideanSpace ℝ (Fin n)) (hy : Continuous y) := (integrableOn_prop_one_sub_Ioi
    (g := fun s ↦ f s (y s)) hA hD (hf_cont.comp (continuous_id.prodMk hy))
    (fun s ↦ hf_bdd s _) t hμ_int).mono_set hS₂_oi
  have hl (y : ℝ → EuclideanSpace ℝ (Fin n)) :
      (∫ τ in S₁, TauCeti.linearPropagator A t τ (P τ (f τ (y τ)))) =
        ∫ τ in S₁, (TauCeti.linearPropagator A t τ * P τ) (f τ (y (extR τ))) :=
    setIntegral_congr_fun hS₁ fun τ hτ ↦ by rw [hext_id τ (hS₁_S hτ)]; rfl
  have hr (y : ℝ → EuclideanSpace ℝ (Fin n)) :
      (∫ τ in S₂, TauCeti.linearPropagator A t τ ((1 - P τ) (f τ (y τ)))) =
        ∫ τ in S₂, (TauCeti.linearPropagator A t τ * (1 - P τ)) (f τ (y (extR τ))) :=
    setIntegral_congr_fun hS₂ fun τ hτ ↦ by rw [hext_id τ (hS₂_S hτ)]; rfl
  rw [hx₁_eq, hx₂_eq, hl x₁, hl x₂, hr x₁, hr x₂]
  have h1 := setIntegral_clm_sub hS₁ (hi x₁e hx₁e_c) (hi x₂e hx₂e_c)
  have h2 := setIntegral_clm_sub hS₂ (ho x₁e hx₁e_c) (ho x₂e hx₂e_c)
  have h0 : TauCeti.linearPropagator A t t₀ (Q₀ (x₁ t₀)) -
      TauCeti.linearPropagator A t t₀ (Q₀ (x₂ t₀)) =
      TauCeti.linearPropagator A t t₀ (Q₀ (x₁ t₀ - x₂ t₀)) := by
    rw [← map_sub (TauCeti.linearPropagator A t t₀), ← map_sub]
  dsimp only [x₁e, x₂e] at h1 h2; rw [← h0, ← h1, ← h2]; abel

private noncomputable def halfLineRawOp {n : ℕ}
    (A P : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (t₀ : ℝ) (ξ : EuclideanSpace ℝ (Fin n))
    {S : Set ℝ} (S₁ S₂ : ℝ → Set ℝ)
    (extR : ℝ → ℝ) (hext_mem : ∀ s, extR s ∈ S)
    (u : S →ᵇ EuclideanSpace ℝ (Fin n)) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  TauCeti.linearPropagator A t t₀ ξ +
    (∫ τ in S₁ t, (TauCeti.linearPropagator A t τ * P τ) (f τ (u ⟨extR τ, hext_mem τ⟩))) -
    ∫ τ in S₂ t, (TauCeti.linearPropagator A t τ * (1 - P τ)) (f τ (u ⟨extR τ, hext_mem τ⟩))

private lemma halfLine_manifold_core {n : ℕ}
    {A P : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {r μ : ℝ → ℝ} {K α θ M_μ : ℝ}
    (hP : IsGlobalPerturbation A P f r μ K α θ M_μ)
    (hr_int : ∀ t : ℝ, Integrable (fun s : ℝ ↦ Real.exp (-α * |t - s|) * r s))
    (t₀ : ℝ) (ξ : EuclideanSpace ℝ (Fin n))
    {S : Set ℝ} (ht₀ : t₀ ∈ S) (S₁ S₂ : ℝ → Set ℝ)
    (Q₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (extR : ℝ → ℝ) (hext_cont : Continuous extR)
    (hext_mem : ∀ s, extR s ∈ S) (hext_id : ∀ s ∈ S, extR s = s)
    (hraw_contOn : ∀ u : S →ᵇ EuclideanSpace ℝ (Fin n),
      ContinuousOn (halfLineRawOp A P f t₀ ξ S₁ S₂ extR hext_mem u) S)
    (hinit_le : ∀ t ∈ S, ‖TauCeti.linearPropagator A t t₀ ξ‖ ≤ K * ‖ξ‖)
    (hS₁_meas : ∀ t ∈ S, MeasurableSet (S₁ t)) (hS₂_meas : ∀ t ∈ S, MeasurableSet (S₂ t))
    (hdisj : ∀ t ∈ S, Disjoint (S₁ t) (S₂ t))
    (hS₁_ic : ∀ t ∈ S, S₁ t ⊆ Iic t) (hS₂_oi : ∀ t ∈ S, S₂ t ⊆ Ioi t)
    (hS₁_S : ∀ t ∈ S, S₁ t ⊆ S) (hS₂_S : ∀ t ∈ S, S₂ t ⊆ S)
    (hx_star_Q : ∀ x_star : ℝ → EuclideanSpace ℝ (Fin n), Continuous x_star →
      (∀ t ∈ S, x_star t = TauCeti.linearPropagator A t t₀ ξ +
        (∫ τ in S₁ t, TauCeti.linearPropagator A t τ (P τ (f τ (x_star τ)))) -
        ∫ τ in S₂ t, TauCeti.linearPropagator A t τ ((1 - P τ) (f τ (x_star τ)))) →
      Q₀ (x_star t₀) = ξ)
    (SolProp : (ℝ → EuclideanSpace ℝ (Fin n)) → Prop)
    (h_iff : ∀ x : ℝ → EuclideanSpace ℝ (Fin n), SolProp x ↔
      ContinuousOn x S ∧ (∃ M : ℝ, ∀ t ∈ S, ‖x t‖ ≤ M) ∧
      ∀ t ∈ S, x t = TauCeti.linearPropagator A t t₀ (Q₀ (x t₀)) +
        (∫ τ in S₁ t, TauCeti.linearPropagator A t τ (P τ (f τ (x τ)))) -
        ∫ τ in S₂ t, TauCeti.linearPropagator A t τ ((1 - P τ) (f τ (x τ))))
    (h_flow : ∀ x : ℝ → EuclideanSpace ℝ (Fin n), Continuous x → SolProp x →
      ∀ t ∈ S, x t = solX A f r t t₀ (x t₀)) :
    ∃ x₀ : EuclideanSpace ℝ (Fin n),
      Q₀ x₀ = ξ ∧
      (∃ M : ℝ, ∀ t ∈ S, ‖solX A f r t t₀ x₀‖ ≤ M) ∧
      (∀ t ∈ S,
        solX A f r t t₀ x₀ = TauCeti.linearPropagator A t t₀ ξ +
          (∫ τ in S₁ t, TauCeti.linearPropagator A t τ (P τ (f τ (solX A f r τ t₀ x₀)))) -
          ∫ τ in S₂ t, TauCeti.linearPropagator A t τ ((1 - P τ) (f τ (solX A f r τ t₀ x₀)))) ∧
      (∀ y : ℝ → EuclideanSpace ℝ (Fin n), SolProp y → Q₀ (y t₀) = ξ →
        ∀ t ∈ S, y t = solX A f r t t₀ x₀) := by
  rcases hP with ⟨hA, hD, hf_cont, _, hr₀, hμ₀, hf_lip, hf_bdd, hμ_int, hM_μ, hθ, hθ_lt⟩
  let ext (u : S →ᵇ EuclideanSpace ℝ (Fin n)) (s : ℝ) : EuclideanSpace ℝ (Fin n) :=
    u ⟨extR s, hext_mem s⟩
  have hext_cont_u (u : S →ᵇ EuclideanSpace ℝ (Fin n)) : Continuous (ext u) :=
    u.continuous.comp (hext_cont.subtype_mk hext_mem)
  have hext_eq (u : S →ᵇ EuclideanSpace ℝ (Fin n)) {s : ℝ} (hs : s ∈ S) :
      ext u s = u ⟨s, hs⟩ := by dsimp only [ext]; congr 1; exact Subtype.ext (hext_id s hs)
  let rawOp := halfLineRawOp A P f t₀ ξ S₁ S₂ extR hext_mem
  have hraw_bdd (u : S →ᵇ EuclideanSpace ℝ (Fin n)) (t : S) :
      ‖S.domRestrict (rawOp u) t‖ ≤ K * ‖ξ‖ + K * M_μ := by
    have hint := (norm_halfLine_green_sub_le (S₁ := S₁ t.1) (S₂ := S₂ t.1) hA hD
      (hf_cont.comp (continuous_id.prodMk (hext_cont_u u))) (fun s ↦ hf_bdd s _) (hμ_int t.1)
      (hS₁_meas t.1 t.2) (hS₂_meas t.1 t.2) (hdisj t.1 t.2) (hS₁_ic t.1 t.2) (hS₂_oi t.1 t.2)
      hμ₀ zero_le_one (hμ_int t.1) (hM_μ t.1)
      (fun s ↦ (hf_bdd s _).trans_eq (mul_one _).symm)).trans_eq (by rw [mul_one])
    dsimp only [Set.domRestrict_apply, rawOp, halfLineRawOp]; rw [add_sub_assoc]
    exact (norm_add_le _ _).trans (add_le_add (hinit_le t.1 t.2) hint)
  obtain ⟨u_star, hx_star_eq, huniq⟩ := exists_unique_fixedPoint_domRestrict ⟨⟨t₀, ht₀⟩⟩
    hD.K_pos.le ((ODE.expKernelOp_nonneg (Eventually.of_forall hr₀) 0).trans (hθ 0))
    ((mul_lt_mul_of_pos_left hθ_lt hD.K_pos).trans_eq (mul_inv_cancel₀ hD.K_pos.ne'))
    rawOp ext hext_eq (fun u ↦ continuousOn_iff_continuous_domRestrict.mp (hraw_contOn u))
    hraw_bdd fun u v t ↦ by
      dsimp only [rawOp, halfLineRawOp]
      have h_eq : ((TauCeti.linearPropagator A t.1 t₀ ξ +
            ∫ τ in S₁ t.1,
              (TauCeti.linearPropagator A t.1 τ * P τ) (f τ (u ⟨extR τ, hext_mem τ⟩))) -
          ∫ τ in S₂ t.1,
            (TauCeti.linearPropagator A t.1 τ * (1 - P τ)) (f τ (u ⟨extR τ, hext_mem τ⟩))) -
        ((TauCeti.linearPropagator A t.1 t₀ ξ +
            ∫ τ in S₁ t.1,
              (TauCeti.linearPropagator A t.1 τ * P τ) (f τ (v ⟨extR τ, hext_mem τ⟩))) -
          ∫ τ in S₂ t.1,
            (TauCeti.linearPropagator A t.1 τ * (1 - P τ)) (f τ (v ⟨extR τ, hext_mem τ⟩))) =
        ((∫ τ in S₁ t.1, (TauCeti.linearPropagator A t.1 τ * P τ) (f τ (ext u τ))) -
          ∫ τ in S₂ t.1, (TauCeti.linearPropagator A t.1 τ * (1 - P τ)) (f τ (ext u τ))) -
        ((∫ τ in S₁ t.1, (TauCeti.linearPropagator A t.1 τ * P τ) (f τ (ext v τ))) -
          ∫ τ in S₂ t.1, (TauCeti.linearPropagator A t.1 τ * (1 - P τ)) (f τ (ext v τ))) := by
        dsimp only [ext]; abel
      rw [h_eq]
      exact norm_halfLine_green_sub_op_diff_le hA hD hf_cont hr₀ hf_lip hf_bdd
        (hμ_int t.1) (hr_int t.1) (hθ t.1) (hS₁_meas t.1 t.2) (hS₂_meas t.1 t.2) (hdisj t.1 t.2)
        (hS₁_ic t.1 t.2) (hS₂_oi t.1 t.2) ext hext_cont_u
        (fun u v τ ↦ by
          rw [← dist_eq_norm]
          exact BoundedContinuousFunction.dist_coe_le_dist (⟨extR τ, hext_mem τ⟩ : S))
        u v
  let x_star : ℝ → EuclideanSpace ℝ (Fin n) := ext u_star
  change ∀ t ∈ S, x_star t = TauCeti.linearPropagator A t t₀ ξ +
    (∫ τ in S₁ t, TauCeti.linearPropagator A t τ (P τ (f τ (x_star τ)))) -
    ∫ τ in S₂ t, TauCeti.linearPropagator A t τ ((1 - P τ) (f τ (x_star τ))) at hx_star_eq
  have hxQ := hx_star_Q x_star (hext_cont_u u_star) hx_star_eq
  have hx_sol : SolProp x_star := (h_iff x_star).mpr ⟨(hext_cont_u u_star).continuousOn,
    ⟨‖u_star‖, fun t _ ↦ u_star.norm_coe_le_norm _⟩, fun t ht ↦ by rw [hx_star_eq t ht, hxQ]⟩
  have hx_flow : ∀ t ∈ S, x_star t = solX A f r t t₀ (x_star t₀) :=
    h_flow x_star (hext_cont_u u_star) hx_sol
  refine ⟨x_star t₀, hxQ,
    ⟨‖u_star‖, fun t ht ↦ by rw [← hx_flow t ht]; exact u_star.norm_coe_le_norm _⟩, ?_, ?_⟩
  · intro t ht; rw [← hx_flow t ht, hx_star_eq t ht]
    refine congrArg₂ (· - ·) (congrArg _ (setIntegral_congr_fun (hS₁_meas t ht) fun τ hτ ↦ ?_))
      (setIntegral_congr_fun (hS₂_meas t ht) fun τ hτ ↦ ?_)
    · rw [hx_flow τ (hS₁_S t ht hτ)]
    · rw [hx_flow τ (hS₂_S t ht hτ)]
  · intro y hy hyQ t ht
    obtain ⟨hy_cont, ⟨M_y, hy_bdd⟩, hy_eq⟩ := (h_iff y).mp hy
    rw [← hx_flow t ht]; refine huniq y hy_cont M_y hy_bdd (fun s hs ↦ ?_) t ht
    have hys := hy_eq s hs; rw [hyQ] at hys; rw [hys]; dsimp only [rawOp, halfLineRawOp]
    refine congrArg₂ (· - ·) (congrArg _ (setIntegral_congr_fun (hS₁_meas s hs) fun τ hτ ↦ ?_))
      (setIntegral_congr_fun (hS₂_meas s hs) fun τ hτ ↦ ?_)
    · change _ = (TauCeti.linearPropagator A s τ * P τ) (f τ (y (extR τ)))
      rw [hext_id τ (hS₁_S s hs hτ)]; rfl
    · change _ = (TauCeti.linearPropagator A s τ * (1 - P τ)) (f τ (y (extR τ)))
      rw [hext_id τ (hS₂_S s hs hτ)]; rfl

/-- **Existence and uniqueness on the forward half-line `[t₀, ∞)`** (Lemma 3.9(i)): for every
`ξ₁` in the range of `P t₀` (`P t₀ ξ₁ = ξ₁`), there exists a unique forward-bounded solution
`x(t) = solX A f r t t₀ x₀` of `x'(t) = A(t) x(t) + f(t, x(t))` on `[t₀, ∞)` satisfying
`P t₀ x₀ = ξ₁` and the forward half-line Green equation. -/
theorem lemma_3_10_stable_manifold {n : ℕ}
    {A P : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {r μ : ℝ → ℝ} {K α θ M_μ : ℝ}
    (hP : IsGlobalPerturbation A P f r μ K α θ M_μ)
    (hr_int : ∀ t : ℝ, Integrable (fun s : ℝ ↦ Real.exp (-α * |t - s|) * r s))
    (t₀ : ℝ) (ξ₁ : EuclideanSpace ℝ (Fin n)) (hξ₁ : P t₀ ξ₁ = ξ₁) :
    ∃ x₀ : EuclideanSpace ℝ (Fin n),
      P t₀ x₀ = ξ₁ ∧
      (∃ M : ℝ, ∀ t ∈ Ici t₀, ‖solX A f r t t₀ x₀‖ ≤ M) ∧
      (∀ t ∈ Ici t₀,
        solX A f r t t₀ x₀ = TauCeti.linearPropagator A t t₀ ξ₁ +
          (∫ τ in t₀..t, TauCeti.linearPropagator A t τ (P τ (f τ (solX A f r τ t₀ x₀)))) -
          ∫ τ in Ioi t, TauCeti.linearPropagator A t τ ((1 - P τ) (f τ (solX A f r τ t₀ x₀)))) ∧
      (∀ y : ℝ → EuclideanSpace ℝ (Fin n),
        (∀ t ∈ Ioi t₀, HasDerivAt y (A t (y t) + f t (y t)) t) →
        HasDerivWithinAt y (A t₀ (y t₀) + f t₀ (y t₀)) (Ici t₀) t₀ →
        (∃ M : ℝ, ∀ t ∈ Ici t₀, ‖y t‖ ≤ M) →
        P t₀ (y t₀) = ξ₁ →
        ∀ t ∈ Ici t₀, y t = solX A f r t t₀ x₀) := by
  have hP_copy := hP
  rcases hP with ⟨hA, hD, hf_cont, _, _, _, _, hf_bdd, hμ_int, _, _, _⟩
  obtain ⟨x₀, hx₀_P, hx₀_bdd, hx₀_eq, hx₀_uniq⟩ := halfLine_manifold_core hP_copy hr_int t₀ ξ₁
    self_mem_Ici (fun t ↦ Ioc t₀ t) (fun t ↦ Ioi t) (P t₀)
    (fun s ↦ max s t₀) (continuous_id.max continuous_const) (fun _ ↦ le_max_right _ _)
    (fun _ hs ↦ max_eq_left hs)
    (fun u ↦ by
      let raw (t : ℝ) := TauCeti.linearPropagator A t t₀ ξ₁ +
        (∫ τ in t₀..t,
          (TauCeti.linearPropagator A t τ * P τ) (f τ (u ⟨max τ t₀, le_max_right _ _⟩))) -
        ∫ τ in Ioi t,
          (TauCeti.linearPropagator A t τ * (1 - P τ)) (f τ (u ⟨max τ t₀, le_max_right _ _⟩))
      obtain ⟨hd_oi, hd_within⟩ := ODE.hasDerivAt_halfLine_green_Ici hA hD
        (hf_cont.comp (continuous_id.prodMk (u.continuous.comp
          ((continuous_id.max continuous_const).subtype_mk fun _ ↦ le_max_right _ _))))
        (fun s ↦ hf_bdd s _) (fun s ↦ by simpa only [zero_mul, add_zero] using hμ_int s)
        ξ₁ (x := raw)
        (fun t _ ↦ by dsimp only [raw, Function.uncurry, Function.comp_def, id_eq]; rw [hξ₁])
      have hc_raw : ContinuousOn raw (Ici t₀) := fun t ht ↦ ht.eq_or_lt.elim
        (fun h ↦ h ▸ hd_within.continuousWithinAt)
        fun h ↦ (hd_oi t h).continuousAt.continuousWithinAt
      exact hc_raw.congr fun t ht ↦ by
        dsimp only [halfLineRawOp, raw, Function.comp_def]
        rw [intervalIntegral.integral_of_le ht])
    (fun t ht ↦ by
      have h1 := norm_prop_proj_le hD ht ξ₁; rw [hξ₁] at h1
      exact h1.trans (mul_le_of_le_one_right (mul_nonneg hD.K_pos.le (norm_nonneg ξ₁))
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hD.alpha_pos.le)
          (sub_nonneg.mpr ht)))))
    (fun _ _ ↦ measurableSet_Ioc) (fun _ _ ↦ measurableSet_Ioi)
    (fun _ _ ↦ disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h2 h1.2)
    (fun _ _ ↦ Ioc_subset_Iic_self) (fun _ _ ↦ Subset.rfl)
    (fun _ _ _ h ↦ le_of_lt h.1) (fun _ ht _ h ↦ ht.trans (le_of_lt h))
    (fun x_star hx_c hx_eq ↦ by
      have h0 := hx_eq t₀ self_mem_Ici
      rw [TauCeti.linearPropagator_self hA t₀, one_apply_eq_self, Ioc_self,
        setIntegral_empty, add_zero] at h0
      have hkill := clm_integral_eq_zero_of_mul_eq_zero
        (integrableOn_prop_one_sub_Ioi hA hD (hf_cont.comp (continuous_id.prodMk hx_c))
          (fun s ↦ hf_bdd s _) t₀ (hμ_int t₀)) (proj_mul_prop_one_sub_eq_zero hD t₀)
      dsimp only [Function.uncurry, Function.comp_def, id_eq] at hkill
      rw [h0, map_sub, hξ₁,
        show (∫ τ in Ioi t₀, TauCeti.linearPropagator A t₀ τ ((1 - P τ) (f τ (x_star τ)))) =
          ∫ s in Ioi t₀, (TauCeti.linearPropagator A t₀ s * (1 - P s)) (f s (x_star s)) from rfl,
        hkill, sub_zero])
    (fun x ↦ (∀ t ∈ Ioi t₀, HasDerivAt x (A t (x t) + f t (x t)) t) ∧
      HasDerivWithinAt x (A t₀ (x t₀) + f t₀ (x t₀)) (Ici t₀) t₀ ∧
      (∃ M : ℝ, ∀ t ∈ Ici t₀, ‖x t‖ ≤ M))
    (fun x ↦ (lemma_3_9_forward hP_copy t₀ x).trans (and_congr_right fun _ ↦ and_congr_right fun _ ↦
      forall₂_congr fun t ht ↦ by rw [intervalIntegral.integral_of_le ht]))
    (fun x hx_c hx_sol t ht ↦ eq_solX_of_hasDerivAt_halfLine hP_copy hx_c.continuousOn
      (fun τ hτ ↦ hx_sol.1 τ (by simpa only [interior_Ici] using hτ)) ht Icc_subset_Ici_self
      (Or.inl (by rw [solX_def, ODE.nonautSemilinearSol_init])) t ⟨ht, le_rfl⟩)
  exact ⟨x₀, hx₀_P, hx₀_bdd, fun t ht ↦ by
    have h := hx₀_eq t ht; rwa [← intervalIntegral.integral_of_le ht] at h,
    fun y hy1 hy2 hy3 hyP t ht ↦ hx₀_uniq y ⟨hy1, hy2, hy3⟩ hyP t ht⟩

private lemma halfLine_decay_step_le {n : ℕ}
    {A P : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {r μ : ℝ → ℝ} {K α θ M_μ α₁ α₂ : ℝ}
    (hP : IsGlobalPerturbation A P f r μ K α θ M_μ)
    (hα₂ : 0 ≤ α₂) (hα : α = α₁ + α₂)
    (hr_int_α₁ : ∀ t : ℝ, Integrable (fun s : ℝ ↦ Real.exp (-α₁ * |t - s|) * r s))
    {t₀ t : ℝ} {S S₁ S₂ : Set ℝ} {Q₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {extR : ℝ → ℝ} (hext_cont : Continuous extR) (hext_mem : ∀ s, extR s ∈ S)
    (hext_id : ∀ s ∈ S, extR s = s)
    (hS₁ : MeasurableSet S₁) (hS₂ : MeasurableSet S₂)
    (hS₁_ic : S₁ ⊆ Iic t) (hS₂_oi : S₂ ⊆ Ioi t) (hS₁_S : S₁ ⊆ S) (hS₂_S : S₂ ⊆ S)
    {x x_bar : ℝ → EuclideanSpace ℝ (Fin n)} {M₁ M₂ : ℝ}
    (hx_cont : ContinuousOn x S) (hxb_cont : ContinuousOn x_bar S)
    (hM₁ : ∀ s ∈ S, ‖x s‖ ≤ M₁) (hM₂ : ∀ s ∈ S, ‖x_bar s‖ ≤ M₂)
    (hinit : ‖TauCeti.linearPropagator A t t₀ (Q₀ (x t₀ - x_bar t₀))‖ ≤
      (K * ‖Q₀ (x t₀ - x_bar t₀)‖) * Real.exp (-α * |t - t₀|))
    (hx1 : x t = TauCeti.linearPropagator A t t₀ (Q₀ (x t₀)) +
      (∫ τ in S₁, TauCeti.linearPropagator A t τ (P τ (f τ (x τ)))) -
      ∫ τ in S₂, TauCeti.linearPropagator A t τ ((1 - P τ) (f τ (x τ))))
    (hx2 : x_bar t = TauCeti.linearPropagator A t t₀ (Q₀ (x_bar t₀)) +
      (∫ τ in S₁, TauCeti.linearPropagator A t τ (P τ (f τ (x_bar τ)))) -
      ∫ τ in S₂, TauCeti.linearPropagator A t τ ((1 - P τ) (f τ (x_bar τ)))) :
    ‖x t - x_bar t‖ ≤ (K * ‖Q₀ (x t₀ - x_bar t₀)‖) * Real.exp (-α * |t - t₀|) +
      K * (∫ τ in S₁, Real.exp (-α * (t - τ)) * (r τ * ‖x τ - x_bar τ‖)) +
      K * (∫ τ in S₂, Real.exp (-α * (τ - t)) * (r τ * ‖x τ - x_bar τ‖)) := by
  rcases hP with ⟨hA, hD, hf_cont, hr_loc, hr₀, _, hf_lip, hf_bdd, hμ_int, _, _, _⟩
  obtain ⟨d, hd_c, hd_2μ, hd_eq, hdiff_eq⟩ := green_diff_halfLine hA hD hf_cont hf_bdd (hμ_int t)
    hext_cont hext_mem hext_id hS₁ hS₂ hS₁_ic hS₂_oi hS₁_S hS₂_S hx_cont hxb_cont hx1 hx2
  have h2μ_int : Integrable (fun s : ℝ ↦ Real.exp (-α * |t - s|) * (2 * μ s)) := by
    simpa only [mul_assoc, mul_left_comm] using (hμ_int t).const_mul 2
  have hint1 := norm_integral_decay_le (sgn := 1) hS₁ hD.K_pos.le hα₂ hα hr_loc hr₀
    hf_lip (hr_int_α₁ t) ((integrableOn_prop_proj_Iic hA hD hd_c hd_2μ t h2μ_int).mono_set hS₁_ic)
    (fun _ hτ ↦ norm_prop_proj_op_le hD (hS₁_ic hτ)) (fun τ hτ ↦ hd_eq τ (hS₁_S hτ))
    (hx_cont.mono hS₁_S) (hxb_cont.mono hS₁_S)
    (fun τ hτ ↦ hM₁ τ (hS₁_S hτ)) (fun τ hτ ↦ hM₂ τ (hS₁_S hτ))
    (fun τ hτ ↦ by rw [one_mul, abs_of_nonneg (sub_nonneg.mpr (hS₁_ic hτ))])
  have hint2 := norm_integral_decay_le (sgn := -1) hS₂ hD.K_pos.le hα₂ hα hr_loc hr₀
    hf_lip (hr_int_α₁ t)
    ((integrableOn_prop_one_sub_Ioi hA hD hd_c hd_2μ t h2μ_int).mono_set hS₂_oi)
    (fun _ hτ ↦ norm_prop_one_sub_op_le hD (le_of_lt (hS₂_oi hτ))) (fun τ hτ ↦ hd_eq τ (hS₂_S hτ))
    (hx_cont.mono hS₂_S) (hxb_cont.mono hS₂_S)
    (fun τ hτ ↦ hM₁ τ (hS₂_S hτ)) (fun τ hτ ↦ hM₂ τ (hS₂_S hτ))
    (fun τ hτ ↦ by rw [abs_of_nonpos (sub_nonpos.mpr (le_of_lt (hS₂_oi hτ)))]; ring)
  have htri : ‖x t - x_bar t‖ ≤ ‖TauCeti.linearPropagator A t t₀ (Q₀ (x t₀ - x_bar t₀))‖ +
      ‖∫ τ in S₁, (TauCeti.linearPropagator A t τ * P τ) (d τ)‖ +
      ‖∫ τ in S₂, (TauCeti.linearPropagator A t τ * (1 - P τ)) (d τ)‖ := by
    rw [hdiff_eq]; exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  simp only [one_mul, neg_one_mul, neg_sub] at hint1 hint2; linarith

/-- **Exponential decay along the forward half-line `[t₀, ∞)`** (Lemma 3.9(1)): if
`α = α₁ + α₂` with `0 < α₁` and `0 ≤ α₂`, and `ODE.expKernelOp α₁ r t ≤ θ_tilde < K⁻¹` for all
`t ∈ ℝ`, then any two solutions `x, x_bar` bounded on `[t₀, ∞)` satisfy
`‖x t - x_bar t‖ ≤ (K / (1 - K * θ_tilde)) * ‖P t₀ (x t₀ - x_bar t₀)‖ * exp (-α₂ * (t - t₀))`
for all `t ≥ t₀`. -/
theorem lemma_3_10_stable_decay {n : ℕ}
    {A P : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {r μ : ℝ → ℝ} {K α θ M_μ α₁ α₂ θ_tilde : ℝ}
    (hP : IsGlobalPerturbation A P f r μ K α θ M_μ)
    (hα₁ : 0 < α₁) (hα₂ : 0 ≤ α₂) (hα : α = α₁ + α₂)
    (hr_int_α₁ : ∀ t : ℝ, Integrable (fun s : ℝ ↦ Real.exp (-α₁ * |t - s|) * r s))
    (hθ_tilde : ∀ t : ℝ, ODE.expKernelOp α₁ r t ≤ θ_tilde)
    (hθ_tilde_lt : θ_tilde < K⁻¹)
    {t₀ : ℝ} {x x_bar : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx_oi : ∀ t ∈ Ioi t₀, HasDerivAt x (A t (x t) + f t (x t)) t)
    (hx_within : HasDerivWithinAt x (A t₀ (x t₀) + f t₀ (x t₀)) (Ici t₀) t₀)
    (hx_bdd : ∃ M : ℝ, ∀ t ∈ Ici t₀, ‖x t‖ ≤ M)
    (hx_bar_oi : ∀ t ∈ Ioi t₀, HasDerivAt x_bar (A t (x_bar t) + f t (x_bar t)) t)
    (hx_bar_within : HasDerivWithinAt x_bar (A t₀ (x_bar t₀) + f t₀ (x_bar t₀)) (Ici t₀) t₀)
    (hx_bar_bdd : ∃ M : ℝ, ∀ t ∈ Ici t₀, ‖x_bar t‖ ≤ M) :
    ∀ t ∈ Ici t₀,
      ‖x t - x_bar t‖ ≤
        (K / (1 - K * θ_tilde)) * ‖P t₀ (x t₀ - x_bar t₀)‖ * Real.exp (-α₂ * (t - t₀)) := by
  have hP_copy := hP
  rcases hP with ⟨_, hD, _, _, hr₀, _, _, _, _, _, _, _⟩
  obtain ⟨hx_cont, ⟨M₁, hM₁⟩, hx_eq⟩ :=
    (lemma_3_9_forward hP_copy t₀ x).mp ⟨hx_oi, hx_within, hx_bdd⟩
  obtain ⟨hx_bar_cont, ⟨M₂, hM₂⟩, hx_bar_eq⟩ :=
    (lemma_3_9_forward hP_copy t₀ x_bar).mp ⟨hx_bar_oi, hx_bar_within, hx_bar_bdd⟩
  let u : ℝ → ℝ := fun t ↦ ‖x t - x_bar t‖
  have hu_le : ∀ t ∈ Ici t₀,
      u t ≤ (K * ‖P t₀ (x t₀ - x_bar t₀)‖) * Real.exp (-α * (t - t₀)) +
        K * (∫ τ in t₀..t, Real.exp (-α * (t - τ)) * (r τ * u τ)) +
        K * (∫ τ in Ioi t, Real.exp (-α * (τ - t)) * (r τ * u τ)) := by
    intro t ht
    have hx1 := hx_eq t ht; have hx2 := hx_bar_eq t ht
    rw [intervalIntegral.integral_of_le ht] at hx1 hx2
    have hs := halfLine_decay_step_le hP_copy hα₂ hα hr_int_α₁
      (continuous_id.max continuous_const) (fun _ ↦ le_max_right _ _) (fun _ hs ↦ max_eq_left hs)
      measurableSet_Ioc measurableSet_Ioi Ioc_subset_Iic_self Subset.rfl
      (fun _ h ↦ le_of_lt h.1) (fun _ h ↦ ht.trans (le_of_lt h)) hx_cont hx_bar_cont hM₁ hM₂
      ((norm_prop_proj_le hD ht (x t₀ - x_bar t₀)).trans_eq
        (by rw [abs_of_nonneg (sub_nonneg.mpr ht)]))
      hx1 hx2
    rwa [abs_of_nonneg (sub_nonneg.mpr ht), ← intervalIntegral.integral_of_le ht] at hs
  have hres := ODE.firstDichotomyInequality_Ici_of_expKernelOp hα₁ hα₂ hα
    (mul_nonneg hD.K_pos.le (norm_nonneg _)) hD.K_pos.le
    ((mul_lt_mul_of_pos_left hθ_tilde_lt hD.K_pos).trans_eq (mul_inv_cancel₀ hD.K_pos.ne'))
    hr₀ (fun t _ ↦ hr_int_α₁ t) (fun _ _ ↦ norm_nonneg _)
    (fun t ht ↦ (norm_sub_le _ _).trans (add_le_add (hM₁ t ht) (hM₂ t ht)))
    hu_le (fun t _ ↦ mul_le_mul_of_nonneg_left (hθ_tilde t) hD.K_pos.le)
  intro t ht; simpa only [u, div_mul_eq_mul_div] using hres t ht

/-- **Existence and uniqueness on the backward half-line `(-∞, t₀]`** (Lemma 3.9(ii)): for every
`ξ₂` in the range of `1 - P t₀` (`(1 - P t₀) ξ₂ = ξ₂`), there exists a unique backward-bounded
solution `x(t) = solX A f r t t₀ x₀` of `x'(t) = A(t) x(t) + f(t, x(t))` on `(-∞, t₀]` satisfying
`(1 - P t₀) x₀ = ξ₂` and the backward half-line Green equation. -/
theorem lemma_3_10_unstable_manifold {n : ℕ}
    {A P : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {r μ : ℝ → ℝ} {K α θ M_μ : ℝ}
    (hP : IsGlobalPerturbation A P f r μ K α θ M_μ)
    (hr_int : ∀ t : ℝ, Integrable (fun s : ℝ ↦ Real.exp (-α * |t - s|) * r s))
    (t₀ : ℝ) (ξ₂ : EuclideanSpace ℝ (Fin n)) (hξ₂ : (1 - P t₀) ξ₂ = ξ₂) :
    ∃ x₀ : EuclideanSpace ℝ (Fin n),
      (1 - P t₀) x₀ = ξ₂ ∧
      (∃ M : ℝ, ∀ t ∈ Iic t₀, ‖solX A f r t t₀ x₀‖ ≤ M) ∧
      (∀ t ∈ Iic t₀,
        solX A f r t t₀ x₀ = TauCeti.linearPropagator A t t₀ ξ₂ +
          (∫ τ in Iic t, TauCeti.linearPropagator A t τ (P τ (f τ (solX A f r τ t₀ x₀)))) -
          ∫ τ in t..t₀, TauCeti.linearPropagator A t τ ((1 - P τ) (f τ (solX A f r τ t₀ x₀)))) ∧
      (∀ y : ℝ → EuclideanSpace ℝ (Fin n),
        (∀ t ∈ Iio t₀, HasDerivAt y (A t (y t) + f t (y t)) t) →
        HasDerivWithinAt y (A t₀ (y t₀) + f t₀ (y t₀)) (Iic t₀) t₀ →
        (∃ M : ℝ, ∀ t ∈ Iic t₀, ‖y t‖ ≤ M) →
        (1 - P t₀) (y t₀) = ξ₂ →
        ∀ t ∈ Iic t₀, y t = solX A f r t t₀ x₀) := by
  have hP_copy := hP
  rcases hP with ⟨hA, hD, hf_cont, _, _, _, _, hf_bdd, hμ_int, _, _, _⟩
  obtain ⟨x₀, hx₀_Q, hx₀_bdd, hx₀_eq, hx₀_uniq⟩ := halfLine_manifold_core hP_copy hr_int t₀ ξ₂
    self_mem_Iic (fun t ↦ Iic t) (fun t ↦ Ioc t t₀) (1 - P t₀)
    (fun s ↦ min s t₀) (continuous_id.min continuous_const) (fun _ ↦ min_le_right _ _)
    (fun _ hs ↦ min_eq_left hs)
    (fun u ↦ by
      let raw (t : ℝ) := TauCeti.linearPropagator A t t₀ ξ₂ +
        (∫ τ in Iic t,
          (TauCeti.linearPropagator A t τ * P τ) (f τ (u ⟨min τ t₀, min_le_right _ _⟩))) -
        ∫ τ in t..t₀,
          (TauCeti.linearPropagator A t τ * (1 - P τ)) (f τ (u ⟨min τ t₀, min_le_right _ _⟩))
      obtain ⟨hd_io, hd_within⟩ := ODE.hasDerivAt_halfLine_green_Iic hA hD
        (hf_cont.comp (continuous_id.prodMk (u.continuous.comp
          ((continuous_id.min continuous_const).subtype_mk fun _ ↦ min_le_right _ _))))
        (fun s ↦ hf_bdd s _) (fun s ↦ by simpa only [zero_mul, add_zero] using hμ_int s)
        ξ₂ (x := raw) (fun t _ ↦ by
          dsimp only [raw, Function.uncurry, Function.comp_def, id_eq]; rw [hξ₂])
      have hc_raw : ContinuousOn raw (Iic t₀) := fun t ht ↦ ht.eq_or_lt.elim
        (fun h ↦ h ▸ hd_within.continuousWithinAt)
        fun h ↦ (hd_io t h).continuousAt.continuousWithinAt
      exact hc_raw.congr fun t ht ↦ by
        dsimp only [halfLineRawOp, raw]; rw [intervalIntegral.integral_of_le ht])
    (fun t ht ↦ by
      have h1 := norm_prop_one_sub_proj_le hD ht ξ₂; rw [hξ₂] at h1
      exact h1.trans (mul_le_of_le_one_right (mul_nonneg hD.K_pos.le (norm_nonneg ξ₂))
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hD.alpha_pos.le)
          (sub_nonneg.mpr ht)))))
    (fun _ _ ↦ measurableSet_Iic) (fun _ _ ↦ measurableSet_Ioc)
    (fun _ _ ↦ disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h2.1 h1)
    (fun _ _ ↦ Subset.rfl) (fun _ _ ↦ Ioc_subset_Ioi_self)
    (fun _ ht _ h ↦ h.trans ht) (fun _ _ _ h ↦ h.2)
    (fun x_star hx_c hx_eq ↦ by
      have h0 := hx_eq t₀ self_mem_Iic
      rw [TauCeti.linearPropagator_self hA t₀, one_apply_eq_self, Ioc_self,
        setIntegral_empty, sub_zero] at h0
      have hkill := clm_integral_eq_zero_of_mul_eq_zero
        (integrableOn_prop_proj_Iic hA hD (hf_cont.comp (continuous_id.prodMk hx_c))
          (fun s ↦ hf_bdd s _) t₀ (hμ_int t₀)) (one_sub_proj_mul_prop_proj_eq_zero hD t₀)
      dsimp only [Function.uncurry, Function.comp_def, id_eq] at hkill
      rw [h0, map_add, hξ₂,
        show (∫ τ in Iic t₀, TauCeti.linearPropagator A t₀ τ ((P τ) (f τ (x_star τ)))) =
          ∫ s in Iic t₀, (TauCeti.linearPropagator A t₀ s * P s) (f s (x_star s)) from rfl,
        hkill, add_zero])
    (fun x ↦ (∀ t ∈ Iio t₀, HasDerivAt x (A t (x t) + f t (x t)) t) ∧
      HasDerivWithinAt x (A t₀ (x t₀) + f t₀ (x t₀)) (Iic t₀) t₀ ∧
      (∃ M : ℝ, ∀ t ∈ Iic t₀, ‖x t‖ ≤ M))
    (fun x ↦ (lemma_3_9_backward hP_copy t₀ x).trans
      (and_congr_right fun _ ↦ and_congr_right fun _ ↦
        forall₂_congr fun t ht ↦ by rw [intervalIntegral.integral_of_le ht]))
    (fun x hx_c hx_sol t ht ↦ eq_solX_of_hasDerivAt_halfLine hP_copy hx_c.continuousOn
      (fun τ hτ ↦ hx_sol.1 τ (by simpa only [interior_Iic] using hτ)) ht Icc_subset_Iic_self
      (Or.inr (by rw [solX_def, ODE.nonautSemilinearSol_init])) t ⟨le_rfl, ht⟩)
  exact ⟨x₀, hx₀_Q, hx₀_bdd, fun t ht ↦ by
    have h := hx₀_eq t ht; rwa [← intervalIntegral.integral_of_le ht] at h,
    fun y hy1 hy2 hy3 hyQ t ht ↦ hx₀_uniq y ⟨hy1, hy2, hy3⟩ hyQ t ht⟩

/-- **Exponential decay along the backward half-line `(-∞, t₀]`** (Lemma 3.9(2)): if
`α = α₁ + α₂` with `0 < α₁` and `0 ≤ α₂`, and `ODE.expKernelOp α₁ r t ≤ θ_tilde < K⁻¹` for all
`t ∈ ℝ`, then any two solutions `x, x_bar` bounded on `(-∞, t₀]` satisfy
`‖x t - x_bar t‖ ≤ (K / (1 - K * θ_tilde)) * ‖(1 - P t₀) (x t₀ - x_bar t₀)‖ * exp (α₂ * (t - t₀))`
for all `t ≤ t₀`. -/
theorem lemma_3_10_unstable_decay {n : ℕ}
    {A P : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {r μ : ℝ → ℝ} {K α θ M_μ α₁ α₂ θ_tilde : ℝ}
    (hP : IsGlobalPerturbation A P f r μ K α θ M_μ)
    (hα₁ : 0 < α₁) (hα₂ : 0 ≤ α₂) (hα : α = α₁ + α₂)
    (hr_int_α₁ : ∀ t : ℝ, Integrable (fun s : ℝ ↦ Real.exp (-α₁ * |t - s|) * r s))
    (hθ_tilde : ∀ t : ℝ, ODE.expKernelOp α₁ r t ≤ θ_tilde)
    (hθ_tilde_lt : θ_tilde < K⁻¹)
    {t₀ : ℝ} {x x_bar : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx_io : ∀ t ∈ Iio t₀, HasDerivAt x (A t (x t) + f t (x t)) t)
    (hx_within : HasDerivWithinAt x (A t₀ (x t₀) + f t₀ (x t₀)) (Iic t₀) t₀)
    (hx_bdd : ∃ M : ℝ, ∀ t ∈ Iic t₀, ‖x t‖ ≤ M)
    (hx_bar_io : ∀ t ∈ Iio t₀, HasDerivAt x_bar (A t (x_bar t) + f t (x_bar t)) t)
    (hx_bar_within : HasDerivWithinAt x_bar (A t₀ (x_bar t₀) + f t₀ (x_bar t₀)) (Iic t₀) t₀)
    (hx_bar_bdd : ∃ M : ℝ, ∀ t ∈ Iic t₀, ‖x_bar t‖ ≤ M) :
    ∀ t ∈ Iic t₀,
      ‖x t - x_bar t‖ ≤
        (K / (1 - K * θ_tilde)) * ‖(1 - P t₀) (x t₀ - x_bar t₀)‖ * Real.exp (α₂ * (t - t₀)) := by
  have hP_copy := hP
  rcases hP with ⟨_, hD, _, _, hr₀, _, _, _, _, _, _, _⟩
  obtain ⟨hx_cont, ⟨M₁, hM₁⟩, hx_eq⟩ :=
    (lemma_3_9_backward hP_copy t₀ x).mp ⟨hx_io, hx_within, hx_bdd⟩
  obtain ⟨hx_bar_cont, ⟨M₂, hM₂⟩, hx_bar_eq⟩ :=
    (lemma_3_9_backward hP_copy t₀ x_bar).mp ⟨hx_bar_io, hx_bar_within, hx_bar_bdd⟩
  let u : ℝ → ℝ := fun t ↦ ‖x t - x_bar t‖
  have hu_le : ∀ t ∈ Iic t₀,
      u t ≤ (K * ‖(1 - P t₀) (x t₀ - x_bar t₀)‖) * Real.exp (-α * (t₀ - t)) +
        K * (∫ τ in Iic t, Real.exp (-α * (t - τ)) * (r τ * u τ)) +
        K * (∫ τ in t..t₀, Real.exp (-α * (τ - t)) * (r τ * u τ)) := by
    intro t ht
    have hx1 := hx_eq t ht; have hx2 := hx_bar_eq t ht
    rw [intervalIntegral.integral_of_le ht] at hx1 hx2
    have hs := halfLine_decay_step_le hP_copy hα₂ hα hr_int_α₁
      (continuous_id.min continuous_const) (fun _ ↦ min_le_right _ _) (fun _ hs ↦ min_eq_left hs)
      measurableSet_Iic measurableSet_Ioc Subset.rfl Ioc_subset_Ioi_self
      (fun _ h ↦ h.trans ht) (fun _ h ↦ h.2) hx_cont hx_bar_cont hM₁ hM₂
      ((norm_prop_one_sub_proj_le hD ht (x t₀ - x_bar t₀)).trans_eq
        (by rw [abs_of_nonpos (sub_nonpos.mpr ht), neg_sub]))
      hx1 hx2
    rwa [abs_of_nonpos (sub_nonpos.mpr ht), neg_sub, ← intervalIntegral.integral_of_le ht] at hs
  have hres := ODE.secondDichotomyInequality_Iic_of_expKernelOp hα₁ hα₂ hα
    (mul_nonneg hD.K_pos.le (norm_nonneg _)) hD.K_pos.le
    ((mul_lt_mul_of_pos_left hθ_tilde_lt hD.K_pos).trans_eq (mul_inv_cancel₀ hD.K_pos.ne'))
    hr₀ (fun t _ ↦ hr_int_α₁ t) (fun _ _ ↦ norm_nonneg _)
    (fun t ht ↦ (norm_sub_le _ _).trans (add_le_add (hM₁ t ht) (hM₂ t ht)))
    hu_le (fun t _ ↦ mul_le_mul_of_nonneg_left (hθ_tilde t) hD.K_pos.le)
  intro t ht; have h1 := hres t ht
  rw [show -α₂ * (t₀ - t) = α₂ * (t - t₀) by ring] at h1; exact h1.trans_eq (by ring)

end InvariantManifolds

end Papers.arxiv_2201_12945
