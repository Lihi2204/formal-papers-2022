/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Formalization of "Convergence rate of the (1+1)-evolution strategy on locally strongly
convex functions with lipschitz continuous gradient" (arXiv:2209.12467, CC BY 4.0) by
Daiki Morinaga, Kazuto Fukuchi, Jun Sakuma, and Youhei Akimoto.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daiki Morinaga, Kazuto Fukuchi, Jun Sakuma,
   Youhei Akimoto, "Convergence rate of the (1+1)-evolution strategy on locally strongly convex
   functions with lipschitz continuous gradient", arXiv:2209.12467 (v4),
   https://arxiv.org/abs/2209.12467, DOI: https://doi.org/10.1109/TEVC.2023.3266955. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_12467.Defs
public import Papers.arxiv_2209_12467.BasicProperties
public import Mathlib.Probability.Process.Adapted

import PaperLib.Probability.StochasticApproximation.MartingaleDifference
import PaperLib.Probability.StochasticApproximation.MartingaleNoise
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Invariance Properties, Martingale Rate Criterion, and `f`-to-Norm Equivalence

Formalizes Propositions 1, 2, and 3 of Morinaga, Fukuchi, Sakuma, and Akimoto
(`arXiv:2209.12467v4`), together with almost-sure non-hitting of any fixed point by the
`(1+1)`-ES Markov chain under isotropic Gaussian perturbations.

## Main declarations
- `esTranslateState`, `esPath_comp_strictMono`, `esChain_comp_strictMono`,
  `esPath_comp_sub`, `esChain_comp_sub`, `esPath_eq_of_eq_on_sublevel`,
  `esChain_eq_of_eq_on_sublevel`: Proposition 1 (`prop:invariance`).
- `ae_limsup_rate_le_of_condExp_le`, `ae_le_liminf_rate_of_condExp_ge`:
  Proposition 2 (`prop:convergence_rate`), proved via the Hilbert-space martingale strong law of
  large numbers.
- `ae_esChain_ne_point`, `ae_esChain_mem_esStateZero`: almost-sure non-hitting of any fixed point
  `xOpt ∈ ℝ^d` (`d ≥ 1`).
- `esPath_classT_eq`, `esChain_classT_eq`, `logDistRate_classT_eq`,
  `limsup_logDistRate_eq_limsup_log_obj`, `prop_f_norm_liminf`, `prop_f_norm_limsup`,
  `prop_f_norm`: Proposition 3 (`prop:f-norm`).

## Source correspondence (`template.tex`, `arXiv:2209.12467v4`)
- Proposition 1 (`prop:invariance`, L385–394; proof `apdx:prop:invariance`, L2376–2383)
- Proposition 2 (`prop:convergence_rate`, L429–449; proof `apdx:prop:convergence_rate`, L2384–2399)
- Proposition 3 (`prop:f-norm`, L558–580; proof `apdx:prop:f-norm`, L2400–2416)

## Formalization Notes
Proposition 3 relies on the repaired sublevel-set equality in `classT` (Definition 3, L487); see
`README.md#formalization-notes`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Real InnerProductSpace NNReal

namespace Papers.arxiv_2209_12467

/-! ### Proposition 1: Invariance Properties of the `(1+1)`-ES -/

/-- One-step increment invariance under strictly increasing transformations of the objective
(Proposition 1(1)). -/
lemma esStep_comp_strictMono {d : ℕ} (p : ESParams)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {g : ℝ → ℝ} (hg : StrictMono g)
    (θ : ESState d) (z : EuclideanSpace ℝ (Fin d)) :
    esStep p (g ∘ f) θ z = esStep p f θ z := by
  rw [esStep_def, esStep_def]
  simp only [Function.comp_apply, hg.le_iff_le]

/-- Deterministic trajectory invariance under strictly increasing objective transformations
(Proposition 1(1)). -/
theorem esPath_comp_strictMono {d : ℕ} (p : ESParams)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {g : ℝ → ℝ} (hg : StrictMono g)
    (θ₀ : ESState d) (z : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    esPath p (g ∘ f) θ₀ z t = esPath p f θ₀ z t := by
  induction t with
  | zero => simp only [esPath_zero]
  | succ t ih =>
    rw [esPath_succ, esPath_succ, ih, esNext_def, esNext_def, esStep_comp_strictMono p hg]

/-- Markov-chain invariance under strictly increasing objective transformations
(Proposition 1(1)). -/
theorem esChain_comp_strictMono {Ω : Type*} {d : ℕ} (p : ESParams)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {g : ℝ → ℝ} (hg : StrictMono g)
    (θ₀ : ESState d) (z : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    esChain p (g ∘ f) θ₀ z t ω = esChain p f θ₀ z t ω := by
  rw [esChain_def, esChain_def]
  exact esPath_comp_strictMono p hg θ₀ (fun k ↦ z k ω) t

/-- State translation `S_T : (m, log σ) ↦ (m + x^*, log σ)` associated with domain translation
`T : x ↦ x - x^*` (Proposition 1(2)). -/
def esTranslateState {d : ℕ} (xStar : EuclideanSpace ℝ (Fin d)) (θ : ESState d) : ESState d :=
  (θ.1 + xStar, θ.2)

/-- Definitional equation for `esTranslateState`. -/
lemma esTranslateState_def {d : ℕ} (xStar : EuclideanSpace ℝ (Fin d)) (θ : ESState d) :
    esTranslateState xStar θ = (θ.1 + xStar, θ.2) := by rfl

/-- First coordinate of `esTranslateState`. -/
@[simp]
lemma esTranslateState_fst {d : ℕ} (xStar : EuclideanSpace ℝ (Fin d)) (θ : ESState d) :
    (esTranslateState xStar θ).1 = θ.1 + xStar := by rfl

/-- Second coordinate of `esTranslateState`. -/
@[simp]
lemma esTranslateState_snd {d : ℕ} (xStar : EuclideanSpace ℝ (Fin d)) (θ : ESState d) :
    (esTranslateState xStar θ).2 = θ.2 := by rfl

/-- Step-size invariance under `esTranslateState`. -/
@[simp]
lemma esSigma_esTranslateState {d : ℕ} (xStar : EuclideanSpace ℝ (Fin d)) (θ : ESState d) :
    esSigma (esTranslateState xStar θ) = esSigma θ := by
  rw [esSigma_def, esSigma_def, esTranslateState_snd]

/-- One-step increment invariance under domain translation `x ↦ x - x^*` (Proposition 1(2)). -/
lemma esStep_comp_sub {d : ℕ} (p : ESParams)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (xStar : EuclideanSpace ℝ (Fin d))
    (θ : ESState d) (z : EuclideanSpace ℝ (Fin d)) :
    esStep p (fun x ↦ f (x - xStar)) (esTranslateState xStar θ) z = esStep p f θ z := by
  rw [esStep_def, esStep_def, esTranslateState_fst, esSigma_esTranslateState]
  have h1 : θ.1 + xStar + esSigma θ • z - xStar = θ.1 + esSigma θ • z := by
    rw [add_right_comm, add_sub_cancel_right]
  rw [h1, add_sub_cancel_right]

/-- Deterministic trajectory equivariance under domain translation `x ↦ x - x^*`
(Proposition 1(2)). -/
theorem esPath_comp_sub {d : ℕ} (p : ESParams)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (xStar : EuclideanSpace ℝ (Fin d))
    (θ₀ : ESState d) (z : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    esPath p (fun x ↦ f (x - xStar)) (esTranslateState xStar θ₀) z t =
      esTranslateState xStar (esPath p f θ₀ z t) := by
  induction t with
  | zero => simp only [esPath_zero]
  | succ t ih =>
    rw [esPath_succ, esPath_succ, ih, esNext_def, esNext_def, esStep_comp_sub]
    ext
    · simp only [Prod.fst_add, esTranslateState_fst]
      exact add_right_comm _ _ _
    · simp only [Prod.snd_add, esTranslateState_snd]

/-- Markov-chain equivariance under domain translation `x ↦ x - x^*` (Proposition 1(2)). -/
theorem esChain_comp_sub {Ω : Type*} {d : ℕ} (p : ESParams)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (xStar : EuclideanSpace ℝ (Fin d))
    (θ₀ : ESState d) (z : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    esChain p (fun x ↦ f (x - xStar)) (esTranslateState xStar θ₀) z t ω =
      esTranslateState xStar (esChain p f θ₀ z t ω) := by
  rw [esChain_def, esChain_def]
  exact esPath_comp_sub p f xStar θ₀ (fun k ↦ z k ω) t

/-- One-step increment invariance when `fTilde` agrees with `f` on the sublevel set
`{x | f x ≤ f m₀}` and stays strictly above `f m₀` outside it (Proposition 1(3)). -/
lemma esStep_eq_of_eq_on_sublevel {d : ℕ} (p : ESParams)
    {f fTilde : EuclideanSpace ℝ (Fin d) → ℝ} {m₀ : EuclideanSpace ℝ (Fin d)}
    (heq : ∀ x, f x ≤ f m₀ → fTilde x = f x)
    (hgt : ∀ x, f m₀ < f x → f m₀ < fTilde x)
    {θ : ESState d} (hθ : f θ.1 ≤ f m₀) (z : EuclideanSpace ℝ (Fin d)) :
    esStep p fTilde θ z = esStep p f θ z := by
  rw [esStep_def, esStep_def]
  have hiff : fTilde (θ.1 + esSigma θ • z) ≤ fTilde θ.1 ↔
      f (θ.1 + esSigma θ • z) ≤ f θ.1 := by
    rw [heq θ.1 hθ]
    by_cases hy : f (θ.1 + esSigma θ • z) ≤ f m₀
    · rw [heq (θ.1 + esSigma θ • z) hy]
    · have hlt : f m₀ < f (θ.1 + esSigma θ • z) := not_le.mp hy
      exact iff_of_false (not_le.mpr (hθ.trans_lt (hgt _ hlt))) (not_le.mpr (hθ.trans_lt hlt))
  simp only [hiff]

/-- Deterministic trajectory invariance under modifications of `f` strictly outside the initial
sublevel set `{x | f x ≤ f θ₀.1}` (Proposition 1(3)). -/
theorem esPath_eq_of_eq_on_sublevel {d : ℕ} (p : ESParams)
    {f fTilde : EuclideanSpace ℝ (Fin d) → ℝ} {θ₀ : ESState d}
    (heq : ∀ x, f x ≤ f θ₀.1 → fTilde x = f x)
    (hgt : ∀ x, f θ₀.1 < f x → f θ₀.1 < fTilde x)
    (z : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    esPath p fTilde θ₀ z t = esPath p f θ₀ z t := by
  induction t with
  | zero => simp only [esPath_zero]
  | succ t ih =>
    rw [esPath_succ, esPath_succ, ih, esNext_def, esNext_def,
      esStep_eq_of_eq_on_sublevel p heq hgt (esPath_objective_le_zero p f θ₀ z t)]

/-- Markov-chain invariance under modifications of `f` strictly outside the initial sublevel set
`{x | f x ≤ f θ₀.1}` (Proposition 1(3)). -/
theorem esChain_eq_of_eq_on_sublevel {Ω : Type*} {d : ℕ} (p : ESParams)
    {f fTilde : EuclideanSpace ℝ (Fin d) → ℝ} {θ₀ : ESState d}
    (heq : ∀ x, f x ≤ f θ₀.1 → fTilde x = f x)
    (hgt : ∀ x, f θ₀.1 < f x → f θ₀.1 < fTilde x)
    (z : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    esChain p fTilde θ₀ z t ω = esChain p f θ₀ z t ω := by
  rw [esChain_def, esChain_def]
  exact esPath_eq_of_eq_on_sublevel p heq hgt (fun k ↦ z k ω) t

/-! ### Proposition 2: Martingale Strong Law Rate Criterion -/

section MartingaleRate

private lemma isMartingaleDifference_sub_condExp {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}
    (hX_adapt : StronglyAdapted ℱ X) (hX_int : ∀ t, Integrable (X t) P) :
    IsMartingaleDifference (fun k ω ↦ X (k + 1) ω - P[X (k + 1) | ℱ k] ω) ℱ P := by
  rw [isMartingaleDifference_iff]
  refine ⟨fun k ↦ (hX_adapt (k + 1)).sub
      (stronglyMeasurable_condExp.mono (ℱ.mono (Nat.le_succ k))),
    fun k ↦ (hX_int (k + 1)).sub integrable_condExp, fun k ↦ ?_⟩
  change P[X (k + 1) - P[X (k + 1) | ℱ k] | ℱ k] =ᵐ[P] 0
  have hproj : P[P[X (k + 1) | ℱ k] | ℱ k] = P[X (k + 1) | ℱ k] :=
    condExp_of_stronglyMeasurable (ℱ.le k) stronglyMeasurable_condExp integrable_condExp
  filter_upwards [condExp_sub (hX_int (k + 1)) integrable_condExp (ℱ k)] with ω hsub
  simp only [Pi.sub_apply, Pi.zero_apply] at hsub ⊢
  rw [hsub, hproj, sub_self]

private lemma ae_tendsto_inv_mul_martingaleSum_zero {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}
    (hX_adapt : StronglyAdapted ℱ X) (hX_int : ∀ t, Integrable (X t) P)
    (hZ_L2 : ∀ t, MemLp (fun ω ↦ X (t + 1) ω - P[X (t + 1) | ℱ t] ω) 2 P)
    (hC3 : ∀ᵐ ω ∂P, Summable (fun t : ℕ ↦
      P[fun ω' ↦ (X (t + 1) ω' - P[X (t + 1) | ℱ t] ω') ^ 2 | ℱ t] ω / ((t : ℝ) + 1) ^ 2)) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ *
      martingaleSum (fun k ω' ↦ X (k + 1) ω' - P[X (k + 1) | ℱ k] ω') t ω) atTop (𝓝 0) := by
  let d : ℕ → Ω → ℝ := fun k ω ↦ X (k + 1) ω - P[X (k + 1) | ℱ k] ω
  have hd : IsMartingaleDifference d ℱ P := isMartingaleDifference_sub_condExp hX_adapt hX_int
  let b : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  have hb_pos : ∀ n, 0 < b n := fun _ ↦ by dsimp only [b]; positivity
  have hb_mono : Monotone b := fun _ _ hmn ↦ add_le_add (Nat.cast_le.mpr hmn) le_rfl
  have hb_top : Tendsto b atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hratio : Tendsto (fun t : ℕ ↦ ((t : ℝ) + 1) / (t : ℝ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun t : ℕ ↦ (1 : ℝ) + (t : ℝ)⁻¹) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [add_zero] at h1
    refine h1.congr' (eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩)
    have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp ht)
    field_simp [ht0]
  filter_upwards [hd.ae_tendsto_inv_smul_martingaleSum_zero_on_event hZ_L2
      hb_pos hb_mono hb_top, hC3] with ω hkr hsum
  have hsum' : Summable (fun n : ℕ ↦ (1 / b n ^ 2) * P[fun ω' ↦ ‖d n ω'‖ ^ 2 | ℱ n] ω) := by
    refine hsum.congr fun n ↦ ?_
    have hnorm : (fun ω' ↦ (X (n + 1) ω' - P[X (n + 1) | ℱ n] ω') ^ 2) =
        fun ω' ↦ ‖d n ω'‖ ^ 2 := by
      ext ω'; simp only [d, Real.norm_eq_abs, sq_abs]
    rw [hnorm, one_div_mul_eq_div]
  have hS : Tendsto (fun t : ℕ ↦ ((t : ℝ) + 1)⁻¹ * martingaleSum d t ω) atTop (𝓝 0) := by
    simpa only [b, smul_eq_mul] using hkr hsum'
  have hprod : Tendsto (fun t : ℕ ↦ (((t : ℝ) + 1) / (t : ℝ)) *
      (((t : ℝ) + 1)⁻¹ * martingaleSum d t ω)) atTop (𝓝 (1 * 0)) := hratio.mul hS
  rw [mul_zero] at hprod
  refine hprod.congr' (eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩)
  have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp ht)
  have ht1 : (t : ℝ) + 1 ≠ 0 := by positivity
  dsimp only [d]
  field_simp [ht0, ht1]

private lemma ae_sub_eq_martingaleSum_add_sum_condExp {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}
    (hX_adapt : StronglyAdapted ℱ X) (hX_int : ∀ t, Integrable (X t) P) :
    ∀ᵐ ω ∂P, ∀ t : ℕ, X t ω - X 0 ω =
      martingaleSum (fun k ω' ↦ X (k + 1) ω' - P[X (k + 1) | ℱ k] ω') t ω +
        ∑ k ∈ Finset.range t, P[fun ω' ↦ X (k + 1) ω' - X k ω' | ℱ k] ω := by
  have hstep : ∀ k : ℕ, ∀ᵐ ω ∂P,
      X (k + 1) ω - X k ω = (X (k + 1) ω - P[X (k + 1) | ℱ k] ω) +
        P[fun ω' ↦ X (k + 1) ω' - X k ω' | ℱ k] ω := fun k ↦ by
    have hXk := condExp_of_stronglyMeasurable (ℱ.le k) (hX_adapt k) (hX_int k)
    filter_upwards [condExp_sub (hX_int (k + 1)) (hX_int k) (ℱ k)] with ω hsub
    have hsub' : P[fun ω' ↦ X (k + 1) ω' - X k ω' | ℱ k] ω =
        P[X (k + 1) | ℱ k] ω - P[X k | ℱ k] ω := hsub
    rw [hsub', hXk]; ring
  filter_upwards [ae_all_iff.mpr hstep] with ω hω t
  rw [← Finset.sum_range_sub (fun k ↦ X k ω) t, martingaleSum_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ hω k

/-- Proposition 2(I) (`prop:convergence_rate`): if the conditional drift satisfies
`𝔼[X_{t+1} - X_t | ℱ_t] ≤ -B_upper` a.s. for every `t` and the conditional variance series
`∑_t Var[X_{t+1} | ℱ_t] / (t + 1)^2` converges a.s., then
`limsup_{t → ∞} (1 / t) (X_t - X_0) ≤ -B_upper` almost surely. -/
theorem ae_limsup_rate_le_of_condExp_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}
    {B_upper : ℝ}
    (hX_adapt : StronglyAdapted ℱ X) (hX_int : ∀ t, Integrable (X t) P)
    (hZ_L2 : ∀ t, MemLp (fun ω ↦ X (t + 1) ω - P[X (t + 1) | ℱ t] ω) 2 P)
    (hC1 : ∀ t, P[fun ω ↦ X (t + 1) ω - X t ω | ℱ t] ≤ᵐ[P] fun _ ↦ -B_upper)
    (hC3 : ∀ᵐ ω ∂P, Summable (fun t : ℕ ↦
      P[fun ω' ↦ (X (t + 1) ω' - P[X (t + 1) | ℱ t] ω') ^ 2 | ℱ t] ω / ((t : ℝ) + 1) ^ 2)) :
    ∀ᵐ ω ∂P,
      limsup (fun t : ℕ ↦ (((t : ℝ)⁻¹ * (X t ω - X 0 ω) : ℝ) : EReal)) atTop ≤
        ((-B_upper : ℝ) : EReal) := by
  filter_upwards [ae_tendsto_inv_mul_martingaleSum_zero hX_adapt hX_int hZ_L2 hC3,
    ae_sub_eq_martingaleSum_add_sum_condExp hX_adapt hX_int,
    ae_all_iff.mpr hC1] with ω hM htel hdrift
  let u : ℕ → ℝ := fun t ↦
    (t : ℝ)⁻¹ * martingaleSum (fun k ω' ↦ X (k + 1) ω' - P[X (k + 1) | ℱ k] ω') t ω + (-B_upper)
  have hu_lim : Tendsto (fun t : ℕ ↦ (u t : EReal)) atTop (𝓝 ((-B_upper : ℝ) : EReal)) :=
    (continuous_coe_real_ereal.tendsto (-B_upper)).comp
      (by simpa only [zero_add] using hM.add (tendsto_const_nhds (x := -B_upper)))
  have hle : ∀ᶠ t : ℕ in atTop,
      (((t : ℝ)⁻¹ * (X t ω - X 0 ω) : ℝ) : EReal) ≤ (u t : EReal) := by
    refine eventually_atTop.mpr ⟨1, fun t ht ↦ EReal.coe_le_coe_iff.mpr ?_⟩
    have htpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp ht)
    have hsum_le : ∑ k ∈ Finset.range t, P[fun ω' ↦ X (k + 1) ω' - X k ω' | ℱ k] ω ≤
        (t : ℝ) * (-B_upper) :=
      (Finset.sum_le_sum fun k _ ↦ hdrift k).trans_eq (by simp)
    rw [htel t, mul_add]
    have hmul : (t : ℝ)⁻¹ * ∑ k ∈ Finset.range t, P[fun ω' ↦ X (k + 1) ω' - X k ω' | ℱ k] ω ≤
        -B_upper :=
      (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr htpos.le)).trans_eq
        (inv_mul_cancel_left₀ htpos.ne' (-B_upper))
    dsimp only [u]; linarith
  exact (limsup_le_limsup hle).trans_eq hu_lim.limsup_eq

/-- Proposition 2(II) (`prop:convergence_rate`): if the conditional drift satisfies
`-B_lower ≤ 𝔼[X_{t+1} - X_t | ℱ_t]` a.s. for every `t` and the conditional variance series
`∑_t Var[X_{t+1} | ℱ_t] / (t + 1)^2` converges a.s., then
`-B_lower ≤ liminf_{t → ∞} (1 / t) (X_t - X_0)` almost surely. -/
theorem ae_le_liminf_rate_of_condExp_ge {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}
    {B_lower : ℝ}
    (hX_adapt : StronglyAdapted ℱ X) (hX_int : ∀ t, Integrable (X t) P)
    (hZ_L2 : ∀ t, MemLp (fun ω ↦ X (t + 1) ω - P[X (t + 1) | ℱ t] ω) 2 P)
    (hC2 : ∀ t, (fun _ ↦ -B_lower) ≤ᵐ[P] P[fun ω ↦ X (t + 1) ω - X t ω | ℱ t])
    (hC3 : ∀ᵐ ω ∂P, Summable (fun t : ℕ ↦
      P[fun ω' ↦ (X (t + 1) ω' - P[X (t + 1) | ℱ t] ω') ^ 2 | ℱ t] ω / ((t : ℝ) + 1) ^ 2)) :
    ∀ᵐ ω ∂P,
      ((-B_lower : ℝ) : EReal) ≤
        liminf (fun t : ℕ ↦ (((t : ℝ)⁻¹ * (X t ω - X 0 ω) : ℝ) : EReal)) atTop := by
  filter_upwards [ae_tendsto_inv_mul_martingaleSum_zero hX_adapt hX_int hZ_L2 hC3,
    ae_sub_eq_martingaleSum_add_sum_condExp hX_adapt hX_int,
    ae_all_iff.mpr hC2] with ω hM htel hdrift
  let l : ℕ → ℝ := fun t ↦
    (t : ℝ)⁻¹ * martingaleSum (fun k ω' ↦ X (k + 1) ω' - P[X (k + 1) | ℱ k] ω') t ω + (-B_lower)
  have hl_lim : Tendsto (fun t : ℕ ↦ (l t : EReal)) atTop (𝓝 ((-B_lower : ℝ) : EReal)) :=
    (continuous_coe_real_ereal.tendsto (-B_lower)).comp
      (by simpa only [zero_add] using hM.add (tendsto_const_nhds (x := -B_lower)))
  have hge : ∀ᶠ t : ℕ in atTop,
      (l t : EReal) ≤ (((t : ℝ)⁻¹ * (X t ω - X 0 ω) : ℝ) : EReal) := by
    refine eventually_atTop.mpr ⟨1, fun t ht ↦ EReal.coe_le_coe_iff.mpr ?_⟩
    have htpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp ht)
    have hsum_ge : (t : ℝ) * (-B_lower) ≤
        ∑ k ∈ Finset.range t, P[fun ω' ↦ X (k + 1) ω' - X k ω' | ℱ k] ω :=
      (by simp : (t : ℝ) * (-B_lower) = ∑ _k ∈ Finset.range t, (-B_lower)).trans_le
        (Finset.sum_le_sum fun k _ ↦ hdrift k)
    rw [htel t, mul_add]
    have hmul : -B_lower ≤
        (t : ℝ)⁻¹ * ∑ k ∈ Finset.range t, P[fun ω' ↦ X (k + 1) ω' - X k ω' | ℱ k] ω :=
      (inv_mul_cancel_left₀ htpos.ne' (-B_lower)).symm.trans_le
        (mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr htpos.le))
    dsimp only [l]; linarith
  exact hl_lim.liminf_eq.symm.trans_le (liminf_le_liminf hge)

end MartingaleRate

/-! ### Almost-Sure Non-Hitting of Any Fixed Point -/

section NonHitting

private lemma stdGaussian_singleton_eq_zero {d : ℕ} (hd : 0 < d)
    (a : EuclideanSpace ℝ (Fin d)) :
    stdGaussian (EuclideanSpace ℝ (Fin d)) {a} = 0 := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin d))) {a} = 0 := measure_singleton a
  rw [TauCeti.Probability.stdGaussian_eq_withDensity]
  exact withDensity_absolutelyContinuous volume _ hvol

private lemma ae_esChain_cand_ne_point {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (hd : 0 < d)
    {P : Measure Ω} [IsProbabilityMeasure P]
    (p : ESParams) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f)
    (xOpt : EuclideanSpace ℝ (Fin d)) (θ₀ : ESState d)
    {z : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hz : ∀ k, Measurable (z k))
    (hindep : iIndepFun z P)
    (hlaw : ∀ k, HasLaw (z k) (stdGaussian (EuclideanSpace ℝ (Fin d))) P) (t : ℕ) :
    ∀ᵐ ω ∂P, (esChain p f θ₀ z t ω).1 + esSigma (esChain p f θ₀ z t ω) • z t ω ≠ xOpt := by
  let S : Set (ESState d × EuclideanSpace ℝ (Fin d)) :=
    {q | q.1.1 + esSigma q.1 • q.2 = xOpt}
  have hS_meas : MeasurableSet S := by
    have hcont : Continuous (fun q : ESState d × EuclideanSpace ℝ (Fin d) ↦
        q.1.1 + Real.exp q.1.2 • q.2) :=
      (continuous_fst.comp continuous_fst).add
        ((Real.continuous_exp.comp (continuous_snd.comp continuous_fst)).smul continuous_snd)
    have hEq : S = (fun q : ESState d × EuclideanSpace ℝ (Fin d) ↦
        q.1.1 + Real.exp q.1.2 • q.2) ⁻¹' {xOpt} := by
      ext q; simp only [S, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, esSigma_def]
    exact hEq ▸ hcont.measurable (measurableSet_singleton xOpt)
  let φ : ESState d × EuclideanSpace ℝ (Fin d) → ℝ := S.indicator (fun _ ↦ 1)
  have hφ_sm : StronglyMeasurable φ := stronglyMeasurable_const.indicator hS_meas
  have hint : Integrable (fun ω ↦ φ (esChain p f θ₀ z t ω, z t ω)) P :=
    Integrable.of_bound
      (hφ_sm.comp_measurable ((measurable_esChain p hf θ₀ hz t).prodMk (hz t))).aestronglyMeasurable
      1 (ae_of_all P fun _ ↦ by dsimp only [φ]; rw [Set.indicator_apply]; split_ifs <;> norm_num)
  have hslice_zero : ∀ θ : ESState d,
      ∫ y, φ (θ, y) ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = 0 := fun θ ↦ by
    let a : EuclideanSpace ℝ (Fin d) := (esSigma θ)⁻¹ • (xOpt - θ.1)
    have hσ : esSigma θ ≠ 0 := (esSigma_pos θ).ne'
    have hslice_eq : (fun y ↦ φ (θ, y)) = ({a} : Set _).indicator (fun _ ↦ (1 : ℝ)) := by
      ext y
      have hiff : θ.1 + esSigma θ • y = xOpt ↔ y = a :=
        ⟨fun h ↦ by rw [← inv_smul_smul₀ hσ y, eq_sub_of_add_eq' h],
          by rintro rfl; dsimp only [a]; rw [smul_inv_smul₀ hσ, add_sub_cancel]⟩
      simp only [φ, S, Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_singleton_iff, hiff]
    rw [hslice_eq, integral_indicator_const (1 : ℝ) (measurableSet_singleton a),
      Measure.real, stdGaussian_singleton_eq_zero hd a, ENNReal.toReal_zero, zero_smul]
  have hint_zero : ∫ ω, φ (esChain p f θ₀ z t ω, z t ω) ∂P = 0 := by
    rw [← integral_condExp ((esFiltration p hf θ₀ hz).le t),
      integral_congr_ae (condExp_esChain_step_ae_eq p hf θ₀ hz hindep hlaw t hφ_sm hint)]
    simp_rw [hslice_zero]; exact integral_zero Ω ℝ
  have hae_zero : (fun ω ↦ φ (esChain p f θ₀ z t ω, z t ω)) =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg
      (fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) hint).mp hint_zero
  filter_upwards [hae_zero] with ω hω hhit
  have h1 : φ (esChain p f θ₀ z t ω, z t ω) = 1 := Set.indicator_of_mem hhit _
  have h0 : φ (esChain p f θ₀ z t ω, z t ω) = 0 := hω
  linarith

/-- Almost-sure non-hitting of any fixed point `xOpt ∈ ℝ^d` (`d ≥ 1`): if `m_0 ≠ xOpt` and the
perturbations `{z_t}` are i.i.d. `𝒩(0, I_d)`, then almost surely `m_t ≠ xOpt` for all `t ≥ 0`. -/
theorem ae_esChain_ne_point {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (hd : 0 < d)
    {P : Measure Ω} [IsProbabilityMeasure P]
    (p : ESParams) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f)
    {xOpt : EuclideanSpace ℝ (Fin d)} {θ₀ : ESState d} (hθ₀ : θ₀.1 ≠ xOpt)
    {z : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hz : ∀ k, Measurable (z k))
    (hindep : iIndepFun z P)
    (hlaw : ∀ k, HasLaw (z k) (stdGaussian (EuclideanSpace ℝ (Fin d))) P) :
    ∀ᵐ ω ∂P, ∀ t : ℕ, (esChain p f θ₀ z t ω).1 ≠ xOpt := by
  have hcand : ∀ᵐ ω ∂P, ∀ t : ℕ,
      (esChain p f θ₀ z t ω).1 + esSigma (esChain p f θ₀ z t ω) • z t ω ≠ xOpt :=
    ae_all_iff.mpr fun t ↦ ae_esChain_cand_ne_point hd p hf xOpt θ₀ hz hindep hlaw t
  filter_upwards [hcand] with ω hω t
  induction t with
  | zero => simpa only [esChain_zero] using hθ₀
  | succ t ih => rw [esChain_succ, esNext_fst]; split_ifs <;> [exact hω t; exact ih]

/-- Almost-sure invariance of `esStateZero d = {θ | θ.1 ≠ 0}` along the `(1+1)`-ES Markov chain
for `d ≥ 1`. -/
theorem ae_esChain_mem_esStateZero {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (hd : 0 < d)
    {P : Measure Ω} [IsProbabilityMeasure P]
    (p : ESParams) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f)
    {θ₀ : ESState d} (hθ₀ : θ₀ ∈ esStateZero d)
    {z : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hz : ∀ k, Measurable (z k))
    (hindep : iIndepFun z P)
    (hlaw : ∀ k, HasLaw (z k) (stdGaussian (EuclideanSpace ℝ (Fin d))) P) :
    ∀ᵐ ω ∂P, ∀ t : ℕ, esChain p f θ₀ z t ω ∈ esStateZero d := by
  filter_upwards [ae_esChain_ne_point hd p hf (mem_esStateZero.mp hθ₀) hz hindep hlaw] with ω hω t
  exact mem_esStateZero.mpr (hω t)

end NonHitting

/-! ### Proposition 3: Equivalence Between `h ∈ 𝒯^γ(f)` and `f`, and `f`-to-Norm Rate -/

section PropFNorm

/-- Deterministic trajectory equivalence for `h ∈ 𝒯^γ(f)` started inside the `γ`-sublevel set
(combining Proposition 1(1), (2), and (3)). -/
theorem esPath_classT_eq {d : ℕ} {γ : ℝ}
    {f h : EuclideanSpace ℝ (Fin d) → ℝ} {xOpt : EuclideanSpace ℝ (Fin d)}
    (hh : h ∈ classT γ f) (hxOpt : ∀ x, x ≠ xOpt → h xOpt < h x)
    (p : ESParams) {θ₀ : ESState d} (hγ : h (esTranslateState xOpt θ₀).1 ≤ γ)
    (z : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    esPath p h (esTranslateState xOpt θ₀) z t =
      esTranslateState xOpt (esPath p f θ₀ z t) := by
  obtain ⟨_, g, xOpt', hg, hmin', hsub, heq⟩ := mem_classT.mp hh
  have hxEq : xOpt' = xOpt := by
    by_contra hne; linarith [hxOpt xOpt' hne, hmin' xOpt (Ne.symm hne)]
  rw [hxEq] at hsub heq
  let fTrans : EuclideanSpace ℝ (Fin d) → ℝ := g ∘ fun x ↦ f (x - xOpt)
  let θTilde₀ : ESState d := esTranslateState xOpt θ₀
  have hsub_iff : ∀ x, h x ≤ γ ↔ fTrans x ≤ γ := fun x ↦ by
    simpa only [fTrans, Function.comp_apply, Set.mem_ofPred_eq] using Set.ext_iff.mp hsub x
  have hθTilde_le : fTrans θTilde₀.1 ≤ γ := (hsub_iff θTilde₀.1).mp hγ
  have h1 : esPath p h θTilde₀ z t = esPath p fTrans θTilde₀ z t := by
    refine esPath_eq_of_eq_on_sublevel p ?_ ?_ z t
    · intro x hx; exact heq x ((hsub_iff x).mpr (hx.trans hθTilde_le))
    · intro x hx
      by_cases hxγ : h x ≤ γ
      · rw [heq x hxγ]; exact hx
      · exact hθTilde_le.trans_lt (not_le.mp hxγ)
  exact h1.trans ((esPath_comp_strictMono p hg θTilde₀ z t).trans
    (esPath_comp_sub p f xOpt θ₀ z t))

/-- Markov-chain equivalence for `h ∈ 𝒯^γ(f)` started inside the `γ`-sublevel set. -/
theorem esChain_classT_eq {Ω : Type*} {d : ℕ} {γ : ℝ}
    {f h : EuclideanSpace ℝ (Fin d) → ℝ} {xOpt : EuclideanSpace ℝ (Fin d)}
    (hh : h ∈ classT γ f) (hxOpt : ∀ x, x ≠ xOpt → h xOpt < h x)
    (p : ESParams) {θ₀ : ESState d} (hγ : h (esTranslateState xOpt θ₀).1 ≤ γ)
    (z : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    esChain p h (esTranslateState xOpt θ₀) z t ω =
      esTranslateState xOpt (esChain p f θ₀ z t ω) := by
  rw [esChain_def, esChain_def]
  exact esPath_classT_eq hh hxOpt p hγ (fun k ↦ z k ω) t

/-- Pointwise equality of logarithmic distance rates for `h ∈ 𝒯^γ(f)` at `xOpt` and `f` at `0`. -/
lemma logDistRate_classT_eq {Ω : Type*} {d : ℕ} {γ : ℝ}
    {f h : EuclideanSpace ℝ (Fin d) → ℝ} {xOpt : EuclideanSpace ℝ (Fin d)}
    (hh : h ∈ classT γ f) (hxOpt : ∀ x, x ≠ xOpt → h xOpt < h x)
    (p : ESParams) {θ₀ : ESState d} (hγ : h (esTranslateState xOpt θ₀).1 ≤ γ)
    (z : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    logDistRate (fun k ↦ (esChain p h (esTranslateState xOpt θ₀) z k ω).1) xOpt t =
      logDistRate (fun k ↦ (esChain p f θ₀ z k ω).1) 0 t := by
  rw [logDistRate_def, logDistRate_def]
  simp only [esChain_classT_eq hh hxOpt p hγ z _ ω, esTranslateState_fst, add_sub_cancel_right,
    sub_zero]

/-- Proposition 3 (`prop:f-norm`, Eq. `eq:liminf`): almost-sure equality of the `liminf`
logarithmic distance rates of `h ∈ 𝒯^γ(f)` and `f`. -/
theorem prop_f_norm_liminf {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {γ : ℝ}
    {P : Measure Ω}
    {f h : EuclideanSpace ℝ (Fin d) → ℝ} {xOpt : EuclideanSpace ℝ (Fin d)}
    (hh : h ∈ classT γ f) (hxOpt : ∀ x, x ≠ xOpt → h xOpt < h x)
    (p : ESParams) {θ₀ : ESState d} (hγ : h (esTranslateState xOpt θ₀).1 ≤ γ)
    (z : ℕ → Ω → EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂P,
      liminf (fun t ↦ logDistRate
        (fun k ↦ (esChain p h (esTranslateState xOpt θ₀) z k ω).1) xOpt t) atTop =
      liminf (fun t ↦ logDistRate (fun k ↦ (esChain p f θ₀ z k ω).1) 0 t) atTop := by
  refine ae_of_all P fun ω ↦ ?_
  simp_rw [logDistRate_classT_eq hh hxOpt p hγ z _ ω]

private lemma limsup_ereal_le_of_le_add_tendsto_zero {a b ε : ℕ → ℝ}
    (hle : ∀ᶠ t in atTop, b t ≤ a t + ε t) (hε : Tendsto ε atTop (𝓝 0)) :
    limsup (fun t ↦ (b t : EReal)) atTop ≤ limsup (fun t ↦ (a t : EReal)) atTop := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨r₁, hr₁a, hr₁b⟩ := EReal.exists_between_coe_real hlt
  obtain ⟨r₂, hr₂₁, hr₂b⟩ := EReal.exists_between_coe_real hr₁b
  have hδ : 0 < r₂ - r₁ := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hr₂₁)
  have ha_ev : ∀ᶠ t in atTop, a t < r₁ :=
    (eventually_lt_of_limsup_lt hr₁a).mono fun _ ht ↦ EReal.coe_lt_coe_iff.mp ht
  have hb_ev : ∀ᶠ t in atTop, (b t : EReal) ≤ (r₂ : EReal) := by
    filter_upwards [hle, ha_ev, hε.eventually (gt_mem_nhds hδ)] with t ht ha hεt
    exact EReal.coe_le_coe_iff.mpr (by linarith)
  exact not_lt.mpr (limsup_le_of_le (by isBoundedDefault) hb_ev) hr₂b

private lemma log_norm_ratio_sub_half_log_obj_bounds {d : ℕ} {L U : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : SatisfiesAsm1 L U f)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) (hy : y ≠ 0) :
    Real.log (‖x‖ / ‖y‖) - (1 / 2) * Real.log (U / L) ≤ (1 / 2) * Real.log (f x / f y) ∧
      (1 / 2) * Real.log (f x / f y) ≤ Real.log (‖x‖ / ‖y‖) + (1 / 2) * Real.log (U / L) := by
  have hL : 0 < L := hf.L_pos
  have hU : 0 < U := hf.U_pos
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hfx : 0 < f x := hf.pos_of_ne_zero x hx
  have hfy : 0 < f y := hf.pos_of_ne_zero y hy
  have hlo : (L / U) * (‖x‖ / ‖y‖) ^ 2 ≤ f x / f y := by
    have hdiv := div_le_div₀ (by positivity) (hf.half_L_mul_norm_sq_le x) hfy
      (hf.le_half_U_mul_norm_sq y)
    have heq : (L / 2 * ‖x‖ ^ 2) / (U / 2 * ‖y‖ ^ 2) = (L / U) * (‖x‖ / ‖y‖) ^ 2 := by
      field_simp [hU.ne', hny.ne']
    linarith
  have hhi : f x / f y ≤ (U / L) * (‖x‖ / ‖y‖) ^ 2 := by
    have hdiv := div_le_div₀ (by positivity) (hf.le_half_U_mul_norm_sq x)
      (by positivity : 0 < L / 2 * ‖y‖ ^ 2) (hf.half_L_mul_norm_sq_le y)
    have heq : (U / 2 * ‖x‖ ^ 2) / (L / 2 * ‖y‖ ^ 2) = (U / L) * (‖x‖ / ‖y‖) ^ 2 := by
      field_simp [hL.ne', hny.ne']
    linarith
  have hlog_lo := Real.log_le_log (by positivity) hlo
  have hlog_hi := Real.log_le_log (by positivity) hhi
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_ofNat] at hlog_lo hlog_hi
  have hlog_inv : Real.log (L / U) = -Real.log (U / L) := by
    rw [Real.log_div hL.ne' hU.ne', Real.log_div hU.ne' hL.ne']; ring
  rw [hlog_inv] at hlog_lo
  constructor <;> linarith

/-- Deterministic `f`-to-norm equivalence of `limsup` rates under Assumption 1 along any
non-vanishing trajectory `m : ℕ → ℝ^d`. -/
theorem limsup_logDistRate_eq_limsup_log_obj {d : ℕ} {L U : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : SatisfiesAsm1 L U f)
    {m : ℕ → EuclideanSpace ℝ (Fin d)} (hm : ∀ t, m t ≠ 0) :
    limsup (fun t ↦ logDistRate m 0 t) atTop =
      limsup (fun t : ℕ ↦
        (((2 * (t : ℝ))⁻¹ * Real.log (f (m t) / f (m 0)) : ℝ) : EReal)) atTop := by
  let a : ℕ → ℝ := fun t ↦ (t : ℝ)⁻¹ * Real.log (‖m t‖ / ‖m 0‖)
  let b : ℕ → ℝ := fun t ↦ (2 * (t : ℝ))⁻¹ * Real.log (f (m t) / f (m 0))
  let ε : ℕ → ℝ := fun t ↦ (2 * (t : ℝ))⁻¹ * Real.log (U / L)
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    have hinv : Tendsto (fun t : ℕ ↦ (2 * (t : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two)
    simpa only [ε, zero_mul] using hinv.mul (tendsto_const_nhds (x := Real.log (U / L)))
  have hbounds : ∀ t : ℕ, a t - ε t ≤ b t ∧ b t ≤ a t + ε t := fun t ↦ by
    have hlog := log_norm_ratio_sub_half_log_obj_bounds hf (hm t) (hm 0)
    have ht_nn : (0 : ℝ) ≤ (t : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg t)
    have hhalf : (2 * (t : ℝ))⁻¹ = (t : ℝ)⁻¹ * (1 / 2) := by rw [mul_inv, one_div, mul_comm]
    dsimp only [a, b, ε]; rw [hhalf]
    constructor <;> nlinarith [hlog.1, hlog.2]
  have ha_eq : (fun t ↦ logDistRate m 0 t) = fun t ↦ (a t : EReal) := by
    ext t; simp only [logDistRate_def, a, sub_zero]
  rw [ha_eq]
  exact le_antisymm
    (limsup_ereal_le_of_le_add_tendsto_zero
      (Eventually.of_forall fun t ↦ by linarith [(hbounds t).1]) hε_lim)
    (limsup_ereal_le_of_le_add_tendsto_zero
      (Eventually.of_forall fun t ↦ (hbounds t).2) hε_lim)

/-- Proposition 3 (`prop:f-norm`, Eq. `eq:limsup`): almost-sure equality of the `limsup`
logarithmic distance rate of `h ∈ 𝒯^γ(f)` and half the `limsup` logarithmic objective-value rate
of `f`. -/
theorem prop_f_norm_limsup {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (hd : 0 < d)
    {L U γ : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {f h : EuclideanSpace ℝ (Fin d) → ℝ} {xOpt : EuclideanSpace ℝ (Fin d)}
    (hf : SatisfiesAsm1 L U f)
    (hh : h ∈ classT γ f) (hxOpt : ∀ x, x ≠ xOpt → h xOpt < h x)
    (p : ESParams) {θ₀ : ESState d} (hθ₀ : θ₀.1 ≠ 0)
    (hγ : h (esTranslateState xOpt θ₀).1 ≤ γ)
    {z : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hz : ∀ k, Measurable (z k))
    (hindep : iIndepFun z P)
    (hlaw : ∀ k, HasLaw (z k) (stdGaussian (EuclideanSpace ℝ (Fin d))) P) :
    ∀ᵐ ω ∂P,
      limsup (fun t ↦ logDistRate
        (fun k ↦ (esChain p h (esTranslateState xOpt θ₀) z k ω).1) xOpt t) atTop =
      limsup (fun t : ℕ ↦
        (((2 * (t : ℝ))⁻¹ *
          Real.log (f (esChain p f θ₀ z t ω).1 / f θ₀.1) : ℝ) : EReal)) atTop := by
  filter_upwards [ae_esChain_ne_point hd p hf.measurable hθ₀ hz hindep hlaw] with ω hω
  simp_rw [logDistRate_classT_eq hh hxOpt p hγ z _ ω]
  simpa only [esChain_zero] using limsup_logDistRate_eq_limsup_log_obj hf hω

/-- Proposition 3 (`prop:f-norm`): combined almost-sure `limsup` (`f`-to-norm) and `liminf`
(invariance) identities for `h ∈ 𝒯^γ(f)` started at `S(θ₀)` inside the `γ`-sublevel set. -/
theorem prop_f_norm {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (hd : 0 < d)
    {L U γ : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {f h : EuclideanSpace ℝ (Fin d) → ℝ} {xOpt : EuclideanSpace ℝ (Fin d)}
    (hf : SatisfiesAsm1 L U f)
    (hh : h ∈ classT γ f) (hxOpt : ∀ x, x ≠ xOpt → h xOpt < h x)
    (p : ESParams) {θ₀ : ESState d} (hθ₀ : θ₀.1 ≠ 0)
    (hγ : h (esTranslateState xOpt θ₀).1 ≤ γ)
    {z : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hz : ∀ k, Measurable (z k))
    (hindep : iIndepFun z P)
    (hlaw : ∀ k, HasLaw (z k) (stdGaussian (EuclideanSpace ℝ (Fin d))) P) :
    ∀ᵐ ω ∂P,
      limsup (fun t ↦ logDistRate
        (fun k ↦ (esChain p h (esTranslateState xOpt θ₀) z k ω).1) xOpt t) atTop =
      limsup (fun t : ℕ ↦
        (((2 * (t : ℝ))⁻¹ *
          Real.log (f (esChain p f θ₀ z t ω).1 / f θ₀.1) : ℝ) : EReal)) atTop ∧
      liminf (fun t ↦ logDistRate
        (fun k ↦ (esChain p h (esTranslateState xOpt θ₀) z k ω).1) xOpt t) atTop =
      liminf (fun t ↦ logDistRate (fun k ↦ (esChain p f θ₀ z k ω).1) 0 t) atTop := by
  filter_upwards [prop_f_norm_limsup hd hf hh hxOpt p hθ₀ hγ hz hindep hlaw,
    prop_f_norm_liminf (P := P) hh hxOpt p hγ z] with ω hsup hinf
  exact ⟨hsup, hinf⟩

end PropFNorm

end Papers.arxiv_2209_12467
