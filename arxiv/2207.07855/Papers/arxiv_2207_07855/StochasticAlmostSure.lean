module

/- Source paper attribution (adapted work):
   Adapted from: Alexander Fradkov, "Dynamics and Stability under Iterated Sanctions and
   Counter-sanctions", arXiv:2207.07855 (2022-07-16), https://arxiv.org/abs/2207.07855.
   Copyright (c) 2022 Alexander Fradkov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (see
   Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source
   preprint; no endorsement by the original author is implied.
-/

public import Papers.arxiv_2207_07855.StochasticStability

import Mathlib.Probability.StrongLaw

/-!
# Almost-Sure Divergence and Unilateral Gain Escalation

Formalization of Section 4 of Alexander Fradkov, *Dynamics and Stability under Iterated Sanctions
and Counter-sanctions*, `arXiv:2207.07855` (`main.tex`,
lines 222–231): probability-one divergence via the strong law of large numbers when the total
log-Lyapunov exponent is positive, and unilateral gain escalation for either opponent under
bounded error perturbations.

## Main declarations

- **Almost-sure divergence via the strong law of large numbers**:
  - `Papers.arxiv_2207_07855.ae_tendsto_atTop_of_log_integral_pos`,
    `Papers.arxiv_2207_07855.ae_tendsto_abs_atTop_of_log_integral_pos`.
- **Unilateral gain escalation with simultaneous mean-square and almost-sure divergence**:
  - `Papers.arxiv_2207_07855.exists_alpha_ae_and_meanSquare_divergence_of_bounded_noise`,
    `Papers.arxiv_2207_07855.exists_beta_ae_and_meanSquare_divergence_of_bounded_noise`.
-/

public section

namespace Papers.arxiv_2207_07855

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

section AlmostSureDivergence

private lemma tendsto_atTop_of_odd_even_succ_ae {α : Type*} {f : ℕ → α} {l : Filter α}
    (hodd : Tendsto (fun k ↦ f (2 * k + 1)) atTop l)
    (heven : Tendsto (fun k ↦ f (2 * k + 2)) atTop l) :
    Tendsto f atTop l := by
  rw [← tendsto_add_atTop_iff_nat 1, Filter.tendsto_iff_eventually]
  intro p hp
  obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp (hodd.eventually hp)
  obtain ⟨K₂, hK₂⟩ := Filter.eventually_atTop.mp (heven.eventually hp)
  refine Filter.eventually_atTop.mpr ⟨2 * max K₁ K₂, fun n hn ↦ ?_⟩
  rcases Nat.even_or_odd' n with ⟨k, hk | hk⟩
  · have hk1 : K₁ ≤ k := by omega
    have heq : n + 1 = 2 * k + 1 := by omega
    rw [heq]; exact hK₁ k hk1
  · have hk2 : K₂ ≤ k := by omega
    have heq : n + 1 = 2 * k + 2 := by omega
    rw [heq]; exact hK₂ k hk2

private lemma ae_tendsto_abs_prod_atTop {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : ℕ → Ω → ℝ} {f₀ g₀ : Ω → ℝ}
    (hf_indep : Pairwise (Function.onFun (· ⟂ᵢ[μ] ·) f))
    (hg_indep : Pairwise (Function.onFun (· ⟂ᵢ[μ] ·) g))
    (hf_ident : ∀ j, IdentDistrib (f j) f₀ μ μ) (hg_ident : ∀ j, IdentDistrib (g j) g₀ μ μ)
    (hf₀_ne : ∀ᵐ ω ∂μ, f₀ ω ≠ 0) (hg₀_ne : ∀ᵐ ω ∂μ, g₀ ω ≠ 0)
    (hf₀_int : Integrable (fun ω ↦ Real.log |f₀ ω|) μ)
    (hg₀_int : Integrable (fun ω ↦ Real.log |g₀ ω|) μ)
    (hpos : 0 < (∫ ω, Real.log |f₀ ω| ∂μ) + ∫ ω, Real.log |g₀ ω| ∂μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun k ↦ |∏ j ∈ Finset.range k, f j ω * g j ω|) atTop atTop := by
  let φ : ℝ → ℝ := fun x ↦ Real.log |x|
  have hφ : Measurable φ := Real.measurable_log.comp continuous_abs.measurable
  let Lf : ℕ → Ω → ℝ := fun j ω ↦ φ (f j ω)
  let Lg : ℕ → Ω → ℝ := fun j ω ↦ φ (g j ω)
  have hLf0 : IdentDistrib (Lf 0) (fun ω ↦ φ (f₀ ω)) μ μ := (hf_ident 0).comp hφ
  have hLg0 : IdentDistrib (Lg 0) (fun ω ↦ φ (g₀ ω)) μ μ := (hg_ident 0).comp hφ
  have hLf_slln : ∀ᵐ ω ∂μ, Tendsto (fun k : ℕ ↦ (∑ j ∈ Finset.range k, Lf j ω) / k) atTop
      (𝓝 (∫ ω, Real.log |f₀ ω| ∂μ)) := by
    rw [← hLf0.integral_eq]
    exact strong_law_ae_real Lf (hLf0.integrable_iff.mpr hf₀_int)
      (fun i j hij ↦ (hf_indep hij).comp hφ hφ)
      fun j ↦ ((hf_ident j).trans (hf_ident 0).symm).comp hφ
  have hLg_slln : ∀ᵐ ω ∂μ, Tendsto (fun k : ℕ ↦ (∑ j ∈ Finset.range k, Lg j ω) / k) atTop
      (𝓝 (∫ ω, Real.log |g₀ ω| ∂μ)) := by
    rw [← hLg0.integral_eq]
    exact strong_law_ae_real Lg (hLg0.integrable_iff.mpr hg₀_int)
      (fun i j hij ↦ (hg_indep hij).comp hφ hφ)
      fun j ↦ ((hg_ident j).trans (hg_ident 0).symm).comp hφ
  have hf_ne : ∀ᵐ ω ∂μ, ∀ j, f j ω ≠ 0 := ae_all_iff.mpr fun j ↦
    (hf_ident j).symm.ae_snd (p := fun x : ℝ ↦ x ≠ 0) (measurableSet_singleton (0 : ℝ)).compl hf₀_ne
  have hg_ne : ∀ᵐ ω ∂μ, ∀ j, g j ω ≠ 0 := ae_all_iff.mpr fun j ↦
    (hg_ident j).symm.ae_snd (p := fun x : ℝ ↦ x ≠ 0) (measurableSet_singleton (0 : ℝ)).compl hg₀_ne
  filter_upwards [hLf_slln, hLg_slln, hf_ne, hg_ne] with ω hωf hωg hωf_ne hωg_ne
  have hsum : Tendsto (fun k : ℕ ↦ (∑ j ∈ Finset.range k, (Lf j ω + Lg j ω)) / k) atTop
      (𝓝 ((∫ ω, Real.log |f₀ ω| ∂μ) + ∫ ω, Real.log |g₀ ω| ∂μ)) := by
    have heq : (fun k : ℕ ↦ (∑ j ∈ Finset.range k, (Lf j ω + Lg j ω)) / k) =
        fun k : ℕ ↦ (∑ j ∈ Finset.range k, Lf j ω) / k +
          (∑ j ∈ Finset.range k, Lg j ω) / k := by
      ext k; rw [Finset.sum_add_distrib, add_div]
    rw [heq]; exact hωf.add hωg
  have hmul_lim :
      Tendsto (fun k : ℕ ↦ ((∑ j ∈ Finset.range k, (Lf j ω + Lg j ω)) / k) * (k : ℝ))
        atTop atTop := hsum.pos_mul_atTop hpos tendsto_natCast_atTop_atTop
  have hlog_eq : ∀ k : ℕ, Real.log |∏ j ∈ Finset.range k, f j ω * g j ω| =
      ∑ j ∈ Finset.range k, (Lf j ω + Lg j ω) := by
    intro k
    rw [Real.log_abs, Real.log_prod (fun j _ ↦ mul_ne_zero (hωf_ne j) (hωg_ne j))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.log_mul (hωf_ne j) (hωg_ne j), ← Real.log_abs (f j ω), ← Real.log_abs (g j ω)]
  have hlog_lim :
      Tendsto (fun k : ℕ ↦ Real.log |∏ j ∈ Finset.range k, f j ω * g j ω|) atTop atTop := by
    refine hmul_lim.congr' ?_
    filter_upwards [Ici_mem_atTop 1] with k hk
    have hk1 : 1 ≤ k := hk
    rw [hlog_eq k, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]
  have hexp_eq : (fun k : ℕ ↦ |∏ j ∈ Finset.range k, f j ω * g j ω|) =
      fun k : ℕ ↦ Real.exp (Real.log |∏ j ∈ Finset.range k, f j ω * g j ω|) := by
    ext k
    exact (Real.exp_log (abs_pos.mpr
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ mul_ne_zero (hωf_ne j) (hωg_ne j)))).symm
  rw [hexp_eq]; exact Real.tendsto_exp_atTop.comp hlog_lim

private lemma ae_tendsto_abs_odd_even_of_log_integral_pos {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {α β : ℝ} {ξ η v w : ℕ → Ω → ℝ} {v₁ w₁ : ℝ}
    (hindep : iIndepFun (stochasticNoiseFamily ξ η) μ)
    (hident : ∀ n ≥ 1, IdentDistrib (ξ n) (ξ 1) μ μ ∧ IdentDistrib (η n) (η 1) μ μ)
    (hne_x : ∀ᵐ ω ∂μ, α + ξ 1 ω ≠ 0) (hne_y : ∀ᵐ ω ∂μ, β + η 1 ω ≠ 0)
    (hint_x : Integrable (fun ω ↦ Real.log |α + ξ 1 ω|) μ)
    (hint_y : Integrable (fun ω ↦ Real.log |β + η 1 ω|) μ)
    (hlog_pos : 0 < (∫ ω, Real.log |α + ξ 1 ω| ∂μ) + ∫ ω, Real.log |β + η 1 ω| ∂μ)
    (hsys : IsStochasticIncrementSystem α β ξ η v w)
    (hv₁ : v 1 = fun _ ↦ v₁) (hw₁ : w 1 = fun _ ↦ w₁) :
    (v₁ ≠ 0 → ∀ᵐ ω ∂μ, Tendsto (fun k ↦ |v (2 * k + 1) ω|) atTop atTop) ∧
    (w₁ ≠ 0 → ∀ᵐ ω ∂μ, Tendsto (fun k ↦ |v (2 * k + 2) ω|) atTop atTop) := by
  have hadd_x : Measurable (fun x : ℝ ↦ α + x) := measurable_id.const_add α
  have hadd_y : Measurable (fun y : ℝ ↦ β + y) := measurable_id.const_add β
  have hprod : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → ∀ᵐ ω ∂μ,
      Tendsto (fun k ↦ |∏ j ∈ Finset.range k, (α + ξ (2 * j + a) ω) * (β + η (2 * j + b) ω)|)
        atTop atTop := by
    intro a b ha hb
    refine ae_tendsto_abs_prod_atTop (f₀ := fun ω ↦ α + ξ 1 ω) (g₀ := fun ω ↦ β + η 1 ω)
      ?_ ?_ ?_ ?_ hne_x hne_y hint_x hint_y hlog_pos
    · intro i j hij; exact (hindep.indepFun (show (true, 2 * i + a - 1) ≠ (true, 2 * j + a - 1) by
        intro heq; simp only [Prod.mk.injEq, true_and] at heq; exact hij (by omega))).comp
        hadd_x hadd_x |>.congr
        (Eventually.of_forall fun ω ↦ by simp [show 2 * i + a - 1 + 1 = 2 * i + a by omega])
        (Eventually.of_forall fun ω ↦ by simp [show 2 * j + a - 1 + 1 = 2 * j + a by omega])
    · intro i j hij; exact (hindep.indepFun (show (false, 2 * i + b - 1) ≠ (false, 2 * j + b - 1) by
        intro heq; simp only [Prod.mk.injEq, true_and] at heq; exact hij (by omega))).comp
        hadd_y hadd_y |>.congr
        (Eventually.of_forall fun ω ↦ by simp [show 2 * i + b - 1 + 1 = 2 * i + b by omega])
        (Eventually.of_forall fun ω ↦ by simp [show 2 * j + b - 1 + 1 = 2 * j + b by omega])
    · exact fun j ↦ (hident (2 * j + a) (by omega)).1.comp hadd_x
    · exact fun j ↦ (hident (2 * j + b) (by omega)).2.comp hadd_y
  refine ⟨fun hv1_ne ↦ ?_, fun hw1_ne ↦ ?_⟩
  · filter_upwards [hprod 2 1 (by omega) le_rfl] with ω hω
    have heq : (fun k ↦ |v (2 * k + 1) ω|) =
        fun k ↦ |∏ j ∈ Finset.range k, (α + ξ (2 * j + 2) ω) * (β + η (2 * j + 1) ω)| * |v₁| := by
      ext k; rw [(isStochasticIncrementSystem_two_mul_add_one hsys k ω).1, hv₁, abs_mul]
    rw [heq]; exact hω.atTop_mul_const (abs_pos.mpr hv1_ne)
  · filter_upwards [hprod 3 2 (by omega) (by omega), hne_x] with ω hω hω_ne
    have heq : (fun k ↦ |v (2 * k + 2) ω|) =
        fun k ↦ |∏ j ∈ Finset.range k, (α + ξ (2 * j + 3) ω) * (β + η (2 * j + 2) ω)| *
          (|α + ξ 1 ω| * |w₁|) := by
      ext k; rw [(isStochasticIncrementSystem_two_mul_add_two hsys k ω).1, hw₁, abs_mul, abs_mul]
      ring
    rw [heq]; exact hω.atTop_mul_const (mul_pos (abs_pos.mpr hω_ne) (abs_pos.mpr hw1_ne))

private lemma iIndepFun_stochasticNoiseFamily_symm {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ξ η : ℕ → Ω → ℝ}
    (hindep : iIndepFun (stochasticNoiseFamily ξ η) μ) :
    iIndepFun (stochasticNoiseFamily η ξ) μ := by
  let e : Bool × ℕ → Bool × ℕ := Prod.map Bool.not id
  have he_inv : Function.LeftInverse e e := by
    intro p; rcases p with ⟨b, k⟩; cases b <;> rfl
  have hcomp : (fun p ↦ stochasticNoiseFamily ξ η (e p)) = stochasticNoiseFamily η ξ := by
    ext p ω; rcases p with ⟨b, k⟩; cases b <;> simp [e]
  rw [← hcomp]; exact hindep.precomp he_inv.injective

/-- Almost-sure divergence via the strong law of large numbers: under mutually independent i.i.d.
noise sequences with `α + ξ 1 ≠ 0` a.s., `β + η 1 ≠ 0` a.s., integrable log-gains, and positive
total log-Lyapunov exponent `0 < ∫ log |α + ξ 1| + ∫ log |β + η 1|`, every solution with
deterministic nonzero initial increment `(v₁, w₁)` satisfies `max |v n ω| |w n ω| → ∞` almost
surely. -/
theorem ae_tendsto_atTop_of_log_integral_pos {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {α β : ℝ} {ξ η v w : ℕ → Ω → ℝ} {v₁ w₁ : ℝ}
    (hindep : iIndepFun (stochasticNoiseFamily ξ η) μ)
    (hident : ∀ n ≥ 1, IdentDistrib (ξ n) (ξ 1) μ μ ∧ IdentDistrib (η n) (η 1) μ μ)
    (hne_x : ∀ᵐ ω ∂μ, α + ξ 1 ω ≠ 0) (hne_y : ∀ᵐ ω ∂μ, β + η 1 ω ≠ 0)
    (hint_x : Integrable (fun ω ↦ Real.log |α + ξ 1 ω|) μ)
    (hint_y : Integrable (fun ω ↦ Real.log |β + η 1 ω|) μ)
    (hlog_pos : 0 < (∫ ω, Real.log |α + ξ 1 ω| ∂μ) + ∫ ω, Real.log |β + η 1 ω| ∂μ)
    (hsys : IsStochasticIncrementSystem α β ξ η v w)
    (hv₁ : v 1 = fun _ ↦ v₁) (hw₁ : w 1 = fun _ ↦ w₁)
    (hne : v₁ ≠ 0 ∨ w₁ ≠ 0) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ max |v n ω| |w n ω|) atTop atTop := by
  have hv_oe := ae_tendsto_abs_odd_even_of_log_integral_pos hindep hident
    hne_x hne_y hint_x hint_y hlog_pos hsys hv₁ hw₁
  have hw_oe := ae_tendsto_abs_odd_even_of_log_integral_pos
    (iIndepFun_stochasticNoiseFamily_symm hindep)
    (fun n hn ↦ ⟨(hident n hn).2, (hident n hn).1⟩)
    hne_y hne_x hint_y hint_x (by linarith) hsys.symm hw₁ hv₁
  rcases hne with hv1_ne | hw1_ne
  · filter_upwards [hv_oe.1 hv1_ne, hw_oe.2 hv1_ne] with ω hodd heven
    exact tendsto_atTop_of_odd_even_succ_ae
      (tendsto_atTop_mono (fun _ ↦ le_max_left _ _) hodd)
      (tendsto_atTop_mono (fun _ ↦ le_max_right _ _) heven)
  · filter_upwards [hw_oe.1 hw1_ne, hv_oe.2 hw1_ne] with ω hodd heven
    exact tendsto_atTop_of_odd_even_succ_ae
      (tendsto_atTop_mono (fun _ ↦ le_max_right _ _) hodd)
      (tendsto_atTop_mono (fun _ ↦ le_max_left _ _) heven)

/-- Coordinatewise almost-sure divergence: under the same hypotheses as
`Papers.arxiv_2207_07855.ae_tendsto_atTop_of_log_integral_pos` and with both `v₁ ≠ 0` and
`w₁ ≠ 0`, almost surely both `|v n ω| → ∞` and `|w n ω| → ∞`. -/
theorem ae_tendsto_abs_atTop_of_log_integral_pos {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {α β : ℝ} {ξ η v w : ℕ → Ω → ℝ} {v₁ w₁ : ℝ}
    (hindep : iIndepFun (stochasticNoiseFamily ξ η) μ)
    (hident : ∀ n ≥ 1, IdentDistrib (ξ n) (ξ 1) μ μ ∧ IdentDistrib (η n) (η 1) μ μ)
    (hne_x : ∀ᵐ ω ∂μ, α + ξ 1 ω ≠ 0) (hne_y : ∀ᵐ ω ∂μ, β + η 1 ω ≠ 0)
    (hint_x : Integrable (fun ω ↦ Real.log |α + ξ 1 ω|) μ)
    (hint_y : Integrable (fun ω ↦ Real.log |β + η 1 ω|) μ)
    (hlog_pos : 0 < (∫ ω, Real.log |α + ξ 1 ω| ∂μ) + ∫ ω, Real.log |β + η 1 ω| ∂μ)
    (hsys : IsStochasticIncrementSystem α β ξ η v w)
    (hv₁ : v 1 = fun _ ↦ v₁) (hw₁ : w 1 = fun _ ↦ w₁)
    (hv1_ne : v₁ ≠ 0) (hw1_ne : w₁ ≠ 0) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ |v n ω|) atTop atTop ∧ Tendsto (fun n ↦ |w n ω|) atTop atTop := by
  have hv_oe := ae_tendsto_abs_odd_even_of_log_integral_pos hindep hident
    hne_x hne_y hint_x hint_y hlog_pos hsys hv₁ hw₁
  have hw_oe := ae_tendsto_abs_odd_even_of_log_integral_pos
    (iIndepFun_stochasticNoiseFamily_symm hindep)
    (fun n hn ↦ ⟨(hident n hn).2, (hident n hn).1⟩)
    hne_y hne_x hint_y hint_x (by linarith) hsys.symm hw₁ hv₁
  filter_upwards [hv_oe.1 hv1_ne, hv_oe.2 hw1_ne, hw_oe.1 hw1_ne, hw_oe.2 hv1_ne]
    with ω hv_odd hv_even hw_odd hw_even
  exact ⟨tendsto_atTop_of_odd_even_succ_ae hv_odd hv_even,
    tendsto_atTop_of_odd_even_succ_ae hw_odd hw_even⟩

/-- Unilateral gain escalation for the first opponent: for measurable, mutually independent,
identically distributed square-integrable noise sequences with zero means, second moments `σxSq`
and `σySq`, almost-sure bound `|ξ 1| ≤ M`, `β + η 1 ≠ 0` a.s., integrable `log |β + η 1|`, and
`0 < β`, there exists `α₀ > 0` such that for every `α > α₀`, every deterministic nonzero initial
increment `(v₁, w₁)` diverges both in mean square and almost surely. -/
theorem exists_alpha_ae_and_meanSquare_divergence_of_bounded_noise {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {β σxSq σySq M : ℝ} {ξ η : ℕ → Ω → ℝ} (hβ : 0 < β)
    (hmeas : ∀ n ≥ 1, Measurable (ξ n) ∧ Measurable (η n))
    (hmem_x : MemLp (ξ 1) 2 μ) (hmem_y : MemLp (η 1) 2 μ)
    (hmean_x : ∫ ω, ξ 1 ω ∂μ = 0) (hmean_y : ∫ ω, η 1 ω ∂μ = 0)
    (hsq_x : ∫ ω, ξ 1 ω ^ 2 ∂μ = σxSq) (hsq_y : ∫ ω, η 1 ω ^ 2 ∂μ = σySq)
    (hident : ∀ n ≥ 1, IdentDistrib (ξ n) (ξ 1) μ μ ∧ IdentDistrib (η n) (η 1) μ μ)
    (hindep : iIndepFun (stochasticNoiseFamily ξ η) μ)
    (hbound : ∀ᵐ ω ∂μ, |ξ 1 ω| ≤ M) (hne_y : ∀ᵐ ω ∂μ, β + η 1 ω ≠ 0)
    (hint_y : Integrable (fun ω ↦ Real.log |β + η 1 ω|) μ) :
    ∃ α₀ > 0, ∀ α > α₀, ∀ v₁ w₁ : ℝ, v₁ ≠ 0 ∨ w₁ ≠ 0 →
      ∀ v w : ℕ → Ω → ℝ, v 1 = (fun _ ↦ v₁) → w 1 = (fun _ ↦ w₁) →
        IsStochasticIncrementSystem α β ξ η v w →
        Tendsto (fun n ↦ max (∫ ω, v n ω ^ 2 ∂μ) (∫ ω, w n ω ^ 2 ∂μ)) atTop atTop ∧
        ∀ᵐ ω ∂μ, Tendsto (fun n ↦ max |v n ω| |w n ω|) atTop atTop := by
  have hprob : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  obtain ⟨ω₀, hω₀⟩ := hbound.exists
  have hM : 0 ≤ M := (abs_nonneg _).trans hω₀
  have hσx : 0 ≤ σxSq := by rw [← hsq_x]; exact integral_nonneg fun _ ↦ sq_nonneg _
  have hσy : 0 ≤ σySq := by rw [← hsq_y]; exact integral_nonneg fun _ ↦ sq_nonneg _
  obtain ⟨α₁, _, hα₁⟩ := exists_alpha_one_lt_averagedGain hβ hσx hσy
  set L : ℝ := ∫ ω, Real.log |β + η 1 ω| ∂μ
  set α₂ : ℝ := M + max 1 (Real.exp (1 - L))
  have hα₂_pos : 0 < α₂ := by
    have h1 : (1 : ℝ) ≤ max 1 (Real.exp (1 - L)) := le_max_left _ _; linarith
  refine ⟨max α₁ α₂, lt_of_lt_of_le hα₂_pos (le_max_right _ _), ?_⟩
  intro α hα v₁ w₁ hne v w hv₁ hw₁ hsys
  have hq : 1 < averagedGain α β σxSq σySq := hα₁ α (lt_of_le_of_lt (le_max_left _ _) hα)
  have hα_gt2 : α₂ < α := lt_of_le_of_lt (le_max_right _ _) hα
  have hξ_mem : ∀ n ≥ 1, MemLp (ξ n) 2 μ := fun n hn ↦ (hident n hn).1.symm.memLp_snd hmem_x
  have hη_mem : ∀ n ≥ 1, MemLp (η n) 2 μ := fun n hn ↦ (hident n hn).2.symm.memLp_snd hmem_y
  have hξ_mean : ∀ n ≥ 1, ∫ ω, ξ n ω ∂μ = 0 :=
    fun n hn ↦ (hident n hn).1.integral_eq.trans hmean_x
  have hη_mean : ∀ n ≥ 1, ∫ ω, η n ω ∂μ = 0 :=
    fun n hn ↦ (hident n hn).2.integral_eq.trans hmean_y
  have hξ_sq : ∀ n ≥ 1, ∫ ω, ξ n ω ^ 2 ∂μ = σxSq :=
    fun n hn ↦ (hident n hn).1.sq.integral_eq.trans hsq_x
  have hη_sq : ∀ n ≥ 1, ∫ ω, η n ω ^ 2 ∂μ = σySq :=
    fun n hn ↦ (hident n hn).2.sq.integral_eq.trans hsq_y
  have hinit_pos : 0 < ∫ ω, v 1 ω ^ 2 ∂μ + ∫ ω, w 1 ω ^ 2 ∂μ := by
    simp only [hv₁, hw₁, integral_const, probReal_univ, smul_eq_mul, one_mul]
    rcases hne with hv1 | hw1
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hv1) (sq_nonneg w₁)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg v₁) (sq_pos_of_ne_zero hw1)
  have hind := iIndepFun_stochasticStateNoiseFamily_const v₁ w₁ hindep
  rw [← hv₁, ← hw₁] at hind
  have hms := (meanSquare_divergence_of_one_lt_averagedGain hq hinit_pos hsys
    (by rw [hv₁]; exact measurable_const) (by rw [hw₁]; exact measurable_const)
    (by rw [hv₁]; exact memLp_const v₁) (by rw [hw₁]; exact memLp_const w₁)
    (fun n hn ↦ (hmeas n hn).1) (fun n hn ↦ (hmeas n hn).2)
    hξ_mem hη_mem hξ_mean hη_mean hξ_sq hη_sq hind).2
  have hlower_exp : Real.exp (1 - L) ≤ α - M := by
    have hle := le_max_right (1 : ℝ) (Real.exp (1 - L)); dsimp only [α₂] at hα_gt2; linarith
  have hlower_one : (1 : ℝ) ≤ α - M := by
    have hle := le_max_left (1 : ℝ) (Real.exp (1 - L)); dsimp only [α₂] at hα_gt2; linarith
  have hne_x : ∀ᵐ ω ∂μ, α + ξ 1 ω ≠ 0 := hbound.mono fun ω hω ↦ by linarith [neg_le_of_abs_le hω]
  have hlog_bounds : ∀ᵐ ω ∂μ, 1 - L ≤ Real.log |α + ξ 1 ω| ∧
      Real.log |α + ξ 1 ω| ∈ Set.Icc (-Real.log (α + M)) (Real.log (α + M)) := by
    filter_upwards [hbound] with ω hω
    have hle_abs := abs_le.mp hω
    have hlow : 1 ≤ α + ξ 1 ω := by linarith
    have hpos_sum : 0 < α + ξ 1 ω := lt_of_lt_of_le zero_lt_one hlow
    have hlog_ge0 : 0 ≤ Real.log |α + ξ 1 ω| := by
      rw [abs_of_pos hpos_sum]; exact Real.log_nonneg hlow
    have hlog_le : Real.log |α + ξ 1 ω| ≤ Real.log (α + M) := by
      rw [abs_of_pos hpos_sum]; exact Real.log_le_log hpos_sum (by linarith)
    have hlog_exp : 1 - L ≤ Real.log |α + ξ 1 ω| := by
      rw [abs_of_pos hpos_sum, ← Real.log_exp (1 - L)]
      exact Real.log_le_log (Real.exp_pos _) (by linarith)
    exact ⟨hlog_exp, by linarith, hlog_le⟩
  have hint_x : Integrable (fun ω ↦ Real.log |α + ξ 1 ω|) μ :=
    Integrable.of_mem_Icc (-(Real.log (α + M))) (Real.log (α + M))
      (Real.measurable_log.comp
        (continuous_abs.measurable.comp ((hmeas 1 le_rfl).1.const_add α))).aemeasurable
      (hlog_bounds.mono fun _ hω ↦ hω.2)
  have hlog_pos : 0 < (∫ ω, Real.log |α + ξ 1 ω| ∂μ) + L := by
    have hmono := integral_mono_ae (integrable_const (1 - L)) hint_x
      (hlog_bounds.mono fun _ hω ↦ hω.1)
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul] at hmono; linarith
  exact ⟨hms, ae_tendsto_atTop_of_log_integral_pos hindep hident
    hne_x hne_y hint_x hint_y hlog_pos hsys hv₁ hw₁ hne⟩

/-- Unilateral gain escalation for the second opponent: for measurable, mutually independent,
identically distributed square-integrable noise sequences with zero means, second moments `σxSq`
and `σySq`, almost-sure bound `|η 1| ≤ M`, `α + ξ 1 ≠ 0` a.s., integrable `log |α + ξ 1|`, and
`0 < α`, there exists `β₀ > 0` such that for every `β > β₀`, every deterministic nonzero initial
increment `(v₁, w₁)` diverges both in mean square and almost surely. -/
theorem exists_beta_ae_and_meanSquare_divergence_of_bounded_noise {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {α σxSq σySq M : ℝ} {ξ η : ℕ → Ω → ℝ} (hα : 0 < α)
    (hmeas : ∀ n ≥ 1, Measurable (ξ n) ∧ Measurable (η n))
    (hmem_x : MemLp (ξ 1) 2 μ) (hmem_y : MemLp (η 1) 2 μ)
    (hmean_x : ∫ ω, ξ 1 ω ∂μ = 0) (hmean_y : ∫ ω, η 1 ω ∂μ = 0)
    (hsq_x : ∫ ω, ξ 1 ω ^ 2 ∂μ = σxSq) (hsq_y : ∫ ω, η 1 ω ^ 2 ∂μ = σySq)
    (hident : ∀ n ≥ 1, IdentDistrib (ξ n) (ξ 1) μ μ ∧ IdentDistrib (η n) (η 1) μ μ)
    (hindep : iIndepFun (stochasticNoiseFamily ξ η) μ)
    (hbound : ∀ᵐ ω ∂μ, |η 1 ω| ≤ M) (hne_x : ∀ᵐ ω ∂μ, α + ξ 1 ω ≠ 0)
    (hint_x : Integrable (fun ω ↦ Real.log |α + ξ 1 ω|) μ) :
    ∃ β₀ > 0, ∀ β > β₀, ∀ v₁ w₁ : ℝ, v₁ ≠ 0 ∨ w₁ ≠ 0 →
      ∀ v w : ℕ → Ω → ℝ, v 1 = (fun _ ↦ v₁) → w 1 = (fun _ ↦ w₁) →
        IsStochasticIncrementSystem α β ξ η v w →
        Tendsto (fun n ↦ max (∫ ω, v n ω ^ 2 ∂μ) (∫ ω, w n ω ^ 2 ∂μ)) atTop atTop ∧
        ∀ᵐ ω ∂μ, Tendsto (fun n ↦ max |v n ω| |w n ω|) atTop atTop := by
  obtain ⟨β₀, hβ₀, hmain⟩ := exists_alpha_ae_and_meanSquare_divergence_of_bounded_noise hα
    (fun n hn ↦ ⟨(hmeas n hn).2, (hmeas n hn).1⟩) hmem_y hmem_x hmean_y hmean_x hsq_y hsq_x
    (fun n hn ↦ ⟨(hident n hn).2, (hident n hn).1⟩)
    (iIndepFun_stochasticNoiseFamily_symm hindep) hbound hne_x hint_x
  refine ⟨β₀, hβ₀, fun β hβ v₁ w₁ hne v w hv₁ hw₁ hsys ↦ ?_⟩
  obtain ⟨hms, hae⟩ := hmain β hβ w₁ v₁ hne.symm w v hw₁ hv₁ hsys.symm
  exact ⟨by simpa only [max_comm] using hms,
    hae.mono fun _ hω ↦ by simpa only [max_comm] using hω⟩

end AlmostSureDivergence

end Papers.arxiv_2207_07855

end
